# When a list or record is copied

**Status:** rule accepted (decision 43). Not switched on in any compiler yet. **Applies to:** interpreter, seed (JIT, native), self-hosted compiler.
The text of PR #20455, which added this page on 2026-12-24, says that the rule was agreed with the self-hosted compiler's session. No other record of decision 43 is in the repo. This page is the record.
"Record" is a `struct`. "Place" is a variable, a field or an element.
Based on ADR-004, `array_value_abi_contract.md` §3 and `value_semantics_by_engine.md`.

## 1. The rule

**Lists and records are values. This written rule is the reference, no lane is. After `y = x`, no write through one name is seen through the other.**
This holds all the way down: lists in lists, records in lists, lists in records.

**Today a constant table can be overwritten silently in a compiled program:** with a module `val TABLE: [P]`, rc.78 lets `var t = TABLE[0]; t.a = 9` change the table itself. That reaches any table of records, such as permissions or cipher parameters. For a table of lists it is not measured.
Bug row: `native_record_element_binding_shares_2026-12-23`. It covers a record read from a list or a dictionary. It does not mention a module `val`, so that case has no row of its own yet.

| Place | Rule |
|---|---|
| `var y = x`, `val y = x`, `y = x` (existing variable) | `y` is its own value |
| Field: `r.f = x`, `y = r.f` | own value, both ways |
| Element: `xs[i] = x`, `y = xs[i]`, `for y in xs` | own value, both ways |
| `push(x)`, `insert(i, x)`, literal `[x]`, constructor `R(f: x)` | the container gets its own value |
| `var s = xs.push(v)` | `s` is its own list; `xs = xs.push(v)` stays in place |
| Argument kept by the callee (`self.f = p`) | the kept value is separate from the caller's |
| Parameter written by the callee | seen by the caller only with `mut`, see below |
| `return x`, `return self.f` | the caller gets its own value |
| Closure | holds the value from the moment the closure was made |
| `if val y = o`, `case Some(y)`, `o!`, `o.unwrap()`, `o ?? d` | `y` is its own value |
| `first()`, `last()`, `get()` | own value |
| `pop()` | the element leaves the list and moves to the caller |
| Dictionary and set | values going in and coming out are separate |
| Record that holds lists | copying the record copies its lists |
| Optional, `Result` | the payload follows the same rule |
| Module value | reading it, or passing it as an argument, gives a value of its own |
| Class object | a reference: shared everywhere, also inside a copied record. Its list fields are values |
| Packed numeric list (`[u8]`, `[u64]`, `[f64]`) | same rule; the storage form must never show |
| Text | cannot be written, so it may always be shared |

A parameter without `mut` is the callee's own value, all the way down: no write through it, to the value or to anything inside it (an element, a field, a list or dictionary in a field, a record in a list), is seen by the caller. A `mut` parameter is the caller's place, all the way down. A class object inside either is a reference as everywhere.

A write to a place is not a copy: `xs[i].f = v`, `m[i][j] = v`, `g!.x = v` and `g!.step()` change the original. For a value in a dictionary,
use the write-back of ADR-004. The self-hosted interpreter still refuses `r.o!.a = v`: `selfhosted_interp_refuses_field_write_through_optional_2026-12-24`.

**Secrets.** A plain `[u8]` is no place for a secret: every copy is a second secret that no wipe reaches, and a freed copy is not zeroed.
Secrets live in one library class, `SecretBytes`, planned in `src/lib/common/crypto/secure_memory.spl`. A class is a reference, so the compiler never copies it
by itself. It gives its bytes only by lending them to a function, and it has `me wipe()`. `SecretKey` and `SharedSecret` (`src/lib/common/crypto/typed/ctypes.spl`) come under it.

## 2. When the copy may be left out

Only when no program can see the difference. The compiler has to prove one of these when it lowers the function:

1. **Fresh:** the source is a literal, a constructor result or a private local that is being returned. It moves.
2. **Dead:** the source is not used again and has one owner. It moves into the variable or container.
3. **Unwritten:** neither side is written while the other lives, for the whole life of the binding.

These count as a write unless proven otherwise: a `me` call on the value or its owner, a call that can reach it (through a global, a second
parameter or a field), an earlier closure that captured it, and handing it to a thread or actor.
Results of function values, externs, erased generics and `any` count as possibly shared.

**No proof means copy.** The cost of a copy is never a reason to share. It is a reason for a better proof, path by path: a write to `c.n` needs no copy of `c.list`.

## 3. Freeing

- Every copy has exactly one owner, and the change that adds a copy also adds its release.
- A copy is freed only when it is proven not to be moved, stored, captured or returned on that path. Otherwise it leaks: **rather a leak than a double free.**
- A release frees only what the copy allocated, never a class object inside it.
- Where `rt_free` does nothing (kernel targets), every copy stays forever. No copy may remain on a path that runs once per network step, wait, wake or scheduler pick.

## 4. Behaviour today

**own** = follows the rule, **shared** = a write shows on the other side, **–** = not measured. aarch64 Linux, 2026-12-24, unless marked. Every **shared** is a deviation, not the rule.
There are two interpreters. "Self-hosted native" is rc.78; for (c) also the Phase 3 binary built from 55ee3c4b00e, with the same output in every line.

| Lists, dictionaries, sets | Seed interpreter | Self-hosted interpreter | Seed JIT | Seed native | Self-hosted native |
|---|---|---|---|---|---|
| `var b = row`, `var q = parameter` | own | own (c) | own | own | own |
| `var r = x.field` | own | – | own | own | own |
| `var r = rows[i]` | own | own (c) | own (a) | – | own |
| `var r = d[k]`, `d[k] ?? []`, `d.values()[0]` | – | own (c) | – | – | own (c) |
| list, `y = x`, existing variable | own | own (c) | **shared** (b) | **shared** (b) | **shared** |
| the same from `rows[i]`, `d[k]`, `o.unwrap()`, an `if val` or `for` name | – | own (c) | – | – | **shared** (c) |
| field, element, `push`, literal, constructor, `Some(row)`, dictionary store, kept argument | own | own (c) | own | own | **shared** |
| closure | own | – | own | own | **shared** |
| `insert(0, y)` | – | own (c) | – | – | **shared** (c) |
| `return self.field` | own | – | **shared** | **shared** | **shared** |
| `var n = o.first() ?? []`, `last()`, `get(0)`, `d.get(k)` | – | own (c) | – | – | **shared** (c) |
| `if val f = o`, then `var n = f`; `for x in o`, then `var n = x` | – | own (c) | – | – | own (c) |
| the `if val` name itself, `Ok(..)` payload | – | – | – | – | **shared** |
| `unwrap_or` | own (g) | – | – | – | **shared** |
| `o.pop()`, a second list holds the element | – | own (c) | – | – | **shared** (c) |
| dictionary: `var n = y`, `n = y` | – | own (c) | – | – | **shared** (c) |
| set: `var n = y`, `n = y` | – | own (c) | – | – | **shared** (c) |
| list of lists: `var n = y`, then `n[0].push(..)` | – | own (c) | – | – | **shared** (c) |
| list parameter without `mut`, written by the callee; also a list in a list | **shared** (i) | own (c) | **shared** (i) | **shared** (i) | **shared** (c) |
| dictionary parameter without `mut`, also a list in it | **shared** (i) | own (c) | **shared** (i) | **shared** (i) | **shared** (c) |
| set parameter without `mut`, `insert` | **shared** (i) | **shared** (c) | **shared** (i) | **shared** (i) | **shared** (c) |
| list in a record parameter without `mut`: `p.items[0] = 9`, `push`, `fill_span` | **shared** (g, i) | **shared** (c) | **shared** (i) | **shared** (i) | **shared** (c) |
| the same, `p.items = [7]` | own (i) | own (c) | own (i) | own (i) | own (c) |
| every form above with `mut`: the caller sees the write, as the rule says | yes (i) | yes (c) | yes (i) | yes (i) | yes (c) |
| `f(a, a)`, one parameter cleared, the other read | own | – | own | own | – |
| module list as argument, module list then changed | own | – | **shared** | **shared** | – |

| Records | Seed interpreter | Self-hosted interpreter | Seed JIT | Seed native | Self-hosted native |
|---|---|---|---|---|---|
| `var b = h.field` | own | – | own | own | own |
| `var b = xs[0]`, `for y in xs`, both ways; dictionary element | own | own (c, h; no `for`) | own (e) | own (dictionary –) | **shared** (c, f) |
| the same, `xs` written through a second name | own | – | **shared** | **shared** | – |
| `y = x`, `h.p = x`, `xs[0] = x`, `xs.push(x)`, `[xs[0]]` | own (d) | – | own (d) | – | **shared** (d) |
| optional read with `!`, `first()!`, `get(0)!` | own | own (h, `first`, `get`) | **shared** (e) | **shared** | **shared** (f) |
| optional read with `unwrap()` | own | – | **shared** | **shared** | own (d); `d.get(k).unwrap()` **shared** (c) |
| optional read with `??`; `last()` | own | – | **shared** | **shared** | – |
| `r.unwrap()` on a `Result` | own (i) | own (h) | **shared** (e) | – | **shared** (f) |
| `if val t = o`, then `var u = t` | own | own (c, h) | own (e) | own | **shared** (c, f) |
| `case Ok(x)`, then `var y = x`; `var b = TABLE[0]` of a module list | own (i) | own (h) | own (e) | – | **shared** (f) |
| list in the payload, written through the name in `Ok(share)` | **shared** (g) | – | – | – | – |
| scalar field of a parameter without `mut`, written by the callee | own | own (h) | own (e) | own | own (f) |
| copied record: scalar field | own (i) | own (f) | own (e) | – | own (f) |
| copied record: its list field, element and push, both ways | own | own (c, f) | own (e) | own | **shared** (c, f) |
| copied record: its record field | own | own (c) | own | own | own (c); after `y = x` **shared** (c) |
| copied record: its dictionary field | own | – | own | own | – |
| copied record: records in its list or optional field | own | own (f, only the list; the optional: error) | **shared** (e) | **shared** | **shared** (f) |
| second name of a list, `val zs = ys`, then `ys[0].a = 9` | own (i) | own (c, h) | **shared** (e) | – | **shared** (c, f) |
| list of records: `var n = y`, then `n[0].v = 9` | – | own (c) | **shared** (e) | – | **shared** (c, f) |

(a) `value_semantics_by_engine.md`, 2026-08-10. (b) The same guide, 2026-12-07 (todo 1001).
(c) Compiler session, interpreter of the Phase 3 binary, sha256 baba8370fa16. (d) Session 130327, also on later tips. Programs: `test/fixtures/compiler/record_element_binding/{repro,stores}.spl`.
(e) Session 130327, seed at e834f73b619, `rec.spl`. (f) `rec.spl` with rc.78, compiled inside release tree f49bd12c0c2, so the library is not the one of rc.78.
Its interpreter stops at `n2.o!.a = 9` with an error, so that form cannot be measured there.
(g) SSH lane, seed 8fa24ec3f70f, a wipe through `fill_span`.
(h) Compiler session, `rec2.spl` (`rec.spl` without that line), interpreters of rc.78 and the Phase 3 binary, same output.
(i) Seed `79e2fc809816`, source f7b9bf02fdc, library of release 4ad7e1b71c2, aarch64 Linux: `parameters.spl` and `parameters_set.spl` in the interpreter, on the JIT and native, `rec.spl` in the interpreter.

Programs: `test/fixtures/compiler/list_and_record_copy/`. The first line of `forms.spl` and `rec.spl` says what they print when everything copies; `parameters.spl` and
`parameters_set.spl` write the same forms with and without `mut`. The seed's lists: 150 checks on `[u8]` and `[i64]`; right are its interpreter 150, seed `f6cf78f69671` 138, rc.78 24. Rows:
`native_record_element_binding_shares_2026-12-23` (self-hosted). Four seed rows are filed on the loop-bound branch and not on release yet.

**What the self-hosted native column says:** a declaration copies one level, and only a list. It copies no dictionary and no set, and lists in a record or in a list stay shared.
A declaration from `[..]` copies, one from `first`, `last` or `get` does not. An assignment to an existing variable never copies.

**Parameters without `mut`:** the written rule is the reference, no lane is. For a list passed directly, the self-hosted interpreter (`simple-p3 run`) follows it; all three lanes of the seed and native code of the self-hosted compiler deviate. For a list inside a record parameter, the self-hosted interpreter deviates too. So it does for a set, which is a record that holds lists.

**Which builds share until the switch:** all of them, as the tables say. Only an AOT LLVM build with the release switches can free a copy, so no other build can be switched before the release is general.

## 5. Order of the switch

1. **Warnings, no change of behaviour.** The self-hosted compiler has `W-RECORD-ALIAS` for records; it has gaps, listed in its row and in `mir_verify.md`. Missing: a warning for lists in the self-hosted compiler, and in the seed one each for a changed copy that is never used, for a write into a returned list, and for copies in kernel targets. Count over `src/` and simple-os before going on. A warning fails no gate.
2. **Sources that rely on sharing.** Known so far:
   - `vmm_mmap`, and nine netstack functions that must write in place (`g!.x = v`).
   - `self.rows().push(x)` and `owner.buffer()[i] = v`.
   - **Wiping secrets.** On rc.78 a wipe of an `if val` binding, an `Ok(..)` payload, an `unwrap_or` result or a loop over `[x.a, x.b]` clears the original only because it is shared. After the switch it clears a copy and the secret stays in memory, without a message. The SSH lane found 13 such places in the simple-os sshd and `src/lib`.
     **Some wipes miss the original already today**, because they wipe a `var` that is a copy: `secret_wipe_clears_copy_original_stays_2026-12-24`. Six places are known, read from source and not run:
     `src/lib/nogc_sync_mut/terminal/credential/store.spl:716` and `provider.spl:453` there (a `var` from an `if val` name), `src/os/apps/servers_user/main.spl:443` (from an `Ok(..)` name),
     `src/lib/common/crypto/ed25519.spl:518` and `src/app/orchestrator/host_identity_command_v1.spl:206` (from a field that is emptied afterwards), `src/os/kernel/arch/riscv32/secure_entropy.spl:42` (from a field of a parameter without `mut`; no secret is lost there with the callers of today). The row names three more of the same form; the list is not complete.
     Their forms were run with `wipe_misses.spl`. Native, rc.78 and Phase 3: a `var` from the `if val` or `Ok(..)` name and one from the emptied field are copies, the wipe clears the copy, and the original stays and is never freed. For the parameter's field the result of that run is not recorded; the table in section 4 has `var r = x.field` as a copy. Seed 8fa24ec3f70f, default lane: the original stays in all these forms except the emptied field, where it is cleared.
     **Recommended form, right with and without sharing:** a class with `me wipe()` holds the secret (`SecretBytes`, section 1), and producers write into a `mut out: [u8]` parameter.
     The wiping functions take a `mut` argument that outlives the call. An `if val` name, an `unwrap`, `??` or `unwrap_or` result, an `Ok(..)` payload or a loop name is a warning in step 1 and a compile error from the switch.
     Each wipe is rewritten in step 2 (`wipe(x.field)`, `wipe(list[i])`) with a test in every lane that reads the original after the wipe.
3. **Stage 2 run** with the switch on, then the **switch**, each compiler on its own: records, then lists, then records inside lists. Host programs first, kernel targets last. The switch is off by default at first: a known-good compiler builds the compiler with it on, that one builds itself again, and both must give the same output on the specs.

Measured before and after each switch, with commit and binary: a getter on a 1 MB `[u8]` called 10,000 times, the result only read; Stage 2 time and
peak memory, at most 6 GB; heap per wait and per packet in the kernel; a host loop for leaks.
For scale (session 130327): 2 million read-only bindings `val b = xs[0]` took 0.02 s and 2 MB shared, 0.53 s and 168 MB copied and never freed; 1.1 MB with the release switches of an AOT LLVM build and a free at the end of the block.

**Before the switch**, on top of that: the compiler prints per module how many places it moved, shared by proof, copied with a release and copied without one; the last number is 0 in `src/compiler`.
Loops `for x in xs` over records or lists where the proof fails are read by hand. The lowering time per function on the large modules, and the throughput of parse, HIR and MIR on a fixed set of files, are measured.

## 6. Decision 43, point by point

| Question | Decision |
|---|---|
| 1. `val b = xs[0]`: copy always? | Copy unless no later write to the container or through `b` is possible, for the whole life of `b`, calls that can reach the container included. Taking a list out of a field is no move today: `var h = d.output; d.output = []` copies, and so does `var c = loaded` when `loaded` is never used again (native, rc.78 and Phase 3, `wipe_misses.spl`) |
| 2. Stores | Copy at the store. Move only when the source is provably dead |
| 3. Kept arguments | The callee copies where it stores: the same place as 2, no second rule |
| 4. `var w = xs[i]; w.a = ..; xs[i] = w`: with a method call before the write-back the copy is not freed (25 MB against 1 MB for 200,000 rounds) | Blocks the switch everywhere: no lane switches while a copy it adds has no release. With `w` dead after the store it is a move out and back; only a call in between that can reach `xs` forces the copy |
| 5. Builds other than AOT LLVM never free the copy | Make the release general first. Until then that build keeps the warning and stays unswitched |
| 6. Depth: does copying a record copy its lists? | Yes, all the way down, one answer for records and lists. Class objects stay references. **The seed's copy stops at depth one for records in lists:** the copied record gets its own list, but the records in it stay shared; the same in an optional field and for `val zs = ys`. That is a fault of the seed, not the rule. The self-hosted native code copies one level: scalar and record fields, but the list in the record stays shared |
| 7. Is the warning count enough to switch? | No, it is neither an upper nor a lower bound. It misses `me` methods, lambdas, second bindings and records shared by assignment or store. It also reports `var w = xs[i]; w.a = ..; xs[i] = w`, where only the cost changes, and a write and a read in different branches. Order: count, Stage 2 run, switch |
| 8. A write through a parameter without `mut` | A write through a parameter without `mut`, at any depth (`p.push`, `p[i] = v`, `p.f = v`, `p.items.push`, `p.items[i] = v`, a `me` call on it or on a part of it, passing it or a part of it on as `mut`, for example to a wipe), gets a warning now and becomes a compile error after the count; add `mut` where the write is meant. No lane changes its passing before the error exists. Until then every lane's result for both shapes, the list itself and the list inside a record, stands in section 4 as measured; where a lane shows the write without `mut`, it is a deviation, not the rule. The self-hosted compiler gives this warning, the seed not yet. Its text and forms are in section 7. Order: warning in both compilers; count over `src` and simple-os; add `mut`; error. Before `mut` is added, it is measured that a `mut` list, dictionary and set parameter writes back in every lane, for push, element store and a nested list |
| 9. `f(a, a)` where one parameter is `mut` | Compile error where both arguments are provably the same place. `f(xs[i], xs[j])` is no error: the side without `mut` is copied |
| 10. Who copies at `return self.field`? | Direct call of a known function: the caller, and only if it needs to. Every other call: the callee. The caller never frees a result that was not copied. (a) If one path returns a field, parameter or module value and another a fresh one, the callee copies on the first kind and the function counts as returning an owned value. (b) This property is part of the function's interface digest, so a caller compiled separately is rebuilt when it changes |
| 11. Reference counts instead of proofs? The contract allows copy-on-write | Not in this switch |
| 12. No limit is agreed for the getter or for Stage 2 time | Getter: no copy when the result is only read. Stage 2 and Phase 3: at most 5 % slower and under 6 GB. No copy without a release in `src/compiler` |
| 13. Secrets | No new rule in the language: `SecretBytes` (section 1), and the rules for wipes in section 5, step 2 |
| 14. The places marked – | Measure them in every lane before step 3; first `if val`, `get`, set, `Result`, the assignment of a dictionary |

## 7. The warning W-PARAM-WRITE-NO-MUT

The self-hosted compiler gives it for a write through a parameter without `mut` (point 8); the seed is to give the same lines. It fails no build and no gate. After the count it becomes the error `E-PARAM-WRITE-NO-MUT`.

One line per place, for the last two forms with the called function (`through`):

```text
src/a.spl: [W-PARAM-WRITE-NO-MUT] (push) parameter `xs` of `f` is changed without `mut`: by the rule the caller does not see this write, today that depends on the lane; write `mut xs` if the caller should see it, else change a copy (line 12, col 5)
src/a.spl: [W-PARAM-WRITE-NO-MUT] (pass_mut) parameter `xs` of `f` is changed without `mut` through `g`: by the rule the caller does not see this write, today that depends on the lane; write `mut xs` if the caller should see it, else change a copy (line 13, col 5)
```

**What the line says about today** (native and interpreter of both compilers, measured 2026-12-25). A record is copied for the call, a list or dictionary inside it is not:

| Write, `p` a record | Today | Text |
|---|---|---|
| `p.n = v`, `p.n += v`, `p.c.n = v`, `p.items = v` | the caller sees it in no lane; adding `mut` changes the program | `and today every lane loses it` |
| `p.items.push(v)`, also `append`, `pop`, `extend`, `remove`, `sort`; `p.items[i] = v`, `p.items[i].n = v` | the caller sees it in every lane | `but today every lane shows it` |
| `p.items.clear()`, `reverse`, `insert`, `fill`, `sort_by` and the other methods that change a list or dictionary | the interpreter of a Phase 3 binary loses `clear`, `reverse`, `fill` and `sort_by`, the JIT of the seed loses `insert`; the others were not measured in every lane | `today that depends on the lane` |
| `p.step()`, where the record has only plain values | the caller sees it in no lane | `and today every lane loses it` |
| `p` handed on to `g`, which writes it | a changed field is lost, a push into a list inside is seen, in every lane | `today every lane loses a changed field and shows a push into a list inside it` |
| `p.items` or `p.rows[i]` handed on to `g`, a `me` call on `p.rows[i]`, or `p.step()` where the record has more than plain values | what `g` does decides; a whole list that a `me` stores is seen in the interpreter of a Phase 3 binary only | ``today that depends on `g` and on the lane`` |
| `p.items += [v]`, `p.items = p.items + [v]`, and every write where `p` itself is a list or dictionary | the lanes differ | `today that depends on the lane` |

**Compared between the compilers:** code, form, parameter, function, called function, file, line, column. The rest of the text may differ.
- File: from the root of the repository, with `/`.
- Place: the first character of the innermost statement that holds the write. For a condition that is the `if` or `while` statement; an `elif` arm has its own place, the `e` of `elif`. A `defer` and an `assert` at the end of a `while` or `if` body have no place of their own; the line names their first expression. For a one-line body, a one-line `if` and a match arm it is the statement after the colon or arrow. If a statement goes on over several lines, it is still its first character: for `val q =` with `p.push(v)` on the next line, the `v` of `val`.
- Function: `f`, or `Type.f` for a method; no module, no type arguments. A nested function has its own name.
- The same form, parameter and called function at one place give one line, also when a file is loaded twice or a generic function is built for several types. Two forms at one place give two lines: `p.items = p.items.push(v)` prints `field` and `push_result`.

**Forms.** `p` is the parameter. A place inside it (`p.items`, `p[i]`, `p.rows[i].cells`, `p!`) counts like `p`; depth does not change the word, only the last step does.

| Word | Reported | Example |
|---|---|---|
| `element` | store to an element or a key | `p[i] = v`, `p["k"] = v`, `p.rows[i][j] = v` |
| `field` | store to a field, a scalar field too | `p.n = v`, `p.pos.x = v`, `p[i].n = v` |
| `compound` | compound assignment to an element or a field, or to a list or dictionary parameter itself | `p[i] += v`, `p.n -= 1`, `p += [v]` |
| `push` | `push` or `append`, result not used | `p.push(v)`, `p.items.append(v)` |
| `push_result` | `push` or `append`, result used | `val q = p.push(v)`, `return p.push(v)`, `p = p.push(v)` |
| `method` | another changing method of a list or dictionary | `p.pop()`, `val x = p.items.remove(0)`, `d.clear()` |
| `me_call` | a `me` method of a struct, by its declaration | `p.step()`, `p[i].step()`, `s.insert(v)` for a `Set` |
| `pass_mut` | handed to a parameter declared `mut`, also of an extern | `wipe(p)`, `wipe(p.key)` |
| `pass_on` | handed to a parameter without `mut` that the called function writes, by any of these forms | `fill(p)`, where `fill` does `o.push(1)` |

Known misses: a part of a tuple (`p.0.push(1)`), `p.unwrap().push(1)`, a field whose type is a type parameter, a method the compiler did not resolve, a function value.

Changing methods, a closed list, only on a list or a dictionary. A name is in it when it changes the receiver in at least one lane.
- Lists: `push`, `append`, `prepend`, `insert`, `push_all`, `extend`, `set`, `fill`, `swap`, `write_span`, `fill_span`, `pop`, `remove`, `remove_at`, `drain`, `splice`, `truncate`, `resize`, `retain`, `dedup`, `clear`, `sort`, `sort_by`, `reverse`.
- Dictionaries: `set`, `insert`, `remove`, `delete`, `merge`, `extend`, `clear`.

Measured with simple-p3 and rc.78 (`sort_reverse_plus.spl`), parameter without `mut`:

| Statement | native | interpreter |
|---|---|---|
| `p += [9]` | the caller's list grows | only the callee's |
| `p.sort()` | the caller sees it | only the callee |
| `p.reverse()` | the caller sees it | not even the callee's list changes; repaired on release (`interpreter_array_reverse_spec`) |

With `mut`, `p += [9]` writes back in both. The seed is right for `+=`; its lanes for `sort` and `reverse` are not measured yet.

**A fault of native code (simple-p3), not of the rule** (row `native_sum_rewrite_changes_other_holder_2026-12-24`), repaired in the compiler source on 2026-12-25 (`sum_keeps_other_holders_native_spec`); a built compiler that contains the repair is not measured yet. The frontend of simple-p3 turns a sum of a list variable and new elements into a `push`, and that also changes other holders of the list. The seed and the self-hosted interpreter are right in all these cases.

| Statement | simple-p3, native |
|---|---|
| `p += [9]`, `p += [8, 9]`, `p += q`, `p = p + [9]` on a parameter without `mut` | wrong: the caller's list grows |
| `p = p + [8, 9]` on a parameter without `mut` | right |
| `xs += ..` or `xs = xs + [9]`, after `xs` was stored in a field or a list | wrong: the stored list grows too |
| `var b = a`, then `b = b + [9]` | right |
| `d[k] = d[k] + [9]` | right |

`p = p + [9]` is still not reported: by the rule it is a new list, so the program is right.

`sorted()` and `reversed()` always return a new list and are not reported.

`pass_on` is worked out over all functions of the run until nothing is added. Functions that only call each other in a circle and never write do not count. A count is therefore made from sources, in one process, without a cache, with the same entry file in both compilers.

**Not reported:**
- Assignment to the parameter itself: `n = n + 1`, `p = []`, and `+=` on a scalar or `text`. It changes the callee's variable. `p += [v]` on a list or dictionary is `compound`. After a plain `p = ...` at the outermost level of the body, writes through `p` are not reported either; in a branch or loop they still are. `p = p.push(v)` is `push_result`, not such an assignment.
- Parameters of a scalar type or `text`.
- An own value: `var own = p`, `var row = p[i]`, the names in `for x in p`, `if val x = p` and `case Some(x)`, the result of `p.unwrap()`. But `p.push(v)` on a `p: [T]?` after `if p.is_some():` writes through `p` itself and is reported as `push`.
- A class object: `p` is one, or one stands on the way (`p.owner.items.push(v)` with a class `owner`). `p[i] = object` is a write to the list and is reported.
- Parameters with `mut`, and `self`, which has its own warnings.
- A parameter that is only stored: `self.items = p`.
- Inside a lambda: its own parameters and what it captured (`W-CAPTURED-WRITE`, `W-CAPTURE-MUTATION`).
- What the compiler cannot decide: an unknown callee (function value, erased generic, extern without `mut`) or a type that is not known. So the count can be too low there.

Each run prints at most 10 of these lines and then how many are left out; `SIMPLE_MIR_VERIFY_WARNING_CAP=<n>` raises that in both compilers.
