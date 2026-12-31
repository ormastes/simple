# run.sh <variant plain|advice|opt> <glob>...: build with this tree's compiler run by the seed, then run every program three ways
set -uo pipefail
v=$1; shift; T=$RUNNER_TEMP/tmp_r5; O=$RUNNER_TEMP/out; mkdir -p "$O" build/test/tmp_r5
case $v in plain) extra=;; advice) extra=", true";; opt) extra=", false, true";; esac
S=test/01_unit/compiler/50.mir/zz_tmp_brk_spec.spl
{ printf 'use std.spec.{describe, it, expect}\nuse std.io_runtime.{file_read}\nuse test.helpers.native_program_run.{native_program_build}\ndescribe "programs":\n    it "are built":\n'
  for g in "$@"; do for f in $T/$g.spl; do n=$(basename "$f" .spl); cp "$f" build/test/tmp_r5/
    printf '        print "@@%s [{native_program_build(file_read("build/test/tmp_r5/%s.spl"), "b_%s"%s)}]"\n' "$n" "$n" "$n" "$extra"; done; done
  printf '        expect(1).to_equal(1)\n'; } > $S
r=0; sudo -E systemd-run --quiet --scope -p MemoryMax=13G -p MemorySwapMax=0 --uid="$(id -u)" --gid="$(id -g)" env PATH="$PATH" HOME="$HOME" \
  timeout 4800 "$SIMPLE_BIN" test --timeout 4700 "$S" > "$O/build.log" 2>&1 || r=$?
echo "spec exit $r"; grep -a 'SPEC FILE VERDICT' "$O/build.log" | cut -c1-250
grep -aA3 '^ *@@' "$O/build.log" | grep -av '\[\]$' | head -60 | cut -c1-300 > "$O/not-built.txt"; echo "=== not built"; cat "$O/not-built.txt"
: > "$O/results.txt"
for d in build/test/native_program_run/b_*; do n=${d##*/b_}; [ -x $d/main.exe ] || { echo "$n: NO PROGRAM" >> "$O/results.txt"; continue; }
  c=0; timeout 60 $d/main.exe 0 > p.txt 2>&1 || c=$?; echo "$n: plain exit $c" >> "$O/results.txt"; sed "s/^/$n| /" p.txt | head -40 | cut -c1-600 >> "$O/results.txt"
  c=0; SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165 timeout 60 $d/main.exe 0 > h.txt 2>&1 || c=$?
  { [ $c = 0 ] && [ "$(grep -a ' want ' p.txt)" = "$(grep -a ' want ' h.txt)" ]; } || { echo "$n: HARDENED DIFFERS exit $c" >> "$O/results.txt"; head -20 h.txt | cut -c1-600 | sed "s/^/$n|h /" >> "$O/results.txt"; }
  c=0; timeout 300 valgrind -q --undef-value-errors=no --error-exitcode=9 --log-file=vg.txt $d/main.exe 0 > /dev/null 2>&1 || c=$?
  [ $c = 0 ] || { echo "$n: VALGRIND exit $c" >> "$O/results.txt"; head -40 vg.txt | sed "s/^/$n|v /" >> "$O/results.txt"; }
done
awk '/\| .* want .* got /{g=index($0," got ");w=index($0," want ");if(substr($0,w+6,g-w-6)==substr($0,g+5))ok++;else{bad++;print "BAD " $0};next} /NO PROGRAM|DIFFERS|VALGRIND|exit [1-9]/{print} END{print "right " ok+0 ", wrong " bad+0}' "$O/results.txt" | tee "$O/summary.txt"
