# Comment triple quotes silently drop source doctest fences

- Date: 2026-11-30
- Status: OPEN; proposal only, no extractor edit or runtime probe authorized
- Severity: P2
- Owner: src/lib/nogc_sync_mut/test_runner/doctest_runner.spl:75

The canonical source extractor tests trimmed.contains(triple-quote) before
checking active comment fences or stripping comment markers. Comment contents
therefore toggle actual docstring state and clear the pending code block.
This is a source-doctest extractor defect, distinct from the compiler's fixed
module-surface skeleton comment-quote scanner.

Concrete existing owner: interpreter/mod.spl has simple fences at78,92,104.
Its first fence contains comment-coded triple-quoted text at82/87. At82 the
quote branch toggles in_docstring and clears in_code_block/code_lines. At87
it toggles back and clears again. Closing fence90 cannot emit that example.
Canonical historical and changed-harness receipts both select only92/104.
The latter two passed; that seven-case mod/loader PASS evidence must be kept.
The JIT example at78 is UNRECEIVED/UNVERIFIED, not automatically in-development.

The paired-inline quote branch is also misordered: when one comment-coded
line contains both delimiters, quote_tail.contains(triple-quote) takes an early
continue and drops that code line, even without toggling state. The same
recognized-comment guard must preserve inline multiline-string definitions.

Proposed narrow correction: recognized comment lines must not enter the
actual triple-docstring transition. Add the #/triple-slash comment guard to
that transition; leave later comment-fence handling and actual docstring logic
intact. Exact patch and tiny planned source fixtures are retained in the
interpreter-visibility artifact lane as non-executable text proposals.

Required focused tests after the staging-context fix is committed/stable:
extract the newly uncovered comment fixture containing a real multiline
string and assert its preserved code/indentation and actual string value;
cover triple-quote text in comment prose and triple-slash comment fences.
Actual function docstrings must retain their existing extraction behavior.
Execute only newly uncovered cases, including mod's first fence where admitted;
do not replay the seven already-passing old mod/loader cases. Report any real
newly uncovered implementation failure separately instead of changing it to text.

Related but different component:
module_surface_skeleton_comment_triple_quotes_2026_10_25.md.
