set -uo pipefail
T=$RUNNER_TEMP/tmp_r5/imp; O=$RUNNER_TEMP/out; mkdir -p "$O" build/test/tmp_r5; cp $T/*.spl build/test/tmp_r5/
S=test/01_unit/compiler/50.mir/zz_tmp_time_spec.spl
cat > $S <<'P'
use std.spec.{describe, it, expect}
use std.io_runtime.{file_read}
use test.helpers.native_program_run.{native_program_output}
use test.helpers.native_modules_run.{native_modules_output}
describe "programs":
    it "are built":
        print "@@s1 {native_program_output(file_read("build/test/tmp_r5/s_one.spl"), "t_s1")}"
        print "@@s2 {native_modules_output(["qty", "main"], [file_read("build/test/tmp_r5/s_qty.spl"), file_read("build/test/tmp_r5/s_main.spl")], "t_s2")}"
        print "@@i1 {native_program_output(file_read("build/test/tmp_r5/one.spl"), "t_i1")}"
        print "@@i2 {native_modules_output(["qty", "main"], [file_read("build/test/tmp_r5/lib.spl"), file_read("build/test/tmp_r5/main.spl")], "t_i2")}"
        expect(1).to_equal(1)
P
"$SIMPLE_BIN" test --timeout 2400 $S > "$O/build.log" 2>&1; echo "spec exit $?"; grep -aA2 '^ *@@' "$O/build.log" | cut -c1-200
ls build/test/native_program_run/ build/test/ | head -40
for r in 1 2 3 4 5 6 7 8; do o="s1 s2 i1 i2"; [ $((r % 2)) = 0 ] && o="i2 i1 s2 s1"
  for n in $o; do e=$(find build/test -path "*t_$n/main.exe" | head -1); echo "@@run $n"; "$e" 0; done; done > "$O/times.txt" 2>&1
tail -45 "$O/times.txt"
