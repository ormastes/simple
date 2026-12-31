# one.sh <dir>: compile a program with warnings of the type checker, count char against text
d=$1; n=$(basename "$d")
SIMPLE_TYPECHECK_WARN=1 SIMPLE_TYPECHECK_PROFILE=robust SIMPLE_NATIVE_BUILD_CACHE_DIR="$RUNNER_TEMP/c_$n" timeout 200 "$S" native-build --source "$d" --source "$HOMESRC" --entry-closure --entry "$d/app.spl" -o "$RUNNER_TEMP/o_$n" > "$RUNNER_TEMP/logs/$n.log" 2>&1
rc=$?; rm -rf "$RUNNER_TEMP/c_$n" "$RUNNER_TEMP/o_$n"
echo "$n rc=$rc typecheck=$(grep -ac '\[typecheck\]' "$RUNNER_TEMP/logs/$n.log") chartext=$(grep -a '\[typecheck\]' "$RUNNER_TEMP/logs/$n.log" | grep -aiE 'char' | grep -aiEc 'text|Str')"
