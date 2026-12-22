#!/bin/sh
set -eu

if [ "$#" -lt 3 ] || [ "$#" -gt 4 ]; then
    echo 'usage: ./analyze.sh <Input.java> <static-method> <target-line> [b1|b2]' >&2
    exit 2
fi

input=$1
entry_method=$2
target_line=$3
task=${4:-b1}
case "$input" in *.java) ;; *) echo 'input must be a .java file' >&2; exit 2 ;; esac
test -f "$input" || { echo "input not found: $input" >&2; exit 2; }
case "$entry_method" in
    ''|*[!A-Za-z0-9_$]*) echo 'invalid Java method name' >&2; exit 2 ;;
esac
case "$target_line" in
    ''|*[!0-9]*|0) echo 'target line must be a positive integer' >&2; exit 2 ;;
esac
case "$task" in b1|b2) ;; *) echo 'task must be b1 or b2' >&2; exit 2 ;; esac

root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
jar="$root/Tai-e/build/tai-e-all-0.5.5-SNAPSHOT.jar"
if [ ! -f "$jar" ]; then
    echo 'analyzer not built; run ./run_build.sh first' >&2
    exit 2
fi

input_dir=$(CDPATH= cd -- "$(dirname "$input")" && pwd)
input="$input_dir/$(basename "$input")"
name=$(basename "$input" .java)
package=$(sed -n 's/^[[:space:]]*package[[:space:]]\{1,\}\([A-Za-z0-9_.]*\)[[:space:]]*;.*/\1/p' "$input" | head -n 1)
package_dir=$(printf '%s' "$package" | tr . /)
entry_class=${package:+$package.}$name

work=$(mktemp -d "${TMPDIR:-/tmp}/java-analysis.XXXXXX")
trap 'rm -rf "$work"' 0
mkdir -p "$work/src/$package_dir" "$work/classes"
cp "$input" "$work/src/$package_dir/$name.java"
"${JAVAC:-javac}" -encoding UTF-8 -d "$work/classes" "$work/src/$package_dir/$name.java"
"${JAVA:-java}" "-Djava.library.path=$root/Tai-e/build/smt-native" \
    -jar "$jar" -cp "$work/classes" \
    -a "pku-se=task:$task;entry:$entry_method;target:'$target_line'" \
    --input-classes "$entry_class" --output "$work/result.txt"
cat "$work/result.txt"
