#!/bin/sh
set -eu
# Use shared libraries on macOS so the trimmed toolchain does not need libLean.a.
# The arguments are the Lean prefix, C input and destination executable.
tool=$1
if [ "$(uname -s)" = Darwin ]; then
    export CLANG_MODULE_CACHE_PATH="${TMPDIR:-/tmp}/clang-modules"
    exec /usr/bin/clang -O2 -I "$tool/include" "$2" -L "$tool/lib/lean" \
       -lLake_shared -lInit_shared -lleanshared_2 -lleanshared_1 -lleanshared \
       "-Wl,-rpath,$tool/lib/lean" -o "$3"
fi
exec "$tool/bin/leanc" -O2 "$2" -o "$3"
