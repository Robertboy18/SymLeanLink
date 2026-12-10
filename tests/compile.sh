#!/usr/bin/env bash
# compile.sh FILE.lean: compile one snippet the way LeanLink 1.3.0's LeanImportString does:
# `lean -o <olean> -R <root> <file>`, the root being the file's folder, with LEAN_PATH = the file's
# folder : SymLean's .lake/build/lib/lean : every .lake/packages/*/.lake/build/lib/lean : the
# toolchain's lib/lean. Writes FILE.olean and FILE.out (lean's output) and prints the exit code.
#
#   SYMLEAN=<SymLean checkout built with `lake build CAS`> tests/compile.sh FILE.lean
#
# LIMIT (seconds, default 900) bounds the compile when `timeout` is available.
set -u
: "${SYMLEAN:?set SYMLEAN to a SymLean checkout built in the default profile}"
TC=${TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}
LIMIT=${LIMIT:-900}
F=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); D=$(dirname "$F"); B=$(basename "$F" .lean)
LP="$D:$SYMLEAN/.lake/build/lib/lean"
for p in "$SYMLEAN"/.lake/packages/*; do
  [ -d "$p/.lake/build/lib/lean" ] && LP="$LP:$p/.lake/build/lib/lean"
done
LP="$LP:$TC/lib/lean"
TIMEOUT=()
command -v timeout >/dev/null && TIMEOUT=(timeout "$LIMIT")
cd "$D" || exit 2
start=$(date +%s)
LEAN_PATH="$LP" "${TIMEOUT[@]}" "$TC/bin/lean" -o "$D/$B.olean" -R "$D" "$F" > "$D/$B.out" 2>&1
rc=$?
echo "$B: exit $rc, $(( $(date +%s) - start )) s"
exit $rc
