#!/usr/bin/env bash
# run.sh: compile every golden snippet as LeanLink's LeanImportString would, one at a time, read its
# report the way LeanLink reads `env["claim_report"]["Term"]`, and compare it with the expected one.
#
#   WORK=<empty dir> SYMLEAN=<dir> tests/run.sh    (WORK defaults to a new temporary directory)
#
# A golden case passes when its snippet is up to date with SymLeanLink.lean, lean exits with 0, the
# report is ASCII and equals golden/<case>.json, and the module declares the theorem exactly when
# the status is `verified`, with a statement over the reals (ReadReports.lean, `overReals`).
#   SYMLEAN=<SymLean checkout built with `lake build CAS`> tests/run.sh
set -u
: "${SYMLEAN:?set SYMLEAN to a SymLean checkout built in the default profile}"
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(dirname "$HERE")
TC=${TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}
WORK=${WORK:-$(mktemp -d)}
mkdir -p "$WORK"
python3 "$HERE/snippet.py" --check "$ROOT"/golden/*.lean || exit 1
oleans=()
for f in "$ROOT"/golden/*.lean; do
  n=$(basename "$f" .lean)
  mkdir -p "$WORK/$n"
  cp "$f" "$WORK/$n/$n.lean"
  "$HERE/compile.sh" "$WORK/$n/$n.lean" | tee -a "$WORK/compile.log"
  [ -f "$WORK/$n/$n.olean" ] && oleans+=("$WORK/$n/$n.olean")
done
LEAN_PATH="$SYMLEAN/.lake/build/lib/lean:$TC/lib/lean" "$TC/bin/lean" --run "$HERE/ReadReports.lean" \
  "${oleans[@]}" > "$WORK/reports.jsonl"
python3 - "$ROOT/golden" "$WORK" <<'EOF'
import json, os, sys
golden, work = sys.argv[1], sys.argv[2]
read = {}
for line in open(os.path.join(work, "reports.jsonl"), encoding="utf-8"):
    row = json.loads(line)
    read[os.path.basename(row["file"])[:-len(".olean")]] = row
exits = {}
for line in open(os.path.join(work, "compile.log"), encoding="utf-8"):
    name, rest = line.split(": exit ", 1)
    exits[name] = int(rest.split(",")[0])
cases = sorted(f[:-5] for f in os.listdir(golden) if f.endswith(".lean"))
failed = 0
for case in cases:
    problems = []
    if exits.get(case) != 0 or case not in read:
        log = open(os.path.join(work, case, case + ".out"), encoding="utf-8").read()
        problems.append(f"lean exited with {exits.get(case)}: " + log[:500])
    else:
        report = json.loads(read[case]["report"])
        expected = json.load(open(os.path.join(golden, case + ".json"), encoding="utf-8"))
        for key in sorted(set(report) | set(expected)):
            if report.get(key) != expected.get(key):
                problems.append(f"{key}: got {json.dumps(report.get(key), ensure_ascii=False)}, "
                                f"expected {json.dumps(expected.get(key), ensure_ascii=False)}")
        if not read[case]["report"].isascii():
            problems.append("the report is not ASCII")
        theorem = read[case]["declares"] == "theorem"
        if theorem != (report.get("status") == "verified"):
            problems.append(f"theorem declared: {theorem}, status {report.get('status')}")
        if theorem and read[case]["overReals"] is not True:
            problems.append("the theorem is not stated over the reals")
    print(("PASS " if not problems else "FAIL ") + case + "".join("\n    " + p for p in problems))
    failed += bool(problems)
print(f"{len(cases) - failed} of {len(cases)} golden cases passed")
sys.exit(1 if failed else 0)
EOF
