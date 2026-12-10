"""Assemble the Lean snippets that wl/SymLeanLink.wl sends to LeanLink's LeanImportString.

A snippet is the lines "import CAS" and "set_option autoImplicit false", the text of
SymLeanLink.lean, and one `symlean_check` line per claim, joined with newlines, exactly as
SymLeanCheck builds it with StringRiffle.

    python3 snippet.py --refresh GOLDEN.lean ...   rewrite golden files for the current SymLeanLink.lean
    python3 snippet.py --check GOLDEN.lean ...     exit 1 if a golden file is not up to date
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SOURCE = os.path.join(HERE, "..", "SymLeanLink.lean")
HEADER = ["import CAS", "set_option autoImplicit false"]


def lean_string(s):
    """A Lean string literal, as SymLeanLink.wl writes it."""
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n") + '"'


def claim_line(name, question, answer):
    return f"symlean_check {name} {lean_string(question)} {lean_string(answer)}"


def snippet(lines, source=None):
    if source is None:
        with open(SOURCE, encoding="utf-8") as fh:
            source = fh.read()
    return "\n".join(HEADER + [source] + list(lines))


def claim_lines(path):
    """The `symlean_check` lines of a snippet: everything after the inlined text."""
    with open(path, encoding="utf-8") as fh:
        text = fh.read()
    return [l for l in text.split("\n") if l.startswith("symlean_check ")]


def main(argv):
    mode, paths = argv[1], argv[2:]
    stale = []
    for p in paths:
        want = snippet(claim_lines(p))
        with open(p, encoding="utf-8") as fh:
            have = fh.read()
        if have != want:
            if mode == "--refresh":
                with open(p, "w", encoding="utf-8") as fh:
                    fh.write(want)
            stale.append(p)
    if mode == "--check" and stale:
        print("not up to date with SymLeanLink.lean (run snippet.py --refresh): " + " ".join(stale))
        return 1
    if mode == "--refresh":
        print(f"refreshed {len(stale)} of {len(paths)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
