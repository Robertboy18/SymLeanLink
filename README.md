# SymLeanLink

Check Mathematica's answers with [SymLean](https://github.com/lean-dojo/SymLean), from inside a
notebook, through the Wolfram Institute's [LeanLink](https://github.com/WolframInstitute/LeanLink).

```wl
Get["SymLeanLink/wl/SymLeanLink.wl"]
SymLeanEnvironment["~/SymLean"]

SymLeanCheck[Integrate[x Exp[x], {x, 0, 1}]]       (* Verified: ∫ x in 0..1, x * exp x = 1 *)
SymLeanCheck[Simplify[(x^4 - 1)/(x^2 - 1)]]         (* Verified, under x^2 - 1 ≠ 0 *)
SymLeanCheck[Integrate[x Exp[x], {x, 0, 1}], 2]     (* Refused: SymLean's own value is 1 *)
```

`SymLeanCheck` lets Mathematica compute its answer, then hands the question and the answer to Lean
as `FullForm` text. There SymLean states the claim in Mathlib's terms, with the conditions it
needs as hypotheses, and tries to prove it. If it succeeds, the result is a theorem that Lean's
kernel checks and that LeanLink's `LeanVerify` accepts, along with the statement and its axioms.
If it can't, you get SymLean's reason. A refusal means SymLean didn't prove the claim, not that
the claim is false. The second example is a nice one: Mathematica answers `1 + x^2`, and the
condition `x^2 - 1 ≠ 0` comes back from SymLean.

It handles `Integrate` (definite, improper and antiderivatives), `Simplify`, `FullSimplify` and
`Limit`, over the elementary functions SymLean knows. Anything else comes back `Unsupported`.

## Status

The Lean side is tested. Each of the 24 claims in `golden/` compiles the way `LeanImportString`
compiles a snippet and gives the expected report. We also ran 94 claims from our comparison of
computer algebra systems, including 45 deliberately wrong answers, and none of the wrong ones was
verified.

The Wolfram Language side, `wl/SymLeanLink.wl`, hasn't run in Mathematica yet: it was written
against LeanLink's source. If you try it, I'd love to hear what happens, and the full text of any
`LeanImport::err` message helps a lot :)

## Trying it

You need Mathematica 14 or later and about 10 GB of free memory (a rough estimate; a hard claim
can take more).

1. Install LeanLink 1.3.0 and its Lean (v4.36.0):

   ```wl
   PacletInstall["Wolfram/LeanLink"]
   Needs["Wolfram`LeanLink`"]; InstallLeanToolchain[]
   ```

2. Build SymLean main in the default profile, which writes `.lake/build`, the folder LeanLink reads:

   ```bash
   git clone https://github.com/lean-dojo/SymLean && cd SymLean
   lake exe cache get
   lake build CAS
   ```

3. Load `wl/SymLeanLink.wl` as above, keeping it next to `SymLeanLink.lean`.

The first check loads SymLean into the Wolfram kernel, which keeps it there until the kernel quits,
and each check compiles one Lean file (typically 7 to 25 s). End lines that produce a LeanLink
environment or term with `;`: displaying them starts another Lean process.

## Running the tests

```bash
SYMLEAN=~/SymLean tests/run.sh
```

This compiles every golden snippet one at a time and compares its report with `golden/*.json`.

## License

Apache 2.0, like SymLean.
