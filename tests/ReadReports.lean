/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/
import Lean

/-!
# Read the reports out of compiled snippets

`lean --run ReadReports.lean A.olean B.olean …` prints one JSON line per `*_report` definition in
each module: the file, the report text, whether the module declares the theorem the report names
and of which kind, and for a theorem whether its statement is over the reals (`overReals`). It reads
the module data directly, as LeanLink's `env[c_report]["Term"]` reads the value of the definition
(`ConstantInfo.value?`, a string literal). It imports no module but `Lean`.
-/

open Lean

/-- Whether every equation, disequation, comparison and limit in `e` is between real numbers,
and every binder of `e` whose type is a constant has type `ℝ`. A statement over `ℕ` or `ℤ` fails. -/
def overReals (e : Expr) : Bool :=
  let real (a : Expr) := a.isConstOf `Real
  let relations := [(``Eq, 3), (``Ne, 3), (``LT.lt, 4), (``LE.le, 4)]
  let bad (s : Expr) : Bool :=
    relations.any (fun (n, k) ↦ s.isAppOfArity n k && !real (s.getArg! 0)) ||
    (s.isAppOfArity `Filter.Tendsto 5 && !(real (s.getArg! 0) && real (s.getArg! 1))) ||
    (match s with
      | .forallE _ t@(.const _ _) _ _ => !real t
      | _ => false)
  (e.find? bad).isNone

def main (files : List String) : IO UInt32 := do
  let mut failed := false
  for file in files do
    let (data, _) ← readModuleData file
    let constants : Std.HashMap Name ConstantInfo :=
      data.constants.foldl (init := {}) fun m c ↦ m.insert c.name c
    for c in data.constants do
      let some base := c.name.toString.dropSuffix? "_report" |>.map (·.toString) | continue
      let report ← match c.value? with
        | some (.lit (.strVal s)) => pure s
        | _ => failed := true; pure ""
      let declared := constants.get? base.toName
      let kind : Option String := declared.map fun
        | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | .axiomInfo _ => "axiom"
        | _ => "other"
      IO.println (Json.mkObj [("file", file), ("constant", toJson c.name),
        ("report", report), ("declares", toJson kind),
        ("overReals", toJson (declared.map (overReals ·.type)))]).compress
  return if failed then 1 else 0
