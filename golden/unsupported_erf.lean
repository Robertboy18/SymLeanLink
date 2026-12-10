import CAS
set_option autoImplicit false
/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

/-!
# SymLeanLink: SymLean checks a Mathematica answer

`symlean_check c "question" "answer"` reads a Mathematica question, such as
`HoldComplete[Integrate[Times[x, Exp[x]], List[x, 0, 1]]]`, and Mathematica's answer, both as
`FullForm` text. It states the claim over `ℝ` in Mathlib's terms and asks SymLean to prove it. It
always adds `def c_report : String`, a JSON record of the outcome written in ASCII, and it adds
`theorem c` with that statement only when SymLean proved it with the standard axioms. It logs no
error unless `c_report` is already declared, so the file compiles and a caller such as LeanLink's
`LeanImportString` can read the report.

This text is not a module. A snippet is `import CAS`, `set_option autoImplicit false`, this text,
and `symlean_check` lines.

## Claims

* `Integrate[f, {x, a, b}]` with answer `v`: `(∫ x in a..b, f) = v`. With an infinite endpoint the
  statement is that of `#cas`: `f` is integrable on `Set.Ioi a`, `Set.Iic b` or the line, and its
  integral there is `v`.
* `Integrate[f, x]` with answer `F`:
  `∀ a b, (∀ x ∈ Set.uIcc a b, c) → (∫ x in a..b, f) = F b - F a`, where `c` are the conditions
  that SymLean's primitive check needs for `F`
  (`IntegrationCheck.AntiderivativeCert.candidateRequirements`).
* `Simplify[f]` and `FullSimplify[f]` with answer `g`: `∀ x…, c → f = g`, where `c` are the
  conditions that `#cas [simplify] f` prints (`simplifyFinDisplayRoute`).
* `Limit[f, x -> a]` with answer `L`: `Filter.Tendsto (fun x ↦ f) (𝓝[≠] a) (𝓝 L)`, with `atTop` or
  `atBot` at `±∞`, and `𝓝[>] a` or `𝓝[<] a` for `Direction -> "FromAbove"` or `"FromBelow"`.

Every side and integrand is a real number, and the other variables are real parameters,
quantified first. Any other question is reported as unsupported, by name, and so is an expression
outside SymLean's checked language. Exact numbers are folded into one fraction before stating.

## Mathematica's meaning

Mathlib's real functions are total and Mathematica's are complex: in Lean `x / 0 = 0`,
`Real.arcsin 2 = π / 2`, `Real.log (-1) = 0` and `Real.sqrt (-1) = 0`. So before stating a claim
the command reports it as unsupported when the question or the answer

* divides by an expression, or raises one to the power `0`, that SymLean's simplifier for zero
  tests (`simplifyFinSideClaimRoute`) reduces to `0`, as `x / (x - x)`, which Mathematica leaves
  undefined, or by a constant that SymLean's interval evaluator does not show to be nonzero, as
  `cos (π / 2)` in `Tan[Pi/2]`, or
* applies `ArcSin`, `ArcCos`, `Log`, `Sqrt` or a power with an exponent that is not an integer
  to a constant outside its real domain, as `ArcSin[2]` or `(-1)^(1/3)`: the constant is exact,
  or SymLean's interval evaluator `DigitsEval.eval` encloses it.

A claim with conditions is stated only when SymLean's interval evaluator shows that they hold on a
box of width `1/1024`, the report's `witness`, so the hypotheses of the statement can be met. These
checks are sound but not complete. A verified statement is a theorem about the Lean terms shown;
with a variable inside such a function (`Log[x]` for `x < 0`), or a finite integral of a function
that is not integrable (Lean's integral is then `0`), it can still mean something other than
Mathematica's answer.

## Proofs

The proof is `cas`. For `Integrate[f, x]` the first attempt is `cas [integrate primitive := F]`,
which checks Mathematica's primitive by differentiation. No attempt is run when the residual
`∂ₓF - f` of that check has more than `residualBudget` nodes, or when SymLean's interval evaluator
shows that it is not `0` on a sample box where the conditions hold, so that `F` is not a
primitive there: SymLean's check of a wrong primitive can run without bound. The second attempt is
`cas` after SymLean's expansion
of multiple angles and sums inside `sin` and `cos` (`symlean_expand_angles`), and the last is `cas`
alone, which compares the values at the endpoints with a primitive of its own. A simplification is
tried with `cas` and then with `intros; cas`, where `cas` takes it as an ordinary identity. Each
attempt, and SymLean's own `#cas` command, has a heartbeat budget of its own and `timeLimit`
seconds, and the attempts have a recursion depth of 8192. The time limit stops elaboration and the
kernel, but not pure SymLean code, such as the computation of the conditions of a primitive.

## The report

`status` is `verified` (the theorem is added and its axioms are within `propext`,
`Classical.choice` and `Quot.sound`), `refused` (SymLean did not prove the statement, which shows
nothing about whether it is true, or SymLeanCheck did not try it and says why), `unsupported`
(outside the claims above) or `error`. With it come `kind`, `statement` (the elaborated
proposition), `tactic` (the one that proved it), `conditions` (the hypotheses that come from
SymLean, as SymLean prints them), `witness`, `axioms`, `reason`, and `symlean`: the `#cas` command
for the question with its `output` and `conditions`, or its `error`. Characters outside ASCII are
written as JSON escapes, so the text is the same in every encoding.
-/

open Lean Elab Command Meta

namespace SymLeanLink

/-! ## FullForm -/

/-- A Wolfram Language expression as `FullForm` prints it. -/
inductive WL where
  | int (n : Int)
  | str (s : String)
  /-- A number with a decimal point, a precision mark or an exponent, which is not exact. -/
  | inexact (text : String)
  | sym (name : String)
  | app (head : String) (args : List WL)
  deriving Inhabited

/-- The characters left to read. -/
abbrev Reader := StateT (List Char) (Except String)

private def skip : Reader Unit := modify (·.dropWhile Char.isWhitespace)

/-- The next character that is not white space. -/
private def next : Reader (Option Char) := do
  skip
  let s ← get
  set s.tail
  return s.head?

/-- The characters up to the next delimiter: a number or a symbol. -/
private def token : Reader String := do
  let (tok, rest) := (← get).span fun c ↦ !(c.isWhitespace || "[]{},\"".contains c)
  set rest
  return String.ofList tok

private partial def string (acc : List Char) : Reader String := do
  match ← get with
  | '\\' :: c :: rest => set rest; string ((if c == 'n' then '\n' else c) :: acc)
  | '"' :: rest => set rest; return String.ofList acc.reverse
  | c :: rest => set rest; string (c :: acc)
  | [] => throw "a string has no closing quote"

mutual
private partial def expr : Reader WL := do
  skip
  match ← get with
  | '"' :: rest => set rest; return .str (← string [])
  | '{' :: rest => set rest; return .app "List" (← args '}')
  | [] => throw "the text ends early"
  | c :: _ =>
    let tok ← token
    if tok.isEmpty then throw s!"unexpected '{c}'"
    if c.isDigit || c == '-' then
      return (tok.toInt?.map .int).getD (.inexact tok)
    skip
    if (← get).head? == some '[' then
      modify List.tail
      return .app tok (← args ']')
    return .sym tok

/-- Arguments separated by commas, up to `close`. -/
private partial def args (close : Char) : Reader (List WL) := do
  skip
  if (← get).head? == some close then
    modify List.tail
    return []
  let mut out := #[← expr]
  repeat
    match ← next with
    | some ',' => out := out.push (← expr)
    | some c =>
      if c == close then return out.toList
      throw s!"expected ',' or '{close}', found '{c}'"
    | none => throw s!"expected '{close}'"
  return out.toList
end

/-- Read a `FullForm` text, without its `HoldComplete`, `Hold` or `HoldForm` wrapper. -/
def read (text : String) : Except String WL := do
  let (e, rest) ← expr.run text.toList
  unless rest.all Char.isWhitespace do throw "there is text after the expression"
  return match e with
    | .app "HoldComplete" [e] | .app "Hold" [e] | .app "HoldForm" [e] => e
    | e => e

/-- `e` and all its subexpressions. -/
partial def subterms (e : WL) : List WL :=
  e :: match e with
    | .app _ args => args.flatMap subterms
    | _ => []

/-! ## Translation -/

/-- Why a claim is not checked: it is outside the fragment, SymLeanCheck does not try it, or the
input is malformed. -/
inductive Skip where
  | unsupported (why : String)
  | refused (why : String)
  | error (why : String)

/-- Elaboration that can stop with a `Skip`. -/
abbrev M := ExceptT Skip CommandElabM

/-- Stop: `why` is outside the fragment. -/
def unsupported {α : Type} (why : String) : M α := throwThe Skip (.unsupported why)

/-- Stop: SymLeanCheck does not try the claim, for the reason `why`. -/
def refuse {α : Type} (why : String) : M α := throwThe Skip (.refused why)

/-- The functions of one argument and their Mathlib constants. -/
def functions : List (String × Name) :=
  [("Exp", ``Real.exp), ("Log", ``Real.log), ("Sqrt", ``Real.sqrt), ("Sin", ``Real.sin),
   ("Cos", ``Real.cos), ("Tan", ``Real.tan), ("Sinh", ``Real.sinh), ("Cosh", ``Real.cosh),
   ("Tanh", ``Real.tanh), ("ArcSin", ``Real.arcsin), ("ArcCos", ``Real.arccos),
   ("ArcTan", ``Real.arctan)]

/-- A variable is a lowercase symbol that SymLean's input syntax reads as a variable: neither its
constant `e` or `pi` (`CAS.Command.parseExpr`) nor a function name of its tables `UnaryOperation`
and `DesugaredFunction`. Mathematica's own symbols start with a capital letter. -/
def isVariable (s : String) : Bool :=
  let n := Name.mkSimple s
  s.front.isLower && s.all Char.isAlphanum && s != "e" && s != "pi" &&
    (CAS.Elaboration.RealExpression.UnaryOperation.ofSurfaceName? n).isNone &&
    (CAS.Elaboration.RealExpression.DesugaredFunction.ofSurfaceName? n).isNone

/-- The identifier of a variable. -/
def var (s : String) : Ident := mkIdent (.mkSimple s)

/-- The variables of `es`, in the order they first occur. -/
def freeVars (es : List WL) : List String :=
  let rec go : WL → List String
    | .sym s => if isVariable s then [s] else []
    | .app _ args => args.flatMap go
    | _ => []
  (es.flatMap go).eraseDups

private def num (n : Nat) : Term := ⟨Syntax.mkNumLit (toString n)⟩

/-- The value of `e` when it is built from integers by `Rational`, `Plus`, `Times` and integer
powers, as a held `1/3` is `Times[1, Power[3, -1]]`. `0 ^ k` with `k ≤ 0` has none. -/
partial def exact? : WL → Option ℚ
  | .int n => some n
  | .app "Rational" [p, q] => do let q ← exact? q; if q == 0 then none else return (← exact? p) / q
  | .app "Plus" args => args.foldlM (fun acc a ↦ (acc + ·) <$> exact? a) 0
  | .app "Times" args => args.foldlM (fun acc a ↦ (acc * ·) <$> exact? a) 1
  | .app "Power" [b, .int k] => do
    let b ← exact? b
    if (b == 0 && k ≤ 0) || k.natAbs > 1000 then none else return b ^ k
  | _ => none

/-- The number `q` in `FullForm`. -/
def number (q : ℚ) : WL :=
  if q.den == 1 then .int q.num else .app "Rational" [.int q.num, .int q.den]

/-- `some t` when `e` is `-t`: a negative number, or a product whose coefficient is negative. -/
def negated? (e : WL) : Option WL :=
  match exact? e, e with
  | some q, _ => if q < 0 then some (number (-q)) else none
  | none, .app "Times" (c :: rest) => (exact? c).bind fun q ↦
    if q == -1 then some (match rest with | [u] => u | _ => .app "Times" rest)
    else if q < 0 then some (.app "Times" (number (-q) :: rest)) else none
  | none, _ => none

/-- The real term of `e` in Mathlib's spelling, which SymLean's `#cas` input syntax also reads. The
symbol `s` is `vars s`. An exact number is written as one fraction, and `Plus` and `Times` are
written with `-` and `/` where `FullForm` has a negative coefficient or a negative power. -/
partial def term (vars : String → Option Term) (e : WL) : M Term := do
  let t := term vars
  let fn (c : Name) : Ident := mkIdent c
  let numeral (q : ℚ) : M Term := do
    let n : Term := num q.num.natAbs
    let n ← if q.den == 1 then pure n else `($n / $(num q.den))
    if q < 0 then `(-$n) else pure n
  if let some q := exact? e then return ← numeral q
  match e with
  | .int n => numeral n
  | .sym "Pi" => pure (fn ``Real.pi)
  | .sym "E" => `($(fn ``Real.exp) 1)
  | .sym s => match vars s with
    | some v => pure v
    | none => unsupported s!"the symbol {s} is outside SymLean's checked language"
  | .app "Plus" (a :: rest) =>
    rest.foldlM (init := ← t a) fun acc u ↦ do
      match negated? u with
      | some u => `($acc - $(← t u))
      | none => `($acc + $(← t u))
  | .app "Times" args =>
    if let some u := negated? e then return ← `(-$(← t u))
    let inverse? : WL → Option WL
      | .app "Power" [.sym "E", _] => none
      | .app "Power" [d, k] => (exact? k).bind fun k ↦
        if k == -1 then some d else if k < 0 && k.den == 1 then some (.app "Power" [d, number (-k)])
        else none
      | _ => none
    let product (es : List WL) : M Term := do
      match es with
      | [] => pure (num 1)
      | e :: es => es.foldlM (init := ← t e) fun acc u ↦ do `($acc * $(← t u))
    let numerator ← product (args.filter (inverse? · |>.isNone))
    match args.filterMap inverse? with
    | [] => pure numerator
    | den => `($numerator / $(← product den))
  | .app "Power" [.sym "E", u] => `($(fn ``Real.exp) $(← t u))
  | .app "Power" [b, x] =>
    match exact? x with
    | some k =>
      if k == -1 then `(1 / $(← t b))
      else if k.den == 1 then
        if k < 0 then `(1 / $(← t b) ^ $(num k.num.natAbs)) else `($(← t b) ^ $(num k.num.toNat))
      else if k == 1 / 2 then `($(fn ``Real.sqrt) $(← t b))
      else if k == -1 / 2 then `(1 / $(fn ``Real.sqrt) $(← t b))
      else `($(← t b) ^ ($(← t x) : ℝ))
    | none => `($(← t b) ^ ($(← t x) : ℝ))
  | .app "Abs" [u] => `(|$(← t u)|)
  | .app "Sec" [u] => `(1 / $(fn ``Real.cos) $(← t u))
  | .app "Csc" [u] => `(1 / $(fn ``Real.sin) $(← t u))
  | .app "Cot" [u] => do let u ← t u; `($(fn ``Real.cos) $u / $(fn ``Real.sin) $u)
  | .app "Log" [b, u] => `($(fn ``Real.log) $(← t u) / $(fn ``Real.log) $(← t b))
  | .app f [u] => match functions.lookup f with
    | some c => `($(fn c) $(← t u))
    | none => unsupported s!"{f} is outside SymLean's checked language"
  | .app f args => unsupported s!"{f} with {args.length} arguments is outside SymLean's checked \
      language"
  | .str s => unsupported s!"the string \"{s}\" is not a number"
  | .inexact s => unsupported s!"the inexact number {s}: SymLeanCheck takes exact numbers"

/-- The term of `e` with each variable as itself. -/
def real (e : WL) : M Term := term (fun s ↦ if isVariable s then some (var s) else none) e

/-- `some true` for `∞`, `some false` for `-∞`. -/
def infinity? : WL → Option Bool
  | .sym "Infinity" | .app "DirectedInfinity" [.int 1] => some true
  | .app "DirectedInfinity" [.int (-1)] | .app "Times" [.int (-1), .sym "Infinity"] => some false
  | _ => none

/-- A name for a new variable: `base` with as many primes as make it differ from every name in
`used` (a Wolfram symbol has no `'`). -/
def fresh (base : String) (used : List String) : Ident :=
  let names := (List.range (used.length + 1)).map fun k ↦
    base ++ String.ofList (List.replicate k '\'')
  var ((names.find? (!used.contains ·)).getD base)

/-- A term as Lean prints it, on one line. -/
def text (t : Term) : M String := do
  return (← (liftCoreM (PrettyPrinter.ppTerm t) : CommandElabM Format)).pretty 100000

/-! ## Mathematica's meaning -/

/-- The working precision of SymLean's interval evaluator here: about 12 decimal digits. -/
def precision : CAS.Continuum.DigitsEval.Precision := CAS.Continuum.DigitsEval.precisionFor 12

/-- An interval `(lo, hi)` that contains the value of the constant `e`: the number itself when `e`
is exact, and otherwise the enclosure by SymLean's interval evaluator `DigitsEval.eval`, sound by
`DigitsEval.eval_sound`, or `none` when the evaluator has none. -/
def enclosure (e : WL) : M (Option (ℚ × ℚ)) := do
  if let some q := exact? e then return some (q, q)
  let r ← CAS.Command.parseInferred (← real e)
  return (CAS.Continuum.DigitsEval.eval precision (fun _ ↦ .ofBounds 0 0 le_rfl) r.expr).map
    fun I ↦ (I.lo, I.hi)

/-- A set of real numbers between an optional lower and upper end, each with whether it is
strict, and its description. -/
structure Domain where
  lower : Option (ℚ × Bool) := none
  upper : Option (ℚ × Bool) := none
  text : String

/-- `some true` when the interval `I` lies in `D`, `some false` when it lies outside `D`, and
`none` when it meets both. -/
def Domain.contains? (D : Domain) (I : ℚ × ℚ) : Option Bool :=
  let above (b : ℚ × Bool) (q : ℚ) := if b.2 then b.1 < q else b.1 ≤ q
  let below (b : ℚ × Bool) (q : ℚ) := if b.2 then q < b.1 else q ≤ b.1
  if D.lower.all (above · I.1) && D.upper.all (below · I.2) then some true
  else if D.lower.any (!above · I.2) || D.upper.any (!below · I.1) then some false
  else none

/-- The numbers `x` with `0 < x`, or `0 ≤ x` when `closed`, described as `text`. -/
def Domain.right (closed : Bool) (text : String) : Domain :=
  { lower := some (0, !closed), text }

/-- The arguments of `e` that Mathematica needs in a real domain for `e` to be real, with that
domain: `[-1, 1]` for `ArcSin` and `ArcCos`, positive numbers for both arguments of `Log`,
nonnegative ones for `Sqrt`, and for a power whose exponent is not an integer a nonnegative base,
or a positive one when the exponent is not exact. -/
def domains : WL → List (WL × Domain)
  | .app "ArcSin" [u] | .app "ArcCos" [u] =>
    [(u, { lower := some (-1, false), upper := some (1, false), text := "[-1, 1]" })]
  | .app "Log" us => us.map ((·, .right false "the positive numbers"))
  | .app "Sqrt" [u] => [(u, .right true "the nonnegative numbers")]
  | .app "Power" [.sym "E", _] => []
  | .app "Power" [b, k] => match exact? k with
    | some k => if k.den == 1 then []
      else [(b, .right true "the nonnegative numbers, and the exponent is not an integer")]
    | none => [(b, .right false "the positive numbers, and the exponent is not an exact integer")]
  | _ => []

/-- The parts of `e` that Mathematica needs to be nonzero, with `true` for the base of a zeroth
power and `false` for a denominator, among them those of SymLean's forms of `tan`, `tanh` and the
reciprocal functions. -/
def nonzeroParts {ι : Type} : CAS.Verified.Expr ι → List (Bool × CAS.Verified.Expr ι)
  | .div a b => (false, b) :: (nonzeroParts a ++ nonzeroParts b)
  | .pow a 0 => (true, a) :: nonzeroParts a
  | .add a b | .mul a b | .sub a b | .rpow a b => nonzeroParts a ++ nonzeroParts b
  | .neg a | .pow a _ | .sin a | .cos a | .atan a | .asin a | .acos a | .exp a | .log a
  | .sqrt a => nonzeroParts a
  | _ => []

/-- Whether SymLean's simplifier for zero tests (`simplifyFinSideClaimRoute`) reduces `d` to `0`. -/
def reducesToZero {n : Nat} (d : CAS.Verified.Expr (Fin n)) : Bool :=
  match (CAS.Verified.Expr.simplifyFinSideClaimRoute d).rhs with
  | .nat 0 | .int 0 | .rat 0 _ => true
  | _ => false

/-- Whether SymLean's interval evaluator encloses the constant `d` away from `0`. -/
def nonzeroConstant {n : Nat} (d : CAS.Verified.Expr (Fin n)) : Bool :=
  (CAS.Continuum.DigitsEval.eval precision (fun _ ↦ .ofBounds 0 0 le_rfl) d).any
    fun I ↦ 0 < I.lo || I.hi < 0

/-- Stop when an expression of `es` has no real value in Mathematica: a constant argument outside
the real domain of its function (`domains`), or a part that must be nonzero (`nonzeroParts`) and
that SymLean's simplifier reduces to `0`, or that is a constant which SymLean's interval evaluator
does not show to be nonzero, as `cos (π / 2)` in `Tan[Pi/2]`. -/
def screen (es : List WL) : M Unit := do
  for e in es do
    for s in subterms e do
      for (u, D) in domains s do
        unless (freeVars [u]).isEmpty do continue
        let (shown, argument) := (← text (← real s), ← text (← real u))
        match (← enclosure u).bind D.contains? with
        | some true => pure ()
        | some false => unsupported s!"{shown} has no real value in Mathematica: {argument} is \
            outside {D.text}"
        | none => unsupported s!"SymLeanCheck could not show that {argument} is in {D.text}, as \
            {shown} needs to be real in Mathematica"
  for e in es do
    let r ← CAS.Command.parseInferred (← real e)
    let shown (d : CAS.Verified.Expr (Fin r.names.length)) := d.renderWith r.coordinateName
    for (base, d) in nonzeroParts r.expr do
      let use := if base then s!"raises {shown d} to the power 0" else s!"divides by {shown d}"
      let meaning := if base then "0 ^ 0 is undefined in Mathematica and 1 in Lean"
        else "the expression is undefined in Mathematica, while Lean's x / 0 is 0"
      if reducesToZero d then
        let how := if shown d == "0" then "" else ", which SymLean's simplifier reduces to 0"
        unsupported s!"{shown r.expr} {use}{how}: {meaning}"
      if d.occurrences.isEmpty && !nonzeroConstant d then
        unsupported s!"{shown r.expr} {use}, a constant that SymLean's interval evaluator does \
          not show to be nonzero; where it is 0, {meaning}"

/-- The lower ends of the boxes that `findBox` tries. -/
def samples : List ℚ := [1, 2, 1/2, 3, -1, -2, -1/2, 5, 1/3, -3, 10, -10, 7/2, 100, -100, 1/10]

/-- The first sample box on which SymLean's interval evaluator encloses each expression of
`nonzero` away from `0` and each one of `positive` above `0`, as text such as
`x ∈ [2, 2049/1024]`, or `none` when no box works. In the `k`-th box, variable `i` of `r` ranges
over `[s, s + 1/1024]` for the sample `s` at position `k + 3 i`. -/
def findBox (r : CAS.Command.ReifiedExpr)
    (nonzero positive : List (CAS.Verified.Expr (Fin r.names.length))) : Option String :=
  (List.range samples.length).findSome? fun k ↦
    let lo (i : Fin r.names.length) : ℚ := samples[(k + 3 * i.val) % samples.length]!
    let env (i : Fin r.names.length) : CAS.Continuum.RationalInterval :=
      .ofBounds (lo i) (lo i + 1 / 1024) (le_add_of_nonneg_right (by norm_num))
    let holds (positive : Bool) (c : CAS.Verified.Expr (Fin r.names.length)) : Bool :=
      match CAS.Continuum.DigitsEval.eval precision env c with
      | some I => 0 < I.lo || (!positive && I.hi < 0)
      | none => false
    if nonzero.all (holds false) && positive.all (holds true) then
      some (", ".intercalate ((List.finRange r.names.length).map fun i ↦
        s!"{r.coordinateName i} ∈ [{lo i}, {lo i + 1 / 1024}]"))
    else none

/-- A box on which the conditions `cs` from `req`, printed `shown`, hold (`findBox`); stop when
they hold on none of the sample boxes. -/
def requireWitness (r : CAS.Command.ReifiedExpr)
    (req : CAS.Verified.Expr.ValidityRequirements (Fin r.names.length)) (cs : Array Term)
    (shown : Option String) : M (Option String) := do
  if cs.isEmpty then return none
  match findBox r req.nonzero req.positive with
  | some w => return some w
  | none => refuse s!"SymLean's conditions {shown.getD ""} hold on none of the sample boxes, so \
      the statement could be vacuous"

/-! ## Claims -/

/-- A claim in Mathlib's terms, the tactics that may prove it, tried in order, and the `#cas`
command that answers the question by itself. -/
structure Claim where
  kind : String
  statement : Term
  tactics : List (TSyntax `tactic)
  own : String
  /-- The hypotheses of the statement that come from SymLean, as SymLean prints them. -/
  conditions : Option String := none
  /-- A box on which those hypotheses hold (`witness`). -/
  witness : Option String := none

/-- `symlean_expand_angles` rewrites `sin (k * a)` and `cos (k * a)` for numerals `2 ≤ k ≤ 8`, and
the sines and cosines of sums and differences, with SymLean's
`CAS.Tactic.ElementaryRewrites.expandAngles`. It fails when there is nothing to rewrite. -/
elab "symlean_expand_angles" : tactic => do
  unless ← CAS.Tactic.ElementaryRewrites.expandAngles do
    throwError "there is no multiple angle or sum inside sin or cos"

/-- `∀ ps : ℝ, body`, and the tactics `intro ps; tac`. -/
def withParameters (ps : List String) (body : Term) (tacs : List (TSyntax `tactic)) :
    M (Term × List (TSyntax `tactic)) := do
  if ps.isEmpty then return (body, tacs)
  let ids := (ps.map var).toArray
  let terms : Array Term := ids.map (⟨·.raw⟩)
  return (← `(∀ $ids* : ℝ, $body), ← tacs.mapM fun tac ↦ `(tactic| (intro $terms*; $tac)))

/-- `Integrate[f, {x, lo, hi}] = v`. -/
def definite (x : String) (f lo hi v : WL) : M Claim := do
  screen ([f, lo, hi, v].filter (infinity? · |>.isNone))
  let xi := var x
  let (ft, vt) := (← real f, ← real v)
  let endpoint (w : WL) : M String := do
    match infinity? w with
    | some true => pure "∞"
    | some false => pure "-∞"
    | none => text (← real w)
  let statement ← match infinity? lo, infinity? hi with
    | none, none => `((∫ $xi:ident in ($(← real lo) : ℝ)..$(← real hi), ($ft : ℝ)) = $vt)
    | none, some true =>
      `(MeasureTheory.IntegrableOn (fun $xi:ident : ℝ ↦ ($ft : ℝ)) (Set.Ioi ($(← real lo) : ℝ)) ∧
        (∫ $xi:ident in Set.Ioi ($(← real lo) : ℝ), ($ft : ℝ)) = $vt)
    | some false, none =>
      `(MeasureTheory.IntegrableOn (fun $xi:ident : ℝ ↦ ($ft : ℝ)) (Set.Iic ($(← real hi) : ℝ)) ∧
        (∫ $xi:ident in Set.Iic ($(← real hi) : ℝ), ($ft : ℝ)) = $vt)
    | some false, some true =>
      `(MeasureTheory.Integrable (fun $xi:ident : ℝ ↦ ($ft : ℝ)) ∧
        (∫ $xi:ident : ℝ, ($ft : ℝ)) = $vt)
    | _, _ => unsupported "an integral from ∞ or to -∞"
  let (statement, tactics) ←
    withParameters ((freeVars [f, lo, hi, v]).erase x) statement [← `(tactic| cas)]
  let own := s!"#cas [integrate {x} in [{← endpoint lo}, {← endpoint hi}]] ({← text ft})"
  return { kind := "definite integral", statement, tactics, own }

/-- `f` and `g` reified together by SymLean, with `leading` as the first variables. -/
def reifyPair (leading : List String) (f g : Term) :
    M ((r : CAS.Command.ReifiedExpr) × CAS.Verified.Expr (Fin r.names.length) ×
      CAS.Verified.Expr (Fin r.names.length)) := do
  let r ← CAS.Command.parseWithLeading (← `($f - ($g))) (leading.map Name.mkSimple)
  match r.expr with
  | .sub a b => return ⟨r, a, b⟩
  | _ => throwThe Skip (.error "SymLean did not read the difference of the two sides")

/-- The conditions as hypotheses over the variables of `r`, and as SymLean prints them. -/
def conditions (r : CAS.Command.ReifiedExpr)
    (req : CAS.Verified.Expr.ValidityRequirements (Fin r.names.length)) :
    M (Array Term × Option String) := do
  let terms ← (liftTermElabM <| CAS.Command.conditionTerms (CAS.Command.coordinateIdents r).2 req :
    CommandElabM _)
  return (terms, CAS.Command.renderConditions r req)

/-- The most nodes that the residual `∂ₓF - f` of the primitive check may have. Each of the 80
primitives that SymLean proved in our test set of antiderivatives (as Mathics3 prints them) has a
residual of at most 247 nodes, and the primitive whose check went past 16 GB has 280. -/
def residualBudget : Nat := 256

/-- `Integrate[f, x] = F`, by the primitive check. -/
def antiderivative (x : String) (f F : WL) : M Claim := do
  let xi := var x
  let (ft, Ft) := (← real f, ← real F)
  let ⟨r, fe, Fe⟩ ← reifyPair [x] ft Ft
  let some i := CAS.Command.coordinateIndex? r.names (.mkSimple x)
    | throwThe Skip (.error "SymLean lost the integration variable")
  let residual := CAS.IntegrationCheck.residual i fe Fe
  let size := CAS.Verified.Expr.nodeCount residual
  if size > residualBudget then
    refuse s!"SymLeanCheck did not run the primitive check: its residual has {size} nodes, more \
      than the budget of {residualBudget}, and SymLean's check can then run without bound"
  screen [f, F]
  let req := CAS.IntegrationCheck.AntiderivativeCert.candidateRequirements i fe Fe
  let (cs, shown) ← conditions r req
  let witness ← requireWitness r req cs shown
  -- Where the conditions hold, the residual is the derivative of `F` minus `f`; if it is not `0`
  -- there, no proof exists, and SymLean's checks on a wrong primitive can run without bound.
  if let some box := findBox r (residual :: req.nonzero) req.positive then
    let place := if cs.isEmpty then box else s!"{box}, where SymLean's conditions hold"
    refuse s!"SymLeanCheck did not run the primitive check: on {place}, its interval evaluator \
      shows that the derivative of the answer is not the integrand"
  let used := freeVars [f, F]
  let (a, b, h) := (fresh "a" used, fresh "b" used, fresh "h" used)
  let at_ (y : Ident) :=
    term (fun s ↦ if s == x then some y else if isVariable s then some (var s) else none) F
  let body ← `((∫ $xi:ident in $a..$b, ($ft : ℝ)) = $(← at_ b) - $(← at_ a))
  let primitive ← `(fun $xi:ident : ℝ ↦ $Ft)
  -- The primitive check first; then `cas` after expanding multiple angles; then `cas`, which
  -- compares the values at the endpoints with a primitive of its own.
  let (statement, intro, check) ← if cs.isEmpty then
      pure (← `(∀ $a:ident $b:ident : ℝ, $body), ← `(tactic| intro $a:ident $b:ident),
        ← `(tactic| cas [integrate primitive := $primitive]))
    else
      let all ← cs.pop.foldrM (fun c rest ↦ `($c ∧ $rest)) cs.back!
      pure (← `(∀ $a:ident $b:ident : ℝ, (∀ $xi:ident ∈ Set.uIcc $a $b, $all) → $body),
        ← `(tactic| intro $a:ident $b:ident $h:ident),
        ← `(tactic| cas [integrate primitive := $primitive using $h]))
  let cas ← `(tactic| cas)
  let tactics ← [check, ← `(tactic| (symlean_expand_angles; cas)), cas].mapM fun t ↦
    `(tactic| ($intro; $t))
  let (statement, tactics) ← withParameters ((freeVars [f, F]).erase x) statement tactics
  let own := s!"#cas [integrate {x}] ({← text ft})"
  return { kind := "antiderivative", statement, tactics, own, conditions := shown, witness }

/-- `Simplify[f] = g` under the conditions of `#cas [simplify] f`. -/
def simplification (f g : WL) : M Claim := do
  screen [f, g]
  let (ft, gt) := (← real f, ← real g)
  let ⟨r, fe, _⟩ ← reifyPair [] ft gt
  let route := CAS.Verified.Expr.simplifyFinDisplayRoute fe
  let req := { nonzero := route.nonzero, positive := [] }
  let (cs, shown) ← conditions r req
  let witness ← requireWitness r req cs shown
  let statement ← (liftTermElabM <| CAS.Command.realForallStatement
    (CAS.Command.coordinateIdents r).1 cs (← `(($ft : ℝ) = $gt)) : CommandElabM _)
  let own := s!"#cas [simplify] ({← text ft})"
  let cas ← `(tactic| cas)
  -- Under its binders `cas` takes the claim as an ordinary identity, with elementary rewrites.
  let tactics ← if r.names.isEmpty && cs.isEmpty then pure [cas]
    else pure [cas, ← `(tactic| (intros; cas))]
  return { kind := "simplification", statement, tactics, own, conditions := shown, witness }

/-- `Limit[f, x -> p, opts] = L`. -/
def limit (x : String) (f p : WL) (opts : List WL) (L : WL) : M Claim := do
  screen ([f, p, L].filter (infinity? · |>.isNone))
  let xi := var x
  let ft ← real f
  let side : Int ← match opts with
    | [] | [.app "Rule" [.sym "Direction", .sym "Reals"]]
    | [.app "Rule" [.sym "Direction", .str "TwoSided"]] => pure 0
    | [.app "Rule" [.sym "Direction", .str "FromAbove"]]
    | [.app "Rule" [.sym "Direction", .int (-1)]] => pure 1
    | [.app "Rule" [.sym "Direction", .str "FromBelow"]]
    | [.app "Rule" [.sym "Direction", .int 1]] => pure (-1)
    | _ => unsupported "these options of Limit"
  let (filter, point) ← match infinity? p with
    | some true => pure (← `(Filter.atTop), "∞")
    | some false => pure (← `(Filter.atBot), "-∞")
    | none =>
      let pt ← real p
      let shown ← text pt
      if side == 0 then pure (← `(nhdsWithin ($pt : ℝ) {($pt : ℝ)}ᶜ), shown)
      else if side == 1 then pure (← `(nhdsWithin ($pt : ℝ) (Set.Ioi $pt)), shown ++ " from above")
      else pure (← `(nhdsWithin ($pt : ℝ) (Set.Iio $pt)), shown ++ " from below")
  let target ← match infinity? L with
    | some true => `(Filter.atTop)
    | some false => `(Filter.atBot)
    | none => `(nhds ($(← real L) : ℝ))
  let (statement, tactics) ← withParameters ((freeVars [f, p, L]).erase x)
    (← `(Filter.Tendsto (fun $xi:ident : ℝ ↦ ($ft : ℝ)) $filter $target)) [← `(tactic| cas)]
  let own := s!"#cas [limit {x} → {point}] ({← text ft})"
  return { kind := "limit", statement, tactics, own }

/-- The claim that the answer `a` answers the question `q`. -/
def claim (q a : WL) : M Claim :=
  match q with
  | .app "Integrate" [f, .app "List" [.sym x, lo, hi]] =>
    if isVariable x then definite x f lo hi a else unsupported s!"the variable {x}"
  | .app "Integrate" [f, .sym x] =>
    if isVariable x then antiderivative x f a else unsupported s!"the variable {x}"
  | .app "Simplify" [f] | .app "FullSimplify" [f] => simplification f a
  | .app "Limit" (f :: .app "Rule" [.sym x, p] :: opts) =>
    if isVariable x then limit x f p opts a else unsupported s!"the variable {x}"
  | .app h _ => unsupported ("SymLeanCheck takes Integrate[f, x], Integrate[f, {x, a, b}], " ++
      s!"Simplify[f], FullSimplify[f] and Limit[f, x -> a], not {h}[…]")
  | _ => unsupported "the question is not a function application"

/-! ## Running SymLean -/

/-- A message as text, its lines unbroken. -/
def plain (m : MessageData) : BaseIO String := return (← m.format).pretty 100000

/-- The gist of a message: its first line that is not empty, and the next one too when the first
does not end a sentence and the next is not a heading, as in `Application type mismatch: The
argument` followed by the term. The rest is detail, such as the goal SymLean was left with. -/
def gist (text : String) : String :=
  match (text.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty) with
  | first :: next :: _ =>
    if first.endsWith "." || first.endsWith ")" || next.endsWith ":" then first
    else first ++ " " ++ next
  | [first] => first
  | [] => ""

/-- The gist of an exception's message. -/
def why (ex : Exception) : CoreM String := return gist (← plain ex.toMessageData)

/-- The seconds that SymLean's own command, and each proof attempt, may run. -/
def timeLimit : Nat := 60

/-- Run `x` with a cancellation token that a timer sets after `timeLimit` seconds, or `none` when
the time ran out first. Elaboration and the kernel stop when they next look at the token. -/
def withTimeLimit {α : Type} (x : CommandElabM α) : CommandElabM (Option α) := do
  let tk ← IO.CancelToken.new
  let timer ← BaseIO.asTask (prio := .dedicated) do
    for _ in [0:timeLimit * 10] do
      if ← IO.checkCanceled then return
      IO.sleep 100
    tk.set
  -- `try` in `CommandElabM` lets an interrupt through, so it is caught below that monad.
  let result ← (fun ctx s ↦ tryCatch (Except.ok <$> x { ctx with cancelTk? := some tk } s)
    (fun ex ↦ pure (.error ex)) : CommandElabM (Except Exception α))
  IO.cancel timer
  match result with
  | .ok a => return if ← tk.isSet then none else some a
  | .error ex => if ex.isInterrupt && (← tk.isSet) then return none else throw ex

/-- SymLean's own answer to the question: run the command `cmd`, keep the `Output` and `Conditions`
lines of its report or its error, and undo the rest (messages and declarations). -/
def own (cmd : String) : CommandElabM Json := do
  let saved ← get
  let mut fields := #[("command", toJson cmd)]
  match Parser.runParserCategory saved.env `command cmd with
  | .error e => return Json.mkObj [("command", toJson cmd), ("error", toJson e)]
  | .ok stx =>
    modify ({ · with messages := {} })
    if (← withTimeLimit (elabCommand stx)).isNone then
      fields := fields.push ("error", toJson s!"it did not finish within {timeLimit} s")
    let messages := (← get).messages.toList
    modify ({ · with messages := saved.messages, env := saved.env })
    for m in messages do
      let text ← plain m.data
      if m.severity == .error then
        fields := fields.push ("error", toJson (gist text))
      for line in text.splitOn "\n" do
        if line.startsWith "Output (" then
          fields := fields.push ("output", toJson ("): ".intercalate ((line.splitOn "): ").drop 1)))
        if line.startsWith "Conditions: " then
          fields := fields.push ("conditions", toJson (line.drop 12).toString)
    return Json.mkObj fields.toList

/-- Run `x`, or return why it failed and undo what it did. -/
def catching {α : Type} (x : TermElabM α) : TermElabM (Except String α) := do
  let saved ← Term.saveState
  tryCatchRuntimeEx (.ok <$> x) fun ex ↦ do
    if ex.isInterrupt then throw ex
    saved.restore
    return .error (← why ex)

/-- The proposition of `statement`. -/
def elabStatement (statement : Term) : TermElabM Expr := do
  let type ← Term.withoutErrToSorry (Term.elabType statement)
  Term.synthesizeSyntheticMVarsNoPostponing
  let type ← instantiateMVars type
  if type.hasSorry then throwError "it contains sorry"
  if type.hasMVar then throwError "some of its types are not determined"
  return type

/-- `x` with the recursion depth 8192, which SymLean's limit route asks for on larger limits. -/
def deeper {α : Type} (x : TermElabM α) : TermElabM α :=
  withOptions (maxRecDepth.set · 8192) <|
    withTheReader Core.Context ({ · with maxRecDepth := 8192 }) x

/-- A proof of `type` by `tactic`. -/
def attempt (type : Expr) (tactic : TSyntax `tactic) : TermElabM Expr := do
  let goal ← mkFreshExprMVar type
  let rest ← Tactic.run goal.mvarId! (Tactic.withoutRecover (Tactic.evalTactic tactic))
  unless rest.isEmpty do throwError "{rest.length} goals remain"
  let proof ← instantiateMVars goal
  if proof.hasSorry || proof.hasExprMVar then throwError "the proof is incomplete"
  return proof

/-- The first of `tactics` that proves `type`, with its proof, or why the first tactic failed. Each
attempt has a heartbeat budget of its own, `timeLimit` seconds and a recursion depth of 8192. -/
def prove (type : Expr) (tactics : List (TSyntax `tactic)) :
    CommandElabM (Except String (TSyntax `tactic × Expr)) := do
  let mut failure? : Option String := none
  for tactic in tactics do
    let e ← match ← withTimeLimit (liftTermElabM (catching (deeper (attempt type tactic)))) with
      | some (.ok proof) => return .ok (tactic, proof)
      | some (.error e) => pure e
      | none => pure s!"it did not finish within {timeLimit} s"
    if failure?.isNone then failure? := some e
  return .error (failure?.getD "there was no tactic to try")

/-- The axioms that a proof may use. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The report fields `status` and `reason`. -/
def outcome (status : String) (reason : Option String := none) : List (String × Json) :=
  [("status", toJson status), ("reason", toJson reason)]

/-- Check the claim, add the theorem when it is proved, and return the report's fields. -/
def check (name : Name) (q a : String) : CommandElabM (List (String × Json)) := do
  let skip : Skip → List (String × Json)
    | .unsupported why => outcome "unsupported" why
    | .refused why => outcome "refused" why
    | .error why => outcome "error" why
  let (q, a) ← match read q, read a with
    | .ok q, .ok a => pure (q, a)
    | .error e, _ => return skip (.error s!"cannot read the question: {e}")
    | _, .error e => return skip (.error s!"cannot read the answer: {e}")
  let c ← match ← (claim q a).run with
    | .ok c => pure c
    | .error s => return skip s
  let shown (t : TSyntax `tactic) : CommandElabM Json :=
    return toJson ((← liftCoreM (PrettyPrinter.ppTactic t)).pretty 100000)
  let mut head := [("kind", toJson c.kind), ("conditions", toJson c.conditions),
    ("witness", toJson c.witness), ("symlean", ← own c.own)]
  let type ← match ← liftTermElabM (catching (elabStatement c.statement)) with
    | .ok type => pure type
    | .error e => return head ++ skip (.error s!"the statement does not elaborate: {e}")
  head := head ++ [("statement", toJson ((← liftTermElabM (ppExpr type)).pretty 100000))]
  let proof ← match ← prove type c.tactics with
    | .ok (tactic, proof) => head := head ++ [("tactic", ← shown tactic)]; pure proof
    | .error e => return head ++ outcome "refused" s!"SymLean did not prove the statement: {e}"
  let env ← getEnv
  try
    liftCoreM <| withOptions (fun o ↦ debug.skipKernelTC.set (Elab.async.set o false) false) <|
      addDecl (.thmDecl { name, levelParams := [], type, value := proof })
  catch ex =>
    setEnv env
    let e ← liftCoreM (why ex)
    return head ++ outcome "refused" s!"the kernel rejected the proof: {e}"
  let axioms ← collectAxioms name
  unless axioms.all standardAxioms.contains do
    setEnv env
    return head ++ ("axioms", toJson axioms) ::
      outcome "refused" "the proof uses axioms beyond propext, Classical.choice and Quot.sound"
  return head ++ ("theorem", toJson name) :: ("axioms", toJson axioms) :: outcome "verified"

/-- `s` with each character outside ASCII written as the JSON escape `\uXXXX`, as a UTF-16
surrogate pair above `U+FFFF`. In JSON text such characters occur only inside strings, where the
escape stands for the same character, so the result is the same JSON value in ASCII. -/
def ascii (s : String) : String :=
  let hex (n : Nat) : String :=
    let d := Nat.toDigits 16 n
    "\\u" ++ String.ofList (List.replicate (4 - d.length) '0' ++ d)
  s.foldl (init := "") fun out c ↦
    if c.toNat < 128 then out.push c
    else if c.toNat < 0x10000 then out ++ hex c.toNat
    else
      let m := c.toNat - 0x10000
      out ++ hex (0xD800 + m / 0x400) ++ hex (0xDC00 + m % 0x400)

/-- `symlean_check c "question" "answer"` checks Mathematica's `answer` to `question`, both
`FullForm` texts, adds `def c_report : String` holding the JSON report in ASCII, adds `theorem c`
when the status is `verified`, and logs the report. It logs no error, except when `c_report` is
already declared, so that a second claim named `c` in one file fails. -/
syntax (name := symleanCheck) "symlean_check " ident str str : command

@[command_elab symleanCheck] def elabSymleanCheck : CommandElab := fun stx ↦ do
  let name := stx[1].getId
  let some q := stx[2].isStrLit? | throwUnsupportedSyntax
  let some a := stx[3].isStrLit? | throwUnsupportedSyntax
  let reportName := name.appendAfter "_report"
  if (← getEnv).contains reportName then
    throwError "symlean_check: {reportName} is already declared"
  let messages := (← get).messages
  let fields ← if (← getEnv).contains name then
      pure (outcome "error" s!"{name} is already declared")
    else withScope (fun sc ↦ { sc with opts := Elab.async.set sc.opts false }) do
      try check name q a
      catch ex =>
        if ex.isInterrupt then throw ex
        pure (outcome "error" (← liftCoreM (why ex)))
  let report := ascii (Json.mkObj (("name", toJson name) :: fields)).compress
  modify ({ · with messages })
  let decl : DefinitionVal := {
    name := reportName, levelParams := [], type := mkConst ``String
    value := mkStrLit report, hints := .opaque, safety := .safe }
  liftCoreM <| addAndCompile (.defnDecl decl)
  logInfo m!"{report}"

end SymLeanLink

symlean_check claim "HoldComplete[Integrate[Exp[Times[-1, Power[x, 2]]], List[x, 0, 1]]]" "HoldComplete[Times[Rational[1, 2], Power[Pi, Rational[1, 2]], Erf[1]]]"