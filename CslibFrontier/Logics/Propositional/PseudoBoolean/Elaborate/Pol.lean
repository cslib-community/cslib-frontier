/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.State

/-!
# Elaboration of `pol`, syntactic implication, and hinted RUP steps

Internal cutting-planes elaboration (`PVal`, `St.polOps`), strong syntactic implication
(`implies`, `impOps`, `St.implPremise`, `St.equalPremise`), and RUP hint elaboration
(`St.rupHintsOf`) for the VeriPB elaborator (`Cslib.Logic.PL.VeriPB.Elab`). Publicly imported by
`Elaborate.Auto` and plain-imported by `Elaborate.Core`.
-/

public section

namespace Cslib.Logic.PL.VeriPB.Elab

open PBConstr

/-- An operand of a `pol` step during elaboration: its constraint, as the kernel computes it up to
the order of terms, in canonical form, and the kernel operations that push it. -/
structure PVal where
  /-- The constraint. -/
  k : Key
  /-- The kernel operations. -/
  ops : Array PolOp

instance : Inhabited PVal := ⟨⟨⟨#[], 0⟩, #[]⟩⟩

/-- The constraint of an operand. -/
def PVal.c (v : PVal) : PBConstr := ofKey v.k

/-- One more than the largest variable of the constraint. -/
private def freshVar (c : PBConstr) : ℕ := c.terms.foldl (fun m t => max m (termVar t + 1)) 0

/-- `k -`: add `k x` and `k ¬x` for a variable `x` not in the constraint
(`Cslib.Logic.PL.VeriPB.Elab.St.lowerVar`). -/
private def lowerOps (v : PVal) (k x : ℕ) : PVal :=
  if k = 0 then v else
  let c₁ := fadd v.k (fmul (litKey (x, true)) k)
  ⟨fadd c₁ (fmul (litKey (x, false)) k),
    v.ops ++ #[.lit (x, true), .mul k, .add, .lit (x, false), .mul k, .add]⟩

/-- Add `b ℓ` for each pair `(ℓ, b)`, `b > 0`. -/
private def addAxioms (v : PVal) (ls : List (Literal ℕ × ℕ)) : PVal :=
  ls.foldl (fun v (l, b) => if b = 0 then v else
    ⟨fadd v.k (fmul (litKey l) b), v.ops ++ #[.lit l, .mul b, .add]⟩) v

/-- `k c`, division in variable form: make the coefficients of negative literals multiples of
`k`, then divide. -/
private def vdivOps (v : PVal) (k : ℕ) : PVal :=
  let v := addAxioms v (v.k.terms.toList.reverse.filterMap fun t =>
    if t.pos then none else some ((t.var, true), t.coeff % k))
  ⟨fdiv v.k k, v.ops.push (.div k)⟩

/-- The mixed-integer-rounding cut of the normalized constraint `c` with divisor `d > 0`, in
normalized form (`vf = false`) or variable form (`vf = true`), as VeriPB 3.0.2 computes it
(`normalized_form_mir`, `variable_form_mir`): with `r` the remainder of the degree, the
coefficient `a` becomes `⌊a / d⌋ r + min (a mod d, r)` and the degree `⌈A / d⌉ r`. Returns the cut
and the literal axioms `(ℓ, b)` that raise the constraint to multiples of `d` on the terms whose
remainder is at least `r`; `none` when `r = 0`, the cut being trivial. -/
private def mir (c : PBConstr) (d : ℕ) (vf : Bool) :
    Option (PBConstr × List (Literal ℕ × ℕ) × ℕ) :=
  if vf then
    let lin : List (ℕ × ℤ) := c.terms.map fun t =>
      (termVar t, if termPos t then (t.1 : ℤ) else -t.1)
    let B : ℤ := c.degree - (c.terms.filter (!termPos ·)).foldl (fun s t => s + (t.1 : ℤ)) 0
    let r := B % d
    if r = 0 then none else
    let f (b : ℤ) : ℤ := b / d * r + min (b % d) r
    let M := fromLinear (lin.map fun e => (e.1, f e.2)) ((B / d + 1) * r)
    let ax := lin.filterMap fun e =>
      if e.2 % (d : ℤ) ≥ r then some ((e.1, true), ((d : ℤ) - e.2 % d).toNat) else none
    some (M, ax, r.toNat)
  else
    let r := c.degree % d
    if r = 0 then none else
    let M : PBConstr := ⟨c.terms.map fun t => (t.1 / d * r + min (t.1 % d) r, t.2),
      (c.degree / d + 1) * r⟩
    let ax := c.terms.filterMap fun t => if t.1 % d ≥ r then some (t.2, d - t.1 % d) else none
    some (M, ax, r)

namespace St

/-- A variable not in the terms `ts`, for the `pol` operation `-`: the one after their largest
variable if it has a name, else the least named variable not in them, else a new variable
(`Cslib.Logic.PL.VeriPB.Elab.Lexer.fresh`). So the kernel proof names every variable it uses. -/
def lowerVar (S : St) (ts : List (ℕ × Literal ℕ)) : EM ℕ := do
  let n ← S.L.nextVar
  let c : PBConstr := ⟨ts, 0⟩
  if freshVar c < n then return freshVar c
  let vs : Std.HashSet ℕ := ts.foldl (fun m t => m.insert (termVar t)) {}
  for v in [0:n] do
    if !vs.contains v then return v
  liftPM S.L.fresh

/-- The trivial constraint `0 ≥ 0`, as `x + ¬x`. -/
private def trivial (S : St) : EM PVal := do
  let x ← S.lowerVar []
  return ⟨fadd (litKey (x, true)) (litKey (x, false)), #[.lit (x, true), .lit (x, false), .add]⟩

/-- The kernel operations pushing a value, as one operation if possible: a `pol` step deriving
it is emitted otherwise, into `pre`. -/
private def asSingle (S : St) (v : PVal) (pre : Array Step) : EM (PVal × Array Step) := do
  if v.ops.size == 1 then return (v, pre)
  let k ← S.takeKid
  return (⟨v.k, #[.id k]⟩, pre.push (.pol v.ops.toList))

/-- **A mixed-integer-rounding cut** of the value `v` with divisor `d`, in variable form if
`vf`: a `pbc` step for the cut, emitted into `pre`, whose subproof refutes its negation. -/
private def mirStep (S : St) (v : PVal) (d : ℕ) (vf : Bool) (pre : Array Step) :
    EM (PVal × Array Step) := do
  if d = 0 then S.fail "division by 0"
  -- The normal form of a canonical form, as the kernel computes it, has the terms reversed.
  let c : PBConstr := ⟨v.c.terms.reverse, v.k.degree⟩
  match mir c d vf with
  | none =>
    return (← S.trivial, pre)
  | some (M, ax, r) =>
    let (v, pre) ← S.asSingle v pre
    let n ← S.takeKid
    let negK := keyOf M.negate
    let w := addAxioms v ax
    let E : PVal := ⟨fdiv (fadd w.k negK) (d - r), w.ops ++ #[.id n, .add, .div (d - r)]⟩
    let e ← S.takeKid
    let X := fadd (fmul E.k r) negK
    let x ← S.takeKid
    if !X.isContradiction then S.fail "internal error: MIR cut derivation"
    let m ← S.takeKid
    return (⟨keyOf M, #[.id m]⟩, pre.push (.pbc M [.pol E.ops.toList,
      .pol [.id e, .mul r, .id n, .add]] x))

/-- **Elaborate a `pol` step**: its constraint, the kernel operations of its final `pol` step,
and the kernel steps to emit before it. -/
def polOps (S : St) (ops : List AOp) : EM (PVal × Array Step) := do
  let mut st : Array PVal := #[]
  let mut pre : Array Step := #[]
  for op in ops do
    match op with
    | .ref r =>
      let e ← S.entryOf r
      st := st.push ⟨e.key, #[.id e.kid]⟩
    | .lit l => st := st.push ⟨litKey l, #[.lit l]⟩
    | .add =>
      let some b := st.back? | S.fail "pol: empty stack"
      st := st.pop
      let some a := st.back? | S.fail "pol: empty stack"
      st := st.pop.push ⟨fadd a.k b.k, a.ops ++ b.ops |>.push .add⟩
    | _ =>
      let some a := st.back? | S.fail "pol: empty stack"
      st := st.pop
      let a' ← match op with
        | .mul k =>
          if k = 0 then S.trivial
          else pure (⟨fmul a.k k, a.ops.push (.mul k)⟩ : PVal)
        | .div k => if k = 0 then S.fail "pol: division by 0" else
          pure ⟨fdiv a.k k, a.ops.push (.div k)⟩
        | .vdiv k => if k = 0 then S.fail "pol: division by 0" else pure (vdivOps a k)
        | .sat => pure ⟨fsat a.k, a.ops.push .sat⟩
        | .weaken x => pure ⟨fweaken a.k x, a.ops.push (.weaken x)⟩
        | .minus k => pure (lowerOps a k (← S.lowerVar a.c.terms))
        | .nmir k => do
          let (v, p) ← S.mirStep a k false pre
          pre := p
          pure v
        | .vmir k => do
          let (v, p) ← S.mirStep a k true pre
          pre := p
          pure v
        | _ => S.fail "pol: bad operation"
      st := st.push a'
  if st.size != 1 then S.fail "pol: the stack must end with one constraint"
  return (st[0]!, pre)

end St

/-! ### Syntactic implication -/

/-- **Strong syntactic implication** (VeriPB 3.0.2, `PBConstraintGetter::implies`): `t` follows
from `s` by weakening, saturation and adding literal axioms. Both are canonical forms. -/
def implies (s t : Key) : Bool := Id.run do
  if t.degree == 0 then return true
  if (s.terms.foldl (fun a x => a + x.coeff) 0) < s.degree then return true
  let mut cost : ℤ := (t.degree : ℤ) - s.degree
  if cost > 0 then return false
  let tm : Std.HashMap (ℕ × Bool) ℕ :=
    t.terms.foldl (fun m x => m.insert (x.var, x.pos) x.coeff) {}
  for x in s.terms do
    match tm[(x.var, x.pos)]? with
    | some b => if x.coeff > b && b < t.degree then cost := cost + (x.coeff - b)
    | none => cost := cost + x.coeff
    if cost > 0 then return false
  return true

/-- **The derivation of `ia t : s`**: kernel operations deriving the constraint `t` from the
premise `v`, given `implies`: weaken the terms not in `t` and lower the coefficients above those
of `t` (below its degree), lower the degree to that of `t`, saturate, and add literal axioms up
to the coefficients of `t`. -/
def impOps (v : PVal) (t : Key) (x : ℕ) : PVal := Id.run do
  let s := v.k
  let tm : Std.HashMap (ℕ × Bool) ℕ :=
    t.terms.foldl (fun m x => m.insert (x.var, x.pos) x.coeff) {}
  let mut v := v
  if (s.terms.foldl (fun a x => a + x.coeff) 0) < s.degree then
    -- A contradiction: drop its terms, which leaves `0 ≥ k`, `k > 0`.
    for x in s.terms do v := ⟨fweaken v.k x.var, v.ops.push (.weaken x.var)⟩
    v := ⟨fmul v.k (max t.degree 1), v.ops.push (.mul (max t.degree 1))⟩
  else
    for x in s.terms do
      match tm[(x.var, x.pos)]? with
      | some b =>
        if x.coeff > b && b < t.degree then v := addAxioms v [((x.var, !x.pos), x.coeff - b)]
      | none => v := ⟨fweaken v.k x.var, v.ops.push (.weaken x.var)⟩
  let cur := v.k
  if cur.degree > t.degree then v := lowerOps v (cur.degree - t.degree) x
  if t.degree > 0 then v := ⟨fsat v.k, v.ops.push .sat⟩
  let cur := v.k
  let cm : Std.HashMap (ℕ × Bool) ℕ :=
    cur.terms.foldl (fun m x => m.insert (x.var, x.pos) x.coeff) {}
  return addAxioms v (t.terms.toList.filterMap fun x =>
    let a := (cm[(x.var, x.pos)]?).getD 0
    if a < x.coeff then some ((x.var, x.pos), x.coeff - a) else none)

namespace St

/-- The premise of `i` or `ia`: the given one, or a constraint of the database implying the
constraint of canonical form `t`, equal ones first (VeriPB 3.0.2, `check_implication`). -/
def implPremise (S : St) (t : Key) (hint : Option Ref) : EM ℕ := do
  match hint with
  | some r =>
    let i ← S.resolve r
    let e ← S.entry i
    if implies e.key t then return i else S.fail "i/ia: not implied by the given constraint"
  | none =>
    if let some (l, _) := (← S.specs.get)[t]? then
      if let some i := l.back? then return i
    let db ← S.db.get
    for k in [0:db.size - 1] do
      let i := db.size - 1 - k
      let e := db[i]!
      if e.alive && implies e.key t then return i
    S.fail "i/ia: not implied by any constraint"

/-- The constraint of `e t [: r]` and `ea t [: r]`, `t` a canonical form: the one `r` names if it
has the form `t`, else the latest live one with it. -/
def equalPremise (S : St) (t : Key) (hint : Option Ref) : EM ℕ := do
  match hint with
  | some r =>
    let i ← S.resolve r
    let e ← S.entry i
    if e.key != t then S.fail "e: not the same constraint"
    return i
  | none =>
    match (← S.specs.get)[t]? with
    | some (l, _) =>
      match l.back? with
      | some i => return i
      | none => S.fail "e: no such constraint"
    | none => S.fail "e: no such constraint"

/-! ### RUP -/

/-- One round of propagation of the hinted constraints `cs` from the trail `ρ`, the hints that
propagated so far being `out`: the hints at a conflict, or else the trail, the hints, and
whether the trail grew (`ch`). -/
private def setHintsRound : List (Hint × PBConstr) → List (Literal ℕ) → Array Hint → Bool →
    Array Hint ⊕ (List (Literal ℕ) × Array Hint × Bool)
  | [], ρ, out, ch => .inr (ρ, out, ch)
  | (h, d) :: cs, ρ, out, ch =>
    match propagate ρ d with
    | none => .inl (out.push h)
    | some ρ' =>
      if ρ'.length != ρ.length then setHintsRound cs ρ' (out.push h) true
      else setHintsRound cs ρ out ch

/-- Rounds of propagation of the hinted constraints `cs`, at most `fuel`, until a conflict (its
hints) or a round that adds nothing (`none`). -/
private def setHintsLoop (cs : List (Hint × PBConstr)) :
    ℕ → List (Literal ℕ) → Array Hint → Option (Array Hint)
  | 0, _, _ => none
  | fuel + 1, ρ, out =>
    match setHintsRound cs ρ out false with
    | .inl out => some out
    | .inr (ρ, out, ch) => if ch then setHintsLoop cs fuel ρ out else none

/-- The hints of `rup c` with the augmented set annotation `hs` (§5.2.1): propagate the hinted
constraints and `¬c` until a conflict or a fixpoint, and list those that propagated, in order. -/
private def setHints (S : St) (c : PBConstr) (hs : List AHint) : EM (List Hint) := do
  let neg := negateParsed c
  let mut cs : Array (Hint × PBConstr) := #[(.neg, neg)]
  for h in hs do
    match h with
    | .neg => pure ()
    | .ref r =>
      let e ← S.entryOf r
      cs := cs.push (.id e.kid, e.c)
  -- Each round but the last adds a literal of a term to the trail.
  let fuel := (cs.toList.map (·.2.terms.length)).sum + 1
  match setHintsLoop cs.toList fuel [] #[] with
  | some out => return out.toList
  | none => S.fail "rup: the hints do not propagate to a conflict"

/-- The hints of `rup c`. -/
def rupHintsOf (S : St) (c : PBConstr) (hs : Option (List AHint)) : EM (List Hint) := do
  match hs with
  | some hs => S.setHints c hs
  | none =>
    match ← S.engRupHints (negateParsed c) with
    | some h => return h.toList
    | none => S.fail "rup: propagation finds no conflict"

end St

end Cslib.Logic.PL.VeriPB.Elab

end
