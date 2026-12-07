/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula

/-!
# Clean NNF De Morgan formulas for weighted-twig shrinkage

Internal constant-free negation-normal-form tree representation (`NnfFormula`, `ExtFormula`),
sibling-variable cleanliness (`IsClean`, `SibOK`), single-pass structural cleaner (`cleanExt`,
`cleanRestrict1`), and exact semantic/leaf-size conversions (`ofFormula`, `toFormula`) with
canonical `Cslib.Circuits.Formula signature n`, supporting the clean-room rational two-weight twig
potential `μ(F) = 7 * L(F) + 2 * tw(F)` (`Γ = 25 / 16`), after
[Paterson and Zwick, Section 2][PatersonZwick1993].

Unlike the predicate `Cslib.Circuits.Formula.IsNNF`
(`CslibFrontier.Computability.Circuit.Boolean.NegationNormalForm`), `PatersonZwick` keeps a
two-layer syntax separating strictly constant-free `NnfFormula` (no constant constructor) from
top-level constants in `ExtFormula`. This guarantees `1 ≤ F.leafCount` (`nnfFormula_leafCount_pos`)
at every internal subtree by type structure throughout the single-pass sibling-variable cleaner and
the 2-, 3-, and 4-leaf weighted-twig case split without threading `IsConstFree` proof obligations.

## Main definitions

* `Cslib.Circuits.Boolean.PatersonZwick.NnfFormula`,
  `Cslib.Circuits.Boolean.PatersonZwick.ExtFormula`: internal constant-free NNF trees and
  constant-extended trees.
* `Cslib.Circuits.Boolean.PatersonZwick.nnfDual`,
  `Cslib.Circuits.Boolean.PatersonZwick.extDual`: De Morgan duality involutions on NNF and
  extended formulas.
* `Cslib.Circuits.Boolean.PatersonZwick.IsClean`,
  `Cslib.Circuits.Boolean.PatersonZwick.IsCleanExt`: sibling-variable cleanliness predicates.
* `Cslib.Circuits.Boolean.PatersonZwick.cleanExt`,
  `Cslib.Circuits.Boolean.PatersonZwick.cleanRestrict1`: single-pass structural cleaner and
  clean single-variable restriction.
* `Cslib.Circuits.Boolean.PatersonZwick.ofFormula`,
  `Cslib.Circuits.Boolean.PatersonZwick.toFormula`: conversions between canonical De Morgan
  formulas and `ExtFormula`.

## Main results

* `Cslib.Circuits.Boolean.PatersonZwick.cleanExt_spec`: soundness and cleanliness of `cleanExt`.
* `Cslib.Circuits.Boolean.PatersonZwick.cleanRestrict1_eval`,
  `Cslib.Circuits.Boolean.PatersonZwick.cleanRestrict1_clean`,
  `Cslib.Circuits.Boolean.PatersonZwick.cleanRestrict1_occurs`: semantics, cleanliness, and
  variable-occurrence monotonicity of `cleanRestrict1`.
* `Cslib.Circuits.Boolean.PatersonZwick.eval_ofFormula`,
  `Cslib.Circuits.Boolean.PatersonZwick.leafCount_ofFormula_le`,
  `Cslib.Circuits.Boolean.PatersonZwick.eval_toFormula`,
  `Cslib.Circuits.Boolean.PatersonZwick.leafSize_toFormula`: exact correspondence with canonical
  `Cslib.Circuits.Formula`.

## References

* [M. S. Paterson and U. Zwick, *Shrinkage of de Morgan Formulae under
  Restriction*][PatersonZwick1993]
-/

public section

namespace Cslib.Circuits.Boolean.PatersonZwick

/-- Constant-free De Morgan formula in negation normal form (signed literals at leaves). -/
inductive NnfFormula (n : Nat) : Type where
  | var (i : Fin n) : NnfFormula n
  | nvar (i : Fin n) : NnfFormula n
  | and (l r : NnfFormula n) : NnfFormula n
  | or (l r : NnfFormula n) : NnfFormula n

/-- Evaluate a constant-free NNF De Morgan formula on `x : BitString n`. -/
@[expose] def NnfFormula.eval {n : Nat} : NnfFormula n → BitString n → Bool
  | .var i, x => x i
  | .nvar i, x => !(x i)
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

/-- Number of literal leaves of a constant-free NNF De Morgan formula. -/
@[expose] def NnfFormula.leafCount {n : Nat} : NnfFormula n → Nat
  | .var _ => 1
  | .nvar _ => 1
  | .and l r => l.leafCount + r.leafCount
  | .or l r => l.leafCount + r.leafCount

/-- Every `NnfFormula` has at least `1` syntactic leaf. -/
theorem nnfFormula_leafCount_pos {n : Nat} : ∀ F : NnfFormula n, 1 ≤ F.leafCount
  | .var _ => Nat.le_refl 1
  | .nvar _ => Nat.le_refl 1
  | .and l _ => by
    have := nnfFormula_leafCount_pos l
    simp only [NnfFormula.leafCount]; omega
  | .or l _ => by
    have := nnfFormula_leafCount_pos l
    simp only [NnfFormula.leafCount]; omega
/-! ## Extended formulas, smart constructors and literal substitution -/

/-- A De Morgan formula possibly collapsed to a fixed Boolean value (which has `0` leaves). -/
inductive ExtFormula (n : Nat) : Type where
  | const (b : Bool) : ExtFormula n
  | core (F : NnfFormula n) : ExtFormula n

/-- Evaluate an extended formula at `x : BitString n`. -/
def ExtFormula.eval {n : Nat} : ExtFormula n → BitString n → Bool
  | .const b, _ => b
  | .core F, x => F.eval x

@[simp] theorem ExtFormula.eval_const {n : Nat} (b : Bool) (x : BitString n) :
    (ExtFormula.const b).eval x = b := by rfl

@[simp] theorem ExtFormula.eval_core_var {n : Nat} (i : Fin n) (x : BitString n) :
    (ExtFormula.core (.var i)).eval x = x i := by rfl

@[simp] theorem ExtFormula.eval_core_nvar {n : Nat} (i : Fin n) (x : BitString n) :
    (ExtFormula.core (.nvar i)).eval x = !(x i) := by rfl

@[simp] theorem ExtFormula.eval_core_and {n : Nat} (l r : NnfFormula n) (x : BitString n) :
    (ExtFormula.core (.and l r)).eval x =
      ((ExtFormula.core l).eval x && (ExtFormula.core r).eval x) := by rfl

@[simp] theorem ExtFormula.eval_core_or {n : Nat} (l r : NnfFormula n) (x : BitString n) :
    (ExtFormula.core (.or l r)).eval x =
      ((ExtFormula.core l).eval x || (ExtFormula.core r).eval x) := by rfl

/-- Leaf count of an extended formula (`0` on constants). -/
@[expose] def ExtFormula.leafCount {n : Nat} : ExtFormula n → Nat
  | .const _ => 0
  | .core F => F.leafCount

/-- Does variable `i` occur (as a positive or negated literal) in `F`? -/
@[expose] def occurs {n : Nat} (i : Fin n) : NnfFormula n → Bool
  | .var j => decide (j = i)
  | .nvar j => decide (j = i)
  | .and l r => occurs i l || occurs i r
  | .or l r => occurs i l || occurs i r

/-- Boolean check whether variable `i` occurs in `ExtFormula n`. -/
@[expose] def extOccurs {n : Nat} (i : Fin n) : ExtFormula n → Bool
  | .const _ => false
  | .core F => occurs i F

/-- Variable support: every variable occurring in `E` lies in `V`. -/
@[expose] def SupportedOn {n : Nat} (V : List (Fin n)) (E : ExtFormula n) : Prop :=
  ∀ u, extOccurs u E = true → u ∈ V

/-- Value-propagating conjunction (absorbs fixed bits). -/
@[expose] def mkAnd {n : Nat} : ExtFormula n → ExtFormula n → ExtFormula n
  | .const false, _ => .const false
  | .const true, e => e
  | .core _, .const false => .const false
  | .core l, .const true => .core l
  | .core l, .core r => .core (.and l r)

/-- Value-propagating disjunction (absorbs fixed bits). -/
@[expose] def mkOr {n : Nat} : ExtFormula n → ExtFormula n → ExtFormula n
  | .const true, _ => .const true
  | .const false, e => e
  | .core _, .const true => .const true
  | .core l, .const false => .core l
  | .core l, .core r => .core (.or l r)

/-- De Morgan dual of an NNF formula: swaps `.var ↔ .nvar` and `.and ↔ .or`. -/
@[expose] def nnfDual {n : Nat} : NnfFormula n → NnfFormula n
  | .var i => .nvar i
  | .nvar i => .var i
  | .and l r => .or (nnfDual l) (nnfDual r)
  | .or l r => .and (nnfDual l) (nnfDual r)

/-- De Morgan dual of an extended formula: negates constants and dualizes cores. -/
@[expose] def extDual {n : Nat} : ExtFormula n → ExtFormula n
  | .const b => .const (!b)
  | .core F => .core (nnfDual F)

theorem nnfDual_involutive {n : Nat} (F : NnfFormula n) : nnfDual (nnfDual F) = F := by
  induction F with
  | var _ | nvar _ => rfl
  | and _ _ ihl ihr | or _ _ ihl ihr => simp [nnfDual, ihl, ihr]

theorem extDual_involutive {n : Nat} (E : ExtFormula n) : extDual (extDual E) = E := by
  cases E <;> simp [extDual, nnfDual_involutive]

private theorem eval_nnfDual {n : Nat} (F : NnfFormula n) (x : BitString n) :
    (nnfDual F).eval x = !(F.eval x) := by
  induction F with
  | var _ => rfl
  | nvar _ => simp [nnfDual, NnfFormula.eval]
  | and _ _ ihl ihr => simp [nnfDual, NnfFormula.eval, ihl, ihr, Bool.not_and]
  | or _ _ ihl ihr => simp [nnfDual, NnfFormula.eval, ihl, ihr, Bool.not_or]

private theorem eval_extDual {n : Nat} (E : ExtFormula n) (x : BitString n) :
    (extDual E).eval x = !(E.eval x) := by
  cases E with
  | const _ => rfl
  | core F => exact eval_nnfDual F x

theorem leafCount_nnfDual {n : Nat} (F : NnfFormula n) : (nnfDual F).leafCount = F.leafCount := by
  induction F with
  | var _ | nvar _ => rfl
  | and _ _ ihl ihr | or _ _ ihl ihr => simp [nnfDual, NnfFormula.leafCount, ihl, ihr]

theorem leafCount_extDual {n : Nat} (E : ExtFormula n) : (extDual E).leafCount = E.leafCount := by
  cases E <;> simp [extDual, ExtFormula.leafCount, leafCount_nnfDual]

theorem occurs_nnfDual {n : Nat} (i : Fin n) (F : NnfFormula n) :
    occurs i (nnfDual F) = occurs i F := by
  induction F with
  | var _ | nvar _ => rfl
  | and _ _ ihl ihr | or _ _ ihl ihr => simp [nnfDual, occurs, ihl, ihr]

private theorem extOccurs_extDual {n : Nat} (i : Fin n) (E : ExtFormula n) :
    extOccurs i (extDual E) = extOccurs i E := by
  cases E with
  | const _ => rfl
  | core F => exact occurs_nnfDual i F

theorem mkOr_extDual {n : Nat} (El Er : ExtFormula n) :
    mkOr (extDual El) (extDual Er) = extDual (mkAnd El Er) := by
  cases El with
  | const ca => cases ca <;> cases Er <;> rfl
  | core l =>
    cases Er with
    | const cb => cases cb <;> rfl
    | core r => rfl

private theorem mkAnd_extDual {n : Nat} (El Er : ExtFormula n) :
    mkAnd (extDual El) (extDual Er) = extDual (mkOr El Er) := by
  rw [← extDual_involutive (mkAnd ..), ← mkOr_extDual, extDual_involutive, extDual_involutive]

private theorem mkAnd_eval {n : Nat} (a b : ExtFormula n) (x : BitString n) :
    (mkAnd a b).eval x = (a.eval x && b.eval x) := by
  cases a with
  | const ca => cases ca <;> simp [mkAnd, ExtFormula.eval]
  | core l =>
    cases b with
    | const cb => cases cb <;> simp [mkAnd, ExtFormula.eval]
    | core r => simp [mkAnd, ExtFormula.eval, NnfFormula.eval]

private theorem mkOr_eval {n : Nat} (a b : ExtFormula n) (x : BitString n) :
    (mkOr a b).eval x = (a.eval x || b.eval x) := by
  have h := congrArg Bool.not (mkAnd_eval (extDual a) (extDual b) x)
  simpa only [mkAnd_extDual, eval_extDual, Bool.not_not, Bool.not_and] using h

theorem mkAnd_leafCount_le {n : Nat} (a b : ExtFormula n) :
    (mkAnd a b).leafCount ≤ a.leafCount + b.leafCount := by
  cases a with
  | const ca => cases ca <;> simp [mkAnd, ExtFormula.leafCount]
  | core l =>
    cases b with
    | const cb => cases cb <;> simp [mkAnd, ExtFormula.leafCount]
    | core r => simp [mkAnd, ExtFormula.leafCount, NnfFormula.leafCount]

theorem mkOr_leafCount_le {n : Nat} (a b : ExtFormula n) :
    (mkOr a b).leafCount ≤ a.leafCount + b.leafCount := by
  rw [← extDual_involutive a, ← extDual_involutive b, mkOr_extDual]
  simpa only [leafCount_extDual] using mkAnd_leafCount_le (extDual a) (extDual b)

private theorem mkAnd_occurs {n : Nat} (a b : ExtFormula n) (j : Fin n) :
    extOccurs j (mkAnd a b) = true → extOccurs j a = true ∨ extOccurs j b = true := by
  cases a with
  | const ca => cases ca <;> simp [mkAnd, extOccurs]
  | core l =>
    cases b with
    | const cb => cases cb <;> simp [mkAnd, extOccurs]
    | core r => simp [mkAnd, extOccurs, occurs]

private theorem mkOr_occurs {n : Nat} (a b : ExtFormula n) (j : Fin n) :
    extOccurs j (mkOr a b) = true → extOccurs j a = true ∨ extOccurs j b = true := by
  rw [← extDual_involutive a, ← extDual_involutive b, mkOr_extDual]
  simpa only [extOccurs_extDual] using mkAnd_occurs (extDual a) (extDual b) j

private theorem mkAnd_core_core {n : Nat} (l r : NnfFormula n) :
    mkAnd (.core l) (.core r) = .core (.and l r) := rfl

private theorem mkOr_core_core {n : Nat} (l r : NnfFormula n) :
    mkOr (.core l) (.core r) = .core (.or l r) := rfl

/-- A substitution target for one variable: a fixed bit or a (possibly negated) variable. -/
private inductive Lit (m : Nat) : Type where
  | const (b : Bool) : Lit m
  | pos (j : Fin m) : Lit m
  | neg (j : Fin m) : Lit m

/-- Evaluate a substitution literal `Lit m` at `w : BitString m`. -/
private def Lit.eval {m : Nat} : Lit m → BitString m → Bool
  | .const b, _ => b
  | .pos j, w => w j
  | .neg j, w => !(w j)

/-- Complement a substitution literal `Lit m`. -/
private def Lit.negate {m : Nat} : Lit m → Lit m
  | .const b => .const (!b)
  | .pos j => .neg j
  | .neg j => .pos j

/-- Embed a substitution literal into `ExtFormula m`. -/
private def Lit.toExt {m : Nat} : Lit m → ExtFormula m
  | .const b => .const b
  | .pos j => .core (.var j)
  | .neg j => .core (.nvar j)

/-- Variable index of a substitution literal `Lit m`, or `none` on constants. -/
private def Lit.var? {m : Nat} : Lit m → Option (Fin m)
  | .const _ => none
  | .pos j => some j
  | .neg j => some j

private theorem Lit.negate_eval {m : Nat} (L : Lit m) (w : BitString m) : L.negate.eval w =
  !(L.eval w) := by
  cases L <;> simp [Lit.negate, Lit.eval]

private theorem Lit.toExt_eval {m : Nat} (L : Lit m) (w : BitString m) : L.toExt.eval w =
  L.eval w := by
  cases L <;> simp [Lit.toExt, Lit.eval, ExtFormula.eval, NnfFormula.eval]

private theorem Lit.toExt_leafCount_le {m : Nat} (L : Lit m) : L.toExt.leafCount ≤ 1 := by
  cases L <;> simp [Lit.toExt, ExtFormula.leafCount, NnfFormula.leafCount]

private theorem Lit.negate_var? {m : Nat} (L : Lit m) : L.negate.var? = L.var? := by
  cases L <;> rfl

private theorem Lit.toExt_occurs {m : Nat} (L : Lit m) (j : Fin m) :
    extOccurs j L.toExt = true → L.var? = some j := by
  cases L <;> simp [Lit.toExt, extOccurs, occurs, Lit.var?]

/-- Simultaneous literal substitution `x_u ↦ σ u` with fixed-value propagation. -/
private def substF {n m : Nat} (σ : Fin n → Lit m) : NnfFormula n → ExtFormula m
  | .var u => (σ u).toExt
  | .nvar u => (σ u).negate.toExt
  | .and l r => mkAnd (substF σ l) (substF σ r)
  | .or l r => mkOr (substF σ l) (substF σ r)

private theorem substF_eval {n m : Nat} (σ : Fin n → Lit m) (F : NnfFormula n) (w : BitString m) :
    (substF σ F).eval w = F.eval (fun u => (σ u).eval w) := by
  induction F with
  | var u => simp [substF, Lit.toExt_eval, NnfFormula.eval]
  | nvar u => simp [substF, Lit.toExt_eval, Lit.negate_eval, NnfFormula.eval]
  | and l r ihl ihr => simp [substF, mkAnd_eval, ihl, ihr, NnfFormula.eval]
  | or l r ihl ihr => simp [substF, mkOr_eval, ihl, ihr, NnfFormula.eval]

private theorem substF_leafCount_le {n m : Nat} (σ : Fin n → Lit m) (F : NnfFormula n) :
    (substF σ F).leafCount ≤ F.leafCount := by
  induction F with
  | var u => exact Lit.toExt_leafCount_le _
  | nvar u => exact Lit.toExt_leafCount_le _
  | and l r ihl ihr =>
    simp only [substF, NnfFormula.leafCount]
    exact Nat.le_trans (mkAnd_leafCount_le _ _) (Nat.add_le_add ihl ihr)
  | or l r ihl ihr =>
    simp only [substF, NnfFormula.leafCount]
    exact Nat.le_trans (mkOr_leafCount_le _ _) (Nat.add_le_add ihl ihr)

private theorem substF_occurs {n m : Nat} (σ : Fin n → Lit m) (F : NnfFormula n) (j : Fin m) :
    extOccurs j (substF σ F) = true → ∃ u, occurs u F = true ∧ (σ u).var? = some j := by
  induction F with
  | var u =>
    intro h
    exact ⟨u, by simp [occurs], Lit.toExt_occurs _ _ h⟩
  | nvar u =>
    intro h
    have h' := Lit.toExt_occurs _ _ h
    rw [Lit.negate_var?] at h'
    exact ⟨u, by simp [occurs], h'⟩
  | and l r ihl ihr =>
    intro h
    cases mkAnd_occurs _ _ _ h with
    | inl hl =>
      have ⟨u, hu, hv⟩ := ihl hl
      exact ⟨u, by simp [occurs, hu], hv⟩
    | inr hr =>
      have ⟨u, hu, hv⟩ := ihr hr
      exact ⟨u, by simp [occurs, hu], hv⟩
  | or l r ihl ihr =>
    intro h
    cases mkOr_occurs _ _ _ h with
    | inl hl =>
      have ⟨u, hu, hv⟩ := ihl hl
      exact ⟨u, by simp [occurs, hu], hv⟩
    | inr hr =>
      have ⟨u, hu, hv⟩ := ihr hr
      exact ⟨u, by simp [occurs, hu], hv⟩

/-! ## Single-variable restrictions `x_i := b` -/

/-- Single-variable restriction substitution fixing `u = i` to `b`. -/
private def restrictLit {n : Nat} (i : Fin n) (b : Bool) (u : Fin n) : Lit n :=
  if u = i then .const b else .pos u

/-- Restriction `F|_{x_i = b}` with fixed-value propagation. -/
def restrict1 {n : Nat} (i : Fin n) (b : Bool) (F : NnfFormula n) : ExtFormula n :=
  substF (restrictLit i b) F

private theorem restrictLit_eval {n : Nat} (i : Fin n) (b : Bool) (x : BitString n) :
    (fun u => (restrictLit i b u).eval x) = Function.update x i b := by
  funext u
  by_cases hu : u = i
  · subst hu; simp [restrictLit, Lit.eval]
  · simp [restrictLit, hu, Lit.eval]

private theorem restrict1_eval {n : Nat} (i : Fin n) (b : Bool) (F : NnfFormula n)
    (x : BitString n) :
    (restrict1 i b F).eval x = F.eval (Function.update x i b) := by
  unfold restrict1
  rw [substF_eval, restrictLit_eval]

theorem restrict1_leafCount_le {n : Nat} (i : Fin n) (b : Bool) (F : NnfFormula n) :
    (restrict1 i b F).leafCount ≤ F.leafCount :=
  substF_leafCount_le _ F

private theorem restrict1_occurs {n : Nat} (i : Fin n) (b : Bool) (F : NnfFormula n) (j : Fin n) :
    extOccurs j (restrict1 i b F) = true → j ≠ i ∧ occurs j F = true := by
  intro h
  have ⟨u, hu, hv⟩ := substF_occurs _ F j h
  by_cases hui : u = i
  · simp [restrictLit, hui, Lit.var?] at hv
  · simp only [restrictLit, hui, ite_false, Lit.var?, Option.some.injEq] at hv
    subst hv
    exact ⟨hui, hu⟩

theorem restrict1_of_not_occurs {n : Nat} (i : Fin n) (b : Bool) :
    ∀ F : NnfFormula n, occurs i F = false → restrict1 i b F = .core F := by
  intro F
  induction F with
  | var u =>
    intro h
    have hu : u ≠ i := by simpa [occurs] using h
    simp [restrict1, substF, restrictLit, hu, Lit.toExt]
  | nvar u =>
    intro h
    have hu : u ≠ i := by simpa [occurs] using h
    simp [restrict1, substF, restrictLit, hu, Lit.toExt, Lit.negate]
  | and l r ihl ihr =>
    intro h
    simp only [occurs, Bool.or_eq_false_iff] at h
    have hl := ihl h.1
    have hr := ihr h.2
    unfold restrict1 at hl hr ⊢
    simp only [substF, hl, hr, mkAnd_core_core]
  | or l r ihl ihr =>
    intro h
    simp only [occurs, Bool.or_eq_false_iff] at h
    have hl := ihl h.1
    have hr := ihr h.2
    unfold restrict1 at hl hr ⊢
    simp only [substF, hl, hr, mkOr_core_core]

theorem restrict1_and {n : Nat} (i : Fin n) (b : Bool) (l r : NnfFormula n) :
    restrict1 i b (.and l r) = mkAnd (restrict1 i b l) (restrict1 i b r) := by rfl

theorem restrict1_or {n : Nat} (i : Fin n) (b : Bool) (l r : NnfFormula n) :
    restrict1 i b (.or l r) = mkOr (restrict1 i b l) (restrict1 i b r) := by rfl

theorem restrict1_var_self {n : Nat} (i : Fin n) (b : Bool) :
    restrict1 i b (.var i : NnfFormula n) = .const b := by
  simp [restrict1, substF, restrictLit, Lit.toExt]

theorem restrict1_nvar_self {n : Nat} (i : Fin n) (b : Bool) :
    restrict1 i b (.nvar i : NnfFormula n) = .const (!b) := by
  simp [restrict1, substF, restrictLit, Lit.toExt, Lit.negate]

private theorem restrict1_nnfDual {n : Nat} (i : Fin n) (b : Bool) (F : NnfFormula n) :
    restrict1 i b (nnfDual F) = extDual (restrict1 i b F) := by
  induction F with
  | var j =>
    by_cases h : j = i
    · subst h; simp [nnfDual, restrict1_var_self, restrict1_nvar_self, extDual]
    · have h1 : occurs i (.var j) = false := by simp [occurs, h]
      have h2 : occurs i (.nvar j) = false := by simp [occurs, h]
      simp [nnfDual, restrict1_of_not_occurs _ _ _ h1, restrict1_of_not_occurs _ _ _ h2, extDual]
  | nvar j =>
    by_cases h : j = i
    · subst h; simp [nnfDual, restrict1_var_self, restrict1_nvar_self, extDual]
    · have h1 : occurs i (.nvar j) = false := by simp [occurs, h]
      have h2 : occurs i (.var j) = false := by simp [occurs, h]
      simp [nnfDual, restrict1_of_not_occurs _ _ _ h1, restrict1_of_not_occurs _ _ _ h2, extDual]
  | and l r ihl ihr =>
    simp [nnfDual, restrict1_and, restrict1_or, mkOr_extDual, ihl, ihr]
  | or l r ihl ihr =>
    simp [nnfDual, restrict1_and, restrict1_or, mkAnd_extDual, ihl, ihr]

/-! ## Sibling-variable cleanliness and the single-pass structural-fuel cleaner -/

/-- `leafSat? F = some (a, v)` iff `F` is a literal on variable `a` that is true exactly when `x a =
  v`. -/
@[expose] def leafSat? {n : Nat} : NnfFormula n → Option (Fin n × Bool)
  | .var a => some (a, true)
  | .nvar a => some (a, false)
  | .and _ _ => none
  | .or _ _ => none

/-- The variable of a literal leaf (or `none` for gates). -/
@[expose] def leafVar? {n : Nat} : NnfFormula n → Option (Fin n)
  | .var a => some a
  | .nvar a => some a
  | .and _ _ => none
  | .or _ _ => none

theorem leafSat?_some {n : Nat} {F : NnfFormula n} {a : Fin n} {v : Bool}
    (h : leafSat? F = some (a, v)) : (F = .var a ∧ v = true) ∨ (F = .nvar a ∧ v = false) := by
  cases F with
  | var b =>
    simp only [leafSat?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    exact Or.inl ⟨rfl, rfl⟩
  | nvar b =>
    simp only [leafSat?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    exact Or.inr ⟨rfl, rfl⟩
  | and _ _ => simp [leafSat?] at h
  | or _ _ => simp [leafSat?] at h

theorem leafVar?_some {n : Nat} {F : NnfFormula n} {a : Fin n}
    (h : leafVar? F = some a) : F = .var a ∨ F = .nvar a := by
  cases F with
  | var b =>
    simp only [leafVar?, Option.some.injEq] at h
    subst h; exact Or.inl rfl
  | nvar b =>
    simp only [leafVar?, Option.some.injEq] at h
    subst h; exact Or.inr rfl
  | and _ _ => simp [leafVar?] at h
  | or _ _ => simp [leafVar?] at h

theorem leafVar?_of_leafSat? {n : Nat} {F : NnfFormula n} {a : Fin n} {v : Bool}
    (h : leafSat? F = some (a, v)) : leafVar? F = some a := by
  rcases leafSat?_some h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

private theorem leafSat?_eval {n : Nat} {F : NnfFormula n} {a : Fin n} {v : Bool}
    (h : leafSat? F = some (a, v)) (x : BitString n) : F.eval x = true ↔ x a = v := by
  rcases leafSat?_some h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [NnfFormula.eval]
  · simp [NnfFormula.eval]

theorem leafVar?_occurs {n : Nat} {F : NnfFormula n} {a : Fin n} (h : leafVar? F = some a)
    (c : Fin n) : occurs c F = decide (a = c) := by
  rcases leafVar?_some h with rfl | rfl <;> simp [occurs]

/-- Sibling condition: a literal child's variable never occurs in its sibling subtree. -/
@[expose] def SibOK {n : Nat} (l r : NnfFormula n) : Prop :=
  (∀ a, leafVar? l = some a → occurs a r = false) ∧ (∀ a, leafVar? r = some a → occurs a l = false)

/-- Recursive sibling-variable cleanliness: at every binary gate, a literal child's variable does
not occur in its sibling subtree. -/
@[expose] def IsClean {n : Nat} : NnfFormula n → Prop
  | .var _ => True
  | .nvar _ => True
  | .and l r => IsClean l ∧ IsClean r ∧ SibOK l r
  | .or l r => IsClean l ∧ IsClean r ∧ SibOK l r

/-- Cleanliness predicate lifted to `ExtFormula n` (`True` on constants). -/
@[expose] def IsCleanExt {n : Nat} : ExtFormula n → Prop
  | .const _ => True
  | .core F => IsClean F

theorem isClean_of_leafVar? {n : Nat} {F : NnfFormula n} {a : Fin n} (h : leafVar? F = some a) :
    IsClean F := by
  rcases leafVar?_some h with rfl | rfl <;> trivial

theorem leafVar?_nnfDual {n : Nat} (F : NnfFormula n) : leafVar? (nnfDual F) = leafVar? F := by
  cases F <;> rfl

theorem leafSat?_nnfDual {n : Nat} (F : NnfFormula n) :
    leafSat? (nnfDual F) = (leafSat? F).map fun p => (p.1, !p.2) := by
  cases F <;> rfl

theorem isClean_nnfDual {n : Nat} (F : NnfFormula n) : IsClean (nnfDual F) ↔ IsClean F := by
  induction F with
  | var _ | nvar _ => simp [nnfDual, IsClean]
  | and l r ihl ihr | or l r ihl ihr =>
    simp [nnfDual, IsClean, SibOK, ihl, ihr, leafVar?_nnfDual, occurs_nnfDual]

private theorem isCleanExt_extDual {n : Nat} (E : ExtFormula n) :
    IsCleanExt (extDual E) ↔ IsCleanExt E := by
  cases E with
  | const _ => simp [extDual, IsCleanExt]
  | core F => exact isClean_nnfDual F

/-- `E'` is a semantically equivalent, no larger, variable-monotone refinement of `E`. -/
private def Refines {n : Nat} (E E' : ExtFormula n) : Prop :=
  (∀ x, E'.eval x = E.eval x) ∧ E'.leafCount ≤ E.leafCount ∧
    (∀ j, extOccurs j E' = true → extOccurs j E = true)

/-- `E'` is a clean, semantically equivalent, non-expanding, support-monotone refinement of `E`. -/
private def CleanSpec {n : Nat} (E E' : ExtFormula n) : Prop :=
  ((∀ x, E'.eval x = E.eval x) ∧ E'.leafCount ≤ E.leafCount ∧
    (∀ j, extOccurs j E' = true → extOccurs j E = true)) ∧ IsCleanExt E'

private theorem Refines.refl {n : Nat} (E : ExtFormula n) : Refines E E :=
  ⟨fun _ => rfl, Nat.le_refl _, fun _ h => h⟩

private theorem refines_extDual {n : Nat} {E E' : ExtFormula n} (h : Refines E E') :
    Refines (extDual E) (extDual E') :=
  ⟨fun x => by rw [eval_extDual, eval_extDual, h.1 x],
    by simpa only [leafCount_extDual] using h.2.1,
    fun j hj => by simpa only [extOccurs_extDual] using h.2.2 j (by rwa [extOccurs_extDual] at hj)⟩

private theorem cleanSpec_extDual {n : Nat} {E E' : ExtFormula n} (h : CleanSpec E E') :
    CleanSpec (extDual E) (extDual E') :=
  ⟨refines_extDual h.1, (isCleanExt_extDual E').2 h.2⟩

/-- Apply a cleaner to the core part of an extended formula. -/
@[expose] def extApply {n : Nat} (cl : NnfFormula n → ExtFormula n) : ExtFormula n → ExtFormula n
  | .const b => .const b
  | .core G => cl G

private theorem extApply_spec {n : Nat} (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → CleanSpec (.core G) (cl G))
    (E : ExtFormula n) (hE : E.leafCount ≤ f) : CleanSpec E (extApply cl E) := by
  cases E with
  | const b => exact ⟨Refines.refl _, trivial⟩
  | core G => exact hcl G hE

/-- Fix a conjunction of two cleaned children (restricting a literal's variable in its sibling). -/
@[expose] def fixAndCore {n : Nat} (cl : NnfFormula n → ExtFormula n)
    (l r : NnfFormula n) : ExtFormula n :=
  match leafSat? l with
  | some (a, v) =>
    if occurs a r then mkAnd (.core l) (extApply cl (restrict1 a v r)) else .core (.and l r)
  | none =>
    match leafSat? r with
    | some (a, v) =>
      if occurs a l then mkAnd (extApply cl (restrict1 a v l)) (.core r) else .core (.and l r)
    | none => .core (.and l r)

/-- Fix a disjunction of two cleaned children. -/
@[expose] def fixOrCore {n : Nat} (cl : NnfFormula n → ExtFormula n)
    (l r : NnfFormula n) : ExtFormula n :=
  match leafSat? l with
  | some (a, v) =>
    if occurs a r then mkOr (.core l) (extApply cl (restrict1 a (!v) r)) else .core (.or l r)
  | none =>
    match leafSat? r with
    | some (a, v) =>
      if occurs a l then mkOr (extApply cl (restrict1 a (!v) l)) (.core r) else .core (.or l r)
    | none => .core (.or l r)

/-- Clean conjunction combiner on `ExtFormula n`. -/
@[expose] def fixAnd {n : Nat} (cl : NnfFormula n → ExtFormula n) :
    ExtFormula n → ExtFormula n → ExtFormula n
  | .core l, .core r => fixAndCore cl l r
  | .const b, er => mkAnd (.const b) er
  | .core l, .const b => mkAnd (.core l) (.const b)

/-- Clean disjunction combiner on `ExtFormula n`. -/
@[expose] def fixOr {n : Nat} (cl : NnfFormula n → ExtFormula n) :
    ExtFormula n → ExtFormula n → ExtFormula n
  | .core l, .core r => fixOrCore cl l r
  | .const b, er => mkOr (.const b) er
  | .core l, .const b => mkOr (.core l) (.const b)

/-- Single-pass structural-fuel cleaner (fuel `≥ leafCount` suffices). -/
@[expose] def cleanFuel {n : Nat} : Nat → NnfFormula n → ExtFormula n
  | 0, F => .core F
  | _ + 1, .var i => .core (.var i)
  | _ + 1, .nvar i => .core (.nvar i)
  | f + 1, .and l r => fixAnd (cleanFuel f) (cleanFuel f l) (cleanFuel f r)
  | f + 1, .or l r => fixOr (cleanFuel f) (cleanFuel f l) (cleanFuel f r)

/-- Conjugate a core cleaner by De Morgan duality. -/
@[expose] def dualCl {n : Nat} (cl : NnfFormula n → ExtFormula n) (G : NnfFormula n) :
    ExtFormula n :=
  extDual (cl (nnfDual G))

private theorem extApply_dualCl {n : Nat} (cl : NnfFormula n → ExtFormula n) (E : ExtFormula n) :
    extApply (dualCl cl) (extDual E) = extDual (extApply cl E) := by
  cases E with
  | const _ => rfl
  | core G => simp [extApply, dualCl, extDual, nnfDual_involutive]

theorem fixOrCore_eq_extDual_fixAndCore {n : Nat} (cl : NnfFormula n → ExtFormula n)
    (l r : NnfFormula n) :
    fixOrCore cl l r = extDual (fixAndCore (dualCl cl) (nnfDual l) (nnfDual r)) := by
  simp only [fixOrCore, fixAndCore, leafSat?_nnfDual, occurs_nnfDual]
  cases leafSat? l with
  | some p =>
    simp only [Option.map_some]
    split
    · rw [restrict1_nnfDual, extApply_dualCl]
      change _ = extDual (mkAnd (extDual (.core l)) _)
      rw [mkAnd_extDual, extDual_involutive]
    · simp [extDual, nnfDual, nnfDual_involutive]
  | none =>
    simp only [Option.map_none]
    cases leafSat? r with
    | some p =>
      simp only [Option.map_some]
      split
      · rw [restrict1_nnfDual, extApply_dualCl]
        change _ = extDual (mkAnd _ (extDual (.core r)))
        rw [mkAnd_extDual, extDual_involutive]
      · simp [extDual, nnfDual, nnfDual_involutive]
    | none => simp [extDual, nnfDual, nnfDual_involutive]

theorem fixOr_eq_extDual_fixAnd {n : Nat} (cl : NnfFormula n → ExtFormula n)
    (el er : ExtFormula n) :
    fixOr cl el er = extDual (fixAnd (dualCl cl) (extDual el) (extDual er)) := by
  cases el with
  | const ca =>
    cases ca <;> cases er <;> simp [fixOr, fixAnd, mkOr, mkAnd, extDual, nnfDual_involutive]
  | core l =>
    cases er with
    | const cb => cases cb <;> simp [fixOr, fixAnd, mkOr, mkAnd, extDual, nnfDual_involutive]
    | core r => exact fixOrCore_eq_extDual_fixAndCore cl l r

private theorem dualCl_eq_of_comm {n : Nat} {cl : NnfFormula n → ExtFormula n}
    (hcl : ∀ G, cl (nnfDual G) = extDual (cl G)) : dualCl cl = cl := by
  funext G
  simp [dualCl, hcl, extDual_involutive]

private theorem fixOr_extDual {n : Nat} {cl : NnfFormula n → ExtFormula n}
    (hcl : ∀ G, cl (nnfDual G) = extDual (cl G)) (el er : ExtFormula n) :
    fixOr cl (extDual el) (extDual er) = extDual (fixAnd cl el er) := by
  rw [fixOr_eq_extDual_fixAnd, dualCl_eq_of_comm hcl, extDual_involutive, extDual_involutive]

private theorem fixAnd_extDual {n : Nat} {cl : NnfFormula n → ExtFormula n}
    (hcl : ∀ G, cl (nnfDual G) = extDual (cl G)) (el er : ExtFormula n) :
    fixAnd cl (extDual el) (extDual er) = extDual (fixOr cl el er) := by
  rw [← extDual_involutive (fixAnd cl ..), ← fixOr_extDual hcl,
    extDual_involutive, extDual_involutive]

private theorem cleanFuel_nnfDual {n : Nat} (f : Nat) (F : NnfFormula n) :
    cleanFuel f (nnfDual F) = extDual (cleanFuel f F) := by
  induction f generalizing F with
  | zero => rfl
  | succ f ih =>
    cases F with
    | var _ | nvar _ => rfl
    | and l r =>
      simp only [nnfDual, cleanFuel, ih]
      exact fixOr_extDual ih _ _
    | or l r =>
      simp only [nnfDual, cleanFuel, ih]
      exact fixAnd_extDual ih _ _

private theorem and_lit_update {n : Nat} {l : NnfFormula n} {a : Fin n} {v : Bool}
    (hl : leafSat? l = some (a, v)) (g : BitString n → Bool) (x : BitString n) :
    (l.eval x && g (Function.update x a v)) = (l.eval x && g x) := by
  cases hx : l.eval x with
  | false => rfl
  | true =>
    have hxa : x a = v := (leafSat?_eval hl x).mp hx
    rw [← hxa, Function.update_eq_self]

private theorem isCleanExt_mkAnd_litL {n : Nat} {l : NnfFormula n} {a : Fin n}
    (hl : leafVar? l = some a)
    (R : ExtFormula n) (hR : IsCleanExt R) (hno : ∀ j, extOccurs j R = true → j ≠ a) :
    IsCleanExt (mkAnd (.core l) R) := by
  cases R with
  | const c => cases c <;> simp [mkAnd, IsCleanExt, isClean_of_leafVar? hl]
  | core G =>
    simp only [mkAnd_core_core, IsCleanExt, IsClean]
    refine ⟨isClean_of_leafVar? hl, hR, ?_, ?_⟩
    · intro a' ha'
      rw [hl] at ha'
      cases ha'
      cases hGa : occurs a G with
      | false => rfl
      | true => exact absurd rfl (hno a hGa)
    · intro c hc
      have hcG : occurs c G = true := by rw [leafVar?_occurs hc c]; simp
      have hca : c ≠ a := hno c hcG
      rw [leafVar?_occurs hl c]
      simp only [decide_eq_false_iff_not]
      exact fun h => hca h.symm

private theorem isCleanExt_mkAnd_litR {n : Nat} {r : NnfFormula n} {a : Fin n}
    (hr : leafVar? r = some a)
    (L : ExtFormula n) (hL : IsCleanExt L) (hno : ∀ j, extOccurs j L = true → j ≠ a) :
    IsCleanExt (mkAnd L (.core r)) := by
  cases L with
  | const c => cases c <;> simp [mkAnd, IsCleanExt, isClean_of_leafVar? hr]
  | core G =>
    simp only [mkAnd_core_core, IsCleanExt, IsClean]
    refine ⟨hL, isClean_of_leafVar? hr, ?_, ?_⟩
    · intro c hc
      have hcG : occurs c G = true := by rw [leafVar?_occurs hc c]; simp
      have hca : c ≠ a := hno c hcG
      rw [leafVar?_occurs hr c]
      simp only [decide_eq_false_iff_not]
      exact fun h => hca h.symm
    · intro a' ha'
      rw [hr] at ha'
      cases ha'
      cases hGa : occurs a G with
      | false => rfl
      | true => exact absurd rfl (hno a hGa)

/-- If the left literal's variable is absent from `r`, the conjunction/disjunction is clean. -/
theorem sibOK_of_litL_not_occurs {n : Nat} {l r : NnfFormula n} {a : Fin n}
    (hl : leafVar? l = some a) (hocc : occurs a r = false) : SibOK l r := by
  refine ⟨?_, ?_⟩
  · intro a' ha'
    rw [hl] at ha'
    cases ha'
    exact hocc
  · intro c hc
    have hcr : occurs c r = true := by rw [leafVar?_occurs hc c]; simp
    have hca : c ≠ a := fun h => by rw [h, hocc] at hcr; exact Bool.noConfusion hcr
    rw [leafVar?_occurs hl c]
    simp only [decide_eq_false_iff_not]
    exact fun h => hca h.symm

theorem sibOK_of_litR_not_occurs {n : Nat} {l r : NnfFormula n} {a : Fin n}
    (hlnone : leafVar? l = none) (hr : leafVar? r = some a) (hocc : occurs a l = false) :
    SibOK l r := by
  refine ⟨?_, ?_⟩
  · intro a' ha'
    rw [hlnone] at ha'
    cases ha'
  · intro a' ha'
    rw [hr] at ha'
    cases ha'
    exact hocc

private theorem sibOK_of_none {n : Nat} {l r : NnfFormula n}
    (hl : leafVar? l = none) (hr : leafVar? r = none) : SibOK l r := by
  refine ⟨?_, ?_⟩
  · intro a ha; rw [hl] at ha; cases ha
  · intro a ha; rw [hr] at ha; cases ha

theorem leafVar?_eq_none_of_leafSat? {n : Nat} {F : NnfFormula n} (h : leafSat? F = none) :
    leafVar? F = none := by
  cases F <;> simp_all [leafSat?, leafVar?]

private theorem fixAndCore_spec {n : Nat} (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → CleanSpec (.core G) (cl G))
    (l r : NnfFormula n) (hlc : IsClean l) (hrc : IsClean r)
    (hlf : l.leafCount ≤ f) (hrf : r.leafCount ≤ f) :
    CleanSpec (.core (.and l r)) (fixAndCore cl l r) := by
  unfold fixAndCore
  cases hsl : leafSat? l with
  | some p =>
    obtain ⟨a, v⟩ := p
    have hlv : leafVar? l = some a := leafVar?_of_leafSat? hsl
    dsimp only
    cases hocc : occurs a r with
    | true =>
      simp only [ite_true]
      obtain ⟨⟨hRe, hRl, hRo⟩, hRc⟩ := extApply_spec cl f hcl (restrict1 a v r)
        (Nat.le_trans (restrict1_leafCount_le a v r) hrf)
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro x
        rw [mkAnd_eval, hRe x, restrict1_eval]
        simp only [ExtFormula.eval, NnfFormula.eval]
        exact and_lit_update hsl (fun y => r.eval y) x
      · refine Nat.le_trans (mkAnd_leafCount_le _ _) ?_
        change l.leafCount + _ ≤ l.leafCount + r.leafCount
        have := restrict1_leafCount_le a v r
        omega
      · intro j hj
        simp only [extOccurs, occurs, Bool.or_eq_true]
        cases mkAnd_occurs _ _ _ hj with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (restrict1_occurs a v r j (hRo j h)).2
      · exact isCleanExt_mkAnd_litL hlv _ hRc
          (fun j hj => (restrict1_occurs a v r j (hRo j hj)).1)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨Refines.refl _, hlc, hrc, sibOK_of_litL_not_occurs hlv hocc⟩
  | none =>
    have hlnone : leafVar? l = none := leafVar?_eq_none_of_leafSat? hsl
    dsimp only
    cases hsr : leafSat? r with
    | some p =>
      obtain ⟨a, v⟩ := p
      have hrv : leafVar? r = some a := leafVar?_of_leafSat? hsr
      dsimp only
      cases hocc : occurs a l with
      | true =>
        simp only [ite_true]
        obtain ⟨⟨hRe, hRl, hRo⟩, hRc⟩ := extApply_spec cl f hcl (restrict1 a v l)
          (Nat.le_trans (restrict1_leafCount_le a v l) hlf)
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro x
          rw [mkAnd_eval, hRe x, restrict1_eval]
          simp only [ExtFormula.eval, NnfFormula.eval]
          rw [Bool.and_comm, and_lit_update hsr (fun y => l.eval y) x, Bool.and_comm]
        · refine Nat.le_trans (mkAnd_leafCount_le _ _) ?_
          change _ + r.leafCount ≤ l.leafCount + r.leafCount
          have := restrict1_leafCount_le a v l
          omega
        · intro j hj
          simp only [extOccurs, occurs, Bool.or_eq_true]
          cases mkAnd_occurs _ _ _ hj with
          | inl h => exact Or.inl (restrict1_occurs a v l j (hRo j h)).2
          | inr h => exact Or.inr h
        · exact isCleanExt_mkAnd_litR hrv _ hRc
            (fun j hj => (restrict1_occurs a v l j (hRo j hj)).1)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact ⟨Refines.refl _, hlc, hrc, sibOK_of_litR_not_occurs hlnone hrv hocc⟩
    | none =>
      dsimp only
      exact ⟨Refines.refl _, hlc, hrc,
        sibOK_of_none hlnone (leafVar?_eq_none_of_leafSat? hsr)⟩

private theorem Refines.trans {n : Nat} {A B C : ExtFormula n}
    (h1 : Refines A B) (h2 : Refines B C) :
    Refines A C :=
  ⟨fun x => (h2.1 x).trans (h1.1 x), Nat.le_trans h2.2.1 h1.2.1,
    fun j hj => h1.2.2 j (h2.2.2 j hj)⟩

private theorem refines_mkAnd {n : Nat} {l r : NnfFormula n} {el er : ExtFormula n}
    (hl : Refines (.core l) el) (hr : Refines (.core r) er) :
    Refines (.core (.and l r)) (mkAnd el er) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [mkAnd_eval, hl.1 x, hr.1 x]
    rfl
  · refine Nat.le_trans (mkAnd_leafCount_le _ _) ?_
    have h1 := hl.2.1
    have h2 := hr.2.1
    change _ ≤ l.leafCount + r.leafCount
    exact Nat.add_le_add h1 h2
  · intro j hj
    change (occurs j l || occurs j r) = true
    simp only [Bool.or_eq_true]
    cases mkAnd_occurs _ _ _ hj with
    | inl h => exact Or.inl (hl.2.2 j h)
    | inr h => exact Or.inr (hr.2.2 j h)

private theorem fixAnd_spec {n : Nat} (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → CleanSpec (.core G) (cl G))
    (l r : NnfFormula n) (hlf : l.leafCount ≤ f) (hrf : r.leafCount ≤ f)
    (el er : ExtFormula n) (hel : CleanSpec (.core l) el) (her : CleanSpec (.core r) er) :
    CleanSpec (.core (.and l r)) (fixAnd cl el er) := by
  cases el with
  | const b =>
    refine ⟨refines_mkAnd hel.1 her.1, ?_⟩
    cases b
    · trivial
    · exact her.2
  | core l' =>
    cases er with
    | const b =>
      refine ⟨refines_mkAnd hel.1 her.1, ?_⟩
      cases b
      · trivial
      · exact hel.2
    | core r' =>
      have hl' : l'.leafCount ≤ f := Nat.le_trans hel.1.2.1 hlf
      have hr' : r'.leafCount ≤ f := Nat.le_trans her.1.2.1 hrf
      have hspec := fixAndCore_spec cl f hcl l' r' hel.2 her.2 hl' hr'
      exact ⟨Refines.trans (refines_mkAnd hel.1 her.1) hspec.1, hspec.2⟩

private theorem fixOr_spec {n : Nat} (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → CleanSpec (.core G) (cl G))
    (l r : NnfFormula n) (hlf : l.leafCount ≤ f) (hrf : r.leafCount ≤ f)
    (el er : ExtFormula n) (hel : CleanSpec (.core l) el) (her : CleanSpec (.core r) er) :
    CleanSpec (.core (.or l r)) (fixOr cl el er) := by
  have hcl' : ∀ G : NnfFormula n, G.leafCount ≤ f → CleanSpec (.core G) (dualCl cl G) :=
    fun G hG => by
      have h1 := cleanSpec_extDual (hcl (nnfDual G) (by rwa [leafCount_nnfDual]))
      rwa [show extDual (.core (nnfDual G)) = .core G by simp [extDual, nnfDual_involutive]] at h1
  have h := fixAnd_spec (dualCl cl) f hcl' (nnfDual l) (nnfDual r)
    (by rwa [leafCount_nnfDual]) (by rwa [leafCount_nnfDual]) (extDual el) (extDual er)
    (cleanSpec_extDual hel) (cleanSpec_extDual her)
  rw [fixOr_eq_extDual_fixAnd]
  have h2 := cleanSpec_extDual h
  rwa [show extDual (.core (.and (nnfDual l) (nnfDual r))) = .core (.or l r) by
    simp [extDual, nnfDual, nnfDual_involutive]] at h2

/-- The single-pass cleaner is sound: same semantics, no more leaves, no new variables, clean. -/
private theorem cleanFuel_spec {n : Nat} :
    ∀ (f : Nat) (G : NnfFormula n), G.leafCount ≤ f → CleanSpec (.core G) (cleanFuel f G) := by
  intro f
  induction f with
  | zero =>
    intro G hG
    have := nnfFormula_leafCount_pos G
    omega
  | succ f ih =>
    intro G hG
    cases G with
    | var i => exact ⟨Refines.refl _, trivial⟩
    | nvar i => exact ⟨Refines.refl _, trivial⟩
    | and l r =>
      have hl1 := nnfFormula_leafCount_pos l
      have hr1 := nnfFormula_leafCount_pos r
      have hG' : l.leafCount + r.leafCount ≤ f + 1 := hG
      exact fixAnd_spec (cleanFuel f) f ih l r (by omega) (by omega) _ _
        (ih l (by omega)) (ih r (by omega))
    | or l r =>
      have hl1 := nnfFormula_leafCount_pos l
      have hr1 := nnfFormula_leafCount_pos r
      have hG' : l.leafCount + r.leafCount ≤ f + 1 := hG
      exact fixOr_spec (cleanFuel f) f ih l r (by omega) (by omega) _ _
        (ih l (by omega)) (ih r (by omega))

/-- Cleaning with sufficient structural fuel does not increase leaf count. -/
theorem cleanFuel_leafCount_le {n : Nat} (f : Nat) (G : NnfFormula n) (hf : G.leafCount ≤ f) :
    (cleanFuel f G).leafCount ≤ G.leafCount :=
  (cleanFuel_spec f G hf).1.2.1

/-- Clean an extended formula (fuel = its own leaf count). -/
@[expose] def cleanExt {n : Nat} : ExtFormula n → ExtFormula n
  | .const b => .const b
  | .core G => cleanFuel G.leafCount G

theorem cleanExt_extDual {n : Nat} (E : ExtFormula n) :
    cleanExt (extDual E) = extDual (cleanExt E) := by
  cases E with
  | const _ => rfl
  | core G => simp [extDual, cleanExt, leafCount_nnfDual, cleanFuel_nnfDual]

/-- Soundness of `cleanExt`: equivalence, non-increasing leaves/support, and cleanliness. -/
theorem cleanExt_spec {n : Nat} (E : ExtFormula n) :
    ((∀ x, (cleanExt E).eval x = E.eval x) ∧ (cleanExt E).leafCount ≤ E.leafCount ∧
      (∀ j, extOccurs j (cleanExt E) = true → extOccurs j E = true)) ∧ IsCleanExt (cleanExt E) := by
  cases E with
  | const b => exact ⟨Refines.refl _, trivial⟩
  | core G => exact cleanFuel_spec G.leafCount G (Nat.le_refl _)

/-- Restriction lifted to extended formulas. -/
@[expose] def restrictExt {n : Nat} (i : Fin n) (b : Bool) : ExtFormula n → ExtFormula n
  | .const c => .const c
  | .core G => restrict1 i b G

/-- Restrict `x_i := b`, then clean (the Subbotovskaya restriction step). -/
@[expose] def cleanRestrict1 {n : Nat} (i : Fin n) (b : Bool) (E : ExtFormula n) : ExtFormula n :=
  cleanExt (restrictExt i b E)

theorem cleanRestrict1_extDual {n : Nat} (i : Fin n) (b : Bool) (E : ExtFormula n) :
    cleanRestrict1 i b (extDual E) = extDual (cleanRestrict1 i b E) := by
  cases E with
  | const _ => rfl
  | core G =>
    unfold cleanRestrict1 restrictExt
    dsimp only [extDual]
    rw [restrict1_nnfDual, cleanExt_extDual]
    rfl

private theorem restrictExt_eval {n : Nat} (i : Fin n) (b : Bool) (E : ExtFormula n)
    (x : BitString n) :
    (restrictExt i b E).eval x = E.eval (Function.update x i b) := by
  cases E with
  | const c => rfl
  | core G => exact restrict1_eval i b G x

theorem restrictExt_leafCount_le {n : Nat} (i : Fin n) (b : Bool) (E : ExtFormula n) :
    (restrictExt i b E).leafCount ≤ E.leafCount := by
  cases E with
  | const c => exact Nat.le_refl 0
  | core G => exact restrict1_leafCount_le i b G

private theorem restrictExt_occurs {n : Nat} (i : Fin n) (b : Bool) (E : ExtFormula n) (j : Fin n) :
    extOccurs j (restrictExt i b E) = true → j ≠ i ∧ extOccurs j E = true := by
  cases E with
  | const c => intro h; simp [restrictExt, extOccurs] at h
  | core G => exact restrict1_occurs i b G j

/-- Semantics of `cleanRestrict1`: matches updating bit `i` of the input to `b`. -/
theorem cleanRestrict1_eval {n : Nat} (i : Fin n) (b : Bool) (E : ExtFormula n) (x : BitString n) :
    (cleanRestrict1 i b E).eval x = E.eval (Function.update x i b) := by
  unfold cleanRestrict1
  rw [(cleanExt_spec _).1.1 x, restrictExt_eval]

/-- Variables occurring after `cleanRestrict1 i b` differ from `i` and occurred before. -/
theorem cleanRestrict1_occurs {n : Nat} (i : Fin n) (b : Bool) (E : ExtFormula n) (j : Fin n) :
    extOccurs j (cleanRestrict1 i b E) = true → j ≠ i ∧ extOccurs j E = true := fun h =>
  restrictExt_occurs i b E j ((cleanExt_spec _).1.2.2 j h)

/-- Output of `cleanRestrict1` always satisfies `IsCleanExt`. -/
theorem cleanRestrict1_clean {n : Nat} (i : Fin n) (b : Bool) (E : ExtFormula n) :
    IsCleanExt (cleanRestrict1 i b E) :=
  (cleanExt_spec _).2

/-! ### Bridge to canonical `Cslib.Circuits.Formula` -/

/-- Convert a canonical De Morgan `Formula signature n` (negated when `neg = true`) into an
`ExtFormula n` by pushing negations to leaves and propagating constants. -/
def ofFormula {n : Nat} : Formula signature n → Bool → ExtFormula n
  | .input i, false => .core (.var i)
  | .input i, true => .core (.nvar i)
  | .gate (.const c) _, neg => .const (c ^^ neg)
  | .gate .not args, neg => ofFormula (args 0) (!neg)
  | .gate .and args, false => mkAnd (ofFormula (args 0) false) (ofFormula (args 1) false)
  | .gate .and args, true => mkOr (ofFormula (args 0) true) (ofFormula (args 1) true)
  | .gate .or args, false => mkOr (ofFormula (args 0) false) (ofFormula (args 1) false)
  | .gate .or args, true => mkAnd (ofFormula (args 0) true) (ofFormula (args 1) true)

/-- `ofFormula F neg` evaluates to `F.eval interpretation x ^^ neg`. -/
theorem eval_ofFormula {n : Nat} (F : Formula signature n) (neg : Bool) (x : BitString n) :
    (ofFormula F neg).eval x = (F.eval interpretation x ^^ neg) := by
  induction F generalizing neg with
  | input i => cases neg <;> simp [ofFormula, ExtFormula.eval, NnfFormula.eval]
  | gate op args ih =>
    cases op with
    | const c => cases c <;> cases neg <;> rfl
    | not =>
      simp only [ofFormula, Formula.eval_gate, interpretation, ih 0 (!neg)]
      cases (args 0).eval interpretation x <;> cases neg <;> rfl
    | and =>
      cases neg with
      | false =>
        simp only [ofFormula, mkAnd_eval, ih 0 false, ih 1 false, Formula.eval_gate,
          interpretation, Bool.xor_false]
      | true =>
        simp only [ofFormula, mkOr_eval, ih 0 true, ih 1 true, Formula.eval_gate,
          interpretation, Bool.xor_true, Bool.not_and]
    | or =>
      cases neg with
      | false =>
        simp only [ofFormula, mkOr_eval, ih 0 false, ih 1 false, Formula.eval_gate,
          interpretation, Bool.xor_false]
      | true =>
        simp only [ofFormula, mkAnd_eval, ih 0 true, ih 1 true, Formula.eval_gate,
          interpretation, Bool.xor_true, Bool.not_or]

/-- Converting a canonical De Morgan formula via `ofFormula` does not increase leaf count. -/
theorem leafCount_ofFormula_le {n : Nat} (F : Formula signature n) (neg : Bool) :
    (ofFormula F neg).leafCount ≤ F.leafSize := by
  induction F generalizing neg with
  | input i => cases neg <;> simp [ofFormula, ExtFormula.leafCount, NnfFormula.leafCount]
  | gate op args ih =>
    cases op with
    | const c => simp [ofFormula, ExtFormula.leafCount]
    | not =>
      simp only [ofFormula, Formula.leafSize_gate, Fin.sum_univ_one]
      exact ih 0 (!neg)
    | and =>
      simp only [Formula.leafSize_gate, Fin.sum_univ_two]
      cases neg with
      | false => exact (mkAnd_leafCount_le _ _).trans (Nat.add_le_add (ih 0 false) (ih 1 false))
      | true => exact (mkOr_leafCount_le _ _).trans (Nat.add_le_add (ih 0 true) (ih 1 true))
    | or =>
      simp only [Formula.leafSize_gate, Fin.sum_univ_two]
      cases neg with
      | false => exact (mkOr_leafCount_le _ _).trans (Nat.add_le_add (ih 0 false) (ih 1 false))
      | true => exact (mkAnd_leafCount_le _ _).trans (Nat.add_le_add (ih 0 true) (ih 1 true))

/-- Convert a constant-free NNF formula back to a canonical De Morgan `Formula signature n`. -/
private def toFormulaCore {n : Nat} : NnfFormula n → Formula signature n
  | .var i => Formula.input i
  | .nvar i => (Formula.input i).not
  | .and l r => (toFormulaCore l).and (toFormulaCore r)
  | .or l r => (toFormulaCore l).or (toFormulaCore r)

/-- Convert an `ExtFormula n` back to a canonical De Morgan `Formula signature n`. -/
def toFormula {n : Nat} : ExtFormula n → Formula signature n
  | .const b => .const b
  | .core F => toFormulaCore F

private theorem eval_toFormulaCore {n : Nat} (F : NnfFormula n) (x : BitString n) :
    (toFormulaCore F).eval interpretation x = F.eval x := by
  induction F with
  | var _ => rfl
  | nvar _ => rfl
  | and _ _ ihl ihr => simp only [toFormulaCore, Formula.eval_and, NnfFormula.eval, ihl, ihr]
  | or _ _ ihl ihr => simp only [toFormulaCore, Formula.eval_or, NnfFormula.eval, ihl, ihr]

/-- `toFormula E` computes the same Boolean function as `E`. -/
theorem eval_toFormula {n : Nat} (E : ExtFormula n) (x : BitString n) :
    (toFormula E).eval interpretation x = E.eval x := by
  cases E with
  | const _ => rfl
  | core F => exact eval_toFormulaCore F x

private theorem leafSize_toFormulaCore {n : Nat} (F : NnfFormula n) :
    (toFormulaCore F).leafSize = F.leafCount := by
  induction F with
  | var _ => rfl
  | nvar _ => exact Formula.leafSize_not _
  | and _ _ ihl ihr =>
    simp only [toFormulaCore, Formula.leafSize_and, NnfFormula.leafCount, ihl, ihr]
  | or _ _ ihl ihr =>
    simp only [toFormulaCore, Formula.leafSize_or, NnfFormula.leafCount, ihl, ihr]

/-- `toFormula E` has leaf size equal to `E.leafCount`. -/
theorem leafSize_toFormula {n : Nat} (E : ExtFormula n) :
    (toFormula E).leafSize = E.leafCount := by
  cases E with
  | const _ => rfl
  | core F => exact leafSize_toFormulaCore F

end Cslib.Circuits.Boolean.PatersonZwick
