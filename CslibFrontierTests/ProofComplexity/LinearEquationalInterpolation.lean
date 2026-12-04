/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Logics.Propositional.LinearEquationalCalculus.Interpolation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Tests: interpolation for the linear equational calculus

Over `𝔽₃`, with shared variables `x₀`, `x₁`, the systems `A = {x₀ + x₁ + y = 2, y = 0}` and
`B = {x₀ + x₁ + z = 0, z = 0}` force `x₀ = x₁ = 1` and `x₀ = x₁ = 0` on 0/1 assignments. An
eleven-line refutation gives, by `LinearEquationalCalculus.exists_circuit` with `t = 3`, a circuit
with at most `(11 · 2 ^ 6 + 1) · 2 ^ 7 = 90240` gates separating `x = (1, 1)` from `x = (0, 0)`.
Every line has communication complexity at most `3`, so
`IsSemanticRefutation.exists_circuit_of_commComplexity_le` applies as well.
-/

namespace CslibFrontierTests.LinearEquationalInterpolation

open Cslib Cslib.Circuits Cslib.Logic.PL Cslib.Logic.PL.LinearEquationalCalculus
  Cslib.Logic.PL.SemanticDerivation

/-- `x₀ + x₁ + w = 2`, over the shared variables and one private variable `w`. -/
private noncomputable def sumTwo : LinearEquation (ZMod 3) (Fin 2 ⊕ Unit) :=
  ⟨.single (.inl 0) 1 + .single (.inl 1) 1 + .single (.inr ()) 1, 2⟩

/-- `x₀ + x₁ + w = 0`. -/
private noncomputable def sumZero : LinearEquation (ZMod 3) (Fin 2 ⊕ Unit) :=
  ⟨.single (.inl 0) 1 + .single (.inl 1) 1 + .single (.inr ()) 1, 0⟩

/-- `w = 0`. -/
private noncomputable def privZero : LinearEquation (ZMod 3) (Fin 2 ⊕ Unit) :=
  ⟨.single (.inr ()) 1, 0⟩

private abbrev Var := Fin 2 ⊕ (Unit ⊕ Unit)

private noncomputable def l₁ : LinearEquation (ZMod 3) Var := sumTwo.relabel (Sum.map id Sum.inl)
private noncomputable def l₂ : LinearEquation (ZMod 3) Var := privZero.relabel (Sum.map id Sum.inl)
private noncomputable def l₃ : LinearEquation (ZMod 3) Var := (2 : ZMod 3) • l₂
private noncomputable def l₄ : LinearEquation (ZMod 3) Var := l₁ + l₃
private noncomputable def l₅ : LinearEquation (ZMod 3) Var := sumZero.relabel (Sum.map id Sum.inr)
private noncomputable def l₆ : LinearEquation (ZMod 3) Var := privZero.relabel (Sum.map id Sum.inr)
private noncomputable def l₇ : LinearEquation (ZMod 3) Var := (2 : ZMod 3) • l₆
private noncomputable def l₈ : LinearEquation (ZMod 3) Var := l₅ + l₇
private noncomputable def l₉ : LinearEquation (ZMod 3) Var := (2 : ZMod 3) • l₈
private noncomputable def l₁₀ : LinearEquation (ZMod 3) Var := l₄ + l₉
private noncomputable def l₁₁ : LinearEquation (ZMod 3) Var := (2 : ZMod 3) • l₁₀

/-- The refutation, newest line first. -/
private noncomputable def refutation : List (LinearEquation (ZMod 3) Var) :=
  [l₁₁, l₁₀, l₉, l₈, l₇, l₆, l₅, l₄, l₃, l₂, l₁]

/-- The equations of `A` and `B`, renamed into all variables. -/
private noncomputable abbrev hyps : Set (LinearEquation (ZMod 3) Var) :=
  LinearEquation.relabel (Sum.map id Sum.inl) '' {sumTwo, privZero} ∪
    LinearEquation.relabel (Sum.map id Sum.inr) '' {sumZero, privZero}

private theorem add_line {ls} (h : LineProof (rules (ZMod 3) Var) hyps ls) (E F) (hE : E ∈ ls)
    (hF : F ∈ ls) : LineProof (rules (ZMod 3) Var) hyps ((E + F) :: ls) :=
  h.step (r := ⟨[E, F], E + F⟩) (Or.inl ⟨E, F, rfl⟩) (by simp [hE, hF])

private theorem double_line {ls} (h : LineProof (rules (ZMod 3) Var) hyps ls) (E) (hE : E ∈ ls) :
    LineProof (rules (ZMod 3) Var) hyps (((2 : ZMod 3) • E) :: ls) :=
  h.step (r := ⟨[E], (2 : ZMod 3) • E⟩) (Or.inr ⟨E, 2, rfl⟩) (by simp [hE])

private theorem isProof_refutation : LineProof (rules (ZMod 3) Var) hyps refutation := by
  have h₁ : LineProof (rules (ZMod 3) Var) hyps [l₁] :=
    LineProof.nil.hyp (Or.inl ⟨sumTwo, Or.inl rfl, rfl⟩)
  have h₂ : LineProof (rules (ZMod 3) Var) hyps [l₂, l₁] :=
    h₁.hyp (Or.inl ⟨privZero, Or.inr rfl, rfl⟩)
  have h₃ : LineProof (rules (ZMod 3) Var) hyps [l₃, l₂, l₁] := double_line h₂ l₂ (by simp)
  have h₄ : LineProof (rules (ZMod 3) Var) hyps [l₄, l₃, l₂, l₁] :=
    add_line h₃ l₁ l₃ (by simp) (by simp)
  have h₅ : LineProof (rules (ZMod 3) Var) hyps [l₅, l₄, l₃, l₂, l₁] :=
    h₄.hyp (Or.inr ⟨sumZero, Or.inl rfl, rfl⟩)
  have h₆ : LineProof (rules (ZMod 3) Var) hyps [l₆, l₅, l₄, l₃, l₂, l₁] :=
    h₅.hyp (Or.inr ⟨privZero, Or.inr rfl, rfl⟩)
  have h₇ : LineProof (rules (ZMod 3) Var) hyps [l₇, l₆, l₅, l₄, l₃, l₂, l₁] :=
    double_line h₆ l₆ (by simp)
  have h₈ : LineProof (rules (ZMod 3) Var) hyps [l₈, l₇, l₆, l₅, l₄, l₃, l₂, l₁] :=
    add_line h₇ l₅ l₇ (by simp) (by simp)
  have h₉ : LineProof (rules (ZMod 3) Var) hyps [l₉, l₈, l₇, l₆, l₅, l₄, l₃, l₂, l₁] :=
    double_line h₈ l₈ (by simp)
  have h₁₀ : LineProof (rules (ZMod 3) Var) hyps [l₁₀, l₉, l₈, l₇, l₆, l₅, l₄, l₃, l₂, l₁] :=
    add_line h₉ l₄ l₉ (by simp) (by simp)
  exact double_line h₁₀ l₁₀ (by simp)

private theorem l₁₁_eq : l₁₁ = LinearEquation.contra := by
  refine LinearEquation.ext (Finsupp.ext fun v => ?_) ?_
  · rcases v with i | u | u
    on_goal 1 => fin_cases i
    all_goals
      simp +decide [l₁₁, l₁₀, l₉, l₈, l₇, l₆, l₅, l₄, l₃, l₂, l₁, sumTwo, sumZero, privZero,
        LinearEquation.relabel, LinearEquation.contra, Finsupp.mapDomain_add,
        Finsupp.mapDomain_single]
  · decide

private theorem contra_mem_refutation : LinearEquation.contra ∈ refutation :=
  l₁₁_eq ▸ List.mem_cons_self

private theorem holds_iff (E : LinearEquation (ZMod 3) (Fin 2 ⊕ Unit)) (u : Fin 2 → Bool)
    (w : Bool) : E.Holds (Sum.elim u fun _ => w) ↔
      E.coeff (.inl 0) * (u 0).toNat + E.coeff (.inl 1) * (u 1).toNat +
        E.coeff (.inr ()) * w.toNat = E.rhs := by
  rw [LinearEquation.Holds, LinearEquation.lhs_eq_finsuppSum,
    Finsupp.sum_fintype _ _ fun _ => zero_mul _]
  simp [Fintype.sum_sum_type, Fin.sum_univ_two]

/-- `x = (1, 1)` extends to a model of `A`. -/
private theorem holds_A : ∀ E ∈ ({sumTwo, privZero} : Set _),
    E.Holds (Sum.elim ![true, true] fun _ : Unit => false) := by
  rintro E (rfl | rfl) <;> rw [holds_iff] <;> simp +decide [sumTwo, privZero]

/-- `x = (0, 0)` extends to a model of `B`. -/
private theorem holds_B : ∀ E ∈ ({sumZero, privZero} : Set _),
    E.Holds (Sum.elim ![false, false] fun _ : Unit => false) := by
  rintro E (rfl | rfl) <;> rw [holds_iff] <;> simp [sumZero, privZero]

/-- The interpolant of the refutation, from Theorem 6.3. -/
example : ∃ C : Circuit Boolean.signature 2 1, C.size ≤ 90240 ∧
    C.eval Boolean.interpretation ![true, true] 0 = true ∧
    C.eval Boolean.interpretation ![false, false] 0 = false := by
  obtain ⟨C, hsize, hU, hV⟩ :=
    exists_circuit isProof_refutation contra_mem_refutation (t := 3) (by decide)
  exact ⟨C, hsize.trans (by simp [refutation]), hU _ _ holds_A, hV _ _ holds_B⟩

/-- Every line has communication complexity at most `3`, so the general theorem applies too. -/
example : ∃ C : Circuit Boolean.signature 2 1,
    C.size ≤ (refutation.reverse.length * 2 ^ (2 * 3) + 1) * 2 ^ (2 * 3 + 1) ∧
    (∀ u q, (u, q) ∈ Models ((fun E => {σ | E.Holds σ}) '' {sumTwo, privZero}) →
      C.eval Boolean.interpretation u 0 = true) ∧
    ∀ v r, (v, r) ∈ Models ((fun E => {σ | E.Holds σ}) '' {sumZero, privZero}) →
      C.eval Boolean.interpretation v 0 = false :=
  (isSemanticRefutation isProof_refutation
    contra_mem_refutation).exists_circuit_of_commComplexity_le
      fun _ => (LinearEquation.commComplexity_setOf_holds_le _).trans (Nat.cast_le.2 (by decide))

end CslibFrontierTests.LinearEquationalInterpolation
