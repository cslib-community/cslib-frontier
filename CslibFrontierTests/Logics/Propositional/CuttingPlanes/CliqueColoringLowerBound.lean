/-
Copyright (c) 2026 Michael Amir, Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Alexey Cherepanov
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoringLowerBound
import CslibFrontier.Logics.Propositional.CuttingPlanes.Resolution

set_option linter.privateModule false

/-!
# Tests for `CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoringLowerBound`

Concrete witnesses exercising:

* `IsProof.exists_monRealDAG_int` on an explicit cutting planes refutation over an infinite private
  variable type `Y = ℕ` using `hyp`, `nonneg`, `add`, `smul`, and rounded `div`, witnessing strict
  separation between a `ΓA`-extendible input and a `ΓB`-extendible input;
* paired non-vacuity and nontrivial lower bound (`16 ≤ s`) for
  `two_pow_le_of_refutableInSize_cliqueColoring` at `t = 1`;
* instantiation of `not_exists_polynomiallyBounded_refutableInSize_cliqueColoring` against the
  cubic bound `m ^ 3`.
-/

namespace CslibFrontierTests.CuttingPlanesCliqueColoringLowerBound

open Cslib Cslib.BitString.Graph Cslib.Logic.PL Cslib.Logic.PL.CuttingPlanes

/-- Concrete unrestricted-weight interpolation witness over infinite `Y = ℕ` exercising `hyp`
(both unit and zero shared support in `ΓA`, and `ΓB`), `nonneg`, `add`, `smul` (`3`), and rounded
`div` (`5`, rounding `⌈3 / 5⌉ = 1`): produces a `MonRealDAG 1 ℤ` of size at most `10` strictly
separating `![true]` (`0 ≤ D.eval ![true]`) from `![false]` (`D.eval ![false] < 0`). -/
example :
    ∃ D : MonRealDAG 1 ℤ, D.size ≤ 10 ∧ 0 ≤ D.eval ![true] ∧ D.eval ![false] < 0 := by
  let E₁ : Ineq (Fin 1 ⊕ ℕ) :=
    Ineq.nonneg (.inl 0) + Ineq.nonneg (.inr 0) + Ineq.contra
  let E₂ : Ineq (Fin 1 ⊕ ℕ) := Ineq.leOne (.inr 0) + Ineq.contra
  let F : Ineq (Fin 1 ⊕ Unit) :=
    Ineq.leOne (.inl 0) + Ineq.leOne (.inr ()) + (2 : ℕ) • Ineq.contra
  let ΓA : Set (Ineq (Fin 1 ⊕ ℕ)) := {E₁, E₂}
  let ΓB : Set (Ineq (Fin 1 ⊕ Unit)) := {F}
  let Γ := Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪ Ineq.relabel (Sum.map id Sum.inr) '' ΓB
  let L₁ : Ineq (Fin 1 ⊕ (ℕ ⊕ Unit)) := E₁.relabel (Sum.map id Sum.inl)
  let L₂ : Ineq (Fin 1 ⊕ (ℕ ⊕ Unit)) := E₂.relabel (Sum.map id Sum.inl)
  let L₃ : Ineq (Fin 1 ⊕ (ℕ ⊕ Unit)) := F.relabel (Sum.map id Sum.inr)
  let L₄ : Ineq (Fin 1 ⊕ (ℕ ⊕ Unit)) := Ineq.nonneg (.inr (.inr ()))
  let L₅ := L₁ + L₂
  let L₆ := L₃ + L₄
  let L₇ := (3 : ℕ) • L₅
  let L₈ := (3 : ℕ) • L₆
  let L₉ := L₇ + L₈
  have hL₉_coeff : L₉.coeff = 0 := by
    simp only [L₉, L₇, L₈, L₅, L₆, L₁, L₂, L₃, L₄, E₁, E₂, F, Ineq.relabel_add, Ineq.relabel_nsmul,
      Ineq.relabel_nonneg, Ineq.relabel_leOne, Ineq.relabel_contra, Ineq.coeff_add,
      Ineq.coeff_nsmul, Ineq.coeff_nonneg, Ineq.coeff_leOne, Ineq.coeff_contra, add_zero,
      smul_zero, Sum.map_inl, Sum.map_inr, id_eq, Finsupp.single_neg]
    abel
  have hdiv_eq : L₉.div 5 = Ineq.contra := by
    ext v
    · simp [Ineq.coeff_div, hL₉_coeff]
    · simp [L₉, L₇, L₈, L₅, L₆, L₁, L₂, L₃, L₄, E₁, E₂, F, Ineq.bound_div]
  have hdvd : ∀ v, (5 : ℤ) ∣ L₉.coeff v := by
    intro v
    rw [hL₉_coeff]
    exact dvd_zero _
  have hproof : IsProof Γ [L₉.div 5, L₉, L₈, L₇, L₆, L₅, L₄, L₃, L₂, L₁] := by
    refine (((((((((IsProof.nil.hyp (Or.inl ⟨E₁, Or.inl rfl, rfl⟩)).hyp
      (Or.inl ⟨E₂, Or.inr rfl, rfl⟩)).hyp
      (Or.inr ⟨F, rfl, rfl⟩)).nonneg _).add
      (by simp) (by simp)).add
      (by simp) (by simp [L₄])).smul 3 (by decide)
      (by simp [L₅])).smul 3 (by decide)
      (by simp [L₆])).add
      (by simp [L₇]) (by simp [L₈])).div 5 (by decide) hdvd (by simp [L₉])
  have hpos : ∀ E ∈ ΓA, ∀ i : Fin 1, 0 ≤ E.coeff (.inl i) := by
    rintro E (rfl | rfl) i
    · fin_cases i
      simp [E₁]
    · simp [E₂]
  have hunit : ∀ E ∈ ΓA, ∀ i₁ i₂ : Fin 1,
      E.coeff (.inl i₁) ≠ 0 → E.coeff (.inl i₂) ≠ 0 → i₁ = i₂ :=
    fun _ _ i₁ i₂ _ _ => Subsingleton.elim i₁ i₂
  obtain ⟨D, hsz, hA, hB⟩ := hproof.exists_monRealDAG_int
    (hdiv_eq ▸ List.mem_cons_self) hpos hunit
  have hcontra : ∀ {V : Type} (σ : V → Bool), (Ineq.contra : Ineq V).lhs σ = 0 := fun _ => by
    simp [Ineq.lhs_eq_finsuppSum]
  have hleOne : ∀ {V : Type} (σ : V → Bool) (v : V), (Ineq.leOne v).lhs σ = -(σ v).toInt :=
    fun σ v => by rw [Ineq.leOne, Ineq.lhs_mk_single, neg_one_mul]
  refine ⟨D, hsz, hA ![true] (fun _ => false) ?_, ?_⟩
  · rintro E (rfl | rfl)
    · simp [E₁, Ineq.Holds, Ineq.nonneg, hcontra]
    · simp [E₂, Ineq.Holds, hleOne, hcontra]
  · have hnot := hB ![false] (fun _ => false) (by
      rintro _ rfl
      simp [F, Ineq.Holds, hleOne, hcontra])
    omega

/-- Paired non-vacuity and nontrivial lower bound at `t = 1`: `(CNF.cliqueColoring (rpN 1)
(rpK 1) (rpK 1 - 1)).toIneqs` admits a finite-size cutting planes refutation, and every refutation
size `s` satisfies `16 ≤ s`. -/
example :
    ∃ s, RefutableInSize (CNF.cliqueColoring (rpN 1) (rpK 1) (rpK 1 - 1)).toIneqs s ∧ 16 ≤ s := by
  have hk : rpK 1 - 1 < rpK 1 := by decide
  obtain ⟨s, hs⟩ := exists_refutableInSize_iff_not_satisfiable.2
    (CNF.not_satisfiable_cliqueColoring hk)
  exact ⟨s, hs, two_pow_le_of_refutableInSize_cliqueColoring le_rfl hs⟩

/-- No cubic bound `edgeCount (rpN t) ^ 3` upper-bounds cutting planes refutation size for
`CNF.cliqueColoring (rpN t) (rpK t) (rpK t - 1)`. -/
example :
    ¬ ∀ t ≥ 1, RefutableInSize (CNF.cliqueColoring (rpN t) (rpK t) (rpK t - 1)).toIneqs
      (edgeCount (rpN t) ^ 3) := fun h =>
  not_exists_polynomiallyBounded_refutableInSize_cliqueColoring
    ⟨fun m => m ^ 3, ⟨3, Filter.Eventually.of_forall fun _ => le_rfl⟩, h⟩

end CslibFrontierTests.CuttingPlanesCliqueColoringLowerBound
