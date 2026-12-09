/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.TwoAdicFourierCollision
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for Fourier `2`-Adic Collision Lower Bound on `ℤ` -/

public section

namespace CslibFrontierTests.Foundations.Combinatorics.TwoAdicFourierCollision

open Cslib.Combinatorics Finset

/-- Concrete parameter sanity check at `W = 2`: `twoAdicDelta 2 = 1 / 40`. -/
example : twoAdicDelta 2 = 1 / 40 := by
  unfold twoAdicDelta; norm_num

/-- Non-degenerate finite empirical collision check (`m₁ = 1, m₂ = 1`) on `[-2, 2]` with
nonzero elements `{2, -1}` (`v₂(2) = 1 > v₂(-1) = 0`) and empirical weight `1/2` each. -/
example :
    empCountWeight (Finset.univ : Finset (Fin 2)) ![2, -1] 2 = 1 / 2 ∧
    empCountWeight (Finset.univ : Finset (Fin 2)) ![2, -1] (-1) = 1 / 2 ∧
    ∑ a ∈ Icc (-2 : ℤ) 2, empCountWeight (Finset.univ : Finset (Fin 2)) ![2, -1] a = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold empCountWeight
    rw [show #{t ∈ (Finset.univ : Finset (Fin 2)) | ![2, -1] t = 2} = 1 from by decide]
    norm_num
  · unfold empCountWeight
    rw [show #{t ∈ (Finset.univ : Finset (Fin 2)) | ![2, -1] t = -1} = 1 from by decide]
    norm_num
  · exact sum_empCountWeight (A := Finset.univ) Finset.univ_nonempty (W := 2) (v := ![2, -1])
      (fun t _ => by fin_cases t <;> decide)

/-- Non-degenerate pushforward check at `W = 1, m₁ = 1, m₂ = 1` comparing direct count against
`twoAdicCollisionProb` (`Pr[σ₀ v₀ + τ₀ v₁ = 0]` for `v = ![1, -1]` is `1/2`). -/
example :
    twoAdicCollisionProb
      (empCountWeight (Finset.univ : Finset (Fin 2)) ![1, -1])
      (empCountWeight (Finset.univ : Finset (Fin 2)) ![1, -1]) 1 1 1 = 1 / 2 := by
  rw [← twoAdicCollisionProb_emp (A₁ := (Finset.univ : Finset (Fin 2)))
    (A₂ := (Finset.univ : Finset (Fin 2))) Finset.univ_nonempty Finset.univ_nonempty
    (W := 1) (m₁ := 1) (m₂ := 1) (v₁ := ![1, -1]) (v₂ := ![1, -1])
    (fun t _ => by fin_cases t <;> decide) (fun t _ => by fin_cases t <;> decide)]
  let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
    ⟨fun x _ => x, fun f => f 0, fun _ => rfl, fun f => funext fun i => by fin_cases i; rfl⟩
  let eB : Bool ≃ (Fin 1 → Bool) :=
    ⟨fun b _ => b, fun f => f 0, fun _ => rfl, fun f => funext fun i => by fin_cases i; rfl⟩
  have hrw : (∑ x : Fin 1 → Fin 2, ∑ y : Fin 1 → Fin 2, ∑ σ : Fin 1 → Bool, ∑ τ : Fin 1 → Bool,
      if (∑ i, signedInt (σ i) (![1, -1] (x i))) +
          (∑ j, signedInt (τ j) (![1, -1] (y j))) = 0 then (1 : ℝ) else 0) =
      ∑ x : Fin 2, ∑ y : Fin 2, ∑ σ : Bool, ∑ τ : Bool,
        if signedInt σ (![1, -1] x) + signedInt τ (![1, -1] y) = 0 then (1 : ℝ) else 0 := by
    rw [← e.sum_comp]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [← e.sum_comp]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [← eB.sum_comp]; refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← eB.sum_comp]; refine Finset.sum_congr rfl fun τ _ => ?_
    simp [e, eB]
  change (∑ x : Fin 1 → Fin 2, ∑ y : Fin 1 → Fin 2, ∑ σ : Fin 1 → Bool, ∑ τ : Fin 1 → Bool,
      if (∑ i, signedInt (σ i) (![1, -1] (x i))) +
          (∑ j, signedInt (τ j) (![1, -1] (y j))) = 0 then (1 : ℝ) else 0) / _ = 1 / 2
  have hnat : (∑ x : Fin 2, ∑ y : Fin 2, ∑ σ : Bool, ∑ τ : Bool,
      if signedInt σ (![1, -1] x) + signedInt τ (![1, -1] y) = 0 then (1 : ℕ) else 0) = 8 := by
    decide
  have hcast : (∑ x : Fin 2, ∑ y : Fin 2, ∑ σ : Bool, ∑ τ : Bool,
      if signedInt σ (![1, -1] x) + signedInt τ (![1, -1] y) = 0 then (1 : ℝ) else 0) = 8 := by
    exact_mod_cast hnat
  rw [hrw, hcast]; norm_num

/-- Non-degenerate collision lower bound check at `W = 1` over `A₁ = {1}`, `A₂ = {-1}`:
matching `2`-adic valuation `v₂(1) = v₂(-1) = 0` at `m₂ = 2 * twoAdicM 1 + 1` gives
`1 / (12 * π * √(twoAdicM 1)) ≤ twoAdicCollisionProb ...`. -/
example :
    let v₁ : Unit → ℤ := fun _ => 1
    let v₂ : Unit → ℤ := fun _ => -1
    let A : Finset Unit := {()}
    1 / (12 * Real.pi * (1 : ℝ) * Real.sqrt (twoAdicM 1)) ≤
      twoAdicCollisionProb (empCountWeight A v₁) (empCountWeight A v₂)
        1 (2 * twoAdicM 1 + 1) (2 * twoAdicM 1 + 1) := by
  intro v₁ v₂ A
  simpa using twoAdicCollisionProb_ge (W := 1) (m₂ := 2 * twoAdicM 1 + 1) le_rfl
    (empCountWeight_nonneg A v₁) (empCountWeight_nonneg A v₂)
    (sum_empCountWeight ⟨(), Finset.mem_singleton_self ()⟩ fun _ _ => by decide)
    (sum_empCountWeight ⟨(), Finset.mem_singleton_self ()⟩ fun _ _ => by decide)
    ⟨1, by decide, -1, by decide, by decide, by decide,
      by simp [empCountWeight, twoAdicDelta, A, v₁]; norm_num,
      by simp [empCountWeight, twoAdicDelta, A, v₂]; norm_num, Or.inr ⟨rfl, by simp⟩⟩

/-- Non-degenerate Case-1 collision lower bound check at `W = 2` over `A = Fin 2` with
`v = ![2, -1]` (`v₂(2) = 1 > v₂(-1) = 0`, `m₂ = 2 * twoAdicM 2`, empirical weights `1 / 2`). -/
example :
    let v : Fin 2 → ℤ := ![2, -1]
    let A : Finset (Fin 2) := Finset.univ
    1 / (12 * Real.pi * (2 : ℝ) * Real.sqrt (twoAdicM 2)) ≤
      twoAdicCollisionProb (empCountWeight A v) (empCountWeight A v)
        2 (2 * twoAdicM 2 + 1) (2 * twoAdicM 2) := by
  intro v A
  have h2_wt : twoAdicDelta 2 ≤ empCountWeight A v 2 := by
    unfold empCountWeight twoAdicDelta
    rw [show #{t ∈ A | v t = 2} = 1 from by decide]
    simp [A]; norm_num
  have hm1_wt : twoAdicDelta 2 ≤ empCountWeight A v (-1) := by
    unfold empCountWeight twoAdicDelta
    rw [show #{t ∈ A | v t = -1} = 1 from by decide]
    simp [A]; norm_num
  have hfac : ((-1 : ℤ).natAbs.factorization 2) < ((2 : ℤ).natAbs.factorization 2) := by
    simp [Nat.Prime.factorization_self Nat.prime_two]
  simpa using twoAdicCollisionProb_ge (W := 2) (m₂ := 2 * twoAdicM 2) (by decide)
    (empCountWeight_nonneg A v) (empCountWeight_nonneg A v)
    (sum_empCountWeight Finset.univ_nonempty fun t _ => by fin_cases t <;> decide)
    (sum_empCountWeight Finset.univ_nonempty fun t _ => by fin_cases t <;> decide)
    ⟨2, by decide, -1, by decide, by decide, by decide, h2_wt, hm1_wt, Or.inl ⟨rfl, hfac⟩⟩

/--
info: 'Cslib.Combinatorics.empCountWeight_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.empCountWeight_nonneg

/--
info: 'Cslib.Combinatorics.sum_empCountWeight'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.sum_empCountWeight

/--
info: 'Cslib.Combinatorics.twoAdicM_size_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.twoAdicM_size_bounds

/--
info: 'Cslib.Combinatorics.twoAdicCollisionProb_emp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.twoAdicCollisionProb_emp

/--
info: 'Cslib.Combinatorics.twoAdicCollisionProb_eq_integral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.twoAdicCollisionProb_eq_integral

/--
info: 'Cslib.Combinatorics.twoAdicCollisionProb_ge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.twoAdicCollisionProb_ge

end CslibFrontierTests.Foundations.Combinatorics.TwoAdicFourierCollision
