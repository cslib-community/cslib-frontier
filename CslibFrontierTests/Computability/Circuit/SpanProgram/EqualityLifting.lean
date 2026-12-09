/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.SpanProgram.EqualityLifting
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Client tests for `Circuit.SpanProgram.EqualityLifting`

Strict-module client checks exercising orthogonal-idempotent algebra and `eqBlock` spectral
expansions over `ZMod 2`, `ZMod 3`, and `ℚ`; Boolean Möbius inversion on `Fin 2`; a concrete
non-vacuous `MonotoneSpanProgram` witness computing `GenReachable 2` over `ZMod 2` and `ℚ`;
small `GenReachable 3` positive and negative instances; quantitative instantiations at
`h = 2` (`n = 158`, `3 ≤ P.size`), `h = 3` (`n = 422`, `12 ≤ P.size`), and `n = 6561` over
`ZMod 2`, `ZMod 3`, `ℚ`, and `ℝ`.
-/

namespace CslibFrontierTests.Computability.Circuit.SpanProgram.EqualityLifting

open Cslib.Circuits Cslib.Circuits.MonotoneSpanProgram

/-- Orthogonal-idempotent and `eqBlock` checks over `ZMod 2` (`t = 3`), `ZMod 3` (`t = 4`),
and `ℚ` (`t = 3`). -/
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    eqProjOne (ZMod 2) 3 * eqProjOne (ZMod 2) 3 = eqProjOne (ZMod 2) 3 ∧
    eqProjOne (ZMod 2) 3 * eqProjOrth (ZMod 2) 3 = 0 ∧
    eqProjOrth (ZMod 2) 3 * eqProjOne (ZMod 2) 3 = 0 ∧
    eqProjOrth (ZMod 2) 3 * eqProjOrth (ZMod 2) 3 = eqProjOrth (ZMod 2) 3 ∧
    eqBlock (ZMod 2) 3 false =
      eqProjOrth (ZMod 2) 3 + (1 - (3 : ZMod 2)) • eqProjOne (ZMod 2) 3 ∧
    eqProjOne (ZMod 3) 4 * eqProjOrth (ZMod 3) 4 = 0 ∧
    eqBlock (ZMod 3) 4 false =
      eqProjOrth (ZMod 3) 4 + (1 - (4 : ZMod 3)) • eqProjOne (ZMod 3) 4 ∧
    eqProjOne ℚ 3 * eqProjOne ℚ 3 = eqProjOne ℚ 3 ∧
    eqBlock ℚ 3 true = eqProjOrth ℚ 3 + (1 : ℚ) • eqProjOne ℚ 3 ∧
    eqBlock ℚ 3 false = eqProjOrth ℚ 3 + (1 - (3 : ℚ)) • eqProjOne ℚ 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 : ((3 : ℕ) : ZMod 2) ≠ 0 := by rw [ne_eq, ZMod.natCast_eq_zero_iff]; decide
  have h3 : ((4 : ℕ) : ZMod 3) ≠ 0 := by rw [ne_eq, ZMod.natCast_eq_zero_iff]; decide
  have hq : ((3 : ℕ) : ℚ) ≠ 0 := by norm_num
  exact ⟨eqProjOne_mul_eqProjOne h2, eqProjOne_mul_eqProjOrth h2,
    eqProjOrth_mul_eqProjOne h2, eqProjOrth_mul_eqProjOrth h2,
    eqBlock_eq_add_smul h2 false, eqProjOne_mul_eqProjOrth h3,
    eqBlock_eq_add_smul h3 false, eqProjOne_mul_eqProjOne hq,
    eqBlock_eq_add_smul hq true, eqBlock_eq_add_smul hq false⟩

/-- Concrete Boolean Möbius inversion check on `Fin 2` over `ZMod 2` and `ℚ`. -/
example :
    (let L : Finset (Fin 2) → ZMod 2 := fun S => if S = ∅ then 1 else 0
     ∀ S : Finset (Fin 2), ∑ z ∈ Finset.univ.filter (S ⊆ ·), mobiusWeight L z = L S) ∧
    (let L : Finset (Fin 2) → ℚ := fun S => (S.card : ℚ) + 1
     ∀ S : Finset (Fin 2), ∑ z ∈ Finset.univ.filter (S ⊆ ·), mobiusWeight L z = L S) :=
  ⟨fun S => sum_mobiusWeight_superset _ S, fun S => sum_mobiusWeight_superset _ S⟩

/-- Concrete `eqLiftMatrix` rank lower bound on `Fin 2` with `t = 3` over `ZMod 2` and `ℚ`. -/
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let w2 : Finset (Fin 2) → ZMod 2 := fun z => if z = ∅ then 1 else 0
    let wq : Finset (Fin 2) → ℚ := fun z => if z = ∅ then 1 else 0
    4 ≤ (eqLiftMatrix (t := 3) w2).rank ∧ 4 ≤ (eqLiftMatrix (t := 3) wq).rank := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : ((3 : ℕ) : ZMod 2) ≠ 0 := by rw [ne_eq, ZMod.natCast_eq_zero_iff]; decide
  have hq : ((3 : ℕ) : ℚ) ≠ 0 := by norm_num
  have hs2 : ∑ z : Finset (Fin 2), (if z = ∅ then (1 : ZMod 2) else 0) ≠ 0 := by
    rw [Finset.sum_ite_eq']
    simp
  have hsq : ∑ z : Finset (Fin 2), (if z = ∅ then (1 : ℚ) else 0) ≠ 0 := by
    rw [Finset.sum_ite_eq']
    simp
  have hge2 := rank_eqLiftMatrix_ge (K := ZMod 2) (V := Fin 2) (t := 3) h2 hs2
  have hgeq := rank_eqLiftMatrix_ge (K := ℚ) (V := Fin 2) (t := 3) hq hsq
  rw [Fintype.card_fin] at hge2 hgeq
  exact ⟨(by norm_num : 4 = (3 - 1) ^ 2) ▸ hge2, (by norm_num : 4 = (3 - 1) ^ 2) ▸ hgeq⟩

/-- Non-vacuous concrete `MonotoneSpanProgram` witnesses computing `GenReachable 2` with `size = 1`
over both `ZMod 2` and `ℚ`. -/
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (∃ P : MonotoneSpanProgram (ZMod 2) (Fin 2 × Fin 2 × Fin 2),
      P.size = 1 ∧ ∀ S, P.Accepts S ↔ GenReachable 2 S) ∧
    (∃ P : MonotoneSpanProgram ℚ (Fin 2 × Fin 2 × Fin 2),
      P.size = 1 ∧ ∀ S, P.Accepts S ↔ GenReachable 2 S) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hgenTwo : ∀ (K : Type) [Field K],
      ∃ P : MonotoneSpanProgram K (Fin 2 × Fin 2 × Fin 2),
        P.size = 1 ∧ ∀ S, P.Accepts S ↔ GenReachable 2 S := by
    intro K _
    let P : MonotoneSpanProgram K (Fin 2 × Fin 2 × Fin 2) :=
      { tailDim := 0
        rowDim := fun e => if e = (0, 0, 1) then 1 else 0
        matrix := fun _ => Matrix.of fun _ _ => 1 }
    refine ⟨P, by simp [size, P], fun S => ?_⟩
    have hgen : GenReachable 2 S ↔ ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2) ∈ S := by
      constructor
      · rintro ⟨_, hreach⟩
        by_contra hnot
        have hclosed : IsGenClosed S ({0} : Finset (Fin 2)) := by
          intro u v w hmem hu hv
          rw [Finset.mem_singleton] at hu hv ⊢
          subst hu; subst hv
          fin_cases w
          · rfl
          · exact absurd hmem hnot
        have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) :=
          hreach {0} (Finset.mem_singleton_self 0) hclosed
        simp at h1
      · intro hmem
        refine ⟨by omega, fun C h0C hclosed => ?_⟩
        exact hclosed 0 0 1 hmem h0C h0C
    rw [hgen]
    constructor
    · intro hacc
      by_contra hnot
      refine P.not_accepts_of_exists_nullVector (fun _ => 1) rfl (fun e he => ?_) hacc
      have hne : e ≠ (0, 0, 1) := fun h => hnot (h ▸ he)
      ext r
      have hr : r.val < 0 := by simpa [P, hne] using r.isLt
      exact absurd hr (Nat.not_lt_zero _)
    · intro hmem
      rw [P.accepts_iff_exists_vecMul]
      refine ⟨fun e _ => if e.val = (0, 0, 1) then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single ⟨(0, 0, 1), hmem⟩]
      · ext j
        have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
        subst hj
        rw [target_zero]
        change (∑ _ : Fin 1, (1 : K) * 1) = 1
        simp
      · intro e _ hne
        have hne' : e.val ≠ (0, 0, 1) := fun h => hne (Subtype.ext h)
        ext j
        simp [Matrix.vecMul, dotProduct, hne']
      · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨hgenTwo (ZMod 2), hgenTwo ℚ⟩

/-- Small concrete positive and negative `GenReachable 3` checks, plus `not_genReachable_empty`. -/
example :
    GenReachable 3 ({(0, 0, 1), (0, 1, 2)} : Finset (Fin 3 × Fin 3 × Fin 3)) ∧
    ¬ GenReachable 3 ({(0, 0, 1), (1, 2, 2)} : Finset (Fin 3 × Fin 3 × Fin 3)) ∧
    ¬ GenReachable 3 ∅ := by
  refine ⟨?_, ?_, not_genReachable_empty (by omega)⟩
  · refine ⟨by omega, fun C h0C hclosed => ?_⟩
    have h1 : (1 : Fin 3) ∈ C :=
      hclosed 0 0 1 (Finset.mem_insert_self _ _) h0C h0C
    exact hclosed 0 1 2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h0C h1
  · rintro ⟨_, hreach⟩
    have hclosed :
        IsGenClosed ({(0, 0, 1), (1, 2, 2)} : Finset (Fin 3 × Fin 3 × Fin 3))
          ({0, 1} : Finset (Fin 3)) := by
      intro u v w hmem hu hv
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp
      · simp at hv
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) :=
      hreach {0, 1} (by simp) hclosed
    simp at h2

/-- Quantitative instantiations at `h = 2` (`n = 158`, `3 ≤ P.size`) and
`h = 3` (`n = 422`, `12 ≤ P.size`) over `ZMod 2`, `ZMod 3`, `ℚ`, and `ℝ`. -/
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (∀ P : MonotoneSpanProgram (ZMod 2) (Fin 158 × Fin 158 × Fin 158),
      (∀ S, P.Accepts S ↔ GenReachable 158 S) → 3 ≤ P.size) ∧
    (∀ P : MonotoneSpanProgram (ZMod 3) (Fin 158 × Fin 158 × Fin 158),
      (∀ S, P.Accepts S ↔ GenReachable 158 S) → 3 ≤ P.size) ∧
    (∀ P : MonotoneSpanProgram ℚ (Fin 422 × Fin 422 × Fin 422),
      (∀ S, P.Accepts S ↔ GenReachable 422 S) → 12 ≤ P.size) ∧
    (∀ P : MonotoneSpanProgram ℝ (Fin 422 × Fin 422 × Fin 422),
      (∀ S, P.Accepts S ↔ GenReachable 422 S) → 12 ≤ P.size) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun P hP => ?_, fun P hP => ?_, fun P hP => ?_, fun P hP => ?_⟩
  · have h := three_mul_four_pow_le_four_mul_size_of_separates_gen (h := 2) (by omega)
      (by norm_num) P (fun S hS => (hP S).mpr hS) (fun S hS hA => hS ((hP S).mp hA))
    omega
  · have h := three_mul_four_pow_le_four_mul_size_of_separates_gen (h := 2) (by omega)
      (by norm_num) P (fun S hS => (hP S).mpr hS) (fun S hS hA => hS ((hP S).mp hA))
    omega
  · have h := three_mul_four_pow_le_four_mul_size_of_separates_gen (h := 3) (by omega)
      (by norm_num) P (fun S hS => (hP S).mpr hS) (fun S hS hA => hS ((hP S).mp hA))
    omega
  · have h := three_mul_four_pow_le_four_mul_size_of_separates_gen (h := 3) (by omega)
      (by norm_num) P (fun S hS => (hP S).mpr hS) (fun S hS hA => hS ((hP S).mp hA))
    omega

/-- Asymptotic instantiation at `n = 6561` over `ZMod 2`, `ZMod 3`, `ℚ`, and `ℝ`, plus the
party-reindexing equivalence form and existential form. -/
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (∀ P : MonotoneSpanProgram (ZMod 2) (Fin 6561 × Fin 6561 × Fin 6561),
      (∀ S, P.Accepts S ↔ GenReachable 6561 S) →
      (2 : ℝ) ^ ((1 / 2 : ℝ) * (6561 : ℝ) ^ (1 / 4 : ℝ)) ≤ (P.size : ℝ)) ∧
    (∀ P : MonotoneSpanProgram (ZMod 3) (Fin 6561 × Fin 6561 × Fin 6561),
      (∀ S, P.Accepts S ↔ GenReachable 6561 S) →
      (2 : ℝ) ^ ((1 / 2 : ℝ) * (6561 : ℝ) ^ (1 / 4 : ℝ)) ≤ (P.size : ℝ)) ∧
    (∀ P : MonotoneSpanProgram ℚ (Fin 6561 × Fin 6561 × Fin 6561),
      (∀ S, P.Accepts S ↔ GenReachable 6561 S) →
      (2 : ℝ) ^ ((1 / 2 : ℝ) * (6561 : ℝ) ^ (1 / 4 : ℝ)) ≤ (P.size : ℝ)) ∧
    (∀ P : MonotoneSpanProgram ℝ (Fin 6561 × Fin 6561 × Fin 6561),
      (∀ S, P.Accepts S ↔ GenReachable 6561 S) →
      (2 : ℝ) ^ ((1 / 2 : ℝ) * (6561 : ℝ) ^ (1 / 4 : ℝ)) ≤ (P.size : ℝ)) ∧
    (∀ P : MonotoneSpanProgram (ZMod 2) (Fin 6561 × Fin 6561 × Fin 6561),
      (∀ s, P.Accepts s ↔ GenReachable 6561 (s.map (Equiv.refl _).toEmbedding)) →
      (2 : ℝ) ^ ((1 / 2 : ℝ) * (6561 : ℝ) ^ (1 / 4 : ℝ)) ≤ (P.size : ℝ)) ∧
    (∃ (δ C : ℝ) (n₀ : ℕ), 0 < δ ∧ 0 < C ∧
      ∀ (n : ℕ), n₀ ≤ n →
        ∀ (K : Type) [Field K] (P : MonotoneSpanProgram K (Fin n × Fin n × Fin n)),
          (∀ S, P.Accepts S ↔ GenReachable n S) →
          (2 : ℝ) ^ (C * (n : ℝ) ^ δ) ≤ (P.size : ℝ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨fun P hP => two_pow_half_rpow_quarter_le_size_gen (le_refl 6561) P hP,
    fun P hP => two_pow_half_rpow_quarter_le_size_gen (le_refl 6561) P hP,
    fun P hP => two_pow_half_rpow_quarter_le_size_gen (le_refl 6561) P hP,
    fun P hP => two_pow_half_rpow_quarter_le_size_gen (le_refl 6561) P hP,
    fun P hP => two_pow_half_rpow_quarter_le_size_gen_equiv (le_refl 6561) (Equiv.refl _) P hP,
    exists_exp_monotoneSpanProgram_lowerBound_gen⟩

end CslibFrontierTests.Computability.Circuit.SpanProgram.EqualityLifting
