/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.BreakingMinskyPapert
import CslibFrontier.Foundations.Data.BitString.Parity

/-!
# Tests for breaking the Minsky–Papert barrier for constant-depth circuits

Concrete finite non-vacuity witnesses and explicit depth-3 `AC⁰` parameter checks for
`CslibFrontier.Foundations.BooleanAnalysis.BreakingMinskyPapert`.
-/

namespace CslibFrontierTests.Foundations.BooleanAnalysis.BreakingMinskyPapert

open Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Communication Finset

/-! ### Concrete finite non-vacuity witnesses -/

/-- Concrete one-sided `1 / 3`-approximator of degree `1` for `OR_2` (`x 0 || x 1`). -/
example : HasOneSidedApprox 1 (1 / 3) (fun x : BitString 2 => x 0 || x 1) := by
  let p : BitString 2 → ℝ := fun x =>
    1 - ((1 / 2 : ℝ) * chi ℝ {0} x + (1 / 2 : ℝ) * chi ℝ {1} x)
  refine ⟨p, ?_, ?_, ?_⟩
  · have h0 : (fun _ : BitString 2 => (1 : ℝ)) ∈ lowDegree ℝ (Fin 2) 1 :=
      const_mem_lowDegree 1 (1 : ℝ)
    have hc0 : chi ℝ ({0} : Finset (Fin 2)) ∈ lowDegree ℝ (Fin 2) 1 := by
      simpa using chi_mem_lowDegree (F := ℝ) ({0} : Finset (Fin 2))
    have hc1 : chi ℝ ({1} : Finset (Fin 2)) ∈ lowDegree ℝ (Fin 2) 1 := by
      simpa using chi_mem_lowDegree (F := ℝ) ({1} : Finset (Fin 2))
    exact Submodule.sub_mem _ h0 (Submodule.add_mem _ (Submodule.smul_mem _ (1 / 2 : ℝ) hc0)
      (Submodule.smul_mem _ (1 / 2 : ℝ) hc1))
  · intro x hx
    cases h0 : x 0 <;> cases h1 : x 1 <;>
      simp [p, chi, h0, h1] at hx ⊢
  · intro x hx
    cases h0 : x 0 <;> cases h1 : x 1 <;>
      simp [p, chi, h0, h1] at hx ⊢
    norm_num

/-- Concrete `¬ HasOneSidedApprox 0 (1 / 3)` witness and explicit `IsOneSidedDual` / `IsDualPair` /
`IsThresholdDual` amplification for `AND_2`. -/
example :
    ¬ HasOneSidedApprox 0 (1 / 3) (fun x : BitString 2 => x 0 && x 1) ∧
    (∃ ψ : BitString 2 → ℝ, IsOneSidedDual 0 (1 / 3) (fun x : BitString 2 => x 0 && x 1) ψ) ∧
    (∃ Φ : BitString (2 * 2) → ℝ,
      IsThresholdDual 0 (norComp 2 (fun x : BitString 2 => x 0 && x 1)) Φ) ∧
    ¬ IsPTF 0 (orComp 2 (fun x : BitString 2 => x 0 && x 1)) := by
  have hnot : ¬ HasOneSidedApprox 0 (1 / 3) (fun x : BitString 2 => x 0 && x 1) := by
    rintro ⟨p, hp_deg, hp_t, hp_f⟩
    have hconst : ∀ x : BitString 2, p x = fourierCoeff p ∅ := fun x => by
      rw [← sum_fourierCoeff_mul_chi p x, Finset.sum_eq_single ∅]
      · simp
      · intro S _ hSne
        have hpos : 0 < #S := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hSne)
        rw [(mem_lowDegree_iff_fourierCoeff_eq_zero.1 hp_deg) S hpos, zero_mul]
      · intro h; exact (h (mem_univ ∅)).elim
    have ht := hp_t (fun _ => true) (by decide)
    have hf := hp_f (fun _ => false) (by decide)
    rw [hconst (fun _ => true)] at ht
    rw [hconst (fun _ => false), abs_le] at hf
    linarith
  refine ⟨hnot, exists_isOneSidedDual_of_not_hasOneSidedApprox (by norm_num) hnot,
    ?_, ?_⟩
  · simpa using exists_thresholdDual_norComp_of_not_hasOneSidedApprox (m := 2) (by decide) hnot
  · simpa using not_isPTF_orComp_of_not_hasOneSidedApprox (m := 2) (by decide) hnot

/-- Concrete `IsThresholdDual`, `IsDualPoly`, and pattern-matrix discrepancy witness on `parity 2`.
-/
example :
    IsThresholdDual 1 (parity 2) (fun x : BitString 2 => signVal (parity 2 x) / 4) ∧
    IsDualPoly 1 1 (parity 2) (fun x : BitString 2 => signVal (parity 2 x) / 4) ∧
    (∃ ν, discrepancy ν (patternFun 2 4 (parity 2)) ≤ 1 / 4) := by
  let Φ : BitString 2 → ℝ := fun x => signVal (parity 2 x) / 4
  have hΦ : IsThresholdDual 1 (parity 2) Φ := by
    refine ⟨?_, ?_, ?_⟩
    · intro S hS
      have hne : S ≠ Finset.univ := by
        intro h; rw [h, card_univ, Fintype.card_fin] at hS; omega
      have hfc : fourierCoeff Φ S = fourierCoeff (fun x => signVal (parity 2 x)) S / 4 := by
        have h := fourierCoeff_const_mul ((4 : ℝ)⁻¹) (fun x => signVal (parity 2 x)) S
        simpa only [Φ, div_eq_inv_mul] using h
      rw [hfc, parity, fourierCoeff_signVal_parityOn, ite_eq_right hne, zero_div]
    · have hterm (x : BitString 2) : |Φ x| = 1 / 4 := by
        simp only [Φ, abs_div, abs_signVal, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      simp [hterm]
    · intro x
      simp only [Φ, mul_div_assoc', signVal_mul_self]
      norm_num
  refine ⟨hΦ, isDualPoly_one_of_isThresholdDual hΦ, ?_⟩
  obtain ⟨ν, hν⟩ := Cslib.Communication.exists_discrepancy_patternFun_le_of_signed_dual (k := 4)
    (by decide) hΦ.1 hΦ.2.1 hΦ.2.2
  have hsqrt : √(((4 : ℕ) : ℝ) ^ (1 + 1)) = 4 := by
    rw [show ((4 : ℕ) : ℝ) ^ (1 + 1) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hν
  exact ⟨ν, hν⟩

/-- Concrete `orComp` and `norComp` evaluations. -/
example :
    norComp 2 (fun x : BitString 2 => x 0 && x 1) (fun _ => false) = true ∧
    orComp 2 (fun x : BitString 2 => x 0 && x 1) (fun _ => true) = true := by
  decide

/-! ### Concrete `elementDistinctness`, `bmpFunc`, `bmpLang`, and communication checks -/

/-- Exact concrete parameters of `bmpFunc 1`. -/
example :
    bmpBlocks 1 = 320 ∧
    bmpBitWidth 1 = 14 ∧
    bmpOuterFanIn 1 = 2 ∧
    bmpInputLen 1 = 8960 := by
  have hw : bmpBitWidth 1 = 14 := by
    dsimp [bmpBitWidth]
    exact le_antisymm
      ((Nat.clog_le_iff_le_pow (by decide)).2 (by decide))
      ((Nat.lt_clog_iff_pow_lt (by decide)).2 (by decide))
  refine ⟨by decide, hw, by decide, ?_⟩
  simp [bmpInputLen, bmpOuterFanIn, bmpBlocks, hw]

/-- Concrete one-sided approximate degree lower bound for `elementDistinctness`. -/
example :
    ¬ HasOneSidedApprox 1 (1 / 3) (elementDistinctness 320 (Nat.clog 2 12800)) := by
  simpa using not_hasOneSidedApprox_elementDistinctness_cube (r := 1) le_rfl

/-- Concrete threshold-degree lower bounds for `bmpFunc 1` and `bmpFunc 2`, depth-3 `AC⁰`
membership, and slice identification at length `8960`. -/
example :
    ¬ IsPTF 1 (bmpFunc 1) ∧
    ¬ IsPTF 4 (bmpFunc 2) ∧
    bmpLang ∈ AC0Depth 3 ∧
    bmpLang ∈ AC0GateDepth 4 ∧
    bmpLang ∈ AC0 ∧
    bmpLang.slice (bmpInputLen 1) = bmpFunc 1 :=
  ⟨not_isPTF_bmpFunc le_rfl,
   not_isPTF_bmpFunc (by decide),
   bmpLang_mem_AC0Depth_three,
   bmpLang_mem_AC0GateDepth_four,
   bmpLang_mem_AC0,
   bmpLang_slice_eq le_rfl⟩

/-- Concrete shattering of `O(n ^ (1 / 3))` and `O(n ^ (3 / 8))` PTF degrees by `bmpLang`. -/
example :
    (¬ ∀ n : ℕ, IsPTF ⌊(100 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ (bmpLang.slice n)) ∧
    (¬ ∀ n : ℕ, IsPTF ⌊(10 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 8)⌋₊ (bmpLang.slice n)) := by
  refine ⟨not_forall_isPTF_bmpLang_one_third (C := 100) ⟨0, fun n _ =>
      Nat.floor_le (by positivity)⟩,
    not_forall_isPTF_bmpLang_of_lt_two_fifths (α := 3 / 8) (C := 10) (by norm_num)
      ⟨0, fun n _ => Nat.floor_le (by positivity)⟩⟩

/-- Concrete pattern-matrix discrepancy and randomized communication lower bounds for `bmpFunc`. -/
example :
    (∃ ν, discrepancy ν (patternFun (bmpInputLen 1) 4 (bmpFunc 1)) ≤ 1 / 4) ∧
    ((9 : ℕ) : ℕ∞) ≤
      PublicCoin.ecomplexityFun (1 / 3) (patternFun (bmpInputLen 3) 4 (bmpFunc 3)) ∧
    ((9 : ℕ) : ℕ∞) ≤
      PrivateCoin.ecomplexityFun (1 / 3) (patternFun (bmpInputLen 3) 4 (bmpFunc 3)) :=
  ⟨by
      obtain ⟨ν, hν⟩ := exists_discrepancy_le_bmpPattern (r := 1) le_rfl
      refine ⟨ν, hν.trans_eq (by norm_num)⟩,
   by simpa using publicCoin_ecomplexity_bmpPattern_ge (r := 3) (by decide),
   by simpa using privateCoin_ecomplexity_bmpPattern_ge (r := 3) (by decide)⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.BreakingMinskyPapert
