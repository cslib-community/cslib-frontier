/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.SmallBias.Fooling
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concrete tests for `Probability.SmallBias.Fooling` and `SpectralNorm` affine bounds

Verifies non-vacuity and sharpness on concrete non-uniform distributions:
1. A non-uniform `2`-wise `(1 / 3)`-biased distribution avoiding `and2` attaining the low-degree
   density cap `M_2 ε² / (1 + M_2 ε²) = 1 / 4` with equality.
2. A non-uniform `(1 / 2)`-biased distribution with strictly positive expectation gap `1 / 8` on an
   `𝔽₂`-affine subspace, plus rank-free `smallBias_fools_factorsThroughLinearForms` on a linearly
   dependent triple of parity forms.
3. Concrete `evenParityGen 3` (`8` outputs, `0`-fooling a degree-`2` predicate) and
   `prefixWeightGen 8` (`9` outputs out of `256`, `0`-fooling `majority 8`) checks.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SmallBiasFooling

open Finset Cslib Cslib.BitString Cslib.BooleanFunction Cslib.Probability Cslib.Crypto.PRG
open scoped BigOperators

/-! ### 1. Non-uniform `ε = 1 / 3 > 0` tightness witness for low-degree density cap -/

private def threePointGen : Fin 3 → BitString 2
  | 0 => ![false, false]
  | 1 => ![false, true]
  | 2 => ![true, false]

private noncomputable def threePointDist : PMF (BitString 2) :=
  (PMF.uniformOfFintype (Fin 3)).map threePointGen

private def and2 (x : BitString 2) : Bool := x 0 && x 1

private theorem and2_mem_lowDegree :
    (fun x : BitString 2 => bitVal ℝ (and2 x)) ∈ lowDegree ℝ (Fin 2) 2 := by
  have heq : (fun x : BitString 2 => bitVal ℝ (and2 x)) =
      (fun x => bitVal ℝ (x 0)) * fun x => bitVal ℝ (x 1) := funext fun x => by
    dsimp only [and2, Pi.mul_apply]
    cases x 0 <;> cases x 1 <;> norm_num [bitVal]
  rw [heq]
  simpa only [Nat.reduceAdd] using
    mul_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) (0 : Fin 2))
      (bitVal_mem_lowDegree (R := ℝ) (1 : Fin 2))

private theorem bias_threePointDist_univ :
    bias threePointDist {0, 1} = -1 / 3 := by
  rw [threePointDist, bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp only [Fin.sum_univ_three, chi_eq_signVal_parityOn]
  have h0 : parityOn ({0, 1} : Finset (Fin 2)) (threePointGen 0) = false := by decide
  have h1 : parityOn ({0, 1} : Finset (Fin 2)) (threePointGen 1) = true := by decide
  have h2 : parityOn ({0, 1} : Finset (Fin 2)) (threePointGen 2) = true := by decide
  rw [h0, h1, h2]
  norm_num [signVal]

private theorem isKWiseSmallBias_threePointDist :
    IsKWiseSmallBias 2 (1 / 3) threePointDist := by
  intro S hS _
  rw [threePointDist, bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  have hcases : S = {0} ∨ S = {1} ∨ S = {0, 1} := by
    revert S hS
    decide
  rcases hcases with rfl | rfl | rfl
  · have h0 : parityOn ({0} : Finset (Fin 2)) (threePointGen 0) = false := by decide
    have h1 : parityOn ({0} : Finset (Fin 2)) (threePointGen 1) = false := by decide
    have h2 : parityOn ({0} : Finset (Fin 2)) (threePointGen 2) = true := by decide
    simp only [Fin.sum_univ_three, chi_eq_signVal_parityOn, h0, h1, h2, signVal]
    norm_num
  · have h0 : parityOn ({1} : Finset (Fin 2)) (threePointGen 0) = false := by decide
    have h1 : parityOn ({1} : Finset (Fin 2)) (threePointGen 1) = true := by decide
    have h2 : parityOn ({1} : Finset (Fin 2)) (threePointGen 2) = false := by decide
    simp only [Fin.sum_univ_three, chi_eq_signVal_parityOn, h0, h1, h2, signVal]
    norm_num
  · have h0 : parityOn ({0, 1} : Finset (Fin 2)) (threePointGen 0) = false := by decide
    have h1 : parityOn ({0, 1} : Finset (Fin 2)) (threePointGen 1) = true := by decide
    have h2 : parityOn ({0, 1} : Finset (Fin 2)) (threePointGen 2) = true := by decide
    simp only [Fin.sum_univ_three, chi_eq_signVal_parityOn, h0, h1, h2, signVal]
    norm_num

/-- Non-uniform `ε = 1 / 3 > 0` tightness check: `threePointDist` is non-uniform, `2`-wise
`(1 / 3)`-biased, and avoids `and2`, whose density `1 / 4` attains
`M_2 ε² / (1 + M_2 ε²) = 1 / 4` with equality. -/
example :
    threePointDist ≠ PMF.uniformOfFintype (BitString 2) ∧
      (dens ({x : BitString 2 | and2 x = true} : Finset (BitString 2)) : ℝ) = 1 / 4 ∧
      (dens ({x : BitString 2 | and2 x = true} : Finset (BitString 2)) : ℝ) ≤
        (nonemptyLowCardCount (Fin 2) 2 : ℝ) * (1 / 3) ^ 2 /
          (1 + (nonemptyLowCardCount (Fin 2) 2 : ℝ) * (1 / 3) ^ 2) ∧
      (nonemptyLowCardCount (Fin 2) 2 : ℝ) * (1 / 3) ^ 2 /
        (1 + (nonemptyLowCardCount (Fin 2) 2 : ℝ) * (1 / 3) ^ 2) = 1 / 4 := by
  have hne : threePointDist ≠ PMF.uniformOfFintype (BitString 2) := fun heq => by
    have hb := bias_threePointDist_univ
    rw [heq, bias_uniformOfFintype,
      ite_eq_right (show ({0, 1} : Finset (Fin 2)) ≠ ∅ by decide)] at hb
    norm_num at hb
  have hd : (dens ({x : BitString 2 | and2 x = true} : Finset (BitString 2)) : ℝ) = 1 / 4 := by
    rw [nnratCast_dens, show #{x : BitString 2 | and2 x = true} = 1 by decide, BitString.card]
    norm_num
  have havoid : ∀ x ∈ threePointDist.support, and2 x = false := by
    intro x hx
    rw [threePointDist, PMF.mem_support_map_iff] at hx
    obtain ⟨i, -, rfl⟩ := hx
    revert i
    decide
  have hcap := dens_le_of_isKWiseSmallBias_lowDegree (by norm_num) isKWiseSmallBias_threePointDist
    havoid and2_mem_lowDegree
  have hM : nonemptyLowCardCount (Fin 2) 2 = 3 := by decide
  refine ⟨hne, hd, hcap, ?_⟩
  rw [hM]
  norm_num

/-! ### 2. Non-uniform `ε = 1 / 2 > 0` small-bias witness for affine subspaces and linear forms -/

private def biasedParityGen (p : Fin 4 × BitString 3) : BitString 4 :=
  if p.1 = 0 then Fin.snoc p.2 (!parity 3 p.2) else evenParityGen 3 p.2

private noncomputable def biasedParityDist : PMF (BitString 4) :=
  (PMF.uniformOfFintype (Fin 4 × BitString 3)).map biasedParityGen

private theorem bias_biasedParityDist_univ :
    bias biasedParityDist univ = 1 / 2 := by
  rw [biasedParityDist, bias_uniformOfFintype_map, Fintype.expect_prod_type]
  have hrow (i : Fin 4) :
      (𝔼 s : BitString 3, chi ℝ (univ : Finset (Fin 4)) (biasedParityGen (i, s))) =
        if i = 0 then -1 else 1 := by
    by_cases hi : i = 0
    · subst hi
      have hpt (s : BitString 3) :
          chi ℝ (univ : Finset (Fin 4)) (biasedParityGen (0, s)) = -1 := by
        have hp : parityOn (univ : Finset (Fin 4))
            (Fin.snoc s (!parity 3 s) : BitString 4) = true := by
          change parity 4 (Fin.snoc s (!parity 3 s)) = true
          rw [parity_snoc]
          cases parity 3 s <;> rfl
        simp only [biasedParityGen, ↓reduceIte, chi_eq_signVal_parityOn, hp, signVal_true]
      simp only [hpt, ↓reduceIte, expect_const univ_nonempty]
    · have hpt (s : BitString 3) :
          chi ℝ (univ : Finset (Fin 4)) (biasedParityGen (i, s)) = 1 := by
        have hp : parityOn (univ : Finset (Fin 4)) (evenParityGen 3 s) = false :=
          parity_evenParityGen 3 s
        simp only [biasedParityGen, hi, ↓reduceIte, chi_eq_signVal_parityOn, hp, signVal_false]
      simp only [hpt, hi, ↓reduceIte, expect_const univ_nonempty]
  simp only [hrow, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Fin.sum_univ_four]
  norm_num

private theorem isSmallBias_biasedParityDist :
    IsSmallBias (1 / 2) biasedParityDist := by
  intro S hS
  by_cases hU : S = univ
  · rw [hU, bias_biasedParityDist_univ]
    norm_num
  · have hcard : #S ≤ 3 := by
      have hlt : #S < 4 := by
        have hle : #S ≤ 4 := (card_le_univ S).trans_eq (Fintype.card_fin 4)
        exact lt_of_le_of_ne hle fun heq =>
          hU (eq_univ_of_card S (heq.trans (Fintype.card_fin 4).symm))
      omega
    have heven0 : 𝔼 s : BitString 3, chi ℝ S (evenParityGen 3 s) = 0 := by
      have hb := isKWiseIndependent_outputDist_evenParityGen 3 S hS hcard
      rw [Generator.outputDist, bias_uniformOfFintype_map, abs_nonpos_iff] at hb
      exact hb
    have hodd_sign (s : BitString 3) :
        chi ℝ S (Fin.snoc s (!parity 3 s) : BitString 4) =
          (if Fin.last 3 ∈ S then (-1 : ℝ) else 1) * chi ℝ S (evenParityGen 3 s) := by
      by_cases hl : Fin.last 3 ∈ S
      · rw [ite_eq_left hl, chi, chi, ← mul_prod_erase _ _ hl, ← mul_prod_erase _ _ hl]
        have hrest :
            ∏ j ∈ S.erase (Fin.last 3),
              (-1 : ℝ) ^ ((Fin.snoc s (!parity 3 s) : BitString 4) j).toNat =
            ∏ j ∈ S.erase (Fin.last 3), (-1 : ℝ) ^ (evenParityGen 3 s j).toNat :=
          prod_congr rfl fun j hj => by
            obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (mem_erase.1 hj).1
            simp only [evenParityGen, Generator.coe_mk, parityComplete, Fin.snoc_castSucc]
        rw [hrest]
        simp only [evenParityGen, Generator.coe_mk, parityComplete, Fin.snoc_last, Bool.false_xor]
        cases parity 3 s <;> norm_num
      · rw [ite_eq_right hl, one_mul, chi, chi]
        exact prod_congr rfl fun j hj => by
          obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (fun heq => hl (heq ▸ hj))
          simp only [evenParityGen, Generator.coe_mk, parityComplete, Fin.snoc_castSucc]
    rw [biasedParityDist, bias_uniformOfFintype_map, Fintype.expect_prod_type]
    have hrow0 (i : Fin 4) :
        𝔼 s : BitString 3, chi ℝ S (biasedParityGen (i, s)) = 0 := by
      by_cases hi : i = 0
      · subst hi
        simp only [biasedParityGen, ↓reduceIte, hodd_sign, ← mul_expect, heven0, mul_zero]
      · simp only [biasedParityGen, hi, ↓reduceIte, heven0]
    simp only [hrow0, expect_const_zero, abs_zero]
    norm_num

/-- Non-uniform `ε = 1 / 2 > 0` affine-subspace fooling witness with exact gap `1 / 8`. -/
example :
    let A : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
    let b : Fin 2 → Bool := ![false, false]
    (∑ S : Finset (Fin 4),
      |fourierCoeff (fun x => bitVal ℝ (inAffineSubspace A b x)) S| ≤ 1) ∧
    |(∑ x : BitString 4, (biasedParityDist x).toReal * bitVal ℝ (inAffineSubspace A b x)) -
        𝔼 x : BitString 4, bitVal ℝ (inAffineSubspace A b x)| = 1 / 8 ∧
    Fools biasedParityDist (1 / 2) (fun x => bitVal ℝ (inAffineSubspace A b x)) ∧
    Fools biasedParityDist (1 / 2) (fun x => bitVal ℝ (!inAffineSubspace A b x)) := by
  let A : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
  let b : Fin 2 → Bool := ![false, false]
  have hfools := smallBias_fools_inAffineSubspace (by norm_num) isSmallBias_biasedParityDist A b
  have hD : ∑ x : BitString 4, (biasedParityDist x).toReal * bitVal ℝ (inAffineSubspace A b x) =
      3 / 8 := by
    rw [biasedParityDist, Cslib.Probability.PMF.sum_uniformOfFintype_map_mul,
      Fintype.expect_eq_sum_div_card]
    have hsum : (∑ p : Fin 4 × BitString 3, bitVal ℝ (inAffineSubspace A b (biasedParityGen p))) =
        12 := by
      have hcnt : #{p : Fin 4 × BitString 3 | inAffineSubspace A b (biasedParityGen p) = true} =
          12 := by decide
      have h12 : (12 : ℝ) = ((12 : ℕ) : ℝ) := by norm_num
      rw [h12, ← hcnt, card_filter, Nat.cast_sum]
      exact sum_congr rfl fun p _ => by
        cases inAffineSubspace A b (biasedParityGen p) <;>
          simp only [bitVal_true, bitVal_false, ↓reduceIte, Bool.false_eq_true, Nat.cast_one,
            Nat.cast_zero]
    rw [hsum, show Fintype.card (Fin 4 × BitString 3) = 32 by decide]
    norm_num
  have hU : (𝔼 x : BitString 4, bitVal ℝ (inAffineSubspace A b x)) = 1 / 4 := by
    rw [Fintype.expect_eq_sum_div_card]
    have hsum : (∑ x : BitString 4, bitVal ℝ (inAffineSubspace A b x)) = 4 := by
      have hcnt : #{x : BitString 4 | inAffineSubspace A b x = true} = 4 := by decide
      calc (∑ x : BitString 4, bitVal ℝ (inAffineSubspace A b x))
          = (#{x : BitString 4 | inAffineSubspace A b x = true} : ℝ) := by
            rw [card_filter, Nat.cast_sum]
            exact sum_congr rfl fun x _ => by
              cases inAffineSubspace A b x <;>
                simp only [bitVal_true, bitVal_false, ↓reduceIte, Bool.false_eq_true,
                  Nat.cast_one, Nat.cast_zero]
        _ = 4 := by rw [hcnt]; norm_num
    rw [hsum, BitString.card]
    norm_num
  refine ⟨sum_abs_fourierCoeff_inAffineSubspace_le_one A b, ?_, hfools,
    (fools_bitVal_not_iff _).2 hfools⟩
  rw [hD, hU]
  norm_num

/-- Rank-free `smallBias_fools_factorsThroughLinearForms` check on a linearly dependent triple of
parity forms `A 0 ∆ A 1 = A 2`. -/
example :
    let A : Fin 3 → Finset (Fin 4) := ![{0, 1}, {2, 3}, {0, 1, 2, 3}]
    let P : BitString 4 → Bool :=
      fun x => (parityOn (A 0) x || parityOn (A 1) x) && !parityOn (A 2) x
    biasedParityDist ≠ PMF.uniformOfFintype (BitString 4) ∧
    Fools biasedParityDist (Real.sqrt ((2 : ℝ) ^ 3 - 1) / 2 * (1 / 2))
      (fun x => bitVal ℝ (P x)) := by
  let A : Fin 3 → Finset (Fin 4) := ![{0, 1}, {2, 3}, {0, 1, 2, 3}]
  have hne : biasedParityDist ≠ PMF.uniformOfFintype (BitString 4) := fun heq => by
    have hb := bias_biasedParityDist_univ
    rw [heq, bias_uniformOfFintype, ite_eq_right (univ_nonempty.ne_empty)] at hb
    norm_num at hb
  have hfools := smallBias_fools_factorsThroughLinearForms (A := A) (by norm_num)
    isSmallBias_biasedParityDist ⟨fun y => (y 0 || y 1) && !y 2, fun _ => rfl⟩
  simpa only [Fintype.card_fin] using And.intro hne hfools

/-! ### 3. `evenParityGen` and `prefixWeightGen` witnesses -/

/-- `evenParityGen 3` has `8` outputs and `0`-fools the degree-`2` predicate `x 0 && x 1`;
`prefixWeightGen 8` has `9` outputs out of `256` and `0`-fools `majority 8`. -/
example :
    #(univ.image (evenParityGen 3)) = 8 ∧
    (evenParityGen 3).advantage (fun x => PMF.pure (x 0 && x 1)) = 0 ∧
    #(univ.image (prefixWeightGen 8)) = 9 ∧
    (prefixWeightGen 8).advantage (fun x => PMF.pure (majority 8 x)) = 0 := by
  have hdeg : (fun x : BitString 4 => bitVal ℝ (x 0 && x 1)) ∈ lowDegree ℝ (Fin 4) 2 := by
    have heq : (fun x : BitString 4 => bitVal ℝ (x 0 && x 1)) =
        (fun x => bitVal ℝ (x 0)) * fun x => bitVal ℝ (x 1) := funext fun x => by
      dsimp only [Pi.mul_apply]
      cases x 0 <;> cases x 1 <;> norm_num [bitVal]
    rw [heq]
    simpa only [Nat.reduceAdd] using
      mul_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) (0 : Fin 4))
        (bitVal_mem_lowDegree (R := ℝ) (1 : Fin 4))
  have hind2 : IsKWiseIndependent 2 (evenParityGen 3).outputDist :=
    (isKWiseIndependent_outputDist_evenParityGen 3).mono (by decide)
  have hfools0 : Fools (evenParityGen 3).outputDist 0 (fun x => bitVal ℝ (x 0 && x 1)) :=
    hind2.fools_of_mem_lowDegree hdeg
  have hadv0 : (evenParityGen 3).advantage (fun x => PMF.pure (x 0 && x 1)) = 0 :=
    le_antisymm ((advantage_pure_le_iff_fools _ _ 0).2 hfools0)
      (by unfold Generator.advantage; positivity)
  have hadvMaj : (prefixWeightGen 8).advantage (fun x => PMF.pure (majority 8 x)) = 0 :=
    le_antisymm
      ((advantage_pure_le_iff_fools _ _ 0).2
        (prefixWeightGen_fools_isSymmetric isSymmetric_majority))
      (by unfold Generator.advantage; positivity)
  exact ⟨by rw [card_image_evenParityGen]; norm_num, hadv0, card_image_prefixWeightGen 8, hadvMaj⟩

end CslibFrontierTests.SmallBiasFooling
