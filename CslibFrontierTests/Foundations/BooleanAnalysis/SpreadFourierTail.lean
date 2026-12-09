/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.BooleanAnalysis.SpreadFourierTail.LinearizationLimits
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Support-Spread `k`-Jump Fourier-Tail Peeling, 2-Line BB, and Linearization Sharpness

Concrete instantiations, non-product `t`-wise independent distribution tests (`t = 2` even-parity
law and `t = 0` correlated `Ber(1/3)` law), `K_{6,6}` 4th-moment peeling vs. Bonami–Beckner checks,
and exact disjoint-petal matching and signed parity `K_{3,3}` separation checks.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.BooleanAnalysis.SpreadFourierTail

open Cslib.BitString Finset
open scoped BigOperators

/-- Concrete `K_{6,6}` sharpness: `W_1 = 1 / 3` matches `w / r = 2 / 6`, `m = 1` tail variance
equals `1 / 36 = directBBSum 2 2 1 6`, and `m = 2` moment satisfies both `≤ 505 / 46656` via
direct peeling (`expect_fourierTail_pow_le_of_le_half`) and `≤ 1 / 16` via Bonami–Beckner
(`expect_fourierTail_half_pow_le_directBBSum` + `directBBSum_two_two`). -/
example :
    let F := bipartiteFamily 6 (by omega)
    levelWeight 1 (fourierTail F (1 / 2) 1) = 1 / 3 ∧
    𝔼 x, fourierTail F (1 / 2) 2 x ^ 2 = 1 / 36 ∧
    𝔼 x, fourierTail F (1 / 2) 2 x ^ 2 = directBBSum 2 2 1 6 ∧
    (∑ x, (productBerPMF (ι := Fin 6 ⊕ Fin 6) (q := 1 / 2) (by norm_num) (by norm_num) x).toReal *
      fourierTail F (1 / 2) 2 x ^ 4 ≤ 505 / 46656) ∧
    𝔼 x, fourierTail F (1 / 2) 2 x ^ 4 ≤ 1 / 16 := by
  intro F
  have hw1 := bipartiteFamily_levelOneWeight (r := 6) (by omega)
  have hsq := bipartiteFamily_tail_sq_expect (r := 6) (by omega)
  have hpeel := expect_fourierTail_pow_le_of_le_half (k := 2) (m := 2) (q := 1 / 2) F
    (by norm_num) (by norm_num) (productBerPMF (by norm_num) (by norm_num))
    (product_bernoulli_tWiseBer (by norm_num) (by norm_num) _)
  rw [show (1 - (1 / 2 : ℝ)) / (1 / 2) / ((6 : ℕ) : ℝ) = 1 / 6 by norm_num,
    show 2 * 2 = 4 by norm_num] at hpeel
  have hbb := expect_fourierTail_half_pow_le_directBBSum (k := 2) (m := 2) F (by omega)
  rw [directBBSum_two_two] at hbb
  have hwit := directBBSum_k66_witnesses
  refine ⟨by rw [hw1]; norm_num, by rw [hsq]; norm_num,
    by rw [hsq, hwit.1]; norm_num, hpeel.trans_eq hwit.2.2.1, ?_⟩
  norm_num at hbb ⊢
  exact hbb

/-- Concrete `q = 1 / 4` vs. `q = 3 / 4` biased peeling on `K_{6,6}` under `productBerPMF`:
the all-positive-literal `q = 3 / 4` bound `1 / 324` is strictly sharper than the arbitrary-sign
`q = 1 / 4` bound `1 / 4`, and transfers identically to all-negative-literal
`(bipartiteFamily 6 _).flip` at `q = 1 / 4`. -/
example :
    let F := bipartiteFamily 6 (by omega)
    ∑ x, (productBerPMF (ι := Fin 6 ⊕ Fin 6) (q := 1 / 4) (by norm_num) (by norm_num) x).toReal *
        fourierTail F (1 / 4) 2 x ^ 2 ≤ 1 / 4 ∧
    ∑ x, (productBerPMF (ι := Fin 6 ⊕ Fin 6) (q := 3 / 4) (by norm_num) (by norm_num) x).toReal *
        fourierTail F (3 / 4) 2 x ^ 2 ≤ 1 / 324 ∧
    ∑ x, (productBerPMF (ι := Fin 6 ⊕ Fin 6) (q := 1 / 4) (by norm_num) (by norm_num) x).toReal *
        fourierTail F.flip (1 / 4) 2 x ^ 2 ≤ 1 / 324 := by
  intro F
  have hpeel_half : peelOp 2 2 (1 / 2 : ℝ) (1 / 2) 2 0 0 = 1 / 4 := by
    have hn : peelOpN 2 2 1 1 2 2 0 0 = 4 := by decide
    have hc := peelOpN_div_eq_peelOp 2 2 1 1 2 (by norm_num) 2 0 0
    rw [hn] at hc; norm_num at hc; exact hc.symm
  have hpeel_mon : peelOp 2 2 (1 / 18 : ℝ) (1 / 6) 2 0 0 = 1 / 324 := by
    have hn : peelOpN 2 2 1 3 18 2 0 0 = 324 := by decide
    have hc := peelOpN_div_eq_peelOp 2 2 1 3 18 (by norm_num) 2 0 0
    rw [hn] at hc; norm_num at hc; exact hc.symm
  have h1 := expect_fourierTail_pow_le_of_le_half (k := 2) (m := 1) (q := 1 / 4) F
    (by norm_num) (by norm_num) (productBerPMF (by norm_num) (by norm_num))
    (product_bernoulli_tWiseBer (by norm_num) (by norm_num) _)
  rw [show (1 - (1 / 4 : ℝ)) / (1 / 4) / ((6 : ℕ) : ℝ) = 1 / 2 by norm_num,
    show 2 * 1 = 2 by norm_num] at h1
  have h2 := expect_fourierTail_pow_le_posLiterals_gt_half (k := 2) (m := 1) (q := 3 / 4) F
    (by norm_num) (by norm_num) (bipartiteFamily_neg_eq_empty 6 _)
    (productBerPMF (by norm_num) (by norm_num))
    (product_bernoulli_tWiseBer (by norm_num) (by norm_num) _)
  rw [show (1 - (3 / 4 : ℝ)) / (3 / 4) / ((6 : ℕ) : ℝ) = 1 / 18 by norm_num,
    show (1 : ℝ) / ((6 : ℕ) : ℝ) = 1 / 6 by norm_num,
    show 2 * 1 = 2 by norm_num] at h2
  have h3 := expect_fourierTail_pow_le_negLiterals_lt_half (k := 2) (m := 1) (q := 1 / 4) F.flip
    (by norm_num) (by norm_num) (bipartiteFamily_neg_eq_empty 6 _)
    (productBerPMF (by norm_num) (by norm_num))
    (product_bernoulli_tWiseBer (by norm_num) (by norm_num) _)
  rw [show (1 / 4 : ℝ) / (1 - 1 / 4) / ((6 : ℕ) : ℝ) = 1 / 18 by norm_num,
    show (1 : ℝ) / ((6 : ℕ) : ℝ) = 1 / 6 by norm_num,
    show 2 * 1 = 2 by norm_num] at h3
  exact ⟨h1.trans_eq hpeel_half, h2.trans_eq hpeel_mon, h3.trans_eq hpeel_mon⟩

/-- Concrete non-product `t = 2` (uniform even-parity on `Fin 3 → Bool`) and `t = 0` (completely
correlated `Ber(1/3)`) instantiations of `tWiseBer_of_isKWiseIndependentCoords`, plus `t = 2`
peeling application on a width-1 spread family. -/
example :
    let evenMap : Bool × Bool → Fin 3 → Bool :=
      fun p i => match i with | 0 => p.1 | 1 => p.2 | 2 => p.1 ^^ p.2
    let D2 : PMF (Fin 3 → Bool) :=
      (Cslib.Probability.PMF.uniformOfFintype (Bool × Bool)).map evenMap
    let D0 : PMF (Fin 3 → Bool) :=
      (Cslib.Probability.PMF.coin ⟨1 / 3, by norm_num, by norm_num⟩).map fun b _ => b
    let F1 : SpreadFamily (Fin 3) 1 1 1 :=
      { clauses := fun _ => { pos := {0}, neg := ∅, disjoint := disjoint_empty_right _, coeff := 1 }
        width_le := fun _ => by simp [SignedConjunction.supp]
        r_pos := zero_lt_one
        spread := fun T => by
          simp only [SignedConjunction.supp, union_empty, abs_one, sum_const, nsmul_eq_mul,
            mul_one, inv_one, one_pow]
          exact (Nat.cast_le.2 ((card_le_card (subset_univ _)).trans_eq (by simp))).trans_eq
            Nat.cast_one }
    TWiseBer (1 / 2) 2 D2 ∧
    (D2 fun _ => true) ≠ 1 / 8 ∧
    TWiseBer (1 / 3) 0 D0 ∧
    (∑ x, (D2 x).toReal * fourierTail F1 (1 / 2) 1 x ^ 2 ≤
      peelOp 1 1 1 1 2 0 0) := by
  intro evenMap D2 D0 F1
  have hsingle : ∀ (i : Fin 3) (b : Bool),
      #(univ.filter fun p : Bool × Bool => evenMap p i = b) = 2 := by decide
  have hpair : ∀ (i j : Fin 3), i ≠ j → ∀ (b0 b1 : Bool),
      #(univ.filter fun p : Bool × Bool => evenMap p i = b0 ∧ evenMap p j = b1) = 1 := by
    decide
  have hmeas2 : ∀ s : Set (Fin 3 → Bool), ∀ [DecidablePred (· ∈ s)],
      D2.toOuterMeasure s =
        (#(univ.filter fun p : Bool × Bool => evenMap p ∈ s) : ENNReal) / 4 := by
    intro s hs
    let _ : DecidablePred (· ∈ evenMap ⁻¹' s) := fun p => hs (evenMap p)
    rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
      Fintype.card_prod, Fintype.card_bool, div_eq_mul_inv]
    rfl
  have hdep2 : Cslib.Probability.PMF.IsKWiseIndependentCoords 2 D2 := by
    intro U hU f
    classical
    rcases (show #U = 0 ∨ #U = 1 ∨ #U = 2 by omega) with h0 | h1 | h2
    · obtain rfl := card_eq_zero.1 h0
      rw [show {g : Fin 3 → Bool | ∀ i ∈ (∅ : Finset (Fin 3)), g i = f i} = Set.univ from
        Set.eq_univ_iff_forall.2 fun _ => by simp, hmeas2, prod_empty]
      simp [ENNReal.div_self]
    · obtain ⟨i, rfl⟩ := card_eq_one.1 h1
      simp [hmeas2, hsingle i (f i)]
    · have hmem : ∀ i ∈ U, ∃ j ∈ U, i ≠ j := fun i hi => by
        by_contra hnone
        have hsub : U ⊆ {i} := fun j hj => by
          rw [mem_singleton]; by_contra hne; exact hnone ⟨j, hj, Ne.symm hne⟩
        have := (card_le_card hsub).trans_eq (card_singleton i)
        omega
      obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < #U)
      obtain ⟨j, hj, hij⟩ := hmem i hi
      have hUeq : U = {i, j} := (eq_of_subset_of_card_le
        (insert_subset_iff.2 ⟨hi, singleton_subset_iff.2 hj⟩)
        (by rw [card_pair hij, h2])).symm
      rw [hUeq, prod_pair hij, hmeas2, hmeas2, hmeas2]
      have hfij : (univ.filter fun p : Bool × Bool =>
          evenMap p ∈ {g : Fin 3 → Bool | ∀ k ∈ ({i, j} : Finset (Fin 3)), g k = f k}) =
          univ.filter fun p : Bool × Bool => evenMap p i = f i ∧ evenMap p j = f j := by
        ext p; simp
      have hfi : (univ.filter fun p : Bool × Bool =>
          evenMap p ∈ {g : Fin 3 → Bool | g i = f i}) =
          univ.filter fun p : Bool × Bool => evenMap p i = f i := by ext p; simp
      have hfj : (univ.filter fun p : Bool × Bool =>
          evenMap p ∈ {g : Fin 3 → Bool | g j = f j}) =
          univ.filter fun p : Bool × Bool => evenMap p j = f j := by ext p; simp
      rw [hfij, hfi, hfj, hpair i j hij (f i) (f j), hsingle i (f i), hsingle j (f j)]
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp)
        (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
          (ENNReal.div_ne_top (by norm_num) (by norm_num)))]
      norm_num
  have hmarg2 : ∀ v : Fin 3, (D2.toOuterMeasure {x | x v = true}).toReal = 1 / 2 := fun v => by
    classical
    rw [hmeas2]
    have hf : (univ.filter fun p : Bool × Bool =>
        evenMap p ∈ {x : Fin 3 → Bool | x v = true}) =
        univ.filter fun p : Bool × Bool => evenMap p v = true := by ext p; simp
    rw [hf, hsingle v true]
    norm_num
  have htw2 : TWiseBer (1 / 2) 2 D2 := tWiseBer_of_isKWiseIndependentCoords hdep2 hmarg2
  have hdep0 : Cslib.Probability.PMF.IsKWiseIndependentCoords 0 D0 := fun U hU _ => by
    obtain rfl := card_eq_zero.1 (Nat.eq_zero_of_le_zero hU)
    rw [show {f : Fin 3 → Bool | ∀ i ∈ (∅ : Finset (Fin 3)), f i = _} = Set.univ from
      Set.eq_univ_iff_forall.2 fun _ => by simp,
      PMF.toOuterMeasure_apply, Set.indicator_univ, D0.tsum_coe, prod_empty]
  have hmarg0 : ∀ v : Fin 3, (D0.toOuterMeasure {x | x v = true}).toReal = 1 / 3 := fun v => by
    have hpre : (fun b (_ : Fin 3) => b) ⁻¹' {x : Fin 3 → Bool | x v = true} = {true} := by
      ext b; cases b <;> simp
    rw [PMF.toOuterMeasure_map_apply, hpre, PMF.toOuterMeasure_apply_singleton,
      Cslib.Probability.PMF.coin_apply_toReal]
    norm_num
  have htw0 : TWiseBer (1 / 3) 0 D0 := tWiseBer_of_isKWiseIndependentCoords hdep0 hmarg0
  have hnot3 : (D2 fun _ => true) ≠ 1 / 8 := by
    intro h
    simp only [D2, PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_prod, Fintype.card_bool] at h
    rw [tsum_fintype, sum_eq_zero] at h
    · rw [one_div] at h
      exact ENNReal.inv_ne_zero.2 (by norm_num) h.symm
    · intro p _
      have hne : (fun _ : Fin 3 => true) ≠ evenMap p := fun heq => by
        have h0 := congrFun heq 0
        have h1 := congrFun heq 1
        have h2 := congrFun heq 2
        dsimp only [evenMap] at h0 h1 h2
        rw [← h0, ← h1] at h2
        exact Bool.false_ne_true h2.symm
      simp [hne]
  have hpeel1 := expect_fourierTail_pow_le_of_le_half (k := 1) (m := 1) (q := 1 / 2) F1
    (by norm_num) (by norm_num) D2 htw2
  rw [show (1 - (1 / 2 : ℝ)) / (1 / 2) / (1 : ℝ) = 1 by norm_num,
    show 2 * 1 = 2 by norm_num] at hpeel1
  exact ⟨htw2, hnot3, htw0, hpeel1⟩

/-- Disjoint-petal matching ratio & exact `M = 16` (`w = 2`) and `M = 8` (`w = 3`) witnesses. -/
example :
    let F16 := disjointPetalFamily 16 2 (r := 4) (by norm_num) (by norm_num)
    let F8 := disjointPetalFamily 8 3 (r := 2) (by norm_num) (by norm_num)
    (𝔼 x, fourierTail F16 (1 / 2) 2 x ^ 2) / levelWeight 1 (fourierTail F16 (1 / 2) 1) = 1 / 2 ∧
    (𝔼 x, fourierTail F8 (1 / 2) 2 x ^ 2) / levelWeight 1 (fourierTail F8 (1 / 2) 1) = 4 / 3 ∧
    𝔼 x, |(if (1 : ℝ) ≤ normalizedEval F16 (1 / 2) x then (1 : ℝ) else 0) -
          (if (1 : ℝ) ≤ fourierLow F16 (1 / 2) 2 x then 1 else 0)| = 203307177 / 1073741824 := by
  intro F16 F8
  have h16 := (disjointPetalFamily_tail_to_linear_ratio (M := 16) (w := 2) (r := 4)
    (by omega) (by norm_num) (by norm_num)).2.2
  have h8 := (disjointPetalFamily_tail_to_linear_ratio (M := 8) (w := 3) (r := 2)
    (by omega) (by norm_num) (by norm_num)).2.2
  have hdis := disjointMatching_disagree_expect (M := 16) (r := 4) (by norm_num) (by norm_num)
  have hfl := disjointMatching_exact_floors.2.2.2
  refine ⟨by rw [h16]; norm_num, by rw [h8]; norm_num, by rw [hdis, hfl]⟩

/-- Signed parity `K_{3,3}` (`n = 6`): vanishing linear part, `1 / 2` linearization floor, and
strictly sub-`n` degree-4 `IsGapSandwiched 4 (1 / 4)` (`1 / 4 < 1 / 2`). -/
example :
    levelWeight 1 (fourierTail (signedParityBipartiteFamily 3 (by omega)) (1 / 2) 1) = 0 ∧
    𝔼 x, |(if (0 : ℝ) ≤ normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) x
      then (1 : ℝ) else 0) - 0| = 1 / 2 ∧
    IsGapSandwiched 4 (1 / 4) (fun x : Fin 3 ⊕ Fin 3 → Bool =>
      if (0 : ℝ) ≤ normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) x
      then 1 else 0) :=
  ⟨signedParityBipartite_levelOneWeight_zero (by omega),
   signedParityK33_const_disagree_half 0 (Or.inl rfl),
   signedParityK33_isGapSandwiched_deg4⟩

/-- Monotone `q = 9 / 10` dictator sharpness (`73 / 729 > 28 / 729`, `73 / 729 ≤ 4 / 27`)
and `q ≪ 1 / 2` squared `L² → L^{2m}` non-deflation separation (`> 4x` and `> 19x`). -/
example :
    (28 / 729 : ℝ) < biasedXiMoment (9 / 10) 4 ∧
    biasedXiMoment (9 / 10) 4 ≤ peelOp 1 1 (1 / 9) 1 4 0 0 ∧
    4 * peelOp 1 1 (9 / 100) (9 / 100) 8 0 0 < (100 : ℝ)⁻¹ ^ 4 * biasedXiMoment (1 / 10) 8 ∧
    19 * peelOp 1 1 (19 / 200) (19 / 200) 6 0 0 < (200 : ℝ)⁻¹ ^ 3 * biasedXiMoment (1 / 20) 6 := by
  have hm := monotone_dictator_q_nine_tenths
  have hs := biased_l2_separation_witnesses
  exact ⟨by linarith [hm.1, hm.2.1, hm.2.2.1], hm.2.2.2.1, hs.2.1, hs.2.2⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.SpreadFourierTail
