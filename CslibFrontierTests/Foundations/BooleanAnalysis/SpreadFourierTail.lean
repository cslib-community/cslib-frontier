/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.BooleanAnalysis.SpreadFourierTail.LinearizationLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Support-Spread `k`-Jump Fourier-Tail Peeling, 2-Line BB, and Linearization Sharpness

Concrete instantiations, matched controls across `q = 1/2`, `q < 1/2`, and `q > 1/2`, exact
disjoint-petal matching and signed parity `K_{3,3}` separation checks, and axiom audits for
`CslibFrontier.Foundations.BooleanAnalysis.SpreadFourierTail` and its submodules.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.BooleanAnalysis.SpreadFourierTail

open Cslib.BitString Finset
open scoped BigOperators

/-- Concrete `K_{6,6}` sharpness: `W_1 = 1 / 3` matches `w / r = 2 / 6`, `m = 1` tail variance
equals `1 / 36 = directBBSum 2 2 1 6 = peelOp 2 2 (1/6) (1/6) 2 0 0`, and `m = 2` moment is bounded
by `505 / 46656 < 1 / 16`. -/
example :
    let F := bipartiteFamily 6 (by omega)
    levelOneWeight F = 1 / 3 ∧
    𝔼 x, fourierTail F (1 / 2) 2 x ^ 2 = 1 / 36 ∧
    𝔼 x, fourierTail F (1 / 2) 2 x ^ 2 = directBBSum 2 2 1 6 ∧
    𝔼 x, fourierTail F (1 / 2) 2 x ^ 4 ≤ 1 / 16 ∧
    peelOp 2 2 (1 / 6) (1 / 6) 4 0 0 < 1 / 16 := by
  intro F
  have hw1 := bipartiteFamily_levelOneWeight (r := 6) (by omega)
  have hsq := bipartiteFamily_tail_sq_expect (r := 6) (by omega)
  have hbb := expect_fourierTail_half_pow_le_two_two (m := 2) F (by omega)
  have hwit := directBBSum_k66_and_sub_c0_witnesses
  refine ⟨by rw [hw1]; norm_num, by rw [hsq]; norm_num,
    by rw [hsq, hwit.1]; norm_num, by norm_num at hbb ⊢; exact hbb,
    by rw [hwit.2.2.1]; norm_num⟩

/-- Concrete `q = 1 / 4` vs. `q = 3 / 4` biased peeling on `K_{6,6}` under `productBerPMF`:
the monotone `q = 3 / 4` variable-exact `u_q^{|U|}` bound `1 / 324` is strictly sharper than the
non-monotone `q = 3 / 4` dual bound `1 / 4`, and transfers identically to anti-monotone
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
  have h2 := expect_fourierTail_pow_le_monotone_gt_half (k := 2) (m := 1) (q := 3 / 4) F
    (by norm_num) (by norm_num) (fun _ => rfl) (productBerPMF (by norm_num) (by norm_num))
    (product_bernoulli_tWiseBer (by norm_num) (by norm_num) _)
  have h3 := expect_fourierTail_pow_le_antimonotone_lt_half (k := 2) (m := 1) (q := 1 / 4) F.flip
    (by norm_num) (by norm_num) (fun _ => rfl) (productBerPMF (by norm_num) (by norm_num))
    (product_bernoulli_tWiseBer (by norm_num) (by norm_num) _)
  norm_num at h1 h2 h3
  exact ⟨h1.trans_eq hpeel_half, h2.trans_eq hpeel_mon, h3.trans_eq hpeel_mon⟩

/-- End-to-end instantiation of the unified 6-part frontier theorem
`spread_fourier_tail_moments_and_sandwich` on `K_{6,6}` (`m = 1`, `k = 2`, `γ = 1`). -/
example :
    let F := bipartiteFamily 6 (by omega)
    (∑ x, (productBerPMF (ι := Fin 6 ⊕ Fin 6) (q := 1 / 2) (by norm_num) (by norm_num) x).toReal *
        fourierTail F (1 / 2) 2 x ^ 2 ≤ 1 / 36) ∧
    (𝔼 x, fourierTail F (1 / 2) 2 x ^ 2 ≤ 1 / 36) ∧
    IsGapSandwiched 4 (19 / 18)
      (fun x => if (1 : ℝ) ≤ normalizedEval F (1 / 2) x then 1 else 0) := by
  intro F
  have hmain := spread_fourier_tail_moments_and_sandwich (k := 2) (m := 1) (d := 0)
    (q := 1 / 2) (θ := 1) (γ := 1) (δ := 1) F (by omega) (by norm_num) (by norm_num)
    (by norm_num) (productBerPMF (by norm_num) (by norm_num))
    (product_bernoulli_tWiseBer (by norm_num) (by norm_num) _)
    (fun _ => 0) (fun _ => 1)
    (const_mem_lowDegree 0 0) (const_mem_lowDegree 0 1)
    (fun x => by split_ifs <;> norm_num)
    (fun x => by split_ifs <;> norm_num)
    (by rw [show (fun _ : Fin 6 ⊕ Fin 6 → Bool => (1 : ℝ) - 0) = fun _ => 1 by funext _; ring,
      expect_const univ_nonempty])
  have h1 := hmain.1 (by norm_num)
  have h5 := hmain.2.2.2.2.1
  have h6 := hmain.2.2.2.2.2
  have hwit := directBBSum_k66_and_sub_c0_witnesses
  norm_num at h1 h5 h6
  rw [hwit.2.1] at h1
  rw [hwit.1] at h5 h6
  norm_num at h6
  exact ⟨h1, h5, h6⟩

/-- Disjoint-petal matching ratio & exact `M = 16` (`w = 2`) and `M = 8` (`w = 3`) witnesses. -/
example :
    let F16 := disjointPetalFamily 16 2 (by omega) (r := 4) (by norm_num) (by norm_num)
    let F8 := disjointPetalFamily 8 3 (by omega) (r := 2) (by norm_num) (by norm_num)
    (𝔼 x, fourierTail F16 (1 / 2) 2 x ^ 2) / levelOneWeight F16 = 1 / 2 ∧
    (𝔼 x, fourierTail F8 (1 / 2) 2 x ^ 2) / levelOneWeight F8 = 4 / 3 ∧
    𝔼 x, |(if (1 : ℝ) ≤ normalizedEval F16 (1 / 2) x then (1 : ℝ) else 0) -
          (if (1 : ℝ) ≤ fourierLow F16 (1 / 2) 2 x then 1 else 0)| = 203307177 / 1073741824 := by
  intro F16 F8
  have h16 := (disjointPetalFamily_tail_to_linear_ratio (M := 16) (w := 2) (r := 4)
    (by omega) (by omega) (by norm_num) (by norm_num)).2.2
  have h8 := (disjointPetalFamily_tail_to_linear_ratio (M := 8) (w := 3) (r := 2)
    (by omega) (by omega) (by norm_num) (by norm_num)).2.2
  have hdis := disjointMatching_disagree_expect (M := 16) (r := 4)
    (by omega) (by norm_num) (by norm_num)
  have hfl := disjointMatching_exact_floors.2.2.2
  refine ⟨by rw [h16]; norm_num, by rw [h8]; norm_num, by rw [hdis, hfl]⟩

/-- Signed parity `K_{3,3}` (`n = 6`): vanishing linear part, `1 / 2` linearization floor, and
strictly sub-`n` degree-4 `IsGapSandwiched 4 (1 / 4)` (`1 / 4 < 1 / 2`). -/
example :
    levelOneWeight (signedParityBipartiteFamily 3 (by omega)) = 0 ∧
    𝔼 x, |(if (0 : ℝ) ≤ normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) x
      then (1 : ℝ) else 0) - 0| = 1 / 2 ∧
    IsGapSandwiched 4 (1 / 4) (fun x : Fin 3 ⊕ Fin 3 → Bool =>
      if (0 : ℝ) ≤ normalizedEval (signedParityBipartiteFamily 3 (by omega)) (1 / 2) x
      then 1 else 0) :=
  ⟨signedParityK33_linearization_vs_sandwich_separation.1,
   signedParityK33_const_disagree_half 0 (Or.inl rfl),
   signedParityK33_linearization_vs_sandwich_separation.2.2.2⟩

/-- `PR-2` monotone `q = 9 / 10` dictator sharpness (`73 / 729 > 28 / 729`, `73 / 729 ≤ 4 / 27`)
and `q ≪ 1 / 2` `L² → L^{2m}` non-deflation separation (`> 4x` and `> 19x`). -/
example :
    (28 / 729 : ℝ) < biasedXiMoment (9 / 10) 4 ∧
    biasedXiMoment (9 / 10) 4 ≤ peelOp 1 1 (1 / 9) 1 4 0 0 ∧
    4 * peelOp 1 1 (9 / 100) (9 / 100) 8 0 0 < (100 : ℝ)⁻¹ ^ 4 * biasedXiMoment (1 / 10) 8 ∧
    19 * peelOp 1 1 (19 / 200) (19 / 200) 6 0 0 < (200 : ℝ)⁻¹ ^ 3 * biasedXiMoment (1 / 20) 6 := by
  have hm := monotone_dictator_q_nine_tenths
  have hs := biased_l2_separation_witnesses
  exact ⟨by linarith [hm.1, hm.2.1, hm.2.2.1], hm.2.2.2.1, hs.2.1, hs.2.2⟩

-- Axiom audits for all headline theorems (standard three axioms only).

/-- info: 'Cslib.BitString.signedConjunction_normalizedEval_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.signedConjunction_normalizedEval_eq_sum

/-- info: 'Cslib.BitString.biasedXiMoment_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.biasedXiMoment_bounds

/-- info: 'Cslib.BitString.fourierTail_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.fourierTail_flip

/-- info: 'Cslib.BitString.product_bernoulli_tWiseBer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.product_bernoulli_tWiseBer

/-- info: 'Cslib.BitString.tWiseBer_flipPMF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.tWiseBer_flipPMF

/-- info: 'Cslib.BitString.peelSum_le_peelOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.peelSum_le_peelOp

/-- info: 'Cslib.BitString.expect_fourierTail_pow_le_of_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.expect_fourierTail_pow_le_of_le_half

/-- info: 'Cslib.BitString.expect_fourierTail_pow_le_of_gt_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.expect_fourierTail_pow_le_of_gt_half

/-- info: 'Cslib.BitString.expect_fourierTail_pow_le_monotone_gt_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.expect_fourierTail_pow_le_monotone_gt_half

/-- info: 'Cslib.BitString.expect_fourierTail_pow_le_antimonotone_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.expect_fourierTail_pow_le_antimonotone_lt_half

/-- info: 'Cslib.BitString.expect_fourierTail_half_pow_le_directBBSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.expect_fourierTail_half_pow_le_directBBSum

/-- info: 'Cslib.BitString.levelOneWeight_le_div_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.levelOneWeight_le_div_r

/-- info: 'Cslib.BitString.levelOneWeight_le_of_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.levelOneWeight_le_of_regular

/-- info: 'Cslib.BitString.isGapSandwiched_normalizedEval_linearized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.isGapSandwiched_normalizedEval_linearized

/-- info: 'Cslib.BitString.spread_fourier_tail_moments_and_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.spread_fourier_tail_moments_and_sandwich

/-- info: 'Cslib.BitString.bipartiteFamily_levelOneWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.bipartiteFamily_levelOneWeight

/-- info: 'Cslib.BitString.bipartiteFamily_tail_sq_expect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.bipartiteFamily_tail_sq_expect

/-- info: 'Cslib.BitString.disjointPetalFamily_tail_to_linear_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.disjointPetalFamily_tail_to_linear_ratio

/-- info: 'Cslib.BitString.disjointMatching_disagree_expect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.disjointMatching_disagree_expect

/-- info: 'Cslib.BitString.disjointMatching_exact_floors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.disjointMatching_exact_floors

/-- info: 'Cslib.BitString.monotone_dictator_q_nine_tenths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.monotone_dictator_q_nine_tenths

/-- info: 'Cslib.BitString.biased_l2_separation_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.biased_l2_separation_witnesses

/-- info: 'Cslib.BitString.directBBSum_k66_and_sub_c0_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.directBBSum_k66_and_sub_c0_witnesses

/-- info: 'Cslib.BitString.nonneg_penalty_linearization_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.nonneg_penalty_linearization_floor

/-- info: 'Cslib.BitString.disjointMatching_sixteen_linearization_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.disjointMatching_sixteen_linearization_floor

/-- info: 'Cslib.BitString.signedParityBipartite_normalizedEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.signedParityBipartite_normalizedEval

/-- info: 'Cslib.BitString.signedParityBipartite_fourierLow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.signedParityBipartite_fourierLow_zero

/-- info: 'Cslib.BitString.signedParityBipartite_levelOneWeight_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.signedParityBipartite_levelOneWeight_zero

/-- info: 'Cslib.BitString.signedParityK33_linearization_vs_sandwich_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.BitString.signedParityK33_linearization_vs_sandwich_separation

end CslibFrontierTests.Foundations.BooleanAnalysis.SpreadFourierTail
