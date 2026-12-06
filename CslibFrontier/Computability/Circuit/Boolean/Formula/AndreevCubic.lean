/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Foundations.Data.Nat.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Andreev's Almost Cubic Formula Lower Bound via Håstad Shrinkage

For Andreev's block-parity function `Boolean.andreev b m` [Andreev1987], choose
`m = 2 ^ b / b` and let `N = 2 ^ b + b * m`. Applying quadratic formula shrinkage to the
fixed-table function yields an almost cubic bound with an explicit polylogarithmic loss.

## Main results

- `Cslib.Circuits.Boolean.andreev_almost_cubic_formulaSize_lower_bound` shows
  `Ω(N^3 / ((log₂ N)^(9/2) (log₂ log₂ N)^2))` formula leaf size. The library's hard-table
  estimate gives a weaker polylogarithmic factor than the one in
  [Hastad1998, Theorem 8.1, author's PDF p. 16].
- `Cslib.Circuits.Boolean.pow_three_sub_le_formulaSize_andreev` absorbs that factor to
  obtain the eventual `N^(3 - ε)` bound for each real `ε > 0`.

## References

- [Andreev1987] A. E. Andreev, *On a method for obtaining more than quadratic effective
  lower bounds for the complexity of π-schemes*.
- [Hastad1998] J. Håstad, *The shrinkage exponent of De Morgan formulas is 2*,
  SIAM J. Comput. 27(1), 48–64 (1998).
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.Circuits.Formula.Hastad Cslib.BitString Finset Function Filter

section ProbabilisticBlockHitting

/-- The event that a random restriction fixes all variables of some parity block
`andreevBlock b m j` has `R_p`-probability at most `b * (1 - p) ^ m`. -/
private theorem rpProb_exists_andreevBlock_empty_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b m : ℕ) :
    rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) =>
        ∃ j : Fin b, (ρ.free ∩ andreevBlock b m j) = ∅) ≤
      (b : ℝ) * (1 - p) ^ m := by
  let blockEv : Fin b → Finset (PartialAssignment (Fin (2 ^ b + b * m))) := fun j =>
    Finset.univ.filter fun ρ => ∀ i ∈ andreevBlock b m j, ρ i ≠ none
  have hsub :
      (Finset.univ.filter fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) =>
          ∃ j : Fin b, (ρ.free ∩ andreevBlock b m j) = ∅) ⊆
        Finset.univ.biUnion blockEv := by
    intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    rcases hρ with ⟨j, hj⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    simp only [blockEv, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi hnone
    have hmem : i ∈ ρ.free ∩ andreevBlock b m j :=
      Finset.mem_inter.mpr ⟨PartialAssignment.mem_free.mpr hnone, hi⟩
    rw [hj] at hmem
    exact Finset.notMem_empty i hmem
  calc
    rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) =>
        ∃ j : Fin b, (ρ.free ∩ andreevBlock b m j) = ∅)
        ≤ rpProb p (Finset.univ.biUnion blockEv) := rpProb_mono hp0 hp1 hsub
    _ ≤ ∑ j : Fin b, rpProb p (blockEv j) := rpProb_biUnion_le hp0 hp1 Finset.univ blockEv
    _ = ∑ _j : Fin b, (1 - p) ^ m := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [rpProb_block_empty_eq p (andreevBlock b m j), card_andreevBlock]
    _ = (b : ℝ) * (1 - p) ^ m := by simp

end ProbabilisticBlockHitting

section BridgeToAndreev

/-- If `rpProb p (badBlocks b m) ≤ 1 / 2`, then the expected formula size of the fixed-table
Andreev function `andreev b m ∘ (andreevFixTable b m h).fill` under `R_p` is at least
`(1 / 2) * L(h)`. -/
private theorem half_formulaSize_le_rpExpect_andreevFixTable {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {b m : ℕ} (h : BooleanFunction b)
    (hbad : rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) =>
        ∃ j : Fin b, (ρ.free ∩ andreevBlock b m j) = ∅) ≤ 1 / 2) :
    (1 / 2 : ℝ) * (formulaSize h : ℝ) ≤
      rpExpect p (fun ρ =>
        (formulaSize ((andreev b m ∘ (andreevFixTable b m h).fill) ∘ ρ.fill) : ℝ)) := by
  let bad := Finset.univ.filter fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) =>
    ∃ j : Fin b, (ρ.free ∩ andreevBlock b m j) = ∅
  let good := badᶜ
  have hsum1 : rpProb p good + rpProb p bad = 1 :=
    (Finset.sum_compl_add_sum bad (rpWeight p)).trans (sum_rpWeight_eq_one p)
  have hgood_prob : (1 / 2 : ℝ) ≤ rpProb p good := by linarith
  have hgood_lb : ∀ ρ ∈ good,
      (formulaSize h : ℝ) ≤
        (formulaSize ((andreev b m ∘ (andreevFixTable b m h).fill) ∘ ρ.fill) : ℝ) := by
    intro ρ hρ
    have hnot : ρ ∉ bad := Finset.mem_compl.mp hρ
    have hblocks_ρ : ∀ j : Fin b, (ρ.free ∩ andreevBlock b m j).Nonempty := by
      intro j
      rw [← Finset.ne_empty_iff_nonempty]
      intro hempty
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hempty⟩)
    let σ := union (andreevFixTable b m h) ρ
    have hext : σ.Extends (andreevFixTable b m h) := by
      intro i v hv
      simp [σ, hv]
    have hblocks_σ : ∀ j : Fin b, (σ.free ∩ andreevBlock b m j).Nonempty := by
      intro j
      obtain ⟨i, hi⟩ := hblocks_ρ j
      rw [Finset.mem_inter, PartialAssignment.mem_free] at hi
      have hi0 : andreevFixTable b m h i = none :=
        PartialAssignment.mem_free.mp (andreevBlock_subset_free_andreevFixTable b m h j hi.2)
      refine ⟨i, Finset.mem_inter.mpr ⟨PartialAssignment.mem_free.mpr ?_, hi.2⟩⟩
      simp [σ, hi0, hi.1]
    have hcomp_eq :
      (andreev b m ∘ (andreevFixTable b m h).fill) ∘ ρ.fill = andreev b m ∘ σ.fill := by
      funext w
      dsimp only [Function.comp]
      rw [fill_union]
    rw [hcomp_eq]
    exact_mod_cast formulaSize_le_of_andreevBlock_nonempty hext hblocks_σ
  calc
    (1 / 2 : ℝ) * (formulaSize h : ℝ) ≤ (formulaSize h : ℝ) * rpProb p good := by
      rw [mul_comm (1 / 2 : ℝ)]
      gcongr
    _ = rpExpect p (fun ρ => (formulaSize h : ℝ) * (if ρ ∈ good then 1 else 0)) := by
      rw [rpExpect_const_mul, rpExpect_indicator]
    _ ≤ _ := rpExpect_mono hp0 hp1 fun ρ => by
      split_ifs with hρ
      · simpa only [mul_one] using hgood_lb ρ hρ
      · simp only [mul_zero, Nat.cast_nonneg]

end BridgeToAndreev

section CubicAndAlmostCubicBounds

private theorem andreev_input_bounds (b : ℕ) :
    let N : ℝ := ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ)
    (2 ^ b : ℝ) ≤ N ∧ N ≤ 2 * (2 ^ b : ℝ) ∧
      (b : ℝ) ≤ Real.logb 2 N ∧ Real.logb 2 N ≤ (b : ℝ) + 1 := by
  let m := 2 ^ b / b
  let N : ℝ := ((2 ^ b + b * m : ℕ) : ℝ)
  have hN_ge : (2 ^ b : ℝ) ≤ N := by
    simp only [N]
    exact_mod_cast Nat.le_add_right (2 ^ b) (b * m)
  have hN_le : N ≤ 2 * (2 ^ b : ℝ) := by
    simp only [N]
    have hmul : b * m ≤ 2 ^ b := Nat.mul_div_le (2 ^ b) b
    exact_mod_cast (by omega : 2 ^ b + b * m ≤ 2 * 2 ^ b)
  have hlogN_ge : (b : ℝ) ≤ Real.logb 2 N := by
    rw [← Real.logb_two_pow b]
    exact Real.logb_le_logb_of_le one_lt_two (by positivity) hN_ge
  have hlogN_le : Real.logb 2 N ≤ (b : ℝ) + 1 := by
    calc
      Real.logb 2 N ≤ Real.logb 2 (2 * (2 : ℝ) ^ b) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) hN_le
      _ = 1 + (b : ℝ) := by
        rw [Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two,
          Real.logb_two_pow]
      _ = (b : ℝ) + 1 := by ring
  exact ⟨hN_ge, hN_le, hlogN_ge, hlogN_le⟩

private theorem andreev_block_size_bounds {b : ℕ} (hb : 1 ≤ b)
    (hpoly6 : 1000000 * b ^ 6 ≤ 2 ^ b) :
    let m := 2 ^ b / b
    1 ≤ m ∧ (2 ^ b : ℝ) / (2 * (b : ℝ)) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ (2 ^ b : ℝ) / (b : ℝ) := by
  let m := 2 ^ b / b
  have h2b_ge : 4 * b ^ 2 ≤ 2 ^ b :=
    (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by omega) (by norm_num))).trans hpoly6
  have hm_pos_nat : 1 ≤ m := by
    have h1 : b ≤ 2 ^ b := by nlinarith
    exact Nat.div_pos h1 (by omega)
  have hm_ge : (2 ^ b : ℝ) / (2 * (b : ℝ)) ≤ (m : ℝ) := by
    have hdiv : 2 ^ b < b * (m + 1) := Nat.lt_mul_div_succ (2 ^ b) (by omega)
    have hdiv_r : (2 ^ b : ℝ) < (b : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hdiv
    have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
    have h1_le : (1 : ℝ) ≤ (2 ^ b : ℝ) / (2 * (b : ℝ)) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast (by nlinarith : 2 * b ≤ 2 ^ b)
    have hdiv_m : (2 ^ b : ℝ) / (b : ℝ) - 1 < (m : ℝ) := by
      rw [div_sub_one hb_pos.ne', div_lt_iff₀ hb_pos]
      nlinarith
    have hhalf : (2 ^ b : ℝ) / (b : ℝ) - (2 ^ b : ℝ) / (2 * (b : ℝ)) =
        (2 ^ b : ℝ) / (2 * (b : ℝ)) := by ring
    linarith [h1_le, hhalf, hdiv_m]
  have hm_le : (m : ℝ) ≤ (2 ^ b : ℝ) / (b : ℝ) := by
    have hmul : b * m ≤ 2 ^ b := Nat.mul_div_le (2 ^ b) b
    have hmul_r : (b : ℝ) * (m : ℝ) ≤ (2 ^ b : ℝ) := by exact_mod_cast hmul
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact ⟨hm_pos_nat, hm_ge, hm_le⟩

private theorem rpProb_andreevBlock_empty_at_log {b m : ℕ} (hb : 0 < b) (hm : 0 < m)
    {p : ℝ} (hp : p = Real.log (2 * (b : ℝ)) / (m : ℝ))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) =>
      ∃ j : Fin b, (ρ.free ∩ andreevBlock b m j) = ∅) ≤ 1 / 2 := by
  have h1 := rpProb_exists_andreevBlock_empty_le hp0 hp1 b m
  have hmLog : Real.log (2 * (b : ℝ)) = (m : ℝ) * p := by
    rw [hp]
    field_simp
  refine h1.trans ((mul_le_mul_of_nonneg_left (Real.one_sub_pow_le_exp hp1 hmLog.le)
    (Nat.cast_nonneg b)).trans_eq ?_)
  rw [Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

private theorem andreev_shrinkage_sandwich {b m : ℕ} (hb : 0 < b) {p : ℝ}
    (hp0 : 0 < p) (hp15 : p ≤ 1 / 5) {h : BooleanFunction b}
    (hh : 2 ^ b < 3 * b * formulaSize h)
    (hbad : rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) =>
      ∃ j : Fin b, (ρ.free ∩ andreevBlock b m j) = ∅) ≤ 1 / 2) :
    (2 ^ b : ℝ) / (6 * (b : ℝ)) ≤
      12000 * p ^ 2 * (formulaSize (andreev b m) : ℝ) * Real.logb 2 (1 / p) *
          Real.sqrt (Real.logb 2 (1 / p)) +
        2 * p * Real.sqrt (formulaSize (andreev b m) : ℝ) := by
  have hp1 : p ≤ 1 := by linarith
  let g : BooleanFunction (2 ^ b + b * m) := andreev b m ∘ (andreevFixTable b m h).fill
  have hexp_lb : (1 / 2 : ℝ) * (formulaSize h : ℝ) ≤
      rpExpect p (fun ρ => (formulaSize (g ∘ ρ.fill) : ℝ)) :=
    half_formulaSize_le_rpExpect_andreevFixTable hp0.le hp1 h hbad
  obtain ⟨f, hf_comp, hf_sz⟩ := exists_computes_leafSize_eq g
  have hexp_ub := expected_formulaSize_restrict_le hp0 hp1 f
  rw [show f.eval interpretation = g from funext fun x => hf_comp x] at hexp_ub
  have hLf_le : (f.leafSize : ℝ) ≤ (formulaSize (andreev b m) : ℝ) := by
    rw [hf_sz]
    exact_mod_cast formulaSize_comp_fill_le (andreev b m) (andreevFixTable b m h)
  have hh_r : (2 ^ b : ℝ) < 3 * (b : ℝ) * (formulaSize h : ℝ) := by exact_mod_cast hh
  have h6b : (2 ^ b : ℝ) / (6 * (b : ℝ)) < (1 / 2 : ℝ) * (formulaSize h : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h1p_ge5 : (5 : ℝ) ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
  have hlogp_0 : 0 ≤ Real.logb 2 (1 / p) := Real.logb_nonneg one_lt_two (by linarith)
  have hM_bound :
      Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ))) ≤ Real.logb 2 (1 / p) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity)
      (max_le (by linarith) (min_le_left _ _))
  have hM_nonneg : 0 ≤ Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ))) :=
    Real.logb_nonneg one_lt_two ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
  have hterm1 :
      12000 * p ^ 2 * (f.leafSize : ℝ) * Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ))) *
          Real.sqrt (Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ)))) ≤
        12000 * p ^ 2 * (formulaSize (andreev b m) : ℝ) * Real.logb 2 (1 / p) *
          Real.sqrt (Real.logb 2 (1 / p)) := by
    gcongr
  have hterm2 :
      2 * p * Real.sqrt (f.leafSize : ℝ) ≤
        2 * p * Real.sqrt (formulaSize (andreev b m) : ℝ) := by
    gcongr
  linarith [h6b, hexp_lb, hexp_ub, hterm1, hterm2]

private theorem andreev_restriction_log_bounds {b m : ℕ} (hb64 : 64 ≤ b) {N p : ℝ}
    (hlogN_ge : (b : ℝ) ≤ Real.logb 2 N)
    (hm_le : (m : ℝ) ≤ (2 ^ b : ℝ) / (b : ℝ))
    (hp : p = Real.log (2 * (b : ℝ)) / (m : ℝ))
    (hlog_pos : 0 < Real.log (2 * (b : ℝ))) (hp0 : 0 < p) :
    (6 : ℝ) ≤ Real.logb 2 (Real.logb 2 N) ∧
      Real.log (2 * (b : ℝ)) ≤ Real.logb 2 (Real.logb 2 N) * 2 ∧
      Real.logb 2 (1 / p) ≤ (b : ℝ) := by
  have hloglogN_ge : (6 : ℝ) ≤ Real.logb 2 (Real.logb 2 N) := by
    have h64 : (64 : ℝ) ≤ Real.logb 2 N := le_trans (by exact_mod_cast hb64) hlogN_ge
    have h6_eq : (6 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) := by
      rw [Real.logb_two_pow]; norm_num
    rw [h6_eq]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num at h64 ⊢; linarith)
  have hlog2b_le : Real.log (2 * (b : ℝ)) ≤ Real.logb 2 (Real.logb 2 N) * 2 := by
    have hlog2_le : Real.log 2 ≤ 1 :=
      Real.log_two_lt_one.le
    have hdiv : Real.log (2 * (b : ℝ)) ≤ Real.logb 2 (2 * (b : ℝ)) := by
      rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
      exact mul_le_of_le_one_right hlog_pos.le hlog2_le
    have h2b_le : (2 * (b : ℝ)) ≤ (Real.logb 2 N) ^ 2 := by
      have hb_le_N : (b : ℝ) ≤ Real.logb 2 N := hlogN_ge
      nlinarith [show (64 : ℝ) ≤ (b : ℝ) by exact_mod_cast hb64]
    have hlogb_sq : Real.logb 2 (2 * (b : ℝ)) ≤ 2 * Real.logb 2 (Real.logb 2 N) := by
      calc
        Real.logb 2 (2 * (b : ℝ)) ≤ Real.logb 2 ((Real.logb 2 N) ^ 2) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) h2b_le
        _ = 2 * Real.logb 2 (Real.logb 2 N) := by
          rw [Real.logb_pow]; norm_num
    linarith
  have h1p_le_2b : 1 / p ≤ (2 : ℝ) ^ b := by
    have hlog_ge1 : 1 ≤ Real.log (2 * (b : ℝ)) :=
      (Real.one_lt_log_of_three_le (by exact_mod_cast (by omega : 3 ≤ 2 * b))).le
    calc
      1 / p = (m : ℝ) / Real.log (2 * (b : ℝ)) := by simp [hp, one_div]
      _ ≤ (m : ℝ) := div_le_self (Nat.cast_nonneg _) hlog_ge1
      _ ≤ (2 ^ b : ℝ) / (b : ℝ) := hm_le
      _ ≤ (2 ^ b : ℝ) := div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ b))
  have hlogp_le_b : Real.logb 2 (1 / p) ≤ (b : ℝ) := by
    calc
      Real.logb 2 (1 / p) ≤ Real.logb 2 ((2 : ℝ) ^ b) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) h1p_le_2b
      _ = (b : ℝ) := by rw [Real.logb_two_pow]
  exact ⟨hloglogN_ge, hlog2b_le, hlogp_le_b⟩

private theorem andreev_sqrt_term_le {b : ℕ} (hb : 0 < b) (hpoly6 : 1000000 * b ^ 6 ≤ 2 ^ b) {N
  L p : ℝ}
    (hN_pos : 0 < N) (hN_le : N ≤ 2 * (2 ^ b : ℝ)) (hL_le_N3 : L ≤ N ^ 3)
    (hlog_le : Real.log (2 * (b : ℝ)) ≤ 2 * (b : ℝ)) (hp0 : 0 ≤ p)
    (hp_le : p ≤ 4 * (b : ℝ) * Real.log (2 * (b : ℝ)) / N) :
    2 * p * Real.sqrt L ≤ (2 ^ b : ℝ) / (12 * (b : ℝ)) := by
  have hsqrt_L : Real.sqrt L ≤ N * Real.sqrt N := by
    have hsq : L ≤ (N * Real.sqrt N) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hN_pos.le]
      linarith [show N ^ 3 = N ^ 2 * N by ring]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have h1 : 2 * p * Real.sqrt L ≤ 8 * (b : ℝ) * Real.log (2 * (b : ℝ)) * Real.sqrt N := by
    have hm := mul_le_mul hp_le hsqrt_L (Real.sqrt_nonneg _) (hp0.trans hp_le)
    have hne : N ≠ 0 := hN_pos.ne'
    calc
      2 * p * Real.sqrt L ≤ 2 * (4 * (b : ℝ) * Real.log (2 * (b : ℝ)) / N * (N * Real.sqrt N)) :=
        by linarith
      _ = 8 * (b : ℝ) * Real.log (2 * (b : ℝ)) * Real.sqrt N := by field_simp; ring
  have hN_sqrt : Real.sqrt N ≤ 2 * Real.sqrt (2 ^ b : ℝ) := by
    have hsq : N ≤ (2 * Real.sqrt (2 ^ b : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith [hN_le]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have h2 : 8 * (b : ℝ) * Real.log (2 * (b : ℝ)) * Real.sqrt N ≤
      32 * (b : ℝ) ^ 2 * Real.sqrt (2 ^ b : ℝ) := by
    have hm := mul_le_mul hlog_le hN_sqrt (Real.sqrt_nonneg _) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 8 * (b : ℝ))
    calc
      8 * (b : ℝ) * Real.log (2 * (b : ℝ)) * Real.sqrt N
          = 8 * (b : ℝ) * (Real.log (2 * (b : ℝ)) * Real.sqrt N) := by ring
      _ ≤ 8 * (b : ℝ) * (2 * (b : ℝ) * (2 * Real.sqrt (2 ^ b : ℝ))) := hm2
      _ = 32 * (b : ℝ) ^ 2 * Real.sqrt (2 ^ b : ℝ) := by ring
  have hpoly_rt : 32 * (b : ℝ) ^ 2 * (12 * (b : ℝ)) * Real.sqrt (2 ^ b : ℝ) ≤ (2 ^ b : ℝ) := by
    have hsq : (384 * (b : ℝ) ^ 3) ^ 2 ≤ (2 ^ b : ℝ) := by
      have h384 : (384 : ℝ) ^ 2 ≤ 1000000 := by norm_num
      have h6 : (384 * (b : ℝ) ^ 3) ^ 2 ≤ 1000000 * (b : ℝ) ^ 6 := by
        calc
          (384 * (b : ℝ) ^ 3) ^ 2 = (384 : ℝ) ^ 2 * (b : ℝ) ^ 6 := by ring
          _ ≤ 1000000 * (b : ℝ) ^ 6 := by gcongr
      have h6_n : 1000000 * (b : ℝ) ^ 6 ≤ (2 ^ b : ℝ) := by exact_mod_cast hpoly6
      exact h6.trans h6_n
    have hrt : 384 * (b : ℝ) ^ 3 ≤ Real.sqrt (2 ^ b : ℝ) :=
      Real.le_sqrt_of_sq_le hsq
    have hmul := mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg (2 ^ b : ℝ))
    rw [Real.mul_self_sqrt (by positivity)] at hmul
    calc
      32 * (b : ℝ) ^ 2 * (12 * (b : ℝ)) * Real.sqrt (2 ^ b : ℝ)
          = 384 * (b : ℝ) ^ 3 * Real.sqrt (2 ^ b : ℝ) := by ring
      _ ≤ (2 ^ b : ℝ) := hmul
  have hdiv : 32 * (b : ℝ) ^ 2 * Real.sqrt (2 ^ b : ℝ) ≤ (2 ^ b : ℝ) / (12 * (b : ℝ)) := by
    rw [le_div_iff₀ (by positivity), mul_right_comm]
    exact hpoly_rt
  exact h1.trans (h2.trans hdiv)

private theorem andreev_quadratic_term_lt {b : ℕ} (hb : 0 < b) {N L p : ℝ}
    (hN_pos : 0 < N) (hN_le : N ≤ 2 * (2 ^ b : ℝ)) (hL0 : 0 ≤ L)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hlog_pos : 0 < Real.log (2 * (b : ℝ)))
    (hlogN_ge : (b : ℝ) ≤ Real.logb 2 N)
    (hlog2b_le : Real.log (2 * (b : ℝ)) ≤ Real.logb 2 (Real.logb 2 N) * 2)
    (hlogp_le_b : Real.logb 2 (1 / p) ≤ (b : ℝ))
    (hp_le : p ≤ 4 * (b : ℝ) * Real.log (2 * (b : ℝ)) / N)
    (hlt : L < (1 / (4 * 192000 * 48) : ℝ) * N ^ 3 /
      ((Real.logb 2 N) ^ (9 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 2)) :
    12000 * p ^ 2 * L * Real.logb 2 (1 / p) * Real.sqrt (Real.logb 2 (1 / p)) <
      (2 ^ b : ℝ) / (12 * (b : ℝ)) := by
  let a := Real.logb 2 N
  let d := a ^ (9 / 2 : ℝ) * (Real.logb 2 a) ^ 2
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hlogN_ge
  have hb' : (0 : ℝ) < b := by positivity
  have hloglog : 0 < Real.logb 2 a := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hlogp : 0 ≤ Real.logb 2 (1 / p) :=
    Real.logb_nonneg one_lt_two (by rwa [le_div_iff₀ hp0, one_mul])
  have hrpow : a ^ (9 / 2 : ℝ) = a ^ 4 * Real.sqrt a := by
    rw [show (9 / 2 : ℝ) = (4 : ℕ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add_of_nonneg ha.le (by norm_num) (by norm_num), Real.rpow_natCast,
      Real.sqrt_eq_rpow]
  rw [lt_div_iff₀ (by positivity)]
  calc
    _ ≤ (12000 * (4 * (b : ℝ) * Real.log (2 * (b : ℝ)) / N) ^ 2 * L *
        (b : ℝ) * Real.sqrt (b : ℝ)) * (12 * (b : ℝ)) := by gcongr
    _ = 2304000 * (b : ℝ) ^ 4 * Real.sqrt (b : ℝ) *
        Real.log (2 * (b : ℝ)) ^ 2 / N ^ 2 * L := by ring
    _ ≤ 2304000 * a ^ 4 * Real.sqrt a * (Real.logb 2 a * 2) ^ 2 / N ^ 2 * L := by gcongr
    _ = 9216000 * d / N ^ 2 * L := by dsimp only [d]; rw [hrpow]; ring
    _ < 9216000 * d / N ^ 2 * ((1 / (4 * 192000 * 48)) * N ^ 3 / d) := by gcongr
    _ = N / 4 := by field_simp [hN_pos.ne', hd.ne']; ring
    _ ≤ (2 ^ b : ℝ) := by linarith

/-- **Andreev's almost cubic formula leaf-size lower bound via Håstad's `p²` shrinkage.**
For `m = 2 ^ b / b` and `N = 2 ^ b + b * m`, the bound is
`Ω(N ^ 3 / ((log₂ N) ^ (9 / 2) * (log₂ log₂ N) ^ 2))`. The available hard-table estimate
gives a weaker polylogarithmic factor than [Hastad1998, Theorem 8.1, author's PDF p. 16]. -/
theorem andreev_almost_cubic_formulaSize_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ b ≥ B,
      let N : ℝ := ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ)
      c * N ^ 3 / ((Real.logb 2 N) ^ (9 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 2) ≤
        (formulaSize (andreev b (2 ^ b / b)) : ℝ) := by
  obtain ⟨B₀, hB₀⟩ := exists_hard_function_formulaSize
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.mp
    (Nat.eventually_mul_add_one_pow_le_pow 1000000 6 (by decide : 1 < 2))
  refine ⟨1 / (4 * 192000 * 48), by norm_num, max B₀ (max B₁ 64), fun b hb => ?_⟩
  have hbB : B₀ ≤ b := by omega
  have hb64 : 64 ≤ b := by omega
  have hpoly6 : 1000000 * b ^ 6 ≤ 2 ^ b :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : b ≤ b + 1) 6)).trans (hB₁ _ (by omega))
  obtain ⟨h, hh⟩ := hB₀ b hbB
  set m := 2 ^ b / b
  set N : ℝ := ((2 ^ b + b * m : ℕ) : ℝ)
  obtain ⟨hm_pos_nat, hm_ge, hm_le⟩ := andreev_block_size_bounds (by omega) hpoly6
  obtain ⟨_, hN_le, hlogN_ge, _⟩ := andreev_input_bounds b
  let p : ℝ := Real.log (2 * (b : ℝ)) / (m : ℝ)
  have hlog_pos := Real.log_pos (by exact_mod_cast (show 1 < 2 * b by omega) :
    (1 : ℝ) < 2 * (b : ℝ))
  have hlog_le : Real.log (2 * (b : ℝ)) ≤ 2 * (b : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
  have hp0 : 0 < p := div_pos hlog_pos (by positivity)
  have hp15 : p ≤ 1 / 5 := by
    have hmul : 20 * b ^ 2 ≤ 2 ^ b :=
      (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by omega) (by norm_num))).trans hpoly6
    have hm' : (10 : ℝ) * b ≤ (2 ^ b : ℝ) / (2 * (b : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (show (10 * b) * (2 * b) ≤ 2 ^ b by linarith)
    dsimp only [p]
    rw [div_le_iff₀ (by positivity)]
    linarith [hm'.trans hm_ge]
  have hp1 : p ≤ 1 := by linarith
  have hbad := rpProb_andreevBlock_empty_at_log (by omega) hm_pos_nat rfl hp0.le hp1
  have hmain_ineq := andreev_shrinkage_sandwich (by omega) hp0 hp15 hh hbad
  obtain ⟨hloglogN_ge, hlog2b_le, hlogp_le_b⟩ :=
    andreev_restriction_log_bounds hb64 hlogN_ge hm_le rfl hlog_pos hp0
  set L : ℝ := (formulaSize (andreev b (2 ^ b / b)) : ℝ)
  have hN_pos : 0 < N := by positivity
  by_cases hL : N ^ 3 ≤ L
  · have hlog : 1 ≤ Real.logb 2 N := by linarith [show (64 : ℝ) ≤ b by exact_mod_cast hb64]
    have hdenom : 1 ≤ (Real.logb 2 N) ^ (9 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hlog (by norm_num))
        (by nlinarith [hloglogN_ge])
    exact ((div_le_self (by positivity) hdenom).trans
      (mul_le_of_le_one_left (by positivity) (by norm_num))).trans hL
  by_contra hlt
  dsimp only at hlt
  push Not at hlt
  have hp_le : p ≤ 4 * (b : ℝ) * Real.log (2 * (b : ℝ)) / N := by
    have hm_N : N / (4 * (b : ℝ)) ≤ (m : ℝ) := calc
      _ ≤ (2 * (2 ^ b : ℝ)) / (4 * (b : ℝ)) := by gcongr
      _ = (2 ^ b : ℝ) / (2 * (b : ℝ)) := by ring
      _ ≤ _ := hm_ge
    calc
      p ≤ Real.log (2 * (b : ℝ)) / (N / (4 * (b : ℝ))) :=
        div_le_div_of_nonneg_left hlog_pos.le (by positivity) hm_N
      _ = _ := by rw [div_div_eq_mul_div]; ring
  have hterm2_small := andreev_sqrt_term_le (by omega) hpoly6 hN_pos hN_le (le_of_not_ge hL)
    hlog_le hp0.le hp_le
  have hterm1_small := andreev_quadratic_term_lt (by omega) hN_pos hN_le (Nat.cast_nonneg _)
    hp0 hp1 hlog_pos hlogN_ge hlog2b_le hlogp_le_b hp_le hlt
  have hsum_half : (2 ^ b : ℝ) / (12 * (b : ℝ)) + (2 ^ b : ℝ) / (12 * (b : ℝ)) =
      (2 ^ b : ℝ) / (6 * (b : ℝ)) := by ring
  linarith only [hmain_ineq, hterm1_small, hterm2_small, hsum_half]

/-- **Andreev's `n ^ (3 - ε)` lower bound** for every `ε > 0` at block size `m = 2 ^ b / b`
[Hastad1998, abstract and §1, author's PDF p. 1]. -/
theorem pow_three_sub_le_formulaSize_andreev :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ b ≥ B,
      ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ (3 - ε) ≤
        (formulaSize (andreev b (2 ^ b / b)) : ℝ) := by
  intro ε hε
  obtain ⟨c, hc, B₁, hB₁⟩ := andreev_almost_cubic_formulaSize_lower_bound
  have hr := Real.one_lt_rpow one_lt_two hε
  obtain ⟨B₂, hB₂⟩ := eventually_atTop.mp
    (eventually_mul_add_one_pow_lt_pow (1 / c) 7 hr)
  refine ⟨max B₁ (max B₂ 2), fun b hb => ?_⟩
  let N : ℝ := ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ)
  obtain ⟨hN, _, hlog_lo, hlog_hi⟩ := andreev_input_bounds b
  have hN0 : 0 < N := by positivity
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
  have hlog : 2 ≤ Real.logb 2 N := hb'.trans hlog_lo
  have hloglog0 : 0 < Real.logb 2 (Real.logb 2 N) := Real.logb_pos one_lt_two (by linarith)
  have hloglog : Real.logb 2 (Real.logb 2 N) ≤ b := by
    calc
      _ ≤ Real.logb 2 ((2 : ℝ) ^ b) := Real.logb_le_logb_of_le one_lt_two (by linarith)
        (hlog_hi.trans (by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := b))))
      _ = _ := Real.logb_two_pow b
  have h92 : (Real.logb 2 N) ^ (9 / 2 : ℝ) ≤ (Real.logb 2 N) ^ (5 : ℕ) := by
    calc
      _ ≤ (Real.logb 2 N) ^ (5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = _ := by norm_cast
  have hD : (Real.logb 2 N) ^ (9 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 2 ≤
      ((b : ℝ) + 1) ^ 7 := by
    have hu : (Real.logb 2 N) ^ (5 : ℕ) ≤ ((b : ℝ) + 1) ^ 5 := by gcongr
    have hv : (Real.logb 2 (Real.logb 2 N)) ^ 2 ≤ ((b : ℝ) + 1) ^ 2 := by gcongr; linarith
    calc
      _ ≤ ((b : ℝ) + 1) ^ 5 * ((b : ℝ) + 1) ^ 2 := by
        exact mul_le_mul (h92.trans hu) hv (by positivity) (by positivity)
      _ = _ := by ring
  have hpow : ((2 : ℝ) ^ ε) ^ b ≤ N ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm ε, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    gcongr
  have hden : (Real.logb 2 N) ^ (9 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 2 ≤ c * N ^ ε := by
    rw [mul_comm c, ← div_le_iff₀ hc]
    exact ((div_le_div_of_nonneg_right hD hc.le).trans (by
      simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using (hB₂ b (by
        omega)).le)).trans hpow
  calc
    N ^ (3 - ε) = N ^ (3 : ℝ) / N ^ ε := Real.rpow_sub hN0 3 ε
    _ = (c * N ^ 3) / (c * N ^ ε) := by
      field_simp [hc.ne', (Real.rpow_pos_of_pos hN0 ε).ne']
      norm_cast
    _ ≤ (c * N ^ 3) /
          ((Real.logb 2 N) ^ (9 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 2) := by gcongr
    _ ≤ _ := hB₁ b (by omega)

end CubicAndAlmostCubicBounds

end Cslib.Circuits.Boolean
