/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Andreev's Cubic Formula Lower Bound via Håstad Shrinkage

For Andreev's block-parity function `Boolean.andreev b m` [Andreev1987], choose
`m = 2 ^ b / b` and let `N = 2 ^ b + b * m`. Applying quadratic formula shrinkage to the
fixed-table function yields a cubic bound up to polylogarithmic factors.

## Main results

- `Cslib.Circuits.Boolean.pow_three_le_formulaSize_andreev_cubic` shows
  `Ω(N^3 / ((log₂ N)^(9/2) (log₂ log₂ N)^2))` formula leaf size. It uses the library's
  explicit hard-table bound and gives an adapted polylogarithmic factor compared with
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

open Cslib.Circuits Cslib.Circuits.Formula.Hastad Cslib.BitString Finset Function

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
    _ ≤ ∑ j : Fin b, rpProb p (blockEv j) := by
          have hsum_bi : ∀ s : Finset (Fin b),
              rpProb p (s.biUnion blockEv) ≤ ∑ j ∈ s, rpProb p (blockEv j) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp [rpProb]
            | @insert a s ha ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              exact (rpProb_union_le hp0 hp1 _ _).trans (add_le_add le_rfl ih)
          exact hsum_bi Finset.univ
    _ = ∑ _j : Fin b, (1 - p) ^ m := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [rpProb_block_empty_eq p (andreevBlock b m j), card_andreevBlock]
    _ = (b : ℝ) * (1 - p) ^ m := by simp

end ProbabilisticBlockHitting

section BridgeToAndreev

private theorem extends_union_left {n : ℕ} (ρ₀ ρ : PartialAssignment (Fin n)) :
    (union ρ₀ ρ).Extends ρ₀ := by
  intro i v h
  simp [union, h]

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
  have hdisj : Disjoint good bad := by
    rw [Finset.disjoint_left]
    intro ρ hg hb
    exact (Finset.mem_compl.mp hg) hb
  have hunion : good ∪ bad = Finset.univ := by
    ext ρ
    simp only [good, Finset.mem_union, Finset.mem_compl, Finset.mem_univ]
    tauto
  have hsum1 : rpProb p good + rpProb p bad = 1 := by
    unfold rpProb
    rw [← Finset.sum_union hdisj, hunion]
    exact sum_rpWeight_eq_one p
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
    have hext : σ.Extends (andreevFixTable b m h) := extends_union_left _ _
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
      rw [Compatible.fill_union]
    rw [hcomp_eq]
    exact_mod_cast formulaSize_le_of_andreevBlock_nonempty hext hblocks_σ
  have hsum_good : (1 / 2 : ℝ) * (formulaSize h : ℝ) ≤
      ∑ ρ ∈ good, rpWeight p ρ *
        (formulaSize ((andreev b m ∘ (andreevFixTable b m h).fill) ∘ ρ.fill) : ℝ) := by
    calc
      (1 / 2 : ℝ) * (formulaSize h : ℝ)
          ≤ rpProb p good * (formulaSize h : ℝ) :=
            mul_le_mul_of_nonneg_right hgood_prob (Nat.cast_nonneg _)
      _ = ∑ ρ ∈ good, rpWeight p ρ * (formulaSize h : ℝ) := by
            unfold rpProb; rw [Finset.sum_mul]
      _ ≤ ∑ ρ ∈ good, rpWeight p ρ *
            (formulaSize ((andreev b m ∘ (andreevFixTable b m h).fill) ∘ ρ.fill) : ℝ) :=
          Finset.sum_le_sum fun ρ hρ =>
            mul_le_mul_of_nonneg_left (hgood_lb ρ hρ) (rpWeight_nonneg hp0 hp1 ρ)
  have hsum_univ :
      ∑ ρ ∈ good, rpWeight p ρ *
          (formulaSize ((andreev b m ∘ (andreevFixTable b m h).fill) ∘ ρ.fill) : ℝ) ≤
        rpExpect p (fun ρ =>
          (formulaSize ((andreev b m ∘ (andreevFixTable b m h).fill) ∘ ρ.fill) : ℝ)) := by
    unfold rpExpect
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good) fun ρ _ _ =>
      mul_nonneg (rpWeight_nonneg hp0 hp1 ρ) (Nat.cast_nonneg _)
  exact hsum_good.trans hsum_univ

end BridgeToAndreev

section CubicAndAlmostCubicBounds

private theorem rpow_nine_halves_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ (9 / 2 : ℝ) = x ^ 4 * Real.sqrt x := by
  have h : (9 / 2 : ℝ) = ((4 : ℕ) : ℝ) + (1 / 2 : ℝ) := by norm_num
  rw [h, Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num), Real.rpow_natCast,
    Real.sqrt_eq_rpow]

private theorem poly6_le_two_pow {b : ℕ} (hb : 64 ≤ b) :
    1000000 * b ^ 6 ≤ 2 ^ b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = d + 64 := ⟨b - 64, by omega⟩
  clear hb
  induction d with
  | zero => decide
  | succ d ih =>
    have h64 : 64 * (d + 1 + 64) ≤ 65 * (d + 64) := by omega
    have hpow6 : (64 * (d + 1 + 64)) ^ 6 ≤ (65 * (d + 64)) ^ 6 := Nat.pow_le_pow_left h64 6
    have h65 : 65 ^ 6 ≤ 2 * 64 ^ 6 := by decide
    have hstep6 : 64 ^ 6 * (d + 1 + 64) ^ 6 ≤ 64 ^ 6 * (2 * (d + 64) ^ 6) := by
      calc
        64 ^ 6 * (d + 1 + 64) ^ 6 = (64 * (d + 1 + 64)) ^ 6 := by ring
        _ ≤ (65 * (d + 64)) ^ 6 := hpow6
        _ = 65 ^ 6 * (d + 64) ^ 6 := by ring
        _ ≤ (2 * 64 ^ 6) * (d + 64) ^ 6 := Nat.mul_le_mul_right _ h65
        _ = 64 ^ 6 * (2 * (d + 64) ^ 6) := by ring
    have hmul : (d + 1 + 64) ^ 6 ≤ 2 * (d + 64) ^ 6 :=
      Nat.le_of_mul_le_mul_left hstep6 (by positivity)
    calc
      1000000 * (d + 1 + 64) ^ 6
          ≤ 2 * (1000000 * (d + 64) ^ 6) := by nlinarith
      _ ≤ 2 * 2 ^ (d + 64) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1 + 64) := by ring

private theorem poly7_le_rpow_two {r : ℝ} (hr : 1 < r) {C : ℝ} (hC : 0 < C) :
    ∃ B : ℕ, ∀ b : ℕ, B ≤ b → C * ((b : ℝ) + 1) ^ 7 ≤ r ^ b := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 7 hr
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    (h.eventually_le_const (show 0 < 1 / (C * r) by positivity))
  refine ⟨B, fun b hb => ?_⟩
  have hstep := hB (b + 1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one, pow_succ r b] at hstep
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hstep
  exact le_of_mul_le_mul_right (by nlinarith only [hstep]) (by positivity : 0 < r)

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
    have hb_eq : (b : ℝ) = Real.logb 2 ((2 : ℝ) ^ b) := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    rw [hb_eq]
    exact Real.logb_le_logb_of_le one_lt_two (by positivity) hN_ge
  have hlogN_le : Real.logb 2 N ≤ (b : ℝ) + 1 := by
    calc
      Real.logb 2 N ≤ Real.logb 2 (2 * (2 : ℝ) ^ b) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) hN_le
      _ = 1 + (b : ℝ) := by
        rw [Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two,
          Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      _ = (b : ℝ) + 1 := by ring
  exact ⟨hN_ge, hN_le, hlogN_ge, hlogN_le⟩

private theorem andreev_block_size_bounds {b : ℕ} (hb64 : 64 ≤ b) :
    let m := 2 ^ b / b
    1 ≤ m ∧ (2 ^ b : ℝ) / (2 * (b : ℝ)) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ (2 ^ b : ℝ) / (b : ℝ) := by
  let m := 2 ^ b / b
  have hpoly6 := poly6_le_two_pow hb64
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
  have hexp_1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  have hpow_le : (1 - p) ^ m ≤ (Real.exp (-p)) ^ m :=
    pow_le_pow_left₀ (by linarith) hexp_1 m
  have hexp_mul : (Real.exp (-p)) ^ m = 1 / (2 * (b : ℝ)) := by
    rw [← Real.exp_natCast_mul]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have heq : (m : ℝ) * -p = -Real.log (2 * (b : ℝ)) := by
      rw [hp]; field_simp
    rw [heq, Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hmul_b : (b : ℝ) * (1 - p) ^ m ≤ 1 / 2 := by
    have h2 := mul_le_mul_of_nonneg_left (hpow_le.trans_eq hexp_mul) (Nat.cast_nonneg b)
    have hb_ne : (b : ℝ) ≠ 0 := by positivity
    have hcalc : (b : ℝ) * (1 / (2 * (b : ℝ))) = 1 / 2 := by field_simp
    linarith
  exact h1.trans hmul_b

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
  have hf_eval : ∀ ρ : PartialAssignment (Fin (2 ^ b + b * m)),
      f.eval interpretation ∘ ρ.fill = g ∘ ρ.fill := fun ρ => by
    funext w; simp [Function.comp, hf_comp _]
  have hexp_ub := expected_formulaSize_restrict_le hp0 hp1 f
  have hexp_same : rpExpect p (fun ρ => (formulaSize (f.eval interpretation ∘ ρ.fill) : ℝ)) =
      rpExpect p (fun ρ => (formulaSize (g ∘ ρ.fill) : ℝ)) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    dsimp only
    rw [hf_eval ρ]
  rw [hexp_same] at hexp_ub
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
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    rw [h6_eq]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num at h64 ⊢; linarith)
  have hlog2b_le : Real.log (2 * (b : ℝ)) ≤ Real.logb 2 (Real.logb 2 N) * 2 := by
    have hlog2_le : Real.log 2 ≤ 1 :=
      Real.log_two_lt_d9.le.trans (by norm_num)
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
    have hlog_ge1 : 1 ≤ Real.log (2 * (b : ℝ)) := by
      have hexp1 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have h2 : (4 : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * b)
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (hexp1.trans h2)
    calc
      1 / p = (m : ℝ) / Real.log (2 * (b : ℝ)) := by simp [hp, one_div]
      _ ≤ (m : ℝ) := div_le_self (Nat.cast_nonneg _) hlog_ge1
      _ ≤ (2 ^ b : ℝ) / (b : ℝ) := hm_le
      _ ≤ (2 ^ b : ℝ) := div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ b))
  have hlogp_le_b : Real.logb 2 (1 / p) ≤ (b : ℝ) := by
    calc
      Real.logb 2 (1 / p) ≤ Real.logb 2 ((2 : ℝ) ^ b) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) h1p_le_2b
      _ = (b : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  exact ⟨hloglogN_ge, hlog2b_le, hlogp_le_b⟩

private theorem andreev_sqrt_term_le {b : ℕ} (hb64 : 64 ≤ b) {N L p : ℝ}
    (hN_pos : 0 < N) (hN_le : N ≤ 2 * (2 ^ b : ℝ)) (hL_le_N3 : L ≤ N ^ 3)
    (hlog_le : Real.log (2 * (b : ℝ)) ≤ 2 * (b : ℝ)) (hp0 : 0 ≤ p)
    (hp_le : p ≤ 4 * (b : ℝ) * Real.log (2 * (b : ℝ)) / N) :
    2 * p * Real.sqrt L ≤ (2 ^ b : ℝ) / (12 * (b : ℝ)) := by
  have hpoly6 := poly6_le_two_pow hb64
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
  have hlogN_pos : 0 < Real.logb 2 N := lt_of_lt_of_le (by positivity) hlogN_ge
  have hlogp_32 : Real.logb 2 (1 / p) * Real.sqrt (Real.logb 2 (1 / p)) ≤
      (b : ℝ) * Real.sqrt (b : ℝ) :=
    mul_le_mul hlogp_le_b (Real.sqrt_le_sqrt hlogp_le_b) (Real.sqrt_nonneg _) (by positivity)
  have hp_sq : p ^ 2 ≤ 16 * (b : ℝ) ^ 2 * (Real.log (2 * (b : ℝ))) ^ 2 / N ^ 2 := by
    have hsq := pow_le_pow_left₀ hp0.le hp_le 2
    have hrw : (4 * (b : ℝ) * Real.log (2 * (b : ℝ)) / N) ^ 2 =
        16 * (b : ℝ) ^ 2 * (Real.log (2 * (b : ℝ))) ^ 2 / N ^ 2 := by ring
    exact hsq.trans_eq hrw
  have h92_ge : (b : ℝ) ^ 4 * Real.sqrt (b : ℝ) ≤ (Real.logb 2 N) ^ (9 / 2 : ℝ) := by
    rw [rpow_nine_halves_eq hlogN_pos.le]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hlogN_ge 4)
      (Real.sqrt_le_sqrt hlogN_ge) (Real.sqrt_nonneg _) (by positivity)
  have hlog_sq_ge : (Real.log (2 * (b : ℝ))) ^ 2 ≤ 4 * (Real.logb 2 (Real.logb 2 N)) ^ 2 := by
    have hsq := pow_le_pow_left₀ hlog_pos.le hlog2b_le 2
    linarith only [hsq]
  have hL_bound : L < (1 / (4 * 192000 * 48) : ℝ) * N ^ 3 /
      ((b : ℝ) ^ 4 * Real.sqrt (b : ℝ) * ((Real.log (2 * (b : ℝ))) ^ 2 / 4)) := by
    have hlog_div : (Real.log (2 * (b : ℝ))) ^ 2 / 4 ≤ (Real.logb 2 (Real.logb 2 N)) ^ 2 := by
      linarith only [hlog_sq_ge]
    have hden_le : (b : ℝ) ^ 4 * Real.sqrt (b : ℝ) * ((Real.log (2 * (b : ℝ))) ^ 2 / 4) ≤
        (Real.logb 2 N) ^ (9 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 2 :=
      mul_le_mul h92_ge hlog_div (by positivity) (by positivity)
    have hden_pos : 0 < (b : ℝ) ^ 4 * Real.sqrt (b : ℝ) * ((Real.log (2 * (b : ℝ))) ^ 2 / 4) :=
      by positivity
    exact hlt.trans_le (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)
  have hp_sq_mul : 12000 * p ^ 2 * L * Real.logb 2 (1 / p) * Real.sqrt (Real.logb 2 (1 / p)) ≤
      (192000 * (b : ℝ) ^ 2 * (Real.log (2 * (b : ℝ))) ^ 2 / N ^ 2) *
        ((b : ℝ) * Real.sqrt (b : ℝ)) * L := by
    have hm1 : 12000 * p ^ 2 * L ≤
        (192000 * (b : ℝ) ^ 2 * (Real.log (2 * (b : ℝ))) ^ 2 / N ^ 2) * L := by
      have hm1a := mul_le_mul_of_nonneg_right hp_sq hL0
      have hm1b := mul_le_mul_of_nonneg_left hm1a (by norm_num : (0 : ℝ) ≤ 12000)
      calc
        12000 * p ^ 2 * L = 12000 * (p ^ 2 * L) := by ring
        _ ≤ 12000 * (16 * (b : ℝ) ^ 2 * (Real.log (2 * (b : ℝ))) ^ 2 / N ^ 2 * L) := hm1b
        _ = (192000 * (b : ℝ) ^ 2 * (Real.log (2 * (b : ℝ))) ^ 2 / N ^ 2) * L := by ring
    have h1p_ge1 : 1 ≤ 1 / p := by rw [le_div_iff₀ hp0, one_mul]; exact hp1
    have hlogp_0 : 0 ≤ Real.logb 2 (1 / p) := Real.logb_nonneg one_lt_two h1p_ge1
    have hm2 := mul_le_mul hm1 hlogp_32 (mul_nonneg hlogp_0 (Real.sqrt_nonneg _))
      (mul_nonneg (by positivity) hL0)
    calc
      12000 * p ^ 2 * L * Real.logb 2 (1 / p) * Real.sqrt (Real.logb 2 (1 / p))
          = (12000 * p ^ 2 * L) * (Real.logb 2 (1 / p) * Real.sqrt (Real.logb 2 (1 / p))) := by
            ring
      _ ≤ (192000 * (b : ℝ) ^ 2 * (Real.log (2 * (b : ℝ))) ^ 2 / N ^ 2 * L) *
            ((b : ℝ) * Real.sqrt (b : ℝ)) := hm2
      _ = (192000 * (b : ℝ) ^ 2 * (Real.log (2 * (b : ℝ))) ^ 2 / N ^ 2) *
            ((b : ℝ) * Real.sqrt (b : ℝ)) * L := by ring
  have hstrict :
      (192000 * (b : ℝ) ^ 2 * (Real.log (2 * (b : ℝ))) ^ 2 / N ^ 2) *
          ((b : ℝ) * Real.sqrt (b : ℝ)) * L < N / (24 * (b : ℝ)) := by
    have hfac_pos : 0 <
        (192000 * (b : ℝ) ^ 2 * (Real.log (2 * (b : ℝ))) ^ 2 / N ^ 2) *
          ((b : ℝ) * Real.sqrt (b : ℝ)) := by positivity
    have hmul := mul_lt_mul_of_pos_left hL_bound hfac_pos
    have hN_ne : N ≠ 0 := hN_pos.ne'
    have hb_ne : (b : ℝ) ≠ 0 := by positivity
    have hs_ne : Real.sqrt (b : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hl_ne : Real.log (2 * (b : ℝ)) ≠ 0 := hlog_pos.ne'
    have hsimp :
        (192000 * (b : ℝ) ^ 2 * (Real.log (2 * (b : ℝ))) ^ 2 / N ^ 2) *
            ((b : ℝ) * Real.sqrt (b : ℝ)) *
          ((1 / (4 * 192000 * 48) : ℝ) * N ^ 3 /
            ((b : ℝ) ^ 4 * Real.sqrt (b : ℝ) * ((Real.log (2 * (b : ℝ))) ^ 2 / 4))) =
          N / (48 * (b : ℝ)) := by
      have h_ab : ∀ lg : ℝ, lg ≠ 0 →
          (192000 * (b : ℝ) ^ 2 * lg ^ 2 / N ^ 2) * ((b : ℝ) * Real.sqrt (b : ℝ)) *
            ((1 / (4 * 192000 * 48) : ℝ) * N ^ 3 /
              ((b : ℝ) ^ 4 * Real.sqrt (b : ℝ) * (lg ^ 2 / 4))) =
            N / (48 * (b : ℝ)) := fun lg hlg => by field_simp
      exact h_ab (Real.log (2 * (b : ℝ))) hl_ne
    rw [hsimp] at hmul
    have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
    have h48_24 : N / (48 * (b : ℝ)) ≤ N / (24 * (b : ℝ)) := by
      exact div_le_div_of_nonneg_left hN_pos.le (by positivity) (by linarith only [hb0])
    exact hmul.trans_le h48_24
  have hN24 : N / (24 * (b : ℝ)) ≤ (2 ^ b : ℝ) / (12 * (b : ℝ)) := by
    have h1 : N / (24 * (b : ℝ)) ≤ (2 * (2 ^ b : ℝ)) / (24 * (b : ℝ)) := by gcongr
    have h2 : (2 * (2 ^ b : ℝ)) / (24 * (b : ℝ)) = (2 ^ b : ℝ) / (12 * (b : ℝ)) := by ring
    exact h1.trans_eq h2
  exact hp_sq_mul.trans_lt (hstrict.trans_le hN24)

/-- **Andreev's `n ^ (3 - o(1))` lower bound via Håstad's `p²` shrinkage**:
at block size `m = 2 ^ b / b`, `N = 2 ^ b + b * m`, the leaf count is
`Ω(N ^ 3 / ((log₂ N) ^ (9 / 2) * (log₂ log₂ N) ^ 2))`. The bound adapts the polylogarithmic
factor of [Hastad1998, Theorem 8.1, author's PDF p. 16] to the available hard-table bound. -/
theorem pow_three_le_formulaSize_andreev_cubic :
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ b ≥ B,
      let N : ℝ := ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ)
      c * N ^ 3 / ((Real.logb 2 N) ^ (9 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 2) ≤
        (formulaSize (andreev b (2 ^ b / b)) : ℝ) := by
  obtain ⟨B₀, hB₀⟩ := exists_hard_function_formulaSize
  refine ⟨1 / (4 * 192000 * 48), by norm_num, max B₀ 64, fun b hb => ?_⟩
  have hbB : B₀ ≤ b := (le_max_left B₀ 64).trans hb
  have hb64 : 64 ≤ b := (le_max_right B₀ 64).trans hb
  obtain ⟨h, hh⟩ := hB₀ b hbB
  set m := 2 ^ b / b
  set N : ℝ := ((2 ^ b + b * m : ℕ) : ℝ)
  have hpoly6 := poly6_le_two_pow hb64
  obtain ⟨hm_pos_nat, hm_ge, hm_le⟩ := andreev_block_size_bounds hb64
  obtain ⟨_, hN_le, hlogN_ge, _⟩ := andreev_input_bounds b
  have hm_ge_N : N / (4 * (b : ℝ)) ≤ (m : ℝ) := by
    have h1 : N / (4 * (b : ℝ)) ≤ (2 * (2 ^ b : ℝ)) / (4 * (b : ℝ)) := by
      gcongr
    have h2 : (2 * (2 ^ b : ℝ)) / (4 * (b : ℝ)) = (2 ^ b : ℝ) / (2 * (b : ℝ)) := by ring
    linarith
  let p : ℝ := Real.log (2 * (b : ℝ)) / (m : ℝ)
  have h2b_gt1 : (1 : ℝ) < 2 * (b : ℝ) := by exact_mod_cast (by omega : 1 < 2 * b)
  have hlog_pos : 0 < Real.log (2 * (b : ℝ)) := Real.log_pos h2b_gt1
  have hlog_le : Real.log (2 * (b : ℝ)) ≤ 2 * (b : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (b : ℝ))
    linarith
  have hp0 : 0 < p := div_pos hlog_pos (by positivity)
  have hm_ge_10 : (10 * b ^ 2 : ℝ) ≤ (m : ℝ) := by
    have hmul : 20 * b ^ 3 ≤ 2 ^ b :=
      (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by omega) (by norm_num))).trans hpoly6
    have hmul' : 10 * b ^ 2 * (2 * b) ≤ 2 ^ b := by linarith
    have hdiv : (2 ^ b : ℝ) / (2 * (b : ℝ)) ≥ 10 * (b : ℝ) ^ 2 := by
      rw [ge_iff_le, le_div_iff₀ (by positivity)]
      exact_mod_cast hmul'
    linarith
  have hp15 : p ≤ 1 / 5 := by
    dsimp only [p]
    rw [div_le_iff₀ (by positivity)]
    have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    have h1 : 5 * (2 * (b : ℝ)) ≤ 10 * (b : ℝ) ^ 2 := by nlinarith
    linarith [hlog_le, h1, hm_ge_10]
  have hp1 : p ≤ 1 := by linarith
  have hbad := rpProb_andreevBlock_empty_at_log (by omega) hm_pos_nat rfl hp0.le hp1
  have hmain_ineq := andreev_shrinkage_sandwich (by omega) hp0 hp15 hh hbad
  obtain ⟨hloglogN_ge, hlog2b_le, hlogp_le_b⟩ :=
    andreev_restriction_log_bounds hb64 hlogN_ge hm_le rfl hlog_pos hp0
  by_contra hlt
  dsimp only at hlt
  push Not at hlt
  set L : ℝ := (formulaSize (andreev b (2 ^ b / b)) : ℝ)
  have hN_pos : 0 < N := by positivity
  have hlogN_ge1 : 1 ≤ Real.logb 2 N := by linarith [show (64 : ℝ) ≤ (b : ℝ) by exact_mod_cast hb64]
  have hdenom_ge1 : 1 ≤ (Real.logb 2 N) ^ (9 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 2 := by
    have h1 : 1 ≤ (Real.logb 2 N) ^ (9 / 2 : ℝ) := Real.one_le_rpow hlogN_ge1 (by norm_num)
    have h2 : 1 ≤ (Real.logb 2 (Real.logb 2 N)) ^ 2 := by nlinarith [hloglogN_ge]
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hL_le_N3 : L ≤ N ^ 3 := by
    have h1 : (1 / (4 * 192000 * 48) : ℝ) * N ^ 3 /
        ((Real.logb 2 N) ^ (9 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 2) ≤ N ^ 3 := by
      have hc1 : (1 / (4 * 192000 * 48) : ℝ) * N ^ 3 ≤ N ^ 3 := by nlinarith [pow_pos hN_pos 3]
      exact (div_le_self (by positivity) hdenom_ge1).trans hc1
    exact hlt.le.trans h1
  have hp_le : p ≤ 4 * (b : ℝ) * Real.log (2 * (b : ℝ)) / N := by
    calc
      p = Real.log (2 * (b : ℝ)) / (m : ℝ) := rfl
      _ ≤ Real.log (2 * (b : ℝ)) / (N / (4 * (b : ℝ))) :=
          div_le_div_of_nonneg_left hlog_pos.le (by positivity) hm_ge_N
      _ = 4 * (b : ℝ) * Real.log (2 * (b : ℝ)) / N := by rw [div_div_eq_mul_div]; ring
  have hterm2_small := andreev_sqrt_term_le hb64 hN_pos hN_le hL_le_N3 hlog_le hp0.le hp_le
  have hterm1_small := andreev_quadratic_term_lt (by omega) hN_pos hN_le (Nat.cast_nonneg _)
    hp0 hp1 hlog_pos hlogN_ge hlog2b_le hlogp_le_b hp_le hlt
  have hsum_half : (2 ^ b : ℝ) / (12 * (b : ℝ)) + (2 ^ b : ℝ) / (12 * (b : ℝ)) =
      (2 ^ b : ℝ) / (6 * (b : ℝ)) := by ring
  linarith only [hmain_ineq, hterm1_small, hterm2_small, hsum_half]

/-- **Andreev's `n ^ (3 - ε)` lower bound** for every `ε > 0` at block size `m = 2 ^ b / b`
[Hastad1998, Theorem 8.1, author's PDF p. 16]. -/
theorem pow_three_sub_le_formulaSize_andreev :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ b ≥ B,
      ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ (3 - ε) ≤
        (formulaSize (andreev b (2 ^ b / b)) : ℝ) := by
  intro ε hε
  obtain ⟨c, hc, B₁, hB₁⟩ := pow_three_le_formulaSize_andreev_cubic
  have hmin : 0 < min ε 1 := lt_min hε zero_lt_one
  have hr : 1 < (2 : ℝ) ^ min ε 1 := Real.one_lt_rpow one_lt_two hmin
  obtain ⟨B₂, hB₂⟩ := poly7_le_rpow_two hr (by positivity : 0 < 1 / c)
  refine ⟨max B₁ (max B₂ 16), fun b hb => ?_⟩
  have hb1 : B₁ ≤ b := (le_max_left _ _).trans hb
  have hb2 : B₂ ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hb16 : 16 ≤ b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  set m := 2 ^ b / b
  set N : ℝ := ((2 ^ b + b * m : ℕ) : ℝ)
  have hcubic := hB₁ b hb1
  dsimp only at hcubic
  obtain ⟨hN_ge, _, hlogN_ge, hlogN_le⟩ := andreev_input_bounds b
  have hN_pos : 0 < N := by positivity
  have h16_r : (16 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb16
  have hlogN_ge1 : 1 ≤ Real.logb 2 N := by linarith
  have hloglogN_pos : 0 < Real.logb 2 (Real.logb 2 N) := by
    have h2 : (2 : ℝ) ≤ Real.logb 2 N := by linarith
    have h1_le : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 N) :=
      Real.logb_le_logb_of_le one_lt_two (by norm_num) h2
    rw [Real.logb_self_eq_one one_lt_two] at h1_le
    linarith
  have hloglogN_le : Real.logb 2 (Real.logb 2 N) ≤ (b : ℝ) + 1 := by
    have hnat : b + 1 ≤ 2 ^ b := Nat.succ_le_of_lt Nat.lt_two_pow_self
    have h1 : Real.logb 2 (Real.logb 2 N) ≤ Real.logb 2 N := by
      have hexp : Real.logb 2 N ≤ (2 : ℝ) ^ Real.logb 2 N := by
        calc
          Real.logb 2 N ≤ (b : ℝ) + 1 := hlogN_le
          _ ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast hnat
          _ = (2 : ℝ) ^ (b : ℝ) := by norm_cast
          _ ≤ (2 : ℝ) ^ Real.logb 2 N :=
            Real.rpow_le_rpow_of_exponent_le one_lt_two.le hlogN_ge
      rw [Real.logb_le_iff_le_rpow one_lt_two (by linarith)]
      exact hexp
    linarith
  have hdenom_le_poly :
      (Real.logb 2 N) ^ (9 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 2 ≤
        ((b : ℝ) + 1) ^ 7 := by
    have h92 : (Real.logb 2 N) ^ (9 / 2 : ℝ) ≤ ((b : ℝ) + 1) ^ 5 := by
      calc
        (Real.logb 2 N) ^ (9 / 2 : ℝ) ≤ (Real.logb 2 N) ^ (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlogN_ge1 (by norm_num)
        _ = (Real.logb 2 N) ^ 5 := by norm_cast
        _ ≤ ((b : ℝ) + 1) ^ 5 := pow_le_pow_left₀ (by linarith) hlogN_le 5
    have hsq : (Real.logb 2 (Real.logb 2 N)) ^ 2 ≤ ((b : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ hloglogN_pos.le hloglogN_le 2
    calc
      (Real.logb 2 N) ^ (9 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 2
          ≤ ((b : ℝ) + 1) ^ 5 * ((b : ℝ) + 1) ^ 2 :=
            mul_le_mul h92 hsq (by positivity) (by positivity)
      _ = ((b : ℝ) + 1) ^ 7 := by ring
  have hpoly_rpow := hB₂ b hb2
  have hpow_le_N : ((2 : ℝ) ^ min ε 1) ^ b ≤ N ^ ε := by
    calc
      ((2 : ℝ) ^ min ε 1) ^ b = ((2 : ℝ) ^ (b : ℝ)) ^ min ε 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_comm (min ε 1) (b : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ ≤ N ^ min ε 1 :=
        Real.rpow_le_rpow (by positivity) (by simpa only [Real.rpow_natCast] using hN_ge) hmin.le
      _ ≤ N ^ ε := by
        refine Real.rpow_le_rpow_of_exponent_le ?_ (min_le_left ε 1)
        exact le_trans (by exact_mod_cast Nat.one_le_two_pow) hN_ge
  have hdenom_le_cN :
      (Real.logb 2 N) ^ (9 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 2 ≤ c * N ^ ε := by
    have hmul := mul_le_mul_of_nonneg_left hdenom_le_poly (by positivity : 0 ≤ 1 / c)
    have hmul2 := mul_le_mul_of_nonneg_left (hmul.trans hpoly_rpow) hc.le
    have hc1 : c * (1 / c * ((Real.logb 2 N) ^ (9 / 2 : ℝ) *
        (Real.logb 2 (Real.logb 2 N)) ^ 2)) =
        (Real.logb 2 N) ^ (9 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 2 := by field_simp
    have hc2 : c * (((2 : ℝ) ^ min ε 1) ^ b) ≤ c * N ^ ε :=
      mul_le_mul_of_nonneg_left hpow_le_N hc.le
    linarith
  have hdenom_pos : 0 < (Real.logb 2 N) ^ (9 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 2 := by
    positivity
  calc
    N ^ (3 - ε) = N ^ (3 : ℝ) / N ^ ε := Real.rpow_sub hN_pos 3 ε
    _ = N ^ 3 / N ^ ε := by norm_cast
    _ = (c * N ^ 3) / (c * N ^ ε) := by field_simp
    _ ≤ (c * N ^ 3) /
          ((Real.logb 2 N) ^ (9 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le_cN
    _ ≤ (formulaSize (andreev b (2 ^ b / b)) : ℝ) := hcubic

end CubicAndAlmostCubicBounds

end Cslib.Circuits.Boolean
