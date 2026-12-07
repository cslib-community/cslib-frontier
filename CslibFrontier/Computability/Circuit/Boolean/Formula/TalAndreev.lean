/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Khrapchenko
public import CslibFrontier.Computability.Circuit.Boolean.ReadOnce
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Computability.Circuit.Boolean.Formula.FormulaApproxDegree
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeGranularity
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tal's spectral switching lemma and `Ω(N ^ 3 / log ^ 4 N)` Andreev formula lower bound

Building on Reichardt's amplified approximate-degree bound `approxDegree_le_formulaSize`
(`CslibFrontier/Computability/Circuit/Boolean/Formula/FormulaApproxDegree.lean`) [Reichardt2011],
this module establishes Tal's exponential Fourier tail and spectral switching lemma [Tal2014]
directly for arbitrary Boolean functions in terms of `Boolean.formulaSize`, develops a
block-uniform `1`-per-block spectral switching variant and read-once macro-tree decomposition on
`DMFormula`, and derives an unconditional `Ω(N ^ 3 / log ^ 4 N)` De Morgan formula leaf-size lower
bound for Andreev's explicit function `Boolean.andreev` [Andreev1987]:

1. **Exponential Fourier tail (`sum_fourierCoeff_bitVal_sq_gt_le_formulaSize`):** Parseval converts
   Reichardt's degree-`20 * (2 * r + 1) * (⌊√L⌋ + 1)` uniform `(1 / 5) * (16 / 25) ^ r`
   polynomial approximation of `f : BooleanFunction n` (`L = formulaSize f`) into the explicit
   exponential high-degree Fourier tail
   `∑_{#S > m} f̂(S) ^ 2 ≤ 2 * (1 / 2) ^ (m / (40 * (Nat.sqrt (formulaSize f) + 1)))` [Tal2014].
2. **Spectral switching under `R_p` (`rpProb_totalDegree_eq_le_formulaSize`):** combining
   `BitString.expect_sum_fourierCoeff_piecewise_sq` with Pascal Abel summation and `2 ^ (-d)`
   Fourier granularity (`LowDegreeGranularity`,
   `one_div_four_pow_le_sum_fourierCoeff_sq_of_totalDegree_eq`) proves Tal's spectral switching
   bound ([Tal2014], Section 3, Theorem 3.2): for every `f : BooleanFunction n`, `p ∈ [0, 1]`,
   and `d ≥ 1`,
   `Pr_{R_p}[deg(f ∘ ρ.fill) = d] ≤ 3 * (640 * p * (Nat.sqrt (formulaSize f) + 1)) ^ d`.
3. **Block-uniform `1`-per-block spectral switching
   (`expect_blockRestrict_base_pow_totalDegree_le_formulaSize`,
   `exists_blockRestrict_sum_pow_totalDegree_le`):** under the uniform distribution over
   `1`-free-variable-per-block restrictions `(t, z)` on `Fin (b * m)` (where every parity block
   survives automatically), every `A` of size `d` lies in `blockFreeSet t` with probability at
   most `(1 / m) ^ d`, giving `𝔼_{t, z}[β ^ deg(f ↾ (t, z))] ≤ 4` whenever
   `640 * (Nat.sqrt (formulaSize f) + 1) * β / m ≤ 1 / 2`.
4. **Read-once macro-tree decomposition and Hamming-ball Möbius counting
   (`exists_readOnce_macroTree_of_leafSize`, `card_filter_macroTree_degree_le_lt`,
   `andreev_mul_le_formulaSize`, `formulaSize_andreev_div_ge_pow_three_div_log_pow_four`):**
   decomposing a minimal `DMFormula` for `andreev b (2 ^ b / b)` (independent of the truth table
   `h`) into a fixed read-once `PosFormula` macro-tree of `K ≤ 3 L / s + 1` components of leaf
   size `≤ 2 s`, choosing `(t, z)` so that `∑_i (b + 1) ^ deg(g_i) ≤ 4 K`, and encoding each
   low-degree `b`-bit component via Boolean Möbius reconstruction
   (`BitString.lowDegree_reconstruction`) on the Hamming ball `{#U ≤ d}` yields `2 ^ b ≤ 12 K` and
   hence `c * N ^ 3 / (Real.log N) ^ 4 ≤ formulaSize (andreev b (2 ^ b / b))`.
   *Scope note:* [Tal2014] achieves the sharper `Ω(N ^ 3 / (log ^ 2 N * log log N))` bound via
   full `p ^ 2` formula shrinkage; the direct spectral-switching plus Hamming-ball Möbius counting
   argument formalized here gives `Ω(N ^ 3 / log ^ 4 N)` without invoking Håstad's combinatorial
   shrinkage.

## Main definitions

* `Cslib.Circuits.Boolean.blockFreeSet`: `1`-variable-per-block free set on `Fin (b * m)`.

## Main results

* `Cslib.Circuits.Boolean.sum_fourierCoeff_bitVal_sq_gt_le_formulaSize`: Tal's exponential Fourier
  tail for Boolean functions in terms of `formulaSize`.
* `Cslib.Circuits.Boolean.one_div_four_pow_le_sum_fourierCoeff_sq_of_totalDegree_eq`: top-degree
  Fourier granularity lower bound `(1 / 4) ^ d` for degree-`d` Boolean functions.
* `Cslib.Circuits.Boolean.rpProb_totalDegree_eq_le_formulaSize`: Tal's spectral switching lemma
  under `R_p` ([Tal2014], Theorem 3.2).
* `Cslib.Circuits.Boolean.expect_blockRestrict_base_pow_totalDegree_le_formulaSize`: base-`β`
  exponential-degree moment bound under uniform `1`-per-block restrictions.
* `Cslib.Circuits.Boolean.exists_blockRestrict_sum_pow_totalDegree_le`: simultaneous
  `1`-per-block restriction keeping `∑ i, (b + 1) ^ deg ≤ 4 * K` across `K` Boolean functions of
  formula size at most `2 * s`.
* `Cslib.Circuits.Boolean.exists_readOnce_macroTree_of_leafSize`: read-once binary `PosFormula`
  macro-tree decomposition of a `DMFormula n` into components of leaf size at most `2 * s`.
* `Cslib.Circuits.Boolean.card_filter_macroTree_degree_le_lt`: fewer than `2 ^ (3 * R + 1)`
  functions are computed by a fixed macro-tree with total degree cost at most `R`.
* `Cslib.Circuits.Boolean.andreev_mul_le_formulaSize`: finite-`(b, m, s)` Tal–Andreev lower bound
  `s * 2 ^ b ≤ 36 * formulaSize (andreev b m) + 12 * s`.
* `Cslib.Circuits.Boolean.formulaSize_andreev_div_ge_pow_three_div_log_pow_four`: unconditional
  `Ω(N ^ 3 / log ^ 4 N)` De Morgan formula leaf-size lower bound for `andreev b (2 ^ b / b)`.

## References

* [A. E. Andreev, *On a Method for Obtaining More Than Quadratic Effective Lower Bounds for the
  Complexity of π-Schemes*][Andreev1987]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 6][Jukna2012]
* [N. Nisan, M. Szegedy, *On the degree of Boolean functions as real polynomials*][NisanSzegedy1994]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [B. W. Reichardt, *Reflections for Quantum Query Algorithms*][Reichardt2011]
* [A. Tal, *Shrinkage of De Morgan Formulae by Spectral Techniques*][Tal2014]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Finset Function
open scoped BigOperators NNReal

/-! ### Part 1: Parseval and Tal's exponential Fourier tail -/

/-- Parseval bound on the high-degree Fourier tail of a Boolean function approximated uniformly
within `ε` by a function in `lowDegree ℝ (Fin n) D`. -/
private theorem sum_fourierCoeff_bitVal_sq_gt_le_of_lowDegree_approx {n D : ℕ}
    (f : BooleanFunction n) {p : BitString n → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hp : p ∈ lowDegree ℝ (Fin n) D) (happrox : ∀ x : BitString n, |bitVal ℝ (f x) - p x| ≤ ε) :
    ∑ S : Finset (Fin n) with D < #S, fourierCoeff (fun x => bitVal ℝ (f x)) S ^ 2 ≤ ε ^ 2 := by
  let err : BitString n → ℝ := fun x => bitVal ℝ (f x) - p x
  have herr_coeff (S : Finset (Fin n)) (hS : D < #S) :
      fourierCoeff err S = fourierCoeff (fun x => bitVal ℝ (f x)) S := by
    rw [fourierCoeff_sub (fun x => bitVal ℝ (f x)) p S,
      mem_lowDegree_iff_fourierCoeff_eq_zero.1 hp S hS, sub_zero]
  calc ∑ S : Finset (Fin n) with D < #S, fourierCoeff (fun x => bitVal ℝ (f x)) S ^ 2
      = ∑ S : Finset (Fin n) with D < #S, fourierCoeff err S ^ 2 :=
          Finset.sum_congr rfl fun S hS => by rw [herr_coeff S (mem_filter.1 hS).2]
    _ ≤ ∑ S : Finset (Fin n), fourierCoeff err S ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = 𝔼 x : BitString n, err x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq err).symm
    _ ≤ ε ^ 2 := by
          refine Finset.expect_le univ_nonempty fun x _ => ?_
          have habs : |err x| ≤ ε := happrox x
          have hsq : |err x| ^ 2 ≤ ε ^ 2 := by nlinarith [abs_nonneg (err x)]
          simpa [sq_abs] using hsq

private theorem pow_sixteen_div_25_sq_le {q : ℕ} (hq : 1 ≤ q) :
    ((16 / 25 : ℝ) ^ (q - 1)) ^ 2 ≤ 2 * (1 / 2 : ℝ) ^ q := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have h1 : ((16 / 25 : ℝ) ^ r) ^ 2 = ((16 / 25 : ℝ) ^ 2) ^ r := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h2 : ((16 / 25 : ℝ) ^ 2) ^ r ≤ (1 / 2 : ℝ) ^ r :=
    pow_le_pow_left₀ (by positivity) (by norm_num) r
  have h3 : (1 / 2 : ℝ) ^ r = 2 * (1 / 2 : ℝ) ^ (r + 1) := by
    rw [pow_succ]
    ring
  simpa using (h1.le.trans h2).trans_eq h3

/-- **Tal's exponential Fourier tail for De Morgan formulas** ([Tal2014], combining Parseval with
Reichardt's amplified approximate-degree bound `approxDegree_le_formulaSize` [Reichardt2011]):
for every Boolean function `f : BooleanFunction n` and every degree cutoff `m : ℕ`, the Fourier
weight of `bitVal ℝ ∘ f` strictly above degree `m` is at most
`2 * (1 / 2) ^ (m / (40 * (Nat.sqrt (formulaSize f) + 1)))`. -/
theorem sum_fourierCoeff_bitVal_sq_gt_le_formulaSize {n : ℕ} (f : BooleanFunction n) (m : ℕ) :
    ∑ S : Finset (Fin n) with m < #S,
        fourierCoeff (fun x => bitVal ℝ (f x)) S ^ 2 ≤
      2 * (1 / 2 : ℝ) ^ (m / (40 * (Nat.sqrt (formulaSize f) + 1))) := by
  set B : ℕ := 20 * (Nat.sqrt (formulaSize f) + 1)
  set M : ℕ := 2 * B
  have hM_eq : 40 * (Nat.sqrt (formulaSize f) + 1) = M := by
    dsimp only [M, B]
    ring
  rw [hM_eq]
  set q : ℕ := m / M
  by_cases hq0 : q = 0
  · rw [hq0, pow_zero, mul_one]
    have hle1 : ∑ S : Finset (Fin n) with m < #S,
        fourierCoeff (fun x => bitVal ℝ (f x)) S ^ 2 ≤ 1 :=
      sum_fourierCoeff_sq_le_one_of_abs_le_one
        (fun x => by cases f x <;> norm_num) _
    linarith
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    set r : ℕ := q - 1
    let ε : ℝ≥0 := (1 / 5 : ℝ≥0) * (16 / 25 : ℝ≥0) ^ r
    obtain ⟨p, hp_deg, hp_approx⟩ :=
      QueryComplexity.exists_mem_lowDegree_approxDegree (f := f) (ε := ε)
    have hp_mem : p ∈ lowDegree ℝ (Fin n) (20 * (2 * r + 1) * (Nat.sqrt (formulaSize f) + 1)) :=
      lowDegree_mono (approxDegree_le_formulaSize f r) hp_deg
    have hD_le : 20 * (2 * r + 1) * (Nat.sqrt (formulaSize f) + 1) ≤ m := by
      have hqm : q * M ≤ m := Nat.div_mul_le_self m M
      have hmul : (2 * r + 1) * B ≤ (2 * q) * B := Nat.mul_le_mul_right B (by omega)
      have heq1 : 20 * (2 * r + 1) * (Nat.sqrt (formulaSize f) + 1) = (2 * r + 1) * B := by
        dsimp only [B]
        ring
      have heq2 : (2 * q) * B = q * M := by
        dsimp only [M]
        ring
      omega
    have hε_le : (ε : ℝ) ≤ (16 / 25 : ℝ) ^ r := by
      have hcoe : (ε : ℝ) = (1 / 5 : ℝ) * (16 / 25 : ℝ) ^ r := by
        dsimp only [ε]
        push_cast
        rfl
      have hnn : (0 : ℝ) ≤ (16 / 25 : ℝ) ^ r := by positivity
      linarith
    have htail := sum_fourierCoeff_bitVal_sq_gt_le_of_lowDegree_approx f
      (ε := (16 / 25 : ℝ) ^ r) (by positivity) hp_mem fun x => by
        rw [abs_sub_comm]
        exact (hp_approx x).trans hε_le
    have hsub : ∑ S : Finset (Fin n) with m < #S,
          fourierCoeff (fun x => bitVal ℝ (f x)) S ^ 2 ≤
        ∑ S : Finset (Fin n) with 20 * (2 * r + 1) * (Nat.sqrt (formulaSize f) + 1) < #S,
          fourierCoeff (fun x => bitVal ℝ (f x)) S ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun S hS => mem_filter.2 ⟨mem_univ S, lt_of_le_of_lt hD_le (mem_filter.1 hS).2⟩)
        (fun _ _ _ => sq_nonneg _)
    exact (hsub.trans htail).trans (pow_sixteen_div_25_sq_le hq1)

/-! ### Part 2: Pascal Abel summation and Fourier granularity -/

/-- Hockey-stick / Pascal summation identity: for `1 ≤ d`,
`u.choose d = ∑ j ∈ Ico d (u + 1), (j - 1).choose (d - 1)`. -/
private theorem choose_eq_sum_Ico {u d : ℕ} (hd : 1 ≤ d) :
    u.choose d = ∑ j ∈ Ico d (u + 1), (j - 1).choose (d - 1) := by
  induction u with
  | zero =>
    rw [Nat.choose_eq_zero_of_lt (by omega), Ico_eq_empty (by omega), sum_empty]
  | succ u ih =>
    by_cases hud : u + 1 < d
    · rw [Nat.choose_eq_zero_of_lt hud, Ico_eq_empty (by omega), sum_empty]
    · have hIco : Ico d (u + 2) = insert (u + 1) (Ico d (u + 1)) := by
        ext j
        simp only [mem_Ico, mem_insert]
        omega
      rw [hIco, sum_insert (by simp), ← ih]
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1, Nat.choose_succ_succ]
      simp [← hd1, add_comm]

/-- Elementary Bernoulli bound without `Real.exp`: for `1 ≤ M` and `k ≤ M`,
`(1 + 1 / (4 * M)) ^ k ≤ 1 + k / (2 * M)`. -/
private theorem one_add_inv_four_pow_le {M k : ℕ} (hM : 1 ≤ M) (hk : k ≤ M) :
    (1 + 1 / (4 * (M : ℝ))) ^ k ≤ 1 + (k : ℝ) / (2 * (M : ℝ)) := by
  have hMpos : (0 : ℝ) < M := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ M := by omega
    have hih := ih hk_le
    rw [pow_succ]
    have hk_r : (k : ℝ) ≤ M := by exact_mod_cast hk_le
    calc (1 + 1 / (4 * (M : ℝ))) ^ k * (1 + 1 / (4 * (M : ℝ)))
        ≤ (1 + (k : ℝ) / (2 * (M : ℝ))) * (1 + 1 / (4 * (M : ℝ))) :=
          mul_le_mul_of_nonneg_right hih (by positivity)
      _ = 1 + (k : ℝ) / (2 * (M : ℝ)) + 1 / (4 * (M : ℝ)) +
            (k : ℝ) / (8 * (M : ℝ) * (M : ℝ)) := by ring
      _ ≤ 1 + (k : ℝ) / (2 * (M : ℝ)) + 1 / (4 * (M : ℝ)) +
            (M : ℝ) / (8 * (M : ℝ) * (M : ℝ)) := by gcongr
      _ = 1 + (k : ℝ) / (2 * (M : ℝ)) + 3 / (8 * (M : ℝ)) := by
          field_simp
          ring
      _ ≤ 1 + ((k + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) := by
          push_cast
          rw [add_div]
          have : 3 / (8 * (M : ℝ)) ≤ 1 / (2 * (M : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          linarith

/-- Finite geometric series bound: `∑ q ∈ range Q, (3 / 4 : ℝ) ^ q ≤ 4`. -/
private theorem sum_range_three_fourths_pow_le (Q : ℕ) :
    ∑ q ∈ range Q, (3 / 4 : ℝ) ^ q ≤ 4 := by
  have hgeom (k : ℕ) : ∑ q ∈ range k, (3 / 4 : ℝ) ^ q = 4 * (1 - (3 / 4 : ℝ) ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  rw [hgeom Q]
  have : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ Q := by positivity
  linarith

/-- Binomial upper bound `(k.choose r : ℝ) ≤ (1 + lam) ^ k / lam ^ r` for `lam > 0`. -/
private theorem choose_le_one_add_pow_div {lam : ℝ} (hlam : 0 < lam) (k r : ℕ) :
    (k.choose r : ℝ) ≤ (1 + lam) ^ k / lam ^ r := by
  by_cases hrk : r ≤ k
  · rw [le_div_iff₀ (pow_pos hlam r)]
    have hexp : (lam + 1) ^ k = ∑ i ∈ range (k + 1), lam ^ i * 1 ^ (k - i) * (k.choose i : ℝ) :=
      add_pow lam 1 k
    have hmem : r ∈ range (k + 1) := mem_range.2 (by omega)
    have hsingle := Finset.single_le_sum
      (f := fun i => lam ^ i * 1 ^ (k - i) * (k.choose i : ℝ))
      (fun i _ => by positivity) hmem
    rw [← hexp, one_pow, mul_one, mul_comm, add_comm lam 1] at hsingle
    exact hsingle
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    positivity

/-- Pascal Abel summation identity:
`∑ u ∈ range (n + 1), (u.choose d : ℝ) * w u =`
`∑ j ∈ Ico d (n + 1), ((j - 1).choose (d - 1) : ℝ) * ∑_{j - 1 < u} w u`. -/
private theorem sum_choose_mul_eq_abel {n d : ℕ} (hd : 1 ≤ d) (w : ℕ → ℝ) :
    ∑ u ∈ range (n + 1), (u.choose d : ℝ) * w u =
      ∑ j ∈ Ico d (n + 1),
        ((j - 1).choose (d - 1) : ℝ) * (∑ u ∈ range (n + 1) with j - 1 < u, w u) := by
  have h1 :
      ∑ u ∈ range (n + 1), (u.choose d : ℝ) * w u =
        ∑ u ∈ range (n + 1),
          ∑ j ∈ Ico d (n + 1),
            if j ≤ u then ((j - 1).choose (d - 1) : ℝ) * w u else 0 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hun : u ≤ n := by
      have := mem_range.1 hu
      omega
    rw [choose_eq_sum_Ico hd, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_Ico, mem_filter]
    omega
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : d ≤ j := (mem_Ico.1 hj).1
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  simp only [mem_filter, mem_range]
  omega

private theorem choose_mul_exp_tail_step {M d : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    (k.choose (d - 1) : ℝ) * (2 * (1 / 2 : ℝ) ^ (k / M)) ≤
      3 * (4 * (M : ℝ)) ^ (d - 1) * (3 / 4 : ℝ) ^ (k / M) := by
  have hMpos : (0 : ℝ) < M := by positivity
  set lam : ℝ := 1 / (4 * (M : ℝ))
  have hlampos : 0 < lam := by positivity
  have h1lam_M : (1 + lam) ^ M ≤ (3 / 2 : ℝ) := by
    have h := one_add_inv_four_pow_le hM le_rfl
    have heq : 1 + (M : ℝ) / (2 * (M : ℝ)) = 3 / 2 := by
      field_simp
      ring
    linarith
  set q := k / M
  have hk_le : k ≤ (q + 1) * M := by
    have hmod : M * q + k % M = k := Nat.div_add_mod k M
    have hlt := Nat.mod_lt k (by omega : 0 < M)
    have hmul : (q + 1) * M = M * q + M := by ring
    omega
  have hpow_le : (1 + lam) ^ k ≤ (3 / 2 : ℝ) ^ (q + 1) := by
    calc (1 + lam) ^ k
        ≤ (1 + lam) ^ ((q + 1) * M) := pow_le_pow_right₀ (by linarith) hk_le
      _ = ((1 + lam) ^ M) ^ (q + 1) := by rw [mul_comm, pow_mul]
      _ ≤ (3 / 2 : ℝ) ^ (q + 1) := pow_le_pow_left₀ (by positivity) h1lam_M _
  have hchoose : (k.choose (d - 1) : ℝ) ≤ (3 / 2 : ℝ) ^ (q + 1) * (4 * (M : ℝ)) ^ (d - 1) := by
    have hc := choose_le_one_add_pow_div hlampos k (d - 1)
    have hdiv : (1 + lam) ^ k / lam ^ (d - 1) = (1 + lam) ^ k * (4 * (M : ℝ)) ^ (d - 1) := by
      dsimp only [lam]
      rw [one_div, inv_pow, div_inv_eq_mul]
    rw [hdiv] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right hpow_le (by positivity))
  calc (k.choose (d - 1) : ℝ) * (2 * (1 / 2 : ℝ) ^ q)
      ≤ ((3 / 2 : ℝ) ^ (q + 1) * (4 * (M : ℝ)) ^ (d - 1)) * (2 * (1 / 2 : ℝ) ^ q) :=
        mul_le_mul_of_nonneg_right hchoose (by positivity)
    _ = 3 * (4 * (M : ℝ)) ^ (d - 1) * ((3 / 2 : ℝ) ^ q * (1 / 2 : ℝ) ^ q) := by
        rw [pow_succ]
        ring
    _ = 3 * (4 * (M : ℝ)) ^ (d - 1) * (3 / 4 : ℝ) ^ q := by
        rw [← mul_pow]
        norm_num

private theorem sum_range_three_fourths_div_eq {M : ℕ} (hM : 1 ≤ M) (R : ℕ) :
    ∑ k ∈ range (R * M), (3 / 4 : ℝ) ^ (k / M) = (M : ℝ) * ∑ q ∈ range R, (3 / 4 : ℝ) ^ q := by
  induction R with
  | zero => simp
  | succ R ihR =>
    rw [Nat.succ_mul, Finset.sum_range_add, ihR, Finset.sum_range_succ, mul_add]
    congr 1
    have hconst (t : ℕ) (ht : t ∈ range M) : (R * M + t) / M = R := by
      have htM : t < M := mem_range.1 ht
      rw [Nat.add_div (by omega), Nat.mul_div_cancel _ (by omega), Nat.div_eq_of_lt htM,
        Nat.mul_mod_left, zero_add, Nat.mod_eq_of_lt htM]
      simp [show ¬ M ≤ t by omega]
    calc ∑ t ∈ range M, (3 / 4 : ℝ) ^ ((R * M + t) / M)
        = ∑ _ ∈ range M, (3 / 4 : ℝ) ^ R :=
          Finset.sum_congr rfl fun t ht => by rw [hconst t ht]
      _ = (M : ℝ) * (3 / 4 : ℝ) ^ R := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem sum_Ico_choose_mul_tail_le {n M d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d) {w : ℕ → ℝ}
    (htail : ∀ m : ℕ, ∑ u ∈ range (n + 1) with m < u, w u ≤ 2 * (1 / 2 : ℝ) ^ (m / M)) :
    ∑ j ∈ Ico d (n + 1),
        ((j - 1).choose (d - 1) : ℝ) * (∑ u ∈ range (n + 1) with j - 1 < u, w u) ≤
      3 * (4 * (M : ℝ)) ^ d := by
  set Q : ℕ := n / M + 1
  have h1 :
      ∑ j ∈ Ico d (n + 1),
          ((j - 1).choose (d - 1) : ℝ) * (∑ u ∈ range (n + 1) with j - 1 < u, w u) ≤
        ∑ j ∈ Ico d (n + 1),
          3 * (4 * (M : ℝ)) ^ (d - 1) * (3 / 4 : ℝ) ^ ((j - 1) / M) :=
    Finset.sum_le_sum fun j _ =>
      (mul_le_mul_of_nonneg_left (htail (j - 1)) (Nat.cast_nonneg _)).trans
        (choose_mul_exp_tail_step hM (j - 1))
  have hinj : Set.InjOn (fun j : ℕ => j - 1) (Ico d (n + 1) : Set ℕ) := by
    intro a ha b hb hab
    simp only [mem_coe, mem_Ico] at ha hb
    dsimp only at hab
    omega
  have hsub : (Ico d (n + 1)).image (fun j => j - 1) ⊆ range (Q * M) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
    rw [mem_Ico] at hj
    rw [mem_range]
    have hmod := Nat.div_add_mod n M
    have hlt' := Nat.mod_lt n (by omega : 0 < M)
    have hmul : Q * M = M * (n / M) + M := by
      dsimp only [Q]
      ring
    omega
  have h2 :
      ∑ j ∈ Ico d (n + 1), 3 * (4 * (M : ℝ)) ^ (d - 1) * (3 / 4 : ℝ) ^ ((j - 1) / M) ≤
        ∑ k ∈ range (Q * M), 3 * (4 * (M : ℝ)) ^ (d - 1) * (3 / 4 : ℝ) ^ (k / M) := by
    rw [← Finset.sum_image
      (f := fun k : ℕ => 3 * (4 * (M : ℝ)) ^ (d - 1) * (3 / 4 : ℝ) ^ (k / M)) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  calc ∑ j ∈ Ico d (n + 1),
          ((j - 1).choose (d - 1) : ℝ) * (∑ u ∈ range (n + 1) with j - 1 < u, w u)
      ≤ ∑ k ∈ range (Q * M), 3 * (4 * (M : ℝ)) ^ (d - 1) * (3 / 4 : ℝ) ^ (k / M) := h1.trans h2
    _ = 3 * (M : ℝ) * (4 * (M : ℝ)) ^ (d - 1) * ∑ q ∈ range Q, (3 / 4 : ℝ) ^ q := by
        rw [← Finset.mul_sum, sum_range_three_fourths_div_eq hM Q]
        ring
    _ ≤ 3 * (M : ℝ) * (4 * (M : ℝ)) ^ (d - 1) * 4 :=
        mul_le_mul_of_nonneg_left (sum_range_three_fourths_pow_le Q) (by positivity)
    _ = 3 * ((4 * (M : ℝ)) ^ (d - 1) * (4 * (M : ℝ))) := by ring
    _ = 3 * (4 * (M : ℝ)) ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd]

/-- **Pascal Abel summation**: any real sequence `w` on `{0, ..., n}` with exponential tail
`∑_{u > m} w u ≤ 2 * (1 / 2) ^ (m / M)` satisfies
`∑ u ∈ range (n + 1), (u.choose d : ℝ) * p ^ d * w u ≤ 3 * (4 * M * p) ^ d` for all `d ≥ 1`
and `p ≥ 0`. -/
private theorem sum_choose_mul_weight_le {n M d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d)
    {p : ℝ} (hp : 0 ≤ p) {w : ℕ → ℝ}
    (htail : ∀ m : ℕ, ∑ u ∈ range (n + 1) with m < u, w u ≤ 2 * (1 / 2 : ℝ) ^ (m / M)) :
    ∑ u ∈ range (n + 1), (u.choose d : ℝ) * p ^ d * w u ≤ 3 * (4 * (M : ℝ) * p) ^ d := by
  calc ∑ u ∈ range (n + 1), (u.choose d : ℝ) * p ^ d * w u
      = p ^ d * ∑ u ∈ range (n + 1), (u.choose d : ℝ) * w u := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ p ^ d * (3 * (4 * (M : ℝ)) ^ d) :=
          mul_le_mul_of_nonneg_left
            ((sum_choose_mul_eq_abel (n := n) hd w).le.trans
              (sum_Ico_choose_mul_tail_le hM hd htail))
            (pow_nonneg hp d)
    _ = 3 * (4 * (M : ℝ) * p) ^ d := by
          rw [mul_pow]
          ring

/-- Granularity lower bound on the top-degree Fourier weight of a Boolean function: if
`totalDegree (fun x => bitVal ℝ (g x)) = d` with `1 ≤ d`, then the Fourier weight of
`bitVal ℝ ∘ g` on sets of size at least `d` is at least `(1 / 4) ^ d` [NisanSzegedy1994]. -/
theorem one_div_four_pow_le_sum_fourierCoeff_sq_of_totalDegree_eq {n d : ℕ}
    (g : BooleanFunction n) (hd : 1 ≤ d)
    (hdeg : totalDegree (fun x => bitVal ℝ (g x)) = d) :
    (1 / 4 : ℝ) ^ d ≤
      ∑ S : Finset (Fin n) with d ≤ #S, fourierCoeff (fun x => bitVal ℝ (g x)) S ^ 2 := by
  have hne0 : totalDegree (fun x => bitVal ℝ (g x)) ≠ 0 := by omega
  obtain ⟨S, hScard, hSne⟩ := exists_card_eq_totalDegree_fourierCoeff_ne_zero hne0
  rw [hdeg] at hScard
  have hbit_eq : (fun x => ((bitVal ℤ (g x) : ℤ) : ℝ)) = fun x => bitVal ℝ (g x) := by
    funext x
    cases g x <;> simp [bitVal]
  have hmem : (fun x => ((bitVal ℤ (g x) : ℤ) : ℝ)) ∈ lowDegree ℝ (Fin n) d := by
    rw [hbit_eq, ← totalDegree_le_iff_mem_lowDegree, hdeg]
  obtain ⟨z, hz⟩ := exists_fourierCoeff_eq_intCast_div_two_pow_of_mem_lowDegree
    (fun x => bitVal ℤ (g x)) hmem S
  rw [hbit_eq] at hz
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_div] at hz
    exact hSne hz
  have hz_sq : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ z ^ 2 := by
      have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
      nlinarith [sq_abs z]
    exact_mod_cast h1
  have hS_sq : (1 / 4 : ℝ) ^ d ≤ fourierCoeff (fun x => bitVal ℝ (g x)) S ^ 2 := by
    rw [hz, div_pow, div_pow, one_pow]
    have hden : ((2 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ d := by
      rw [← pow_mul, mul_comm d 2, pow_mul]
      norm_num
    rw [hden]
    exact div_le_div_of_nonneg_right hz_sq (by positivity)
  have hmemS : S ∈ (univ : Finset (Finset (Fin n))).filter (fun T => d ≤ #T) :=
    mem_filter.2 ⟨mem_univ S, hScard.ge⟩
  exact hS_sq.trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) hmemS)

private theorem sum_fourierCoeff_sq_gt_eq_sum_range {n : ℕ} (f : BitString n → ℝ) (m : ℕ) :
    ∑ u ∈ range (n + 1) with m < u,
        (∑ U : Finset (Fin n) with #U = u, fourierCoeff f U ^ 2) =
      ∑ U : Finset (Fin n) with m < #U, fourierCoeff f U ^ 2 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := (range (n + 1)).filter fun u => m < u)]
  · refine Finset.sum_congr rfl fun u hu => Finset.sum_congr ?_ fun _ _ => rfl
    ext U
    simp only [mem_filter, mem_univ, true_and]
    have hum : m < u := (mem_filter.1 hu).2
    exact ⟨fun h => ⟨h ▸ hum, h⟩, fun h => h.2⟩
  · intro U hU
    refine mem_filter.2 ⟨mem_range.2 ?_, (mem_filter.1 hU).2⟩
    have := card_le_univ U
    rw [Fintype.card_fin] at this
    omega

private theorem sum_fourierCoeff_sq_mul_choose_eq_sum_range {n d : ℕ} (p : ℝ)
    (f : BitString n → ℝ) :
    ∑ U : Finset (Fin n), fourierCoeff f U ^ 2 * (((#U).choose d : ℝ) * p ^ d) =
      ∑ u ∈ range (n + 1), (u.choose d : ℝ) * p ^ d *
        (∑ U : Finset (Fin n) with #U = u, fourierCoeff f U ^ 2) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (n + 1))
    (fun U _ => mem_range.2 (by
      have := card_le_univ U
      rw [Fintype.card_fin] at this
      omega))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [(mem_filter.1 hU).2]
  ring

private theorem sum_fourierCoeff_sq_mul_choose_le {n M d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d)
    {p : ℝ} (hp : 0 ≤ p) (f : BitString n → ℝ)
    (htail : ∀ m : ℕ,
      ∑ U : Finset (Fin n) with m < #U, fourierCoeff f U ^ 2 ≤ 2 * (1 / 2 : ℝ) ^ (m / M)) :
    ∑ U : Finset (Fin n), fourierCoeff f U ^ 2 * (((#U).choose d : ℝ) * p ^ d) ≤
      3 * (4 * (M : ℝ) * p) ^ d := by
  rw [sum_fourierCoeff_sq_mul_choose_eq_sum_range]
  exact sum_choose_mul_weight_le hM hd hp fun m => by
    rw [sum_fourierCoeff_sq_gt_eq_sum_range]
    exact htail m

/-! ### Part 3: Tal's spectral switching lemma under `R_p` -/

/-- Partial assignment keeping coordinates in `J` free and fixing coordinates outside `J` to `z`. -/
private def toPartialAssignment {n : ℕ} (J : Finset (Fin n)) (z : BitString n) :
    PartialAssignment (Fin n) :=
  fun i => if i ∈ J then none else some (z i)

private theorem fill_toPartialAssignment {n : ℕ} (J : Finset (Fin n)) (z x : BitString n) :
    (toPartialAssignment J z).fill x = J.piecewise x z := by
  funext i
  by_cases hi : i ∈ J <;> simp [PartialAssignment.fill, toPartialAssignment, Finset.piecewise, hi]

private theorem card_filter_toPartialAssignment_eq {n : ℕ} (ρ : PartialAssignment (Fin n)) :
    #((univ : Finset (BitString n)).filter fun z => toPartialAssignment ρ.free z = ρ) =
      2 ^ #ρ.free := by
  let allowed : Fin n → Finset Bool := fun i =>
    match ρ i with
    | none => univ
    | some c => {c}
  have hfilt :
      ((univ : Finset (BitString n)).filter fun z => toPartialAssignment ρ.free z = ρ) =
        Fintype.piFinset allowed := by
    ext z
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, allowed]
    constructor
    · intro h i
      have hi := congrFun h i
      simp only [toPartialAssignment, PartialAssignment.mem_free] at hi
      cases hρi : ρ i with
      | none => exact mem_univ _
      | some c =>
        rw [hρi] at hi
        simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq] at hi
        simp [hi]
    · intro h
      funext i
      have hi := h i
      simp only [toPartialAssignment, PartialAssignment.mem_free]
      cases hρi : ρ i with
      | none => simp
      | some c =>
        rw [hρi] at hi
        simp only [mem_singleton] at hi
        simp [hi]
  rw [hfilt, Fintype.card_piFinset]
  have hprod : ∏ i : Fin n, #(allowed i) = ∏ i : Fin n, if i ∈ ρ.free then 2 else 1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [allowed, PartialAssignment.mem_free]
    cases ρ i <;> simp
  rw [hprod, Finset.prod_ite_mem, univ_inter, Finset.prod_const]

private theorem rpWeight_eq_pow_free {n : ℕ} (p : ℝ) (ρ : PartialAssignment (Fin n)) :
    rpWeight p ρ = p ^ #ρ.free * ((1 - p) / 2) ^ (n - #ρ.free) := by
  unfold rpWeight
  rw [← Finset.prod_mul_prod_compl ρ.free]
  have h1 : ∏ i ∈ ρ.free, coordWeight p (ρ i) = p ^ #ρ.free := by
    calc ∏ i ∈ ρ.free, coordWeight p (ρ i)
        = ∏ _ ∈ ρ.free, p := Finset.prod_congr rfl fun i hi => by
            rw [PartialAssignment.mem_free.1 hi]
            rfl
      _ = p ^ #ρ.free := Finset.prod_const _
  have h2 : ∏ i ∈ ρ.freeᶜ, coordWeight p (ρ i) = ((1 - p) / 2) ^ (n - #ρ.free) := by
    calc ∏ i ∈ ρ.freeᶜ, coordWeight p (ρ i)
        = ∏ _ ∈ ρ.freeᶜ, ((1 - p) / 2) := Finset.prod_congr rfl fun i hi => by
            have hne : ρ i ≠ none := by simpa [PartialAssignment.mem_free] using hi
            cases hρi : ρ i with
            | none => exact absurd hρi hne
            | some _ => rfl
      _ = ((1 - p) / 2) ^ #ρ.freeᶜ := Finset.prod_const _
      _ = ((1 - p) / 2) ^ (n - #ρ.free) := by rw [card_compl, Fintype.card_fin]
  rw [h1, h2]

private theorem sum_expect_toPartialAssignment_eq {n : ℕ} (p : ℝ)
    (Φ : PartialAssignment (Fin n) → ℝ) :
    ∑ J : Finset (Fin n),
        p ^ #J * (1 - p) ^ (n - #J) * 𝔼 z : BitString n, Φ (toPartialAssignment J z) =
      ∑ ρ : PartialAssignment (Fin n),
        ∑ _z ∈ (univ : Finset (BitString n)).filter (fun z => toPartialAssignment ρ.free z = ρ),
          (p ^ #ρ.free * (1 - p) ^ (n - #ρ.free) / (2 : ℝ) ^ n) * Φ ρ := by
  have hstep1 :
      ∑ J : Finset (Fin n),
          p ^ #J * (1 - p) ^ (n - #J) * 𝔼 z : BitString n, Φ (toPartialAssignment J z) =
        ∑ J : Finset (Fin n), ∑ z : BitString n,
          (p ^ #J * (1 - p) ^ (n - #J) / (2 : ℝ) ^ n) * Φ (toPartialAssignment J z) := by
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hstep1]
  have hfiber_sum (J : Finset (Fin n)) :
      ∑ z : BitString n,
          (p ^ #J * (1 - p) ^ (n - #J) / (2 : ℝ) ^ n) * Φ (toPartialAssignment J z) =
        ∑ ρ : PartialAssignment (Fin n) with ρ.free = J,
          ∑ z ∈ (univ : Finset (BitString n)).filter (fun z => toPartialAssignment J z = ρ),
            (p ^ #J * (1 - p) ^ (n - #J) / (2 : ℝ) ^ n) * Φ ρ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := toPartialAssignment J)
      (t := (univ : Finset (PartialAssignment (Fin n))).filter fun ρ => ρ.free = J)]
    · exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun z hz => by
        rw [(mem_filter.1 hz).2]
    · intro z _
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      ext i
      by_cases hi : i ∈ J <;> simp [PartialAssignment.mem_free, toPartialAssignment, hi]
  simp_rw [hfiber_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ : PartialAssignment (Fin n) => ρ.free)
    (s := univ) (t := univ) (fun _ _ => mem_univ _)]
  exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun ρ hρ => by
    rw [(mem_filter.1 hρ).2]

/-- Rewriting an `R_p`-weighted expectation over `PartialAssignment (Fin n)` as a binomial average
over free sets `J` of the uniform expectation over fixed bits `z`. -/
private theorem sum_rpWeight_mul_eq_sum_expect {n : ℕ} (p : ℝ)
    (Φ : PartialAssignment (Fin n) → ℝ) :
    ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * Φ ρ =
      ∑ J : Finset (Fin n),
        p ^ #J * (1 - p) ^ (n - #J) * 𝔼 z : BitString n, Φ (toPartialAssignment J z) := by
  rw [sum_expect_toPartialAssignment_eq]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_const, card_filter_toPartialAssignment_eq ρ, nsmul_eq_mul, rpWeight_eq_pow_free]
  have hle : #ρ.free ≤ n := by
    have := card_le_univ ρ.free
    rwa [Fintype.card_fin] at this
  have h2pow : (2 : ℝ) ^ #ρ.free * (2 : ℝ) ^ (n - #ρ.free) = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [div_pow, ← h2pow]
  push_cast
  field_simp

private theorem sum_binomial_subset_eq_pow {n : ℕ} (p : ℝ) (A : Finset (Fin n)) :
    ∑ J : Finset (Fin n) with A ⊆ J, p ^ #J * (1 - p) ^ (n - #J) = p ^ #A := by
  have hbij :
      ∑ J : Finset (Fin n) with A ⊆ J, p ^ #J * (1 - p) ^ (n - #J) =
        ∑ K ∈ Aᶜ.powerset, p ^ (#A + #K) * (1 - p) ^ (#Aᶜ - #K) := by
    refine Finset.sum_nbij' (fun J => J \ A) (fun K => K ∪ A)
      (fun J hJ => mem_powerset.2 fun i hi => by
        simp only [mem_sdiff, mem_compl] at hi ⊢
        exact hi.2)
      (fun K _ => mem_filter.2 ⟨mem_univ _, subset_union_right⟩)
      (fun J hJ => sdiff_union_of_subset (mem_filter.1 hJ).2)
      (fun K hK => by
        have hdisj : Disjoint K A := disjoint_left.2 fun i hiK hiA =>
          (mem_compl.1 (mem_powerset.1 hK hiK)) hiA
        exact union_sdiff_cancel_right hdisj)
      (fun J hJ => ?_)
    have hAJ : A ⊆ J := (mem_filter.1 hJ).2
    have hcardJ : #J = #A + #(J \ A) := by rw [add_comm, card_sdiff_add_card_eq_card hAJ]
    have hcardAc : #Aᶜ = n - #A := by rw [card_compl, Fintype.card_fin]
    have hsub : n - #J = #Aᶜ - #(J \ A) := by
      rw [hcardJ, hcardAc]
      omega
    rw [hsub, hcardJ]
  rw [hbij]
  have hfactor :
      ∑ K ∈ Aᶜ.powerset, p ^ (#A + #K) * (1 - p) ^ (#Aᶜ - #K) =
        p ^ #A * ∑ K ∈ Aᶜ.powerset, p ^ #K * (1 - p) ^ (#Aᶜ - #K) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun K _ => by
      rw [pow_add]
      ring
  rw [hfactor]
  have hbinom : ∑ K ∈ Aᶜ.powerset, p ^ #K * (1 - p) ^ (#Aᶜ - #K) = (p + (1 - p)) ^ #Aᶜ := by
    have h1 := Finset.prod_add (fun _ => p) (fun _ => 1 - p) Aᶜ
    rw [Finset.prod_const] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun K hK => by
      rw [Finset.prod_const, Finset.prod_const, card_sdiff_of_subset (mem_powerset.1 hK)]
  rw [hbinom, add_sub_cancel, one_pow, mul_one]

/-- Subset union bound for binomial random subsets `J ⊆ Fin n`:
`∑_{J : d ≤ #(U ∩ J)} p ^ #J * (1 - p) ^ (n - #J) ≤ ((#U).choose d : ℝ) * p ^ d`. -/
private theorem sum_binomial_card_inter_ge_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U : Finset (Fin n)) (d : ℕ) :
    ∑ J : Finset (Fin n) with d ≤ #(U ∩ J), p ^ #J * (1 - p) ^ (n - #J) ≤
      ((#U).choose d : ℝ) * p ^ d := by
  have hterm_nn (J : Finset (Fin n)) : 0 ≤ p ^ #J * (1 - p) ^ (n - #J) :=
    mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  have h1 :
      ∑ J : Finset (Fin n) with d ≤ #(U ∩ J), p ^ #J * (1 - p) ^ (n - #J) ≤
        ∑ J : Finset (Fin n) with d ≤ #(U ∩ J),
          ∑ A ∈ U.powersetCard d, if A ⊆ J then p ^ #J * (1 - p) ^ (n - #J) else 0 := by
    refine Finset.sum_le_sum fun J hJ => ?_
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (mem_filter.1 hJ).2
    have hA : A ∈ U.powersetCard d := mem_powersetCard.2 ⟨hAsub.trans inter_subset_left, hAcard⟩
    have hAJ : A ⊆ J := hAsub.trans inter_subset_right
    have hsingle := Finset.single_le_sum
      (f := fun A' => if A' ⊆ J then p ^ #J * (1 - p) ^ (n - #J) else 0)
      (fun A' _ => by by_cases hA' : A' ⊆ J <;> simp [hA', hterm_nn J]) hA
    simpa [hAJ] using hsingle
  have hle_double :
      ∑ J : Finset (Fin n) with d ≤ #(U ∩ J), p ^ #J * (1 - p) ^ (n - #J) ≤
        ∑ A ∈ U.powersetCard d, ∑ J : Finset (Fin n) with A ⊆ J, p ^ #J * (1 - p) ^ (n - #J) := by
    refine h1.trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun A _ => ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun J hJ => mem_filter.2 ⟨mem_univ J, (mem_filter.1 hJ).2⟩) fun J _ _ => hterm_nn J
  calc ∑ J : Finset (Fin n) with d ≤ #(U ∩ J), p ^ #J * (1 - p) ^ (n - #J)
      ≤ ∑ A ∈ U.powersetCard d, ∑ J : Finset (Fin n) with A ⊆ J, p ^ #J * (1 - p) ^ (n - #J) :=
        hle_double
    _ = ∑ _ ∈ U.powersetCard d, p ^ d := Finset.sum_congr rfl fun A hA => by
        rw [sum_binomial_subset_eq_pow p A, (mem_powersetCard.1 hA).2]
    _ = ((#U).choose d : ℝ) * p ^ d := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

private theorem sum_rpWeight_mul_fourierTail_le_sum_choose {n : ℕ} (f : BitString n → ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    ∑ ρ : PartialAssignment (Fin n),
        rpWeight p ρ *
          (∑ S : Finset (Fin n) with d ≤ #S, fourierCoeff (fun x => f (ρ.fill x)) S ^ 2) ≤
      ∑ U : Finset (Fin n), fourierCoeff f U ^ 2 * (((#U).choose d : ℝ) * p ^ d) := by
  have hexp_eq :
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight p ρ *
            (∑ S : Finset (Fin n) with d ≤ #S, fourierCoeff (fun x => f (ρ.fill x)) S ^ 2) =
        ∑ U : Finset (Fin n),
          fourierCoeff f U ^ 2 *
            ∑ J : Finset (Fin n) with d ≤ #(U ∩ J), p ^ #J * (1 - p) ^ (n - #J) := by
    rw [sum_rpWeight_mul_eq_sum_expect]
    have hinner (J : Finset (Fin n)) :
        𝔼 z : BitString n,
            (∑ S : Finset (Fin n) with d ≤ #S,
              fourierCoeff (fun x => f ((toPartialAssignment J z).fill x)) S ^ 2) =
          ∑ U : Finset (Fin n) with d ≤ #(U ∩ J), fourierCoeff f U ^ 2 := by
      have hcongr (z : BitString n) :
          (fun x => f ((toPartialAssignment J z).fill x)) = fun x => f (J.piecewise x z) :=
        funext fun x => by rw [fill_toPartialAssignment]
      simp_rw [hcongr]
      exact expect_sum_fourierCoeff_piecewise_sq f J d
    simp_rw [hinner, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun J _ => by split_ifs <;> ring
  rw [hexp_eq]
  exact Finset.sum_le_sum fun U _ =>
    mul_le_mul_of_nonneg_left (sum_binomial_card_inter_ge_le hp0 hp1 U d) (sq_nonneg _)

private theorem rpProb_totalDegree_eq_le_of_expect_fourierTail {n d : ℕ} (hd : 1 ≤ d)
    (g : BooleanFunction n) {p B : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hexp : ∑ ρ : PartialAssignment (Fin n),
        rpWeight p ρ *
          (∑ S : Finset (Fin n) with d ≤ #S,
            fourierCoeff (fun x => bitVal ℝ (g (ρ.fill x))) S ^ 2) ≤ B) :
    rpProb p (univ.filter fun ρ : PartialAssignment (Fin n) =>
        totalDegree (fun x => bitVal ℝ (g (ρ.fill x))) = d) ≤
      (4 : ℝ) ^ d * B := by
  have hmarkov :
      (1 / 4 : ℝ) ^ d *
          rpProb p (univ.filter fun ρ : PartialAssignment (Fin n) =>
            totalDegree (fun x => bitVal ℝ (g (ρ.fill x))) = d) ≤
        ∑ ρ : PartialAssignment (Fin n),
          rpWeight p ρ *
            (∑ S : Finset (Fin n) with d ≤ #S,
              fourierCoeff (fun x => bitVal ℝ (g (ρ.fill x))) S ^ 2) := by
    unfold rpProb
    rw [Finset.mul_sum]
    calc ∑ ρ ∈ univ.filter (fun ρ => totalDegree (fun x => bitVal ℝ (g (ρ.fill x))) = d),
            (1 / 4 : ℝ) ^ d * rpWeight p ρ
        ≤ ∑ ρ ∈ univ.filter (fun ρ => totalDegree (fun x => bitVal ℝ (g (ρ.fill x))) = d),
            rpWeight p ρ *
              (∑ S : Finset (Fin n) with d ≤ #S,
                fourierCoeff (fun x => bitVal ℝ (g (ρ.fill x))) S ^ 2) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            (one_div_four_pow_le_sum_fourierCoeff_sq_of_totalDegree_eq
              (g ∘ ρ.fill) hd (mem_filter.1 hρ).2)
            (rpWeight_nonneg hp0 hp1 ρ)
      _ ≤ ∑ ρ : PartialAssignment (Fin n),
            rpWeight p ρ *
              (∑ S : Finset (Fin n) with d ≤ #S,
                fourierCoeff (fun x => bitVal ℝ (g (ρ.fill x))) S ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ρ _ _ =>
            mul_nonneg (rpWeight_nonneg hp0 hp1 ρ) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h4 : (4 : ℝ) ^ d * ((1 / 4 : ℝ) ^ d *
      rpProb p (univ.filter fun ρ : PartialAssignment (Fin n) =>
        totalDegree (fun x => bitVal ℝ (g (ρ.fill x))) = d)) =
      rpProb p (univ.filter fun ρ : PartialAssignment (Fin n) =>
        totalDegree (fun x => bitVal ℝ (g (ρ.fill x))) = d) := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  rw [← h4]
  exact mul_le_mul_of_nonneg_left (hmarkov.trans hexp) (by positivity)

/-- **Tal's spectral switching lemma under `R_p`** ([Tal2014], Section 3, Theorem 3.2, combined with
Reichardt's amplified approximate-degree bound `approxDegree_le_formulaSize` [Reichardt2011]): for
every Boolean function `f : BooleanFunction n`, `p ∈ [0, 1]`, and `d ≥ 1`,
`Pr_{R_p}[totalDegree (bitVal ℝ ∘ f ∘ ρ.fill) = d] ≤ 3 * (640 * p * (√(formulaSize f) + 1)) ^ d`. -/
theorem rpProb_totalDegree_eq_le_formulaSize {n d : ℕ} (f : BooleanFunction n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd : 1 ≤ d) :
    rpProb p (univ.filter fun ρ : PartialAssignment (Fin n) =>
      totalDegree (fun x => bitVal ℝ (f (ρ.fill x))) = d) ≤
      3 * (640 * p * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ)) ^ d := by
  set fr : BitString n → ℝ := fun x => bitVal ℝ (f x)
  set M : ℕ := 40 * (Nat.sqrt (formulaSize f) + 1)
  have hM1 : 1 ≤ M := by
    have hpos : 0 < M := by
      dsimp only [M]
      positivity
    omega
  have hexp_le :
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight p ρ *
            (∑ S : Finset (Fin n) with d ≤ #S, fourierCoeff (fun x => fr (ρ.fill x)) S ^ 2) ≤
        3 * (4 * (M : ℝ) * p) ^ d :=
    (sum_rpWeight_mul_fourierTail_le_sum_choose fr hp0 hp1 d).trans
      (sum_fourierCoeff_sq_mul_choose_le hM1 hd hp0 fr
        (sum_fourierCoeff_bitVal_sq_gt_le_formulaSize f))
  have hmul4 := rpProb_totalDegree_eq_le_of_expect_fourierTail hd f hp0 hp1 hexp_le
  refine hmul4.trans_eq ?_
  have hM_cast : (M : ℝ) = 40 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ) := by
    dsimp only [M]
    push_cast
    ring
  rw [hM_cast]
  calc (4 : ℝ) ^ d * (3 * (4 * (40 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ)) * p) ^ d)
      = 3 * ((4 : ℝ) ^ d * (4 * (40 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ)) * p) ^ d) := by
          ring
    _ = 3 * ((4 : ℝ) * (4 * (40 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ)) * p)) ^ d := by
          rw [← mul_pow]
    _ = 3 * (640 * p * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ)) ^ d := by
          congr 2
          ring

/-! ### Part 4: Block-uniform `1`-per-block spectral switching and parity embedding -/

/-- The `1`-variable-per-block free set on `Fin (b * m)` determined by a choice of one coordinate
`t j : Fin m` in each block `j : Fin b`. -/
@[expose] def blockFreeSet {b m : ℕ} (t : Fin b → Fin m) : Finset (Fin (b * m)) :=
  univ.image fun j : Fin b => finProdFinEquiv (j, t j)

/-- A coordinate `u : Fin (b * m)` lies in `blockFreeSet t` iff its within-block index equals
`t` of its block index. -/
theorem mem_blockFreeSet_iff {b m : ℕ} (t : Fin b → Fin m) (u : Fin (b * m)) :
    u ∈ blockFreeSet t ↔ (finProdFinEquiv.symm u).2 = t (finProdFinEquiv.symm u).1 := by
  simp only [blockFreeSet, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    simp
  · intro h
    refine ⟨(finProdFinEquiv.symm u).1, ?_⟩
    rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Parity of the `m - 1` fixed bits of `z` in block `j` away from the free position `t j`. -/
private def blockRestParity {b m : ℕ} (t : Fin b → Fin m) (z : BitString (b * m)) (j : Fin b) :
    Bool :=
  parityOn (univ.erase (t j)) fun r : Fin m => z (finProdFinEquiv (j, r))

/-- Parity-inverting block embedding of `x : BitString b` into `BitString (b * m)`: fixed bits
come from `z`, while the free bit `(j, t j)` is set to `x j ^^ blockRestParity t z j` so that
block `j` has parity `x j`. -/
private def blockEmbed {b m : ℕ} (t : Fin b → Fin m) (z : BitString (b * m))
    (x : BitString b) : BitString (b * m) :=
  (blockFreeSet t).piecewise
    (fun u => x (finProdFinEquiv.symm u).1 ^^ blockRestParity t z (finProdFinEquiv.symm u).1) z

private theorem parity_blockEmbed {b m : ℕ} (t : Fin b → Fin m) (z : BitString (b * m))
    (x : BitString b) (j : Fin b) :
    parity m (fun r : Fin m => blockEmbed t z x (finProdFinEquiv (j, r))) = x j := by
  rw [parity, parityOn_eq_xor_erase (mem_univ (t j))]
  have hat : blockEmbed t z x (finProdFinEquiv (j, t j)) = (x j ^^ blockRestParity t z j) := by
    have hmem : finProdFinEquiv (j, t j) ∈ blockFreeSet t := mem_image.2 ⟨j, mem_univ j, rfl⟩
    simp [blockEmbed, Finset.piecewise, hmem]
  have hrest :
      parityOn (univ.erase (t j)) (fun r : Fin m => blockEmbed t z x (finProdFinEquiv (j, r))) =
        blockRestParity t z j := by
    unfold blockRestParity
    simp only [parityOn_eq_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hnot : finProdFinEquiv (j, r) ∉ blockFreeSet t := by
      rw [mem_blockFreeSet_iff]
      simpa using ne_of_mem_erase hr
    simp [blockEmbed, Finset.piecewise, hnot]
  rw [hat, hrest, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem andreev_append_blockEmbed {b m : ℕ} (h : BooleanFunction b)
    (t : Fin b → Fin m) (z : BitString (b * m)) (x : BitString b) :
    andreev b m
        (Fin.append ((BitString.equivFin b).arrowCongr (Equiv.refl Bool) h) (blockEmbed t z x)) =
      h x := by
  unfold andreev
  have hpar : (fun j => parity m fun r =>
      (Fin.append ((BitString.equivFin b).arrowCongr (Equiv.refl Bool) h) (blockEmbed t z x))
        (andreevBlockVar b m j r)) = x := by
    funext j
    simpa [andreevBlockVar, Fin.append] using parity_blockEmbed t z x j
  rw [hpar]
  simp [andreevTableIndex, Fin.append]

/-- Restricting along `blockEmbed t z` cannot increase the Fourier/total degree. -/
private theorem totalDegree_comp_blockEmbed_le {b m : ℕ} (g : BooleanFunction (b * m))
    (t : Fin b → Fin m) (z : BitString (b * m)) :
    totalDegree (fun x : BitString b => bitVal ℝ (g (blockEmbed t z x))) ≤
      totalDegree (fun y : BitString (b * m) => bitVal ℝ (g ((blockFreeSet t).piecewise y z))) := by
  set d := totalDegree (fun y : BitString (b * m) => bitVal ℝ (g ((blockFreeSet t).piecewise y z)))
  rw [totalDegree_le_iff_mem_lowDegree]
  let φ : BitString b → BitString (b * m) := fun x u =>
    x (finProdFinEquiv.symm u).1 ^^ blockRestParity t z (finProdFinEquiv.symm u).1
  have hgen : ∀ F : BitString (b * m) → ℝ, F ∈ lowDegree ℝ (Fin (b * m)) d →
      (fun x : BitString b => F (φ x)) ∈ lowDegree ℝ (Fin b) d := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨S, hS, rfl⟩ := h
      have hfactor (u : Fin (b * m)) (_ : u ∈ S) :
          (fun x : BitString b => bitVal ℝ (φ x u)) ∈ lowDegree ℝ (Fin b) 1 := by
        dsimp only [φ]
        cases blockRestParity t z (finProdFinEquiv.symm u).1
        · simpa using bitVal_mem_lowDegree (R := ℝ) (finProdFinEquiv.symm u).1
        · have heq : (fun x : BitString b => bitVal ℝ (x (finProdFinEquiv.symm u).1 ^^ true)) =
              fun x => 1 - bitVal ℝ (x (finProdFinEquiv.symm u).1) := by
            funext x
            cases x (finProdFinEquiv.symm u).1 <;> simp [bitVal]
          rw [heq]
          exact one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) (finProdFinEquiv.symm u).1)
      have hmemS := prod_mem_lowDegree (R := ℝ) (a := 1) S hfactor
      rw [mul_one] at hmemS
      have hfun_eq : (fun x : BitString b => monomial ℝ S (φ x)) =
          ∏ u ∈ S, fun x => bitVal ℝ (φ x u) := by
        funext x
        change ∏ u ∈ S, bitVal ℝ (φ x u) = _
        rw [Finset.prod_apply]
      rw [hfun_eq]
      exact lowDegree_mono hS hmemS
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hf hg => exact Submodule.add_mem _ hf hg
    | smul c _ _ hf => exact Submodule.smul_mem _ c hf
  exact hgen _ (mem_lowDegree_totalDegree _)

private theorem card_filter_subset_blockFreeSet_le {b m : ℕ} (A : Finset (Fin (b * m)))
    (hvalid : ∀ u ∈ A, ∀ v ∈ A,
      (finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1 → u = v) :
    #(univ.filter fun t : Fin b → Fin m => A ⊆ blockFreeSet t) ≤ m ^ (b - #A) := by
  let blocks : Finset (Fin b) := A.image fun u => (finProdFinEquiv.symm u).1
  have hblocks_card : #blocks = #A :=
    card_image_of_injOn fun u hu v hv heq => hvalid u hu v hv heq
  have hex_val (j : Fin b) (hj : j ∈ blocks) : ∃ r : Fin m, finProdFinEquiv (j, r) ∈ A := by
    obtain ⟨u, huA, rfl⟩ := mem_image.1 hj
    exact ⟨(finProdFinEquiv.symm u).2, by rwa [Prod.mk.eta, Equiv.apply_symm_apply]⟩
  let allowed : Fin b → Finset (Fin m) := fun j =>
    if h : j ∈ blocks then {(hex_val j h).choose} else univ
  have hsub : (univ.filter fun t : Fin b → Fin m => A ⊆ blockFreeSet t) ⊆
      Fintype.piFinset allowed := by
    intro t ht
    rw [mem_filter] at ht
    rw [Fintype.mem_piFinset]
    intro j
    dsimp only [allowed]
    split_ifs with hj
    · rw [mem_singleton]
      have hmem := ht.2 (hex_val j hj).choose_spec
      rw [mem_blockFreeSet_iff] at hmem
      simpa using hmem.symm
    · exact mem_univ _
  calc #(univ.filter fun t : Fin b → Fin m => A ⊆ blockFreeSet t)
      ≤ #(Fintype.piFinset allowed) := card_le_card hsub
    _ = ∏ j : Fin b, #(allowed j) := Fintype.card_piFinset allowed
    _ = ∏ j : Fin b, if j ∈ blocks then 1 else m := by
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [allowed]
        split_ifs <;> simp
    _ = ∏ _ ∈ blocksᶜ, m := by
        rw [← Finset.prod_mul_prod_compl blocks]
        have h1 : ∏ j ∈ blocks, (if j ∈ blocks then 1 else m) = 1 :=
          Finset.prod_eq_one fun j hj => by simp [hj]
        have h2 : ∏ j ∈ blocksᶜ, (if j ∈ blocks then 1 else m) = ∏ _ ∈ blocksᶜ, m :=
          Finset.prod_congr rfl fun j hj => by simp [mem_compl.1 hj]
        rw [h1, one_mul, h2]
    _ = m ^ (b - #A) := by
        rw [Finset.prod_const, card_compl, Fintype.card_fin, hblocks_card]

/-- Under the uniform choice of `t : Fin b → Fin m`, any subset `A ⊆ Fin (b * m)` is contained in
`blockFreeSet t` with probability at most `(1 / m) ^ #A`. -/
private theorem expect_indicator_subset_blockFreeSet_le {b m : ℕ} (hm : 1 ≤ m)
    (A : Finset (Fin (b * m))) :
    𝔼 t : Fin b → Fin m, (if A ⊆ blockFreeSet t then (1 : ℝ) else 0) ≤ (1 / (m : ℝ)) ^ #A := by
  have hm_pos : (0 : ℝ) < m := by positivity
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow]
  by_cases hvalid : ∀ u ∈ A, ∀ v ∈ A,
      (finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1 → u = v
  · have hA_le_b : #A ≤ b := by
      have hblocks_card : #(A.image fun u => (finProdFinEquiv.symm u).1) = #A :=
        card_image_of_injOn fun u hu v hv heq => hvalid u hu v hv heq
      rw [← hblocks_card]
      have := card_le_univ (A.image fun u => (finProdFinEquiv.symm u).1)
      rwa [Fintype.card_fin] at this
    have hcard_r : (#(univ.filter fun t : Fin b → Fin m => A ⊆ blockFreeSet t) : ℝ) ≤
        (m : ℝ) ^ (b - #A) := by exact_mod_cast card_filter_subset_blockFreeSet_le A hvalid
    calc (#(univ.filter fun t : Fin b → Fin m => A ⊆ blockFreeSet t) : ℝ) / (m : ℝ) ^ b
        ≤ (m : ℝ) ^ (b - #A) / (m : ℝ) ^ b := div_le_div_of_nonneg_right hcard_r (by positivity)
      _ = (1 / (m : ℝ)) ^ #A := by
          rw [one_div, inv_pow, ← one_div]
          have hpow : (m : ℝ) ^ (b - #A) * (m : ℝ) ^ #A = (m : ℝ) ^ b := by
            rw [← pow_add, Nat.sub_add_cancel hA_le_b]
          rw [div_eq_div_iff (by positivity) (by positivity), one_mul, hpow]
  · push Not at hvalid
    obtain ⟨u, hu, v, hv, hblk, hne⟩ := hvalid
    have hemp : (univ.filter fun t : Fin b → Fin m => A ⊆ blockFreeSet t) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro t ht
      have hsub := (mem_filter.1 ht).2
      have hu' := (mem_blockFreeSet_iff t u).1 (hsub hu)
      have hv' := (mem_blockFreeSet_iff t v).1 (hsub hv)
      have heq_snd : (finProdFinEquiv.symm u).2 = (finProdFinEquiv.symm v).2 := by
        rw [hu', hv', hblk]
      exact hne (finProdFinEquiv.symm.injective (Prod.ext hblk heq_snd))
    rw [hemp, card_empty, Nat.cast_zero, zero_div]
    positivity

private theorem expect_indicator_card_inter_blockFreeSet_ge_le {b m : ℕ} (hm : 1 ≤ m)
    (U : Finset (Fin (b * m))) (d : ℕ) :
    𝔼 t : Fin b → Fin m, (if d ≤ #(U ∩ blockFreeSet t) then (1 : ℝ) else 0) ≤
      ((#U).choose d : ℝ) * (1 / (m : ℝ)) ^ d := by
  have hpt (t : Fin b → Fin m) :
      (if d ≤ #(U ∩ blockFreeSet t) then (1 : ℝ) else 0) ≤
        ∑ A ∈ U.powersetCard d, if A ⊆ blockFreeSet t then (1 : ℝ) else 0 := by
    split_ifs with h
    · obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq h
      have hAmem : A ∈ U.powersetCard d :=
        mem_powersetCard.2 ⟨hAsub.trans inter_subset_left, hAcard⟩
      have hAJ : A ⊆ blockFreeSet t := hAsub.trans inter_subset_right
      have hsingle := Finset.single_le_sum
        (f := fun A' => if A' ⊆ blockFreeSet t then (1 : ℝ) else 0)
        (fun A' _ => by split_ifs <;> norm_num) hAmem
      simpa [hAJ] using hsingle
    · exact Finset.sum_nonneg fun A _ => by split_ifs <;> norm_num
  calc 𝔼 t : Fin b → Fin m, (if d ≤ #(U ∩ blockFreeSet t) then (1 : ℝ) else 0)
      ≤ 𝔼 t : Fin b → Fin m,
          ∑ A ∈ U.powersetCard d, if A ⊆ blockFreeSet t then (1 : ℝ) else 0 :=
        Finset.expect_le_expect fun t _ => hpt t
    _ = ∑ A ∈ U.powersetCard d,
          𝔼 t : Fin b → Fin m, (if A ⊆ blockFreeSet t then (1 : ℝ) else 0) :=
        Finset.expect_sum_comm _ _ _
    _ ≤ ∑ A ∈ U.powersetCard d, (1 / (m : ℝ)) ^ d :=
        Finset.sum_le_sum fun A hA => by
          simpa [(mem_powersetCard.1 hA).2] using expect_indicator_subset_blockFreeSet_le hm A
    _ = ((#U).choose d : ℝ) * (1 / (m : ℝ)) ^ d := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

private theorem expect_blockRestrict_fourierTail_le {b m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (f : BooleanFunction (b * m)) :
    let fr : BitString (b * m) → ℝ := fun y => bitVal ℝ (f y)
    let M : ℕ := 40 * (Nat.sqrt (formulaSize f) + 1)
    𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
        (∑ S : Finset (Fin (b * m)) with d ≤ #S,
          fourierCoeff (fun y => fr ((blockFreeSet t).piecewise y z)) S ^ 2) ≤
      3 * (4 * (M : ℝ) * (1 / (m : ℝ))) ^ d := by
  intro fr M
  have hM1 : 1 ≤ M := by
    have hpos : 0 < M := by
      dsimp only [M]
      positivity
    omega
  have hinner (t : Fin b → Fin m) :
      𝔼 z : BitString (b * m),
          (∑ S : Finset (Fin (b * m)) with d ≤ #S,
            fourierCoeff (fun y => fr ((blockFreeSet t).piecewise y z)) S ^ 2) =
        ∑ U : Finset (Fin (b * m)) with d ≤ #(U ∩ blockFreeSet t), fourierCoeff fr U ^ 2 :=
    expect_sum_fourierCoeff_piecewise_sq fr (blockFreeSet t) d
  simp_rw [hinner, Finset.sum_filter]
  rw [Finset.expect_sum_comm]
  have hswap :
      ∑ U : Finset (Fin (b * m)),
          𝔼 t : Fin b → Fin m,
            (if d ≤ #(U ∩ blockFreeSet t) then fourierCoeff fr U ^ 2 else 0) =
        ∑ U : Finset (Fin (b * m)),
          fourierCoeff fr U ^ 2 *
            𝔼 t : Fin b → Fin m, (if d ≤ #(U ∩ blockFreeSet t) then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.mul_expect]
    exact Finset.expect_congr rfl fun t _ => by split_ifs <;> ring
  rw [hswap]
  have h1 :
      ∑ U : Finset (Fin (b * m)),
          fourierCoeff fr U ^ 2 *
            𝔼 t : Fin b → Fin m, (if d ≤ #(U ∩ blockFreeSet t) then (1 : ℝ) else 0) ≤
        ∑ U : Finset (Fin (b * m)),
          fourierCoeff fr U ^ 2 * (((#U).choose d : ℝ) * (1 / (m : ℝ)) ^ d) :=
    Finset.sum_le_sum fun U _ =>
      mul_le_mul_of_nonneg_left
        (expect_indicator_card_inter_blockFreeSet_ge_le hm U d) (sq_nonneg _)
  exact h1.trans (sum_fourierCoeff_sq_mul_choose_le hM1 hd (by positivity) fr
    (sum_fourierCoeff_bitVal_sq_gt_le_formulaSize f))

private theorem expect_blockRestrict_totalDegree_eq_le {b m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (f : BooleanFunction (b * m)) :
    𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
        (if totalDegree (fun y : BitString (b * m) =>
            bitVal ℝ (f ((blockFreeSet t).piecewise y z))) = d then (1 : ℝ) else 0) ≤
      3 * (640 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ) / (m : ℝ)) ^ d := by
  set M : ℕ := 40 * (Nat.sqrt (formulaSize f) + 1)
  have hmarkov :
      (1 / 4 : ℝ) ^ d *
          (𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
            (if totalDegree (fun y : BitString (b * m) =>
                bitVal ℝ (f ((blockFreeSet t).piecewise y z))) = d then (1 : ℝ) else 0)) ≤
        𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
          (∑ S : Finset (Fin (b * m)) with d ≤ #S,
            fourierCoeff (fun y => bitVal ℝ (f ((blockFreeSet t).piecewise y z))) S ^ 2) := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun t _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun z _ => ?_
    split_ifs with hdeg
    · rw [mul_one]
      exact one_div_four_pow_le_sum_fourierCoeff_sq_of_totalDegree_eq
        (fun y => f ((blockFreeSet t).piecewise y z)) hd hdeg
    · rw [mul_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcomb := hmarkov.trans (expect_blockRestrict_fourierTail_le hm hd f)
  have h4mul :
      𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
          (if totalDegree (fun y : BitString (b * m) =>
              bitVal ℝ (f ((blockFreeSet t).piecewise y z))) = d then (1 : ℝ) else 0) ≤
        (4 : ℝ) ^ d * (3 * (4 * (M : ℝ) * (1 / (m : ℝ))) ^ d) := by
    have h4 : (4 : ℝ) ^ d * ((1 / 4 : ℝ) ^ d *
        (𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
          (if totalDegree (fun y : BitString (b * m) =>
              bitVal ℝ (f ((blockFreeSet t).piecewise y z))) = d then (1 : ℝ) else 0))) =
        𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
          (if totalDegree (fun y : BitString (b * m) =>
              bitVal ℝ (f ((blockFreeSet t).piecewise y z))) = d then (1 : ℝ) else 0) := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    rw [← h4]
    exact mul_le_mul_of_nonneg_left hcomb (by positivity)
  refine h4mul.trans_eq ?_
  have hM_cast : (M : ℝ) = 40 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ) := by
    dsimp only [M]
    push_cast
    ring
  rw [hM_cast]
  calc (4 : ℝ) ^ d * (3 * (4 * (40 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ)) * (1 / (m : ℝ))) ^ d)
      = 3 * ((4 : ℝ) ^ d *
          (4 * (40 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ)) * (1 / (m : ℝ))) ^ d) := by ring
    _ = 3 * (4 * (4 * (40 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ)) * (1 / (m : ℝ)))) ^ d := by
        rw [← mul_pow]
    _ = 3 * (640 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ) / (m : ℝ)) ^ d := by
        congr 2
        ring

private theorem expect_pow_eq_sum_degree_probs {b m : ℕ} (β : ℝ)
    (deg : (Fin b → Fin m) → BitString (b * m) → ℕ) (hdeg_le : ∀ t z, deg t z ≤ b * m) :
    𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m), β ^ deg t z =
      ∑ d ∈ range (b * m + 1),
        β ^ d * (𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
          (if deg t z = d then (1 : ℝ) else 0)) := by
  have hpt (t : Fin b → Fin m) (z : BitString (b * m)) :
      β ^ deg t z = ∑ d ∈ range (b * m + 1), β ^ d * (if deg t z = d then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single (deg t z)]
    · simp
    · intro d _ hdne
      simp [Ne.symm hdne]
    · intro hnot
      exact absurd (mem_range.2 (Nat.lt_succ_of_le (hdeg_le t z))) hnot
  simp_rw [hpt]
  have hinner_swap (t : Fin b → Fin m) :
      𝔼 z : BitString (b * m),
          (∑ d ∈ range (b * m + 1), β ^ d * (if deg t z = d then (1 : ℝ) else 0)) =
        ∑ d ∈ range (b * m + 1), β ^ d * 𝔼 z : BitString (b * m),
          (if deg t z = d then (1 : ℝ) else 0) := by
    rw [Finset.expect_sum_comm]
    exact Finset.sum_congr rfl fun d _ => by rw [Finset.mul_expect]
  simp_rw [hinner_swap]
  rw [Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun d _ => by rw [Finset.mul_expect]

/-- **Block-uniform `1`-per-block exponential-degree expectation bound with an arbitrary base**:
for every real base `β ≥ 0` and Boolean function `f : BooleanFunction (b * m)` (`1 ≤ m`) satisfying
`640 * (Nat.sqrt (formulaSize f) + 1) * β / m ≤ 1 / 2`, the expected value of
`β ^ totalDegree (f ↾ (t, z))` over uniform `(t, z)` is at most `4`. -/
theorem expect_blockRestrict_base_pow_totalDegree_le_formulaSize {b m : ℕ} (hm : 1 ≤ m)
    {β : ℝ} (hβ : 0 ≤ β) (f : BooleanFunction (b * m))
    (hsmall : (640 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ) * β) / (m : ℝ) ≤ 1 / 2) :
    𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
        β ^ totalDegree (fun y : BitString (b * m) =>
          bitVal ℝ (f ((blockFreeSet t).piecewise y z))) ≤ 4 := by
  let deg : (Fin b → Fin m) → BitString (b * m) → ℕ := fun t z =>
    totalDegree (fun y : BitString (b * m) => bitVal ℝ (f ((blockFreeSet t).piecewise y z)))
  have hdeg_le (t : Fin b → Fin m) (z : BitString (b * m)) : deg t z ≤ b * m := by
    have := totalDegree_le_card (fun y : BitString (b * m) =>
      bitVal ℝ (f ((blockFreeSet t).piecewise y z)))
    rwa [Fintype.card_fin] at this
  rw [expect_pow_eq_sum_degree_probs β deg hdeg_le, Finset.sum_range_succ']
  have h0 :
      β ^ 0 * (𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
          (if deg t z = 0 then (1 : ℝ) else 0)) ≤ 1 := by
    rw [pow_zero, one_mul]
    refine Finset.expect_le ⟨fun _ => ⟨0, hm⟩, mem_univ _⟩ fun t _ => ?_
    exact Finset.expect_le univ_nonempty fun z _ => by split_ifs <;> norm_num
  have h1 :
      ∑ d ∈ range (b * m), β ^ (d + 1) *
          (𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
            (if deg t z = d + 1 then (1 : ℝ) else 0)) ≤
        ∑ d ∈ range (b * m), 3 * (1 / 2 : ℝ) ^ (d + 1) := by
    refine Finset.sum_le_sum fun d _ => ?_
    have hd1 := expect_blockRestrict_totalDegree_eq_le hm (Nat.succ_pos d) f
    calc β ^ (d + 1) * (𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
              (if deg t z = d + 1 then (1 : ℝ) else 0))
        ≤ β ^ (d + 1) *
            (3 * (640 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left hd1 (pow_nonneg hβ _)
      _ = 3 * ((640 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ) * β) / (m : ℝ)) ^ (d + 1) := by
          have heq : β * (640 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ) / (m : ℝ)) =
              (640 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ) * β) / (m : ℝ) := by ring
          rw [← heq, mul_pow]
          ring
      _ ≤ 3 * (1 / 2 : ℝ) ^ (d + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (div_nonneg (mul_nonneg (by positivity) hβ) (Nat.cast_nonneg _)) hsmall _)
            (by norm_num)
  have hgeom (k : ℕ) : ∑ d ∈ range k, (1 / 2 : ℝ) ^ (d + 1) = 1 - (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  have htail_sum :
      ∑ d ∈ range (b * m), β ^ (d + 1) *
          (𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
            (if deg t z = d + 1 then (1 : ℝ) else 0)) ≤ 3 := by
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (b * m) := by positivity
    calc _ ≤ ∑ d ∈ range (b * m), 3 * (1 / 2 : ℝ) ^ (d + 1) := h1
      _ = 3 * ∑ d ∈ range (b * m), (1 / 2 : ℝ) ^ (d + 1) := (Finset.mul_sum _ _ _).symm
      _ = 3 * (1 - (1 / 2 : ℝ) ^ (b * m)) := by rw [hgeom]
      _ ≤ 3 := by linarith
  linarith

/-- Simultaneous `1`-per-block spectral switching across `K` Boolean functions of formula size at
most `2 * s`: some block restriction `(t, z)` keeps
`∑ i, (b + 1) ^ totalDegree (g i ↾ (t, z)) ≤ 4 * K` whenever
`640 * (Nat.sqrt (2 * s) + 1) * (b + 1) / m ≤ 1 / 2`. -/
theorem exists_blockRestrict_sum_pow_totalDegree_le {K b m s : ℕ} (hm : 1 ≤ m)
    (g : Fin K → BooleanFunction (b * m)) (hg : ∀ i : Fin K, formulaSize (g i) ≤ 2 * s)
    (hsmall : (640 * ((Nat.sqrt (2 * s) + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)) / (m : ℝ) ≤ 1 / 2) :
    ∃ (t : Fin b → Fin m) (z : BitString (b * m)),
      ∑ i : Fin K, (b + 1) ^
        totalDegree (fun y : BitString (b * m) =>
          bitVal ℝ (g i ((blockFreeSet t).piecewise y z))) ≤ 4 * K := by
  have hg_exp (i : Fin K) :
      𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
          ((b + 1 : ℕ) : ℝ) ^
            totalDegree (fun y : BitString (b * m) =>
              bitVal ℝ (g i ((blockFreeSet t).piecewise y z))) ≤ 4 := by
    have hsqrt : Nat.sqrt (formulaSize (g i)) ≤ Nat.sqrt (2 * s) := Nat.sqrt_le_sqrt (hg i)
    refine expect_blockRestrict_base_pow_totalDegree_le_formulaSize hm (Nat.cast_nonneg _)
      (g i) (le_trans ?_ hsmall)
    gcongr
  have hsum_exp :
      𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
          (∑ i : Fin K, ((b + 1 : ℕ) : ℝ) ^
            totalDegree (fun y : BitString (b * m) =>
              bitVal ℝ (g i ((blockFreeSet t).piecewise y z)))) ≤ 4 * (K : ℝ) := by
    have hswap :
        𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
            (∑ i : Fin K, ((b + 1 : ℕ) : ℝ) ^
              totalDegree (fun y : BitString (b * m) =>
                bitVal ℝ (g i ((blockFreeSet t).piecewise y z)))) =
          ∑ i : Fin K,
            𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
              ((b + 1 : ℕ) : ℝ) ^
                totalDegree (fun y : BitString (b * m) =>
                  bitVal ℝ (g i ((blockFreeSet t).piecewise y z))) := by
      calc _ = 𝔼 t : Fin b → Fin m,
            ∑ i : Fin K, 𝔼 z : BitString (b * m),
              ((b + 1 : ℕ) : ℝ) ^
                totalDegree (fun y : BitString (b * m) =>
                  bitVal ℝ (g i ((blockFreeSet t).piecewise y z))) :=
            Finset.expect_congr rfl fun _ _ => Finset.expect_sum_comm _ _ _
        _ = _ := Finset.expect_sum_comm _ _ _
    rw [hswap]
    calc ∑ i : Fin K, 𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
            ((b + 1 : ℕ) : ℝ) ^
              totalDegree (fun y : BitString (b * m) =>
                bitVal ℝ (g i ((blockFreeSet t).piecewise y z)))
        ≤ ∑ _ : Fin K, (4 : ℝ) := Finset.sum_le_sum fun i _ => hg_exp i
      _ = 4 * (K : ℝ) := by
          rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_expect_le
    (⟨fun _ => ⟨0, hm⟩, mem_univ _⟩ : (univ : Finset (Fin b → Fin m)).Nonempty) hsum_exp
  obtain ⟨z, -, hz⟩ := Finset.exists_le_of_expect_le
    (univ_nonempty : (univ : Finset (BitString (b * m))).Nonempty) ht
  refine ⟨t, z, ?_⟩
  have hz' :
      ((∑ i : Fin K, (b + 1) ^ totalDegree (fun y : BitString (b * m) =>
        bitVal ℝ (g i ((blockFreeSet t).piecewise y z))) : ℕ) : ℝ) ≤ ((4 * K : ℕ) : ℝ) := by
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hz
  exact_mod_cast hz'

/-! ### Part 5: One-hole `DMFormula` contexts and read-once macro-tree decomposition -/

/-- A one-hole context over `DMFormula n`. Since every internal gate of `DMFormula` is monotone
(`and` or `or`), every context is monotone in its hole. -/
private inductive DMContext (n : ℕ) : Type where
  | hole : DMContext n
  | andLeft (C : DMContext n) (G : DMFormula n) : DMContext n
  | andRight (F : DMFormula n) (C : DMContext n) : DMContext n
  | orLeft (C : DMContext n) (G : DMFormula n) : DMContext n
  | orRight (F : DMFormula n) (C : DMContext n) : DMContext n

private def DMContext.plug {n : ℕ} : DMContext n → DMFormula n → DMFormula n
  | .hole, H => H
  | .andLeft C G, H => .and (C.plug H) G
  | .andRight F C, H => .and F (C.plug H)
  | .orLeft C G, H => .or (C.plug H) G
  | .orRight F C, H => .or F (C.plug H)

private def DMContext.comp {n : ℕ} : DMContext n → DMContext n → DMContext n
  | .hole, C₂ => C₂
  | .andLeft C₁ G, C₂ => .andLeft (C₁.comp C₂) G
  | .andRight F C₁, C₂ => .andRight F (C₁.comp C₂)
  | .orLeft C₁ G, C₂ => .orLeft (C₁.comp C₂) G
  | .orRight F C₁, C₂ => .orRight F (C₁.comp C₂)

private def DMContext.leafSize {n : ℕ} : DMContext n → ℕ
  | .hole => 0
  | .andLeft C G => C.leafSize + G.leafSize
  | .andRight F C => F.leafSize + C.leafSize
  | .orLeft C G => C.leafSize + G.leafSize
  | .orRight F C => F.leafSize + C.leafSize

private theorem DMContext.plug_comp {n : ℕ} (C₁ C₂ : DMContext n) (H : DMFormula n) :
    (C₁.comp C₂).plug H = C₁.plug (C₂.plug H) := by
  induction C₁ with
  | hole => rfl
  | andLeft C G ih | andRight G C ih | orLeft C G ih | orRight G C ih =>
    simp [DMContext.comp, DMContext.plug, ih]

private theorem DMContext.leafSize_comp {n : ℕ} (C₁ C₂ : DMContext n) :
    (C₁.comp C₂).leafSize = C₁.leafSize + C₂.leafSize := by
  induction C₁ with
  | hole => simp [DMContext.comp, DMContext.leafSize]
  | andLeft C G ih | andRight G C ih | orLeft C G ih | orRight G C ih =>
    simp only [DMContext.comp, DMContext.leafSize, ih]
    omega

private theorem DMContext.leafSize_plug {n : ℕ} (C : DMContext n) (H : DMFormula n) :
    (C.plug H).leafSize = C.leafSize + H.leafSize := by
  induction C with
  | hole => simp [DMContext.plug, DMContext.leafSize]
  | andLeft C G ih | andRight G C ih | orLeft C G ih | orRight G C ih =>
    simp only [DMContext.plug, DMContext.leafSize, DMFormula.leafSize_and, DMFormula.leafSize_or,
      ih]
    omega

private theorem DMContext.eval_plug_congr {n : ℕ} (C : DMContext n) {H₁ H₂ : DMFormula n}
    {x : BitString n} (h : H₁.eval x = H₂.eval x) :
    (C.plug H₁).eval x = (C.plug H₂).eval x := by
  induction C with
  | hole => exact h
  | andLeft C G ih | andRight G C ih | orLeft C G ih | orRight G C ih =>
    simp [DMContext.plug, ih]

private theorem DMContext.eval_plug_mono {n : ℕ} (C : DMContext n) (x : BitString n) :
    (C.plug (.const false)).eval x = true → (C.plug (.const true)).eval x = true := by
  induction C with
  | hole => simp [DMContext.plug]
  | andLeft C G ih =>
    simp only [DMContext.plug, DMFormula.eval_and, Bool.and_eq_true]
    exact fun ⟨h1, h2⟩ => ⟨ih h1, h2⟩
  | andRight F C ih =>
    simp only [DMContext.plug, DMFormula.eval_and, Bool.and_eq_true]
    exact fun ⟨h1, h2⟩ => ⟨h1, ih h2⟩
  | orLeft C G ih =>
    simp only [DMContext.plug, DMFormula.eval_or, Bool.or_eq_true]
    exact fun h => h.imp ih id
  | orRight F C ih =>
    simp only [DMContext.plug, DMFormula.eval_or, Bool.or_eq_true]
    exact fun h => h.imp id ih

private theorem DMContext.eval_plug_eq_or_and {n : ℕ} (C : DMContext n) (H : DMFormula n)
    (x : BitString n) :
    (C.plug H).eval x =
      ((H.eval x && (C.plug (.const true)).eval x) || (C.plug (.const false)).eval x) := by
  cases hH : H.eval x
  · rw [C.eval_plug_congr (H₂ := .const false) hH]
    simp
  · rw [C.eval_plug_congr (H₂ := .const true) hH]
    cases h0 : (C.plug (.const false)).eval x
    · simp
    · simp [C.eval_plug_mono x h0]

private theorem heavy_spine_descend {n k : ℕ} {node heavy : DMFormula n} {C C1 : DMContext n}
    (hC1_le : C1.leafSize ≤ 2 * k) (hbig : 2 * k < C1.leafSize + heavy.leafSize)
    (hplug : C1.plug heavy = C.plug node)
    (ih : ∀ D : DMContext n, D.leafSize ≤ k → 2 * k < D.leafSize + heavy.leafSize →
      (∃ (C' : DMContext n) (a b : DMFormula n) (o : Bool),
        D.plug heavy = C'.plug (if o then .or a b else .and a b) ∧
        C'.leafSize ≤ k ∧ k < a.leafSize ∧ k < b.leafSize) ∨
      (∃ (C' : DMContext n) (v : DMFormula n),
        D.plug heavy = C'.plug v ∧ k < C'.leafSize ∧ C'.leafSize ≤ 2 * k)) :
    (∃ (C' : DMContext n) (a b : DMFormula n) (o : Bool),
      C.plug node = C'.plug (if o then .or a b else .and a b) ∧
      C'.leafSize ≤ k ∧ k < a.leafSize ∧ k < b.leafSize) ∨
    (∃ (C' : DMContext n) (v : DMFormula n),
      C.plug node = C'.plug v ∧ k < C'.leafSize ∧ C'.leafSize ≤ 2 * k) := by
  by_cases hsum : C1.leafSize ≤ k
  · rcases ih C1 hsum hbig with ⟨C', a, b, o, heq, hle, ha, hb⟩ | ⟨C', v, heq, hlo, hhi⟩
    · exact Or.inl ⟨C', a, b, o, hplug.symm.trans heq, hle, ha, hb⟩
    · exact Or.inr ⟨C', v, hplug.symm.trans heq, hlo, hhi⟩
  · exact Or.inr ⟨C1, heavy, hplug.symm, by omega, hC1_le⟩

private theorem heavy_spine_bin_step {n k : ℕ} (isOr : Bool) (u₁ u₂ : DMFormula n)
    (ih₁ : ∀ C : DMContext n, C.leafSize ≤ k → 2 * k < C.leafSize + u₁.leafSize →
      (∃ (C' : DMContext n) (a b : DMFormula n) (o : Bool),
        C.plug u₁ = C'.plug (if o then .or a b else .and a b) ∧
        C'.leafSize ≤ k ∧ k < a.leafSize ∧ k < b.leafSize) ∨
      (∃ (C' : DMContext n) (v : DMFormula n),
        C.plug u₁ = C'.plug v ∧ k < C'.leafSize ∧ C'.leafSize ≤ 2 * k))
    (ih₂ : ∀ C : DMContext n, C.leafSize ≤ k → 2 * k < C.leafSize + u₂.leafSize →
      (∃ (C' : DMContext n) (a b : DMFormula n) (o : Bool),
        C.plug u₂ = C'.plug (if o then .or a b else .and a b) ∧
        C'.leafSize ≤ k ∧ k < a.leafSize ∧ k < b.leafSize) ∨
      (∃ (C' : DMContext n) (v : DMFormula n),
        C.plug u₂ = C'.plug v ∧ k < C'.leafSize ∧ C'.leafSize ≤ 2 * k))
    (C : DMContext n) (hC : C.leafSize ≤ k)
    (hbig : 2 * k < C.leafSize + (u₁.leafSize + u₂.leafSize)) :
    let node := if isOr then DMFormula.or u₁ u₂ else DMFormula.and u₁ u₂
    (∃ (C' : DMContext n) (a b : DMFormula n) (o : Bool),
      C.plug node = C'.plug (if o then .or a b else .and a b) ∧
      C'.leafSize ≤ k ∧ k < a.leafSize ∧ k < b.leafSize) ∨
    (∃ (C' : DMContext n) (v : DMFormula n),
      C.plug node = C'.plug v ∧ k < C'.leafSize ∧ C'.leafSize ≤ 2 * k) := by
  intro node
  by_cases hboth : k < u₁.leafSize ∧ k < u₂.leafSize
  · exact Or.inl ⟨C, u₁, u₂, isOr, rfl, hC, hboth.1, hboth.2⟩
  · by_cases h1 : u₁.leafSize ≤ k
    · exact heavy_spine_descend
        (C1 := C.comp (if isOr then .orRight u₁ .hole else .andRight u₁ .hole))
        (by cases isOr <;> simp [DMContext.leafSize_comp, DMContext.leafSize] <;> omega)
        (by cases isOr <;> simp [DMContext.leafSize_comp, DMContext.leafSize] <;> omega)
        (by cases isOr <;> simp [node, DMContext.plug_comp, DMContext.plug]) ih₂
    · exact heavy_spine_descend
        (C1 := C.comp (if isOr then .orLeft .hole u₂ else .andLeft .hole u₂))
        (by cases isOr <;> simp [DMContext.leafSize_comp, DMContext.leafSize] <;> omega)
        (by cases isOr <;> simp [DMContext.leafSize_comp, DMContext.leafSize] <;> omega)
        (by cases isOr <;> simp [node, DMContext.plug_comp, DMContext.plug]) ih₁

private theorem heavy_spine_split {n k : ℕ} (hk : 1 ≤ k) :
    ∀ (u : DMFormula n) (C : DMContext n),
      C.leafSize ≤ k → 2 * k < C.leafSize + u.leafSize →
      (∃ (C' : DMContext n) (u₁ u₂ : DMFormula n) (isOr : Bool),
        C.plug u = C'.plug (if isOr then .or u₁ u₂ else .and u₁ u₂) ∧
        C'.leafSize ≤ k ∧ k < u₁.leafSize ∧ k < u₂.leafSize) ∨
      (∃ (C' : DMContext n) (v : DMFormula n),
        C.plug u = C'.plug v ∧ k < C'.leafSize ∧ C'.leafSize ≤ 2 * k) := by
  intro u
  induction u with
  | const _ | lit _ _ =>
    intro C hC hbig
    simp only [DMFormula.leafSize_const, DMFormula.leafSize_lit] at hbig
    omega
  | and u₁ u₂ ih₁ ih₂ =>
    intro C hC hbig
    exact heavy_spine_bin_step false u₁ u₂ ih₁ ih₂ C hC hbig
  | or u₁ u₂ ih₁ ih₂ =>
    intro C hC hbig
    exact heavy_spine_bin_step true u₁ u₂ ih₁ ih₂ C hC hbig

private def posFormulaMap {a c : ℕ} (f : Fin a → Fin c) : PosFormula a → PosFormula c
  | .var i => .var (f i)
  | .and L R => .and (posFormulaMap f L) (posFormulaMap f R)
  | .or L R => .or (posFormulaMap f L) (posFormulaMap f R)

private theorem eval_posFormulaMap {a c : ℕ} (f : Fin a → Fin c) (F : PosFormula a)
    (x : BitString c) : (posFormulaMap f F).eval x = F.eval (x ∘ f) := by
  induction F with
  | var i => rfl
  | and L R ihL ihR => simp only [posFormulaMap, PosFormula.eval_and, ihL, ihR]
  | or L R ihL ihR => simp only [posFormulaMap, PosFormula.eval_or, ihL, ihR]

private theorem leafSupport_posFormulaMap {a c : ℕ} (f : Fin a → Fin c) (F : PosFormula a) :
    (posFormulaMap f F).leafSupport = F.leafSupport.image f := by
  induction F with
  | var i => simp only [posFormulaMap, PosFormula.leafSupport_var, image_singleton]
  | and L R ihL ihR =>
    simp only [posFormulaMap, PosFormula.leafSupport_and, ihL, ihR, image_union]
  | or L R ihL ihR =>
    simp only [posFormulaMap, PosFormula.leafSupport_or, ihL, ihR, image_union]

private theorem isReadOnce_posFormulaMap {a c : ℕ} {f : Fin a → Fin c} (hf : Injective f)
    {F : PosFormula a} (hF : F.IsReadOnce) : (posFormulaMap f F).IsReadOnce := by
  rw [PosFormula.isReadOnce_iff_card_leafSupport_eq_leafSize] at hF ⊢
  have hsz (G : PosFormula a) : (posFormulaMap f G).leafSize = G.leafSize := by
    induction G with
    | var i => rfl
    | and L R ihL ihR => simp only [posFormulaMap, PosFormula.leafSize_and, ihL, ihR]
    | or L R ihL ihR => simp only [posFormulaMap, PosFormula.leafSize_or, ihL, ihR]
  rw [leafSupport_posFormulaMap, card_image_of_injective _ hf, hF, hsz F]

private theorem isReadOnce_mux_step {R : ℕ} {Tsub : PosFormula (2 + R)} (hro : Tsub.IsReadOnce)
    (hge2 : ∀ x ∈ Tsub.leafSupport, 2 ≤ x.val) :
    (PosFormula.or (.and Tsub (.var (Fin.castAdd R ⟨1, by omega⟩)))
      (.var (Fin.castAdd R ⟨0, by omega⟩))).IsReadOnce := by
  let idx0 : Fin (2 + R) := Fin.castAdd R ⟨0, by omega⟩
  let idx1 : Fin (2 + R) := Fin.castAdd R ⟨1, by omega⟩
  refine ⟨⟨hro, trivial, ?_⟩, trivial, ?_⟩
  · rw [PosFormula.leafSupport_var, disjoint_singleton_right]
    intro h1
    have := hge2 idx1 h1
    simp only [idx1, Fin.val_castAdd] at this
    omega
  · rw [PosFormula.leafSupport_and, PosFormula.leafSupport_var, PosFormula.leafSupport_var,
      disjoint_singleton_right, mem_union, mem_singleton]
    rintro (h0 | h01)
    · have := hge2 idx0 h0
      simp only [idx0, Fin.val_castAdd] at this
      omega
    · have := congrArg Fin.val h01
      simp only [Fin.val_castAdd] at this
      omega

private theorem macroTree_branch_isReadOnce {K₁ K₂ : ℕ} (isOr : Bool)
    {T₁ : PosFormula K₁} {T₂ : PosFormula K₂} (hro₁ : T₁.IsReadOnce) (hro₂ : T₂.IsReadOnce) :
    let K := 2 + (K₁ + K₂)
    let T1' : PosFormula K := posFormulaMap (fun i => Fin.natAdd 2 (Fin.castAdd K₂ i)) T₁
    let T2' : PosFormula K := posFormulaMap (fun i => Fin.natAdd 2 (Fin.natAdd K₁ i)) T₂
    let Tmid : PosFormula K := if isOr then .or T1' T2' else .and T1' T2'
    (PosFormula.or (.and Tmid (.var (Fin.castAdd (K₁ + K₂) ⟨1, by omega⟩)))
      (.var (Fin.castAdd (K₁ + K₂) ⟨0, by omega⟩))).IsReadOnce := by
  intro K T1' T2' Tmid
  have hsupp1 (x : Fin K) (hx : x ∈ T1'.leafSupport) : 2 ≤ x.val ∧ x.val < 2 + K₁ := by
    rw [leafSupport_posFormulaMap, mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    simp only [Fin.val_natAdd, Fin.val_castAdd]
    omega
  have hsupp2 (x : Fin K) (hx : x ∈ T2'.leafSupport) : 2 + K₁ ≤ x.val := by
    rw [leafSupport_posFormulaMap, mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    simp only [Fin.val_natAdd]
    omega
  have hf₁ : Injective (fun i : Fin K₁ => Fin.natAdd 2 (Fin.castAdd K₂ i)) := fun i j h => by
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  have hf₂ : Injective (fun i : Fin K₂ => Fin.natAdd 2 (Fin.natAdd K₁ i)) := fun i j h => by
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd] at hv
    omega
  have hdisj12 : Disjoint T1'.leafSupport T2'.leafSupport :=
    Finset.disjoint_left.2 fun x hx1 hx2 => by
      have := hsupp1 x hx1
      have := hsupp2 x hx2
      omega
  have hro_mid : Tmid.IsReadOnce := by
    dsimp only [Tmid]
    split_ifs <;>
      exact ⟨isReadOnce_posFormulaMap hf₁ hro₁, isReadOnce_posFormulaMap hf₂ hro₂, hdisj12⟩
  have hsupp_mid (x : Fin K) (hx : x ∈ Tmid.leafSupport) : 2 ≤ x.val := by
    have heq_supp : Tmid.leafSupport = T1'.leafSupport ∪ T2'.leafSupport := by
      dsimp only [Tmid]
      split_ifs <;> rfl
    rw [heq_supp, mem_union] at hx
    rcases hx with hx1 | hx2
    · exact (hsupp1 x hx1).1
    · have := hsupp2 x hx2
      omega
  exact isReadOnce_mux_step hro_mid hsupp_mid

private theorem macroTree_branch_step {n s K₁ K₂ : ℕ} (isOr : Bool) {F u₁ u₂ : DMFormula n}
    {C' : DMContext n} (heq : F = C'.plug (if isOr then .or u₁ u₂ else .and u₁ u₂))
    (hC' : C'.leafSize ≤ s) (hu₁ : s < u₁.leafSize) {T₁ : PosFormula K₁} {T₂ : PosFormula K₂}
    {comp₁ : Fin K₁ → DMFormula n} {comp₂ : Fin K₂ → DMFormula n}
    (hro₁ : T₁.IsReadOnce) (hro₂ : T₂.IsReadOnce)
    (hsz₁ : ∀ i, (comp₁ i).leafSize ≤ 2 * s) (hsz₂ : ∀ i, (comp₂ i).leafSize ≤ 2 * s)
    (hev₁ : ∀ x, T₁.eval (fun i => (comp₁ i).eval x) = u₁.eval x)
    (hev₂ : ∀ x, T₂.eval (fun i => (comp₂ i).eval x) = u₂.eval x)
    (hlen₁ : 2 * s * (K₁ + 2) ≤ 6 * u₁.leafSize) (hlen₂ : 2 * s * (K₂ + 2) ≤ 6 * u₂.leafSize) :
    ∃ (K : ℕ) (T : PosFormula K) (comp : Fin K → DMFormula n),
      T.IsReadOnce ∧ (∀ i, (comp i).leafSize ≤ 2 * s) ∧
      (∀ x, T.eval (fun i => (comp i).eval x) = F.eval x) ∧
      (F.leafSize ≤ s → K ≤ 1) ∧ (s < F.leafSize → 2 * s * (K + 2) ≤ 6 * F.leafSize) := by
  have hFleaf : F.leafSize = C'.leafSize + u₁.leafSize + u₂.leafSize := by
    rw [heq, DMContext.leafSize_plug]
    cases isOr <;> simp <;> omega
  let B0 := C'.plug (.const false)
  let B1 := C'.plug (.const true)
  let K := 2 + (K₁ + K₂)
  let comp : Fin K → DMFormula n :=
    Fin.addCases (fun i : Fin 2 => if i.val = 0 then B0 else B1) (Fin.addCases comp₁ comp₂)
  let T1' : PosFormula K := posFormulaMap (fun i => Fin.natAdd 2 (Fin.castAdd K₂ i)) T₁
  let T2' : PosFormula K := posFormulaMap (fun i => Fin.natAdd 2 (Fin.natAdd K₁ i)) T₂
  let Tmid : PosFormula K := if isOr then .or T1' T2' else .and T1' T2'
  let T : PosFormula K :=
    .or (.and Tmid (.var (Fin.castAdd (K₁ + K₂) ⟨1, by omega⟩)))
      (.var (Fin.castAdd (K₁ + K₂) ⟨0, by omega⟩))
  refine ⟨K, T, comp, macroTree_branch_isReadOnce isOr hro₁ hro₂, ?_, ?_, fun hle => by omega, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [comp, Fin.addCases_left]
      split_ifs <;> simp [B0, B1, DMContext.leafSize_plug] <;> omega
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp only [comp, Fin.addCases_right, Fin.addCases_left]
        exact hsz₁ k
      · simp only [comp, Fin.addCases_right]
        exact hsz₂ k
  · intro x
    rw [heq, C'.eval_plug_eq_or_and]
    have h0 : comp (Fin.castAdd (K₁ + K₂) ⟨0, by omega⟩) = B0 := by
      simp only [comp, Fin.addCases_left]
      rfl
    have h1 : comp (Fin.castAdd (K₁ + K₂) ⟨1, by omega⟩) = B1 := by
      simp only [comp, Fin.addCases_left]
      rfl
    have hevMap {K' : ℕ} (f : Fin K' → Fin K) (T' : PosFormula K') (c' : Fin K' → DMFormula n)
        (u : DMFormula n) (hu : T'.eval (fun i => (c' i).eval x) = u.eval x)
        (hc : ∀ i, comp (f i) = c' i) :
        (posFormulaMap f T').eval (fun i => (comp i).eval x) = u.eval x := by
      rw [eval_posFormulaMap, show (fun i => (comp i).eval x) ∘ f = fun i => (c' i).eval x from
        funext fun i => by simp [hc i], hu]
    have hevT1 : T1'.eval (fun i => (comp i).eval x) = u₁.eval x :=
      hevMap _ T₁ comp₁ u₁ (hev₁ x) fun i => by simp [comp]
    have hevT2 : T2'.eval (fun i => (comp i).eval x) = u₂.eval x :=
      hevMap _ T₂ comp₂ u₂ (hev₂ x) fun i => by simp [comp]
    simp only [T, Tmid, PosFormula.eval_or, PosFormula.eval_and, PosFormula.eval_var, h0, h1]
    cases isOr <;> simp [hevT1, hevT2, B0, B1]
  · intro _
    dsimp only [K]
    nlinarith

private theorem macroTree_context_step {n s Kv : ℕ} {F v : DMFormula n} {C' : DMContext n}
    (heq : F = C'.plug v) (hbig : 2 * s < F.leafSize) (hClo : s < C'.leafSize)
    (hChi : C'.leafSize ≤ 2 * s) {Tv : PosFormula Kv} {compv : Fin Kv → DMFormula n}
    (hrov : Tv.IsReadOnce) (hszv : ∀ i, (compv i).leafSize ≤ 2 * s)
    (hevv : ∀ x, Tv.eval (fun i => (compv i).eval x) = v.eval x)
    (hlenv_le : v.leafSize ≤ s → Kv ≤ 1)
    (hlenv_gt : s < v.leafSize → 2 * s * (Kv + 2) ≤ 6 * v.leafSize) :
    ∃ (K : ℕ) (T : PosFormula K) (comp : Fin K → DMFormula n),
      T.IsReadOnce ∧ (∀ i, (comp i).leafSize ≤ 2 * s) ∧
      (∀ x, T.eval (fun i => (comp i).eval x) = F.eval x) ∧
      (F.leafSize ≤ s → K ≤ 1) ∧ (s < F.leafSize → 2 * s * (K + 2) ≤ 6 * F.leafSize) := by
  have hFleaf : F.leafSize = C'.leafSize + v.leafSize := by rw [heq, DMContext.leafSize_plug]
  let B0 := C'.plug (.const false)
  let B1 := C'.plug (.const true)
  let K := 2 + Kv
  let comp : Fin K → DMFormula n :=
    Fin.addCases (fun i : Fin 2 => if i.val = 0 then B0 else B1) compv
  let Tv' : PosFormula K := posFormulaMap (Fin.natAdd 2) Tv
  let T : PosFormula K :=
    .or (.and Tv' (.var (Fin.castAdd Kv ⟨1, by omega⟩))) (.var (Fin.castAdd Kv ⟨0, by omega⟩))
  have hfv : Injective (Fin.natAdd 2 : Fin Kv → Fin K) := fun i j h => by
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd] at hv
    omega
  have hsuppv (x : Fin K) (hx : x ∈ Tv'.leafSupport) : 2 ≤ x.val := by
    rw [leafSupport_posFormulaMap, mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    simp only [Fin.val_natAdd]
    omega
  refine ⟨K, T, comp, isReadOnce_mux_step (isReadOnce_posFormulaMap hfv hrov) hsuppv, ?_, ?_,
    fun hle => by omega, fun _ => ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [comp, Fin.addCases_left]
      split_ifs <;> simp [B0, B1, DMContext.leafSize_plug] <;> omega
    · simp only [comp, Fin.addCases_right]
      exact hszv j
  · intro x
    rw [heq, C'.eval_plug_eq_or_and]
    have h0 : comp (Fin.castAdd Kv ⟨0, by omega⟩) = B0 := by
      simp only [comp, Fin.addCases_left]
      rfl
    have h1 : comp (Fin.castAdd Kv ⟨1, by omega⟩) = B1 := by
      simp only [comp, Fin.addCases_left]
      rfl
    have hevTv : Tv'.eval (fun i => (comp i).eval x) = v.eval x := by
      rw [eval_posFormulaMap]
      have : (fun i => (comp i).eval x) ∘ Fin.natAdd 2 = fun i => (compv i).eval x :=
        funext fun i => by simp [comp]
      rw [this, hevv x]
    simp only [T, PosFormula.eval_or, PosFormula.eval_and, PosFormula.eval_var, h0, h1, hevTv,
      B0, B1]
  · dsimp only [K]
    by_cases hvgt : s < v.leafSize
    · have := hlenv_gt hvgt
      nlinarith
    · have := hlenv_le (by omega)
      nlinarith

private theorem exists_macroTree_strong {n s : ℕ} (hs : 1 ≤ s) :
    ∀ N : ℕ, ∀ F : DMFormula n, F.leafSize ≤ N →
      ∃ (K : ℕ) (T : PosFormula K) (comp : Fin K → DMFormula n),
        T.IsReadOnce ∧
        (∀ i : Fin K, (comp i).leafSize ≤ 2 * s) ∧
        (∀ x : BitString n, T.eval (fun i => (comp i).eval x) = F.eval x) ∧
        (F.leafSize ≤ s → K ≤ 1) ∧
        (s < F.leafSize → 2 * s * (K + 2) ≤ 6 * F.leafSize) := by
  intro N
  induction N with
  | zero =>
    intro F hF
    refine ⟨1, .var 0, fun _ => F, trivial, fun _ => Nat.le_trans hF (Nat.zero_le _),
      fun _ => PosFormula.eval_var _ _, fun _ => le_rfl, fun hlt => by omega⟩
  | succ N ih =>
    intro F hFN
    by_cases hsmall : F.leafSize ≤ 2 * s
    · refine ⟨1, .var 0, fun _ => F, trivial, fun _ => hsmall, fun _ => PosFormula.eval_var _ _,
        fun _ => le_rfl, fun hlt => by omega⟩
    · have hhole : (DMContext.hole : DMContext n).leafSize = 0 := rfl
      rcases heavy_spine_split hs F .hole (by omega) (by omega) with
        ⟨C', u₁, u₂, isOr, heq, hC', hu₁, hu₂⟩ | ⟨C', v, heq, hClo, hChi⟩
      · change F = _ at heq
        have hFleaf : F.leafSize = C'.leafSize + u₁.leafSize + u₂.leafSize := by
          rw [heq, DMContext.leafSize_plug]
          cases isOr <;> simp <;> omega
        obtain ⟨K₁, T₁, comp₁, hro₁, hsz₁, hev₁, -, hlen₁⟩ := ih u₁ (by omega)
        obtain ⟨K₂, T₂, comp₂, hro₂, hsz₂, hev₂, -, hlen₂⟩ := ih u₂ (by omega)
        exact macroTree_branch_step isOr heq hC' hu₁ hro₁ hro₂ hsz₁ hsz₂ hev₁ hev₂
          (hlen₁ hu₁) (hlen₂ hu₂)
      · change F = _ at heq
        have hFleaf : F.leafSize = C'.leafSize + v.leafSize := by rw [heq, DMContext.leafSize_plug]
        obtain ⟨Kv, Tv, compv, hrov, hszv, hevv, hlenv_le, hlenv_gt⟩ := ih v (by omega)
        exact macroTree_context_step heq (by omega) hClo hChi hrov hszv hevv hlenv_le hlenv_gt

/-- **Read-once macro-tree component decomposition**: every `F : DMFormula n` decomposes into a
read-once binary macro-tree `T : PosFormula K` of `K` components `comp : Fin K → DMFormula n` of
leaf size at most `2 * s` with `s * K ≤ 3 * F.leafSize + s` and
`T.eval (fun i => (comp i).eval x) = F.eval x`. -/
theorem exists_readOnce_macroTree_of_leafSize {n s : ℕ} (hs : 1 ≤ s) (F : DMFormula n) :
    ∃ (K : ℕ) (T : PosFormula K) (comp : Fin K → DMFormula n),
      T.IsReadOnce ∧
      (∀ i : Fin K, (comp i).leafSize ≤ 2 * s) ∧
      (∀ x : BitString n, T.eval (fun i => (comp i).eval x) = F.eval x) ∧
      s * K ≤ 3 * F.leafSize + s := by
  obtain ⟨K, T, comp, hro, hsz, hev, hle, hgt⟩ := exists_macroTree_strong hs F.leafSize F le_rfl
  refine ⟨K, T, comp, hro, hsz, hev, ?_⟩
  by_cases h : s < F.leafSize
  · have := hgt h
    nlinarith
  · have := hle (by omega)
    nlinarith

private def dmCompileAppend {a c : ℕ} (x : BitString a) : DMFormula (a + c) → Formula signature c
  | .const b => Formula.const b
  | .lit i neg =>
      Fin.addCases (fun j => Formula.const (x j != neg))
        (fun u => if neg then (Formula.input u).not else Formula.input u) i
  | .and A B => (dmCompileAppend x A).and (dmCompileAppend x B)
  | .or A B => (dmCompileAppend x A).or (dmCompileAppend x B)

/-- Hard-wiring the first `a` inputs of a `DMFormula (a + c)` to `x : BitString a` yields a
function on `BitString c` of De Morgan `formulaSize` at most `F.leafSize`. -/
private theorem formulaSize_dmFormula_append_le {a c : ℕ} (x : BitString a)
    (F : DMFormula (a + c)) :
    formulaSize (fun y : BitString c => F.eval (Fin.append x y)) ≤ F.leafSize := by
  have hcomp : ∀ G : DMFormula (a + c),
      (dmCompileAppend x G).Computes interpretation (fun y => G.eval (Fin.append x y)) ∧
        (dmCompileAppend x G).leafSize ≤ G.leafSize := by
    intro G
    induction G with
    | const b => exact ⟨fun _ => rfl, le_rfl⟩
    | lit i neg =>
      refine ⟨fun y => ?_, ?_⟩
      · refine Fin.addCases (fun j => ?_) (fun u => ?_) i
        · simp [dmCompileAppend, Fin.append]
        · cases neg <;> simp [dmCompileAppend, Fin.append]
      · refine Fin.addCases (fun j => ?_) (fun u => ?_) i
        · simp [dmCompileAppend]
        · cases neg <;> simp [dmCompileAppend]
    | and A B ihA ihB =>
      exact ⟨fun y => by simp [dmCompileAppend, ihA.1 y, ihB.1 y], by
        simp only [dmCompileAppend, Formula.leafSize_and, DMFormula.leafSize_and]
        omega⟩
    | or A B ihA ihB =>
      exact ⟨fun y => by simp [dmCompileAppend, ihA.1 y, ihB.1 y], by
        simp only [dmCompileAppend, Formula.leafSize_or, DMFormula.leafSize_or]
        omega⟩
  exact (formulaSize_le (hcomp F).1).trans (hcomp F).2

/-! ### Part 6: Hamming-ball Möbius counting and the `Ω(N ^ 3 / log ^ 4 N)` Andreev lower bound -/

private theorem eq_of_agree_on_card_le {b d : ℕ} {g₁ g₂ : BooleanFunction b}
    (h₁ : totalDegree (fun x => bitVal ℝ (g₁ x)) ≤ d)
    (h₂ : totalDegree (fun x => bitVal ℝ (g₂ x)) ≤ d)
    (hagree : ∀ U : Finset (Fin b), #U ≤ d →
      g₁ (fun i => decide (i ∈ U)) = g₂ (fun i => decide (i ∈ U))) :
    g₁ = g₂ := by
  funext x
  have hm₁ : (fun y => bitVal ℝ (g₁ y)) ∈ lowDegree ℝ (Fin b) d :=
    totalDegree_le_iff_mem_lowDegree.1 h₁
  have hm₂ : (fun y => bitVal ℝ (g₂ y)) ∈ lowDegree ℝ (Fin b) d :=
    totalDegree_le_iff_mem_lowDegree.1 h₂
  have hreal : bitVal ℝ (g₁ x) = bitVal ℝ (g₂ x) := by
    rw [lowDegree_reconstruction hm₁ x, lowDegree_reconstruction hm₂ x]
    refine Finset.sum_congr rfl fun E hE => ?_
    have hEd : #E ≤ d := (mem_filter.1 hE).2
    split_ifs
    · refine Finset.sum_congr rfl fun U hU => ?_
      have hUd : #U ≤ d := (card_le_card (mem_powerset.1 hU)).trans hEd
      congr 2
      convert hagree U hUd
    · rfl
  cases hg₁ : g₁ x <;> cases hg₂ : g₂ x <;> simp_all [bitVal]

private theorem add_one_le_two_mul_add_one_pow {b : ℕ} (hb : 1 ≤ b) (d : ℕ) :
    d + 1 ≤ 2 * (b + 1) ^ d := by
  have hb2 : 2 ≤ b + 1 := by omega
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow : 1 ≤ (b + 1) ^ d := Nat.one_le_pow d (b + 1) (by omega)
    calc d + 1 + 1
        ≤ 2 * (b + 1) ^ d + 1 := by omega
      _ ≤ 2 * (b + 1) ^ d + 2 * (b + 1) ^ d := by omega
      _ = 2 * ((b + 1) ^ d * 2) := by ring
      _ ≤ 2 * ((b + 1) ^ d * (b + 1)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hb2)
      _ = 2 * (b + 1) ^ (d + 1) := by rw [pow_succ]

private theorem card_sigma_fin_bool_lt (M : ℕ) :
    Fintype.card (Σ k : Fin (M + 1), Fin k.val → Bool) < 2 ^ (M + 1) := by
  rw [Fintype.card_sigma]
  have heq (k : Fin (M + 1)) : Fintype.card (Fin k.val → Bool) = 2 ^ k.val := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp_rw [heq]
  rw [Fin.sum_univ_eq_sum_range]
  have hgeom (k : ℕ) : ∑ x ∈ range k, 2 ^ x < 2 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  exact hgeom (M + 1)

private theorem replicate_false_cons_true_append_inj {d₁ d₂ : ℕ} {r₁ r₂ : List Bool}
    (h : List.replicate d₁ false ++ true :: r₁ = List.replicate d₂ false ++ true :: r₂) :
    d₁ = d₂ ∧ r₁ = r₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
    cases d₂ with
    | zero => simpa using h
    | succ d₂ =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
      cases h
  | succ d₁ ih =>
    cases d₂ with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
      cases h
    | succ d₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hd, hr⟩ := ih h
      exact ⟨congrArg Nat.succ hd, hr⟩

private theorem fun_getElem_heq {α : Type*} {n₁ n₂ : ℕ} {f₁ : Fin n₁ → α} {f₂ : Fin n₂ → α}
    (hn : n₁ = n₂) (h : HEq f₁ f₂) (j : ℕ) (h₁ : j < n₁) (h₂ : j < n₂) :
    f₁ ⟨j, h₁⟩ = f₂ ⟨j, h₂⟩ := by
  subst hn
  cases eq_of_heq h
  rfl

/-- Prefix-free Hamming-ball encoding of a single `b`-bit Boolean function by its unary degree
followed by its evaluations on all subsets of cardinality at most its degree. -/
private noncomputable def encodeLowDeg {b : ℕ} (g : BooleanFunction b) : List Bool :=
  let d := totalDegree (fun x => bitVal ℝ (g x))
  let ordS : List (Finset (Fin b)) :=
    ((univ : Finset (Finset (Fin b))).filter fun U => #U ≤ d).toList
  List.replicate d false ++ true :: ordS.map fun U => g fun j => decide (j ∈ U)

private theorem encodeLowDeg_length_le {b : ℕ} (hb : 1 ≤ b) (g : BooleanFunction b) :
    (encodeLowDeg g).length ≤ 3 * (b + 1) ^ totalDegree (fun x => bitVal ℝ (g x)) := by
  dsimp only [encodeLowDeg]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_map,
    Finset.length_toList]
  have h1 := add_one_le_two_mul_add_one_pow hb (totalDegree (fun x => bitVal ℝ (g x)))
  have h2 := card_filter_card_le_le_pow (ι := Fin b) (totalDegree (fun x => bitVal ℝ (g x)))
  rw [Fintype.card_fin] at h2
  omega

private theorem encodeLowDeg_prefix_inj {b : ℕ} {g₁ g₂ : BooleanFunction b} {r₁ r₂ : List Bool}
    (heq : encodeLowDeg g₁ ++ r₁ = encodeLowDeg g₂ ++ r₂) : g₁ = g₂ ∧ r₁ = r₂ := by
  dsimp only [encodeLowDeg] at heq
  simp only [List.append_assoc, List.cons_append] at heq
  obtain ⟨hd, hrest⟩ := replicate_false_cons_true_append_inj heq
  rw [hd] at hrest
  set d := totalDegree (fun x => bitVal ℝ (g₂ x))
  let ordS : List (Finset (Fin b)) :=
    ((univ : Finset (Finset (Fin b))).filter fun U => #U ≤ d).toList
  have hlen_eq :
      (ordS.map fun U => g₁ fun j => decide (j ∈ U)).length =
        (ordS.map fun U => g₂ fun j => decide (j ∈ U)).length := by simp
  obtain ⟨hmap, hr⟩ := List.append_inj hrest hlen_eq
  have hagree (U : Finset (Fin b)) (hU : #U ≤ d) :
      g₁ (fun j => decide (j ∈ U)) = g₂ (fun j => decide (j ∈ U)) := by
    have hmem : U ∈ ordS := Finset.mem_toList.2 (mem_filter.2 ⟨mem_univ U, hU⟩)
    obtain ⟨idx, hidx, hUeq⟩ := List.mem_iff_getElem.1 hmem
    dsimp only [ordS] at hidx hUeq
    have hget := congrArg (fun L : List Bool => L[idx]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some,
      Option.some.injEq, hUeq] at hget
    exact hget
  exact ⟨eq_of_agree_on_card_le hd.le le_rfl hagree, hr⟩

private theorem encodeLowDegList_inj {b : ℕ} {L₁ L₂ : List (BooleanFunction b)}
    (hlen : L₁.length = L₂.length) (heq : L₁.flatMap encodeLowDeg = L₂.flatMap encodeLowDeg) :
    L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil => cases L₂ <;> simp_all
  | cons g₁ L₁ ih =>
    cases L₂ with
    | nil => simp at hlen
    | cons g₂ L₂ =>
      simp only [List.flatMap_cons] at heq
      obtain ⟨hg, hrest⟩ := encodeLowDeg_prefix_inj heq
      rw [hg, ih (by simpa using hlen) hrest]

private theorem encodeLowDegList_length_le {b : ℕ} (hb : 1 ≤ b) (L : List (BooleanFunction b)) :
    (L.flatMap encodeLowDeg).length ≤
      (L.map fun g => 3 * (b + 1) ^ totalDegree (fun x => bitVal ℝ (g x))).sum := by
  induction L with
  | nil => simp
  | cons g L ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    have := encodeLowDeg_length_le hb g
    omega

open Classical in
/-- **Macro-tree pool counting bound**: for a fixed `T : PosFormula K` and `1 ≤ b`, fewer than
`2 ^ (3 * R + 1)` Boolean functions `f : BooleanFunction b` can be written as
`T.eval (fun i => g_i x)` with `∑ i : Fin K, (b + 1) ^ totalDegree (bitVal ℝ ∘ g_i) ≤ R`. -/
theorem card_filter_macroTree_degree_le_lt {b K R : ℕ} (hb : 1 ≤ b) (T : PosFormula K) :
    #{f : BooleanFunction b | ∃ g : Fin K → BooleanFunction b,
        (∀ x : BitString b, T.eval (fun i => g i x) = f x) ∧
        ∑ i : Fin K, (b + 1) ^ totalDegree (fun x => bitVal ℝ (g i x)) ≤ R} < 2 ^ (3 * R + 1) := by
  set P : Finset (BooleanFunction b) := {f : BooleanFunction b | ∃ g : Fin K → BooleanFunction b,
      (∀ x : BitString b, T.eval (fun i => g i x) = f x) ∧
      ∑ i : Fin K, (b + 1) ^ totalDegree (fun x => bitVal ℝ (g i x)) ≤ R}
  have hP : ∀ f ∈ P, ∃ g : Fin K → BooleanFunction b,
      (∀ x : BitString b, T.eval (fun i => g i x) = f x) ∧
      ∑ i : Fin K, (b + 1) ^ totalDegree (fun x => bitVal ℝ (g i x)) ≤ R :=
    fun f hf => (mem_filter.1 hf).2
  choose! g hg_eval hg_deg using hP
  let codeOf (h : BooleanFunction b) : List Bool :=
    ((List.finRange K).map (g h)).flatMap encodeLowDeg
  have hcode_len (h : BooleanFunction b) (hh : h ∈ P) : (codeOf h).length ≤ 3 * R := by
    have h1 := encodeLowDegList_length_le hb ((List.finRange K).map (g h))
    have h2 :
        (((List.finRange K).map (g h)).map
            fun f => 3 * (b + 1) ^ totalDegree (fun x => bitVal ℝ (f x))).sum =
          3 * ∑ i : Fin K, (b + 1) ^ totalDegree (fun x => bitVal ℝ (g h i x)) := by
      rw [List.map_map, ← Fin.sum_univ_def, Finset.mul_sum]
      rfl
    have h3 := hg_deg h hh
    dsimp only [codeOf]
    omega
  let toSigma (h : P) : Σ k : Fin (3 * R + 1), Fin k.val → Bool :=
    ⟨⟨(codeOf h.val).length, Nat.lt_succ_of_le (hcode_len h.val h.property)⟩,
      fun j => (codeOf h.val)[j.val]'j.isLt⟩
  have hinj : Function.Injective toSigma := by
    intro h₁ h₂ heq
    have hlen : (codeOf h₁.val).length = (codeOf h₂.val).length :=
      congrArg (fun p => p.1.val) heq
    have hcode_eq : codeOf h₁.val = codeOf h₂.val :=
      List.ext_getElem hlen fun j hj₁ hj₂ =>
        fun_getElem_heq hlen (Sigma.mk.inj_iff.1 heq).2 j hj₁ hj₂
    have hlist_eq : (List.finRange K).map (g h₁.val) = (List.finRange K).map (g h₂.val) :=
      encodeLowDegList_inj (by simp) hcode_eq
    have hg_eq : g h₁.val = g h₂.val := by
      funext i
      have hget := congrArg (fun L : List (BooleanFunction b) => L[i.val]?) hlist_eq
      have hlt : i.val < (List.finRange K).length := by simp
      simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, List.getElem_finRange,
        Option.map_some, Option.some.injEq] at hget
      exact hget
    refine Subtype.ext (funext fun x => ?_)
    rw [← hg_eval h₁.val h₁.property x, ← hg_eval h₂.val h₂.property x, hg_eq]
  have hcard : Fintype.card P ≤ Fintype.card (Σ k : Fin (3 * R + 1), Fin k.val → Bool) :=
    Fintype.card_le_of_injective toSigma hinj
  rw [Fintype.card_coe] at hcard
  exact lt_of_le_of_lt hcard (card_sigma_fin_bool_lt (3 * R))

private theorem two_pow_le_three_mul_of_macroTree_degree_bound {b K R : ℕ} (hb : 1 ≤ b)
    (T : PosFormula K)
    (hcover : ∀ h : BooleanFunction b,
      ∃ g : Fin K → BooleanFunction b,
        (∀ x : BitString b, T.eval (fun i => g i x) = h x) ∧
        ∑ i : Fin K, (b + 1) ^ totalDegree (fun x => bitVal ℝ (g i x)) ≤ R) :
    2 ^ b ≤ 3 * R := by
  classical
  have hlt := card_filter_macroTree_degree_le_lt (R := R) hb T
  rw [filter_true_of_mem fun h _ => hcover h, card_univ] at hlt
  have hcard_bf : Fintype.card (BooleanFunction b) = 2 ^ (2 ^ b) := by
    change Fintype.card ((Fin b → Bool) → Bool) = 2 ^ (2 ^ b)
    simp
  rw [hcard_bf] at hlt
  have hlt_exp : 2 ^ b < 3 * R + 1 := (Nat.pow_lt_pow_iff_right one_lt_two).1 hlt
  omega

/-- **Finite `(b, m, s)` Tal–Andreev lower bound**: for every `1 ≤ b`, `1 ≤ m`, and `1 ≤ s`
satisfying `640 * (Nat.sqrt (2 * s) + 1) * (b + 1) / m ≤ 1 / 2`,
`s * 2 ^ b ≤ 36 * formulaSize (andreev b m) + 12 * s`. -/
theorem andreev_mul_le_formulaSize {b m s : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m) (hs : 1 ≤ s)
    (hsmall : (640 * ((Nat.sqrt (2 * s) + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)) / (m : ℝ) ≤ 1 / 2) :
    s * 2 ^ b ≤ 36 * formulaSize (andreev b m) + 12 * s := by
  obtain ⟨F₀, hF₀comp, hF₀L⟩ := exists_computes_leafSize_eq (andreev b m)
  let F : DMFormula (2 ^ b + b * m) := DMFormula.ofFormula F₀
  have hFeval (w : BitString (2 ^ b + b * m)) : F.eval w = andreev b m w :=
    (DMFormula.eval_ofFormula F₀ w).trans (hF₀comp w)
  have hFL : F.leafSize ≤ formulaSize (andreev b m) :=
    (DMFormula.leafSize_ofFormula_le F₀).trans_eq hF₀L
  obtain ⟨K, T, comp, -, hcomp_sz, hcomp_ev, hK_bound⟩ :=
    exists_readOnce_macroTree_of_leafSize hs F
  have hcover (h : BooleanFunction b) :
      ∃ g : Fin K → BooleanFunction b,
        (∀ x : BitString b, T.eval (fun i => g i x) = h x) ∧
        ∑ i : Fin K, (b + 1) ^ totalDegree (fun x => bitVal ℝ (g i x)) ≤ 4 * K := by
    let hTbl : BitString (2 ^ b) := (BitString.equivFin b).arrowCongr (Equiv.refl Bool) h
    let G : Fin K → BooleanFunction (b * m) := fun i y => (comp i).eval (Fin.append hTbl y)
    obtain ⟨t, z, hz_nat⟩ := exists_blockRestrict_sum_pow_totalDegree_le hm G
      (fun i => (formulaSize_dmFormula_append_le hTbl (comp i)).trans (hcomp_sz i)) hsmall
    refine ⟨fun i x => G i (blockEmbed t z x), fun x => ?_, ?_⟩
    · change T.eval (fun i => (comp i).eval (Fin.append hTbl (blockEmbed t z x))) = h x
      rw [hcomp_ev, hFeval]
      exact andreev_append_blockEmbed h t z x
    · exact (Finset.sum_le_sum fun i _ =>
        Nat.pow_le_pow_right (by omega) (totalDegree_comp_blockEmbed_le (G i) t z)).trans hz_nat
  have h2b := two_pow_le_three_mul_of_macroTree_degree_bound hb T hcover
  have hmul : s * 2 ^ b ≤ 12 * (s * K) := by
    have : s * 2 ^ b ≤ s * (3 * (4 * K)) := Nat.mul_le_mul_left s h2b
    nlinarith
  nlinarith

private theorem exists_mul_add_one_sq_le_two_pow (A : ℕ) :
    ∃ B : ℕ, ∀ b : ℕ, B ≤ b → A * (b + 1) ^ 2 ≤ 2 ^ b := by
  have hcub (d : ℕ) : (d + 12) ^ 3 ≤ 2 ^ (d + 11) := by
    induction d with
    | zero => decide
    | succ d ih =>
      have hstep : (d + 1 + 12) ^ 3 ≤ 2 * (d + 12) ^ 3 := by
        calc (d + 1 + 12) ^ 3
            = d ^ 3 + 39 * d ^ 2 + 507 * d + 2197 := by ring
          _ ≤ 2 * d ^ 3 + 72 * d ^ 2 + 864 * d + 3456 := by omega
          _ = 2 * (d + 12) ^ 3 := by ring
      calc (d + 1 + 12) ^ 3 ≤ 2 * (d + 12) ^ 3 := hstep
        _ ≤ 2 * 2 ^ (d + 11) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (d + 1 + 11) := by ring
  refine ⟨max 11 A, fun b hb => ?_⟩
  have hb11 : 11 ≤ b := le_trans (le_max_left _ _) hb
  have hbA : A ≤ b + 1 := by
    have := le_trans (le_max_right _ _) hb
    omega
  have h1 : A * (b + 1) ^ 2 ≤ (b + 1) ^ 3 :=
    (Nat.mul_le_mul_right _ hbA).trans_eq (by ring)
  have h2 := hcub (b - 11)
  rw [show b - 11 + 12 = b + 1 by omega, show b - 11 + 11 = b by omega] at h2
  exact h1.trans h2

private theorem two_pow_le_two_mul_mul_two_pow_div {b : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ 2 ^ b / b) :
    2 ^ b ≤ 2 * b * (2 ^ b / b) := by
  have hmod : b * (2 ^ b / b) + 2 ^ b % b = 2 ^ b := Nat.div_add_mod (2 ^ b) b
  have hlt : 2 ^ b % b < b := Nat.mod_lt _ (by omega)
  have hbm : b ≤ b * (2 ^ b / b) := Nat.le_mul_of_pos_right b hm
  have h2 : 2 * b * (2 ^ b / b) = b * (2 ^ b / b) + b * (2 ^ b / b) := by ring
  omega

private theorem andreev_div_combine_bound {b m D q L : ℕ} (hDpos : 1 ≤ D) (hD_le : D ≤ 2560 * b)
    (hq4 : 4 ≤ q) (h2b_le_2bm : 2 ^ b ≤ 2 * b * m) (hq_def : q = m / D)
    (hs2b_le : (q - 1) ^ 2 / 2 * 2 ^ b ≤ 72 * L) :
    2 ^ (3 * b) ≤ 216 * 20480 ^ 2 * b ^ 4 * L := by
  set t : ℕ := q - 1
  set s : ℕ := t ^ 2 / 2
  have ht3 : 3 ≤ t := by omega
  have hm_le_4Dt : m ≤ 4 * D * t := by
    have hmod : D * q + m % D = m := by
      rw [hq_def]
      exact Nat.div_add_mod m D
    have hlt : m % D < D := Nat.mod_lt m hDpos
    have h2 : D * (q + 1) ≤ D * (4 * t) := Nat.mul_le_mul_left D (by omega)
    nlinarith
  have h2b_le_t : 2 ^ b ≤ 20480 * b ^ 2 * t := by
    calc 2 ^ b ≤ 2 * b * m := h2b_le_2bm
      _ ≤ 2 * b * (4 * D * t) := Nat.mul_le_mul_left _ hm_le_4Dt
      _ = 8 * b * D * t := by ring
      _ ≤ 8 * b * (2560 * b) * t := Nat.mul_le_mul_right t (Nat.mul_le_mul_left (8 * b) hD_le)
      _ = 20480 * b ^ 2 * t := by ring
  have ht2_le_3s : t ^ 2 ≤ 3 * s := by
    have hmod : 2 * s + t ^ 2 % 2 = t ^ 2 := Nat.div_add_mod (t ^ 2) 2
    have hlt : t ^ 2 % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hs1 : 1 ≤ s := (Nat.le_div_iff_mul_le (by norm_num)).2 (by nlinarith)
    omega
  have hsq : 2 ^ (2 * b) ≤ 20480 ^ 2 * b ^ 4 * t ^ 2 := by
    calc 2 ^ (2 * b) = (2 ^ b) ^ 2 := by rw [← pow_mul, mul_comm 2 b]
      _ ≤ (20480 * b ^ 2 * t) ^ 2 := Nat.pow_le_pow_left h2b_le_t 2
      _ = 20480 ^ 2 * b ^ 4 * t ^ 2 := by ring
  calc 2 ^ (3 * b) = 2 ^ (2 * b) * 2 ^ b := by
        rw [← pow_add]
        congr 1
        omega
    _ ≤ (20480 ^ 2 * b ^ 4 * t ^ 2) * 2 ^ b := Nat.mul_le_mul_right _ hsq
    _ ≤ (20480 ^ 2 * b ^ 4 * (3 * s)) * 2 ^ b :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht2_le_3s)
    _ = 3 * 20480 ^ 2 * b ^ 4 * (s * 2 ^ b) := by ring
    _ ≤ 3 * 20480 ^ 2 * b ^ 4 * (72 * L) := Nat.mul_le_mul_left _ hs2b_le
    _ = 216 * 20480 ^ 2 * b ^ 4 * L := by ring

private theorem andreev_div_param_step {b : ℕ} (hb5 : 5 ≤ b)
    (hdom : 10240 * (b + 1) ^ 2 ≤ 2 ^ b) :
    2 ^ (3 * b) ≤ 216 * 20480 ^ 2 * b ^ 4 * formulaSize (andreev b (2 ^ b / b)) := by
  set m : ℕ := 2 ^ b / b
  have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
  have h2b_le_2bm : 2 ^ b ≤ 2 * b * m := two_pow_le_two_mul_mul_two_pow_div (by omega) hm1
  set D : ℕ := 1280 * (b + 1)
  have hDpos : 1 ≤ D := by
    dsimp only [D]
    omega
  set q : ℕ := m / D
  have hq4 : 4 ≤ q := by
    have h4D : 4 * D ≤ m := by
      have hstepD : 2 * b * (4 * D) ≤ 10240 * (b + 1) ^ 2 := by
        dsimp only [D]
        nlinarith
      have hmul : 2 * b * (4 * D) ≤ 2 * b * m := hstepD.trans (hdom.trans h2b_le_2bm)
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    exact (Nat.le_div_iff_mul_le hDpos).2 (by linarith)
  set t : ℕ := q - 1
  have ht3 : 3 ≤ t := by omega
  set s : ℕ := t ^ 2 / 2
  have hs1 : 1 ≤ s := (Nat.le_div_iff_mul_le (by norm_num)).2 (by nlinarith)
  have hsqrt_le : Nat.sqrt (2 * s) + 1 ≤ q := by
    have h2s : 2 * s ≤ t * t := by
      have hdiv : 2 * s ≤ t ^ 2 := Nat.mul_div_le (t ^ 2) 2
      rwa [sq] at hdiv
    have hsq : Nat.sqrt (2 * s) ≤ t := (Nat.sqrt_le_sqrt h2s).trans_eq (Nat.sqrt_eq t)
    omega
  have hsmall :
      (640 * ((Nat.sqrt (2 * s) + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)) / (m : ℝ) ≤ 1 / 2 := by
    have hnat : 1280 * (Nat.sqrt (2 * s) + 1) * (b + 1) ≤ m := by
      have h1 : 1280 * (Nat.sqrt (2 * s) + 1) * (b + 1) ≤ D * q := by
        dsimp only [D]
        have hmul := Nat.mul_le_mul_left (1280 * (b + 1)) hsqrt_le
        linarith
      exact h1.trans (Nat.mul_div_le m D)
    have hreal : 1280 * ((Nat.sqrt (2 * s) + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hnat
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < m)]
    linarith
  have hstep := andreev_mul_le_formulaSize (by omega) hm1 hs1 hsmall
  have h2b_ge24 : 24 ≤ 2 ^ b := (show 24 ≤ 2 ^ 5 by decide).trans
    (Nat.pow_le_pow_right (by norm_num) hb5)
  have hs2b_le : s * 2 ^ b ≤ 72 * formulaSize (andreev b m) := by
    have h12 : 24 * s ≤ s * 2 ^ b := by nlinarith
    omega
  have hD_le : D ≤ 2560 * b := by
    dsimp only [D]
    nlinarith
  exact andreev_div_combine_bound hDpos hD_le hq4 h2b_le_2bm rfl hs2b_le

private theorem mul_pow_three_div_log_pow_four_le_of_mul_two_pow_le {b : ℕ} (hb : 1 ≤ b) {c x : ℝ}
    (hc : 0 ≤ c) (h : c * (2 : ℝ) ^ (3 * b) / (b : ℝ) ^ 4 ≤ x) :
    c * Real.log 2 ^ 4 / 8 * ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ 3 /
        Real.log ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ 4 ≤ x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set N : ℕ := 2 ^ b + b * (2 ^ b / b)
  have h2b_le_N : (2 : ℝ) ^ b ≤ (N : ℝ) := by exact_mod_cast Nat.le_add_right (2 ^ b) _
  have hN_le_2 : (N : ℝ) ≤ 2 * (2 : ℝ) ^ b := by
    have hbm : b * (2 ^ b / b) ≤ 2 ^ b := Nat.mul_div_le (2 ^ b) b
    have hnat : N ≤ 2 * 2 ^ b := by
      dsimp only [N]
      omega
    exact_mod_cast hnat
  have hN3_le : (N : ℝ) ^ 3 ≤ 8 * (2 : ℝ) ^ (3 * b) := by
    calc (N : ℝ) ^ 3 ≤ (2 * (2 : ℝ) ^ b) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le_2 3
      _ = 8 * ((2 : ℝ) ^ b) ^ 3 := by ring
      _ = 8 * (2 : ℝ) ^ (3 * b) := by rw [← pow_mul, mul_comm b 3]
  have hlogN_ge : (b : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ b) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) h2b_le_N
    rwa [Real.log_pow] at h1
  have hlogN4_ge : (b : ℝ) ^ 4 * Real.log 2 ^ 4 ≤ Real.log (N : ℝ) ^ 4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hlogN_ge 4
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  calc c * Real.log 2 ^ 4 / 8 * (N : ℝ) ^ 3 / Real.log (N : ℝ) ^ 4
      ≤ c * Real.log 2 ^ 4 / 8 * (8 * (2 : ℝ) ^ (3 * b)) / Real.log (N : ℝ) ^ 4 := by gcongr
    _ ≤ c * Real.log 2 ^ 4 / 8 * (8 * (2 : ℝ) ^ (3 * b)) / ((b : ℝ) ^ 4 * Real.log 2 ^ 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlogN4_ge
    _ = c * (2 : ℝ) ^ (3 * b) / (b : ℝ) ^ 4 := by field_simp
    _ ≤ x := h

/-- **Unconditional `Ω(N ^ 3 / log ^ 4 N)` De Morgan formula lower bound for Andreev's function**
via Tal's spectral switching lemma and Hamming-ball Möbius counting ([Tal2014], [Andreev1987];
note that [Tal2014] sharpens the polylogarithmic factor to `Ω(N ^ 3 / (log ^ 2 N * log log N))`
via full `p ^ 2` formula shrinkage): there exist `c > 0` and `B` such that for all `b ≥ B`,
writing `N = 2 ^ b + b * (2 ^ b / b)` for the input length of `andreev b (2 ^ b / b)`,
`c * N ^ 3 / (Real.log N) ^ 4 ≤ formulaSize (andreev b (2 ^ b / b))`. -/
theorem formulaSize_andreev_div_ge_pow_three_div_log_pow_four :
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
      c * ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ 3 /
          Real.log ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ 4 ≤
        (formulaSize (andreev b (2 ^ b / b)) : ℝ) := by
  obtain ⟨B₁, hB₁⟩ := exists_mul_add_one_sq_le_two_pow 10240
  let c₁ : ℝ := 1 / (216 * (20480 : ℝ) ^ 2)
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨c₁ * Real.log 2 ^ 4 / 8, by positivity, max 5 B₁, fun b hb => ?_⟩
  have hb5 : 5 ≤ b := le_trans (le_max_left _ _) hb
  have hnat := andreev_div_param_step hb5 (hB₁ b (le_trans (le_max_right _ _) hb))
  have hreal :
      (2 : ℝ) ^ (3 * b) ≤
        216 * (20480 : ℝ) ^ 2 * (b : ℝ) ^ 4 * (formulaSize (andreev b (2 ^ b / b)) : ℝ) := by
    exact_mod_cast hnat
  have h2b : c₁ * (2 : ℝ) ^ (3 * b) / (b : ℝ) ^ 4 ≤ (formulaSize (andreev b (2 ^ b / b)) : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (b : ℝ) ^ 4)]
    calc c₁ * (2 : ℝ) ^ (3 * b)
        ≤ c₁ * (216 * (20480 : ℝ) ^ 2 * (b : ℝ) ^ 4 *
            (formulaSize (andreev b (2 ^ b / b)) : ℝ)) :=
          mul_le_mul_of_nonneg_left hreal hc₁.le
      _ = (formulaSize (andreev b (2 ^ b / b)) : ℝ) * (b : ℝ) ^ 4 := by
          dsimp only [c₁]
          field_simp
  exact mul_pow_three_div_log_pow_four_le_of_mul_two_pow_le (by omega) hc₁.le h2b

end Cslib.Circuits.Boolean
