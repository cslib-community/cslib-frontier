/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Bimatrix.PPADHardness.WellSupported
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bimatrix game padding and exponent amplification (CDT Lemma 5.8)

This module formalizes Lemma 5.8 and Appendix C of Chen, Deng, and Teng [ChenDengTeng2009]
(pp. 21 and 51): for any `0 < den₁`, `0 < num₂`, and `num₁ den₂ : ℕ`, the inverse-polynomial
approximate bimatrix Nash problem `PolyBimatrixNash num₁ den₁` (encoding
`n ^ (-(num₁ / den₁))`-approximate rational Nash via `(n : ℚ) ^ num₁ * (max 0 r) ^ den₁ ≤ 1`)
reduces in native multi-tape Turing-machine polynomial time to `PolyBimatrixNash num₂ den₂`
(`PolyBimatrixNash_searchReducible_of_pos`). For `den₂ > 0`, `IsRationalPolyApproxNash num₂ den₂`
encodes `n ^ (-(num₂ / den₂))`-approximate rational Nash equilibria, whereas for `den₂ = 0` it
branches to `r ≤ 0`, i.e., exact rational Nash equilibrium on positively normalized square games
(not `n ^ (-(num₂ / 0))`).

## Construction (corrected CDT Appendix C)

Given an `n × n` positively normalized game `G = (A, B)`:

1. **Column/row normalization (`normalizeMaxToOne`):** set
   `A'_{i,j} = A_{i,j} + (1 - max_k A_{k,j})` and `B'_{i,j} = B_{i,j} + (1 - max_k B_{i,k})`
   (correcting Appendix C's typographical `max_k a_{i,k}` in the formula for `B'`). Because each
   column of `A` shifts by a column-only constant and each row of `B` shifts by a row-only
   constant, every strategy pair has the exact same row and column regrets in `G'` as in `G`,
   while every column of `A'` and every row of `B'` achieves maximum `1` in `[0, 1]`.
2. **Block padding (`padBimatrix k`):** form the `n'' × n''` (`n'' = (max n 2) ^ k`) `2 × 2`
   block game `G'' = ([[A', 1], [0, 0]], [[B', 0], [1, 0]])`. Any `ε`-approximate Nash equilibrium
   `(x'', y'')` of `G''` with `n * ε ≤ 1 / 2` places mass `1 - a, 1 - b ≤ n * ε ≤ 1 / 2` outside
   the top-left `n × n` block, so the normalized restrictions
   `(x''_{[0..n-1]} / a, y''_{[0..n-1]} / b)` form a `(2 * ε)`-approximate Nash equilibrium of `G`
   (`padBimatrix_restrict_isApproxNash`).
3. **Simplex grid rounding (`roundSimplex`):** rounding coordinates `1, ..., n - 1` down to
   multiples of `1 / D` (`D = 8 * (max n 2) ^ (C + 1)`) and folding the residual mass onto
   coordinate `0` preserves exact simplex sum `1`, shifts regrets by at most `3 * n / D`, and
   keeps the encoded witness bit-length `O(n log n)` inside `witnessPoly`.

## Main definitions

* `Cslib.GameTheory.BimatrixCode.normalizeMaxToOne`: column-max (`A`) and row-max (`B`) shift to
  maximum `1` per column/row.
* `Cslib.GameTheory.BimatrixCode.padBimatrix`: `2 × 2` block-padded `(max n 2) ^ k`-size game.
* `Cslib.GameTheory.BimatrixCode.roundSimplex`: denominator-`D` simplex rounding with residual
  folded onto coordinate `0`.
* `Cslib.GameTheory.BimatrixCode.extractPadded`: polynomial-time normalized-restriction and
  simplex-rounding witness extractor.

## Main results

* `Cslib.GameTheory.BimatrixCode.normalizeMaxToOne_isPosNormalized`,
  `Cslib.GameTheory.BimatrixCode.normalizeMaxToOne_isApproxNash_iff`: normalization stays in
  `[0, 1]` and preserves `IsApproxNash` identically.
* `Cslib.GameTheory.BimatrixCode.padBimatrix_isPosNormalized`,
  `Cslib.GameTheory.BimatrixCode.padBimatrix_restrict_isApproxNash`: padded games stay positively
  normalized and their `ε`-approximate Nash equilibria restrict to `(2 * ε)`-approximate Nash
  equilibria of the original game.
* `Cslib.GameTheory.BimatrixCode.roundSimplex_isMixed`,
  `Cslib.GameTheory.BimatrixCode.abs_dotProduct_roundSimplex_sub_le`,
  `Cslib.GameTheory.BimatrixCode.isApproxNash_roundSimplex`: simplex preservation, `O(log D)` entry
  bit-length, and `n / D` inner-product / `3 * n / D` regret perturbation bounds.
* `Cslib.GameTheory.BimatrixCode.isRationalPolyApproxNash_of_isApproxNash`: real-to-rational
  inverse-polynomial approximate Nash conversion (for `den₁ > 0`).
* `Cslib.GameTheory.BimatrixCode.padBimatrix_polytime`,
  `Cslib.GameTheory.BimatrixCode.extractPadded_polytime`,
  `Cslib.GameTheory.BimatrixCode.extractPadded_isRationalPolyApproxNash`: polynomial-time
  computability and rational approximate-Nash soundness (handling both `den₂ > 0` approximate and
  `den₂ = 0` exact rational Nash inputs).
* `Cslib.GameTheory.BimatrixCode.PolyBimatrixNash_searchReducible_of_pos`: CDT Lemma 5.8
  (`PolyBimatrixNash num₁ den₁ ≤ PolyBimatrixNash num₂ den₂` for every `0 < den₁`, `0 < num₂`,
  and `num₁ den₂ : ℕ`, where `den₂ > 0` encodes `n ^ (-(num₂ / den₂))`-approximate Nash and
  `den₂ = 0` branches to exact rational Nash `r ≤ 0`).

## References

* [X. Chen, X. Deng, and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
  Equilibria*][ChenDengTeng2009], Section 5 (Lemma 5.8, p. 21) and Appendix C (p. 51).
* Reuses in-repo `TFNP`, list/rational helpers, encoding size bounds, and polynomial-time
  arithmetic authored by Anton Kovsharov, Christian Reitwiessner, Edward Lockhart, Erik Demaine,
  Karn Seth, Matthew Doty, OpenAI, and Samuel Schlesinger.
-/

public section

namespace Cslib.GameTheory.BimatrixCode

open Finset Matrix
open Cslib.Complexity Cslib.GameTheory.BimatrixGame
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Column/row max normalization (`normalizeMaxToOne`) -/

private def colMaxA (c : BimatrixCode) (j : ℕ) : ℚ :=
  let col := (List.range c.rows).map fun i => (c.matA.getD i []).getD j 0
  col.foldl max (col.getD 0 0)

private def rowMaxB (c : BimatrixCode) (i : ℕ) : ℚ :=
  let row := c.matB.getD i []
  row.foldl max (row.getD 0 0)

/-- Shift each column `j` of `c.matA` by `1 - colMax_j` and each row `i` of `c.matB` by
`1 - rowMax_i` (CDT Appendix C, correcting `max_k a_{i,k}` to `max_k b_{i,k}`). -/
def normalizeMaxToOne (c : BimatrixCode) : BimatrixCode :=
  let colMaxs := (List.range c.cols).map (colMaxA c)
  let matA' := (List.range c.rows).map fun i =>
    (List.range c.cols).map fun j =>
      (c.matA.getD i []).getD j 0 + (1 - colMaxs.getD j 0)
  let matB' := (List.range c.rows).map fun i =>
    let m := rowMaxB c i
    (List.range c.cols).map fun j =>
      (c.matB.getD i []).getD j 0 + (1 - m)
  ⟨matA', matB'⟩

/-- `normalizeMaxToOne` preserves row count. -/
@[simp, scoped grind =]
theorem rows_normalizeMaxToOne (c : BimatrixCode) : (normalizeMaxToOne c).rows = c.rows := by
  simp [normalizeMaxToOne, rows]

/-- `normalizeMaxToOne` preserves column count. -/
@[simp, scoped grind =]
theorem cols_normalizeMaxToOne (c : BimatrixCode) :
    (normalizeMaxToOne c).cols = c.cols := by
  simp only [normalizeMaxToOne, cols, rows]
  cases c.matA with
  | nil => rfl
  | cons r rs => simp [List.range_succ_eq_map]

private lemma colMaxA_spec {c : BimatrixCode} (hc : c.IsPosNormalized) (j : Fin c.cols) :
    (∀ i : Fin c.rows, c.toMatA i j ≤ colMaxA c j.val) ∧
      colMaxA c j.val ≤ 1 ∧
      ∃ i : Fin c.rows, c.toMatA i j = colMaxA c j.val := by
  obtain ⟨hwf, -, hA, -⟩ := (isPosNormalized_iff c).1 hc
  set col := (List.range c.rows).map fun i => (c.matA.getD i []).getD j.val 0
  have hcol_len : col.length = c.rows := by simp [col]
  have hget (i : Fin c.rows) : col.getD i.val 0 = c.toMatA i j := by
    rw [List.getD_eq_getElem _ _ (by simp [col, i.isLt]), List.getElem_map, List.getElem_range]
    rfl
  have hle_all : ∀ q ∈ col, q ≤ 1 := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
    have hi' : i < c.matA.length := List.mem_range.1 hi
    have hr := List.getD_mem [] hi'
    have hj' : j.val < (c.matA.getD i []).length := by
      rw [hwf.2.2.2.1 _ hr]
      exact j.isLt
    exact (hA _ hr _ (List.getD_mem 0 hj')).2
  refine ⟨fun i => hget i ▸ List.mem_le_foldl_max
      (List.getD_mem 0 (hcol_len.symm ▸ i.isLt)),
    List.foldl_max_le (hle_all _ (List.getD_mem 0 (hcol_len.symm ▸ hwf.1))) hle_all, ?_⟩
  rcases List.mem_cons.1 (List.max_mem (l := col.getD 0 0 :: col) (List.cons_ne_nil _ _)) with
    heq | hm
  · exact ⟨⟨0, hwf.1⟩, (hget ⟨0, hwf.1⟩).symm.trans heq.symm⟩
  · obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.1 hm
    exact ⟨⟨i, hcol_len ▸ hi⟩, (hget ⟨i, hcol_len ▸ hi⟩).symm.trans
      ((List.getD_eq_getElem col 0 hi).trans hci)⟩

private lemma rowMaxB_spec {c : BimatrixCode} (hc : c.IsPosNormalized) (i : Fin c.rows) :
    (∀ j : Fin c.cols, c.toMatB i j ≤ rowMaxB c i.val) ∧
      rowMaxB c i.val ≤ 1 ∧
      ∃ j : Fin c.cols, c.toMatB i j = rowMaxB c i.val := by
  obtain ⟨hwf, -, -, hB⟩ := (isPosNormalized_iff c).1 hc
  set row := c.matB.getD i.val []
  have hiB : i.val < c.matB.length := by
    rw [hwf.2.2.1]
    exact i.isLt
  have hrow_mem : row ∈ c.matB := List.getD_mem [] hiB
  have hrow_len : row.length = c.cols := hwf.2.2.2.2 _ hrow_mem
  have hle_all : ∀ q ∈ row, q ≤ 1 := fun q hq => (hB _ hrow_mem _ hq).2
  refine ⟨fun j => List.mem_le_foldl_max (List.getD_mem 0 (hrow_len.symm ▸ j.isLt)),
    List.foldl_max_le (hle_all _ (List.getD_mem 0 (hrow_len.symm ▸ hwf.2.1))) hle_all, ?_⟩
  rcases List.mem_cons.1 (List.max_mem (l := row.getD 0 0 :: row) (List.cons_ne_nil _ _)) with
    heq | hm
  · exact ⟨⟨0, hwf.2.1⟩, heq.symm⟩
  · obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.1 hm
    exact ⟨⟨j, hrow_len ▸ hj⟩, (List.getD_eq_getElem row 0 hj).trans hcj⟩

private lemma normalizeMaxToOne_entry (c : BimatrixCode) (i : Fin c.rows) (j : Fin c.cols) :
    ((normalizeMaxToOne c).matA.getD i.val []).getD j.val 0 =
        c.toMatA i j + (1 - colMaxA c j.val) ∧
      ((normalizeMaxToOne c).matB.getD i.val []).getD j.val 0 =
        c.toMatB i j + (1 - rowMaxB c i.val) := by
  constructor
  · dsimp only [normalizeMaxToOne]
    rw [List.getD_map_range _ [] i.isLt, List.getD_map_range _ 0 j.isLt,
      List.getD_map_range _ 0 j.isLt]
    rfl
  · dsimp only [normalizeMaxToOne]
    rw [List.getD_map_range _ [] i.isLt, List.getD_map_range _ 0 j.isLt]
    rfl

/-- `normalizeMaxToOne c` preserves positive normalization (`[0, 1]` entries on an `n × n` game). -/
theorem normalizeMaxToOne_isPosNormalized {c : BimatrixCode} (hc : c.IsPosNormalized) :
    (normalizeMaxToOne c).IsPosNormalized := by
  obtain ⟨hwf, hsq, hA, hB⟩ := (isPosNormalized_iff c).1 hc
  have hrows := rows_normalizeMaxToOne c
  have hcols := cols_normalizeMaxToOne c
  rw [isPosNormalized_iff]
  refine ⟨⟨hrows ▸ hwf.1, hcols ▸ hwf.2.1, by simp [normalizeMaxToOne, rows],
    fun r hr => ?_, fun r hr => ?_⟩, hrows.trans (hsq.trans hcols.symm),
    fun r hr q hq => ?_, fun r hr q hq => ?_⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hr
    simp [hcols]
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hr
    simp [hcols]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
    have hi' : i < c.rows := List.mem_range.1 hi
    have hj' : j < c.cols := List.mem_range.1 hj
    have hcm := colMaxA_spec hc ⟨j, hj'⟩
    have hrA := List.getD_mem [] hi'
    have hjA : j < (c.matA.getD i []).length := by
      rw [hwf.2.2.2.1 _ hrA]
      exact hj'
    have hA0 : (0 : ℚ) ≤ (c.matA.getD i []).getD j 0 := (hA _ hrA _ (List.getD_mem 0 hjA)).1
    have hA1 : (c.matA.getD i []).getD j 0 ≤ colMaxA c j := hcm.1 ⟨i, hi'⟩
    rw [List.getD_map_range _ 0 hj']
    exact ⟨by linarith [hcm.2.1], by linarith⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
    have hi' : i < c.rows := List.mem_range.1 hi
    have hj' : j < c.cols := List.mem_range.1 hj
    have hrm := rowMaxB_spec hc ⟨i, hi'⟩
    have hiB : i < c.matB.length := by
      rw [hwf.2.2.1]
      exact hi'
    have hrB := List.getD_mem [] hiB
    have hjB : j < (c.matB.getD i []).length := by
      rw [hwf.2.2.2.2 _ hrB]
      exact hj'
    have hB0 : (0 : ℚ) ≤ (c.matB.getD i []).getD j 0 := (hB _ hrB _ (List.getD_mem 0 hjB)).1
    have hB1 : (c.matB.getD i []).getD j 0 ≤ rowMaxB c i := hrm.1 ⟨j, hj'⟩
    exact ⟨by linarith [hrm.2.1], by linarith⟩

private lemma isApproxBestResponse₁_addColShift {M N : Type*} [Fintype M] [Fintype N]
    {G G' : BimatrixGame M N} {s : N → ℝ} (hA : ∀ i j, G'.A i j = G.A i j + s j)
    {ε : ℝ} {x : M → ℝ} {y : N → ℝ} :
    G'.IsApproxBestResponse₁ ε x y ↔ G.IsApproxBestResponse₁ ε x y := by
  have hmv (i : M) : (G'.A *ᵥ y) i = (G.A *ᵥ y) i + ∑ j : N, s j * y j := by
    simp only [Matrix.mulVec, dotProduct, hA, add_mul, Finset.sum_add_distrib]
  have hpay (hx : IsMixedStrategy x) : G'.payoff₁ x y = G.payoff₁ x y + ∑ j : N, s j * y j := by
    rw [payoff₁_eq_dotProduct, payoff₁_eq_dotProduct]
    simp only [dotProduct, hmv, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hx.sum_eq_one, one_mul]
  rw [isApproxBestResponse₁_iff_pure, isApproxBestResponse₁_iff_pure]
  refine and_congr_right fun hx => forall_congr' fun i => ?_
  rw [hmv i, hpay hx]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

private lemma isApproxNash_reindex {M₁ N₁ M₂ N₂ : Type*}
    [Fintype M₁] [Fintype N₁] [Fintype M₂] [Fintype N₂]
    (eR : M₁ ≃ M₂) (eC : N₁ ≃ N₂) (G : BimatrixGame M₂ N₂)
    {ε : ℝ} {x : M₂ → ℝ} {y : N₂ → ℝ} :
    (⟨fun i j => G.A (eR i) (eC j), fun i j => G.B (eR i) (eC j)⟩ :
      BimatrixGame M₁ N₁).IsApproxNash ε (x ∘ eR) (y ∘ eC) ↔ G.IsApproxNash ε x y := by
  set G0 : BimatrixGame M₁ N₁ := ⟨fun i j => G.A (eR i) (eC j), fun i j => G.B (eR i) (eC j)⟩
  have hmv (i : M₁) : (G0.A *ᵥ (y ∘ eC)) i = (G.A *ᵥ y) (eR i) := by
    simpa only [G0, Matrix.mulVec, dotProduct, Function.comp_apply] using
      Equiv.sum_comp eC fun j => G.A (eR i) j * y j
  have hvm (j : N₁) : ((x ∘ eR) ᵥ* G0.B) j = (x ᵥ* G.B) (eC j) := by
    simpa only [G0, Matrix.vecMul, dotProduct, Function.comp_apply] using
      Equiv.sum_comp eR fun i => x i * G.B i (eC j)
  have hp1 : G0.payoff₁ (x ∘ eR) (y ∘ eC) = G.payoff₁ x y := by
    rw [payoff₁_eq_dotProduct, payoff₁_eq_dotProduct]
    simp only [dotProduct, Function.comp_apply, hmv]
    exact Equiv.sum_comp eR fun i => x i * (G.A *ᵥ y) i
  have hp2 : G0.payoff₂ (x ∘ eR) (y ∘ eC) = G.payoff₂ x y := by
    rw [payoff₂_eq_dotProduct, payoff₂_eq_dotProduct]
    simp only [dotProduct, Function.comp_apply, hvm]
    exact Equiv.sum_comp eC fun j => y j * (x ᵥ* G.B) j
  rw [isApproxNash_iff_pure, isApproxNash_iff_pure, isMixedStrategy_comp_equiv eR,
    isMixedStrategy_comp_equiv eC, hp1, hp2]
  simp_rw [hmv, hvm]
  exact and_congr (and_congr_right fun _ => eR.forall_congr fun _ => Iff.rfl)
    (and_congr_right fun _ => eC.forall_congr fun _ => Iff.rfl)

/-- Column-max and row-max shifts preserve `ε`-approximate Nash equilibria identically. -/
theorem normalizeMaxToOne_isApproxNash_iff (c : BimatrixCode)
    {ε : ℝ} {x : Fin c.rows → ℝ} {y : Fin c.cols → ℝ} :
    (normalizeMaxToOne c).toGame.IsApproxNash ε
        (fun i => x (i.cast (rows_normalizeMaxToOne c)))
        (fun j => y (j.cast (cols_normalizeMaxToOne c))) ↔
      c.toGame.IsApproxNash ε x y := by
  set c' := normalizeMaxToOne c
  let eR : Fin c'.rows ≃ Fin c.rows := finCongr (rows_normalizeMaxToOne c)
  let eC : Fin c'.cols ≃ Fin c.cols := finCongr (cols_normalizeMaxToOne c)
  let G0 : BimatrixGame (Fin c'.rows) (Fin c'.cols) :=
    ⟨fun i j => c.toGame.A (eR i) (eC j), fun i j => c.toGame.B (eR i) (eC j)⟩
  have hshift₁ : c'.toGame.IsApproxBestResponse₁ ε (x ∘ eR) (y ∘ eC) ↔
      G0.IsApproxBestResponse₁ ε (x ∘ eR) (y ∘ eC) :=
    isApproxBestResponse₁_addColShift (s := fun j => 1 - (colMaxA c (eC j).val : ℝ)) fun i j => by
      have h := (normalizeMaxToOne_entry c (eR i) (eC j)).1
      simpa only [G0, toGame, toMatA, Matrix.map_apply, Rat.cast_add, Rat.cast_sub, Rat.cast_one,
        eR, eC, finCongr_apply, Fin.val_cast] using congrArg (Rat.cast (K := ℝ)) h
  have hshift₂ : c'.toGame.IsApproxBestResponse₂ ε (y ∘ eC) (x ∘ eR) ↔
      G0.IsApproxBestResponse₂ ε (y ∘ eC) (x ∘ eR) := by
    have hsw (H : BimatrixGame (Fin c'.rows) (Fin c'.cols)) :
        H.IsApproxBestResponse₂ ε (y ∘ eC) (x ∘ eR) ↔
          H.swap.IsApproxBestResponse₁ ε (y ∘ eC) (x ∘ eR) := by
      simp only [isApproxBestResponse₁_iff_pure, isApproxBestResponse₂_iff_pure, swap_A,
        mulVec_transpose, payoff₁_swap]
    rw [hsw c'.toGame, hsw G0]
    exact isApproxBestResponse₁_addColShift
      (s := fun i => 1 - (rowMaxB c (eR i).val : ℝ)) fun j i => by
      have h := (normalizeMaxToOne_entry c (eR i) (eC j)).2
      rw [swap_A, swap_A, transpose_apply, transpose_apply]
      simpa only [G0, toGame, toMatB, Matrix.map_apply, Rat.cast_add, Rat.cast_sub, Rat.cast_one,
        eR, eC, finCongr_apply, Fin.val_cast] using congrArg (Rat.cast (K := ℝ)) h
  exact (and_congr hshift₁ hshift₂).trans (isApproxNash_reindex eR eC c.toGame)

/-! ### Block padding `padBimatrix k` (CDT Appendix C) -/

/-- `2 × 2` block-padded bimatrix game `G'' = ([[A', 1], [0, 0]], [[B', 0], [1, 0]])` of size
`n'' = (max c.rows 2) ^ k` built from `c' = normalizeMaxToOne c` (CDT Appendix C, p. 51). -/
def padBimatrix (k : ℕ) (c : BimatrixCode) : BimatrixCode :=
  if c.isPosNormalizedB then
    let c' := normalizeMaxToOne c
    let n := c.rows
    let n'' := (max n 2) ^ k
    let matA'' := (List.range n'').map fun i =>
      (List.range n'').map fun j =>
        if i < n then
          if j < n then (c'.matA.getD i []).getD j 0 else 1
        else 0
    let matB'' := (List.range n'').map fun i =>
      (List.range n'').map fun j =>
        if j < n then
          if i < n then (c'.matB.getD i []).getD j 0 else 1
        else 0
    ⟨matA'', matB''⟩
  else ⟨[[0]], [[0]]⟩

/-- On a positively normalized game `c`, `padBimatrix k c` has `(max c.rows 2) ^ k` rows. -/
@[simp, scoped grind =]
theorem rows_padBimatrix {k : ℕ} {c : BimatrixCode} (hc : c.IsPosNormalized) :
    (padBimatrix k c).rows = (max c.rows 2) ^ k := by
  simp [padBimatrix, (isPosNormalized_iff_isPosNormalizedB c).1 hc, rows]

/-- On a positively normalized game `c`, `padBimatrix k c` has `(max c.rows 2) ^ k` columns. -/
@[simp, scoped grind =]
theorem cols_padBimatrix {k : ℕ} {c : BimatrixCode} (hc : c.IsPosNormalized) :
    (padBimatrix k c).cols = (max c.rows 2) ^ k := by
  have hpos : 0 < (max c.rows 2) ^ k := Nat.pow_pos (by omega)
  simp only [padBimatrix, (isPosNormalized_iff_isPosNormalizedB c).1 hc, ite_true, cols]
  cases hn : (max c.rows 2) ^ k with
  | zero => omega
  | succ m => simp [List.range_succ_eq_map]

/-- `padBimatrix k c` is positively normalized for every `k` and `c`. -/
theorem padBimatrix_isPosNormalized (k : ℕ) (c : BimatrixCode) :
    (padBimatrix k c).IsPosNormalized := by
  by_cases hc : c.IsPosNormalized
  · obtain ⟨-, hsq, -, -⟩ := (isPosNormalized_iff c).1 hc
    obtain ⟨hwf', -, hA', hB'⟩ := (isPosNormalized_iff _).1 (normalizeMaxToOne_isPosNormalized hc)
    have hpn := (isPosNormalized_iff_isPosNormalizedB c).1 hc
    have hrows := rows_padBimatrix (k := k) hc
    have hcols := cols_padBimatrix (k := k) hc
    have hpos : 0 < (max c.rows 2) ^ k := Nat.pow_pos (by omega)
    rw [isPosNormalized_iff]
    refine ⟨⟨by omega, by omega, by simp [padBimatrix, hpn, rows],
      fun r hr => ?_, fun r hr => ?_⟩, by omega, fun r hr q hq => ?_, fun r hr q hq => ?_⟩
    · simp only [padBimatrix, hpn, ite_true, List.mem_map] at hr
      obtain ⟨_, -, rfl⟩ := hr
      simp [hcols]
    · simp only [padBimatrix, hpn, ite_true, List.mem_map] at hr
      obtain ⟨_, -, rfl⟩ := hr
      simp [hcols]
    · simp only [padBimatrix, hpn, ite_true, List.mem_map] at hr
      obtain ⟨i, -, rfl⟩ := hr
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hq
      split_ifs with hi hj
      · have hi' : i < (normalizeMaxToOne c).matA.length := by
          rw [← rows, rows_normalizeMaxToOne]
          exact hi
        have hrm := List.getD_mem [] hi'
        have hj' : j < ((normalizeMaxToOne c).matA.getD i []).length := by
          rw [hwf'.2.2.2.1 _ hrm, cols_normalizeMaxToOne c, ← hsq]
          exact hj
        exact hA' _ hrm _ (List.getD_mem 0 hj')
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · simp only [padBimatrix, hpn, ite_true, List.mem_map] at hr
      obtain ⟨i, -, rfl⟩ := hr
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hq
      split_ifs with hj hi
      · have hi' : i < (normalizeMaxToOne c).matB.length := by
          rw [hwf'.2.2.1, rows_normalizeMaxToOne]
          exact hi
        have hrm := List.getD_mem [] hi'
        have hj' : j < ((normalizeMaxToOne c).matB.getD i []).length := by
          rw [hwf'.2.2.2.2 _ hrm, cols_normalizeMaxToOne c, ← hsq]
          exact hj
        exact hB' _ hrm _ (List.getD_mem 0 hj')
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
  · have hf : c.isPosNormalizedB = false :=
      Bool.eq_false_iff.2 fun h => hc ((isPosNormalized_iff_isPosNormalizedB c).2 h)
    simp only [isPosNormalized_iff_isPosNormalizedB, padBimatrix, hf, Bool.false_eq_true, ite_false]
    decide

private def padBlockGame {n m : ℕ} (G : BimatrixGame (Fin n) (Fin n)) :
    BimatrixGame (Fin m) (Fin m) where
  A i j := if hi : i.val < n then if hj : j.val < n then G.A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 1 else 0
  B i j := if hj : j.val < n then if hi : i.val < n then G.B ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 1 else 0

private lemma bimatrixGame_eq {M N : Type*} {G₁ G₂ : BimatrixGame M N}
    (hA : G₁.A = G₂.A) (hB : G₁.B = G₂.B) : G₁ = G₂ := by
  cases G₁
  cases G₂
  simp_all

private lemma padBlockGame_swap {n m : ℕ} (G : BimatrixGame (Fin n) (Fin n)) :
    (padBlockGame (m := m) G).swap = padBlockGame (m := m) G.swap := by
  refine bimatrixGame_eq ?_ ?_
  · ext i j
    rw [swap_A, Matrix.transpose_apply]
    dsimp only [padBlockGame]
    split_ifs <;> simp [swap_A, Matrix.transpose_apply]
  · ext i j
    rw [swap_B, Matrix.transpose_apply]
    dsimp only [padBlockGame]
    split_ifs <;> simp [swap_B, Matrix.transpose_apply]

private lemma padBlock_tail_mass_le {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {G : BimatrixGame (Fin n) (Fin n)} {u v : Fin m → ℝ} {ε : ℝ}
    (hu : IsMixedStrategy u) (hv : IsMixedStrategy v)
    (hAnn : ∀ i j, 0 ≤ G.A i j) (hcol1 : ∀ j : Fin n, ∃ i : Fin n, G.A i j = 1)
    (hbr : ∀ i : Fin m, ((padBlockGame (m := m) G).A *ᵥ v) i ≤
      (padBlockGame (m := m) G).payoff₁ u v + ε) :
    1 - ∑ i : Fin n, u ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩ ≤ (n : ℝ) * ε := by
  let emb : Fin n → Fin m := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩
  have hinj : Function.Injective emb := fun _ _ h =>
    Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have hMnn (i j : Fin m) : 0 ≤ (padBlockGame (m := m) G).A i j := by
    dsimp only [padBlockGame]
    split_ifs
    · exact hAnn _ _
    · exact zero_le_one
    · exact le_rfl
  obtain ⟨iMax, -, hiMax⟩ := Finset.univ.exists_max_image
    (fun i : Fin n => ((padBlockGame (m := m) G).A *ᵥ v) (emb i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set M1 := ((padBlockGame (m := m) G).A *ᵥ v) (emb iMax)
  have hsum_ge : (1 : ℝ) ≤ ∑ i : Fin n, ((padBlockGame (m := m) G).A *ᵥ v) (emb i) := by
    have hswap : ∑ i : Fin n, ((padBlockGame (m := m) G).A *ᵥ v) (emb i) =
        ∑ j : Fin m, (∑ i : Fin n, (padBlockGame (m := m) G).A (emb i) j) * v j := by
      simp_rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hswap, ← hv.sum_eq_one]
    refine Finset.sum_le_sum fun j _ => ?_
    suffices h1 : (1 : ℝ) ≤ ∑ i : Fin n, (padBlockGame (m := m) G).A (emb i) j by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (hv.nonneg j)
    by_cases hj : j.val < n
    · obtain ⟨i₀, hi₀⟩ := hcol1 ⟨j.val, hj⟩
      have hge := Finset.single_le_sum (fun i _ => hMnn (emb i) j) (Finset.mem_univ i₀)
      simpa only [padBlockGame, emb, i₀.isLt, hj, ↓reduceDIte, hi₀] using hge
    · have hge := Finset.single_le_sum (fun i _ => hMnn (emb i) j) (Finset.mem_univ ⟨0, hn⟩)
      simpa only [padBlockGame, emb, hn, hj, ↓reduceDIte] using hge
  have hnM1 : (1 : ℝ) ≤ (n : ℝ) * M1 := by
    have hle : ∑ i : Fin n, ((padBlockGame (m := m) G).A *ᵥ v) (emb i) ≤ ∑ _ : Fin n, M1 :=
      Finset.sum_le_sum fun i _ => hiMax i (Finset.mem_univ i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    linarith
  have hpay_le : (padBlockGame (m := m) G).payoff₁ u v ≤ (∑ i : Fin n, u (emb i)) * M1 := by
    rw [payoff₁_eq_dotProduct, dotProduct]
    have hsplit : ∑ x : Fin m, u x * ((padBlockGame (m := m) G).A *ᵥ v) x =
        ∑ i : Fin n, u (emb i) * ((padBlockGame (m := m) G).A *ᵥ v) (emb i) := by
      rw [← Finset.sum_image (f := fun x => u x * ((padBlockGame (m := m) G).A *ᵥ v) x)
        (fun _ _ _ _ h => hinj h)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      have hge : ¬ x.val < n := fun hlt =>
        hx (Finset.mem_image.2 ⟨⟨x.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [Matrix.mulVec, dotProduct, padBlockGame, hge]
    rw [hsplit, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hiMax i (Finset.mem_univ i)) (hu.nonneg _)
  have ha_le : ∑ i : Fin n, u (emb i) ≤ 1 := by
    rw [← hu.sum_eq_one, ← Finset.sum_image (f := u) (fun _ _ _ _ h => hinj h)]
    exact Finset.sum_le_univ_sum_of_nonneg hu.nonneg
  nlinarith [hbr (emb iMax), sub_nonneg.2 ha_le]

private lemma padBlock_restrict_br1 {n m : ℕ} (hnm : n ≤ m)
    {G : BimatrixGame (Fin n) (Fin n)} {u v : Fin m → ℝ} {ε : ℝ}
    (hu : IsMixedStrategy u) (hv : IsMixedStrategy v) (hAnn : ∀ i j, 0 ≤ G.A i j)
    (hbr : ∀ i : Fin m, ((padBlockGame (m := m) G).A *ᵥ v) i ≤
      (padBlockGame (m := m) G).payoff₁ u v + ε)
    {a b : ℝ} (ha_eq : a = ∑ i : Fin n, u ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩)
    (hb_eq : b = ∑ j : Fin n, v ⟨j.val, lt_of_lt_of_le j.isLt hnm⟩)
    (ha : 0 < a) (hb : 0 < b) :
    G.IsApproxBestResponse₁ (ε / b)
      (fun i => u ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩ / a)
      (fun j => v ⟨j.val, lt_of_lt_of_le j.isLt hnm⟩ / b) := by
  let emb : Fin n → Fin m := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩
  have hinj : Function.Injective emb := fun _ _ h =>
    Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have hle1 {w : Fin m → ℝ} (hw : IsMixedStrategy w) : ∑ i : Fin n, w (emb i) ≤ 1 := by
    rw [← hw.sum_eq_one, ← Finset.sum_image (f := w) (fun _ _ _ _ h => hinj h)]
    exact Finset.sum_le_univ_sum_of_nonneg hw.nonneg
  have ha_le : a ≤ 1 := ha_eq ▸ hle1 hu
  have hb_le : b ≤ 1 := hb_eq ▸ hle1 hv
  have hrow (r : Fin n) : ((padBlockGame (m := m) G).A *ᵥ v) (emb r) =
      b * (G.A *ᵥ fun s => v (emb s) / b) r + (1 - b) := by
    change ∑ j : Fin m, (padBlockGame (m := m) G).A (emb r) j * v j = _
    rw [← Finset.sum_add_sum_compl (Finset.univ.image emb)]
    congr 1
    · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, padBlockGame, emb, r.isLt, ↓reduceDIte]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [s.isLt, ↓reduceDIte]
      field_simp [hb.ne']
    · have h1 : ∑ j ∈ (Finset.univ.image emb)ᶜ, (padBlockGame (m := m) G).A (emb r) j * v j =
          ∑ j ∈ (Finset.univ.image emb)ᶜ, v j := Finset.sum_congr rfl fun j hj => by
        have hge : ¬ j.val < n := fun hlt =>
          (Finset.mem_compl.1 hj) (Finset.mem_image.2 ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩)
        simp [padBlockGame, emb, r.isLt, hge]
      have htot := Finset.sum_add_sum_compl (Finset.univ.image emb) v
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h), hv.sum_eq_one, ← hb_eq] at htot
      linarith
  have hpay : (padBlockGame (m := m) G).payoff₁ u v =
      a * b * G.payoff₁ (fun r => u (emb r) / a) (fun s => v (emb s) / b) + a * (1 - b) := by
    rw [payoff₁_eq_dotProduct, dotProduct]
    have hsub : ∑ x : Fin m, u x * ((padBlockGame (m := m) G).A *ᵥ v) x =
        ∑ x ∈ Finset.univ.image emb, u x * ((padBlockGame (m := m) G).A *ᵥ v) x :=
      (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
        have hge : ¬ x.val < n := fun hlt =>
          hx (Finset.mem_image.2 ⟨⟨x.val, hlt⟩, Finset.mem_univ _, rfl⟩)
        simp [Matrix.mulVec, dotProduct, padBlockGame, hge]).symm
    rw [hsub, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    simp_rw [hrow, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [payoff₁_eq_dotProduct, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by field_simp [ha.ne']
    · rw [← Finset.sum_mul, ← ha_eq]
  have hmix : IsMixedStrategy (fun r => u (emb r) / a) :=
    isMixedStrategy_iff.2 ⟨fun r => div_nonneg (hu.nonneg _) ha.le, by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← ha_eq, mul_inv_cancel₀ ha.ne']⟩
  have hpay_nn : 0 ≤ G.payoff₁ (fun r => u (emb r) / a) (fun s => v (emb s) / b) := by
    rw [payoff₁_eq_dotProduct]
    refine Finset.sum_nonneg fun r _ => mul_nonneg (div_nonneg (hu.nonneg _) ha.le) ?_
    change 0 ≤ ∑ s : Fin n, G.A r s * (v (emb s) / b)
    exact Finset.sum_nonneg fun s _ => mul_nonneg (hAnn r s) (div_nonneg (hv.nonneg _) hb.le)
  refine isApproxBestResponse₁_iff_pure.2 ⟨hmix, fun i => ?_⟩
  have hmain := hbr (emb i)
  rw [hrow i, hpay] at hmain
  have hmul : b * (G.A *ᵥ fun s => v (emb s) / b) i ≤
      b * G.payoff₁ (fun r => u (emb r) / a) (fun s => v (emb s) / b) + ε := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha_le) (sub_nonneg.2 hb_le),
      mul_nonneg (mul_nonneg (sub_nonneg.2 ha_le) hb.le) hpay_nn]
  simpa only [mul_div_cancel_left₀ _ hb.ne', add_div] using (div_le_div_iff_of_pos_right hb).2 hmul

private lemma padBlockGame_restrict_isApproxNash {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {G : BimatrixGame (Fin n) (Fin n)} {u v : Fin m → ℝ} {ε : ℝ}
    (hAnn : ∀ i j, 0 ≤ G.A i j) (hBnn : ∀ i j, 0 ≤ G.B i j)
    (hA1 : ∀ j : Fin n, ∃ i : Fin n, G.A i j = 1)
    (hB1 : ∀ i : Fin n, ∃ j : Fin n, G.B i j = 1)
    (happrox : (padBlockGame (m := m) G).IsApproxNash ε u v) (hε : (n : ℝ) * ε ≤ 1 / 2) :
    let a := ∑ i : Fin n, u ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩
    let b := ∑ j : Fin n, v ⟨j.val, lt_of_lt_of_le j.isLt hnm⟩
    1 / 2 ≤ a ∧ 1 / 2 ≤ b ∧
      G.IsApproxNash (2 * ε)
        (fun i => u ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩ / a)
        (fun j => v ⟨j.val, lt_of_lt_of_le j.isLt hnm⟩ / b) := by
  obtain ⟨⟨hu, hbr1⟩, ⟨hv, hbr2⟩⟩ := isApproxNash_iff_pure.1 happrox
  have hbr2_sw : ∀ j : Fin m, ((padBlockGame (m := m) G.swap).A *ᵥ u) j ≤
      (padBlockGame (m := m) G.swap).payoff₁ v u + ε := fun j => by
    rw [← padBlockGame_swap]
    simpa only [swap_A, mulVec_transpose, payoff₁_swap] using hbr2 j
  have hBnn_sw : ∀ j i, 0 ≤ G.swap.A j i := fun j i => by
    simpa only [swap_A, transpose_apply] using hBnn i j
  have hB1_sw : ∀ i : Fin n, ∃ j : Fin n, G.swap.A j i = 1 := fun i =>
    let ⟨j, hj⟩ := hB1 i
    ⟨j, by simpa only [swap_A, transpose_apply] using hj⟩
  have ha_ge : 1 / 2 ≤ ∑ i : Fin n, u ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩ := by
    linarith [padBlock_tail_mass_le hn hnm hu hv hAnn hA1 hbr1]
  have hb_ge : 1 / 2 ≤ ∑ j : Fin n, v ⟨j.val, lt_of_lt_of_le j.isLt hnm⟩ := by
    linarith [padBlock_tail_mass_le hn hnm hv hu hBnn_sw hB1_sw hbr2_sw]
  have hε0 : 0 ≤ ε := by
    have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hbr1 i) (hu.nonneg i)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hu.sum_eq_one, one_mul] at hle
    rw [← dotProduct, ← payoff₁_eq_dotProduct] at hle
    linarith
  have hr1 := padBlock_restrict_br1 hnm hu hv hAnn hbr1 rfl rfl (by linarith) (by linarith)
  have hr2 := padBlock_restrict_br1 hnm hv hu hBnn_sw hbr2_sw rfl rfl (by linarith) (by linarith)
  have h1 : ε / ∑ j : Fin n, v ⟨j.val, lt_of_lt_of_le j.isLt hnm⟩ ≤ 2 * ε :=
    (div_le_iff₀ (by linarith)).2 (by nlinarith)
  have h2 : ε / ∑ i : Fin n, u ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩ ≤ 2 * ε :=
    (div_le_iff₀ (by linarith)).2 (by nlinarith)
  refine ⟨ha_ge, hb_ge, ⟨hr1.1, fun x' hx' => (hr1.2 x' hx').trans (by linarith)⟩,
    ⟨hr2.1, fun y' hy' => by
      have h := hr2.2 y' hy'
      rw [payoff₁_swap, payoff₁_swap] at h
      linarith⟩⟩

/-- **CDT Appendix C core theorem:** if `(x'', y'')` is an `ε`-approximate Nash equilibrium of the
padded game `padBimatrix k c` (`1 ≤ k`) with `c.rows * ε ≤ 1 / 2`, then the top-left prefix masses
`a, b` satisfy `1 / 2 ≤ a`, `1 / 2 ≤ b`, and the normalized restrictions
`(x''_{[0..n-1]} / a, y''_{[0..n-1]} / b)` form a `(2 * ε)`-approximate Nash equilibrium of
`c.toGame`. -/
theorem padBimatrix_restrict_isApproxNash {k : ℕ} (hk : 1 ≤ k) {c : BimatrixCode}
    (hc : c.IsPosNormalized) {ε : ℝ}
    {x'' : Fin (padBimatrix k c).rows → ℝ} {y'' : Fin (padBimatrix k c).cols → ℝ}
    (happrox : (padBimatrix k c).toGame.IsApproxNash ε x'' y'')
    (hε : (c.rows : ℝ) * ε ≤ 1 / 2) :
    let hnm : c.rows ≤ (padBimatrix k c).rows := by
      rw [rows_padBimatrix hc]
      exact (le_max_left c.rows 2).trans (Nat.le_self_pow (by omega) _)
    let hnc : c.cols ≤ (padBimatrix k c).cols := by
      rw [← ((isPosNormalized_iff c).1 hc).2.1, cols_padBimatrix hc]
      exact (le_max_left c.rows 2).trans (Nat.le_self_pow (by omega) _)
    let a := ∑ i : Fin c.rows, x'' ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩
    let b := ∑ j : Fin c.cols, y'' ⟨j.val, lt_of_lt_of_le j.isLt hnc⟩
    1 / 2 ≤ a ∧ 1 / 2 ≤ b ∧
      c.toGame.IsApproxNash (2 * ε)
        (fun i => x'' ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩ / a)
        (fun j => y'' ⟨j.val, lt_of_lt_of_le j.isLt hnc⟩ / b) := by
  intro hnm hnc
  obtain ⟨hwf, hsq, -, -⟩ := (isPosNormalized_iff c).1 hc
  have hrc : (padBimatrix k c).rows = (padBimatrix k c).cols :=
    ((isPosNormalized_iff _).1 (padBimatrix_isPosNormalized k c)).2.1
  let c' := normalizeMaxToOne c
  have hc' := normalizeMaxToOne_isPosNormalized hc
  let eR' : Fin c.rows ≃ Fin c'.rows := finCongr (rows_normalizeMaxToOne c).symm
  let eC' : Fin c.rows ≃ Fin c'.cols := finCongr (hsq.trans (cols_normalizeMaxToOne c).symm)
  let eP : Fin (padBimatrix k c).rows ≃ Fin (padBimatrix k c).cols := finCongr hrc
  let G' : BimatrixGame (Fin c.rows) (Fin c.rows) :=
    ⟨fun i j => c'.toGame.A (eR' i) (eC' j), fun i j => c'.toGame.B (eR' i) (eC' j)⟩
  have hEq : padBlockGame (m := (padBimatrix k c).rows) G' =
      ⟨fun i j => (padBimatrix k c).toGame.A i (eP j),
       fun i j => (padBimatrix k c).toGame.B i (eP j)⟩ := by
    have hpn := (isPosNormalized_iff_isPosNormalizedB c).1 hc
    have hri (i : Fin (padBimatrix k c).rows) : i.val < (max c.rows 2) ^ k :=
      rows_padBimatrix hc ▸ i.isLt
    refine bimatrixGame_eq (funext₂ fun i j => ?_) (funext₂ fun i j => ?_)
    · change (if _ : i.val < c.rows then if _ : j.val < c.rows then
          ((c'.matA.getD i.val []).getD j.val 0 : ℝ) else 1 else 0) =
        (((padBimatrix k c).matA.getD i.val []).getD j.val 0 : ℝ)
      simp only [padBimatrix, hpn, ite_true]
      rw [List.getD_map_range _ [] (hri i), List.getD_map_range _ 0 (hri j)]
      by_cases h1 : i.val < c.rows <;> by_cases h2 : j.val < c.rows <;> simp [c', h1, h2]
    · change (if _ : j.val < c.rows then if _ : i.val < c.rows then
          ((c'.matB.getD i.val []).getD j.val 0 : ℝ) else 1 else 0) =
        (((padBimatrix k c).matB.getD i.val []).getD j.val 0 : ℝ)
      simp only [padBimatrix, hpn, ite_true]
      rw [List.getD_map_range _ [] (hri i), List.getD_map_range _ 0 (hri j)]
      by_cases h1 : j.val < c.rows <;> by_cases h2 : i.val < c.rows <;> simp [c', h1, h2]
  have happrox' : (padBlockGame (m := (padBimatrix k c).rows) G').IsApproxNash ε x'' (y'' ∘ eP) :=
    hEq ▸ (isApproxNash_reindex (Equiv.refl _) eP (padBimatrix k c).toGame).2 happrox
  have hA1 (j : Fin c.rows) : ∃ i : Fin c.rows, G'.A i j = 1 :=
    let ⟨i, hi⟩ := (colMaxA_spec hc (finCongr hsq j)).2.2
    ⟨i, by
      change (((normalizeMaxToOne c).matA.getD i.val []).getD ((finCongr hsq) j).val 0 : ℝ) = 1
      rw [(normalizeMaxToOne_entry c i (finCongr hsq j)).1, hi]
      norm_num⟩
  have hB1 (i : Fin c.rows) : ∃ j : Fin c.rows, G'.B i j = 1 :=
    let ⟨j, hj⟩ := (rowMaxB_spec hc i).2.2
    ⟨(finCongr hsq).symm j, by
      change (((normalizeMaxToOne c).matB.getD i.val []).getD j.val 0 : ℝ) = 1
      rw [(normalizeMaxToOne_entry c i j).2, hj]
      norm_num⟩
  obtain ⟨ha, hb, hG'⟩ := padBlockGame_restrict_isApproxNash hwf.1 hnm
    (fun i j => (hc'.toGame_A_mem_Icc (eR' i) (eC' j)).1)
    (fun i j => (hc'.toGame_B_mem_Icc (eR' i) (eC' j)).1) hA1 hB1 happrox' hε
  have hb_eq : ∑ j : Fin c.cols, y'' ⟨j.val, lt_of_lt_of_le j.isLt hnc⟩ =
      ∑ j : Fin c.rows, (y'' ∘ eP) ⟨j.val, lt_of_lt_of_le j.isLt hnm⟩ :=
    (Equiv.sum_comp (finCongr hsq) fun j : Fin c.cols =>
      y'' ⟨j.val, lt_of_lt_of_le j.isLt hnc⟩).symm
  refine ⟨ha, hb_eq ▸ hb, (normalizeMaxToOne_isApproxNash_iff c).1
    ((isApproxNash_reindex eR' eC' c'.toGame).1 ?_)⟩
  convert hG' using 1
  · ext i
    simp [eR']
  · ext j
    simp [eC', eP, hb_eq]

/-! ### Simplex grid rounding (`roundSimplex`) and executable extractor (`extractPadded`) -/

/-- Round a nonempty rational probability vector `v` onto the `1 / D` grid: coordinates `1, ...,
n - 1` round down via `⌊D * q⌋ / D`, and the residual probability mass is folded onto coordinate
`0` so the rounded vector stays nonnegative, sums to `1`, and has denominator dividing `D`. -/
def roundSimplex (D : ℕ) (v : List ℚ) : List ℚ :=
  if v.isEmpty then []
  else
    let tailNums : List ℤ := v.tail.map fun q => ⌊(D : ℚ) * q⌋
    let headNum : ℤ := (D : ℤ) - tailNums.sum
    Rat.divInt headNum (D : ℤ) :: tailNums.map fun t => Rat.divInt t (D : ℤ)

private def restrictNormList (n : ℕ) (v : List ℚ) : List ℚ :=
  let pref := (List.range n).map fun i => v.getD i 0
  let s := pref.sum
  if s = 0 then (List.range n).map fun i => if i = 0 then 1 else 0
  else pref.map fun q => q / s

/-- Polynomial-time extractor mapping a witness of `padBimatrix k c` to a dyadic-rounded
normalized-restriction witness of `c` at rounding denominator `D = 8 * (max c.rows 2) ^ (C + 1)`. -/
def extractPadded (C : ℕ) (p : BimatrixCode × List Bool) : List Bool :=
  let c := p.1
  if c.isPosNormalizedB then
    let n := c.rows
    let D := 8 * (max n 2) ^ (C + 1)
    let s'' := strategyPairDecoder.decode p.2
    let x' := roundSimplex D (restrictNormList n s''.x)
    let y' := roundSimplex D (restrictNormList n s''.y)
    encWitness ⟨x', y'⟩
  else []

private lemma roundSimplex_sum_eq_one {D : ℕ} (hD : 0 < D) (v0 : ℚ) (vt : List ℚ) :
    (roundSimplex D (v0 :: vt)).sum = 1 := by
  have hdiv : ∀ l : List ℤ,
      (l.map fun t => Rat.divInt t (D : ℤ)).sum = (l.sum : ℚ) / (D : ℚ) := fun l => by
    induction l with
    | nil => simp
    | cons a ls ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, Rat.divInt_eq_div, Int.cast_add, add_div, Int.cast_natCast]
  simp only [roundSimplex, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.tail_cons]
  rw [List.sum_cons, hdiv, Rat.divInt_eq_div, Int.cast_natCast, ← add_div, Int.cast_sub,
    Int.cast_natCast, sub_add_cancel, div_self (Nat.cast_ne_zero.2 hD.ne')]

private lemma sum_strategyVec {n : ℕ} {x : List ℚ} (hx : x.length = n) :
    ∑ i : Fin n, strategyVec (n := n) x i = (x.sum : ℝ) := by
  subst hx
  have h : (List.ofFn fun i : Fin x.length => x.getD i.val 0) = x :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  simp only [strategyVec_apply, ← Rat.cast_sum, ← List.sum_ofFn, h]

private lemma list_mixed_of_strategyVec {n : ℕ} {x : List ℚ} (hxlen : x.length = n)
    (hm : IsMixedStrategy (strategyVec (n := n) x)) :
    (∀ q ∈ x, 0 ≤ q) ∧ x.sum = 1 := by
  refine ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
    have hnn : (0 : ℝ) ≤ (x.getD i 0 : ℝ) := hm.nonneg ⟨i, hxlen ▸ hi⟩
    rw [List.getD_eq_getElem _ _ hi] at hnn
    exact Rat.cast_nonneg.1 hnn
  · have hsum : (x.sum : ℝ) = (1 : ℚ) := by
      rw [← sum_strategyVec hxlen, hm.sum_eq_one, Rat.cast_one]
    exact Rat.cast_injective hsum

/-- `roundSimplex D v` preserves length, nonnegativity, unit sum, and `3 * D.size + 3` entry
bit-length on every nonempty rational probability vector `v`. -/
theorem roundSimplex_isMixed {n D : ℕ} (hD : 0 < D) {v : List ℚ}
    (hlen : v.length = n) (hnn : ∀ q ∈ v, 0 ≤ q) (hsum : v.sum = 1) :
    let u := roundSimplex D v
    u.length = n ∧ (∀ q ∈ u, 0 ≤ q) ∧ u.sum = 1 ∧
      (∀ q ∈ u, (encRat q).length ≤ 3 * D.size + 3) := by
  cases v with
  | nil => simp at hsum
  | cons v0 vt =>
    have hDneZ : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hD.ne'
    have hDposQ : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.2 hD
    set tailNums : List ℤ := vt.map fun q => ⌊(D : ℚ) * q⌋
    set headNum : ℤ := (D : ℤ) - tailNums.sum
    have htn_nn : ∀ t ∈ tailNums, 0 ≤ t := fun t ht => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
      exact Int.floor_nonneg.2 (mul_nonneg hDposQ.le (hnn q (List.mem_cons_of_mem _ hq)))
    have htn_sum_le : (tailNums.sum : ℚ) ≤ (D : ℚ) * vt.sum := by
      have aux : ∀ l : List ℚ, ((l.map fun q => (⌊(D : ℚ) * q⌋ : ℤ)).sum : ℚ) ≤
          (D : ℚ) * l.sum := fun l => by
        induction l with
        | nil => simp
        | cons a ls ih =>
          simp only [List.map_cons, List.sum_cons, Int.cast_add, mul_add]
          linarith [Int.floor_le ((D : ℚ) * a)]
      exact aux vt
    have hvt_sum_le : vt.sum ≤ 1 := by
      have := hnn v0 List.mem_cons_self
      simp only [List.sum_cons] at hsum
      linarith
    have hts_nn : (0 : ℤ) ≤ tailNums.sum := List.sum_nonneg htn_nn
    have hts_le_D : tailNums.sum ≤ (D : ℤ) := by
      have hQ : (tailNums.sum : ℚ) ≤ (D : ℚ) := htn_sum_le.trans (by nlinarith)
      exact_mod_cast hQ
    have hrat_bd (t : ℤ) (h0 : 0 ≤ t) (hle : t ≤ (D : ℤ)) :
        0 ≤ Rat.divInt t (D : ℤ) ∧ (encRat (Rat.divInt t (D : ℤ))).length ≤ 3 * D.size + 3 := by
      have hnat : t.natAbs ≤ D := Int.ofNat_le.1 (by omega)
      refine ⟨by
          rw [Rat.divInt_eq_div]
          exact div_nonneg (by exact_mod_cast h0) (by exact_mod_cast hDposQ.le),
        (length_encRat_le _ ((Rat.natAbs_num_divInt_le t (D : ℤ) hDneZ).trans hnat)
          (by simpa only [Int.natAbs_natCast] using Rat.den_divInt_le t (D : ℤ) hDneZ)).trans
          (by omega)⟩
    have hmem_bd (q : ℚ) (hq : q ∈ roundSimplex D (v0 :: vt)) :
        0 ≤ q ∧ (encRat q).length ≤ 3 * D.size + 3 := by
      change q ∈ Rat.divInt headNum (D : ℤ) :: tailNums.map (fun t => Rat.divInt t (D : ℤ)) at hq
      rcases List.mem_cons.1 hq with rfl | hm
      · exact hrat_bd headNum (by omega) (by omega)
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm
        exact hrat_bd t (htn_nn t ht) ((List.single_le_sum htn_nn t ht).trans hts_le_D)
    refine ⟨by simpa [roundSimplex, tailNums] using hlen,
      fun q hq => (hmem_bd q hq).1, roundSimplex_sum_eq_one hD v0 vt, fun q hq => (hmem_bd q hq).2⟩

/-- Perturbing a unit-sum rational vector `v` by `roundSimplex D v` shifts its dot product with any
`[0, 1]`-valued vector `w` by at most `n / D`. -/
theorem abs_dotProduct_roundSimplex_sub_le {n D : ℕ} (hD : 0 < D) {v : List ℚ}
    (hlen : v.length = n) (hsum : v.sum = 1)
    {w : Fin n → ℝ} (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) :
    |strategyVec (n := n) (roundSimplex D v) ⬝ᵥ w - strategyVec (n := n) v ⬝ᵥ w| ≤
      (n : ℝ) / (D : ℝ) := by
  cases v with
  | nil => simp at hsum
  | cons v0 vt =>
    have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD
    have hsucc : n = vt.length + 1 := by simpa using hlen.symm
    have hn : 0 < n := by omega
    let u := roundSimplex D (v0 :: vt)
    let xu := strategyVec (n := n) u
    let xv := strategyVec (n := n) (v0 :: vt)
    let tail : Fin vt.length → Fin n := fun j => ⟨j.val + 1, by omega⟩
    let d : Fin vt.length → ℝ := fun j => xv (tail j) - xu (tail j)
    have hsplit (f : Fin n → ℝ) : ∑ i : Fin n, f i = f ⟨0, hn⟩ + ∑ j, f (tail j) := by
      rw [← Equiv.sum_comp (finCongr hsucc).symm f, Fin.sum_univ_succ]
      rfl
    have hd_bd (j : Fin vt.length) : 0 ≤ d j ∧ d j ≤ 1 / (D : ℝ) := by
      have hu_eq : u.getD (j.val + 1) 0 = ((⌊(D : ℚ) * vt.getD j.val 0⌋ : ℤ) : ℚ) / (D : ℚ) := by
        simp only [u, roundSimplex, List.isEmpty_cons, Bool.false_eq_true, ite_false,
          List.tail_cons, List.getD_cons_succ]
        rw [List.getD_map_of_lt _ _ 0 0 (by simp [j.isLt]), List.getD_map_of_lt _ _ 0 0 j.isLt,
          Rat.divInt_eq_div, Int.cast_natCast]
      have hfl1 : ((⌊(D : ℚ) * vt.getD j.val 0⌋ : ℤ) : ℝ) ≤ (D : ℝ) * (vt.getD j.val 0 : ℝ) := by
        exact_mod_cast Int.floor_le ((D : ℚ) * vt.getD j.val 0)
      have hfl2 : (D : ℝ) * (vt.getD j.val 0 : ℝ) <
          ((⌊(D : ℚ) * vt.getD j.val 0⌋ : ℤ) : ℝ) + 1 := by
        exact_mod_cast Int.lt_floor_add_one ((D : ℚ) * vt.getD j.val 0)
      simp only [d, xv, xu, tail, strategyVec_apply, hu_eq, List.getD_cons_succ, Rat.cast_div,
        Rat.cast_intCast, Rat.cast_natCast]
      exact ⟨sub_nonneg.2 ((div_le_iff₀ hDposR).2 (by linarith)),
        sub_le_iff_le_add.2 (add_div (1 : ℝ) _ (D : ℝ) ▸ (le_div_iff₀ hDposR).2 (by linarith))⟩
    set Δ := ∑ j : Fin vt.length, d j
    have hsum_eq : xu ⟨0, hn⟩ - xv ⟨0, hn⟩ = Δ := by
      have hsu : ∑ i : Fin n, xu i = 1 :=
        (sum_strategyVec (by simpa [u, roundSimplex] using hlen)).trans
          (by rw [roundSimplex_sum_eq_one hD v0 vt, Rat.cast_one])
      have hsv : ∑ i : Fin n, xv i = 1 :=
        (sum_strategyVec hlen).trans (by rw [hsum, Rat.cast_one])
      rw [hsplit] at hsu hsv
      simp only [Δ, d, Finset.sum_sub_distrib]
      linarith
    have hdiff : xu ⬝ᵥ w - xv ⬝ᵥ w = Δ * w ⟨0, hn⟩ - ∑ j, d j * w (tail j) := by
      change (∑ i : Fin n, xu i * w i) - (∑ i : Fin n, xv i * w i) = _
      rw [hsplit (fun i => xu i * w i), hsplit (fun i => xv i * w i)]
      have htail : (∑ j, xv (tail j) * w (tail j)) - (∑ j, xu (tail j) * w (tail j)) =
          ∑ j, d j * w (tail j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm
      linarith [show xu ⟨0, hn⟩ * w ⟨0, hn⟩ - xv ⟨0, hn⟩ * w ⟨0, hn⟩ = Δ * w ⟨0, hn⟩ by
        rw [← sub_mul, hsum_eq]]
    have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg fun j _ => (hd_bd j).1
    have hΔ_le : Δ ≤ (n : ℝ) / (D : ℝ) :=
      calc Δ ≤ ∑ _ : Fin vt.length, (1 / (D : ℝ)) := Finset.sum_le_sum fun j _ => (hd_bd j).2
        _ = (vt.length : ℝ) / (D : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ (n : ℝ) / (D : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : vt.length ≤ n)) hDposR.le
    have hT2_nn : 0 ≤ ∑ j, d j * w (tail j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hd_bd j).1 (hw _).1
    have hT2_le : ∑ j, d j * w (tail j) ≤ Δ :=
      Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hd_bd j).1 (hw _).2
    exact hdiff ▸ abs_le.2 ⟨by linarith [mul_nonneg hΔ_nn (hw ⟨0, hn⟩).1],
      by linarith [mul_le_of_le_one_right hΔ_nn (hw ⟨0, hn⟩).2]⟩

/-! ### Polynomial-time computability of compiler and extractor -/

section PolyTime

@[local fun_prop]
private theorem colMaxA_polytime {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {j : α → ℕ}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun a => colMaxA (c a) (j a)) encIn encRat := by
  have hcol : ComputableInPolyTime
      (fun a => (List.range (c a).rows).map fun i => ((c a).matA.getD i []).getD (j a) 0)
      encIn (encList encRat) := by polytime
  have h0 : ComputableInPolyTime
      (fun a => ((List.range (c a).rows).map fun i => ((c a).matA.getD i []).getD (j a) 0).getD 0 0)
      encIn encRat := by polytime
  exact rat_listMaxD.comp (h0.prod hcol)

@[local fun_prop]
private theorem rowMaxB_polytime {α : Type} {encIn : α ↪ List Bool}
    {c : α → BimatrixCode} {i : α → ℕ}
    (hc : ComputableInPolyTime c encIn encBimatrix)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun a => rowMaxB (c a) (i a)) encIn encRat := by
  have hrow : ComputableInPolyTime (fun a => (c a).matB.getD (i a) []) encIn (encList encRat) := by
    polytime
  have h0 : ComputableInPolyTime (fun a => ((c a).matB.getD (i a) []).getD 0 0) encIn encRat := by
    polytime
  exact rat_listMaxD.comp (h0.prod hrow)

/-- `normalizeMaxToOne` runs in native multi-tape Turing-machine polynomial time. -/
@[fun_prop]
theorem normalizeMaxToOne_polytime :
    ComputableInPolyTime normalizeMaxToOne encBimatrix encBimatrix := by
  polytime [normalizeMaxToOne]

/-- `padBimatrix k` runs in native multi-tape Turing-machine polynomial time for every fixed `k`. -/
@[fun_prop]
theorem padBimatrix_polytime (k : ℕ) :
    ComputableInPolyTime (padBimatrix k) encBimatrix encBimatrix := by
  have _ : ComputableInPolyTime (fun c : BimatrixCode => (max c.rows 2) ^ k)
      encBimatrix encUnary :=
    (unary_pow k).comp (by polytime : ComputableInPolyTime (fun c : BimatrixCode => max c.rows 2)
      encBimatrix encUnary)
  polytime [padBimatrix]

@[local fun_prop]
private theorem roundSimplex_polytime {α : Type} {encIn : α ↪ List Bool}
    {D : α → ℕ} {v : α → List ℚ}
    (hD : ComputableInPolyTime D encIn encUnary)
    (hv : ComputableInPolyTime v encIn (encList encRat)) :
    ComputableInPolyTime (fun a => roundSimplex (D a) (v a)) encIn (encList encRat) := by
  have _ : ComputableInPolyTime (fun a => (D a : ℤ)) encIn encIntBin :=
    intBin_natCast.comp (unary_to_binary.comp hD)
  have _ : ComputableInPolyTime (fun a => (D a : ℚ)) encIn encRat :=
    rat_natCast.comp (unary_to_binary.comp hD)
  have _ : ComputableInPolyTime (fun q : ℚ => (⌊q⌋ : ℤ)) encRat encIntBin :=
    rat_floor.of_enc_eq fun q =>
      congrArg encIntBin (Int.floor_eq_iff.2 ⟨Rat.floor_le q,
        by simpa only [Int.cast_add, Int.cast_one] using Rat.lt_floor_add_one q⟩).symm
  polytime [roundSimplex]

@[local fun_prop]
private theorem restrictNormList_polytime {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {v : α → List ℚ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hv : ComputableInPolyTime v encIn (encList encRat)) :
    ComputableInPolyTime (fun a => restrictNormList (n a) (v a)) encIn (encList encRat) := by
  polytime [restrictNormList]

/-- `extractPadded C` runs in native multi-tape Turing-machine polynomial time for fixed `C`. -/
@[fun_prop]
theorem extractPadded_polytime (C : ℕ) :
    ComputableInPolyTime (extractPadded C) (encProd encBimatrix encBits) encBits := by
  have _ : ComputableInPolyTime (fun s : StrategyPair => encWitness s) encWitness encBits :=
    of_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun p : BimatrixCode × List Bool =>
      strategyPairDecoder.decode p.2) (encProd encBimatrix encBits) encWitness :=
    strategyPairDecoder.computableInPolyTime.comp (snd encBimatrix encBits)
  have _ : ComputableInPolyTime (fun p : BimatrixCode × List Bool =>
      8 * (max p.1.rows 2) ^ (C + 1)) (encProd encBimatrix encBits) encUnary :=
    unary_mul' (const 8) ((unary_pow (C + 1)).comp (by polytime))
  polytime [extractPadded]

end PolyTime

/-! ### Soundness, witness length, and CDT Lemma 5.8 -/

private lemma square_dims_le_length_encBimatrix {c : BimatrixCode} (hc : c.IsPosNormalized) :
    38 * c.rows * c.rows + 1 ≤ (encBimatrix c).length := by
  obtain ⟨hwf, hsq, -, -⟩ := (isPosNormalized_iff c).1 hc
  have hL : (encBimatrix c).length =
      2 * (encList (encList encRat) c.matA).length + 1 +
        (encList (encList encRat) c.matB).length := by
    rw [encBimatrix_apply, length_encProd]
  have hmat {M : List (List ℚ)} (hMlen : M.length = c.rows)
      (hMrow : ∀ row ∈ M, row.length = c.rows) :
      18 * (c.rows * c.rows) + c.rows ≤ (encList (encList encRat) M).length := by
    have h := length_encList_ge_mul (encList encRat) M (c.rows * 9) fun row hrow =>
      hMrow row hrow ▸ length_encList_ge_mul encRat row 4 fun q _ => four_le_length_encRat q
    rw [hMlen] at h
    nlinarith
  have := hmat rfl fun r hr => (hwf.2.2.2.1 r hr).trans hsq.symm
  have := hmat hwf.2.2.1 fun r hr => (hwf.2.2.2.2 r hr).trans hsq.symm
  nlinarith

private lemma isApproxBestResponse₁_perturb {M N : Type*} [Fintype M] [Fintype N]
    {G : BimatrixGame M N} {ε δ : ℝ} {x x' : M → ℝ} {y y' : N → ℝ}
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1) (hx : IsMixedStrategy x) (hy : IsMixedStrategy y)
    (hx' : IsMixedStrategy x') (hbr : ∀ i : M, (G.A *ᵥ y') i ≤ G.payoff₁ x' y' + ε)
    (hdx : ∀ w : M → ℝ, (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) → |x ⬝ᵥ w - x' ⬝ᵥ w| ≤ δ)
    (hdy : ∀ w : N → ℝ, (∀ j, w j ∈ Set.Icc (0 : ℝ) 1) → |y ⬝ᵥ w - y' ⬝ᵥ w| ≤ δ) :
    G.IsApproxBestResponse₁ (ε + 3 * δ) x y := by
  have hAy_mem (i : M) : (G.A *ᵥ y) i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hA i j).1 (hy.nonneg j),
     (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA i j).2 (hy.nonneg j)).trans_eq
       (by simp [hy.sum_eq_one])⟩
  have hAy_diff (i : M) : |(G.A *ᵥ y) i - (G.A *ᵥ y') i| ≤ δ := by
    simpa only [Matrix.mulVec, dotProduct_comm (G.A i)] using hdy (G.A i) (hA i)
  refine isApproxBestResponse₁_iff_pure.2 ⟨hx, fun i => ?_⟩
  have h1 := (abs_le.1 (hAy_diff i)).2
  have h2 := (abs_le.1 (hdx (G.A *ᵥ y) hAy_mem)).1
  have h3 : |x' ⬝ᵥ (G.A *ᵥ y) - x' ⬝ᵥ (G.A *ᵥ y')| ≤ δ := by
    rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : M, |x' r * (G.A *ᵥ y) r - x' r * (G.A *ᵥ y') r|
        ≤ ∑ r : M, x' r * δ := Finset.sum_le_sum fun r _ => by
          rw [← mul_sub, abs_mul, abs_of_nonneg (hx'.nonneg r)]
          exact mul_le_mul_of_nonneg_left (hAy_diff r) (hx'.nonneg r)
      _ = δ := by rw [← Finset.sum_mul, hx'.sum_eq_one, one_mul]
  have h3' := (abs_le.1 h3).1
  rw [payoff₁_eq_dotProduct] at *
  linarith [hbr i]

/-- A rational mixed strategy pair `(x, y)` that is a `(1 / c.rows ^ C)`-approximate Nash
equilibrium of `c.toGame` satisfies `IsRationalPolyApproxNash num₁ den₁` (which for `0 < den₁`
encodes `n ^ (-(num₁ / den₁))`-approximate rational Nash via
`(n : ℚ) ^ num₁ * (max 0 r) ^ den₁ ≤ 1`) whenever `0 < den₁` and `num₁ ≤ C * den₁`. -/
theorem isRationalPolyApproxNash_of_isApproxNash {num₁ den₁ C : ℕ}
    (hden₁ : 0 < den₁) (hC : num₁ ≤ C * den₁) {c : BimatrixCode}
    {x y : List ℚ} (hxlen : x.length = c.rows) (hylen : y.length = c.cols)
    (happrox : c.toGame.IsApproxNash (1 / (c.rows : ℝ) ^ C) (strategyVec x) (strategyVec y)) :
    c.IsRationalPolyApproxNash num₁ den₁ x y := by
  obtain ⟨⟨hmx, hbr1⟩, ⟨hmy, hbr2⟩⟩ := isApproxNash_iff_pure.1 happrox
  obtain ⟨hxnn, hxsum⟩ := list_mixed_of_strategyVec hxlen hmx
  obtain ⟨hynn, hysum⟩ := list_mixed_of_strategyVec hylen hmy
  have hrows : 0 < c.rows := Nat.pos_of_ne_zero fun h0 => by
    simp [List.eq_nil_of_length_eq_zero (hxlen.trans h0)] at hxsum
  have hnge1R : (1 : ℝ) ≤ (c.rows : ℝ) := Nat.one_le_cast.2 hrows
  have step (r : ℚ) (hrR : (r : ℝ) ≤ 1 / (c.rows : ℝ) ^ C) :
      if den₁ = 0 then r ≤ 0 else (c.rows : ℚ) ^ num₁ * (max 0 r) ^ den₁ ≤ 1 := by
    rw [ite_eq_right hden₁.ne']
    have hpowR : (max 0 (r : ℝ)) ^ den₁ ≤ (1 / (c.rows : ℝ) ^ C) ^ den₁ :=
      pow_le_pow_left₀ (le_max_left 0 _) (max_le (by positivity) hrR) den₁
    have hmulR : (c.rows : ℝ) ^ num₁ * (max 0 (r : ℝ)) ^ den₁ ≤ 1 := by
      calc (c.rows : ℝ) ^ num₁ * (max 0 (r : ℝ)) ^ den₁
          ≤ (c.rows : ℝ) ^ num₁ * (1 / (c.rows : ℝ) ^ C) ^ den₁ :=
            mul_le_mul_of_nonneg_left hpowR (by positivity)
        _ = (c.rows : ℝ) ^ num₁ / (c.rows : ℝ) ^ (C * den₁) := by
            rw [one_div_pow, mul_one_div, ← pow_mul]
        _ ≤ 1 := (div_le_one (by positivity)).2 (pow_le_pow_right₀ hnge1R hC)
    have hcast : (((c.rows : ℚ) ^ num₁ * (max 0 r) ^ den₁ : ℚ) : ℝ) ≤ (1 : ℚ) := by
      simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_max, Rat.cast_zero,
        Rat.cast_one] using hmulR
    exact (Rat.cast_le (K := ℝ)).1 hcast
  rw [isRationalPolyApproxNash_iff]
  refine ⟨hxlen, hylen, hxnn, hxsum, hynn, hysum, fun i => step _ ?_, fun j => step _ ?_⟩
  · have hcast : (((∑ j : Fin c.cols, c.toMatA i j * y.getD j.val 0) -
        ∑ a : Fin c.rows, ∑ j : Fin c.cols, x.getD a.val 0 * c.toMatA a j * y.getD j.val 0 : ℚ) :
        ℝ) = (c.toGame.A *ᵥ strategyVec y) i -
          c.toGame.payoff₁ (strategyVec x) (strategyVec y) := by
      simp only [payoff₁_eq_dotProduct, toGame, Matrix.mulVec, dotProduct, Matrix.map_apply,
        strategyVec_apply, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum, mul_assoc]
    linarith [hbr1 i]
  · have hcast : (((∑ i : Fin c.rows, x.getD i.val 0 * c.toMatB i j) -
        ∑ i : Fin c.rows, ∑ b : Fin c.cols, x.getD i.val 0 * c.toMatB i b * y.getD b.val 0 : ℚ) :
        ℝ) = (strategyVec x ᵥ* c.toGame.B) j -
          c.toGame.payoff₂ (strategyVec x) (strategyVec y) := by
      simp only [payoff₂_eq_dotProduct, toGame, Matrix.vecMul, dotProduct, Matrix.map_apply,
        strategyVec_apply, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith [hbr2 j]

private lemma restrictNormList_spec {n m : ℕ} (hnm : n ≤ m) {v : List ℚ}
    (hv_nn : ∀ q ∈ v, 0 ≤ q) (hv_len : v.length = m)
    (ha : (0 : ℝ) < ∑ i : Fin n, strategyVec (n := m) v ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩) :
    let u := restrictNormList n v
    u.length = n ∧ (∀ q ∈ u, 0 ≤ q) ∧ u.sum = 1 ∧
      (∀ i : Fin n, strategyVec (n := n) u i =
        strategyVec (n := m) v ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩ /
          ∑ r : Fin n, strategyVec (n := m) v ⟨r.val, lt_of_lt_of_le r.isLt hnm⟩) := by
  set pref := (List.range n).map fun i => v.getD i 0
  have hpref_sum : (pref.sum : ℝ) =
      ∑ i : Fin n, strategyVec (n := m) v ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩ := by
    rw [List.sum_map_range, Rat.cast_sum]
    rfl
  have hs_pos : (0 : ℚ) < pref.sum := by exact_mod_cast (hpref_sum.symm ▸ ha)
  have hpref_nn : ∀ q ∈ pref, 0 ≤ q := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
    exact hv_nn _ (List.getD_mem 0 (lt_of_lt_of_le (List.mem_range.1 hi) (hv_len ▸ hnm)))
  have hne : pref.sum ≠ 0 := hs_pos.ne'
  have hu_eq : restrictNormList n v = pref.map fun q => q / pref.sum := by
    simp only [restrictNormList, pref, ite_eq_right hne]
  rw [hu_eq]
  refine ⟨by simp [pref], fun q hq => ?_, ?_, fun i => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    exact div_nonneg (hpref_nn r hr) hs_pos.le
  · have hdiv_sum (l : List ℚ) : (l.map fun q => q / pref.sum).sum = l.sum / pref.sum := by
      induction l with
      | nil => simp
      | cons a ls ih => simp [add_div, ih]
    rw [hdiv_sum, div_self hne]
  · rw [strategyVec_apply, List.getD_map_of_lt _ _ 0 0 (by simp [pref, i.isLt]),
      List.getD_map_range _ 0 i.isLt, Rat.cast_div, hpref_sum]
    rfl

private lemma pad_tol_arith {n C : ℕ} (hn : 1 ≤ n) :
    let m := max n 2
    2 * (1 / (m : ℝ) ^ (C + 3)) + 3 * ((n : ℝ) / ((8 * m ^ (C + 1) : ℕ) : ℝ)) ≤
      1 / (n : ℝ) ^ C := by
  intro m
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right n 2
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hnle : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left n 2
  have h1 : 2 * (1 / (m : ℝ) ^ (C + 3)) ≤ 2 / (8 * (m : ℝ) ^ C) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have h8 : (8 : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith
    calc 2 * (8 * (m : ℝ) ^ C) = 2 * 8 * (m : ℝ) ^ C := by ring
      _ ≤ 2 * (m : ℝ) ^ 3 * (m : ℝ) ^ C := by nlinarith [pow_nonneg hmpos.le C]
      _ = 2 * (m : ℝ) ^ (C + 3) := by
          rw [pow_add]
          ring
  have h2 : 3 * ((n : ℝ) / ((8 * m ^ (C + 1) : ℕ) : ℝ)) ≤ 3 / (8 * (m : ℝ) ^ C) := by
    have hDcast : ((8 * m ^ (C + 1) : ℕ) : ℝ) = 8 * (m : ℝ) * (m : ℝ) ^ C := by
      push_cast [pow_succ]
      ring
    rw [hDcast, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hmpos C]
  have h3 : 5 / (8 * (m : ℝ) ^ C) ≤ 1 / (n : ℝ) ^ C := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (n : ℝ) ^ C ≤ (m : ℝ) ^ C := pow_le_pow_left₀ hnpos.le hnle C
    nlinarith [pow_pos hmpos C]
  have hsum : 2 / (8 * (m : ℝ) ^ C) + 3 / (8 * (m : ℝ) ^ C) = 5 / (8 * (m : ℝ) ^ C) := by ring
  linarith

/-- Rounding an `ε`-approximate Nash equilibrium `(rx, ry)` of a positively normalized square game
`c` onto the `1 / D` simplex grid shifts the approximation error by at most `3 * c.rows / D`. -/
theorem isApproxNash_roundSimplex {D : ℕ} (hD : 0 < D) {c : BimatrixCode}
    (hc : c.IsPosNormalized) {ε : ℝ} {rx ry : List ℚ}
    (hxlen : rx.length = c.rows) (hylen : ry.length = c.cols)
    (happrox : c.toGame.IsApproxNash ε (strategyVec rx) (strategyVec ry)) :
    c.toGame.IsApproxNash (ε + 3 * ((c.rows : ℝ) / (D : ℝ)))
      (strategyVec (roundSimplex D rx)) (strategyVec (roundSimplex D ry)) := by
  obtain ⟨-, hsq, -, -⟩ := (isPosNormalized_iff c).1 hc
  obtain ⟨⟨hmx, hbr1⟩, ⟨hmy, hbr2⟩⟩ := isApproxNash_iff_pure.1 happrox
  obtain ⟨hxnn, hxsum⟩ := list_mixed_of_strategyVec hxlen hmx
  obtain ⟨hynn, hysum⟩ := list_mixed_of_strategyVec hylen hmy
  obtain ⟨hx_len, hx_nn, hx_sum, -⟩ := roundSimplex_isMixed hD hxlen hxnn hxsum
  obtain ⟨hy_len, hy_nn, hy_sum, -⟩ := roundSimplex_isMixed hD hylen hynn hysum
  have hdx : ∀ w : Fin c.rows → ℝ, (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) →
      |strategyVec (roundSimplex D rx) ⬝ᵥ w - strategyVec rx ⬝ᵥ w| ≤ (c.rows : ℝ) / (D : ℝ) :=
    fun _ hw => abs_dotProduct_roundSimplex_sub_le hD hxlen hxsum hw
  have hdy : ∀ w : Fin c.cols → ℝ, (∀ j, w j ∈ Set.Icc (0 : ℝ) 1) →
      |strategyVec (roundSimplex D ry) ⬝ᵥ w - strategyVec ry ⬝ᵥ w| ≤ (c.rows : ℝ) / (D : ℝ) :=
    fun _ hw => by
      rw [hsq]
      exact abs_dotProduct_roundSimplex_sub_le hD hylen hysum hw
  have hp1 := isApproxBestResponse₁_perturb hc.toGame_A_mem_Icc
    (isMixedStrategy_strategyVec hx_len hx_nn hx_sum)
    (isMixedStrategy_strategyVec hy_len hy_nn hy_sum) hmx hbr1 hdx hdy
  have hp2_sw := isApproxBestResponse₁_perturb (G := c.toGame.swap)
    (fun j i => by simpa only [swap_A, transpose_apply] using hc.toGame_B_mem_Icc i j)
    (isMixedStrategy_strategyVec hy_len hy_nn hy_sum)
    (isMixedStrategy_strategyVec hx_len hx_nn hx_sum) hmy
    (fun j => by simpa only [swap_A, mulVec_transpose, payoff₁_swap] using hbr2 j) hdy hdx
  refine ⟨hp1, isApproxBestResponse₂_iff_pure.2 ?_⟩
  obtain ⟨hy, hbr⟩ := isApproxBestResponse₁_iff_pure.1 hp2_sw
  exact ⟨hy, fun j => by simpa only [swap_A, mulVec_transpose, payoff₁_swap] using hbr j⟩

/-- **Soundness of `extractPadded`:** for `0 < den₁`, `0 < num₂`, and arbitrary `num₁ den₂ : ℕ`,
any `PolyBimatrixNash num₂ den₂` witness for the padded game
`padBimatrix ((num₁ / den₁ + 4) * den₂ / num₂ + 1) c` extracts via `extractPadded (num₁ / den₁ + 1)`
to a rational `IsRationalPolyApproxNash num₁ den₁` (`n ^ (-(num₁ / den₁))`-approximate Nash, since
`0 < den₁`) equilibrium with `O(log D)` entry bit-length. For `den₂ > 0`, the input predicate
`IsRationalPolyApproxNash num₂ den₂` encodes `n ^ (-(num₂ / den₂))`-approximate rational Nash
equilibria (via `(n : ℚ) ^ num₂ * (max 0 r) ^ den₂ ≤ 1`), whereas for `den₂ = 0` it branches to
`r ≤ 0`, i.e., exact rational Nash equilibrium on positively normalized square games (not
`n ^ (-(num₂ / 0))`). -/
theorem extractPadded_isRationalPolyApproxNash {num₁ den₁ num₂ den₂ : ℕ}
    (hden₁ : 0 < den₁) (hnum₂ : 0 < num₂) {c : BimatrixCode}
    (hc : c.IsPosNormalized) {w : List Bool}
    (hw : PolyBimatrixNash num₂ den₂ (padBimatrix ((num₁ / den₁ + 4) * den₂ / num₂ + 1) c) w) :
    let C := num₁ / den₁ + 1
    let D := 8 * (max c.rows 2) ^ (C + 1)
    ∃ s : StrategyPair,
      extractPadded C (c, w) = encWitness s ∧
      c.IsRationalPolyApproxNash num₁ den₁ s.x s.y ∧
      (∀ q ∈ s.x, (encRat q).length ≤ 3 * D.size + 3) ∧
      (∀ q ∈ s.y, (encRat q).length ≤ 3 * D.size + 3) := by
  obtain ⟨hwf, hsq, -, -⟩ := (isPosNormalized_iff c).1 hc
  set C := num₁ / den₁ + 1
  set k := (C + 3) * den₂ / num₂ + 1
  set m := max c.rows 2
  set D := 8 * m ^ (C + 1)
  have hk_exp : (C + 3) * den₂ ≤ k * num₂ :=
    Nat.le_of_lt (by simpa [k, Nat.add_mul] using Nat.lt_div_mul_add (a := (C + 3) * den₂) hnum₂)
  have hC_exp : num₁ ≤ C * den₁ :=
    Nat.le_of_lt (by simpa [C, Nat.add_mul] using Nat.lt_div_mul_add (a := num₁) hden₁)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right c.rows 2
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  rw [polyBimatrixNash_of_isPosNormalized (padBimatrix_isPosNormalized k c)] at hw
  obtain ⟨-, s'', rfl, hrat''⟩ := hw
  obtain ⟨hxlen'', hylen'', hxnn'', hxsum'', hynn'', hysum'', hb1'', hb2''⟩ :=
    (isRationalPolyApproxNash_iff num₂ den₂ _ _ _).1 hrat''
  have happrox'' : (padBimatrix k c).toGame.IsApproxNash (1 / (m : ℝ) ^ (C + 3))
      (strategyVec s''.x) (strategyVec s''.y) := by
    rcases Nat.eq_zero_or_pos den₂ with rfl | hden₂
    · exact (IsRationalNash.toGame_isNash ⟨hxlen'', hylen'', hxnn'', hxsum'', hynn'', hysum'',
        fun i => sub_nonpos.1 (by simpa using hb1'' i),
        fun j => sub_nonpos.1 (by simpa using hb2'' j)⟩).isApproxNash (by positivity)
    · refine (hrat''.toGame_isApproxNash hden₂).mono ?_
      rw [rows_padBimatrix hc, Nat.cast_pow, Real.rpow_neg (by positivity), one_div,
        inv_le_inv₀ (by positivity) (by positivity), ← Real.rpow_natCast (m : ℝ) (C + 3),
        ← Real.rpow_natCast (m : ℝ) k, ← Real.rpow_mul hmpos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith)
        ((mul_div_assoc' (k : ℝ) (num₂ : ℝ) (den₂ : ℝ)).symm ▸
          (le_div_iff₀ (Nat.cast_pos.2 hden₂)).2 (by exact_mod_cast hk_exp))
  have hε_small : (c.rows : ℝ) * (1 / (m : ℝ) ^ (C + 3)) ≤ 1 / 2 := by
    have hnle : (c.rows : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left c.rows 2
    have hpow : (2 : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ (C + 3) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right
        (hm2.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _))) hmpos.le
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨ha_ge, hb_ge, happrox'⟩ :=
    padBimatrix_restrict_isApproxNash (Nat.succ_le_succ (Nat.zero_le _)) hc happrox'' hε_small
  have hnm : c.rows ≤ (padBimatrix k c).rows :=
    rows_padBimatrix hc ▸ (le_max_left c.rows 2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have hnc : c.cols ≤ (padBimatrix k c).cols := by
    rw [← hsq, cols_padBimatrix hc, ← rows_padBimatrix hc]
    exact hnm
  obtain ⟨hx'_len, hx'_nn, hx'_sum, hx'_vec⟩ :=
    restrictNormList_spec hnm hxnn'' hxlen'' (by linarith)
  obtain ⟨hy'_len, hy'_nn, hy'_sum, hy'_vec⟩ :=
    restrictNormList_spec hnc hynn'' hylen'' (by linarith)
  obtain ⟨hx_len, -, -, hx_enc⟩ :=
    roundSimplex_isMixed (by positivity : 0 < D) hx'_len hx'_nn hx'_sum
  obtain ⟨hy_len, -, -, hy_enc⟩ :=
    roundSimplex_isMixed (by positivity : 0 < D) hy'_len hy'_nn hy'_sum
  have hround := isApproxNash_roundSimplex (by positivity : 0 < D) hc hx'_len hy'_len
    (by convert happrox' using 1 <;> [exact funext hx'_vec; exact funext hy'_vec])
  refine ⟨⟨roundSimplex D (restrictNormList c.rows s''.x),
    roundSimplex D (restrictNormList c.cols s''.y)⟩, ?_,
    isRationalPolyApproxNash_of_isApproxNash hden₁ hC_exp hx_len hy_len
      (hround.mono (pad_tol_arith hwf.1)), hx_enc, hy_enc⟩
  simp only [extractPadded, (isPosNormalized_iff_isPosNormalizedB c).1 hc, ite_true,
    strategyPairDecoder.decode_enc, hsq, C, D, m]

private lemma witness_length_of_round_bound {C : ℕ} {c : BimatrixCode} (hc : c.IsPosNormalized)
    (hCL : C ≤ (encBimatrix c).length) {s : StrategyPair}
    (hxlen : s.x.length = c.rows) (hylen : s.y.length = c.cols)
    (hxb : ∀ q ∈ s.x, (encRat q).length ≤ 3 * (8 * (max c.rows 2) ^ (C + 1)).size + 3)
    (hyb : ∀ q ∈ s.y, (encRat q).length ≤ 3 * (8 * (max c.rows 2) ^ (C + 1)).size + 3) :
    (encWitness s).length ≤ witnessPoly.eval (encBimatrix c).length := by
  obtain ⟨hwf, hsq, -, -⟩ := (isPosNormalized_iff c).1 hc
  set n := c.rows
  set L := (encBimatrix c).length
  have hrc : 38 * n * n + 1 ≤ L := square_dims_le_length_encBimatrix hc
  have hD_sz : (8 * (max n 2) ^ (C + 1)).size ≤ (C + 1) * (n + 2) + 5 := by
    have h1 := Nat.size_mul_le 8 ((max n 2) ^ (C + 1))
    have h2 := Nat.size_pow_le (max n 2) (C + 1)
    have h3 := Nat.mul_le_mul_left (C + 1)
      ((Nat.size_le_self (max n 2)).trans (by omega : max n 2 ≤ n + 2))
    have h8 : (8 : ℕ).size = 4 := by decide
    omega
  have hlen_x : (encList encRat s.x).length ≤ n * (6 * ((C + 1) * (n + 2) + 5) + 7) :=
    (hxlen ▸ length_encList_le encRat s.x hxb).trans (Nat.mul_le_mul_left n (by omega))
  have hlen_y : (encList encRat s.y).length ≤ n * (6 * ((C + 1) * (n + 2) + 5) + 7) :=
    ((hsq ▸ hylen) ▸ length_encList_le encRat s.y hyb).trans (Nat.mul_le_mul_left n (by omega))
  rw [encWitness_apply, witnessPoly_eval]
  change (encProd (encList encRat) (encList encRat) (s.x, s.y)).length ≤ _
  rw [length_encProd]
  have hL1 : 1 ≤ L := by omega
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hL3 : L ^ 2 ≤ L ^ 3 := by nlinarith
  have hnL : 38 * n ≤ L := by nlinarith [hwf.1]
  have hnn : n * n ≤ L := by nlinarith
  nlinarith

private def patchTable (tbl : List (BimatrixCode × List Bool))
    (base : BimatrixCode × List Bool → List Bool) (p : BimatrixCode × List Bool) : List Bool :=
  match tbl with
  | [] => base p
  | (c, w) :: rest => if p.1 = c then w else patchTable rest base p

private theorem patchTable_polytime (tbl : List (BimatrixCode × List Bool))
    {base : BimatrixCode × List Bool → List Bool}
    (hbase : ComputableInPolyTime base (encProd encBimatrix encBits) encBits) :
    ComputableInPolyTime (patchTable tbl base) (encProd encBimatrix encBits) encBits := by
  induction tbl with
  | nil => exact hbase
  | cons kv rest ih =>
    rcases kv with ⟨c, w⟩
    have heq : ComputableInPolyTime (fun p : BimatrixCode × List Bool => decide (p.1 = c))
        (encProd encBimatrix encBits) encBool := by polytime
    exact (heq.ite (const w) ih).of_enc_eq fun p => by simp only [patchTable, decide_eq_true_eq]

private lemma patchTable_sound {R : BimatrixCode → List Bool → Prop}
    (tbl : List (BimatrixCode × List Bool))
    (htbl : ∀ kv ∈ tbl, R kv.1 kv.2) {base : BimatrixCode × List Bool → List Bool}
    {p : BimatrixCode × List Bool}
    (hbase : (∀ kv ∈ tbl, kv.1 ≠ p.1) → R p.1 (base p)) :
    R p.1 (patchTable tbl base p) := by
  induction tbl with
  | nil => exact hbase (fun _ h => nomatch h)
  | cons kv rest ih =>
    rcases kv with ⟨c, w⟩
    simp only [patchTable]
    by_cases h : p.1 = c
    · rw [ite_eq_left h, h]
      exact htbl (c, w) List.mem_cons_self
    · rw [ite_eq_right h]
      exact ih (fun x hx => htbl x (List.mem_cons_of_mem _ hx))
        (fun hrest => hbase fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact Ne.symm h
          · exact hrest x hx')

/-- **CDT Lemma 5.8 (Padding Bimatrix Games):** for every `0 < den₁`, `0 < num₂`, and
`num₁ den₂ : ℕ`, `PolyBimatrixNash num₁ den₁` (encoding `n ^ (-(num₁ / den₁))`-approximate
rational Nash via `(n : ℚ) ^ num₁ * (max 0 r) ^ den₁ ≤ 1`) search-reduces in native multi-tape
Turing-machine polynomial time to `PolyBimatrixNash num₂ den₂`. For `den₂ > 0`,
`IsRationalPolyApproxNash num₂ den₂` encodes `n ^ (-(num₂ / den₂))`-approximate rational Nash
equilibria (via `(n : ℚ) ^ num₂ * (max 0 r) ^ den₂ ≤ 1`), whereas for `den₂ = 0` it branches to
`r ≤ 0`, i.e., exact rational Nash equilibrium on positively normalized square games (not
`n ^ (-(num₂ / 0))`). -/
theorem PolyBimatrixNash_searchReducible_of_pos {num₁ den₁ num₂ den₂ : ℕ}
    (hden₁ : 0 < den₁) (hnum₂ : 0 < num₂) :
    SearchReducible encBimatrix encBimatrix
      (PolyBimatrixNash num₁ den₁) (PolyBimatrixNash num₂ den₂) := by
  set C := num₁ / den₁ + 1
  set k := (C + 3) * den₂ / num₂ + 1
  have hfin : {c : BimatrixCode | (encBimatrix c).length < C}.Finite := by
    refine Set.Finite.of_finite_image (f := encBimatrix) ?_ encBimatrix.injective.injOn
    refine ((Set.finite_iUnion fun l : Fin C =>
      (Set.finite_univ.image fun v : Fin l.val → Bool => List.ofFn v))).subset ?_
    rintro _ ⟨c, hc, rfl⟩
    exact Set.mem_iUnion.2 ⟨⟨(encBimatrix c).length, hc⟩,
      ⟨fun i => (encBimatrix c)[i.val], trivial, List.ofFn_getElem⟩⟩
  classical
  let tbl : List (BimatrixCode × List Bool) :=
    hfin.toFinset.toList.map fun c => (c, (PolyBimatrixNash_isTotalSearch num₁ den₁ c).choose)
  refine .of_isTotalSearch (PolyBimatrixNash_isTotalSearch num₂ den₂)
    (padBimatrix_polytime k) (patchTable_polytime tbl (extractPadded_polytime C))
    fun c w hw => patchTable_sound tbl (fun kv hkv => by
      obtain ⟨c₀, -, rfl⟩ := List.mem_map.1 hkv
      exact (PolyBimatrixNash_isTotalSearch num₁ den₁ c₀).choose_spec) fun hmiss => ?_
  have hCL : C ≤ (encBimatrix c).length := by
    by_contra hlt
    exact hmiss _ (List.mem_map_of_mem (Finset.mem_toList.2
      (hfin.mem_toFinset.2 (Nat.lt_of_not_le hlt)))) rfl
  by_cases hc : c.IsPosNormalized
  · obtain ⟨s, hextr, hrat, hxb, hyb⟩ :=
      extractPadded_isRationalPolyApproxNash hden₁ hnum₂ hc hw
    rw [polyBimatrixNash_of_isPosNormalized hc, hextr]
    have hrat_u := (isRationalPolyApproxNash_iff num₁ den₁ c s.x s.y).1 hrat
    exact ⟨witness_length_of_round_bound hc hCL hrat_u.1 hrat_u.2.1 hxb hyb, s, rfl, hrat⟩
  · rw [polyBimatrixNash_of_not_isPosNormalized hc]
    have hf : c.isPosNormalizedB = false :=
      Bool.eq_false_iff.2 fun h => hc ((isPosNormalized_iff_isPosNormalizedB c).2 h)
    simp [extractPadded, hf]

end Cslib.GameTheory.BimatrixCode
