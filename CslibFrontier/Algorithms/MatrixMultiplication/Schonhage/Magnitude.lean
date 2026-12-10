/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Orders
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Tiling
import CslibFrontier.Foundations.Algebra.FiniteMagnitude
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Thin-product parameters, cardinality totals and integer magnitude bounds

Establishes the `L = 19m` parameter bounds (`K_mul_N0_le_D_pow`, `encoding_size_le`), proves
finite thin-product correctness and all-tile encoding, leaf and passed-set totals, and bounds the
magnitudes of band-array entries, shared encodings and returned pruned values together with
auxiliary layout counts.

Correctness holds for arbitrary signed integer matrices and any layout. For `D = 4^m`,
`L = 19m`, `D^18 ≤ N` and `W.card * 2^m ≤ N²`, the encoding entry count is at most
`4 * D^(-1/18) * N²`, the sum of contributing-leaf cardinalities is at most
`33 * D^(-1/18) * N²`, and the sum of passed request-set cardinalities is at most
`(19m + 1) * 33 * D^(-1/18) * N²`. The magnitude bounds concern band-array values, encoded values
and returned pruned values; they do not bound native scratch states or certify machine word width.

## Main results

* `K_mul_N0_le_D_pow`, `encoding_size_le`: thin-multiplication parameter and encoding bounds.
* `thin_product_spec`: exact queried entries for arbitrary signed integer matrices.
* `encodings_total_le`, `total_leaves_le`, `total_passed_sets_le`: explicit finite totals.
* `abs_bandArrayL_le`, `abs_bandArrayR_le`: input entries are unchanged or zero.
* `abs_encodingL_le`, `abs_encodingR_le`, `Pruned.abs_result_le`: explicit integer magnitude bounds.
* `minutiae_total_le`: bound on layout subsets, tiles and wanted positions.

## References

Adapted selectively from [AlmanWilliams2026, Section 2] and
[Anthropic's pinned formal source](https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Sec2).
Source pin: `16a5ce41304fcdaea4e0be7c132e1c361dc26da5`. These are finite mathematical
counts and identities; they give no native program or instruction-cost certificate.
-/

public section

open Finset

namespace Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ## Parameters of finite thin multiplication -/

/-- The binomial count at `L = 19 * m` is at most `(19 * Real.exp 1) ^ m`. This uses
`Nat.choose_le_exp_mul_div_pow` and includes `m = 0`, when both sides are one. -/
theorem K_le_pow (m : ℕ) : (K (19 * m) m : ℝ) ≤ (19 * Real.exp 1) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [K]
  · have hbase : Real.exp 1 * ((19 * m : ℕ) : ℝ) / (m : ℝ) = 19 * Real.exp 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc,
        mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hm.ne'), mul_comm]
    exact hbase ▸ Nat.choose_le_exp_mul_div_pow (19 * m) m

/-- The real constant `19 * exp 1 * 3 ^ 18` is strictly less than `4 ^ 18`. -/
theorem nineteen_mul_exp_mul_three_pow_lt : 19 * Real.exp 1 * (3 : ℝ) ^ 18 < (4 : ℝ) ^ 18 := by
  calc 19 * Real.exp 1 * (3 : ℝ) ^ 18 < 19 * 2.7182818286 * (3 : ℝ) ^ 18 := by
        gcongr
        exact Real.exp_one_lt_d9
    _ < (4 : ℝ) ^ 18 := by norm_num

/-- `4^{18m} = D^18`. -/
private theorem four_pow_eq (m : ℕ) : ((4 : ℝ) ^ 18) ^ m = (D m : ℝ) ^ 18 := by
  rw [D, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul, mul_comm]

/-- At `L = 19 * m`, the product `K L m * N0 L m` is at most `D m ^ 18`. -/
theorem K_mul_N0_le_D_pow (m : ℕ) : K (19 * m) m * N0 (19 * m) m ≤ D m ^ 18 := by
  exact_mod_cast calc
    (K (19 * m) m : ℝ) * (N0 (19 * m) m : ℝ)
        ≤ (19 * Real.exp 1) ^ m * ((3 : ℝ) ^ 18) ^ m := by
          rw [N0_nineteen_mul m, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
          exact mul_le_mul_of_nonneg_right (K_le_pow m) (by positivity)
      _ = (19 * Real.exp 1 * (3 : ℝ) ^ 18) ^ m := (mul_pow _ _ _).symm
      _ ≤ ((4 : ℝ) ^ 18) ^ m :=
          pow_le_pow_left₀ (by positivity) nineteen_mul_exp_mul_three_pow_lt.le m
      _ = (D m : ℝ) ^ 18 := four_pow_eq m

/-- The size condition `D m ^ 18 ≤ N` bounds `K (19 * m) m * N0 (19 * m) m` by `N`. -/
theorem K_mul_N0_le (m N : ℕ) (hN : D m ^ 18 ≤ N) : K (19 * m) m * N0 (19 * m) m ≤ N :=
  (K_mul_N0_le_D_pow m).trans hN

/-- The size condition `D m ^ 18 ≤ N` bounds the band dimension at `L = 19 * m` by `N`. -/
theorem K0_mul_N0_le (m N : ℕ) (hN : D m ^ 18 ≤ N) : K0 (19 * m) m * N0 (19 * m) m ≤ N :=
  (Nat.mul_le_mul_right _ (Nat.sqrt_le_self _)).trans (K_mul_N0_le m N hN)

/-- Under `D m ^ 18 ≤ N`, padding to complete bands at `L = 19 * m` gives a dimension at most
`2 * N`. -/
theorem padN_le_two_mul_of_D_pow_le (m N : ℕ) (hN : D m ^ 18 ≤ N) : padN (19 * m) m N ≤ 2 * N :=
  padN_le_two_mul (19 * m) m N (K0_mul_N0_le m N hN)

/-- The real constant `10 ^ 19 * 2 ^ (1 / 9) / 3 ^ 18` is strictly less than `4 ^ 18`. -/
theorem ten_pow_mul_two_rpow_div_three_pow_lt :
    (10 : ℝ) ^ 19 * (2 : ℝ) ^ (1 / 9 : ℝ) / (3 : ℝ) ^ 18 < (4 : ℝ) ^ 18 := by
  have htwo : (2 : ℝ) ^ (1 / 9 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 9 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  rw [div_lt_iff₀ (by positivity)]
  calc (10 : ℝ) ^ 19 * (2 : ℝ) ^ (1 / 9 : ℝ) ≤ (10 : ℝ) ^ 19 * 2 := by gcongr
    _ < (4 : ℝ) ^ 18 * (3 : ℝ) ^ 18 := by norm_num

/-- At `L = 19 * m`, the real quotient `10 ^ L * 2 ^ (m / 9) / N0 L m` is at most `D m ^ 18`. -/
theorem ten_pow_div_N0_le (m : ℕ) :
    (10 : ℝ) ^ (19 * m) * (2 : ℝ) ^ ((m : ℝ) / 9) / (N0 (19 * m) m : ℝ) ≤ (D m : ℝ) ^ 18 := by
  have hroot : (2 : ℝ) ^ ((m : ℝ) / 9) = ((2 : ℝ) ^ (1 / 9 : ℝ)) ^ m := by
    rw [← Real.rpow_natCast _ m, ← Real.rpow_mul zero_le_two, one_div_mul_eq_div]
  calc (10 : ℝ) ^ (19 * m) * (2 : ℝ) ^ ((m : ℝ) / 9) / (N0 (19 * m) m : ℝ)
      = ((10 : ℝ) ^ 19 * (2 : ℝ) ^ (1 / 9 : ℝ) / (3 : ℝ) ^ 18) ^ m := by
        rw [N0_nineteen_mul m, hroot, Nat.cast_pow, Nat.cast_ofNat, pow_mul, pow_mul,
          div_pow, mul_pow]
    _ ≤ ((4 : ℝ) ^ 18) ^ m := pow_le_pow_left₀ (by positivity)
        ten_pow_mul_two_rpow_div_three_pow_lt.le m
    _ = (D m : ℝ) ^ 18 := four_pow_eq m

/-- For `L = 19 * m` and `D m ^ 18 ≤ N`, the encoding index count `10 ^ L` is at most `2 ^ (-m
/ 9) * N * N0 L m`, as a real inequality (cf. [AlmanWilliams2026, equation (6)]). -/
theorem encoding_size_le (m N : ℕ) (hN : D m ^ 18 ≤ N) :
    (10 : ℝ) ^ (19 * m) ≤ (2 : ℝ) ^ (-(m : ℝ) / 9) * (N : ℝ) * (N0 (19 * m) m : ℝ) := by
  have hN' : (D m : ℝ) ^ 18 ≤ (N : ℝ) := by exact_mod_cast hN
  have h := (div_le_iff₀ (Nat.cast_pos.mpr (N0_pos _ _))).mp ((ten_pow_div_N0_le m).trans hN')
  calc (10 : ℝ) ^ (19 * m)
      = (10 : ℝ) ^ (19 * m) * (2 : ℝ) ^ ((m : ℝ) / 9) * saving m := by
        rw [mul_assoc, mul_comm _ (saving m), saving_mul_two_rpow, mul_one]
    _ ≤ (N : ℝ) * (N0 (19 * m) m : ℝ) * saving m :=
        mul_le_mul_of_nonneg_right h (saving_pos m).le
    _ = saving m * (N : ℝ) * (N0 (19 * m) m : ℝ) := by ring

/-! ## Finite thin-product correctness and cardinality bounds -/

/-- For `m ≤ L`, the band pair of any position `(I, J) : Fin N × Fin N` belongs to the finite
tile set. -/
theorem tile_mem_tiles {L m N : ℕ} (hmL : m ≤ L) (I J : Fin N) :
    (bandOf L m I, bandOf L m J) ∈ tiles L m N :=
  mem_product.mpr ⟨mem_range.mpr (bandOf_lt_numBands hmL N I I.isLt),
    mem_range.mpr (bandOf_lt_numBands hmL N J J.isLt)⟩

/-- A requested position contributes its output string to `wantedStrings` for its band pair. -/
theorem outStrOfPos_mem_wantedStrings {L m N : ℕ} (lay : Layout L m) (W : Finset (Fin N × Fin N))
    {I J : Fin N} (hIJ : (I, J) ∈ W) :
    outStrOfPos lay I J ∈ wantedStrings lay W (bandOf L m I) (bandOf L m J) :=
  mem_image.mpr ⟨(I, J), mem_filter.mpr ⟨hIJ, rfl, rfl⟩, rfl⟩

/-- Every string requested in a tile has exactly `m` inner positions. -/
theorem card_innerSetO_of_mem_wantedStrings {L m N : ℕ} (lay : Layout L m)
    (W : Finset (Fin N × Fin N)) (β β' : ℕ) (w : OutStr L) (hw : w ∈ wantedStrings lay W β β') :
    (innerSetO w).card = m := by
  obtain ⟨IJ, -, rfl⟩ := mem_image.mp hw
  exact card_innerSetO_outStrOfPos lay IJ.1 IJ.2

/-- For arbitrary signed integer matrices of shapes `N × D m` and `D m × N`, the pruned result
at any position in `W` equals the corresponding entry of `X * Y`. The encodings and
request set are those for that position's row and column bands. This holds for every
`Layout L m`, which includes `m ≤ L`, without the size or sparsity conditions used in the
counting bounds (cf. [AlmanWilliams2026, Theorem 5]). -/
theorem thin_product_spec {L m N : ℕ} (lay : Layout L m) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (W : Finset (Fin N × Fin N)) (I J : Fin N)
    (hIJ : (I, J) ∈ W) :
    Pruned.result L (encodingL (bandArrayL lay X (bandOf L m I)))
        (encodingR (bandArrayR lay Y (bandOf L m J)))
        (wantedStrings lay W (bandOf L m I) (bandOf L m J)) (outStrOfPos lay I J)
      = (X * Y) I J := by
  -- Lemma 10, with Lemma 7: `Pruned` returns the output of `Full` restricted to the set passed to
  -- it.
  rw [Pruned.result_eq_piecewise_full, Finset.piecewise_eq_of_mem _ _ _
    (outStrOfPos_mem_wantedStrings lay W hIJ)]
  -- Lemma 9, through the tiling of Section 2.3.4.
  exact Full.bandArray_eq_mul lay X Y I J

/-- The real inequality `w ≤ N² / sqrt (D m)` is equivalent to the natural-number inequality
`w * 2 ^ m ≤ N ^ 2`, including `m = 0`. -/
theorem le_sq_div_sqrt_D_iff (m N w : ℕ) :
    (w : ℝ) ≤ (N : ℝ) ^ 2 / Real.sqrt (D m) ↔ w * 2 ^ m ≤ N ^ 2 := by
  rw [← two_pow_eq_sqrt_D, le_div_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

/-- The number of bands times `N₀` is at most the padded size, because `K₀ ≥ 1`. -/
private theorem numBands_mul_N0_le {L m : ℕ} (hmL : m ≤ L) (N : ℕ) :
    numBands L m N * N0 L m ≤ padN L m N :=
  Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (K0_pos hmL))

/-- At `L = 19 * m` with `D m ^ 18 ≤ N`, the encodings of all row-band and column-band arrays
have at most `4 * D^(-1/18) * N²` entries in total, where `D = D m`. The counted quantity
is `2 * numBands L m N * 10 ^ L`, and `N` is the original dimension. This is an entry
count, not a bound on instructions or encoding time. -/
theorem encodings_total_le (m N : ℕ) (hN : D m ^ 18 ≤ N) :
    ((2 * numBands (19 * m) m N * 10 ^ (19 * m) : ℕ) : ℝ)
      ≤ 4 * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 := by
  have hbands : (numBands (19 * m) m N : ℝ) * N0 (19 * m) m ≤ 2 * N := by
    exact_mod_cast (numBands_mul_N0_le (by omega) N).trans (padN_le_two_mul_of_D_pow_le m N hN)
  have heq6 : (10 : ℝ) ^ (19 * m) ≤ saving m * N * N0 (19 * m) m := encoding_size_le m N hN
  have hc := saving_pos m
  rw [← saving_eq_D_rpow]
  push_cast
  calc 2 * (numBands (19 * m) m N : ℝ) * 10 ^ (19 * m)
      ≤ 2 * numBands (19 * m) m N * (saving m * N * N0 (19 * m) m) := by gcongr
    _ = 2 * saving m * (N * (numBands (19 * m) m N * N0 (19 * m) m)) := by ring
    _ ≤ 2 * saving m * (N * (2 * N)) := by gcongr
    _ = 4 * saving m * (N : ℝ) ^ 2 := by ring

/-- Summing the cardinalities of the requested-string sets over all tiles gives at most
`W.card`. -/
theorem sum_card_wantedStrings_le {L m N : ℕ} (lay : Layout L m) (W : Finset (Fin N × Fin N)) :
    ∑ T ∈ tiles L m N, (wantedStrings lay W T.1 T.2).card ≤ W.card := by
  have hmap : ∀ IJ ∈ W, (bandOf L m IJ.1, bandOf L m IJ.2) ∈ tiles L m N := fun IJ _ =>
    tile_mem_tiles lay.hmL IJ.1 IJ.2
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_le_sum fun T _ => ?_
  refine card_image_le.trans (le_of_eq ?_)
  congr 1

/-- The sum of `M L m` over the finite tile set is at most `4 * padN L m N ^ 2`. -/
theorem sum_M_le (L m N : ℕ) : ∑ _T ∈ tiles L m N, M L m ≤ 4 * padN L m N ^ 2 := by
  rw [sum_const, smul_eq_mul]
  exact card_tiles_mul_M_le L m N

/-- At `L = 19 * m`, bound the sum of contributing-leaf cardinalities for the tile request
sets by `saving m * (2 ^ m * W.card + 2 * ∑ T ∈ tiles L m N, M L m)`. A leaf used in
distinct tiles is counted once for each such tile. -/
theorem sum_card_leaves_le {m N : ℕ} (lay : Layout (19 * m) m) (W : Finset (Fin N × Fin N)) :
    ((∑ T ∈ tiles (19 * m) m N, (leaves (wantedStrings lay W T.1 T.2)).card : ℕ) : ℝ)
      ≤ saving m * ((2 : ℝ) ^ m * (W.card : ℝ)
          + 2 * ((∑ _T ∈ tiles (19 * m) m N, M (19 * m) m : ℕ) : ℝ)) := by
  have hc := saving_pos m
  have hsum : ((∑ T ∈ tiles (19 * m) m N, (wantedStrings lay W T.1 T.2).card : ℕ) : ℝ)
      ≤ (W.card : ℝ) := by
    exact_mod_cast sum_card_wantedStrings_le lay W
  push_cast at hsum ⊢
  calc ∑ T ∈ tiles (19 * m) m N, ((leaves (wantedStrings lay W T.1 T.2)).card : ℝ)
      ≤ ∑ T ∈ tiles (19 * m) m N, saving m
          * ((2 : ℝ) ^ m * ((wantedStrings lay W T.1 T.2).card : ℝ) + 2 * (M (19 * m) m : ℝ)) :=
        sum_le_sum fun T _ =>
          card_leaves_le_saving _ (card_innerSetO_of_mem_wantedStrings lay W T.1 T.2)
    _ = saving m
          * ((2 : ℝ) ^ m * ∑ T ∈ tiles (19 * m) m N, ((wantedStrings lay W T.1 T.2).card : ℝ)
              + 2 * ∑ _T ∈ tiles (19 * m) m N, (M (19 * m) m : ℝ)) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := by gcongr

/-- At `L = 19 * m`, assume `D m ^ 18 ≤ N` and `W.card * 2 ^ m ≤ N ^ 2`. The sum of
contributing-leaf cardinalities over all tiles is then at most `33 * D^(-1/18) * N²`,
where `D = D m` and `N` is the original dimension. This counts leaves with their tile
multiplicities, not executed instructions. -/
theorem total_leaves_le {m N : ℕ} (lay : Layout (19 * m) m) (W : Finset (Fin N × Fin N))
    (hN : D m ^ 18 ≤ N) (hW : W.card * 2 ^ m ≤ N ^ 2) :
    ((∑ T ∈ tiles (19 * m) m N, (leaves (wantedStrings lay W T.1 T.2)).card : ℕ) : ℝ)
      ≤ 33 * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 := by
  have hc := saving_pos m
  have hWN : (2 : ℝ) ^ m * (W.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    rw [mul_comm]
    exact_mod_cast hW
  have hM : ((∑ _T ∈ tiles (19 * m) m N, M (19 * m) m : ℕ) : ℝ) ≤ 16 * (N : ℝ) ^ 2 := by
    have hpad := Nat.pow_le_pow_left (padN_le_two_mul_of_D_pow_le m N hN) 2
    exact_mod_cast (sum_M_le (19 * m) m N).trans (by linarith)
  refine (sum_card_leaves_le lay W).trans ?_
  rw [← saving_eq_D_rpow]
  calc saving m
          * ((2 : ℝ) ^ m * (W.card : ℝ) + 2 * ((∑ _T ∈ tiles (19 * m) m N, M (19 * m) m : ℕ) : ℝ))
      ≤ saving m * ((N : ℝ) ^ 2 + 2 * (16 * (N : ℝ) ^ 2)) := by gcongr
    _ = 33 * saving m * (N : ℝ) ^ 2 := by ring

/-- Lemma 10 summed over the tiles: the total size of the sets handled by the pruned recursions is
at most `L + 1` times the total number of leaves. -/
private theorem sum_totalSize_le {m N : ℕ} (lay : Layout (19 * m) m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (W : Finset (Fin N × Fin N)) :
    ((∑ T ∈ tiles (19 * m) m N,
        Pruned.totalSize (encodingL (bandArrayL lay X T.1)) (encodingR (bandArrayR lay Y T.2))
          (wantedStrings lay W T.1 T.2) : ℕ) : ℝ)
      ≤ ((19 * m + 1 : ℕ) : ℝ)
        * ((∑ T ∈ tiles (19 * m) m N, (leaves (wantedStrings lay W T.1 T.2)).card : ℕ) : ℝ) := by
  have h : ∑ T ∈ tiles (19 * m) m N,
        Pruned.totalSize (encodingL (bandArrayL lay X T.1)) (encodingR (bandArrayR lay Y T.2))
          (wantedStrings lay W T.1 T.2)
      ≤ (19 * m + 1) * ∑ T ∈ tiles (19 * m) m N, (leaves (wantedStrings lay W T.1 T.2)).card := by
    rw [mul_sum]
    exact sum_le_sum fun T _ => Pruned.totalSize_le _ _ _
  exact_mod_cast h

/-- At `L = 19 * m`, assume `D m ^ 18 ≤ N` and `W.card * 2 ^ m ≤ N ^ 2`. Summing
`Pruned.totalSize` over all tiles gives at most `(19 * m + 1) * (33 * D^(-1/18) * N²)`,
where `D = D m` and `N` is the original dimension. The quantity sums request-set
cardinalities through the pruned recursions; it is not an instruction count. -/
theorem total_passed_sets_le {m N : ℕ} (lay : Layout (19 * m) m) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (W : Finset (Fin N × Fin N)) (hN : D m ^ 18 ≤ N)
    (hW : W.card * 2 ^ m ≤ N ^ 2) :
    ((∑ T ∈ tiles (19 * m) m N,
        Pruned.totalSize (encodingL (bandArrayL lay X T.1)) (encodingR (bandArrayR lay Y T.2))
          (wantedStrings lay W T.1 T.2) : ℕ) : ℝ)
      ≤ ((19 * m + 1 : ℕ) : ℝ) * (33 * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2) :=
  (sum_totalSize_le lay X Y W).trans
    (mul_le_mul_of_nonneg_left (total_leaves_le lay W hN hW) (Nat.cast_nonneg _))

/-! ## Magnitudes of specified integer values and auxiliary counts -/

/-! ### Auxiliary finite counts -/

/-- `2^{m/9} ≤ 2^m`. -/
private theorem two_rpow_ninth_le (m : ℕ) : (2 : ℝ) ^ ((m : ℝ) / 9) ≤ (2 : ℝ) ^ m := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) m])

/-- A number that is at least `2^{m/9}` is at least 1 after multiplication by `2^{-m/9}`. -/
private theorem one_le_saving_mul {m : ℕ} {x : ℝ} (hx : (2 : ℝ) ^ ((m : ℝ) / 9) ≤ x) :
    1 ≤ saving m * x :=
  saving_mul_two_rpow m ▸ mul_le_mul_of_nonneg_left hx (saving_pos m).le

/-- When `D m ^ 18 ≤ N`, the number `K (19 * m) m` of size-`m` level sets is at most `N`. -/
theorem K_le_of_D_pow_le (m N : ℕ) (hN : D m ^ 18 ≤ N) : K (19 * m) m ≤ N :=
  (Nat.le_mul_of_pos_right _ (N0_pos _ _)).trans (K_mul_N0_le m N hN)

/-- For `m ≤ L`, the tile count multiplied by `N0 L m` is at most four times the square of the
padded dimension `padN L m N`. -/
theorem card_tiles_mul_N0_le {L m : ℕ} (hmL : m ≤ L) (N : ℕ) :
    (tiles L m N).card * N0 L m ≤ 4 * padN L m N ^ 2 := by
  -- `N₀ ≤ K N₀² = M`, and there are at most `4N²/M` tiles.
  refine le_trans (Nat.mul_le_mul_left _ ?_) (card_tiles_mul_M_le L m N)
  calc N0 L m = 1 * N0 L m ^ 1 := by ring
    _ ≤ K L m * N0 L m ^ 2 :=
        Nat.mul_le_mul (Nat.choose_pos hmL) (Nat.pow_le_pow_right (N0_pos L m) (by norm_num))

/-- The size condition `D m ^ 18 ≤ N` implies the real bound `2 ^ (m / 9) ≤ N`. -/
theorem two_rpow_le_of_D_pow_le (m N : ℕ) (hN : D m ^ 18 ≤ N) :
    (2 : ℝ) ^ ((m : ℝ) / 9) ≤ (N : ℝ) :=
  (two_rpow_ninth_le m).trans
    (by exact_mod_cast ((by nat_log : 2 ^ m ≤ (4 ^ m) ^ 18).trans hN))

/-- At `L = 19 * m`, the outer dimension is at least the real power `2 ^ (m / 9)`. -/
theorem two_rpow_le_N0 (m : ℕ) : (2 : ℝ) ^ ((m : ℝ) / 9) ≤ (N0 (19 * m) m : ℝ) :=
  (two_rpow_ninth_le m).trans
    (by exact_mod_cast (by nat_log : 2 ^ m ≤ 3 ^ (19 * m - m)))

/-- The three counts of the remaining minutiae (Section 2.4.4), one by one: the subsets in the
table, the tiles, and the positions of `W`. -/
private theorem minutiae_parts (m N : ℕ) (W : Finset (Fin N × Fin N)) (hN : D m ^ 18 ≤ N)
    (hW : W.card * 2 ^ m ≤ N ^ 2) :
    (K (19 * m) m : ℝ) ≤ saving m * (N : ℝ) ^ 2
      ∧ ((tiles (19 * m) m N).card : ℝ) ≤ 4 * saving m * (padN (19 * m) m N : ℝ) ^ 2
      ∧ (W.card : ℝ) ≤ saving m * (N : ℝ) ^ 2 := by
  have hc := saving_pos m
  refine ⟨?_, ?_, ?_⟩
  · -- The subsets in the table: `K ≤ N ≤ 2^{-m/9} N²`.
    calc (K (19 * m) m : ℝ) ≤ N := mod_cast K_le_of_D_pow_le m N hN
      _ ≤ saving m * N * N :=
          le_mul_of_one_le_left N.cast_nonneg (one_le_saving_mul (two_rpow_le_of_D_pow_le m N hN))
      _ = saving m * (N : ℝ) ^ 2 := by ring
  · -- The tiles: at most `4N²/N₀ ≤ 4 · 2^{-m/9} N²`.
    have hT : ((tiles (19 * m) m N).card : ℝ) * N0 (19 * m) m
        ≤ 4 * (padN (19 * m) m N : ℝ) ^ 2 :=
      mod_cast card_tiles_mul_N0_le (show m ≤ 19 * m by omega) N
    calc ((tiles (19 * m) m N).card : ℝ)
        ≤ (tiles (19 * m) m N).card * (saving m * N0 (19 * m) m) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_saving_mul (two_rpow_le_N0 m))
      _ = saving m * ((tiles (19 * m) m N).card * N0 (19 * m) m) := by ring
      _ ≤ saving m * (4 * (padN (19 * m) m N : ℝ) ^ 2) := by gcongr
      _ = 4 * saving m * (padN (19 * m) m N : ℝ) ^ 2 := by ring
  · -- The positions: `|W| ≤ 2^{-m} N² ≤ 2^{-m/9} N²`.
    have hW' : (W.card : ℝ) * (2 : ℝ) ^ m ≤ (N : ℝ) ^ 2 := mod_cast hW
    calc (W.card : ℝ) = saving m * (W.card * (2 : ℝ) ^ ((m : ℝ) / 9)) := by
          rw [mul_left_comm, saving_mul_two_rpow, mul_one]
      _ ≤ saving m * (W.card * (2 : ℝ) ^ m) := by
          gcongr
          exact two_rpow_ninth_le m
      _ ≤ saving m * (N : ℝ) ^ 2 := by gcongr

/-- At `L = 19 * m`, the sum of `K L m`, the tile count and `W.card` is at most `18 *
D^(-1/18) * N²`, where `D = D m` and `N` is the original matrix dimension. The hypotheses
are `D m ^ 18 ≤ N` and `W.card * 2 ^ m ≤ N ^ 2`. This counts finite objects; it does not
count operations on them. -/
theorem minutiae_total_le (m N : ℕ) (W : Finset (Fin N × Fin N)) (hN : D m ^ 18 ≤ N)
    (hW : W.card * 2 ^ m ≤ N ^ 2) :
    ((K (19 * m) m + (tiles (19 * m) m N).card + W.card : ℕ) : ℝ)
      ≤ 18 * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 := by
  obtain ⟨hK, hT, hW'⟩ := minutiae_parts m N W hN hW
  have hc := saving_pos m
  have hpad : (padN (19 * m) m N : ℝ) ≤ 2 * (N : ℝ) :=
    mod_cast padN_le_two_mul_of_D_pow_le m N hN
  have hsq : saving m * (padN (19 * m) m N : ℝ) ^ 2 ≤ saving m * (2 * (N : ℝ)) ^ 2 := by gcongr
  rw [← saving_eq_D_rpow]
  -- `K + |tiles| + |W| ≤ c N² + 4 c (2N)² + c N² = 18 c N²` with `c = 2^{-m/9}`.
  cast_linarith only [hK, hT, hW', hsq]

/-! ### Bounds on specified integer values -/

/-- The subsets in the table are distinct (Section 2.3.4), so a sum over the table that selects the
subset `Q` is one of its terms or 0. -/
private theorem sum_table_eq_zero_or {L m : ℕ} {A : Type*} [AddCommMonoid A] (lay : Layout L m)
    (F : Fin (K0 L m) × Fin (K0 L m) → A) (Q : Finset (Fin L)) :
    (∑ gh, if lay.table gh = Q then F gh else 0) = 0
      ∨ ∃ gh, (∑ gh', if lay.table gh' = Q then F gh' else 0) = F gh := by
  by_cases hQ : ∃ gh, lay.table gh = Q
  · obtain ⟨gh, rfl⟩ := hQ
    exact .inr ⟨gh, by simp [lay.table_injective.eq_iff]⟩
  · exact .inl (sum_eq_zero fun gh _ => ite_eq_right (not_exists.mp hQ gh))

/-- A nonnegative bound `A` on the absolute values of all entries of `X` also bounds every
value of its left band arrays, for every band index. Zero padding and unused strings are
included; `0 ≤ A` remains required when `N = 0`. -/
theorem abs_bandArrayL_le {L m N : ℕ} (lay : Layout L m) {X : Matrix (Fin N) (Fin (D m)) ℤ} {A : ℤ}
    (hA : 0 ≤ A) (hX : ∀ I k, |X I k| ≤ A) (β : ℕ) (u : LeftStr L) :
    |bandArrayL lay X β u| ≤ A := by
  unfold bandArrayL arrayL bandFamilyL
  split_ifs
  · rcases sum_table_eq_zero_or lay (fun gh => rowBlock lay X (β * K0 L m + gh.1)) (innerSetL u)
      with hzero | ⟨gh, hgh⟩
    · rw [hzero]
      simpa using hA
    · rw [hgh, rowBlock, padRows]
      split_ifs
      · exact hX _ _
      · simpa using hA
  · simpa using hA

/-- A nonnegative bound `B` on the absolute values of all entries of `Y` also bounds every
value of its right band arrays, for every band index. Zero padding and unused strings are
included; `0 ≤ B` remains required when `N = 0`. -/
theorem abs_bandArrayR_le {L m N : ℕ} (lay : Layout L m) {Y : Matrix (Fin (D m)) (Fin N) ℤ} {B : ℤ}
    (hB : 0 ≤ B) (hY : ∀ k J, |Y k J| ≤ B) (β : ℕ) (v : RightStr L) :
    |bandArrayR lay Y β v| ≤ B := by
  unfold bandArrayR arrayR bandFamilyR
  split_ifs
  · rcases sum_table_eq_zero_or lay (fun gh => colBlock lay Y (β * K0 L m + gh.2)) (innerSetR v)
      with hzero | ⟨gh, hgh⟩
    · rw [hzero]
      simpa using hB
    · rw [hgh, colBlock, padCols]
      split_ifs
      · exact hY _ _
      · simpa using hB
  · simpa using hB

/-- If every coefficient has absolute value at most one and every array entry has absolute
value at most `A`, then an encoded value has absolute value at most the array index type's
cardinality times `A`. This bounds the value of the finite sum defining `encodeWith`. -/
theorem abs_encodeWith_le {α : Type} [Fintype α] {c : Term → α → ℤ} (hc : ∀ lam s, |c lam s| ≤ 1)
    {L : ℕ} {a : (Fin L → α) → ℤ} {A : ℤ} (ha : ∀ u, |a u| ≤ A) (τ : Leaf L) :
    |encodeWith c τ a| ≤ Fintype.card (Fin L → α) * A := by
  simpa only [encodeWith, mul_comm, card_univ] using
    abs_sum_mul_le univ (c := fun u => ∏ ℓ, c (τ ℓ) (u ℓ))
      (fun u _ => abs_prod_le_one _ fun _ _ => hc _ _) fun u _ => ha u

/-- An absolute bound `A` on the left array entries gives the bound `7 ^ L * A` on each value
of `encodingL`. -/
theorem abs_encodingL_le {L : ℕ} {a : LeftStr L → ℤ} {A : ℤ} (ha : ∀ u, |a u| ≤ A) (τ : Leaf L) :
    |encodingL a τ| ≤ 7 ^ L * A := by
  exact_mod_cast card_leftStr L ▸ abs_encodeWith_le abs_phi_le_one ha τ

/-- An absolute bound `B` on the right array entries gives the bound `7 ^ L * B` on each value
of `encodingR`. -/
theorem abs_encodingR_le {L : ℕ} {b : RightStr L → ℤ} {B : ℤ} (hb : ∀ v, |b v| ≤ B) (τ : Leaf L) :
    |encodingR b τ| ≤ 7 ^ L * B := by
  exact_mod_cast card_rightStr L ▸ abs_encodeWith_le abs_psi_le_one hb τ

/-- If `encA` and `encB` are bounded in absolute value by `A` and `B`, every value returned by
`Pruned.result` is bounded by `10 ^ n * (A * B)`. This holds for every request set `S` and
output string `w`, including unrequested strings, whose returned value is zero. It bounds
the specified mathematical result, not native scratch states or machine word width. -/
theorem Pruned.abs_result_le {n : ℕ} (encA encB : Leaf n → ℤ) (A B : ℤ) (hA : ∀ τ, |encA τ| ≤ A)
    (hB : ∀ τ, |encB τ| ≤ B) (S : Finset (OutStr n)) (w : OutStr n) :
    |Pruned.result n encA encB S w| ≤ 10 ^ n * (A * B) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA fun _ => Term.P0)
  have hAB : 0 ≤ A * B := mul_nonneg hA0 ((abs_nonneg _).trans (hB fun _ => Term.P0))
  -- The value is 0, or the sum over some of the `10^n` leaves of the product of the two numbers
  -- looked up there.
  rw [Pruned.result_eq_piecewise_sum]
  simp only [Finset.piecewise]
  split_ifs
  · calc |∑ τ : Leaf n with Leaf.Contributes τ w, encA τ * encB τ|
        ≤ (univ.filter fun τ : Leaf n => Leaf.Contributes τ w).card * (A * B) :=
          abs_sum_le_card_mul _ fun τ _ =>
            (abs_mul _ _).trans_le (mul_le_mul (hA τ) (hB τ) (abs_nonneg _) hA0)
      _ ≤ 10 ^ n * (A * B) := by
          gcongr
          exact_mod_cast (card_le_univ _).trans_eq (card_vertex n)
  · simpa only [Pi.zero_apply, abs_zero] using mul_nonneg (by positivity) hAB

/-- Under `D m ^ 18 ≤ N`, the number `10 ^ (19 * m)` of leaf indices is at most `N ^ 2`. -/
theorem ten_pow_le_sq (m N : ℕ) (hN : D m ^ 18 ≤ N) : 10 ^ (19 * m) ≤ N ^ 2 := by
  -- `N₀ ≤ K N₀ ≤ N` and `2^{-m/9} ≤ 1`, so equation (6) gives `10^L ≤ N N₀ ≤ N²`.
  have hN0 : (N0 (19 * m) m : ℝ) ≤ N :=
    mod_cast (Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))).trans (K_mul_N0_le m N hN)
  have hc := saving_le_one m
  have hreal : (10 : ℝ) ^ (19 * m) ≤ (N : ℝ) ^ 2 :=
    calc (10 : ℝ) ^ (19 * m) ≤ saving m * N * N0 (19 * m) m := encoding_size_le m N hN
      _ ≤ 1 * N * N := by gcongr
      _ = (N : ℝ) ^ 2 := by ring
  exact_mod_cast hreal

end Cslib.Algorithms.MatrixMultiplication.Schonhage
