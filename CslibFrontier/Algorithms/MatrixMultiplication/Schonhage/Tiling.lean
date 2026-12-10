/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Levels
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

/-!
# Padding, tiling correctness, guarded band bounds and deterministic mask tables

Proves padding and tiling correctness for arbitrary `Layout L m`, establishes elementary band-size
and guarded addressing bounds, constructs the deterministic binary-mask `MaskTable.layout` by
ordering size-`m` level sets numerically, and defines the digit-packing recurrence
`QueryDigits.pack` for wanted outputs.

## Main definitions

* `MaskTable.maskSet`, `MaskTable.maskCode`: explicit binary masks and level sets.
* `MaskTable.population`: the truncated binary population count computed by division loops.
* `MaskTable.validMasks`, `MaskTable.layout`: size-`m` masks and the deterministic `Layout`.
* `QueryDigits.pack`: the arithmetic recurrence computed by the native query encoder.

## Main results

* `nonempty_layout`: valid layouts exist whenever `m ≤ L`.
* `Full.bandArray_eq_mul`: product entries as `Full.result` values of band arrays.
* `outStrOfPos_injective`: positions in a tile have distinct output strings.
* `bandSize_le_seven_pow`, `band_position_bounds`: guarded band-addressing bounds.
* `MaskTable.card_validMasks`: exactly `L.choose m` valid masks exist.
* `QueryDigits.pack_lt`: the packed word occupies at most the original number of digits.

## References

Adapted selectively from [AlmanWilliams2026, Section 2] and
[Anthropic's pinned formal source](https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Sec2).
Source pin: `16a5ce41304fcdaea4e0be7c132e1c361dc26da5`. The deterministic mask table, guarded band
bounds and digit-packing recurrence are original implementation mathematics. These are finite
mathematical counts and identities; they give no native program or instruction-cost certificate.
-/

public section

open Finset

namespace Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ## Padding and tiling correctness -/

/-! ### The numbers -/

/-- The square of the natural square root `K0 L m` is at most `K L m`. -/
theorem K0_sq_le_K (L m : ℕ) : K0 L m ^ 2 ≤ K L m :=
  Nat.sqrt_le' _

/-- The binomial count `K L m` is at most four times `K0 L m ^ 2`. -/
theorem K_le_four_mul_K0_sq (L m : ℕ) : K L m ≤ 4 * K0 L m ^ 2 := by
  have hlt : K L m < (K0 L m + 1) ^ 2 := Nat.lt_succ_sqrt' _
  rcases Nat.eq_zero_or_pos (K0 L m) with h0 | h0
  · rw [h0] at hlt ⊢
    omega
  · calc K L m ≤ (K0 L m + 1) ^ 2 := hlt.le
      _ ≤ (2 * K0 L m) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * K0 L m ^ 2 := by ring

/-- A band has at least one row. -/
theorem bandSize_pos {L m : ℕ} (hmL : m ≤ L) : 0 < bandSize L m :=
  Nat.mul_pos (K0_pos hmL) (N0_pos L m)

/-- The padded dimension is a multiple of the band size. -/
theorem bandSize_dvd_padN (L m N : ℕ) : bandSize L m ∣ padN L m N :=
  Dvd.intro_left _ rfl

/-- For `m ≤ L`, padding covers all `N` original positions. The parameter condition ensures a
positive band size. -/
theorem le_padN {L m : ℕ} (hmL : m ≤ L) (N : ℕ) : N ≤ padN L m N := by
  have h := Nat.lt_div_mul_add (a := N + bandSize L m - 1) (bandSize_pos hmL)
  unfold padN numBands
  omega

/-- For `m ≤ L`, the padded dimension is strictly less than `N + bandSize L m`, including `N =
0`. -/
theorem padN_lt_add_bandSize {L m : ℕ} (hmL : m ≤ L) (N : ℕ) :
    padN L m N < N + bandSize L m := by
  have h := Nat.div_mul_le_self (N + bandSize L m - 1) (bandSize L m)
  have hb := bandSize_pos hmL
  unfold padN numBands
  omega

/-- If the band size is at most `N`, the padded dimension is at most `2 * N`. -/
theorem padN_le_two_mul (L m N : ℕ) (hN : K0 L m * N0 L m ≤ N) : padN L m N ≤ 2 * N := by
  rcases Nat.lt_or_ge L m with hLm | hmL
  · -- for `m > L` there are no subsets, `K₀ = 0`, and the padded size is 0
    have hK : K0 L m = 0 := by simp [K0, K, Nat.choose_eq_zero_of_lt hLm]
    simp [padN, bandSize, hK]
  · have h := padN_lt_add_bandSize hmL N
    have hN' : bandSize L m ≤ N := hN
    omega

/-- The number of tiles is the square of the number of bands. -/
theorem card_tiles (L m N : ℕ) : (tiles L m N).card = numBands L m N ^ 2 := by
  simp [tiles, sq]

/-- The tile count multiplied by `M L m` is at most `4 * padN L m N ^ 2`. The bound is stated
without division and requires no positivity hypothesis. -/
theorem card_tiles_mul_M_le (L m N : ℕ) : (tiles L m N).card * M L m ≤ 4 * padN L m N ^ 2 := by
  rw [card_tiles]
  calc numBands L m N ^ 2 * M L m
      = numBands L m N ^ 2 * N0 L m ^ 2 * K L m := by unfold M; ring
    _ ≤ numBands L m N ^ 2 * N0 L m ^ 2 * (4 * K0 L m ^ 2) :=
        Nat.mul_le_mul_left _ (K_le_four_mul_K0_sq L m)
    _ = 4 * padN L m N ^ 2 := by unfold padN bandSize; ring

/-! ### The table of subsets and the matrices of a tile -/

/-- Indexing data `Layout L m` exist for every `m ≤ L`, including `m = 0`. -/
theorem nonempty_layout {L m : ℕ} (hmL : m ≤ L) : Nonempty (Layout L m) := by
  have hcard : Fintype.card (Fin (K0 L m) × Fin (K0 L m))
      ≤ Fintype.card {Q : Finset (Fin L) // Q.card = m} := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, card_subsets_eq_K, ← sq]
    exact K0_sq_le_K L m
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨{ hmL := hmL
           rowIdx := (Fintype.equivFinOfCardEq (card_outerStr L m)).symm
           colIdx := (Fintype.equivFinOfCardEq (card_outerStr L m)).symm
           innerIdx := (Fintype.equivFinOfCardEq (card_innerStr m)).symm
           table := fun gh => (e gh).val
           table_card := fun gh => (e gh).property
           table_injective := fun _ _ h => e.injective (Subtype.ext h) }⟩

/-- The subsets in the table are distinct, so a sum over the table that selects the subset of the
block product `gh` has one term. -/
private theorem sum_table_eq {L m : ℕ} {A : Type*} [AddCommMonoid A] (lay : Layout L m)
    (F : Fin (K0 L m) × Fin (K0 L m) → A) (gh : Fin (K0 L m) × Fin (K0 L m)) :
    (∑ gh', if lay.table gh' = lay.table gh then F gh' else 0) = F gh := by
  simp [lay.table_injective.eq_iff]

/-- At the table entry `(g, h)`, the left family selects row block `β * K0 L m + g`. -/
@[simp]
theorem bandFamilyL_table {L m N : ℕ} (lay : Layout L m) (X : Matrix (Fin N) (Fin (D m)) ℤ) (β : ℕ)
    (g h : Fin (K0 L m)) :
    bandFamilyL lay X β (lay.table (g, h)) = rowBlock lay X (β * K0 L m + g) :=
  sum_table_eq lay _ (g, h)

/-- The matrix `Y_Q` of the block product in position `(g, h)` is the `h`-th column block of the
column band. -/
@[simp]
theorem bandFamilyR_table {L m N : ℕ} (lay : Layout L m) (Y : Matrix (Fin (D m)) (Fin N) ℤ) (β : ℕ)
    (g h : Fin (K0 L m)) :
    bandFamilyR lay Y β (lay.table (g, h)) = colBlock lay Y (β * K0 L m + h) :=
  sum_table_eq lay _ (g, h)

/-- The left family is zero at any level set outside the table image. -/
theorem bandFamilyL_eq_zero {L m N : ℕ} (lay : Layout L m) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (β : ℕ) {Q : Finset (Fin L)} (hQ : ∀ gh, lay.table gh ≠ Q) : bandFamilyL lay X β Q = 0 :=
  sum_eq_zero fun gh _ => ite_eq_right (hQ gh)

/-- The right family is zero at any level set outside the table image. -/
theorem bandFamilyR_eq_zero {L m N : ℕ} (lay : Layout L m) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (β : ℕ) {Q : Finset (Fin L)} (hQ : ∀ gh, lay.table gh ≠ Q) : bandFamilyR lay Y β Q = 0 :=
  sum_eq_zero fun gh _ => ite_eq_right (hQ gh)

/-! ### Product identities for tile arrays -/

/-- For the band arrays of tile `(β, β')`, `Full.result` at the output string for table entry
`(g, h)` equals the product entry of row block `β * K0 L m + g` and column block `β' * K0
L m + h`. -/
theorem Full.bandArray_eq_block_mul {L m N : ℕ} (lay : Layout L m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ) (β β' : ℕ)
    (g h : Fin (K0 L m)) (r c : OuterStr L m) :
    Full.result L (bandArrayL lay X β) (bandArrayR lay Y β')
        (outStrOf (lay.table (g, h)) (lay.table_card (g, h)) r c)
      = (rowBlock lay X (β * K0 L m + g) * colBlock lay Y (β' * K0 L m + h)) r c := by
  rw [bandArrayL, bandArrayR, Full.arrays_eq_mul, bandFamilyL_table, bandFamilyR_table]

/-- A row (or column) is recovered from its band, the position of its block in the band and its
position in the block. -/
private theorem position_decomp {L m : ℕ} (lay : Layout L m) (I : ℕ) :
    (bandOf L m I * K0 L m + (blockOf lay I : ℕ)) * N0 L m + (offsetOf L m I : ℕ) = I := by
  have hband : bandOf L m I = I / N0 L m / K0 L m := by
    rw [bandOf, bandSize, Nat.mul_comm, Nat.div_div_eq_div_mul]
  have hblock : bandOf L m I * K0 L m + (blockOf lay I : ℕ) = I / N0 L m := by
    rw [hband]
    exact Nat.div_add_mod' _ _
  rw [hblock]
  exact Nat.div_add_mod' _ _

/-- The band arrays for the tile containing an original position `(I, J)` give `Full.result`
equal to `(X * Y) I J` at `outStrOfPos lay I J`. The matrices may have arbitrary signed
integer entries. -/
theorem Full.bandArray_eq_mul {L m N : ℕ} (lay : Layout L m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ) (I J : Fin N) :
    Full.result L (bandArrayL lay X (bandOf L m I)) (bandArrayR lay Y (bandOf L m J)) (outStrOfPos
      lay I J)
      = (X * Y) I J := by
  unfold outStrOfPos
  rw [Full.bandArray_eq_block_mul, Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp lay.innerIdx]
  -- Both sides are sums over the `D` inner indices; the summands agree because row `I` is recovered
  -- from its band, block and place in the block, and likewise column `J`.
  refine sum_congr rfl fun k _ => ?_
  simp only [rowBlock, colBlock, Equiv.symm_apply_apply, position_decomp, padRows, padCols,
    I.isLt, J.isLt, dite_eq_left, Fin.eta]

/-- At the output string of an original position `(I, J)`, the bilinear product of its two
band arrays equals `(X * Y) I J`. -/
theorem bilinearProduct_bandArray_eq_mul {L m N : ℕ} (lay : Layout L m) (X : Matrix (Fin N) (Fin
  (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (I J : Fin N) :
    bilinearProduct (bandArrayL lay X (bandOf L m I)) (bandArrayR lay Y (bandOf L m J))
      (outStrOfPos lay I J)
      = (X * Y) I J := by
  rw [← Full.result_eq_bilinearProduct]
  exact Full.bandArray_eq_mul lay X Y I J

/-- For `m ≤ L`, any index `I < N` has band index below `numBands L m N`. -/
theorem bandOf_lt_numBands {L m : ℕ} (hmL : m ≤ L) (N I : ℕ) (hI : I < N) :
    bandOf L m I < numBands L m N := by
  rw [bandOf, Nat.div_lt_iff_lt_mul (bandSize_pos hmL)]
  exact hI.trans_le (le_padN hmL N)

/-! ### The output string of a position -/

/-- The inner set of a position's output string is the table entry indexed by its two
within-band block indices. -/
theorem innerSetO_outStrOfPos {L m : ℕ} (lay : Layout L m) (I J : ℕ) :
    innerSetO (outStrOfPos lay I J) = lay.table (blockOf lay I, blockOf lay J) :=
  innerSetO_outStrOf _ _ _ _

/-- The inner set of the output string of a position has exactly `m` elements. -/
theorem card_innerSetO_outStrOfPos {L m : ℕ} (lay : Layout L m) (I J : ℕ) :
    (innerSetO (outStrOfPos lay I J)).card = m :=
  innerSetO_outStrOfPos lay I J ▸ lay.table_card _

/-- Within a fixed pair of row and column bands, equality of output strings implies equality
of both natural-number position indices. -/
theorem outStrOfPos_injective {L m : ℕ} (lay : Layout L m) (I J I' J' : ℕ)
    (hI : bandOf L m I = bandOf L m I') (hJ : bandOf L m J = bandOf L m J')
    (h : outStrOfPos lay I J = outStrOfPos lay I' J') : I = I' ∧ J = J' := by
  -- The two strings have the same inner set, row and column; so the two positions lie in the same
  -- block product and at the same place in it.
  obtain ⟨hQ, hr, hc⟩ := outStrOf_inj.mp h
  obtain ⟨hblockI, hblockJ⟩ := Prod.mk.inj (lay.table_injective hQ)
  constructor
  · rw [← position_decomp lay I, ← position_decomp lay I', hI, hblockI,
      lay.rowIdx.injective hr]
  · rw [← position_decomp lay J, ← position_decomp lay J', hJ, hblockJ,
      lay.colIdx.injective hc]

/-! ## Bounds for guarded band addressing -/

private theorem mul_add_lt_mul {a b c d : ℕ} (ha : a < b) (hc : c < d) :
    a * d + c < b * d := by
  have h := Nat.mul_le_mul_right d (Nat.succ_le_of_lt ha)
  rw [Nat.succ_mul] at h; omega

/-- The entire band dimension is bounded by the flat tensor input dimension. -/
theorem bandSize_le_seven_pow (L m : ℕ) : bandSize L m ≤ 7 ^ L := by
  have hK : K0 L m ≤ 2 ^ L := (Nat.sqrt_le_self _).trans (Nat.choose_le_two_pow _ _)
  have hN : N0 L m ≤ 3 ^ L := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  calc bandSize L m ≤ 2 ^ L * 3 ^ L := Nat.mul_le_mul hK hN
    _ = 6 ^ L := by rw [← Nat.mul_pow]
    _ ≤ 7 ^ L := Nat.pow_le_pow_left (by decide) _

/-- Even the last padded band has small block arithmetic. This bound precedes the `r<N`
guard; it does not assert that a padded row/column is a real matrix position. -/
theorem band_position_bounds {L m N β q o : ℕ} (hβ : β < numBands L m N)
    (hq : q < K0 L m) (ho : o < N0 L m) :
    β * K0 L m < N + 7 ^ L ∧
      β * K0 L m + q < N + 7 ^ L ∧
      (β * K0 L m + q) * N0 L m < N + 7 ^ L ∧
      (β * K0 L m + q) * N0 L m + o < N + 7 ^ L := by
  have hr : (β * K0 L m + q) * N0 L m + o < numBands L m N * bandSize L m := by
    rw [bandSize, ← Nat.mul_assoc]
    exact mul_add_lt_mul (mul_add_lt_mul hβ hq) ho
  have hpad : numBands L m N * bandSize L m ≤ N + bandSize L m - 1 :=
    Nat.div_mul_le_self _ _
  have hsize := bandSize_le_seven_pow L m
  have hblock : β * K0 L m + q ≤ (β * K0 L m + q) * N0 L m :=
    Nat.le_mul_of_pos_right _ (N0_pos L m)
  omega

/-- Nonempty matrices need at least one shared band. -/
theorem numBands_pos {L m N : ℕ} (hm : m ≤ L) (hN : 0 < N) : 0 < numBands L m N := by
  have hb : 0 < bandSize L m := Nat.mul_pos (K0_pos hm) (N0_pos L m)
  exact Nat.div_pos (by omega) hb

/-- A full band's original matrix entries fit within one encoding-sized block. This bound
is valid for every `m≤L`, without the thin-regime specialization. -/
theorem bandSize_mul_D_le_ten_pow {L m : ℕ} (hm : m ≤ L) :
    bandSize L m * D m ≤ 10 ^ L := by
  have hK : K0 L m ≤ 2 ^ L := (Nat.sqrt_le_self _).trans (Nat.choose_le_two_pow _ _)
  have hN : N0 L m ≤ 4 ^ (L - m) := Nat.pow_le_pow_left (by decide) _
  calc bandSize L m * D m ≤ (2 ^ L * 4 ^ (L - m)) * 4 ^ m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hK hN)
    _ = 8 ^ L := by
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hm, ← Nat.mul_pow]
    _ ≤ 10 ^ L := Nat.pow_le_pow_left (by decide) _

/-- All original matrix entries are dominated by the shared band catalogue size; this
charges input copying/restoration without a separate thin-regime estimate. -/
theorem matrix_entries_le_band_encodings {L m : ℕ} (hm : m ≤ L) (N : ℕ) :
    N * D m ≤ numBands L m N * 10 ^ L := by
  calc N * D m ≤ padN L m N * D m := Nat.mul_le_mul_right _ (le_padN hm N)
    _ = numBands L m N * (bandSize L m * D m) := by rw [padN, Nat.mul_assoc]
    _ ≤ numBands L m N * 10 ^ L := Nat.mul_le_mul_left _ (bandSize_mul_D_le_ten_pow hm)

/-- For nonempty matrices, table initialization and the original matrix input are all
dominated by a constant times the shared encoding entry count. -/
theorem preparation_shape_le {L m N : ℕ} (hm : m ≤ L) (hN : 0 < N) :
    1 + N * D m + 2 ^ L + 2 * numBands L m N * 10 ^ L ≤
      5 * (numBands L m N * 10 ^ L) := by
  have hinput := matrix_entries_le_band_encodings hm N
  have hmask : 2 ^ L ≤ 10 ^ L := Nat.pow_le_pow_left (by decide) _
  have hpos : 1 ≤ 10 ^ L := Nat.one_le_pow L 10 (by decide)
  have hbands : 10 ^ L ≤ numBands L m N * 10 ^ L :=
    Nat.le_mul_of_pos_left _ (numBands_pos hm hN)
  rw [Nat.mul_assoc]; omega

end Cslib.Algorithms.MatrixMultiplication.Schonhage

end

@[expose] public section

namespace Cslib.Algorithms.MatrixMultiplication.Schonhage.MaskTable

open Finset

/-! ## Deterministic mask tables for matrix bands -/

/-- The set of levels whose binary digit is one. -/
def maskSet {L : ℕ} (a : Fin (2 ^ L)) : Finset (Fin L) :=
  univ.filter fun i => finFunctionFinEquiv.symm a i = (1 : Fin 2)

/-- The integer mask of a finite level set, with level zero least significant. -/
def maskCode {L : ℕ} (Q : Finset (Fin L)) : Fin (2 ^ L) :=
  finFunctionFinEquiv fun i => if i ∈ Q then (1 : Fin 2) else 0

/-- Decoding the explicitly numbered mask recovers the original set. -/
theorem maskSet_maskCode {L : ℕ} (Q : Finset (Fin L)) : maskSet (maskCode Q) = Q := by
  ext i
  simp [maskSet, maskCode]

/-- Encoding a decoded bounded mask recovers the original integer. -/
theorem maskCode_maskSet {L : ℕ} (a : Fin (2 ^ L)) : maskCode (maskSet a) = a := by
  apply finFunctionFinEquiv.symm.injective
  funext i
  simp only [maskCode, Equiv.symm_apply_apply, maskSet, mem_filter, mem_univ, true_and]
  have h := (finFunctionFinEquiv.symm a i).isLt
  split <;> apply Fin.ext <;> simp_all only [Fin.ext_iff, Fin.val_one, Fin.val_zero]
  omega

/-- Binary-mask numbering is an explicit bijection, not a chosen enumeration. -/
def maskEquiv (L : ℕ) : Fin (2 ^ L) ≃ Finset (Fin L) where
  toFun := maskSet
  invFun := maskCode
  left_inv := maskCode_maskSet
  right_inv := maskSet_maskCode

/-- Number of one digits among exactly the first `L` binary digits. -/
def population (L a : ℕ) : ℕ := ∑ i : Fin L, a / 2 ^ i.val % 2

/-- A zero-depth scan has population zero. -/
theorem population_zero (a : ℕ) : population 0 a = 0 := by simp [population]

/-- One native remainder/division step removes the lowest digit. -/
theorem population_succ (L a : ℕ) :
    population (L + 1) a = a % 2 + population L (a / 2) := by
  simp only [population, Fin.sum_univ_succ, Fin.val_zero, pow_zero, Nat.div_one,
    Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]

/-- There are at most `L` one digits, even for an unbounded natural argument. -/
theorem population_le (L a : ℕ) : population L a ≤ L :=
  (sum_le_sum fun _ _ => Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))).trans (by simp)

/-- The loop's digit sum is the cardinality of the represented level set. -/
theorem population_eq_card {L : ℕ} (a : Fin (2 ^ L)) :
    population L a.val = (maskSet a).card := by
  rw [maskSet, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have h : (finFunctionFinEquiv.symm a i).val = a.val / 2 ^ i.val % 2 := rfl
  have hb := (finFunctionFinEquiv.symm a i).isLt
  split <;> simp_all only [Fin.ext_iff, Fin.val_one]
  omega

/-- All valid masks, in the ordinary linear order on bounded naturals. -/
def validMasks (L m : ℕ) : Finset (Fin (2 ^ L)) :=
  univ.filter fun a => population L a.val = m

/-- Every size-`m` subset occurs once in the bounded mask scan. -/
theorem card_validMasks (L m : ℕ) : (validMasks L m).card = K L m := by
  calc
    (validMasks L m).card = ((univ : Finset (Fin L)).powersetCard m).card :=
      card_equiv (maskEquiv L) fun a => by simp [validMasks, maskEquiv, population_eq_card]
    _ = K L m := by rw [card_powersetCard, card_univ, Fintype.card_fin]; rfl

/-- Number of valid masks strictly below the scan counter. -/
def prefixCount (L m t : ℕ) : ℕ := ((range t).filter fun a => population L a = m).card

/-- The scan begins without any accepted mask. -/
theorem prefixCount_zero (L m : ℕ) : prefixCount L m 0 = 0 := by simp [prefixCount]

/-- A scan accepts at most one mask in each iteration. -/
theorem prefixCount_le (L m t : ℕ) : prefixCount L m t ≤ t :=
  (card_filter_le _ _).trans (by rw [card_range])

/-- The actual scalar counter update for one mask. -/
theorem prefixCount_succ (L m t : ℕ) :
    prefixCount L m (t + 1) = prefixCount L m t + if population L t = m then 1 else 0 := by
  by_cases h : population L t = m <;> simp [prefixCount, range_add_one, filter_insert, h]

/-- Extending a scan cannot decrease the accepted-mask counter. -/
theorem prefixCount_mono (L m : ℕ) {a b : ℕ} (h : a ≤ b) :
    prefixCount L m a ≤ prefixCount L m b :=
  card_le_card (filter_subset_filter _ (range_mono h))

/-- Earlier valid masks have strictly smaller accepted-mask ranks. -/
theorem prefixCount_lt {L m a b : ℕ} (ha : population L a = m) (hab : a < b) :
    prefixCount L m a < prefixCount L m b := by
  have h := prefixCount_mono L m (Nat.succ_le_of_lt hab)
  rw [prefixCount_succ, ite_eq_left ha] at h; omega

/-- The finite complete scan has exactly the binomial count. -/
theorem prefixCount_full (L m : ℕ) : prefixCount L m (2 ^ L) = K L m := by
  rw [← card_validMasks]
  exact card_bij (fun a ha => (⟨a, mem_range.mp (mem_filter.mp ha).1⟩ : Fin (2 ^ L)))
    (fun _ ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    fun a ha => ⟨a.val, mem_filter.mpr ⟨mem_range.mpr a.isLt, (mem_filter.mp ha).2⟩, rfl⟩

/-- The scalar scan count equals the rank among the bounded valid masks. -/
theorem prefixCount_eq_bounded (L m t : ℕ) (ht : t ≤ 2 ^ L) :
    prefixCount L m t = ((validMasks L m).filter fun a => a.val < t).card :=
  card_bij (fun a ha => (⟨a, (mem_range.mp (mem_filter.mp ha).1).trans_le ht⟩ : Fin (2 ^ L)))
    (fun _ ha => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩,
      mem_range.mp (mem_filter.mp ha).1⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    fun a ha => ⟨a.val, mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp ha).2,
      (mem_filter.mp (mem_filter.mp ha).1).2⟩, rfl⟩

/-- Row-major block-pair rank in the full list of size-`m` masks. -/
def pairRank {L m : ℕ} (gh : Fin (K0 L m) × Fin (K0 L m)) : Fin (K L m) :=
  Fin.castLE (by simpa only [K0] using Nat.sqrt_le (K L m)) (finProdFinEquiv gh)

/-- The selected mask at a block pair is the corresponding mask in increasing order. -/
def selectedMask {L m : ℕ} (gh : Fin (K0 L m) × Fin (K0 L m)) : Fin (2 ^ L) :=
  (validMasks L m).orderEmbOfFin (card_validMasks L m) (pairRank gh)

/-- The computed prefix counter at a selected mask is its row-major block-pair rank. -/
theorem prefixCount_selectedMask {L m : ℕ} (gh : Fin (K0 L m) × Fin (K0 L m)) :
    prefixCount L m (selectedMask gh).val = (pairRank gh).val := by
  rw [prefixCount_eq_bounded _ _ _ (selectedMask gh).isLt.le]
  exact card_filter_lt_orderEmbOfFin (validMasks L m) (card_validMasks L m) (pairRank gh)

/-- The dense inverse-table word: zero for an unselected mask, otherwise rank plus one. -/
def lookup (L m a : ℕ) : ℕ :=
  if a < 2 ^ L ∧ population L a = m ∧ prefixCount L m a < K0 L m * K0 L m
  then prefixCount L m a + 1 else 0

/-- Exactly the selected valid masks have nonzero inverse-table words. -/
theorem lookup_ne_zero_iff (L m a : ℕ) : lookup L m a ≠ 0 ↔
    a < 2 ^ L ∧ population L a = m ∧ prefixCount L m a < K0 L m * K0 L m := by
  simp [lookup]

/-- Every inverse-table word is bounded by its original mask plus one. -/
theorem lookup_le (L m a : ℕ) : lookup L m a ≤ a + 1 := by
  unfold lookup
  split
  · exact Nat.add_le_add_right (prefixCount_le L m a) 1
  · exact Nat.zero_le _

/-- The inverse-table word at every selected block pair has the promised rank. -/
theorem lookup_selectedMask {L m : ℕ} (gh : Fin (K0 L m) × Fin (K0 L m)) :
    lookup L m (selectedMask gh).val = (pairRank gh).val + 1 := by
  have hp : population L (selectedMask gh).val = m :=
    (mem_filter.mp ((validMasks L m).orderEmbOfFin_mem (card_validMasks L m) (pairRank gh))).2
  have hr : (pairRank gh).val < K0 L m * K0 L m := (finProdFinEquiv gh).isLt
  simp only [lookup, (selectedMask gh).isLt, hp, prefixCount_selectedMask,
    hr, and_self, ↓reduceIte]

/-- A nonzero inverse-table word belongs to one of the selected block pairs. -/
theorem exists_selectedMask_of_lookup {L m a : ℕ} (h : lookup L m a ≠ 0) :
    ∃ gh : Fin (K0 L m) × Fin (K0 L m), (selectedMask gh).val = a := by
  obtain ⟨ha, hp, hr⟩ := (lookup_ne_zero_iff L m a).mp h
  have hmem : (⟨a, ha⟩ : Fin (2 ^ L)) ∈ validMasks L m := mem_filter.mpr ⟨mem_univ _, hp⟩
  let j := ((validMasks L m).orderIsoOfFin (card_validMasks L m)).symm ⟨⟨a, ha⟩, hmem⟩
  have hj : (validMasks L m).orderEmbOfFin (card_validMasks L m) j = ⟨a, ha⟩ :=
    congrArg Subtype.val
      (((validMasks L m).orderIsoOfFin (card_validMasks L m)).apply_symm_apply _)
  have hjrank : j.val = prefixCount L m a := by
    rw [prefixCount_eq_bounded L m a ha.le]
    simpa only [hj, Fin.lt_def] using (card_filter_lt_orderEmbOfFin _ (card_validMasks L m) j).symm
  let gh := (@finProdFinEquiv (K0 L m) (K0 L m)).symm ⟨prefixCount L m a, hr⟩
  have hpr : pairRank gh = j := Fin.ext <|
    (congrArg Fin.val ((@finProdFinEquiv (K0 L m) (K0 L m)).apply_symm_apply _)).trans hjrank.symm
  exact ⟨gh, by simp only [selectedMask, hpr, hj]⟩

/-- Inverse-table division and remainder recover exactly the two block indices. -/
theorem lookup_blockPair {L m : ℕ} (gh : Fin (K0 L m) × Fin (K0 L m)) :
    (lookup L m (selectedMask gh).val - 1) / K0 L m = gh.1.val ∧
      (lookup L m (selectedMask gh).val - 1) % K0 L m = gh.2.val := by
  rw [lookup_selectedMask, Nat.add_sub_cancel]
  have hpos : 0 < K0 L m := lt_of_le_of_lt (Nat.zero_le _) gh.2.isLt
  change (gh.2.val + K0 L m * gh.1.val) / K0 L m = _ ∧
    (gh.2.val + K0 L m * gh.1.val) % K0 L m = _
  simp [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt gh.2.isLt, Nat.mod_eq_of_lt gh.2.isLt]

/-- Both decoded block indices are in range whenever the inverse-table word is nonzero. -/
theorem lookup_block_lt {L m a : ℕ} (h : lookup L m a ≠ 0) (rightSide : Bool) :
    (if rightSide then (lookup L m a - 1) % K0 L m
      else (lookup L m a - 1) / K0 L m) < K0 L m := by
  obtain ⟨gh, rfl⟩ := exists_selectedMask_of_lookup h
  cases rightSide
  · simp [(lookup_blockPair gh).1]
  · simp [(lookup_blockPair gh).2]

/-- Selected masks always have exactly the required cardinality. -/
theorem card_selectedMask {L m : ℕ} (gh : Fin (K0 L m) × Fin (K0 L m)) :
    (maskSet (selectedMask gh)).card = m :=
  (population_eq_card _).symm.trans
    (mem_filter.mp ((validMasks L m).orderEmbOfFin_mem (card_validMasks L m) (pairRank gh))).2

/-- Distinct block pairs receive distinct level sets. -/
theorem selectedMask_injective (L m : ℕ) :
    Function.Injective (fun gh : Fin (K0 L m) × Fin (K0 L m) => maskSet (selectedMask gh)) :=
  fun _ _ h => finProdFinEquiv.injective <| Fin.ext <|
    congrArg (fun i : Fin (K L m) => i.val) <|
      ((validMasks L m).orderEmbOfFin (card_validMasks L m)).injective ((maskEquiv L).injective h)

/-- The thin-dimension pair digit uses row-major order, as do the encoder's inner variables. -/
def innerDigits : Fin 4 ≃ Fin 2 × Fin 2 := (@finProdFinEquiv 2 2).symm

/-- Explicit base-three outer strings and base-four strings of index pairs, with the first
`K0²` binary masks in increasing order as the shared block table. -/
def layout {L m : ℕ} (hmL : m ≤ L) : Layout L m where
  hmL := hmL
  rowIdx := finFunctionFinEquiv.symm
  colIdx := finFunctionFinEquiv.symm
  innerIdx := finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => innerDigits)
  table gh := maskSet (selectedMask gh)
  table_card := card_selectedMask
  table_injective := selectedMask_injective L m

end Cslib.Algorithms.MatrixMultiplication.Schonhage.MaskTable

namespace Cslib.Algorithms.MatrixMultiplication.Schonhage.QueryDigits

/-! ## Packing a wanted output's digits -/

/-- Pack a binary level mask and two compressed base-three offsets into output digits.
Unused high bits and high offset digits are ignored after the specified depth. -/
def pack : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | L + 1, mask, row, col =>
    if mask % 2 = 0 then
      3 * (row % 3) + col % 3 + 10 * pack L (mask / 2) (row / 3) (col / 3)
    else 9 + 10 * pack L (mask / 2) row col

/-- Packing never needs a supplied bound on a partial accumulator or residual input. -/
theorem pack_lt (L mask row col : ℕ) : pack L mask row col < 10 ^ L := by
  induction L generalizing mask row col with
  | zero => simp [pack]
  | succ L ih =>
    have hr := Nat.mod_lt row (by decide : 0 < 3)
    have hc := Nat.mod_lt col (by decide : 0 < 3)
    have ho := ih (mask / 2) (row / 3) (col / 3)
    have hi := ih (mask / 2) row col
    simp only [pack, pow_succ]
    split <;> omega

end Cslib.Algorithms.MatrixMultiplication.Schonhage.QueryDigits
