/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.Fintype.BigOperators

/-!
# The Lee metric

The Lee weight of a residue `a` modulo `q` is the least absolute value of an integer in its class,
which is `(ZMod.valMinAbs a).natAbs`. The Lee weight of a word is the sum of the weights of its
entries, and the Lee distance of two words is the weight of their difference [Roth2006], §10.1.
A change of one entry by `±1` counts as one error.

For `q = 0` the alphabet is `ℤ` and the Lee weight is the `ℓ¹` norm [Roth2006], p. 328.

## Main definitions

* `Cslib.Code.leeNorm`, `Cslib.Code.leeDist`: the Lee weight of a word and the Lee distance.
* `Cslib.Code.minLeeDist`: the minimum Lee distance of a code, `⊤` for at most one codeword.

## Main results

* `Cslib.Code.leeDist_triangle`, with `leeDist_eq_zero` and `leeDist_comm`: the Lee distance is a
  metric.
* `Cslib.Code.hammingNorm_le_leeNorm`, `Cslib.Code.leeNorm_le_mul_hammingNorm`: the Lee weight is
  between the Hamming weight and `⌊q / 2⌋` times it.
* `Cslib.Code.leeDist_eq_hammingDist`: both distances agree for alphabets of size two and three.
* `Cslib.Code.minLeeDist_eq_iInf_leeNorm`: for a group code, the minimum Lee distance is the
  least Lee weight of a nonzero codeword.
* `Cslib.Code.eq_of_leeDist_le_of_two_mul_lt_minLeeDist`: unique decoding below half the minimum
  Lee distance.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §10.1 and Problems 10.1–10.2][Roth2006]
-/

public section

namespace Cslib.Code

open Finset

variable {ι : Type*} [Fintype ι] {q : ℕ}

/-- The *Lee weight* of a word over `ℤ / q`: the sum over the entries of the least absolute value
of an integer in the residue class. -/
@[expose] def leeNorm (x : ι → ZMod q) : ℕ := ∑ i, (x i).valMinAbs.natAbs

/-- The *Lee distance* of two words: the Lee weight of their difference. -/
@[expose] def leeDist (x y : ι → ZMod q) : ℕ := leeNorm (x - y)

variable {x y z : ι → ZMod q}

@[simp]
theorem leeNorm_zero : leeNorm (0 : ι → ZMod q) = 0 := by simp [leeNorm]

@[simp]
theorem leeNorm_eq_zero : leeNorm x = 0 ↔ x = 0 := by
  simp [leeNorm, funext_iff]

theorem leeNorm_pos_iff : 0 < leeNorm x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, Ne, leeNorm_eq_zero]

@[simp]
theorem leeNorm_neg (x : ι → ZMod q) : leeNorm (-x) = leeNorm x := by simp [leeNorm]

theorem leeNorm_add_le (x y : ι → ZMod q) : leeNorm (x + y) ≤ leeNorm x + leeNorm y := by
  rw [leeNorm, leeNorm, leeNorm, ← sum_add_distrib]
  exact sum_le_sum fun i _ => (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

/-- The Lee weight of a word is at most the sum of the absolute values of any integers that
represent its entries. -/
theorem leeNorm_intCast_le (m : ι → ℤ) :
    leeNorm (fun i => (m i : ZMod q)) ≤ ∑ i, (m i).natAbs := by
  refine sum_le_sum fun i _ => ?_
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact le_rfl
  · have : NeZero q := ⟨hq.ne'⟩
    exact ZMod.natAbs_min_of_le_div_two q _ _ (by simp) (ZMod.natAbs_valMinAbs_le _)

@[simp]
theorem leeDist_zero_right (x : ι → ZMod q) : leeDist x 0 = leeNorm x := by simp [leeDist]

theorem leeDist_self (x : ι → ZMod q) : leeDist x x = 0 := by simp [leeDist]

/-- The Lee distance separates words. -/
@[simp]
theorem leeDist_eq_zero : leeDist x y = 0 ↔ x = y := by
  rw [leeDist, leeNorm_eq_zero, sub_eq_zero]

/-- The Lee distance is symmetric. -/
theorem leeDist_comm (x y : ι → ZMod q) : leeDist x y = leeDist y x := by
  rw [leeDist, leeDist, ← leeNorm_neg, neg_sub]

/-- The triangle inequality for the Lee distance, [Roth2006], Problem 10.1(1), p. 321. -/
theorem leeDist_triangle (x y z : ι → ZMod q) : leeDist x y ≤ leeDist x z + leeDist z y := by
  simpa [leeDist] using leeNorm_add_le (x - z) (z - y)

/-! ### Comparison with the Hamming metric -/

/-- Every nonzero entry has Lee weight at least one. -/
theorem hammingNorm_le_leeNorm (x : ι → ZMod q) : hammingNorm x ≤ leeNorm x := by
  rw [hammingNorm, card_filter, leeNorm]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · exact Nat.one_le_iff_ne_zero.2 (by simpa using h)
  · exact Nat.zero_le _

/-- Every entry has Lee weight at most `⌊q / 2⌋`. -/
theorem leeNorm_le_mul_hammingNorm [NeZero q] (x : ι → ZMod q) :
    leeNorm x ≤ q / 2 * hammingNorm x := by
  rw [hammingNorm, card_filter, leeNorm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · simpa using ZMod.natAbs_valMinAbs_le (x i)
  · simp [not_not.1 h]

/-- The Hamming distance is at most the Lee distance. -/
theorem hammingDist_le_leeDist (x y : ι → ZMod q) : hammingDist x y ≤ leeDist x y := by
  rw [hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_eq_sub]
  exact hammingNorm_le_leeNorm _

/-- For an alphabet of size two or three the Lee distance is the Hamming distance, [Roth2006],
Problem 10.1(2), p. 321. -/
theorem leeDist_eq_hammingDist [NeZero q] (hq : q ≤ 3) (x y : ι → ZMod q) :
    leeDist x y = hammingDist x y := by
  refine le_antisymm ?_ (hammingDist_le_leeDist x y)
  rw [hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_eq_sub]
  exact (leeNorm_le_mul_hammingNorm _).trans
    ((Nat.mul_le_mul_right _ (by omega : q / 2 ≤ 1)).trans_eq (one_mul _))

/-! ### Minimum Lee distance -/

/-- The *minimum Lee distance* of a code: the least Lee distance between two distinct codewords,
or `⊤` when the code has at most one codeword. -/
noncomputable def minLeeDist (C : Set (ι → ZMod q)) : ℕ∞ :=
  ⨅ x ∈ C, ⨅ y ∈ C, ⨅ _ : x ≠ y, (leeDist x y : ℕ∞)

variable {C : Set (ι → ZMod q)} {d : ℕ∞}

/-- The minimum Lee distance is at least `d` iff distinct codewords are at Lee distance at
least `d`. -/
theorem le_minLeeDist_iff :
    d ≤ minLeeDist C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ leeDist x y := by
  simp only [minLeeDist, le_iInf_iff]

theorem minLeeDist_le_leeDist (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    minLeeDist C ≤ leeDist x y :=
  le_minLeeDist_iff.1 le_rfl x hx y hy hxy

/-- For a group code, the minimum Lee distance is at least `d` iff every nonzero codeword has Lee
weight at least `d`. -/
theorem le_minLeeDist_iff_leeNorm {S : Type*} [SetLike S (ι → ZMod q)]
    [AddSubgroupClass S (ι → ZMod q)] (C : S) :
    d ≤ minLeeDist (C : Set (ι → ZMod q)) ↔ ∀ x ∈ C, x ≠ 0 → d ≤ leeNorm x := by
  rw [le_minLeeDist_iff]
  refine ⟨fun h x hx hx0 => leeDist_zero_right x ▸ h x hx 0 (zero_mem C) hx0,
    fun h x hx y hy hxy => h _ (sub_mem hx hy) (sub_ne_zero.2 hxy)⟩

/-- **Minimum Lee distance of a group code** [Roth2006], Problem 10.2, p. 321: it is the least Lee
weight of a nonzero codeword. Both sides are `⊤` for the zero code. -/
theorem minLeeDist_eq_iInf_leeNorm {S : Type*} [SetLike S (ι → ZMod q)]
    [AddSubgroupClass S (ι → ZMod q)] (C : S) :
    minLeeDist (C : Set (ι → ZMod q)) = ⨅ x ∈ C, ⨅ _ : x ≠ 0, (leeNorm x : ℕ∞) :=
  le_antisymm
    (le_iInf₂ fun x hx => le_iInf fun hx0 => (le_minLeeDist_iff_leeNorm C).1 le_rfl x hx hx0)
    ((le_minLeeDist_iff_leeNorm C).2 fun x hx hx0 => iInf₂_le_of_le x hx (iInf_le _ hx0))

/-- **Unique decoding in the Lee metric.** If `2 e` is less than the minimum Lee distance, a word
is within Lee distance `e` of at most one codeword. -/
theorem eq_of_leeDist_le_of_two_mul_lt_minLeeDist {e : ℕ} (he : 2 * (e : ℕ∞) < minLeeDist C)
    {w : ι → ZMod q} (hx : x ∈ C) (hy : y ∈ C) (hxw : leeDist x w ≤ e) (hyw : leeDist y w ≤ e) :
    x = y := by
  by_contra hxy
  have h1 : ((2 * e : ℕ) : ℕ∞) < leeDist x y :=
    lt_of_lt_of_le (by exact_mod_cast he) (minLeeDist_le_leeDist hx hy hxy)
  have h2 := leeDist_triangle x y w
  rw [leeDist_comm w y] at h2
  have h3 : 2 * e < leeDist x y := by exact_mod_cast h1
  omega

-- [Roth2006], Example 10.1, p. 299.
private example :
    ∀ a : Fin 8, (a.val : ZMod 8).valMinAbs.natAbs = ![0, 1, 2, 3, 4, 3, 2, 1] a := by decide

end Cslib.Code
