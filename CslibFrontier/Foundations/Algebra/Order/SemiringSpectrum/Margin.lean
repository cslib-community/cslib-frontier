/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.Extension
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Uniform margins on the spectrum

Suppose that at every point `g` of the spectrum of an ordered semiring `S`, some element of a
family `W` beats `D` in the sense `g D < g (W i) ^ d`. The family member may depend on the point.
Compactness of the spectrum makes the advantage uniform: some exponent `n` and a total budget `p`
leaving `L` spare units below `d * n` satisfy `g D ^ n < g (W i) ^ p` at every point, for some
`i` (`Cslib.SemiringSpectrum.exists_uniform_margin`).

For a finite family, strict comparison turns this into an inequality in `S` itself: `D ^ (b * z)`
is at most a constant times a sum, over a finite set of profiles `h` with `∑ i, h i < d * b`
that does not depend on `z`, of the products `∏ i, W i ^ (h i * z)`
(`Cslib.SemiringSpectrum.exists_pow_le_mul_sum_prod_pow`). Both are steps of the Lean
formalization of [OpenAI2026MatrixExponentNineFourths].

## Main results

* `Cslib.SemiringSpectrum.exists_uniform_margin`.
* `Cslib.SemiringSpectrum.exists_pow_le_mul_sum_prod_pow`.

## References

* [OpenAI2026MatrixExponentNineFourths]
-/

public section

namespace Cslib.SemiringSpectrum

open Set
open scoped NNReal

private theorem exists_pow_mul_lt {x y z : ℝ≥0} (h : x < y) (hz : 0 < z) :
    ∃ m : ℕ, x ^ m * z < y ^ m := by
  have hy : 0 < y := zero_le.trans_lt h
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hz) ((div_lt_one hy).mpr h)
  rw [div_pow, div_lt_div_iff₀ (pow_pos hy m) hz, one_mul] at hm
  exact ⟨m, hm⟩

private theorem pow_mul_lt_of_le {x y z : ℝ≥0} {m n : ℕ} (h : x < y)
    (hm : x ^ m * z < y ^ m) (hmn : m ≤ n) : x ^ n * z < y ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add, pow_add, mul_right_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h.le k) zero_le).trans_lt
    (mul_lt_mul_of_pos_right hm (pow_pos (zero_le.trans_lt h) k))

/-- **Uniform margin.** If every point `g` of the spectrum has some `i` with
`g D < g (W i) ^ d`, where `1 ≤ W i`, then for every `L` there are `n > 0` and `p` with
`p + L < d * n` such that every point has some `i` with `g D ^ n < g (W i) ^ p`. -/
theorem exists_uniform_margin {S I : Type*} [CommSemiring S] [PartialOrder S]
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ n) (D : S) (W : I → S) {d : ℕ} (hd : 0 < d)
    (hW : ∀ i, 1 ≤ W i) (hgap : ∀ g : S →+* ℝ≥0, Monotone g → ∃ i, g D < g (W i) ^ d) (L : ℕ) :
    ∃ n p : ℕ, 0 < n ∧ p + L < d * n ∧ ∀ g : S →+* ℝ≥0, Monotone g →
      ∃ i, g D ^ n < g (W i) ^ p := by
  classical
  let V (j : I × ℕ) := {v : S → ℝ≥0 | v D < v (W j.1) ^ d ∧
    v D ^ j.2 * v (W j.1) ^ (L + 1) < (v (W j.1) ^ d) ^ j.2}
  obtain ⟨U, hU⟩ := (isCompact_points hbound).elim_finite_subcover V
    (fun j => (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop)
      (by fun_prop))) <| by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨i, hi⟩ := hgap g hg
    have hw : 1 ≤ g (W i) := by simpa using hg (hW i)
    obtain ⟨m, hm⟩ := exists_pow_mul_lt hi (pow_pos (one_pos.trans_le hw) (L + 1))
    exact mem_iUnion.mpr ⟨(i, m), hi, hm⟩
  set n := U.sup Prod.snd + L + 1
  have hdn : L + 1 ≤ d * n := (show L + 1 ≤ n by omega).trans (Nat.le_mul_of_pos_left n hd)
  refine ⟨n, d * n - (L + 1), by omega, by omega, fun g hg => ?_⟩
  obtain ⟨⟨i, m⟩, hj, hi, hm⟩ := mem_iUnion₂.mp (hU ⟨g, hg, rfl⟩)
  have hmn : m ≤ U.sup Prod.snd := Finset.le_sup (f := Prod.snd) hj
  refine ⟨i, lt_of_mul_lt_mul_right (a := g (W i) ^ (L + 1)) ?_ zero_le⟩
  rw [pow_sub_mul_pow _ hdn, pow_mul]
  exact pow_mul_lt_of_le hi hm (by omega)

section Profiles

open Finset

variable {S I : Type*} [CommSemiring S] [PartialOrder S] [IsOrderedRing S] [Fintype I]

/-- Expanding `(∑ i, W i ^ p) ^ z` and rounding the multiplicity of each `W i` upwards gives a sum
over finitely many profiles `h` with `∑ i, h i ≤ p + |I| * (|I| + 1)`, independent of `z`. -/
private theorem exists_profiles (hzero : ∀ a : S, 0 ≤ a) (W : I → S) (hW : ∀ i, 1 ≤ W i)
    (hconn : 2 ≤ ∏ i, W i) (p : ℕ) :
    ∃ H : Finset (I → ℕ), (∀ h ∈ H, ∑ i, h i ≤ p + Fintype.card I * (Fintype.card I + 1)) ∧
      ∀ z : ℕ, 0 < z → (∑ i, W i ^ p) ^ z ≤ ∑ h ∈ H, ∏ i, W i ^ (h i * z) := by
  classical
  set k := Fintype.card I
  set B := p + k * (k + 1)
  let H := (Fintype.piFinset fun _ : I => range (B + 1)).filter
    fun h => (∀ i, k ≤ h i) ∧ ∑ i, h i ≤ B
  refine ⟨H, fun _ hh => (mem_filter.mp hh).2.2, fun z hz => ?_⟩
  let A := ∑ h ∈ H, ∏ i, W i ^ ((h i - k) * z)
  have term (f : Fin z → I) : ∏ j, W (f j) ^ p ≤ A := by
    let count (i : I) := #{j | f j = i}
    have hc : ∑ i, count i = z := by
      simpa using (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) (by simp)).symm
    let h (i : I) := p * count i / z + (k + 1)
    have hform (i : I) : h i = k + (p * count i / z + 1) := Nat.add_left_comm _ _ _
    have hs : ∑ i, h i ≤ B := by
      have hh : ∑ i, p * count i / z ≤ p := by
        refine Nat.le_of_mul_le_mul_right ?_ hz
        rw [sum_mul]
        calc _ ≤ ∑ i, p * count i := sum_le_sum fun _ _ => Nat.div_mul_le_self _ _
          _ = _ := by rw [← mul_sum, hc]
      simpa only [h, sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_add]
        using Nat.add_le_add_right hh (k * (k + 1))
    have hh : h ∈ H := by
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,
        fun i => by rw [hform]; exact Nat.le_add_right _ _, hs⟩
      exact mem_range.mpr (Nat.lt_succ_of_le ((single_le_sum (fun _ _ => Nat.zero_le _)
        (mem_univ i)).trans hs))
    calc _ = ∏ i, W i ^ (p * count i) := by
          rw [← prod_fiberwise' univ f fun i => W i ^ p]
          simp only [prod_const, pow_mul, count]
      _ ≤ ∏ i, W i ^ ((h i - k) * z) := by
          refine Finset.prod_le_prod₀ (fun i _ => hzero _) fun i _ => pow_le_pow_right₀ (hW i) ?_
          rw [hform, Nat.add_sub_cancel_left, mul_comm _ z]
          exact (Nat.lt_mul_div_succ _ hz).le
      _ ≤ A := single_le_sum (f := fun h => ∏ i, W i ^ ((h i - k) * z))
          (fun _ _ => hzero _) hh
  have hk : (k : S) ≤ (∏ i, W i) ^ k := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.lt_two_pow_self (n := k)).le
    calc (k : S) ≤ k + t := le_add_of_nonneg_right (hzero _)
      _ = 2 ^ k := by rw [← Nat.cast_add, ← ht, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := pow_le_pow_left₀ (hzero 2) hconn k
  calc _ = ∑ f : Fin z → I, ∏ j, W (f j) ^ p := Fintype.sum_pow _ _
    _ ≤ ∑ _f : Fin z → I, A := sum_le_sum fun f _ => term f
    _ = (k : S) ^ z * A := by simp [k, nsmul_eq_mul]
    _ ≤ ((∏ i, W i) ^ k) ^ z * A :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hzero _) hk z) (hzero A)
    _ = _ := by
        rw [← pow_mul, ← Finset.prod_pow, mul_sum]
        refine sum_congr rfl fun h hh => ?_
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        rw [← pow_add, ← Nat.add_mul, Nat.add_sub_of_le ((mem_filter.mp hh).2.1 i)]

/-- **Powers below a finite menu of profiles.** Let `S` be an ordered commutative semiring in
which every element is nonnegative and below a natural number, and every nonzero element is at
least `1`. Let `W` be a finite nonempty family with `1 ≤ W i` and `2 ≤ ∏ i, W i`. If every point
`g` of the spectrum has some `i` with `g D < g (W i) ^ d`, then there are `b > 0`, `C` and a
finite set `H` of profiles `h` with `∑ i, h i < d * b` such that for every `z > 0`,
`D ^ (b * z) ≤ C * ∑ h ∈ H, ∏ i, W i ^ (h i * z)`. -/
theorem exists_pow_le_mul_sum_prod_pow [Nontrivial S] [Nonempty I] (hzero : ∀ a : S, 0 ≤ a)
    (hunit : ∀ a : S, a ≠ 0 → 1 ≤ a) (hbound : ∀ a : S, ∃ n : ℕ, a ≤ n) (D : S) (W : I → S)
    {d : ℕ} (hd : 0 < d) (hW : ∀ i, 1 ≤ W i)
    (hgap : ∀ g : S →+* ℝ≥0, Monotone g → ∃ i, g D < g (W i) ^ d) (hconn : 2 ≤ ∏ i, W i) :
    ∃ (b C : ℕ) (H : Finset (I → ℕ)), 0 < b ∧ (∀ h ∈ H, ∑ i, h i < d * b) ∧
      ∀ z : ℕ, 0 < z → D ^ (b * z) ≤ C * ∑ h ∈ H, ∏ i, W i ^ (h i * z) := by
  obtain ⟨b, p, hb, hp, hprice⟩ :=
    exists_uniform_margin hbound D W hd hW hgap (Fintype.card I * (Fintype.card I + 1))
  have hy : ∑ i, W i ^ p ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty I›
    refine ne_of_gt (zero_lt_one.trans_le ((one_le_pow₀ (n := p) (hW i)).trans ?_))
    exact single_le_sum (f := fun i => W i ^ p) (fun _ _ => hzero _) (mem_univ i)
  obtain ⟨C, hC⟩ := exists_pow_le_mul_pow_of_lt (x := D ^ b) hzero hunit hbound hy
    fun g hg => by
      obtain ⟨i, hi⟩ := hprice g hg
      simp only [map_pow, map_sum]
      exact hi.trans_le (single_le_sum (f := fun i => g (W i) ^ p) (fun _ _ => zero_le)
        (mem_univ i))
  obtain ⟨H, hs, he⟩ := exists_profiles hzero W hW hconn p
  refine ⟨b, C, H, hb, fun h hh => (hs h hh).trans_lt hp, fun z hz => ?_⟩
  rw [pow_mul]
  exact (hC z).trans (mul_le_mul_of_nonneg_left (he z hz) (hzero _))

end Profiles

end Cslib.SemiringSpectrum
