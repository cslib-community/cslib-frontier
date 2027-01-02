/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LatticeReduction.Reduced
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Babai's nearest-plane bound

Let `b : Fin n → E` be a family in a real inner product space with Gram–Schmidt vectors
`b*ⱼ = gramSchmidt ℝ b j`, and let `x ∈ E` be a target. Babai's nearest-plane algorithm
([Babai1986]; [Regev2004], Lecture 3, §1) outputs a point `y` of the integer span of `b` whose
difference with the target has every Gram–Schmidt coordinate in `[-1/2, 1/2]`:
`|⟪b*ⱼ, x - y⟫| ≤ ‖b*ⱼ‖² / 2` for every `j`
(`Cslib.Algorithms.LatticeReduction.IsNearestPlane b x y`).

If `b : Fin (n + 1) → E` is `δ`-reduced with `1/4 < δ ≤ 1`, every such `y` satisfies
`‖x - y‖² ≤ (∑_{i ≤ n} αⁱ) ‖x - v‖²` for every `v` in the integer span of `b`, where
`α = 4/(4δ - 1)` (`Cslib.Algorithms.LatticeReduction.IsNearestPlane.norm_sq_le`). For `δ = 3/4`,
`∑_{i ≤ n} 2ⁱ < 2ⁿ⁺¹`, so `‖x - y‖ ≤ 2^{d/2} ‖x - v‖` for `d` vectors
(`Cslib.Algorithms.LatticeReduction.IsNearestPlane.norm_le_sqrt_two_pow_mul`), which is
Lemma 6 of [Regev2004], Lecture 3: `y` solves the closest vector problem within a factor `2^{d/2}`.
[Regev2004] attributes the factor `2 (2/√3)ᵈ` to [Babai1986]. For a `1`-reduced basis, the
general bound at `δ = 1` gives `‖x - y‖² ≤ 3 ((4/3)ᵈ - 1) ‖x - v‖² ≤ 4 (4/3)ᵈ⁻¹ ‖x - v‖²`, i.e. that
factor (with exponent `d - 1`). What is not provided is an executable reduction with `δ` near `1`:
`Cslib.Algorithms.LatticeReduction.lll` fixes `δ = 3/4`.

The proof is not the inductive one of [Regev2004]. Write `T_j(z) = ⟪b*ⱼ, z⟫² / ‖b*ⱼ‖²`, so that
`‖z‖² = ‖z - Pz‖² + ∑ⱼ T_j(z)` with `P z = ∑ⱼ (⟪b*ⱼ, z⟫ / ‖b*ⱼ‖²) b*ⱼ` the orthogonal projection
onto the span of `b`. The residual `z - Pz` is unchanged by lattice translations, so it suffices to
compare the sums. The projection `InnerProductSpace.gramSchmidtProj` is used in this explicit
Gram–Schmidt form (rather than Mathlib's `starProjection`) because the proof works coordinate by
coordinate. If `k` is the
largest index where the coefficients of `y` and `v` differ, then `T_j(x - y) = T_j(x - v)` for
`j > k`, `T_k(x - v) ≥ ‖b*ₖ‖² / 4`, and `T_j(x - y) ≤ ‖b*ⱼ‖² / 4 ≤ αᵏ⁻ʲ ‖b*ₖ‖² / 4` for `j ≤ k`.

The CVP approximation bounds hold in any real inner product space without assuming that `b` is
linearly independent. For a linearly independent `3/4`-reduced family `b : Fin d → E` (`d ≥ 1`)
and target `x ∈ span ℝ (Set.range b)`, the sharp last-Gram–Schmidt distance bound
`Cslib.Algorithms.LatticeReduction.isNearestPlane_norm_sq_lt_two_pow_mul_last` gives
`4 ‖x - y‖² ≤ (2ᵈ - 1) ‖b*_{d-1}‖² < 2ᵈ ‖b*_{d-1}‖²` and `‖x - y‖ · 2^{1 - d/2} < ‖b*_{d-1}‖`.

## Main definitions

* `Cslib.Algorithms.LatticeReduction.IsNearestPlane`: the output condition of the nearest-plane
  algorithm.

## Main results

* `Cslib.Algorithms.LatticeReduction.IsNearestPlane.norm_sq_le`: the approximation bound for a
  general `δ ∈ (1/4, 1]`.
* `Cslib.Algorithms.LatticeReduction.IsNearestPlane.norm_sq_le_two_pow_mul`,
  `Cslib.Algorithms.LatticeReduction.IsNearestPlane.norm_le_sqrt_two_pow_mul`: the case
  `δ = 3/4`, `‖x - y‖ ≤ 2^{n/2} ‖x - v‖` for `n` vectors.
* `Cslib.Algorithms.LatticeReduction.isNearestPlane_norm_sq_lt_two_pow_mul_last`: sharp
  last-Gram–Schmidt distance bound for a linearly independent `3/4`-reduced family and target in
  its real span.

## References

* [L. Babai, *On Lovász' lattice reduction and the nearest lattice point problem*][Babai1986]
* [O. Regev, *Lattices in Computer Science*, lecture notes][Regev2004]
-/

public section

namespace Cslib.Algorithms.LatticeReduction

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The output condition of Babai's nearest-plane algorithm ([Babai1986]; [Regev2004],
Lecture 3, §1): `y` lies in the integer span of `b`, and every Gram–Schmidt coordinate of
`x - y` lies in `[-1/2, 1/2]`, stated without division as `|⟪b*ⱼ, x - y⟫| ≤ ‖b*ⱼ‖² / 2`. -/
structure IsNearestPlane (b : Fin n → E) (x y : E) : Prop where
  /-- The output is a lattice point. -/
  mem_span : y ∈ Submodule.span ℤ (Set.range b)
  /-- Every Gram–Schmidt coordinate of `x - y` lies in `[-1/2, 1/2]`. -/
  abs_inner_le : ∀ j, |inner ℝ (gramSchmidt ℝ b j) (x - y)| ≤ ‖gramSchmidt ℝ b j‖ ^ 2 / 2

/-- Babai's nearest-plane bound for a `δ`-reduced family `b : Fin (n + 1) → E` with
`1/4 < δ ≤ 1`: if `y` satisfies the nearest-plane condition for `x`, then
`‖x - y‖² ≤ (∑_{i ≤ n} αⁱ) ‖x - v‖²` for every `v` in the integer span of `b`, where
`α = 4/(4δ - 1)`. This is the general-`δ` form of [Regev2004], Lecture 3, Lemma 6. -/
theorem IsNearestPlane.norm_sq_le {δ : ℝ} {b : Fin (n + 1) → E} (hb : IsReduced δ b)
    (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) {x y : E} (hy : IsNearestPlane b x y) {v : E}
    (hv : v ∈ Submodule.span ℤ (Set.range b)) :
    ‖x - y‖ ^ 2 ≤ (∑ i ∈ Finset.range (n + 1), (4 / (4 * δ - 1)) ^ i) * ‖x - v‖ ^ 2 := by
  classical
  set α : ℝ := 4 / (4 * δ - 1) with hα
  set S : ℝ := ∑ i ∈ Finset.range (n + 1), α ^ i with hS
  have hα1 : 1 ≤ α := by rw [hα, le_div_iff₀ (by linarith)]; linarith
  have hα0 : 0 ≤ α := by linarith
  have hS1 : 1 ≤ S :=
    pow_zero α ▸ Finset.single_le_sum (fun i _ => pow_nonneg hα0 i) (by simp)
  have hSfin : ∑ j : Fin (n + 1), α ^ (n - (j : ℕ)) = S := by
    rw [Fin.sum_univ_eq_sum_range (fun j => α ^ (n - j)) (n + 1), hS]
    simpa using Finset.sum_range_reflect (fun i => α ^ i) (n + 1)
  set g := gramSchmidt ℝ b with hg
  let T : E → Fin (n + 1) → ℝ := fun z j => inner ℝ (g j) z ^ 2 / ‖g j‖ ^ 2
  have hT0 : ∀ z j, 0 ≤ T z j := fun z j => div_nonneg (sq_nonneg _) (sq_nonneg _)
  set d := x - y with hd
  set d' := x - v with hd'
  -- the residuals agree
  have hyv : y - v ∈ Submodule.span ℤ (Set.range b) := sub_mem hy.mem_span hv
  have hdd' : d' = d + (y - v) := by rw [hd, hd']; abel
  have hres : d' - gramSchmidtProj b d' = d - gramSchmidtProj b d := by
    rw [hdd', gramSchmidtProj_add,
      gramSchmidtProj_eq_self_of_mem_span (Submodule.span_le_restrictScalars ℤ ℝ _ hyv)]
    abel
  -- it suffices to compare the sums
  suffices hsum : ∑ j, T d j ≤ S * ∑ j, T d' j by
    rw [norm_sq_eq_norm_sq_sub_add_norm_sq_gramSchmidtProj b d, norm_sq_gramSchmidtProj,
      norm_sq_eq_norm_sq_sub_add_norm_sq_gramSchmidtProj b d', norm_sq_gramSchmidtProj, hres]
    nlinarith [sq_nonneg ‖d - gramSchmidtProj b d‖]
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hyv
  rcases (Finset.univ.filter fun i => e i ≠ 0).eq_empty_or_nonempty with hz | hne
  · have hz i : e i = 0 := by simpa using Finset.filter_eq_empty_iff.1 hz (Finset.mem_univ i)
    simp only [hdd', ← he, hz, zero_smul, Finset.sum_const_zero, add_zero]
    nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hT0 d j]
  set k := (Finset.univ.filter fun i => e i ≠ 0).max' hne with hk
  have hek : e k ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
  have habove : ∀ i, k < i → e i = 0 := fun i hi => by_contra fun h =>
    hi.not_ge (Finset.le_max' _ i (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩))
  -- inner products of `d'` in terms of those of `d`
  have hinner (j) (hj : k ≤ j) : inner ℝ (g j) d' = inner ℝ (g j) d + e j * ‖g j‖ ^ 2 := by
    rw [hdd', inner_add_right, ← he, hg,
      inner_gramSchmidt_sum_zsmul b e fun i hi => habove i (lt_of_le_of_lt hj hi)]
    rfl
  have hTabove : ∀ j, k < j → T d' j = T d j := fun j hj => by
    simp [T, hinner j hj.le, habove j hj]
  -- the coordinate `k` of `d'` is at least `1/2` in absolute value
  have hTk : ‖g k‖ ^ 2 / 4 ≤ T d' k := by
    simp only [T]
    rcases eq_or_ne (g k) 0 with h0 | h0
    · simp [h0]
    have hN : 0 < ‖g k‖ ^ 2 := by positivity
    have hek1 : (1 : ℝ) ≤ |(e k : ℝ)| := by exact_mod_cast Int.one_le_abs hek
    have hlow : ‖g k‖ ^ 2 / 2 ≤ |inner ℝ (g k) d'| := by
      have h2 := abs_sub_abs_le_abs_sub ((e k : ℝ) * ‖g k‖ ^ 2) (-inner ℝ (g k) d)
      rw [abs_neg, sub_neg_eq_add, add_comm, abs_mul, abs_of_pos hN, ← hinner k le_rfl] at h2
      nlinarith [hy.abs_inner_le k]
    rw [le_div_iff₀ hN, ← sq_abs (inner ℝ (g k) d')]
    nlinarith [abs_nonneg (inner ℝ (g k) d')]
  -- the coordinates of `d` are at most `1/2` in absolute value
  have hTle (j) : T d j ≤ ‖g j‖ ^ 2 / 4 := by
    rcases eq_or_ne (g j) 0 with h0 | h0
    · simp [T, h0]
    · rw [div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.2 h0)), ← sq_abs (inner ℝ (g j) d)]
      nlinarith [hy.abs_inner_le j, abs_nonneg (inner ℝ (g j) d)]
  have hTbelow : ∀ j, j ≤ k → T d j ≤ α ^ (n - (j : ℕ)) * T d' k := fun j hj => by
    have hjk : (j : ℕ) + ((k : ℕ) - j) < n + 1 := by have := k.isLt; omega
    have hchain := hb.norm_sq_gramSchmidt_chain hδ j ((k : ℕ) - j) hjk
    have hidx : (⟨(j : ℕ) + ((k : ℕ) - j), hjk⟩ : Fin (n + 1)) = k :=
      Fin.ext (Nat.add_sub_of_le hj)
    rw [hidx, ← hα, ← hg] at hchain
    have hpow : α ^ ((k : ℕ) - j) ≤ α ^ (n - (j : ℕ)) :=
      pow_le_pow_right₀ hα1 (Nat.sub_le_sub_right (Nat.le_of_lt_succ k.isLt) j)
    calc T d j ≤ ‖g j‖ ^ 2 / 4 := hTle j
      _ ≤ α ^ (n - (j : ℕ)) * (‖g k‖ ^ 2 / 4) := by
          linarith [mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖g k‖)]
      _ ≤ α ^ (n - (j : ℕ)) * T d' k := by gcongr
  -- sum the termwise bounds
  let V : Fin (n + 1) → ℝ := fun j => if k < j then T d' j else 0
  have hterm (j) : T d j ≤ α ^ (n - (j : ℕ)) * T d' k + V j := by
    by_cases hj : k < j
    · simp only [V, hj, ↓reduceIte, hTabove j hj]
      exact le_add_of_nonneg_left (mul_nonneg (pow_nonneg hα0 _) (hT0 d' k))
    · simpa only [V, hj, ↓reduceIte, add_zero] using hTbelow j (not_lt.1 hj)
  have hV0 : 0 ≤ ∑ j, V j :=
    Finset.sum_nonneg fun j _ => by simp only [V]; split_ifs <;> simp [hT0]
  have hVle : T d' k + ∑ j, V j ≤ ∑ j, T d' j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _
      (Finset.mem_univ k)]
    simp only [V, lt_irrefl, ↓reduceIte, zero_add]
    gcongr with j
    split_ifs
    exacts [le_rfl, hT0 d' j]
  calc ∑ j, T d j ≤ ∑ j : Fin (n + 1), (α ^ (n - (j : ℕ)) * T d' k + V j) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = S * T d' k + ∑ j, V j := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hSfin]
    _ ≤ S * (T d' k + ∑ j, V j) := by nlinarith [hT0 d' k]
    _ ≤ S * ∑ j, T d' j := mul_le_mul_of_nonneg_left hVle (by linarith)

/-- Babai's nearest-plane bound for `δ = 3/4`, squared: if `b : Fin n → E` is `3/4`-reduced and
`y` satisfies the nearest-plane condition for `x`, then `‖x - y‖² ≤ 2ⁿ ‖x - v‖²` for every `v` in
the integer span of `b`. -/
theorem IsNearestPlane.norm_sq_le_two_pow_mul {b : Fin n → E} (hb : IsReduced (3 / 4) b)
    {x y : E} (hy : IsNearestPlane b x y) {v : E}
    (hv : v ∈ Submodule.span ℤ (Set.range b)) :
    ‖x - y‖ ^ 2 ≤ 2 ^ n * ‖x - v‖ ^ 2 := by
  cases n with
  | zero =>
    obtain rfl : y = 0 := by simpa [Set.range_eq_empty] using hy.mem_span
    obtain rfl : v = 0 := by simpa [Set.range_eq_empty] using hv
    simp
  | succ n =>
    have h := hy.norm_sq_le hb (by norm_num) (by norm_num) hv
    norm_num at h
    have hgeom : ∑ i ∈ Finset.range (n + 1), (2 : ℝ) ^ i ≤ 2 ^ (n + 1) := by
      rw [geom_sum_eq (by norm_num)]; norm_num
    calc ‖x - y‖ ^ 2 ≤ (∑ i ∈ Finset.range (n + 1), (2 : ℝ) ^ i) * ‖x - v‖ ^ 2 := h
      _ ≤ 2 ^ (n + 1) * ‖x - v‖ ^ 2 := by gcongr

/-- Babai's nearest-plane bound for `δ = 3/4` ([Regev2004], Lecture 3, Lemma 6): if
`b : Fin n → E` is `3/4`-reduced and `y` satisfies the nearest-plane condition for `x`, then
`‖x - y‖ ≤ (√2)ⁿ ‖x - v‖` for every `v` in the integer span of `b`. -/
theorem IsNearestPlane.norm_le_sqrt_two_pow_mul {b : Fin n → E} (hb : IsReduced (3 / 4) b)
    {x y : E} (hy : IsNearestPlane b x y) {v : E}
    (hv : v ∈ Submodule.span ℤ (Set.range b)) :
    ‖x - y‖ ≤ Real.sqrt 2 ^ n * ‖x - v‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (norm_nonneg _)) ?_
  rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num)]
  exact hy.norm_sq_le_two_pow_mul hb hv

/-- Sharp `3/4`-LLL last-Gram–Schmidt distance bound: if `b : Fin d → E` is a linearly
independent `3/4`-reduced family (`d ≥ 1`), `x ∈ Submodule.span ℝ (Set.range b)`, and
`IsNearestPlane b x y`, then
`4 * ‖x - y‖² ≤ (2^d - 1) * ‖b*_{d-1}‖² < 2^d * ‖b*_{d-1}‖²` and
`‖x - y‖ * 2^{1 - d/2} < ‖b*_{d-1}‖`. -/
theorem isNearestPlane_norm_sq_lt_two_pow_mul_last {d : ℕ} (hd : 0 < d) {b : Fin d → E}
    (hli : LinearIndependent ℝ b) (hb : IsReduced (3 / 4) b) {x y : E}
    (hx : x ∈ Submodule.span ℝ (Set.range b)) (hy : IsNearestPlane b x y) :
    4 * ‖x - y‖ ^ 2 ≤ ((2 ^ d - 1 : ℕ) : ℝ) * ‖gramSchmidt ℝ b ⟨d - 1, by omega⟩‖ ^ 2 ∧
      4 * ‖x - y‖ ^ 2 < (2 : ℝ) ^ d * ‖gramSchmidt ℝ b ⟨d - 1, by omega⟩‖ ^ 2 ∧
      ‖x - y‖ * (2 : ℝ) ^ (1 - (d : ℝ) / 2) < ‖gramSchmidt ℝ b ⟨d - 1, by omega⟩‖ := by
  have hgeom : ∑ j : Fin d, (2 : ℝ) ^ (d - 1 - j.val) = ((2 ^ d - 1 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (2 : ℝ) ^ (d - 1 - j)) d,
      Finset.sum_range_reflect (fun i => (2 : ℝ) ^ i) d, geom_sum_eq (by norm_num),
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hle : 4 * ‖x - y‖ ^ 2 ≤
      ((2 ^ d - 1 : ℕ) : ℝ) * ‖gramSchmidt ℝ b ⟨d - 1, by omega⟩‖ ^ 2 := by
    nth_rw 1 [← gramSchmidtProj_eq_self_of_mem_span (f := b) (w := x - y)
      (Submodule.sub_mem _ hx (Submodule.span_le_restrictScalars ℤ ℝ _ hy.mem_span))]
    rw [norm_sq_gramSchmidtProj, Finset.mul_sum, ← hgeom, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hterm : inner ℝ (gramSchmidt ℝ b j) (x - y) ^ 2 / ‖gramSchmidt ℝ b j‖ ^ 2 ≤
        ‖gramSchmidt ℝ b j‖ ^ 2 / 4 :=
      (div_le_iff₀ (pow_pos (norm_pos_iff.2 (gramSchmidt_ne_zero j hli)) 2)).2
        (sq_abs (inner ℝ (gramSchmidt ℝ b j) (x - y)) ▸ by
          nlinarith [hy.abs_inner_le j, abs_nonneg (inner ℝ (gramSchmidt ℝ b j) (x - y))])
    have h1 := hb.norm_sq_gramSchmidt_chain (by norm_num) j (d - 1 - j.val) (by omega)
    rw [show (⟨j.val + (d - 1 - j.val), by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ from
      Fin.ext (Nat.add_sub_of_le (Nat.le_sub_one_of_lt j.isLt)),
      show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num] at h1
    linarith
  have hlt : 4 * ‖x - y‖ ^ 2 < (2 : ℝ) ^ d * ‖gramSchmidt ℝ b ⟨d - 1, by omega⟩‖ ^ 2 :=
    hle.trans_lt (mul_lt_mul_of_pos_right (by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      linarith) (pow_pos (norm_pos_iff.2 (gramSchmidt_ne_zero _ hli)) 2))
  refine ⟨hle, hlt, ?_⟩
  have hpow : ((2 : ℝ) ^ (1 - (d : ℝ) / 2)) ^ 2 = 4 / (2 : ℝ) ^ d := by
    rw [← Real.rpow_two, ← Real.rpow_mul zero_le_two, show (1 - (d : ℝ) / 2) * 2 = 2 - d by ring,
      Real.rpow_sub zero_lt_two, Real.rpow_natCast]
    norm_num
  nlinarith [norm_nonneg (gramSchmidt ℝ b ⟨d - 1, by omega⟩),
    mul_nonneg (norm_nonneg (x - y)) (Real.rpow_nonneg zero_le_two (1 - (d : ℝ) / 2)),
    show (‖x - y‖ * (2 : ℝ) ^ (1 - (d : ℝ) / 2)) ^ 2 < ‖gramSchmidt ℝ b ⟨d - 1, by omega⟩‖ ^ 2 by
      rw [mul_pow, hpow, mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith]

end Cslib.Algorithms.LatticeReduction
