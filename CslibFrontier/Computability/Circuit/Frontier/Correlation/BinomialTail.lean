/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.CutMultiplicity
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A first moment bound for overlaps of rectangles

Let `m` count the rectangles containing a uniform input and let `d` be a positive integer.
Truncating inclusion-exclusion at degree `d` gives the correct rejection indicator whenever
`m ≤ d`. At larger counts the absolute error is `(m - 1).choose d`. Its mean pays for both
the error in the correlation and the total mass of intersections used by the estimate.

* `abs_correlation_quadForm_le_of_binomialTail` applies to any family of rectangles, including
  repeated ones. The term `B` counts the subsets of the rectangles of size at most `d`.
  The term `M` bounds the sum of the sizes of their intersections, including the full cube.
* `Network.abs_correlation_le_of_binomialTail` applies this estimate to the feasible states
  at a cut of a Boolean constraint network. If the first moment is at most `δ`, the
  correlation penalty is at most `2 δ` in addition to a term determined by width and rank.

These bounds combine the classical alternating binomial sum with Lindsey's lemma on
rectangle intersections. The application to average multiplicities is original here.
-/

public section

namespace Cslib.Circuits.Frontier
open Set Matrix
open scoped Finset

variable {ι κ : Type*}

private theorem sum_choose_mass (m d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), m.choose j ≤
      2 ^ d + (2 ^ (d + 1) - 1) * (m - 1).choose d := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    rcases m with _ | m
    · simpa [Finset.sum_range_succ'] using (Nat.one_le_two_pow (n := d + 1))
    have he : (∑ j ∈ Finset.range (d + 1 + 1), (m + 1).choose j) =
        2 * (∑ j ∈ Finset.range (d + 1), m.choose j) + m.choose (d + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_succ_succ, Finset.sum_add_distrib, Nat.choose_zero_right]
      have hx := Finset.sum_range_succ' (m.choose) (d + 1)
      rw [Finset.sum_range_succ, Nat.choose_zero_right] at hx
      simp only [Nat.succ_eq_add_one] at *
      omega
    rw [he, Nat.add_sub_cancel]
    by_cases hm : m = 0
    · subst m
      simpa [Finset.sum_range_succ', pow_succ] using (Nat.one_le_two_pow (n := d))
    have hh : (m - 1).choose d ≤ m.choose (d + 1) := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [Nat.succ_sub_one, Nat.choose_succ_succ]
      omega
    have h := (ih m).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _)
    have he' : 2 ^ (d + 1 + 1) - 1 = 2 * (2 ^ (d + 1) - 1) + 1 := by
      rw [pow_succ]
      have : 0 < 2 ^ (d + 1) := by positivity
      omega
    rw [he', add_mul, one_mul, mul_assoc, pow_succ]
    rw [pow_succ] at h
    omega

private def weight (j : ℕ) : ℝ :=
  (if j = 0 then 1 else 0) - 2 * (-1) ^ j

private theorem weight_error (m d : ℕ) (hd : 0 < d) :
    |(if m = 0 then (-1 : ℝ) else 1) -
      ∑ j ∈ Finset.range (d + 1), weight j * m.choose j| =
        2 * ((m - 1).choose d : ℝ) := by
  simp only [weight, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_range, Nat.succ_pos, ite_true, Nat.choose_zero_right,
    Nat.cast_one, mul_assoc, ← Finset.mul_sum]
  cases m with
  | zero => norm_num [Finset.sum_range_succ', Nat.choose_eq_zero_of_lt hd]
  | succ m =>
    have he : ∑ j ∈ Finset.range (d + 1), (-1 : ℝ)^j * ((m + 1).choose j : ℝ) =
        (-1)^d * (m.choose d : ℝ) := by
      simpa using congrArg (Int.cast (R := ℝ))
        (Int.alternating_sum_range_choose_eq_choose (n := m) (m := d))
    rw [he, ite_eq_right (Nat.succ_ne_zero m), sub_sub_cancel, abs_mul, abs_mul]
    simp

private theorem sum_subsets [Fintype κ] [DecidableEq κ] (d : ℕ) (f : ℕ → ℝ)
    (A : Finset κ) :
    ∑ t ∈ (Finset.univ : Finset (Finset κ)).filter (fun t => t.card ≤ d),
      (if t ⊆ A then f t.card else 0) =
      ∑ j ∈ Finset.range (d + 1), f j * A.card.choose j := by
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (d + 1)) (fun t ht =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : (((Finset.univ : Finset (Finset κ)).filter (fun t => t.card ≤ d)).filter
      (fun t => t ⊆ A)).filter (fun t => t.card = j) = A.powersetCard j := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.le.trans hle, h.1⟩, h.2⟩⟩
  rw [he]
  calc
    _ = ∑ _t ∈ A.powersetCard j, f j := Finset.sum_congr rfl fun t ht =>
      congrArg f (Finset.mem_powersetCard.mp ht).2
    _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def smallSubsets (κ : Type*) [Fintype κ] [DecidableEq κ] (d : ℕ) :=
  (Finset.univ : Finset (Finset κ)).filter (fun t => t.card ≤ d)

private theorem signed_error (S T : Set (ι → Bool)) (A : (ι → Bool) → Finset κ)
    (hT : ∀ x, x ∈ T ↔ (A x).card ≠ 0) {d : ℕ} (hd : 0 < d) :
    |correlation S T * Fintype.card (ι → Bool) -
      ∑ t ∈ smallSubsets κ d, weight t.card * signedCount S {x | t ⊆ A x}| ≤
        2 * ∑ x, (((A x).card - 1).choose d : ℝ) := by
  classical
  let s (x : ι → Bool) : ℝ := if x ∈ S then 1 else -1
  have hsc (t : Finset κ) :
      weight t.card * signedCount S {x | t ⊆ A x} =
        ∑ x, (if t ⊆ A x then weight t.card else 0) * s x := by
    rw [signedCount_eq_sum, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases ht : t ⊆ A x <;> simp [s, ht]
  simp_rw [hsc]
  rw [correlation_mul_card_eq_sum, Finset.sum_comm (s := smallSubsets κ d),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun x _ => ?_
  have he : (if x ∈ S ↔ x ∈ T then (1 : ℝ) else -1) =
      (if (A x).card = 0 then (-1 : ℝ) else 1) * s x := by
    by_cases hs : x ∈ S <;> by_cases ha : (A x).card = 0 <;> simp [s, hs, hT, ha]
  have hs : |s x| = 1 := by simp [s, apply_ite abs]
  rw [he, ← Finset.sum_mul, ← sub_mul, abs_mul, hs, mul_one, smallSubsets, sum_subsets,
    weight_error _ _ hd]

private theorem sum_mass (A : (ι → Bool) → Finset κ) (d : ℕ) :
    ∑ t ∈ smallSubsets κ d, ({x | t ⊆ A x}.ncard : ℝ) ≤
      Fintype.card (ι → Bool) * (2 : ℝ) ^ d +
        (2 ^ (d + 1) - 1) * ∑ x, (((A x).card - 1).choose d : ℝ) := by
  classical
  have hcard (t : Finset κ) : ({x | t ⊆ A x}.ncard : ℝ) =
      ∑ x, if t ⊆ A x then 1 else 0 := by
    rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
    congr 2
    ext
    simp
  simp_rw [hcard]
  rw [Finset.sum_comm, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [smallSubsets, sum_subsets d (fun _ => 1) (A x)]
  simp only [one_mul]
  have h := sum_choose_mass (A x).card d
  have hp : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  exact_mod_cast h

private theorem weighted_rectangles (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (A : (ι → Bool) → Finset κ)
    (hr : ∀ t : Finset κ, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | t ⊆ A x} = rectangle X U V) (d : ℕ) :
    let S := {x | BitString.quadForm Q x}
    let N := (Fintype.card (ι → Bool) : ℝ)
    let B : ℝ := ∑ j ∈ Finset.range (d + 1), (Fintype.card κ).choose j
    let M : ℝ := N * 2 ^ d + (2 ^ (d + 1) - 1) * ∑ x, (((A x).card - 1).choose d : ℝ)
    |∑ t ∈ smallSubsets κ d, weight t.card * signedCount S {x | t ⊆ A x}| ≤
      2 * √(B * M * N / 2 ^ (Q + Qᵀ).cutRank X) := by
  classical
  intro S N B M
  let R (t : Finset κ) := {x | t ⊆ A x}
  let D := smallSubsets κ d
  let K := (2 : ℝ) ^ (Q + Qᵀ).cutRank X
  have hK : 0 < K := by
    unfold K
    positivity
  have hn : N = 2 ^ Fintype.card ι := by simp [N, Fintype.card_bool]
  have hc : (D.card : ℝ) = B := by
    simpa [D, smallSubsets, B] using sum_subsets d (fun _ => 1) (Finset.univ : Finset κ)
  have hw (j : ℕ) : |weight j| ≤ 2 := by
    by_cases hj : j = 0
    · norm_num [hj, weight]
    · rw [weight, ite_eq_right hj, zero_sub, abs_neg, abs_mul]
      simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
    (b := 2 * ∑ t ∈ D, |signedCount S (R t)|) ?_ ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hw _) (abs_nonneg _)
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by norm_num)
  rw [le_div_iff₀ hK]
  refine (mul_le_mul_of_nonneg_right
    (sq_sum_le_card_mul_sum_sq (s := D) (f := fun t => |signedCount S (R t)|)) hK.le).trans ?_
  rw [← hc, mul_assoc, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_mass A d) (Nat.cast_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  obtain ⟨U, V, he⟩ := hr t
  rw [sq_abs, hn, show R t = _ from he, he]
  exact sq_signedCount_quadForm_rectangle_mul_le Q X U V

omit [DecidableEq κ] in
/-- Count the rectangles containing each input. The only error term is the sum of
the binomial tail on inputs lying in more than `d` rectangles. -/
theorem abs_correlation_quadForm_le_of_binomialTail (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (T : Set (ι → Bool)) (A : (ι → Bool) → Finset κ)
    (hT : ∀ x, x ∈ T ↔ (A x).card ≠ 0)
    (hr : ∀ s, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ A x} = rectangle X U V) {d : ℕ} (hd : 0 < d) :
    let N := (Fintype.card (ι → Bool) : ℝ)
    let E := ∑ x, (((A x).card - 1).choose d : ℝ)
    let B : ℝ := ∑ j ∈ Finset.range (d + 1), (Fintype.card κ).choose j
    let M := N * 2 ^ d + (2 ^ (d + 1) - 1) * E
    |correlation {x | BitString.quadForm Q x} T| * N ≤
      2 * E + 2 * √(B * M * N / 2 ^ (Q + Qᵀ).cutRank X) := by
  classical
  intro N E B M
  choose U V huv using hr
  have hR (t : Finset κ) : ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | t ⊆ A x} = rectangle X U V := by
    refine ⟨⋂ s ∈ t, U s, ⋂ s ∈ t, V s, ?_⟩
    ext x
    have h (i : κ) : i ∈ A x ↔ X.domRestrict x ∈ U i ∧ Xᶜ.domRestrict x ∈ V i :=
      Set.ext_iff.mp (huv i) x
    simp only [Set.mem_ofPred_eq, Finset.subset_iff, h, rectangle, mem_iInter, forall_and]
  have hn : 0 ≤ N := Nat.cast_nonneg _
  rw [← abs_of_nonneg hn, ← abs_mul, abs_of_nonneg hn]
  have aux {x y a b : ℝ} (hx : |x - y| ≤ a) (hy : |y| ≤ b) : |x| ≤ a + b := by
    simpa only [sub_add_cancel] using (abs_add_le (x - y) y).trans (add_le_add hx hy)
  exact aux (signed_error _ T A hT hd) (weighted_rectangles Q X A hR d)

variable {V E : Type*} [Finite E]

/-- The number of subsets of a `2^w`-element set of size at most `d` is at most
`2^((w + 1) d)`. -/
theorem binomial_choose_sum_width (w d : ℕ) :
    (∑ j ∈ Finset.range (d + 1), (2 ^ w : ℕ).choose j) ≤ 2 ^ ((w + 1) * d) := by
  calc
    _ ≤ ∑ _j ∈ Finset.range (d + 1), (2 ^ w : ℕ) ^ d := by
      refine Finset.sum_le_sum fun j hj => (Nat.choose_le_pow _ _).trans ?_
      exact Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_range, pow_mul, pow_succ, mul_pow, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := d))

/-- Convert the finite binomial-tail correlation estimate into `|a| ≤ 2δ + r` when the
cut-rank gap absorbs the rectangle count and the degree-`d` interpolation loss. -/
theorem binomialTail_of_gap {a N K B r δ T : ℝ} {d w : ℕ}
    (ha : |a| ≤ 1) (hn : 0 < N) (hk : 0 < K) (hr : 0 ≤ r)
    (hb : B ≤ 2 ^ ((w + 1) * d)) (hB : 0 ≤ B)
    (hT : T ≤ δ * N) (ht : 0 ≤ T)
    (hgap : 2 ^ ((w + 1) * d + d + 3) ≤ r ^ 2 * K)
    (hc : |a| * N ≤ 2 * T +
      2 * √(B * (N * 2 ^ d + (2 ^ (d + 1) - 1) * T) * N / K)) :
    |a| ≤ 2 * δ + r := by
  by_cases hδ : 1 ≤ 2 * δ
  · exact ha.trans (hδ.trans (le_add_of_nonneg_right hr))
  let M := N * 2 ^ d + (2 ^ (d + 1) - 1) * T
  have hm : M ≤ 2 ^ (d + 1) * N := by
    have h2 : 2 * T ≤ N := by linarith only [hT, mul_lt_mul_of_pos_right (lt_of_not_ge hδ) hn]
    unfold M
    rw [pow_succ]
    linarith only [ht, mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ d)]
  have hs : 2 * √(B * M * N / K) ≤ r * N := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (div_le_iff₀ hk).mpr ?_⟩
    calc
      B * M * N ≤ (2 ^ ((w + 1) * d) * (2 ^ (d + 1) * N)) * N := by
        apply mul_le_mul_of_nonneg_right _ hn.le
        exact (mul_le_mul_of_nonneg_left hm hB).trans
          (mul_le_mul_of_nonneg_right hb (by positivity))
      _ = 2 ^ ((w + 1) * d + d + 3) * (N ^ 2 / 4) := by
        rw [pow_add _ _ 3, pow_add, pow_succ]
        ring
      _ ≤ r ^ 2 * K * (N ^ 2 / 4) := mul_le_mul_of_nonneg_right hgap (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ hn
  rw [add_mul, mul_assoc]
  exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left hT (by norm_num)) hs)

/-- Charge only the average binomial tail beyond degree `d` of feasible state counts. -/
theorem Network.abs_correlation_le_of_binomialTail (N : Network Bool ι V E) (L : Set V)
    (Q : Matrix ι ι (ZMod 2)) {d : ℕ} (hd : 0 < d) {δ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ)) ≤
      δ * 2 ^ Fintype.card ι)
    (hgap : (2 : ℝ) ^ (((N.edgeCut L).ncard + 1) * d + d + 3) ≤
      r ^ 2 * 2 ^ (Q + Qᵀ).cutRank (N.readIn L)) :
    |correlation {x | BitString.quadForm Q x} N.accepted| ≤ 2 * δ + r := by
  classical
  let := Fintype.ofFinite ↥(N.edgeCut L)
  let A := fun x => (N.feasibleCutStates L x).toFinset
  have ha (x) : (A x).card = (N.feasibleCutStates L x).ncard := by
    rw [ncard_eq_toFinset_card']
  have he (x) : x ∈ N.accepted ↔ (A x).card ≠ 0 := by
    rw [ha, ← Nat.pos_iff_ne_zero, Set.ncard_pos]
    exact ⟨fun ⟨α, hα⟩ => ⟨_, α, hα, rfl⟩, fun ⟨_, α, hα, _⟩ => ⟨α, hα⟩⟩
  have hrect (s : N.edgeCut L → Bool) :
      ∃ (U : Set (N.readIn L → Bool)) (V : Set (↥(N.readIn L)ᶜ → Bool)),
        {x | s ∈ A x} = rectangle (N.readIn L) U V := by
    let R := {x | s ∈ N.feasibleCutStates L x}
    refine ⟨(N.readIn L).domRestrict '' R, (N.readIn L)ᶜ.domRestrict '' R, ?_⟩
    ext z
    simp only [A, R, rectangle, Set.mem_toFinset, mem_ofPred_eq, mem_image,
      and_comm (a := s ∈ N.feasibleCutStates L _)]
    exact N.mem_feasibleCutStates_iff L s z
  have H := abs_correlation_quadForm_le_of_binomialTail Q (N.readIn L) N.accepted A he hrect hd
  simp only [ha, Fintype.card_fun, Fintype.card_bool, Set.fintypeCard_eq_ncard,
    Nat.cast_pow, Nat.cast_ofNat] at H
  refine binomialTail_of_gap (abs_correlation_le_one _ _) (by positivity) (by positivity)
    hr ?_ (by positivity) ht (by positivity) hgap H
  exact_mod_cast binomial_choose_sum_width (N.edgeCut L).ncard d

end Cslib.Circuits.Frontier
