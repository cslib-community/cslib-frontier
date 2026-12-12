/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.CutMultiplicity
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Computability.Circuit.Frontier.Correlation.RealRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# First- and second-moment bounds for overlaps of rectangles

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
* `binomialSignWeight` gives the degree-`j` coefficient of the truncated inclusion--exclusion
  sign polynomial.
* `abs_correlation_quadForm_le_of_binomialTailL2` instead applies the real-rank Lindsey bound to
  the whole truncated sign matrix. Its Frobenius norm is the exact second moment of the
  polynomial, and `abs_correlation_quadForm_le_of_binomialTailSecondMoment` bounds it by the
  first two moments of the binomial error.
* `Network.abs_correlation_le_of_binomialTailSecondMoment` gives the corresponding feasible-state
  cut obstruction without the additive `d + 3` loss in the first-moment rank-gap condition.

These bounds combine the classical alternating binomial sum with Lindsey's lemma on
rectangle intersections. The application to average multiplicities is original here.
-/

public section

namespace Cslib.Circuits.Frontier
open Set Matrix
open scoped Finset

variable {ι κ : Type*}

/-- The first `d` binomial coefficients of `m` are controlled by the degree-`d`
ambiguity tail. Both coefficients are sharp: the constant term is attained at `m = d`, and the
tail coefficient is forced by `m = d + 1`. -/
theorem sum_choose_le_pow_add_tail (m d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), m.choose j ≤
      2 ^ d + (2 ^ d - 1) * (m - 1).choose d := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    rcases m with _ | _ | m
    · simpa [Finset.sum_range_succ'] using (Nat.one_le_two_pow (n := d + 1))
    · simpa [Finset.sum_range_succ', Nat.choose_succ_succ, pow_succ] using
        Nat.mul_le_mul_right 2 (Nat.one_le_two_pow (n := d))
    · have hx := (Finset.sum_range_succ' (m + 1).choose (d + 1)).symm.trans
        (Finset.sum_range_succ _ _)
      rw [Nat.choose_zero_right] at hx
      rw [Finset.sum_range_succ', Nat.choose_zero_right]
      simp_rw [Nat.choose_succ_succ (m + 1), Nat.succ_eq_add_one]
      rw [Finset.sum_add_distrib, Nat.add_sub_cancel]
      have hh : m.choose d ≤ (m + 1).choose (d + 1) := by rw [Nat.choose_succ_succ]; omega
      have h := (ih (m + 1)).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _)
      have he' : 2 ^ (d + 1) - 1 = 2 * (2 ^ d - 1) + 1 := by
        have := Nat.one_le_two_pow (n := d)
        rw [pow_succ]
        omega
      rw [he', add_mul, one_mul, mul_assoc]
      have := pow_succ 2 d
      omega

/-- Coefficient of degree `j` in the truncated sign form of inclusion--exclusion. -/
@[expose] def binomialSignWeight (j : ℕ) : ℝ :=
  (if j = 0 then 1 else 0) - 2 * (-1) ^ j

/-- The truncated inclusion--exclusion sign has exact error
`2 * (m - 1).choose d` at multiplicity `m`. -/
theorem binomialSignWeight_error (m d : ℕ) (hd : 0 < d) :
    |(if m = 0 then (-1 : ℝ) else 1) -
      ∑ j ∈ Finset.range (d + 1), binomialSignWeight j * m.choose j| =
        2 * ((m - 1).choose d : ℝ) := by
  simp only [binomialSignWeight, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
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

/-- Finite subsets of `κ` with cardinality at most `d`. -/
def subsetsUpTo (κ : Type*) [Fintype κ] (d : ℕ) :=
  (Finset.univ : Finset (Finset κ)).filter (fun t => t.card ≤ d)

/-- Sum a cardinality-dependent weight over all subsets of size at most `d`.
The result is the corresponding truncated binomial transform. -/
theorem sum_subsets_card [Fintype κ] [DecidableEq κ] (d : ℕ) (f : ℕ → ℝ) (A : Finset κ) :
    ∑ t ∈ subsetsUpTo κ d, (if t ⊆ A then f t.card else 0) =
      ∑ j ∈ Finset.range (d + 1), f j * A.card.choose j := by
  have he : (subsetsUpTo κ d).filter (· ⊆ A) =
      (Finset.range (d + 1)).biUnion A.powersetCard := by
    ext t
    simp [subsetsUpTo, and_comm]
  rw [← Finset.sum_filter, he, Finset.sum_biUnion fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun t hi hj =>
      hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl fun t ht => congrArg f (Finset.mem_powersetCard.mp ht).2,
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

open Classical in
private theorem sum_weighted_signedCount [DecidableEq κ] (S : Set (ι → Bool))
    (A : (ι → Bool) → Finset κ) (d : ℕ) :
    ∑ t ∈ subsetsUpTo κ d, binomialSignWeight t.card * signedCount S {x | t ⊆ A x} =
      ∑ x, (∑ t ∈ subsetsUpTo κ d, if t ⊆ A x then binomialSignWeight t.card else 0) *
        (if x ∈ S then (1 : ℝ) else -1) := by
  have hsc (t : Finset κ) :
      binomialSignWeight t.card * signedCount S {x | t ⊆ A x} =
        ∑ x, (if t ⊆ A x then binomialSignWeight t.card else 0) *
          (if x ∈ S then (1 : ℝ) else -1) := by
    rw [signedCount_eq_sum, Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by by_cases ht : t ⊆ A x <;> simp [ht]
  simp_rw [hsc]
  rw [Finset.sum_comm (s := subsetsUpTo κ d)]
  simp_rw [Finset.sum_mul]

private theorem signed_error (S T : Set (ι → Bool)) (A : (ι → Bool) → Finset κ)
    (hT : ∀ x, x ∈ T ↔ (A x).card ≠ 0) {d : ℕ} (hd : 0 < d) :
    |correlation S T * Fintype.card (ι → Bool) -
      ∑ t ∈ subsetsUpTo κ d, binomialSignWeight t.card * signedCount S {x | t ⊆ A x}| ≤
        2 * ∑ x, (((A x).card - 1).choose d : ℝ) := by
  classical
  let s (x : ι → Bool) : ℝ := if x ∈ S then 1 else -1
  rw [correlation_mul_card_eq_sum, sum_weighted_signedCount, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have he : (if x ∈ S ↔ x ∈ T then (1 : ℝ) else -1) =
      (if (A x).card = 0 then (-1 : ℝ) else 1) * s x := by
    by_cases hs : x ∈ S <;> by_cases ha : (A x).card = 0 <;> simp [s, hs, hT, ha]
  rw [he, ← sub_mul, abs_mul,
    show |s x| = 1 by simp [s, apply_ite abs], mul_one, sum_subsets_card,
      binomialSignWeight_error _ _ hd]

private theorem sum_mass (A : (ι → Bool) → Finset κ) (d : ℕ) :
    ∑ t ∈ subsetsUpTo κ d, ({x | t ⊆ A x}.ncard : ℝ) ≤
      Fintype.card (ι → Bool) * (2 : ℝ) ^ d +
        (2 ^ d - 1) * ∑ x, (((A x).card - 1).choose d : ℝ) := by
  classical
  have hcard (t : Finset κ) : ({x | t ⊆ A x}.ncard : ℝ) = ∑ x, if t ⊆ A x then 1 else 0 := by
    rw [Finset.sum_boole, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  simp_rw [hcard]
  rw [Finset.sum_comm, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [sum_subsets_card d (fun _ => 1) (A x)]
  simp only [one_mul]
  have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  exact_mod_cast sum_choose_le_pow_add_tail (A x).card d

private theorem weighted_rectangles (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (A : (ι → Bool) → Finset κ)
    (hr : ∀ t : Finset κ, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | t ⊆ A x} = rectangle X U V) (d : ℕ) :
    let S := {x | BitString.quadForm Q x}
    let N := (Fintype.card (ι → Bool) : ℝ)
    let B : ℝ := ∑ j ∈ Finset.range (d + 1), (Fintype.card κ).choose j
    let M : ℝ := N * 2 ^ d + (2 ^ d - 1) * ∑ x, (((A x).card - 1).choose d : ℝ)
    |∑ t ∈ subsetsUpTo κ d, binomialSignWeight t.card * signedCount S {x | t ⊆ A x}| ≤
      2 * √(B * M * N / 2 ^ (Q + Qᵀ).cutRank X) := by
  classical
  intro S N B M
  let D := subsetsUpTo κ d
  have hK : (0 : ℝ) < 2 ^ (Q + Qᵀ).cutRank X := by positivity
  have hn : N = 2 ^ Fintype.card ι := by simp [N, Fintype.card_bool]
  have hc : (D.card : ℝ) = B := by
    simpa [D, B] using sum_subsets_card d (fun _ => 1) (Finset.univ : Finset κ)
  have hw (j : ℕ) : |binomialSignWeight j| ≤ 2 := by
    by_cases hj : j = 0
    · norm_num [hj, binomialSignWeight]
    · rw [binomialSignWeight, ite_eq_right hj, zero_sub, abs_neg, abs_mul]
      simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
    (b := 2 * ∑ t ∈ D, |signedCount S {x | t ⊆ A x}|) ?_ ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hw _) (abs_nonneg _)
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by norm_num)
  rw [le_div_iff₀ hK]
  refine (mul_le_mul_of_nonneg_right
    (sq_sum_le_card_mul_sum_sq (s := D) (f := fun t => |signedCount S {x | t ⊆ A x}|))
    hK.le).trans ?_
  rw [← hc, mul_assoc, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_mass A d) (Nat.cast_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  obtain ⟨U, V, he⟩ := hr t
  rw [sq_abs, hn, he]
  exact sq_signedCount_quadForm_rectangle_mul_le Q X U V

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- Intersect singleton-indexed rectangles to obtain the rectangle for a finite subset. -/
theorem subset_rectangles_of_singletons (X : Set ι)
    (A : (ι → Bool) → Finset κ)
    (hr : ∀ s, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ A x} = rectangle X U V) (t : Finset κ) :
    ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | t ⊆ A x} = rectangle X U V := by
  classical
  choose U V huv using hr
  refine ⟨⋂ s ∈ t, U s, ⋂ s ∈ t, V s, ?_⟩
  ext x
  have h (i : κ) : i ∈ A x ↔ X.domRestrict x ∈ U i ∧ Xᶜ.domRestrict x ∈ V i :=
    Set.ext_iff.mp (huv i) x
  simp only [Set.mem_ofPred_eq, Finset.subset_iff, h, rectangle, mem_iInter, forall_and]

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
    let M := N * 2 ^ d + (2 ^ d - 1) * E
    |correlation {x | BitString.quadForm Q x} T| * N ≤
      2 * E + 2 * √(B * M * N / 2 ^ (Q + Qᵀ).cutRank X) := by
  classical
  intro N E B M
  simpa only [sub_add_cancel, abs_mul, Nat.abs_cast] using
    (abs_add_le _ _).trans
      (add_le_add (signed_error {x | BitString.quadForm Q x} T A hT hd)
        (weighted_rectangles Q X A (subset_rectangles_of_singletons X A hr) d))

open Classical in
omit [Fintype ι] [DecidableEq ι] in
private theorem rank_binomialSign_le [Finite ι] (X : Set ι) (A : (ι → Bool) → Finset κ)
    (hr : ∀ s, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ A x} = rectangle X U V) (d : ℕ) :
    ((Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      ∑ j ∈ Finset.range (d + 1), binomialSignWeight j *
        ((A ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm
          (p, q))).card.choose j : ℝ)).rank : ℝ) ≤
      ∑ j ∈ Finset.range (d + 1), ((Fintype.card κ).choose j : ℝ) := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
  let D := subsetsUpTo κ d
  choose U V huv using subset_rectangles_of_singletons X A hr
  let L (t : Finset κ) (p : X → Bool) : ℝ :=
    if p ∈ U t then binomialSignWeight t.card else 0
  let R (t : Finset κ) (q : ↥Xᶜ → Bool) : ℝ := if q ∈ V t then 1 else 0
  have hmem (t : Finset κ) (p : X → Bool) (q : ↥Xᶜ → Bool) :
      t ⊆ A (e.symm (p, q)) ↔ p ∈ U t ∧ q ∈ V t := by
    have h := Set.ext_iff.mp (huv t) (e.symm (p, q))
    have hp : X.domRestrict (e.symm (p, q)) = p :=
      congrArg Prod.fst (e.apply_symm_apply (p, q))
    have hq : Xᶜ.domRestrict (e.symm (p, q)) = q :=
      congrArg Prod.snd (e.apply_symm_apply (p, q))
    simpa [rectangle, hp, hq] using h
  have hM : (Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      ∑ j ∈ Finset.range (d + 1), binomialSignWeight j *
        ((A (e.symm (p, q))).card.choose j : ℝ)) =
      ∑ t ∈ D, Matrix.of fun p q => L t p * R t q := by
    ext p q
    simp only [← sum_subsets_card, Matrix.of_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hmem t p q]
    by_cases hp : p ∈ U t <;> by_cases hq : q ∈ V t <;> simp [L, R, hp, hq]
  have hcard : (D.card : ℝ) = ∑ j ∈ Finset.range (d + 1), ((Fintype.card κ).choose j : ℝ) := by
    simpa [D] using sum_subsets_card d (fun _ => 1) (Finset.univ : Finset κ)
  rw [hM, ← hcard]
  exact_mod_cast (Matrix.rank_finset_sum_le D _).trans
    ((Finset.sum_le_sum fun t _ => Matrix.rank_outer_le_one (L t) (R t)).trans (by simp))

open Classical in
omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
private theorem abs_sub_binomialSign_eq (T : Set (ι → Bool)) (A : (ι → Bool) → Finset κ)
    (hT : ∀ x, x ∈ T ↔ (A x).card ≠ 0) {d : ℕ} (hd : 0 < d) (x : ι → Bool) :
    |(if x ∈ T then (1 : ℝ) else -1) -
      ∑ j ∈ Finset.range (d + 1), binomialSignWeight j * ((A x).card.choose j : ℝ)| =
        2 * (((A x).card - 1).choose d : ℝ) := by
  have hsign : (if x ∈ T then (1 : ℝ) else -1) = if (A x).card = 0 then -1 else 1 := by
    by_cases ha : (A x).card = 0 <;> simp [hT, ha]
  rw [hsign, binomialSignWeight_error _ _ hd]

/-- **Second-moment inclusion--exclusion bound.** The rank of the truncated sign-polynomial
matrix is at most the number of rectangle intersections of degree at most `d`, while its
Frobenius norm is exactly the second moment `P` below. This can be strictly sharper than
`abs_correlation_quadForm_le_of_binomialTail`, which bounds each rectangle separately. -/
theorem abs_correlation_quadForm_le_of_binomialTailL2
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (T : Set (ι → Bool)) (A : (ι → Bool) → Finset κ)
    (hT : ∀ x, x ∈ T ↔ (A x).card ≠ 0)
    (hr : ∀ s, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ A x} = rectangle X U V) {d : ℕ} (hd : 0 < d) :
    let N := (Fintype.card (ι → Bool) : ℝ)
    let E := ∑ x, (((A x).card - 1).choose d : ℝ)
    let B : ℝ := ∑ j ∈ Finset.range (d + 1), (Fintype.card κ).choose j
    let P : ℝ := ∑ x, (∑ j ∈ Finset.range (d + 1),
      binomialSignWeight j * ((A x).card.choose j : ℝ)) ^ 2
    |correlation {x | BitString.quadForm Q x} T| * N ≤
      2 * E + √(B * P * N / 2 ^ (Q + Qᵀ).cutRank X) := by
  classical
  intro N E B P
  let F : (ι → Bool) → ℝ := fun x =>
    ∑ j ∈ Finset.range (d + 1), binomialSignWeight j * ((A x).card.choose j : ℝ)
  have H := abs_correlation_quadForm_mul_card_le_of_weightedRank Q T X F
  dsimp only [F] at H
  simp_rw [abs_sub_binomialSign_eq T A hT hd, ← Finset.mul_sum] at H
  refine H.trans ?_
  have hrank : _ ≤ B := rank_binomialSign_le X A hr d
  gcongr

/-- Control the Frobenius term by the first and second moments of the binomial approximation
error. The degree-`d` sign polynomial has squared value at most `1 + 4e + 4e²` on an input
whose error magnitude is `2e`. -/
theorem abs_correlation_quadForm_le_of_binomialTailSecondMoment
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (T : Set (ι → Bool)) (A : (ι → Bool) → Finset κ)
    (hT : ∀ x, x ∈ T ↔ (A x).card ≠ 0)
    (hr : ∀ s, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ A x} = rectangle X U V) {d : ℕ} (hd : 0 < d) :
    let N := (Fintype.card (ι → Bool) : ℝ)
    let E₁ := ∑ x, (((A x).card - 1).choose d : ℝ)
    let E₂ := ∑ x, (((A x).card - 1).choose d : ℝ) ^ 2
    let B : ℝ := ∑ j ∈ Finset.range (d + 1), (Fintype.card κ).choose j
    |correlation {x | BitString.quadForm Q x} T| * N ≤
      2 * E₁ + √(B * (N + 4 * E₁ + 4 * E₂) * N /
        2 ^ (Q + Qᵀ).cutRank X) := by
  classical
  intro N E₁ E₂ B
  let F : (ι → Bool) → ℝ := fun x =>
    ∑ j ∈ Finset.range (d + 1), binomialSignWeight j * ((A x).card.choose j : ℝ)
  have H := abs_correlation_quadForm_mul_card_le_of_weightedRankSecondMoment Q T X F
  dsimp only [F] at H
  simp_rw [abs_sub_binomialSign_eq T A hT hd, mul_pow, ← Finset.mul_sum] at H
  refine H.trans ?_
  have hrank : _ ≤ B := rank_binomialSign_le X A hr d
  have hC : N + 2 * (2 * E₁) + 2 ^ 2 * E₂ = N + 4 * E₁ + 4 * E₂ := by ring
  rw [hC]
  gcongr

variable {V E : Type*} [Finite E]

/-- The number of subsets of size at most `d` of a `2 ^ w`-element set is at most
`2 ^ ((w + 1) * d)`. -/
theorem sum_choose_two_pow_le (w d : ℕ) :
    (∑ j ∈ Finset.range (d + 1), (2 ^ w : ℕ).choose j) ≤ 2 ^ ((w + 1) * d) := by
  calc
    _ ≤ ∑ _j ∈ Finset.range (d + 1), (2 ^ w : ℕ) ^ d := by
      refine Finset.sum_le_sum fun j hj => (Nat.choose_le_pow _ _).trans ?_
      exact Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_range, pow_mul, pow_succ, mul_pow, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := d))

private theorem tail_of_gap {a N K B r δ T : ℝ} {d w : ℕ}
    (ha : |a| ≤ 1) (hn : 0 < N) (hk : 0 < K) (hr : 0 ≤ r)
    (hb : B ≤ 2 ^ ((w + 1) * d)) (hB : 0 ≤ B)
    (hT : T ≤ δ * N) (ht : 0 ≤ T)
    (hgap : 2 ^ ((w + 1) * d + d + 3) ≤ r ^ 2 * K)
    (hc : |a| * N ≤ 2 * T +
      2 * √(B * (N * 2 ^ d + (2 ^ d - 1) * T) * N / K)) :
    |a| ≤ 2 * δ + r := by
  by_cases hδ : 1 ≤ 2 * δ
  · exact ha.trans (hδ.trans (le_add_of_nonneg_right hr))
  let M := N * 2 ^ d + (2 ^ d - 1) * T
  have hm : M ≤ 2 ^ (d + 1) * N := by
    have h2 : 2 * T ≤ N := by linarith only [hT, mul_lt_mul_of_pos_right (lt_of_not_ge hδ) hn]
    have hTN : T ≤ N := by linarith
    have hmul : (2 : ℝ) ^ d * T ≤ 2 ^ d * N :=
      mul_le_mul_of_nonneg_left hTN (by positivity)
    have hcoef : ((2 : ℝ) ^ d - 1) * T ≤ 2 ^ d * T := by nlinarith
    unfold M
    rw [pow_succ]
    nlinarith
  have hs : √(B * M * N / K) ≤ r * N / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ hk).mpr ?_⟩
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
  linarith [mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 2)]

omit [Fintype ι] [DecidableEq ι] in
/-- Represent feasible cut states by finite sets whose singleton membership fibers are
rectangles across the network's input partition. -/
theorem Network.exists_feasibleCutStateData
    (N : Network Bool ι V E) (L : Set V) :
    ∃ A : (ι → Bool) → Finset (N.edgeCut L → Bool),
      (∀ x, (A x).card = (N.feasibleCutStates L x).ncard) ∧
      (∀ x, x ∈ N.accepted ↔ (A x).card ≠ 0) ∧
      ∀ s, ∃ (U : Set (N.readIn L → Bool)) (V : Set (↥(N.readIn L)ᶜ → Bool)),
        {x | s ∈ A x} = rectangle (N.readIn L) U V := by
  classical
  let := Fintype.ofFinite ↥(N.edgeCut L)
  let A := fun x => (N.feasibleCutStates L x).toFinset
  have ha (x) : (A x).card = (N.feasibleCutStates L x).ncard := by
    rw [ncard_eq_toFinset_card']
  refine ⟨A, ha, ?_, ?_⟩
  · intro x
    rw [ha, ← Nat.pos_iff_ne_zero, Set.ncard_pos, N.nonempty_feasibleCutStates_iff]
  · intro s
    let R := {x | s ∈ N.feasibleCutStates L x}
    refine ⟨(N.readIn L).domRestrict '' R, (N.readIn L)ᶜ.domRestrict '' R, ?_⟩
    ext z
    simp only [A, R, rectangle, Set.mem_toFinset, mem_ofPred_eq, mem_image,
      and_comm (a := s ∈ N.feasibleCutStates L _)]
    exact N.mem_feasibleCutStates_iff L s z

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
  obtain ⟨A, ha, he, hrect⟩ := N.exists_feasibleCutStateData L
  have H := abs_correlation_quadForm_le_of_binomialTail Q (N.readIn L) N.accepted A he hrect hd
  simp only [ha, Fintype.card_fun, Fintype.card_bool, Set.fintypeCard_eq_ncard,
    Nat.cast_pow, Nat.cast_ofNat] at H
  refine tail_of_gap (abs_correlation_le_one _ _) (by positivity) (by positivity)
    hr ?_ (by positivity) ht (by positivity) hgap H
  exact_mod_cast sum_choose_two_pow_le (N.edgeCut L).ncard d

/-- **Frobenius/second-moment feasible-state bound.** Specializes
`abs_correlation_quadForm_le_of_binomialTailSecondMoment` (via
`abs_correlation_quadForm_le_of_binomialTailL2`) to the feasible cut states of a network. If the
normalized first moment of the binomial error is at most `δ` and the normalized second moment is
at most `τ²`, the Frobenius multiplier is `√(1 + 4δ + 4τ²)` (equal to `1` when the ambiguity tail
vanishes), without the additive `d + 3` rank-gap loss in
`Network.abs_correlation_le_of_binomialTail`. -/
theorem Network.abs_correlation_le_of_binomialTailSecondMoment
    (N : Network Bool ι V E) (L : Set V) (Q : Matrix ι ι (ZMod 2))
    {d : ℕ} (hd : 0 < d) {δ τ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ)) ≤
      δ * 2 ^ Fintype.card ι)
    (ht2 : (∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ) ^ 2) ≤
      τ ^ 2 * 2 ^ Fintype.card ι)
    (hgap : (2 : ℝ) ^ (((N.edgeCut L).ncard + 1) * d) ≤
      r ^ 2 * 2 ^ (Q + Qᵀ).cutRank (N.readIn L)) :
    |correlation {x | BitString.quadForm Q x} N.accepted| ≤
      2 * δ + √(1 + 4 * δ + 4 * τ ^ 2) * r := by
  classical
  let := Fintype.ofFinite ↥(N.edgeCut L)
  obtain ⟨A, ha, he, hrect⟩ := N.exists_feasibleCutStateData L
  have H := abs_correlation_quadForm_le_of_binomialTailSecondMoment
    Q (N.readIn L) N.accepted A he hrect hd
  simp only [ha, Fintype.card_fun, Fintype.card_bool, Set.fintypeCard_eq_ncard,
    Nat.cast_pow, Nat.cast_ofNat] at H
  let NR : ℝ := 2 ^ Fintype.card ι
  let K : ℝ := 2 ^ (Q + Qᵀ).cutRank (N.readIn L)
  let B : ℝ := ∑ j ∈ Finset.range (d + 1), ((2 ^ (N.edgeCut L).ncard).choose j : ℕ)
  let T : ℝ := ∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ)
  let T2 : ℝ := ∑ x, (((N.feasibleCutStates L x).ncard - 1).choose d : ℝ) ^ 2
  have hn : 0 < NR := by positivity
  have hk : 0 < K := by positivity
  have hB : B ≤ 2 ^ (((N.edgeCut L).ncard + 1) * d) := by
    dsimp only [B]
    exact_mod_cast sum_choose_two_pow_le (N.edgeCut L).ncard d
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  have hδ : 0 ≤ δ := by nlinarith
  have hc : 0 ≤ 1 + 4 * δ + 4 * τ ^ 2 := by positivity
  have hmass : NR + 4 * T + 4 * T2 ≤ (1 + 4 * δ + 4 * τ ^ 2) * NR := by
    calc
      _ ≤ NR + 4 * (δ * NR) + 4 * (τ ^ 2 * NR) := by gcongr
      _ = (1 + 4 * δ + 4 * τ ^ 2) * NR := by ring
  have hmain : √(B * (NR + 4 * T + 4 * T2) * NR / K) ≤
      √(1 + 4 * δ + 4 * τ ^ 2) * r * NR := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (div_le_iff₀ hk).mpr ?_⟩
    calc
      B * (NR + 4 * T + 4 * T2) * NR ≤
          2 ^ (((N.edgeCut L).ncard + 1) * d) *
            ((1 + 4 * δ + 4 * τ ^ 2) * NR) * NR := by gcongr
      _ ≤ (r ^ 2 * K) * ((1 + 4 * δ + 4 * τ ^ 2) * NR) * NR := by gcongr
      _ = (1 + 4 * δ + 4 * τ ^ 2) * r ^ 2 * NR ^ 2 * K := by ring
      _ = √(1 + 4 * δ + 4 * τ ^ 2) ^ 2 * r ^ 2 * NR ^ 2 * K := by
        rw [Real.sq_sqrt hc]
      _ = (√(1 + 4 * δ + 4 * τ ^ 2) * r * NR) ^ 2 * K := by ring
  apply le_of_mul_le_mul_right _ hn
  change |correlation {x | BitString.quadForm Q x} N.accepted| * NR ≤
    (2 * δ + √(1 + 4 * δ + 4 * τ ^ 2) * r) * NR
  change |correlation {x | BitString.quadForm Q x} N.accepted| * NR ≤
    2 * T + √(B * (NR + 4 * T + 4 * T2) * NR / K) at H
  calc
    _ ≤ 2 * T + √(B * (NR + 4 * T + 4 * T2) * NR / K) := H
    _ ≤ 2 * (δ * NR) + √(1 + 4 * δ + 4 * τ ^ 2) * r * NR := add_le_add
      (mul_le_mul_of_nonneg_left ht (by norm_num)) hmain
    _ = _ := by ring

end Cslib.Circuits.Frontier
