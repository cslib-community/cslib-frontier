/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Probability.FinDistCoin
public import Mathlib.Algebra.Order.BigOperators.Expect
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.SchwartzZippel
import Mathlib.Data.Fintype.Powerset

/-!
# Cylinders, densities and supports of low degree on the Boolean cube

The cylinder `B^R` of a set `B` of points of the cube along a set `R` of coordinates consists of
the points from which `B` can be reached by changing only coordinates in `R`
(`Cslib.BitString.cylinder`). The uniform density of a set is `Cslib.BitString.density`, and the
random set that contains each coordinate `i` independently with probability `p i` is
`Cslib.BitString.randomSubset`. A set is a *support of degree `k`* if it is the set of nonzeros of
a real function of degree at most `k` (`Cslib.BitString.IsSupport`). Unions of such supports are
again supports of degree `k`, because a generic linear combination of two functions is nonzero
wherever one of them is, and a nonempty support of degree `k` has density at least `2⁻ᵏ` by the
Schwartz–Zippel lemma.

This is Section 2.1 and Lemma 3.1(c,d) of [AnthropicCryptoNotes2026OrProbabilisticDegree].

## Main definitions

* `Cslib.BitString.cylinder`, `Cslib.BitString.density`, `Cslib.BitString.randomSubset`,
  `Cslib.BitString.IsSupport`, `Cslib.BitString.flipOn`.

## Main results

* `Cslib.BitString.IsSupport.biUnion`: **Lemma 3.1(d)**, finite unions of supports of degree `k`.
* `Cslib.BitString.one_div_two_pow_le_density_support`: **Lemma 3.1(c)**, the Schwartz–Zippel
  lemma as a density bound.
* `Cslib.BitString.expect_pow_card_inter_le`: a sparse random set meets a fixed set in few
  elements.

## References

* [Claude (Anthropic crypto-notes 000209), *The probabilistic degree of OR over the reals is
  logarithmic*, Sections 2.1 and 3][AnthropicCryptoNotes2026OrProbabilisticDegree]
-/

public section

namespace Cslib.BitString

open Finset Cslib.Probability
open scoped BigOperators

variable {ι : Type*} {B B' : Set (ι → Bool)} {R R' : Finset ι}

/-! ### Cylinders -/

/-- The cylinder `B^R`: the points from which `B` can be reached by changing only coordinates in
`R`. -/
@[expose] def cylinder (B : Set (ι → Bool)) (R : Finset ι) : Set (ι → Bool) :=
  {x | ∃ y ∈ B, ∀ i ∉ R, y i = x i}

theorem subset_cylinder (B : Set (ι → Bool)) (R : Finset ι) : B ⊆ cylinder B R :=
  fun x hx => ⟨x, hx, fun _ _ => rfl⟩

theorem cylinder_mono (hB : B ⊆ B') (hR : R ⊆ R') : cylinder B R ⊆ cylinder B' R' :=
  fun _ ⟨y, hy, agree⟩ => ⟨y, hB hy, fun i hi => agree i fun h => hi (hR h)⟩

@[simp]
theorem cylinder_empty (B : Set (ι → Bool)) : cylinder B ∅ = B := by
  refine Set.Subset.antisymm (fun x ⟨y, hy, agree⟩ => ?_) (subset_cylinder B ∅)
  rwa [← funext fun i => agree i (notMem_empty i)]

/-- The point `x` with the coordinates in `S` flipped. -/
@[expose] def flipOn [DecidableEq ι] (x : ι → Bool) (S : Finset ι) : ι → Bool :=
  fun i => xor (x i) (decide (i ∈ S))

@[simp]
theorem flipOn_empty [DecidableEq ι] (x : ι → Bool) : flipOn x ∅ = x := by
  ext
  simp [flipOn]

/-- A point that agrees with `x` outside `R` is reached by flipping some coordinates of `R`. -/
theorem exists_flipOn_eq [DecidableEq ι] {x y : ι → Bool} (agree : ∀ i ∉ R, y i = x i) :
    ∃ S ⊆ R, flipOn x S = y := by
  refine ⟨{i ∈ R | y i ≠ x i}, filter_subset _ _, funext fun i => ?_⟩
  by_cases hi : i ∈ R
  · cases hx : x i <;> cases hy : y i <;> simp [flipOn, hi, hx, hy]
  · simp [flipOn, hi, agree i hi]

/-! ### Supports of low degree -/

/-- `B` is a *support of degree `k`*: the set of nonzeros of a real function of degree at most
`k` on the cube. -/
@[expose] def IsSupport (k : ℕ) (B : Set (ι → Bool)) : Prop :=
  ∃ Q ∈ lowDegree ℝ ι k, Function.support Q = B

theorem IsSupport.mono {k k' : ℕ} (h : IsSupport k B) (hk : k ≤ k') : IsSupport k' B :=
  let ⟨Q, hQ, hB⟩ := h
  ⟨Q, lowDegree_mono hk hQ, hB⟩

/-- A generic linear combination of two functions is nonzero wherever one of them is. -/
theorem IsSupport.union [Finite ι] {k : ℕ} (hB : IsSupport k B) (hB' : IsSupport k B') :
    IsSupport k (B ∪ B') := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨Q, hQ, rfl⟩ := hB
  obtain ⟨Q', hQ', rfl⟩ := hB'
  obtain ⟨a, generic⟩ := Infinite.exists_notMem_finset (univ.image fun x => -Q x / Q' x)
  refine ⟨fun x => Q x + a * Q' x,
    (lowDegree ℝ ι k).add_mem hQ ((lowDegree ℝ ι k).smul_mem a hQ'), Set.ext fun x => ?_⟩
  by_cases h : Q' x = 0
  · simp [h]
  · refine iff_of_true (fun zero => generic (mem_image.2 ⟨x, mem_univ x, ?_⟩)) (Or.inr h)
    rw [div_eq_iff h]
    linarith [show Q x + a * Q' x = 0 from zero]

/-- **Lemma 3.1(d).** A finite union of supports of degree `k` is a support of degree `k`. -/
theorem IsSupport.biUnion [Finite ι] {k : ℕ} {α : Type*} {s : Finset α} {B : α → Set (ι → Bool)}
    (h : ∀ a ∈ s, IsSupport k (B a)) : IsSupport k {x | ∃ a ∈ s, x ∈ B a} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, (lowDegree ℝ ι k).zero_mem, by simp⟩
  | insert a s _ ih =>
    simp only [mem_insert, exists_eq_or_imp, forall_eq_or_imp] at h ⊢
    exact h.1.union (ih h.2)

variable [Fintype ι] [DecidableEq ι]

/-! ### The uniform density -/

open scoped Classical in
/-- The uniform density of a set of points of the cube. -/
@[expose] noncomputable def density (B : Set (ι → Bool)) : ℝ :=
  𝔼 x, if x ∈ B then (1 : ℝ) else 0

open scoped Classical in
theorem density_eq_card_div (B : Set (ι → Bool)) :
    density B = #{x | x ∈ B} / 2 ^ Fintype.card ι := by
  simp only [density, Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
    sum_boole, Nat.cast_pow, Nat.cast_ofNat]

theorem density_nonneg (B : Set (ι → Bool)) : 0 ≤ density B :=
  expect_nonneg fun _ _ => by split_ifs <;> norm_num

theorem density_le_one (B : Set (ι → Bool)) : density B ≤ 1 := by
  classical
  rw [density_eq_card_div, div_le_one (by positivity)]
  have := card_le_univ (univ.filter fun x : ι → Bool => x ∈ B)
  rw [Fintype.card_fun, Fintype.card_bool] at this
  exact_mod_cast this

theorem density_mono (h : B ⊆ B') : density B ≤ density B' :=
  expect_le_expect fun x _ => by
    by_cases hx : x ∈ B
    · simp [hx, h hx]
    · simp only [hx, ↓reduceIte]
      split_ifs <;> norm_num

theorem density_pos (h : B.Nonempty) : 0 < density B := by
  classical
  obtain ⟨x, hx⟩ := h
  rw [density_eq_card_div]
  exact div_pos (Nat.cast_pos.2 (card_pos.2 ⟨x, by simpa using hx⟩)) (by positivity)

theorem density_diff (h : B ⊆ B') : density (B' \ B) = density B' - density B := by
  simp only [density, ← expect_sub_distrib]
  refine expect_congr rfl fun x _ => ?_
  by_cases hx : x ∈ B
  · simp [hx, h hx]
  · by_cases hx' : x ∈ B' <;> simp [hx, hx']

/-! ### Random subsets -/

/-- The random set that contains each coordinate `i` independently with probability `p i`. -/
@[expose] noncomputable def randomSubset (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    FinDist ℝ (Finset ι) :=
  (FinDist.pi fun i => FinDist.coin (p i) (hp i).1 (hp i).2).map fun R =>
    univ.filter fun i => R i = true

/-- The expectation over a random subset is the expectation over its independent indicator. -/
theorem expect_randomSubset (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) (g : Finset ι → ℝ) :
    (randomSubset p hp).expect g =
      (FinDist.pi fun i => FinDist.coin (p i) (hp i).1 (hp i).2).expect
        fun R => g (univ.filter fun i => R i = true) :=
  FinDist.expect_map _ _ _

/-- A sparse random set meets a fixed set `S` in few elements: the mean of `c ^ #(S ∩ R)` is at
most `(1 + η (c - 1)) ^ #S` when every rate is at most `η` and `1 ≤ c`. -/
theorem expect_pow_card_inter_le {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) {η c : ℝ}
    (hpη : ∀ i, p i ≤ η) (hc : 1 ≤ c) (S : Finset ι) :
    ((randomSubset p hp).expect fun R => c ^ #(S ∩ R)) ≤ (1 + η * (c - 1)) ^ #S := by
  rw [expect_randomSubset]
  have hprod (R : ι → Bool) : c ^ #(S ∩ univ.filter fun i => R i = true) =
      ∏ i, if i ∈ S ∧ R i = true then c else 1 := by
    rw [prod_ite, prod_const_one, mul_one, prod_const]
    congr 2
    ext i
    simp
  simp only [hprod]
  rw [FinDist.expect_pi_prod _ (fun i b => if i ∈ S ∧ b = true then c else 1),
    ← prod_subset (subset_univ S) fun i _ hi => by simp [hi, FinDist.expect_const], ← prod_const]
  refine prod_le_prod₀ (fun i _ => FinDist.expect_nonneg _ fun b => by
    split_ifs <;> linarith) fun i hi => ?_
  rw [FinDist.expect_coin]
  simp only [hi, true_and, ite_true, Bool.false_eq_true, ite_false]
  nlinarith [(hp i).1, hpη i]

/-- **Lemma 3.1(c)**, the Schwartz–Zippel lemma on the cube: a nonzero function of degree at most
`k` is nonzero on a fraction at least `2⁻ᵏ` of the cube. -/
theorem one_div_two_pow_le_density_support {k : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι k) (ne : (Function.support f).Nonempty) :
    1 / 2 ^ k ≤ density (Function.support f) := by
  classical
  obtain ⟨x, hx⟩ := ne
  have count := card_ne_zero_ge_of_mem_lowDegree hf ⟨x, hx⟩
  rw [density_eq_card_div, le_div_iff₀ (by positivity), one_div, inv_mul_le_iff₀ (by positivity)]
  have hpow : (2 : ℝ) ^ Fintype.card ι ≤ 2 ^ k * 2 ^ (Fintype.card ι - k) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : (2 : ℝ) ^ (Fintype.card ι - k) ≤ #(univ.filter fun x : ι → Bool => f x ≠ 0) := by
    exact_mod_cast (by convert count)
  refine this.trans_eq ?_
  congr 2
  ext y
  simp only [mem_filter, mem_univ, true_and, Function.mem_support]

end Cslib.BitString
