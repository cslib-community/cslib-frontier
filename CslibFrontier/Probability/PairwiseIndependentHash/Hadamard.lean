/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PairwiseIndependentHash
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Hadamard and simplex pairwise independent generators

For a `k`-bit seed `s : Fin k → ZMod 2`, mapping each nonzero vector `v : Fin k → ZMod 2` to the
inner product `s ⬝ᵥ v` (`Cslib.Probability.hadamardHash`, the punctured Walsh–Hadamard encoding)
generates `2 ^ k - 1` pairwise independent uniform bits from only `k` uniform random bits
(`Cslib.Probability.isPairwiseIndependentHash_hadamardHash`,
`Cslib.Probability.card_hadamardHash_domain`) [Mitzenmacher and Upfal,
Section 15.1.1][MitzenmacherUpfal2017].

More generally, over any finite field `F` of size `q`, restricting the evaluation points to vectors
`v : Fin k → F` whose first nonzero coordinate is `1` (`Cslib.Probability.IsLeadingOne`, choosing
one canonical representative from each line in `F^k`) gives the `q`-ary simplex generator
`Cslib.Probability.simplexHash`, which expands a `k`-element seed to
`∑ i < k, q ^ i = (q ^ k - 1) / (q - 1)` pairwise independent uniform elements of `F`
(`Cslib.Probability.isPairwiseIndependentHash_simplexHash`,
`Cslib.Probability.card_isLeadingOne`, `Cslib.Probability.mul_card_isLeadingOne`)
[Arora and Barak, Definition 8.14][AroraBarak09], [Vadhan, Section 3.5][Vadhan2012]. Since any two
distinct leading-one vectors achieve all pairs `(s ⬝ᵥ u, s ⬝ᵥ v) ∈ F × F`, uniformity and pairwise
independence follow directly from `Cslib.Probability.dens_filter_eq_of_shift`. Over `F = ZMod 2`, a
vector has leading nonzero entry `1` iff it is nonzero
(`Cslib.Probability.isLeadingOne_zmod2_iff`), recovering `hadamardHash` as a direct specialization.

## Main definitions

* `Cslib.Probability.IsLeadingOne`: vectors in `Fin k → F` whose first nonzero coordinate is `1`.
* `Cslib.Probability.simplexHash`: the `q`-ary simplex evaluation `s ↦ (v ↦ s ⬝ᵥ v.1)` on
  leading-one vectors over a field `F`.
* `Cslib.Probability.hadamardHash`: the binary Hadamard generator `s ↦ (v ↦ s ⬝ᵥ v.1)` on
  nonzero vectors in `Fin k → ZMod 2`.

## Main results

* `Cslib.Probability.isPairwiseIndependentHash_simplexHash`: `simplexHash` over any finite field is
  pairwise independent for every `k : ℕ`.
* `Cslib.Probability.card_isLeadingOne`, `Cslib.Probability.mul_card_isLeadingOne`: there are
  `∑ i ∈ range k, |F| ^ i` leading-one vectors in `Fin k → F`, satisfying
  `(|F| - 1) · |{v // IsLeadingOne v}| = |F| ^ k - 1`.
* `Cslib.Probability.isLeadingOne_zmod2_iff`: over `ZMod 2`, `IsLeadingOne v ↔ v ≠ 0`.
* `Cslib.Probability.isPairwiseIndependentHash_hadamardHash`: `hadamardHash` is pairwise
  independent for every `k : ℕ`.
* `Cslib.Probability.card_filter_hadamardHash_eq`,
  `Cslib.Probability.card_filter_hadamardHash_pair_eq`: exact single-bit (`2 ^ (k - 1)`) and
  two-bit (`2 ^ (k - 2)`) seed counts for `hadamardHash`.
* `Cslib.Probability.card_hadamardHash_domain`,
  `Cslib.Probability.card_seed_lt_card_output_hadamardHash`: `hadamardHash` produces `2 ^ k - 1`
  output coordinates and strictly expands the seed space for every `k ≥ 2`.

## References

* [M. Mitzenmacher, E. Upfal, *Probability and Computing: Randomization and Probabilistic
  Techniques in Algorithms and Data Analysis*, 2nd ed., Section 15.1.1][MitzenmacherUpfal2017]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 8.2][AroraBarak09]
* [S. P. Vadhan, *Pseudorandomness*, Section 3.5][Vadhan2012]
-/

@[expose] public section

namespace Cslib.Probability

open Finset

section Simplex

variable {F : Type*} {k : ℕ}

/-- A vector `v : Fin k → F` has *leading entry `1`* if some coordinate `i` satisfies `v i = 1` and
every earlier coordinate `j < i` vanishes; these vectors pick one canonical generator from each
one-dimensional subspace of `Fin k → F`. -/
def IsLeadingOne [Zero F] [One F] (v : Fin k → F) : Prop :=
  ∃ i : Fin k, v i = 1 ∧ ∀ j < i, v j = 0

instance instDecidablePredIsLeadingOne [Zero F] [One F] [DecidableEq F] :
    DecidablePred (IsLeadingOne (F := F) (k := k)) :=
  fun _ => inferInstanceAs (Decidable (∃ _i : Fin k, _))

/-- The leading-one coordinate of a vector is unique. -/
theorem IsLeadingOne.index_unique [Zero F] [One F] [NeZero (1 : F)] {v : Fin k → F}
    {i₁ i₂ : Fin k} (h₁ : v i₁ = 1 ∧ ∀ j < i₁, v j = 0) (h₂ : v i₂ = 1 ∧ ∀ j < i₂, v j = 0) :
    i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd (h₁.1.symm.trans (h₂.2 i₁ hlt)) one_ne_zero
  · rfl
  · exact absurd (h₂.1.symm.trans (h₁.2 i₂ hgt)) one_ne_zero

/-- The simplex pairwise independent generator over `F`: maps a seed `s : Fin k → F` and a
leading-one vector `v` to the dot product `s ⬝ᵥ v.val`. -/
def simplexHash [One F] [Mul F] [AddCommMonoid F] (s : Fin k → F)
    (v : {v : Fin k → F // IsLeadingOne v}) : F :=
  s ⬝ᵥ v.val

@[simp]
theorem simplexHash_apply [One F] [Mul F] [AddCommMonoid F] (s : Fin k → F)
    (v : {v : Fin k → F // IsLeadingOne v}) :
    simplexHash s v = s ⬝ᵥ v.val :=
  rfl

/-- For any two distinct leading-one vectors `u ≠ v` over a field `F`, the joint inner-product map
`s ↦ (s ⬝ᵥ u, s ⬝ᵥ v)` is surjective onto `F × F`. -/
private theorem dotProduct_pair_surjective_of_isLeadingOne [Field F]
    {u v : Fin k → F} (hu : IsLeadingOne u) (hv : IsLeadingOne v) (huv : u ≠ v) (a b : F) :
    ∃ s : Fin k → F, s ⬝ᵥ u = a ∧ s ⬝ᵥ v = b := by
  classical
  have hlt_case : ∀ {p q : Fin k → F} {i j : Fin k},
      i < j → p i = 1 → q i = 0 → q j = 1 → ∀ x y : F,
      ∃ s : Fin k → F, s ⬝ᵥ p = x ∧ s ⬝ᵥ q = y := by
    intro p q i j hij hpi hqi hqj x y
    refine ⟨Pi.single i (x - y * p j) + Pi.single j y, ?_, ?_⟩
    · simp [add_dotProduct, hpi, sub_add_cancel]
    · simp [add_dotProduct, hqi, hqj]
  obtain ⟨i, hui, hu0⟩ := hu
  obtain ⟨j, hvj, hv0⟩ := hv
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt_case hij hui (hv0 i hij) hvj a b
  · obtain ⟨l, hl⟩ := Function.ne_iff.mp huv
    have hsub : v l - u l ≠ 0 := sub_ne_zero.mpr hl.symm
    let c : F := (b - a) * (v l - u l)⁻¹
    refine ⟨Pi.single i (a - c * u l) + Pi.single l c, ?_, ?_⟩
    · simp [add_dotProduct, hui, sub_add_cancel]
    · simp only [add_dotProduct, single_dotProduct, hvj, mul_one]
      calc a - c * u l + c * v l = a + c * (v l - u l) := by ring
        _ = a + (b - a) := by rw [mul_assoc, inv_mul_cancel₀ hsub, mul_one]
        _ = b := add_sub_cancel a b
  · obtain ⟨s, hsv, hsu⟩ := hlt_case hji hvj (hu0 j hji) hui b a
    exact ⟨s, hsu, hsv⟩

/-- **The simplex generator is pairwise independent**: over any finite field `F`, evaluating dot
products with a uniformly random seed `s : Fin k → F` at leading-one vectors in `Fin k → F` forms a
pairwise independent hash family [Arora and Barak, Definition 8.14][AroraBarak09],
[Vadhan, Section 3.5][Vadhan2012]. -/
theorem isPairwiseIndependentHash_simplexHash [Field F] [Fintype F] [DecidableEq F] :
    IsPairwiseIndependentHash (simplexHash (F := F) (k := k)) where
  dens_filter_apply_eq v y := by
    obtain ⟨i, hvi, -⟩ := v.property
    refine dens_filter_eq_of_shift (fun c : F => ⟨Equiv.addRight (Pi.single i c), fun s => ?_⟩) y
    simp [simplexHash, add_dotProduct, hvi]
  dens_filter_apply_eq_and_apply_eq {u v} huv y₁ y₂ := by
    have hshift := dens_filter_eq_of_shift
      (f := fun s : Fin k → F => (simplexHash s u, simplexHash s v))
      (fun c => by
        obtain ⟨s₀, hs₁, hs₂⟩ := dotProduct_pair_surjective_of_isLeadingOne u.property v.property
          (Subtype.coe_ne_coe.mpr huv) c.1 c.2
        refine ⟨Equiv.addRight s₀, fun s => Prod.ext ?_ ?_⟩
        · simp [simplexHash, add_dotProduct, hs₁]
        · simp [simplexHash, add_dotProduct, hs₂])
      (y₁, y₂)
    simpa only [Prod.mk.injEq, Fintype.card_prod, Nat.cast_mul, sq] using hshift

/-- Equivalence between leading-one vectors in `Fin k → F` and pairs `(i, tail)` consisting of the
leading index `i : Fin k` and the `(k - 1 - i)` unconstrained trailing coordinates. -/
private noncomputable def leadingOneEquiv [Zero F] [One F] [NeZero (1 : F)] :
    {v : Fin k → F // IsLeadingOne v} ≃ Σ i : Fin k, {j : Fin k // i < j} → F where
  toFun v := ⟨v.property.choose, fun j => v.val j.val⟩
  invFun p :=
    ⟨fun j => if j = p.1 then 1 else if h : p.1 < j then p.2 ⟨j, h⟩ else 0,
      ⟨p.1, by simp, fun j hj => by simp [ne_of_lt hj, not_lt_of_gt hj]⟩⟩
  left_inv v := by
    ext j
    have hi := v.property.choose_spec
    rcases lt_trichotomy j v.property.choose with hlt | rfl | hgt
    · simp [ne_of_lt hlt, not_lt_of_gt hlt, hi.2 j hlt]
    · simp [hi.1]
    · simp [ne_of_gt hgt, hgt]
  right_inv p := by
    rcases p with ⟨i, tail⟩
    let vec : Fin k → F := fun j => if j = i then 1 else if h : i < j then tail ⟨j, h⟩ else 0
    have hspec : vec i = 1 ∧ ∀ j < i, vec j = 0 :=
      ⟨by simp [vec], fun j hj => by simp [vec, ne_of_lt hj, not_lt_of_gt hj]⟩
    have hex : IsLeadingOne vec := ⟨i, hspec⟩
    have heq : hex.choose = i := IsLeadingOne.index_unique hex.choose_spec hspec
    have hsigma : ∀ (i' : Fin k) (h : i' = i),
        (⟨i', fun j : {j : Fin k // i' < j} => vec j.val⟩ :
          Σ x : Fin k, {j : Fin k // x < j} → F) = ⟨i, tail⟩ := by
      rintro _ rfl
      congr
      ext j
      simp [vec, ne_of_gt j.property, j.property]
    exact hsigma hex.choose heq

/-- The number of leading-one vectors in `Fin k → F` is `∑ i ∈ range k, |F| ^ i`. -/
theorem card_isLeadingOne [Zero F] [One F] [NeZero (1 : F)] [Fintype F] [DecidableEq F] (k : ℕ) :
    Fintype.card {v : Fin k → F // IsLeadingOne v} = ∑ i ∈ range k, Fintype.card F ^ i := by
  rw [Fintype.card_congr (leadingOneEquiv (F := F) (k := k)), Fintype.card_sigma]
  have htail : ∀ i : Fin k, Fintype.card ({j : Fin k // i < j} → F) =
      Fintype.card F ^ (k - 1 - i.val) := fun i => by
    rw [Fintype.card_fun]
    congr 1
    simpa [Fin.card_Ioi] using Fintype.card_coe (Finset.Ioi i)
  simp_rw [htail]
  rw [Fin.sum_univ_eq_sum_range (fun i => Fintype.card F ^ (k - 1 - i)),
    ← Finset.sum_range_reflect (fun i => Fintype.card F ^ i) k]

/-- Closed-form projective count: `(|F| - 1) · |{v : Fin k → F // IsLeadingOne v}| = |F| ^ k - 1`.
-/
theorem mul_card_isLeadingOne [Zero F] [One F] [NeZero (1 : F)] [Fintype F] [DecidableEq F]
    (k : ℕ) :
    (Fintype.card F - 1) * Fintype.card {v : Fin k → F // IsLeadingOne v} =
      Fintype.card F ^ k - 1 := by
  rw [card_isLeadingOne]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos_iff.mpr ⟨0⟩
  induction k with
  | zero => simp
  | succ m ih =>
    have hpm : 1 ≤ Fintype.card F ^ m := Nat.one_le_pow m _ hq
    have hle : Fintype.card F ^ m ≤ Fintype.card F * Fintype.card F ^ m :=
      Nat.le_mul_of_pos_left _ hq
    rw [sum_range_succ, mul_add, ih, pow_succ', Nat.sub_one_mul]
    omega

end Simplex

section Hadamard

variable {k : ℕ}

/-- The binary Hadamard pairwise independent generator: maps a `k`-bit seed `s : Fin k → ZMod 2`
and a nonzero vector `v : Fin k → ZMod 2` to the inner product `s ⬝ᵥ v.val`
[Mitzenmacher and Upfal, Section 15.1.1][MitzenmacherUpfal2017]. -/
def hadamardHash (s : Fin k → ZMod 2) (v : {v : Fin k → ZMod 2 // v ≠ 0}) : ZMod 2 :=
  s ⬝ᵥ v.val

@[simp]
theorem hadamardHash_apply (s : Fin k → ZMod 2) (v : {v : Fin k → ZMod 2 // v ≠ 0}) :
    hadamardHash s v = s ⬝ᵥ v.val :=
  rfl

/-- Over `ZMod 2`, a vector has leading nonzero coordinate `1` if and only if it is nonzero. -/
theorem isLeadingOne_zmod2_iff (v : Fin k → ZMod 2) : IsLeadingOne v ↔ v ≠ 0 := by
  constructor
  · rintro ⟨i, hvi, -⟩ h0
    exact one_ne_zero (hvi.symm.trans (congrFun h0 i))
  · intro hv
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    let S : Finset (Fin k) := {l | v l ≠ 0}
    have hS : S.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
    let i := S.min' hS
    have hi : v i ≠ 0 := (mem_filter.mp (S.min'_mem hS)).2
    refine ⟨i, ?_, fun l hl => Classical.byContradiction fun hl0 =>
      not_le_of_gt hl (S.min'_le l (mem_filter.mpr ⟨mem_univ l, hl0⟩))⟩
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (v i) with h0 | h1
    · exact absurd h0 hi
    · exact h1

/-- **The Hadamard generator is pairwise independent**: evaluating inner products modulo `2` with a
uniformly random `k`-bit seed `s : Fin k → ZMod 2` over all nonzero vectors `v : Fin k → ZMod 2`
forms a pairwise independent hash family [Mitzenmacher and Upfal,
Section 15.1.1][MitzenmacherUpfal2017]. -/
theorem isPairwiseIndependentHash_hadamardHash :
    IsPairwiseIndependentHash (hadamardHash (k := k)) :=
  (isPairwiseIndependentHash_simplexHash (F := ZMod 2) (k := k)).comp
    (e := fun v : {v : Fin k → ZMod 2 // v ≠ 0} =>
      ⟨v.val, (isLeadingOne_zmod2_iff v.val).mpr v.property⟩)
    fun _ _ h => Subtype.ext (congrArg (Subtype.val : {w // IsLeadingOne w} → _) h)

/-- The binary Hadamard generator produces `2 ^ k - 1` output coordinates from a `k`-bit seed. -/
theorem card_hadamardHash_domain (k : ℕ) :
    Fintype.card {v : Fin k → ZMod 2 // v ≠ 0} = 2 ^ k - 1 := by
  have h := mul_card_isLeadingOne (F := ZMod 2) k
  rw [ZMod.card, Fintype.card_congr (Equiv.subtypeEquivRight isLeadingOne_zmod2_iff)] at h
  omega

/-- Single-bit preimage cardinality: for every nonzero `v : Fin k → ZMod 2` and target bit `b`,
exactly `2 ^ (k - 1)` seeds satisfy `hadamardHash s v = b`. -/
theorem card_filter_hadamardHash_eq (v : {v : Fin k → ZMod 2 // v ≠ 0}) (b : ZMod 2) :
    #{s : Fin k → ZMod 2 | hadamardHash s v = b} = 2 ^ (k - 1) := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    exact v.property (Subsingleton.elim _ _)
  have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have hdens := isPairwiseIndependentHash_hadamardHash.dens_filter_apply_eq v b
  rw [dens_eq_card_div_card, Fintype.card_fun, Fintype.card_fin, ZMod.card, div_eq_iff (by simp),
    hpow, Nat.cast_mul] at hdens
  have h2 : (2 : ℚ≥0) ≠ 0 := by norm_num
  have hmul : (#{s : Fin k → ZMod 2 | hadamardHash s v = b} : ℚ≥0) * 2 =
      (2 ^ (k - 1) : ℕ) * 2 := by
    calc (#{s : Fin k → ZMod 2 | hadamardHash s v = b} : ℚ≥0) * 2
        = 2⁻¹ * ((2 ^ (k - 1) : ℕ) * 2) * 2 := by rw [hdens]; norm_cast
      _ = (2 ^ (k - 1) : ℕ) * 2 := by rw [mul_comm (2⁻¹ : ℚ≥0), mul_inv_cancel_right₀ h2]
  exact_mod_cast mul_right_cancel₀ h2 hmul

/-- Two-bit preimage cardinality: for any two distinct nonzero vectors `u ≠ v` in `Fin k → ZMod 2`
and target bits `a, b`, exactly `2 ^ (k - 2)` seeds satisfy
`hadamardHash s u = a ∧ hadamardHash s v = b`. -/
theorem card_filter_hadamardHash_pair_eq {u v : {v : Fin k → ZMod 2 // v ≠ 0}} (huv : u ≠ v)
    (a b : ZMod 2) :
    #{s : Fin k → ZMod 2 | hadamardHash s u = a ∧ hadamardHash s v = b} = 2 ^ (k - 2) := by
  have hk : 2 ≤ k := by
    by_contra hlt
    have hcard : Fintype.card {w : Fin k → ZMod 2 // w ≠ 0} ≤ 1 := by
      rw [card_hadamardHash_domain]
      rcases k with _ | _ | _ <;> omega
    have : Subsingleton {w : Fin k → ZMod 2 // w ≠ 0} :=
      Fintype.card_le_one_iff_subsingleton.mp hcard
    exact huv (Subsingleton.elim u v)
  have hpow : 2 ^ k = 2 ^ (k - 2) * 4 := by rw [show 4 = 2 ^ 2 from rfl, ← pow_add,
    Nat.sub_add_cancel hk]
  have hdens := isPairwiseIndependentHash_hadamardHash.dens_filter_apply_eq_and_apply_eq huv a b
  rw [dens_eq_card_div_card, Fintype.card_fun, Fintype.card_fin, ZMod.card, div_eq_iff (by simp),
    hpow, Nat.cast_mul, show ((2 : ℕ) : ℚ≥0) ^ 2 = 4 by norm_num] at hdens
  have h4 : (4 : ℚ≥0) ≠ 0 := by norm_num
  have hmul : (#{s : Fin k → ZMod 2 | hadamardHash s u = a ∧ hadamardHash s v = b} : ℚ≥0) * 4 =
      (2 ^ (k - 2) : ℕ) * 4 := by
    calc (#{s : Fin k → ZMod 2 | hadamardHash s u = a ∧ hadamardHash s v = b} : ℚ≥0) * 4
        = 4⁻¹ * ((2 ^ (k - 2) : ℕ) * 4) * 4 := by rw [hdens]; norm_cast
      _ = (2 ^ (k - 2) : ℕ) * 4 := by rw [mul_comm (4⁻¹ : ℚ≥0), mul_inv_cancel_right₀ h4]
  exact_mod_cast mul_right_cancel₀ h4 hmul

/-- For every `k ≥ 2`, the `2 ^ k - 1` output bits of `hadamardHash` form a strictly larger space
than the `k`-bit seed space (`2 ^ k < 2 ^ (2 ^ k - 1)`). -/
theorem card_seed_lt_card_output_hadamardHash (hk : 2 ≤ k) :
    Fintype.card (Fin k → ZMod 2) < Fintype.card ({v : Fin k → ZMod 2 // v ≠ 0} → ZMod 2) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card, card_hadamardHash_domain]
  refine Nat.pow_lt_pow_right (by decide) ?_
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h4 : 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    rw [pow_succ]
    omega

end Hadamard

end Cslib.Probability
