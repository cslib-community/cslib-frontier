/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Approximation
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Addition
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# Characteristic-free signed zero-sum matrix and all-prime rank test core

This module provides the characteristic-free signed zero-sum matrix and all-prime rank test shared
by `CslibFrontier.Computability.Circuit.Boolean.Razborov.RankProperty` (at `p = 2`) and
`CslibFrontier.Computability.Circuit.Boolean.Smolensky.AllPrimeRankProperty` (at all primes `p`).

Over any prime field `ZMod p`, the signed zero-sum matrix
`signedZeroSumMatrix p a h I J := ∑_{x|_{I ∪ J} = 0} (-1)^{weight x} * h x` agrees up to the sign
`(-1)^{|(I ∪ J)ᶜ|}` with `BitString.subsetMobius` at `(I ∪ J)ᶜ` while factoring cleanly as `U * V`
through the support of `h`.

## Main definitions

* `Cslib.Circuits.Boolean.Smolensky.signedZeroSumMatrix`: signed zero-sum matrix over `ZMod p`.
* `Cslib.Circuits.Boolean.Smolensky.smolenskyRankTest`,
  `Cslib.Circuits.Boolean.Smolensky.smolenskyRankTestZMod`,
  `Cslib.Circuits.Boolean.Smolensky.smolenskyRankTestZModBool`: all-prime Boolean and
  `ZMod p`-valued rank tests at level `a`.

## Main results

* `Cslib.Circuits.Boolean.Smolensky.signedZeroSumMatrix_apply_eq_subsetMobius`,
  `Cslib.Circuits.Boolean.Smolensky.signedZeroSumMatrix_eq_zero_of_mem_lowDegree`,
  `Cslib.Circuits.Boolean.Smolensky.rank_signedZeroSumMatrix_le_card`,
  `Cslib.Circuits.Boolean.Smolensky.signedZeroSumMatrix_of_support_exactWeight`: Möbius identity,
  low-degree vanishing, support rank bound, and diagonal witness lemma.
* `Cslib.Circuits.Boolean.Smolensky.two_pow_two_pow_le_two_mul_ncard_smolenskyRankTest`,
  `Cslib.Circuits.Boolean.Smolensky.pow_two_pow_le_two_mul_ncard_smolenskyRankTestZMod`: exact
  `≥ 1/2` largeness on Boolean and `ZMod p`-valued functions.
* `Cslib.Circuits.Boolean.Smolensky.rank_signedZeroSumMatrix_mul_two_pow_le_size`,
  `Cslib.Circuits.Boolean.Smolensky.rank_signedZeroSumMatrix_zmod_mul_two_pow_le_size`,
  `Cslib.Circuits.Boolean.Smolensky.two_mul_two_pow_le_size_of_mem_smolenskyRankTest`,
  `Cslib.Circuits.Boolean.Smolensky.two_mul_two_pow_le_size_of_mem_smolenskyRankTestZMod`:
  `AC⁰[p]` rank bounds and size–depth tradeoffs.

## References

* [A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition*][Razborov1987]
* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997]
-/

public section

namespace Cslib.Circuits.Boolean.Smolensky

open Finset Matrix BitString

section SignedZeroSumMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **signed zero-sum matrix** of `h : (ι → Bool) → ZMod p` at level `a`: rows and columns are
indexed by `a`-subsets of `ι`, and entry `(I, J)` is
`∑_{x|_{I ∪ J} = 0} (-1)^{weight x} * h x` in `ZMod p`. Over every characteristic `p`, this agrees
up to a global sign with `subsetMobius` at `(I ∪ J)ᶜ` while factoring cleanly as a rank-`#supp(h)`
product. -/
noncomputable def signedZeroSumMatrix (p a : ℕ) (h : (ι → Bool) → ZMod p) :
    Matrix {I : Finset ι // #I = a} {I : Finset ι // #I = a} (ZMod p) :=
  Matrix.of fun I J =>
    ∑ x with ∀ i ∈ I.val ∪ J.val, x i = false, (-1 : ZMod p) ^ weight x * h x

/-- Entry `(I, J)` of `signedZeroSumMatrix`. -/
theorem signedZeroSumMatrix_apply (p a : ℕ) (h : (ι → Bool) → ZMod p) (I J) :
    signedZeroSumMatrix p a h I J =
      ∑ x with ∀ i ∈ I.val ∪ J.val, x i = false, (-1 : ZMod p) ^ weight x * h x := by
  rfl

/-- Additivity of `signedZeroSumMatrix`. -/
theorem signedZeroSumMatrix_add (p a : ℕ) (g h : (ι → Bool) → ZMod p) :
    signedZeroSumMatrix p a (g + h) =
      signedZeroSumMatrix p a g + signedZeroSumMatrix p a h := by
  ext I J
  simp only [signedZeroSumMatrix_apply, Pi.add_apply, Matrix.add_apply, mul_add, sum_add_distrib]

/-- Subtraction of `signedZeroSumMatrix`. -/
theorem signedZeroSumMatrix_sub (p a : ℕ) (g h : (ι → Bool) → ZMod p) :
    signedZeroSumMatrix p a (g - h) =
      signedZeroSumMatrix p a g - signedZeroSumMatrix p a h := by
  ext I J
  simp only [signedZeroSumMatrix_apply, Pi.sub_apply, Matrix.sub_apply, mul_sub, sum_sub_distrib]

private theorem neg_one_pow_mul_sub {R : Type*} [CommRing R] {a b : ℕ} (h : b ≤ a) :
    (-1 : R) ^ a * (-1 : R) ^ (a - b) = (-1 : R) ^ b := by
  rw [← pow_add, show a + (a - b) = b + 2 * (a - b) by omega, pow_add, pow_mul, neg_one_sq,
    one_pow, mul_one]

private theorem weight_decide_mem (T : Finset ι) : weight (fun i : ι => decide (i ∈ T)) = #T := by
  simp only [weight, decide_eq_true_eq]
  congr 1
  ext i
  simp

/-- In every characteristic `p`, entry `(I, J)` of `signedZeroSumMatrix` equals
`(-1)^{|(I ∪ J)ᶜ|}` times the subset Möbius transform of `h` at `(I ∪ J)ᶜ`. -/
theorem signedZeroSumMatrix_apply_eq_subsetMobius (p a : ℕ) (h : (ι → Bool) → ZMod p) (I J) :
    signedZeroSumMatrix p a h I J =
      (-1 : ZMod p) ^ #(I.val ∪ J.val)ᶜ *
        subsetMobius (fun T => h fun i => decide (i ∈ T)) (I.val ∪ J.val)ᶜ := by
  rw [signedZeroSumMatrix_apply, subsetMobius, mul_sum]
  symm
  refine sum_nbij' (fun T i => decide (i ∈ T)) (fun x => univ.filter fun i => x i = true)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => decide_eq_false fun hiT => ?_⟩
    exact (mem_compl.mp (mem_powerset.mp hT hiT)) hi
  · intro x hx
    refine mem_powerset.mpr fun i hi => mem_compl.mpr fun hiU => ?_
    exact Bool.false_ne_true (((mem_filter.mp hx).2 i hiU).symm.trans (mem_filter.mp hi).2)
  · intro T _
    ext i
    simp
  · intro x _
    funext i
    simp
  · intro T hT
    rw [weight_decide_mem, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc,
      neg_one_pow_mul_sub (card_le_card (mem_powerset.mp hT))]

/-- **Low-degree vanishing in every characteristic**: if `h ∈ lowDegree (ZMod p) ι D` and
`D + 2 * a < |ι|`, then `signedZeroSumMatrix p a h = 0`. -/
theorem signedZeroSumMatrix_eq_zero_of_mem_lowDegree {p a D : ℕ} {h : (ι → Bool) → ZMod p}
    (hh : h ∈ lowDegree (ZMod p) ι D) (hD : D + 2 * a < Fintype.card ι) :
    signedZeroSumMatrix p a h = 0 := by
  ext I J
  rw [signedZeroSumMatrix_apply_eq_subsetMobius, Matrix.zero_apply]
  have hIJ : #(I.val ∪ J.val) ≤ 2 * a := (card_union_le _ _).trans (by rw [I.property, J.property,
      two_mul])
  rw [subsetMobius_eq_zero_of_mem_lowDegree hh (by rw [card_compl]; omega), mul_zero]

/-- **Support rank bound**: over any prime field `ZMod p`, if `h` vanishes off `E`, then
`signedZeroSumMatrix p a h` factors as `U * V` through `E`, so its rank is at most `#E`. -/
theorem rank_signedZeroSumMatrix_le_card {p a : ℕ} [Fact p.Prime] {h : (ι → Bool) → ZMod p}
    {E : Finset (ι → Bool)} (hE : ∀ x ∉ E, h x = 0) :
    (signedZeroSumMatrix p a h).rank ≤ #E := by
  let U : Matrix {I : Finset ι // #I = a} E (ZMod p) :=
    Matrix.of fun I x => if ∀ i ∈ I.val, x.val i = false then 1 else 0
  let V : Matrix E {I : Finset ι // #I = a} (ZMod p) :=
    Matrix.of fun x J =>
      if ∀ i ∈ J.val, x.val i = false then (-1 : ZMod p) ^ weight x.val * h x.val else 0
  have hUV : signedZeroSumMatrix p a h = U * V := by
    ext I J
    have hterm : ∀ x : E, U I x * V x J =
        if ∀ i ∈ I.val ∪ J.val,
            x.val i = false then (-1 : ZMod p) ^ weight x.val * h x.val else 0 := by
      intro x
      simp only [U, V, Matrix.of_apply, forall_mem_union]
      split_ifs <;> simp_all
    rw [signedZeroSumMatrix_apply, Matrix.mul_apply, sum_filter, Fintype.sum_congr _ _ hterm,
      sum_coe_sort E fun x =>
        if ∀ i ∈ I.val ∪ J.val, x i = false then (-1 : ZMod p) ^ weight x * h x else 0]
    exact (sum_subset (subset_univ E) fun x _ hx => by rw [hE x hx, mul_zero, ite_self]).symm
  rw [hUV]
  exact (Matrix.rank_mul_le_left U V).trans ((Matrix.rank_le_card_width U).trans_eq
    (Fintype.card_coe E))

/-- **Diagonal lemma on weight `|ι| - a`**: if `g` vanishes off points of weight `|ι| - a`, then
`signedZeroSumMatrix p a g` is diagonal with entries
`(-1)^{|ι| - a} * g (fun i => decide (i ∉ I.1))`. -/
theorem signedZeroSumMatrix_of_support_exactWeight {p a : ℕ} {g : (ι → Bool) → ZMod p}
    (hg : ∀ x : ι → Bool, weight x ≠ Fintype.card ι - a → g x = 0) :
    signedZeroSumMatrix p a g =
      Matrix.diagonal fun I : {I : Finset ι // #I = a} =>
        (-1 : ZMod p) ^ (Fintype.card ι - a) * g (fun i => decide (i ∉ I.val)) := by
  ext I J
  rw [signedZeroSumMatrix_apply]
  have key : ∀ x : ι → Bool, ((∀ i ∈ I.val ∪ J.val, x i = false) ∧
      weight x = Fintype.card ι - a) ↔ I = J ∧ x = fun i => decide (i ∉ I.val) := by
    intro x
    constructor
    · rintro ⟨hx, hw⟩
      set S := univ.filter fun i => x i = false
      have hSw : #S = Fintype.card ι - weight x := card_filter_eq_false_eq_card_sub_weight x
      have hwle : weight x ≤ Fintype.card ι := weight_le x
      have haI : a ≤ Fintype.card ι := I.property ▸ card_le_univ I.val
      have hS : #S = a := by omega
      have hI : I.val = S := eq_of_subset_of_card_le
        (fun i hi => mem_filter.mpr ⟨mem_univ i, hx i (mem_union_left _ hi)⟩) (by rw [hS,
            I.property])
      have hJ : J.val = S := eq_of_subset_of_card_le
        (fun i hi => mem_filter.mpr ⟨mem_univ i, hx i (mem_union_right _ hi)⟩) (by rw [hS,
            J.property])
      refine ⟨Subtype.ext (hI.trans hJ.symm), funext fun i => ?_⟩
      rw [hI]
      cases hxi : x i <;> simp [S, hxi]
    · rintro ⟨rfl, rfl⟩
      refine ⟨fun i hi => by simpa using hi, ?_⟩
      have hfalse : (univ.filter fun i => decide (i ∉ I.val) = false) = I.val := by
        ext
        simp
      have h1 := card_filter_eq_false_eq_card_sub_weight fun i => decide (i ∉ I.val)
      have h2 := weight_le fun i => decide (i ∉ I.val)
      rw [hfalse, I.property] at h1
      omega
  rcases eq_or_ne I J with rfl | hIJ
  · simp only [Matrix.diagonal_apply_eq]
    refine (sum_eq_single_of_mem (fun i => decide (i ∉ I.val))
      (mem_filter.mpr ⟨mem_univ _, ((key _).mpr ⟨rfl, rfl⟩).1⟩) fun x hx hne => ?_).trans ?_
    · have hneW : weight x ≠ Fintype.card ι - a :=
        fun hw => hne ((key x).mp ⟨(mem_filter.mp hx).2, hw⟩).2
      rw [hg x hneW, mul_zero]
    · rw [((key _).mpr ⟨rfl, rfl⟩).2]
  · simp only [Matrix.diagonal_apply_ne _ hIJ]
    exact sum_eq_zero fun x hx => by
      have hneW : weight x ≠ Fintype.card ι - a :=
        fun hw => hIJ ((key x).mp ⟨(mem_filter.mp hx).2, hw⟩).1
      rw [hg x hneW, mul_zero]

private theorem rank_diagonal_eq_card {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    (d : m → K) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d).rank = Fintype.card m := by
  classical
  rw [Matrix.rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeUnivEquiv hd)

private theorem weight_notMem_eq_sub {a : ℕ} (I : {I : Finset ι // #I = a}) :
    weight (fun i : ι => decide (i ∉ I.val)) = Fintype.card ι - a := by
  have h1 := card_filter_eq_false_eq_card_sub_weight (fun i : ι => decide (i ∉ I.val))
  have h2 := weight_le (fun i : ι => decide (i ∉ I.val))
  have hf : (univ.filter fun i : ι => decide (i ∉ I.val) = false) = I.val := by ext; simp
  rw [hf, I.property] at h1
  omega

/-- Over any characteristic `p`, `signedZeroSumMatrix p a` on the weight-`(|ι| - a)` indicator
is the scalar diagonal matrix `(-1)^{|ι| - a} • 1`. -/
theorem signedZeroSumMatrix_decide_weight (p a : ℕ) :
    signedZeroSumMatrix (ι := ι) p a
        (fun x => bitVal (ZMod p) (decide (weight x = Fintype.card ι - a))) =
      Matrix.diagonal fun _ : {I : Finset ι // #I = a} =>
        (-1 : ZMod p) ^ (Fintype.card ι - a) := by
  rw [signedZeroSumMatrix_of_support_exactWeight fun x hx => by
    rw [decide_eq_false hx, bitVal_false]]
  ext I J
  by_cases hIJ : I = J
  · subst hIJ
    simp only [Matrix.diagonal_apply_eq, decide_eq_true (weight_notMem_eq_sub I),
      bitVal_true, mul_one]
  · simp only [Matrix.diagonal_apply_ne _ hIJ]

private theorem rank_signedZeroSumMatrix_decide_weight {p n : ℕ} [Fact p.Prime] (a : ℕ) :
    (signedZeroSumMatrix p a
        (fun x : BitString n => bitVal (ZMod p) (decide (weight x = n - a)))).rank =
      n.choose a := by
  have h := signedZeroSumMatrix_decide_weight (ι := Fin n) p a
  rw [Fintype.card_fin] at h
  rw [h, rank_diagonal_eq_card _ (fun _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),
    Fintype.card_finset_len, Fintype.card_fin]

end SignedZeroSumMatrix

/-! ### All-prime rank tests (Boolean and `ZMod p`-valued), largeness, and `AC⁰[p]` tradeoffs -/

section AllPrimeRankTest

variable {p n : ℕ}

/-- The **all-prime Smolensky rank test** on Boolean functions: accepts `f : BooleanFunction n`
when `signedZeroSumMatrix p a (bitVal (ZMod p) ∘ f)` has rank at least `C(n, a) / 2`. -/
def smolenskyRankTest (p n a : ℕ) : Set (BooleanFunction n) :=
  {f | n.choose a ≤ 2 * (signedZeroSumMatrix p a fun x => bitVal (ZMod p) (f x)).rank}

/-- The **all-prime Smolensky rank test** on `ZMod p`-valued functions `F : BitString n → ZMod p`:
accepts `F` when `signedZeroSumMatrix p a F` has rank at least `C(n, a) / 2`. -/
def smolenskyRankTestZMod (p n a : ℕ) : Set (BitString n → ZMod p) :=
  {F | n.choose a ≤ 2 * (signedZeroSumMatrix p a F).rank}

/-- Boolean indicator of `smolenskyRankTestZMod p n a`. -/
noncomputable def smolenskyRankTestZModBool (p n a : ℕ) (F : BitString n → ZMod p) : Bool :=
  open scoped Classical in decide (F ∈ smolenskyRankTestZMod p n a)

@[simp] theorem smolenskyRankTestZModBool_eq_true_iff {a : ℕ} {F : BitString n → ZMod p} :
    smolenskyRankTestZModBool p n a F = true ↔ F ∈ smolenskyRankTestZMod p n a :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Membership in `smolenskyRankTest`. -/
theorem mem_smolenskyRankTest {a : ℕ} {f : BooleanFunction n} :
    f ∈ smolenskyRankTest p n a ↔
      n.choose a ≤ 2 * (signedZeroSumMatrix p a fun x => bitVal (ZMod p) (f x)).rank := by
  rfl

/-- Membership in `smolenskyRankTestZMod`. -/
theorem mem_smolenskyRankTestZMod {a : ℕ} {F : BitString n → ZMod p} :
    F ∈ smolenskyRankTestZMod p n a ↔ n.choose a ≤ 2 * (signedZeroSumMatrix p a F).rank := by
  rfl

/-- The weight-`(n - a)` indicator passes `smolenskyRankTest p n a` for every prime `p`. -/
theorem decide_weight_mem_smolenskyRankTest [Fact p.Prime] (n a : ℕ) :
    (fun x : BitString n => decide (weight x = n - a)) ∈ smolenskyRankTest p n a := by
  rw [mem_smolenskyRankTest, rank_signedZeroSumMatrix_decide_weight]
  omega

private theorem card_le_two_mul_ncard_of_involutive {α : Type*} [Fintype α] {S : Set α}
    {φ : α → α} (hφ : Function.Involutive φ) (hcover : ∀ x, x ∈ S ∨ φ x ∈ S) :
    Fintype.card α ≤ 2 * S.ncard := by
  have hcard := (Set.ncard_le_ncard
    (show (Set.univ : Set α) ⊆ S ∪ φ ⁻¹' S from fun x _ => hcover x)
    (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, ← hφ.image_eq_preimage_symm,
    Set.ncard_image_of_injective _ hφ.injective] at hcard
  omega

/-- **Exact `≥ 1/2` largeness on Boolean functions for every prime `p`**: the bit-flip involution
`φ f x := if decide (weight x = n - a) then !f x else f x` produces a diagonal matrix difference
with entries `±1 ∈ (ZMod p)ˣ` (rank `C(n, a)`), so at least one of `f` or `φ f` passes. -/
theorem two_pow_two_pow_le_two_mul_ncard_smolenskyRankTest [Fact p.Prime] (n a : ℕ) :
    2 ^ 2 ^ n ≤ 2 * (smolenskyRankTest p n a).ncard := by
  let φ : BooleanFunction n → BooleanFunction n :=
    fun f x => if decide (weight x = n - a) then !f x else f x
  have hφ : Function.Involutive φ := fun f => funext fun x => by
    dsimp only [φ]
    cases decide (weight x = n - a) <;> simp
  have hcover (f : BooleanFunction n) :
      f ∈ smolenskyRankTest p n a ∨ φ f ∈ smolenskyRankTest p n a := by
    have hdiff : signedZeroSumMatrix p a (fun x => bitVal (ZMod p) (φ f x)) -
        signedZeroSumMatrix p a (fun x => bitVal (ZMod p) (f x)) =
        Matrix.diagonal fun I : {I : Finset (Fin n) // #I = a} =>
          (-1 : ZMod p) ^ (n - a) *
            (bitVal (ZMod p) (φ f fun i => decide (i ∉ I.val)) -
              bitVal (ZMod p) (f fun i => decide (i ∉ I.val))) := by
      rw [← signedZeroSumMatrix_sub]
      have h := signedZeroSumMatrix_of_support_exactWeight (ι := Fin n) (p := p) (a := a)
        (g := fun x => bitVal (ZMod p) (φ f x) - bitVal (ZMod p) (f x)) fun x hx => by
          rw [Fintype.card_fin] at hx
          simp only [φ, decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, sub_self]
      rw [Fintype.card_fin] at h
      exact h
    have hdiag_ne : ∀ I : {I : Finset (Fin n) // #I = a},
        (-1 : ZMod p) ^ (n - a) *
          (bitVal (ZMod p) (φ f fun i => decide (i ∉ I.val)) -
            bitVal (ZMod p) (f fun i => decide (i ∉ I.val))) ≠ 0 := by
      intro I
      have hwI : weight (fun i : Fin n => decide (i ∉ I.val)) = n - a := by
        simpa only [Fintype.card_fin] using weight_notMem_eq_sub I
      have hflip : φ f (fun i => decide (i ∉ I.val)) = !(f fun i => decide (i ∉ I.val)) := by
        simp only [φ, decide_eq_true hwI, ↓reduceIte]
      rw [hflip]
      refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
      cases f (fun i => decide (i ∉ I.val))
      · simp only [Bool.not_false, bitVal_true, bitVal_false, sub_zero, ne_eq, one_ne_zero,
          not_false_eq_true]
      · simp only [Bool.not_true, bitVal_false, bitVal_true, zero_sub, ne_eq, neg_eq_zero,
          one_ne_zero, not_false_eq_true]
    have hrank : n.choose a ≤
        (signedZeroSumMatrix p a fun x => bitVal (ZMod p) (φ f x)).rank +
          (signedZeroSumMatrix p a fun x => bitVal (ZMod p) (f x)).rank := by
      have hle := Matrix.rank_sub_le
        (signedZeroSumMatrix p a fun x => bitVal (ZMod p) (φ f x))
        (signedZeroSumMatrix p a fun x => bitVal (ZMod p) (f x))
      rw [hdiff, rank_diagonal_eq_card _ hdiag_ne, Fintype.card_finset_len, Fintype.card_fin] at hle
      exact hle
    simp only [mem_smolenskyRankTest]
    omega
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    card_le_two_mul_ncard_of_involutive hφ hcover

/-- **Exact `≥ 1/2` largeness on `ZMod p`-valued functions for every prime `p`**: the involution
`ψ F x := bitVal (ZMod p) (decide (weight x = n - a)) - F x` has `M(F) + M(ψ F) = (-1)^{n-a} • 1`,
of full rank `C(n, a)`. -/
theorem pow_two_pow_le_two_mul_ncard_smolenskyRankTestZMod [Fact p.Prime] (n a : ℕ) :
    p ^ 2 ^ n ≤ 2 * (smolenskyRankTestZMod p n a).ncard := by
  let g : BitString n → ZMod p := fun x => bitVal (ZMod p) (decide (weight x = n - a))
  let ψ : (BitString n → ZMod p) → (BitString n → ZMod p) := fun F x => g x - F x
  have hψ : Function.Involutive ψ := fun F => funext fun x => by
    simp only [ψ, sub_sub_cancel]
  have hcover (F : BitString n → ZMod p) :
      F ∈ smolenskyRankTestZMod p n a ∨ ψ F ∈ smolenskyRankTestZMod p n a := by
    have hsum : signedZeroSumMatrix p a F + signedZeroSumMatrix p a (ψ F) =
        signedZeroSumMatrix p a g := by
      rw [← signedZeroSumMatrix_add]
      exact congrArg (signedZeroSumMatrix p a) (funext fun x => by simp [ψ])
    have hle := Matrix.rank_add_le (signedZeroSumMatrix p a F) (signedZeroSumMatrix p a (ψ F))
    rw [hsum, rank_signedZeroSumMatrix_decide_weight] at hle
    simp only [mem_smolenskyRankTestZMod]
    omega
  simpa only [Fintype.card_fun, ZMod.card, Fintype.card_bool, Fintype.card_fin] using
    card_le_two_mul_ncard_of_involutive hψ hcover

/-- **Rank bound for `AC⁰[p]` Boolean circuits**: any depth-`d` `AC⁰[p]` circuit computing `f`
yields `(signedZeroSumMatrix p a (bitVal ∘ f)).rank * 2 ^ r ≤ C.size * 2 ^ n` whenever
`((p - 1) * r) ^ C.depth + 2 * a < n` and `1 ≤ r`. -/
theorem rank_signedZeroSumMatrix_mul_two_pow_le_size [Fact p.Prime] {f : BooleanFunction n}
    {C : Circuit Unbounded.extSignature n 1}
    (hC : C.Computes (Unbounded.extInterpretation (modGate p)) (single f)) {r a : ℕ} (hr : 1 ≤ r)
    (hd : ((p - 1) * r) ^ C.depth + 2 * a < n) :
    (signedZeroSumMatrix p a fun x => bitVal (ZMod p) (f x)).rank * 2 ^ r ≤ C.size * 2 ^ n := by
  classical
  obtain ⟨Q, hQ, herr⟩ := Smolensky.exists_lowDegree_approx (R := ZMod p) (p := p) hr C
  have heval : ∀ x, C.eval (Unbounded.extInterpretation (modGate p)) x 0 = f x :=
    fun x => congrFun (hC x) 0
  simp only [heval] at herr
  set E := univ.filter fun x => Q x ≠ bitVal (ZMod p) (f x)
  have hsub := signedZeroSumMatrix_sub p a (fun x => bitVal (ZMod p) (f x)) Q
  rw [signedZeroSumMatrix_eq_zero_of_mem_lowDegree hQ (by rwa [Fintype.card_fin]), sub_zero] at hsub
  refine (Nat.mul_le_mul_right _
    (hsub ▸ rank_signedZeroSumMatrix_le_card (E := E) fun x hx => ?_)).trans herr
  simp only [E, mem_filter, mem_univ, true_and, not_not] at hx
  rw [Pi.sub_apply, hx, sub_self]

/-- **Rank bound for `ZMod p`-valued functions computed by `AC⁰[p]` indicator circuits**: if each
indicator `x ↦ decide (F x = c)` has an `AC⁰[p]` circuit of depth `≤ d` and size `≤ S`, then
`(signedZeroSumMatrix p a F).rank * 2 ^ r ≤ p * S * 2 ^ n` whenever `((p - 1) * r) ^ d + 2 * a < n`
and `1 ≤ r`. -/
theorem rank_signedZeroSumMatrix_zmod_mul_two_pow_le_size [Fact p.Prime] {F : BitString n → ZMod p}
    {d S : ℕ}
    (hF : ∀ c : ZMod p, ∃ C : Circuit Unbounded.extSignature n 1,
      C.Computes (Unbounded.extInterpretation (modGate p)) (single fun x => decide (F x = c)) ∧
        C.depth ≤ d ∧ C.size ≤ S)
    {r a : ℕ} (hr : 1 ≤ r) (hd : ((p - 1) * r) ^ d + 2 * a < n) :
    (signedZeroSumMatrix p a F).rank * 2 ^ r ≤ p * S * 2 ^ n := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hbase : 1 ≤ (p - 1) * r := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  choose C hCc hCd hCs using hF
  have happrox : ∀ c : ZMod p, ∃ Q ∈ lowDegree (ZMod p) (Fin n) (((p - 1) * r) ^ d),
      #(univ.filter fun x => Q x ≠ bitVal (ZMod p) (decide (F x = c))) * 2 ^ r ≤ S * 2 ^ n := by
    intro c
    obtain ⟨Q, hQ, herr⟩ := Smolensky.exists_lowDegree_approx (R := ZMod p) (p := p) hr (C c)
    have heval : ∀ x, (C c).eval (Unbounded.extInterpretation (modGate p)) x 0 =
        decide (F x = c) := fun x => congrFun (hCc c x) 0
    simp only [heval] at herr
    refine ⟨Q, lowDegree_mono (Nat.pow_le_pow_right hbase (hCd c)) hQ,
      herr.trans (Nat.mul_le_mul_right _ (hCs c))⟩
  choose Q hQ herr using happrox
  let Qsum : BitString n → ZMod p := fun x => ∑ c : ZMod p, c * Q c x
  have hQsum : Qsum ∈ lowDegree (ZMod p) (Fin n) (((p - 1) * r) ^ d) := by
    have hEq : Qsum = ∑ c : ZMod p, c • Q c := by
      funext x
      simp only [Qsum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hEq]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ c (hQ c)
  set Ec : ZMod p → Finset (BitString n) :=
    fun c => univ.filter fun x => Q c x ≠ bitVal (ZMod p) (decide (F x = c))
  set E : Finset (BitString n) := univ.biUnion Ec
  have hagree : ∀ x ∉ E, F x - Qsum x = 0 := by
    intro x hx
    have hxc : ∀ c : ZMod p, Q c x = bitVal (ZMod p) (decide (F x = c)) := by
      intro c
      by_contra hne
      exact hx (mem_biUnion.2 ⟨c, mem_univ c, mem_filter.2 ⟨mem_univ x, hne⟩⟩)
    have hQx : Qsum x = F x := by
      dsimp only [Qsum]
      simp_rw [hxc]
      rw [sum_eq_single (F x)]
      · simp only [decide_true, bitVal_true, mul_one]
      · intro c _ hne
        simp only [decide_eq_false hne.symm, bitVal_false, mul_zero]
      · exact fun h => (h (mem_univ _)).elim
    rw [hQx, sub_self]
  have hsub := signedZeroSumMatrix_sub p a F Qsum
  rw [signedZeroSumMatrix_eq_zero_of_mem_lowDegree hQsum (by rwa [Fintype.card_fin]), sub_zero]
    at hsub
  have hrank : (signedZeroSumMatrix p a F).rank ≤ #E :=
    hsub ▸ rank_signedZeroSumMatrix_le_card (E := E) fun x hx => hagree x hx
  calc (signedZeroSumMatrix p a F).rank * 2 ^ r
      ≤ #E * 2 ^ r := Nat.mul_le_mul_right _ hrank
    _ ≤ (∑ c : ZMod p, #(Ec c)) * 2 ^ r := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ c : ZMod p, #(Ec c) * 2 ^ r := sum_mul _ _ _
    _ ≤ ∑ _c : ZMod p, S * 2 ^ n := sum_le_sum fun c _ => herr c
    _ = p * S * 2 ^ n := by
        rw [sum_const, card_univ, ZMod.card, smul_eq_mul, mul_assoc]

private theorem two_mul_two_pow_le_of_rank_bound {m a r rk K : ℕ}
    (hb : 4 * 2 ^ m ≤ 5 * (m + 1) * m.choose a)
    (hrk : rk * 2 ^ r ≤ K * 2 ^ m) (hmem : m.choose a ≤ 2 * rk) :
    2 * 2 ^ r ≤ 5 * (m + 1) * K := by
  have key : 2 * 2 ^ m * (2 * 2 ^ r) ≤ 2 * 2 ^ m * (5 * (m + 1) * K) := by
    calc 2 * 2 ^ m * (2 * 2 ^ r) = 4 * 2 ^ m * 2 ^ r := by ring
      _ ≤ 5 * (m + 1) * m.choose a * 2 ^ r := Nat.mul_le_mul_right _ hb
      _ ≤ 5 * (m + 1) * (2 * rk) * 2 ^ r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmem)
      _ = 2 * (5 * (m + 1)) * (rk * 2 ^ r) := by ring
      _ ≤ 2 * (5 * (m + 1)) * (K * 2 ^ m) := Nat.mul_le_mul_left _ hrk
      _ = 2 * 2 ^ m * (5 * (m + 1) * K) := by ring
  exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- **Size–depth tradeoff for `smolenskyRankTest`**: for every prime `p`, let `1 ≤ s` and
`100 * s ^ 2 ≤ n + 1`. If `f` passes `smolenskyRankTest p n ((n + 1) / 2 - s)` and an `AC⁰[p]`
circuit `C` computes `f`, then `2 * 2 ^ r ≤ 5 * (n + 1) * C.size` whenever `1 ≤ r` and
`((p - 1) * r) ^ C.depth + 2 ≤ 2 * s`. -/
theorem two_mul_two_pow_le_size_of_mem_smolenskyRankTest [Fact p.Prime] {f : BooleanFunction n}
    {s : ℕ} (hs : 1 ≤ s) (h : 100 * s ^ 2 ≤ n + 1)
    (hf : f ∈ smolenskyRankTest p n ((n + 1) / 2 - s))
    {C : Circuit Unbounded.extSignature n 1}
    (hC : C.Computes (Unbounded.extInterpretation (modGate p)) (single f)) {r : ℕ} (hr : 1 ≤ r)
    (hd : ((p - 1) * r) ^ C.depth + 2 ≤ 2 * s) : 2 * 2 ^ r ≤ 5 * (n + 1) * C.size := by
  have hs2 : s ≤ s ^ 2 := Nat.le_self_pow two_ne_zero s
  exact two_mul_two_pow_le_of_rank_bound (four_mul_two_pow_le_mul_choose_sub hs h)
    (rank_signedZeroSumMatrix_mul_two_pow_le_size hC hr (by omega)) (mem_smolenskyRankTest.mp hf)

/-- **Size–depth tradeoff for `smolenskyRankTestZMod`**: for every prime `p`, let `1 ≤ s` and
`100 * s ^ 2 ≤ n + 1`. If `F` passes `smolenskyRankTestZMod p n ((n + 1) / 2 - s)` and has
depth-`≤ d`, size-`≤ S` `AC⁰[p]` indicator circuits, then `2 * 2 ^ r ≤ 5 * p * (n + 1) * S`
whenever `1 ≤ r` and `((p - 1) * r) ^ d + 2 ≤ 2 * s`. -/
theorem two_mul_two_pow_le_size_of_mem_smolenskyRankTestZMod [Fact p.Prime] {s d r S : ℕ}
    (hs : 1 ≤ s) (h : 100 * s ^ 2 ≤ n + 1) {F : BitString n → ZMod p}
    (hF : F ∈ smolenskyRankTestZMod p n ((n + 1) / 2 - s))
    (hC : ∀ c : ZMod p, ∃ C : Circuit Unbounded.extSignature n 1,
      C.Computes (Unbounded.extInterpretation (modGate p)) (single fun x => decide (F x = c)) ∧
        C.depth ≤ d ∧ C.size ≤ S)
    (hr : 1 ≤ r) (hd : ((p - 1) * r) ^ d + 2 ≤ 2 * s) :
    2 * 2 ^ r ≤ 5 * p * (n + 1) * S := by
  have hs2 : s ≤ s ^ 2 := Nat.le_self_pow two_ne_zero s
  have hres := two_mul_two_pow_le_of_rank_bound (four_mul_two_pow_le_mul_choose_sub hs h)
    (rank_signedZeroSumMatrix_zmod_mul_two_pow_le_size hC hr (by omega))
    (mem_smolenskyRankTestZMod.mp hF)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hres

end AllPrimeRankTest

end Cslib.Circuits.Boolean.Smolensky
