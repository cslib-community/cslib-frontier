/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.Data.BitString.Support.Equiv
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-!
# Universal Gröbner-downset shattering on the Boolean cube

For any field `F`, any graded multiplicative monomial order `ord` on squarefree monomials over a
finite coordinate type `ι`, and any subset `S ⊆ {0, 1}^ι` (`Finset (ι → Bool)`), the Gröbner
normal-form downset `normalDownset ord F S` consists of all subsets `T ⊆ ι` that are not the
`ord`-leading monomial of any multilinear polynomial vanishing on `S`.

This module proves the Anstee–Rónyai–Sali shattering and interpolation theorem
[AnsteeRonyaiSali2002]:

1. Every `T ∈ normalDownset ord F S` is shattered by `S.image Cslib.BitString.supportEquiv` (in
   Mathlib's `Finset.Shatters` sense), whence `2 ^ T.card ≤ S.card` and
   `T.card ≤ Nat.log 2 S.card`.
2. `normalDownset ord F S` is downward closed (a simplicial complex).
3. `(normalDownset ord F S).card = S.card`, and every function `f : (ι → Bool) → F` agrees on `S`
   with a unique `normalDownset ord F S`-supported multilinear polynomial of total degree at most
   `Nat.log 2 S.card`.
4. The canonical graded colexicographic order `glexOrder n` witnesses
   `Nonempty (GradedMultOrder (Fin n))` for every `n : ℕ`.

## Main definitions

* `Cslib.BooleanAnalysis.GrobnerShattering.multilinFromCoeffs`: multilinear polynomial built from
  a subset-indexed coefficient table.
* `Cslib.BooleanAnalysis.GrobnerShattering.GradedMultOrder`,
  `Cslib.BooleanAnalysis.GrobnerShattering.glexCode`,
  `Cslib.BooleanAnalysis.GrobnerShattering.glexOrder`: graded multiplicative orders on squarefree
  monomials and the canonical graded colexicographic order on `Finset (Fin n)`.
* `Cslib.BooleanAnalysis.GrobnerShattering.IsLeadingVanishing`,
  `Cslib.BooleanAnalysis.GrobnerShattering.normalDownset`: leading monomials of multilinear
  polynomials vanishing on `S` and the Gröbner normal-form downset.

## Main results

* `Cslib.BooleanAnalysis.GrobnerShattering.shatters_image_supportEquiv_iff`: characterization of
  `Finset.Shatters` on `S.image supportEquiv` via realizable Boolean restrictions.
* `Cslib.BooleanAnalysis.GrobnerShattering.normalDownset_shattered`: every normal-form monomial is
  shattered by `S`, with `2 ^ T.card ≤ S.card` and `T.card ≤ Nat.log 2 S.card`.
* `Cslib.BooleanAnalysis.GrobnerShattering.normalDownset_downward_closed`: `normalDownset` is
  downward closed.
* `Cslib.BooleanAnalysis.GrobnerShattering.normalDownset_card_and_interpolation`:
  `(normalDownset ord F S).card = S.card` and unique `normalDownset`-supported multilinear
  interpolation of total degree at most `Nat.log 2 S.card`.

## References

* [R. P. Anstee, L. Rónyai, A. Sali, *Shattering News*][AnsteeRonyaiSali2002]
-/

open scoped BigOperators
open Cslib Cslib.BitString

namespace Cslib.BooleanAnalysis.GrobnerShattering

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multilinear polynomial `∑ U, c U * ∏ i ∈ U, X i` built from a subset-indexed coefficient
table. -/
@[expose] public noncomputable def multilinFromCoeffs {R : Type*} [CommSemiring R]
    (c : Finset ι → R) : MvPolynomial ι R :=
  ∑ U : Finset ι, MvPolynomial.C (c U) * ∏ i ∈ U, MvPolynomial.X i

omit [DecidableEq ι] in
/-- Evaluating `multilinFromCoeffs c` at `bitPoint x` expands as the sum of `c U * monomial R U x`.
-/
@[simp] public theorem eval_bitPoint_multilinFromCoeffs {R : Type*} [CommRing R]
    (x : ι → Bool) (c : Finset ι → R) :
    MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c) =
      ∑ U : Finset ι, c U * monomial R U x := by
  simp only [multilinFromCoeffs, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
    MvPolynomial.eval_X, bitPoint, monomial]

/-- A graded multiplicative order on squarefree monomials `Finset ι`. -/
public structure GradedMultOrder (ι : Type*) [DecidableEq ι] where
  /-- Strictly monotone integer rank of each squarefree monomial. -/
  code : Finset ι → ℕ
  /-- Injectivity of the rank map `code`. -/
  code_injective : Function.Injective code
  /-- Smaller cardinality implies smaller rank (gradedness). -/
  graded : ∀ A B : Finset ι, A.card < B.card → code A < code B
  /-- Disjoint union preserves strict order (multiplicativity on squarefree monomials). -/
  union_disjoint_mono : ∀ A B C : Finset ι,
    Disjoint A C → Disjoint B C → code A < code B → code (A ∪ C) < code (B ∪ C)

private lemma sum_two_pow_eq_equivFin {n : ℕ} (A : Finset (Fin n)) :
    ∑ i ∈ A, 2 ^ i.val = (BitString.equivFin n (supportEquiv.symm A) : ℕ) := by
  rw [BitString.val_equivFin_eq_sum]
  calc ∑ i ∈ A, 2 ^ i.val
      = ∑ i : Fin n, if i ∈ A then 2 ^ i.val else 0 := by simp
    _ = ∑ i : Fin n, (supportEquiv.symm A i).toNat * 2 ^ i.val := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ A <;> simp [hi]

private lemma sum_two_pow_lt {n : ℕ} (A : Finset (Fin n)) :
    ∑ i ∈ A, 2 ^ i.val < 2 ^ n := by
  rw [sum_two_pow_eq_equivFin]
  exact (BitString.equivFin n (supportEquiv.symm A)).isLt

/-- Graded colexicographic rank code on `Finset (Fin n)`. -/
@[expose] public def glexCode (n : ℕ) (A : Finset (Fin n)) : ℕ :=
  A.card * 2 ^ n + ∑ i ∈ A, 2 ^ i.val

private lemma glexCode_injective (n : ℕ) : Function.Injective (glexCode n) := by
  intro A B hAB
  have hA_lt := sum_two_pow_lt A
  have hB_lt := sum_two_pow_lt B
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hcard : A.card = B.card := by
    have hdiv := congrArg (· / 2 ^ n) hAB
    simp only [glexCode, mul_comm _ (2 ^ n), Nat.mul_add_div hpos, Nat.div_eq_of_lt hA_lt,
      Nat.div_eq_of_lt hB_lt, add_zero] at hdiv
    exact hdiv
  have hsum : ∑ i ∈ A, 2 ^ i.val = ∑ i ∈ B, 2 ^ i.val := by
    simp only [glexCode, hcard] at hAB
    omega
  rw [sum_two_pow_eq_equivFin, sum_two_pow_eq_equivFin] at hsum
  exact supportEquiv.symm.injective ((BitString.equivFin n).injective (Fin.ext hsum))

private lemma glexCode_graded (n : ℕ) (A B : Finset (Fin n)) (hlt : A.card < B.card) :
    glexCode n A < glexCode n B := by
  have hA_lt := sum_two_pow_lt A
  have h1 : (A.card + 1) * 2 ^ n ≤ B.card * 2 ^ n := Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, one_mul] at h1
  unfold glexCode
  omega

private lemma glexCode_union_of_disjoint (n : ℕ) {A C : Finset (Fin n)} (hAC : Disjoint A C) :
    glexCode n (A ∪ C) = glexCode n A + glexCode n C := by
  unfold glexCode
  rw [Finset.card_union_of_disjoint hAC, Finset.sum_union hAC, Nat.add_mul]
  ring

private lemma glexCode_union_disjoint_mono (n : ℕ) (A B C : Finset (Fin n))
    (hAC : Disjoint A C) (hBC : Disjoint B C) (hlt : glexCode n A < glexCode n B) :
    glexCode n (A ∪ C) < glexCode n (B ∪ C) := by
  rw [glexCode_union_of_disjoint n hAC, glexCode_union_of_disjoint n hBC]
  exact Nat.add_lt_add_right hlt _

/-- Canonical graded colexicographic multiplicative order on `Finset (Fin n)`. -/
@[expose] public def glexOrder (n : ℕ) : GradedMultOrder (Fin n) where
  code := glexCode n
  code_injective := by exact glexCode_injective n
  graded := by exact glexCode_graded n
  union_disjoint_mono := by exact glexCode_union_disjoint_mono n

/-- `T` is the `ord`-leading monomial of some multilinear polynomial vanishing on `S`. -/
@[expose] public def IsLeadingVanishing (ord : GradedMultOrder ι) (F : Type*) [Field F]
    (S : Finset (ι → Bool)) (T : Finset ι) : Prop :=
  ∃ c : Finset ι → F, (∀ x ∈ S, MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c) = 0) ∧
    c T ≠ 0 ∧ (∀ U : Finset ι, c U ≠ 0 → ord.code U ≤ ord.code T)

open scoped Classical in
/-- The Gröbner normal-form downset `𝒩_≺(S)` of non-leading-vanishing monomials. -/
@[expose] public noncomputable def normalDownset (ord : GradedMultOrder ι)
    (F : Type*) [Field F] (S : Finset (ι → Bool)) : Finset (Finset ι) :=
  Finset.univ.filter fun T => ¬ IsLeadingVanishing ord F S T

end Definitions

section Shattering

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Shattering of `T` by `S.image supportEquiv` in Mathlib's `Finset.Shatters` sense is equivalent
to realizing every restriction `σ : ↥T → Bool` by some `x ∈ S`. -/
public theorem shatters_image_supportEquiv_iff (S : Finset (ι → Bool)) (T : Finset ι) :
    (S.image supportEquiv).Shatters T ↔
      ∀ σ : ↥T → Bool, ∃ x ∈ S, ∀ i : ↥T, x i.val = σ i := by
  constructor
  · intro hsh σ
    let U : Finset ι := T.filter fun i => (if hi : i ∈ T then σ ⟨i, hi⟩ else false) = true
    have hUT : U ⊆ T := Finset.filter_subset _ T
    obtain ⟨A, hA, hAT⟩ := hsh hUT
    rcases Finset.mem_image.mp hA with ⟨x, hxS, rfl⟩
    refine ⟨x, hxS, fun ⟨i, hi⟩ => ?_⟩
    have hmem : i ∈ T ∩ supportEquiv x ↔ i ∈ U := by rw [hAT]
    simp only [U, Finset.mem_inter, mem_supportEquiv, Finset.mem_filter, hi, true_and,
      dite_eq_left] at hmem
    cases hxi : x i <;> cases hσi : σ ⟨i, hi⟩ <;> simp [hxi, hσi] at hmem ⊢
  · intro hreal U hUT
    obtain ⟨x, hxS, hxσ⟩ := hreal fun i => decide (i.val ∈ U)
    refine ⟨supportEquiv x, Finset.mem_image_of_mem supportEquiv hxS, ?_⟩
    ext i
    simp only [Finset.mem_inter, mem_supportEquiv]
    constructor
    · rintro ⟨hiT, hxi⟩
      have h := hxσ ⟨i, hiT⟩
      rw [hxi] at h
      exact decide_eq_true_eq.mp h.symm
    · intro hiU
      have hiT : i ∈ T := hUT hiU
      have h := hxσ ⟨i, hiT⟩
      rw [decide_eq_true_eq.mpr hiU] at h
      exact ⟨hiT, h⟩

omit [DecidableEq ι] in
private lemma exists_pattern_indicator_coeffs {F : Type*} [Field F]
    (T : Finset ι) (σ : ↥T → Bool) :
    ∃ c : Finset ι → F,
      (∀ U : Finset ι, c U ≠ 0 → U ⊆ T) ∧
      c T ≠ 0 ∧
      (∀ x : ι → Bool, MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c) =
        if ∀ i : ↥T, x i.val = σ i then 1 else 0) := by
  classical
  let g : (ι → Bool) → F := fun x => if ∀ i : ↥T, x i.val = σ i then 1 else 0
  let c : Finset ι → F := fun U =>
    if U ⊆ T then subsetMobius (fun W => g fun i => decide (i ∈ W)) U else 0
  refine ⟨c, ?_, ?_, ?_⟩
  · intro U hU
    by_contra hnot
    exact hU (ite_eq_right hnot)
  · simp only [c, Finset.Subset.refl, ↓reduceIte, subsetMobius]
    let W₀ : Finset ι := T.filter fun i => (if hi : i ∈ T then σ ⟨i, hi⟩ else false) = true
    have hW₀_mem : W₀ ∈ T.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ T)
    have hiff : ∀ W ∈ T.powerset,
        (∀ i : ↥T, decide (i.val ∈ W) = σ i) ↔ W = W₀ := by
      intro W hW
      have hWT : W ⊆ T := Finset.mem_powerset.mp hW
      constructor
      · intro h
        ext i
        simp only [W₀, Finset.mem_filter]
        by_cases hi : i ∈ T
        · simp only [hi, true_and, dite_eq_left, ← h ⟨i, hi⟩, decide_eq_true_eq]
        · exact ⟨fun hiW => absurd (hWT hiW) hi, fun h' => absurd h'.1 hi⟩
      · rintro rfl ⟨i, hi⟩
        simp [W₀, hi]
    rw [Finset.sum_eq_single W₀]
    · have hgW₀ : g (fun i => decide (i ∈ W₀)) = 1 := ite_eq_left ((hiff W₀ hW₀_mem).mpr rfl)
      rw [hgW₀, zsmul_eq_mul, mul_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    · intro W hW hne
      have hgW : g (fun i => decide (i ∈ W)) = 0 := ite_eq_right fun h => hne ((hiff W hW).mp h)
      rw [hgW, smul_zero]
    · intro hnot
      exact absurd hW₀_mem hnot
  · intro x
    change MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c) = g x
    rw [eval_bitPoint_multilinFromCoeffs]
    have hlocal : ∀ a b : ι → Bool, (∀ v ∈ T, a v = b v) → g a = g b := by
      intro a b hab
      simp only [g]
      refine if_congr (forall_congr' fun ⟨i, hi⟩ => ?_) rfl rfl
      rw [hab i hi]
    have hsum : (∑ U : Finset ι, c U * monomial F U x) =
        ∑ U ∈ T.powerset, subsetMobius (fun W => g fun i => decide (i ∈ W)) U *
          monomial F U x := by
      simp only [c, ite_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun U => ?_) fun _ _ => rfl
      simp
    rw [hsum, eq_sum_subsetMobius_of_local hlocal x]
    exact Finset.sum_congr rfl fun U _ => by
      rw [monomial_apply]
      congr

/-- Every normal-form set `T ∈ normalDownset ord F S` is shattered by `S.image supportEquiv`
(in Mathlib's `Finset.Shatters` sense), giving `2 ^ T.card ≤ S.card` and
`T.card ≤ Nat.log 2 S.card`. -/
public theorem normalDownset_shattered (ord : GradedMultOrder ι) (F : Type*) [Field F]
    (S : Finset (ι → Bool)) (T : Finset ι) (hT : T ∈ normalDownset ord F S) :
    (S.image supportEquiv).Shatters T ∧ 2 ^ T.card ≤ S.card ∧ T.card ≤ Nat.log 2 S.card := by
  classical
  have hnot_lead : ¬ IsLeadingVanishing ord F S T := (Finset.mem_filter.mp hT).2
  have hreal : ∀ σ : ↥T → Bool, ∃ x ∈ S, ∀ i : ↥T, x i.val = σ i := by
    intro σ
    by_contra hmiss
    obtain ⟨c, hsupp, htop, heval⟩ := exists_pattern_indicator_coeffs (F := F) T σ
    apply hnot_lead
    refine ⟨c, ?_, htop, ?_⟩
    · intro x hxS
      rw [heval x]
      exact ite_eq_right fun hall => hmiss ⟨x, hxS, hall⟩
    · intro U hcU
      have hUT : U ⊆ T := hsupp U hcU
      by_cases heq : U = T
      · rw [heq]
      · exact le_of_lt (ord.graded U T (Finset.card_lt_card (lt_of_le_of_ne hUT heq)))
  have hshat : (S.image supportEquiv).Shatters T :=
    (shatters_image_supportEquiv_iff S T).mpr hreal
  have hpow_le : 2 ^ T.card ≤ S.card := by
    choose w hw_mem hw_eq using hreal
    have hinj : Function.Injective (fun σ : ↥T → Bool => (⟨w σ, hw_mem σ⟩ : ↥S)) := by
      intro σ₁ σ₂ heq
      have hw12 : w σ₁ = w σ₂ := Subtype.ext_iff.mp heq
      ext i
      rw [← hw_eq σ₁ i, ← hw_eq σ₂ i, hw12]
    simpa [Fintype.card_pi, Fintype.card_bool, Fintype.card_coe] using
      Fintype.card_le_of_injective _ hinj
  exact ⟨hshat, hpow_le, Nat.le_log_of_pow_le (by decide) hpow_le⟩

end Shattering

section DownwardClosed

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma union_sdiff_code_lt {F : Type*} [Field F] (ord : GradedMultOrder ι)
    {c' : Finset ι → F} {T' T : Finset ι} (hsub : T' ⊆ T)
    (hmax' : ∀ U : Finset ι, c' U ≠ 0 → ord.code U ≤ ord.code T')
    {U : Finset ι} (hc'U : c' U ≠ 0) (hne : U ≠ T') :
    ord.code (U ∪ (T \ T')) < ord.code T := by
  set D := T \ T'
  have hT'_union : T' ∪ D = T := Finset.union_sdiff_of_subset hsub
  have hT'_disj : Disjoint T' D := Finset.disjoint_sdiff
  have hcode_le : ord.code U ≤ ord.code T' := hmax' U hc'U
  have hcode_lt : ord.code U < ord.code T' :=
    lt_of_le_of_ne hcode_le fun h => hne (ord.code_injective h)
  have hcard_le : U.card ≤ T'.card := by
    by_contra hgt
    exact not_lt_of_ge hcode_le (ord.graded T' U (Nat.lt_of_not_le hgt))
  by_cases hdisjU : Disjoint U D
  · rw [← hT'_union]
    exact ord.union_disjoint_mono U T' D hdisjU hT'_disj hcode_lt
  · have hinter_pos : 1 ≤ (U ∩ D).card :=
      Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hdisjU)
    have hunion_card := Finset.card_union_add_card_inter U D
    have hT_card : T.card = T'.card + D.card := by
      rw [← hT'_union, Finset.card_union_of_disjoint hT'_disj]
    exact ord.graded (U ∪ D) T (by omega)

private lemma eval_fiberwise_union {F : Type*} [Field F]
    (c' : Finset ι → F) (D : Finset ι) (x : ι → Bool) :
    MvPolynomial.eval (bitPoint x)
        (multilinFromCoeffs fun W => ∑ U ∈ Finset.univ.filter (fun U => U ∪ D = W), c' U) =
      MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c') * monomial F D x := by
  rw [eval_bitPoint_multilinFromCoeffs, eval_bitPoint_multilinFromCoeffs]
  have hpart := Finset.sum_fiberwise (Finset.univ : Finset (Finset ι)) (fun U => U ∪ D)
    (fun U => c' U * monomial F (U ∪ D) x)
  have hlhs : (∑ W : Finset ι,
      (∑ U ∈ Finset.univ.filter (fun U => U ∪ D = W), c' U) * monomial F W x) =
      ∑ W : Finset ι, ∑ U ∈ Finset.univ.filter (fun U => U ∪ D = W),
        c' U * monomial F (U ∪ D) x := by
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun U hU => by rw [(Finset.mem_filter.mp hU).2]
  rw [hlhs, hpart, Finset.sum_mul]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [mul_assoc, ← Pi.mul_apply, monomial_mul]

/-- `normalDownset ord F S` is downward closed (a simplicial complex). -/
public theorem normalDownset_downward_closed (ord : GradedMultOrder ι)
    (F : Type*) [Field F] (S : Finset (ι → Bool)) {T' T : Finset ι}
    (hsub : T' ⊆ T) (hT : T ∈ normalDownset ord F S) :
    T' ∈ normalDownset ord F S := by
  classical
  have hnot_leadT : ¬ IsLeadingVanishing ord F S T := (Finset.mem_filter.mp hT).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ T', ?_⟩
  rintro ⟨c', hvan', hc'T', hmax'⟩
  apply hnot_leadT
  set D := T \ T'
  have hT'_union : T' ∪ D = T := Finset.union_sdiff_of_subset hsub
  let c : Finset ι → F := fun W => ∑ U ∈ Finset.univ.filter (fun U => U ∪ D = W), c' U
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x hxS
    rw [eval_fiberwise_union, hvan' x hxS, zero_mul]
  · have hT'_mem : T' ∈ Finset.univ.filter (fun U => U ∪ D = T) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ T', hT'_union⟩
    have hcT : c T = c' T' := by
      simp only [c]
      rw [← Finset.add_sum_erase _ _ hT'_mem]
      have her0 : ∑ U ∈ (Finset.univ.filter (fun U => U ∪ D = T)).erase T', c' U = 0 := by
        refine Finset.sum_eq_zero fun U hU => ?_
        rcases Finset.mem_erase.mp hU with ⟨hne, hmem⟩
        by_contra hnz
        have hlt := union_sdiff_code_lt ord hsub hmax' hnz hne
        rw [(Finset.mem_filter.mp hmem).2] at hlt
        exact lt_irrefl _ hlt
      rw [her0, add_zero]
    rwa [hcT]
  · intro W hcW
    have hex : ∃ U ∈ Finset.univ.filter (fun U => U ∪ D = W), c' U ≠ 0 := by
      by_contra hall0
      exact hcW (Finset.sum_eq_zero fun U hU =>
        Decidable.byContradiction fun hnz => hall0 ⟨U, hU, hnz⟩)
    rcases hex with ⟨U, hU, hc'U⟩
    rw [← (Finset.mem_filter.mp hU).2]
    by_cases heq : U = T'
    · rw [heq, hT'_union]
    · exact le_of_lt (union_sdiff_code_lt ord hsub hmax' hc'U heq)

end DownwardClosed

section CardinalityAndInterpolation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma totalDegree_multilinFromCoeffs_le {F : Type*} [Field F]
    (c : Finset ι → F) (d : ℕ) (hdeg : ∀ U : Finset ι, c U ≠ 0 → U.card ≤ d) :
    (multilinFromCoeffs c).totalDegree ≤ d := by
  unfold multilinFromCoeffs
  refine MvPolynomial.totalDegree_finsetSum_le fun U _ => ?_
  by_cases hcU : c U = 0
  · simp [hcU]
  · calc (MvPolynomial.C (c U) * ∏ i ∈ U, MvPolynomial.X i).totalDegree
        ≤ (MvPolynomial.C (c U)).totalDegree +
            (∏ i ∈ U, (MvPolynomial.X i : MvPolynomial ι F)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = (∏ i ∈ U, (MvPolynomial.X i : MvPolynomial ι F)).totalDegree := by
          rw [MvPolynomial.totalDegree_C, zero_add]
      _ ≤ ∑ i ∈ U, (MvPolynomial.X i : MvPolynomial ι F).totalDegree :=
          MvPolynomial.totalDegree_finsetProd U _
      _ = U.card := by simp [MvPolynomial.totalDegree_X]
      _ ≤ d := hdeg U hcU

private lemma reduce_step {F : Type*} [Field F] (ord : GradedMultOrder ι)
    (S : Finset (ι → Bool)) (bound : ℕ) (c₀ : Finset ι → F)
    (hbd : ∀ U : Finset ι, U ∉ normalDownset ord F S → c₀ U ≠ 0 → ord.code U < bound + 1)
    {UStar : Finset ι} (hUStar_notN : UStar ∉ normalDownset ord F S)
    (hcode_eq : ord.code UStar = bound) :
    ∃ c₁ : Finset ι → F,
      (∀ W : Finset ι, W ∉ normalDownset ord F S → c₁ W ≠ 0 → ord.code W < bound) ∧
      (∀ x ∈ S, MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c₁) =
        MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c₀)) := by
  classical
  have hlead : IsLeadingVanishing ord F S UStar := by
    by_contra hnot
    exact hUStar_notN (Finset.mem_filter.mpr ⟨Finset.mem_univ UStar, hnot⟩)
  rcases hlead with ⟨g, hg_van, hg_top, hg_max⟩
  let ratio : F := c₀ UStar * (g UStar)⁻¹
  let c₁ : Finset ι → F := fun W => c₀ W - ratio * g W
  refine ⟨c₁, ?_, ?_⟩
  · intro W hWN hc₁W
    by_cases hWU : W = UStar
    · exfalso
      apply hc₁W
      simp only [c₁, ratio, hWU]
      rw [mul_assoc, inv_mul_cancel₀ hg_top, mul_one, sub_self]
    · by_cases hgW : g W = 0
      · have hc₀W : c₀ W ≠ 0 := fun h0 => hc₁W (by simp [c₁, h0, hgW])
        have hlt_succ := hbd W hWN hc₀W
        have hne_bd : ord.code W ≠ bound :=
          fun heq => hWU (ord.code_injective (heq.trans hcode_eq.symm))
        omega
      · have hlt_UStar : ord.code W < ord.code UStar :=
          lt_of_le_of_ne (hg_max W hgW) fun h => hWU (ord.code_injective h)
        omega
  · intro x hxS
    rw [eval_bitPoint_multilinFromCoeffs, eval_bitPoint_multilinFromCoeffs]
    have hg0 := hg_van x hxS
    rw [eval_bitPoint_multilinFromCoeffs] at hg0
    have hlin : (∑ W : Finset ι, c₁ W * monomial F W x) =
        (∑ W : Finset ι, c₀ W * monomial F W x) -
          ratio * (∑ W : Finset ι, g W * monomial F W x) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun W _ => by simp only [c₁]; ring
    rw [hlin, hg0, mul_zero, sub_zero]

private lemma reduce_bound {F : Type*} [Field F] (ord : GradedMultOrder ι)
    (S : Finset (ι → Bool)) :
    ∀ bound : ℕ, ∀ c₀ : Finset ι → F,
      (∀ U : Finset ι, U ∉ normalDownset ord F S → c₀ U ≠ 0 → ord.code U < bound) →
      ∃ c : Finset ι → F,
        (∀ U : Finset ι, U ∉ normalDownset ord F S → c U = 0) ∧
        (∀ x ∈ S, MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c) =
          MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c₀))
  | 0, c₀, hbd =>
      ⟨c₀, fun U hUN => by
          by_contra hnz
          exact Nat.not_lt_zero _ (hbd U hUN hnz),
        fun _ _ => rfl⟩
  | bound + 1, c₀, hbd => by
      classical
      by_cases hex : ∃ UStar : Finset ι,
          UStar ∉ normalDownset ord F S ∧ c₀ UStar ≠ 0 ∧ ord.code UStar = bound
      · rcases hex with ⟨UStar, hUStar_notN, _, hcode_eq⟩
        obtain ⟨c₁, hc₁_bd, hc₁_ev⟩ := reduce_step ord S bound c₀ hbd hUStar_notN hcode_eq
        obtain ⟨c, hc_supp, hc_ev⟩ := reduce_bound ord S bound c₁ hc₁_bd
        exact ⟨c, hc_supp, fun x hxS => (hc_ev x hxS).trans (hc₁_ev x hxS)⟩
      · refine reduce_bound ord S bound c₀ fun W hWN hc₀W => ?_
        have hlt_succ := hbd W hWN hc₀W
        have hne_bd : ord.code W ≠ bound := fun heq => hex ⟨W, hWN, hc₀W, heq⟩
        omega

private lemma exists_normalDownset_interpolant {F : Type*} [Field F] (ord : GradedMultOrder ι)
    (S : Finset (ι → Bool)) (f : (ι → Bool) → F) :
    ∃ c : Finset ι → F,
      (∀ U : Finset ι, U ∉ normalDownset ord F S → c U = 0) ∧
      (∀ x ∈ S, MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c) = f x) := by
  let c₀ : Finset ι → F := subsetMobius fun T => f fun i => decide (i ∈ T)
  have hc₀ : ∀ x : ι → Bool, MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c₀) = f x := by
    intro x
    rw [eval_bitPoint_multilinFromCoeffs]
    simpa [c₀] using (congrFun (eq_sum_subsetMobius_smul_monomial f) x).symm
  set maxCode := ((Finset.univ : Finset (Finset ι)).image ord.code).max'
    (Finset.image_nonempty.mpr ⟨∅, Finset.mem_univ ∅⟩)
  obtain ⟨c, hc_supp, hc_ev⟩ := reduce_bound ord S (maxCode + 1) c₀ fun U _ _ =>
    Nat.lt_succ_of_le (Finset.le_max' _ _ (Finset.mem_image_of_mem ord.code (Finset.mem_univ U)))
  exact ⟨c, hc_supp, fun x hxS => (hc_ev x hxS).trans (hc₀ x)⟩

private lemma eq_zero_of_normalDownset_vanish {F : Type*} [Field F] (ord : GradedMultOrder ι)
    (S : Finset (ι → Bool)) (d : Finset ι → F)
    (hd_supp : ∀ U : Finset ι, U ∉ normalDownset ord F S → d U = 0)
    (hd_van : ∀ x ∈ S, MvPolynomial.eval (bitPoint x) (multilinFromCoeffs d) = 0) :
    ∀ U : Finset ι, d U = 0 := by
  classical
  by_contra hnot_all0
  set suppD := (Finset.univ : Finset (Finset ι)).filter fun U => d U ≠ 0
  have hsuppD_ne : suppD.Nonempty := by
    by_contra hempty
    apply hnot_all0
    intro U
    by_contra hdU
    exact hempty ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ U, hdU⟩⟩
  obtain ⟨U_max, hU_max_mem, hU_max_ge⟩ := suppD.exists_max_image ord.code hsuppD_ne
  have hd_max_nz : d U_max ≠ 0 := (Finset.mem_filter.mp hU_max_mem).2
  have hU_max_in_N : U_max ∈ normalDownset ord F S := by
    by_contra hnotN
    exact hd_max_nz (hd_supp U_max hnotN)
  have hnot_lead : ¬ IsLeadingVanishing ord F S U_max := (Finset.mem_filter.mp hU_max_in_N).2
  exact hnot_lead ⟨d, hd_van, hd_max_nz,
    fun W hdW => hU_max_ge W (Finset.mem_filter.mpr ⟨Finset.mem_univ W, hdW⟩)⟩

private noncomputable def evalNormalLinearMap (ord : GradedMultOrder ι) (F : Type*) [Field F]
    (S : Finset (ι → Bool)) :
    (↥(normalDownset ord F S) → F) →ₗ[F] (↥S → F) where
  toFun α x :=
    MvPolynomial.eval (bitPoint x.val)
      (multilinFromCoeffs fun U => if hU : U ∈ normalDownset ord F S then α ⟨U, hU⟩ else 0)
  map_add' α β := by
    ext x
    simp only [Pi.add_apply, eval_bitPoint_multilinFromCoeffs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    split_ifs <;> simp [add_mul]
  map_smul' r α := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, eval_bitPoint_multilinFromCoeffs,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    split_ifs <;> ring

private lemma evalNormalLinearMap_bijective (ord : GradedMultOrder ι) (F : Type*) [Field F]
    (S : Finset (ι → Bool)) :
    Function.Bijective (evalNormalLinearMap ord F S) := by
  classical
  constructor
  · intro α β hαβ
    have hsub : evalNormalLinearMap ord F S (α - β) = 0 := by rw [map_sub, hαβ, sub_self]
    let d : Finset ι → F :=
      fun U => if hU : U ∈ normalDownset ord F S then (α - β) ⟨U, hU⟩ else 0
    have hall0 := eq_zero_of_normalDownset_vanish ord S d
      (fun U hUN => dite_eq_right hUN) (fun x hxS => congrFun hsub ⟨x, hxS⟩)
    ext ⟨U, hUN⟩
    have h0 := hall0 U
    simp only [d, dite_eq_left hUN, Pi.sub_apply] at h0
    exact sub_eq_zero.mp h0
  · intro fS
    let fFull : (ι → Bool) → F := fun x => if hx : x ∈ S then fS ⟨x, hx⟩ else 0
    obtain ⟨c, hc_supp, hc_ev⟩ := exists_normalDownset_interpolant ord S fFull
    refine ⟨fun u => c u.val, ?_⟩
    ext ⟨x, hxS⟩
    have hext : (fun U => if hU : U ∈ normalDownset ord F S then c U else 0) = c := by
      ext U
      split_ifs with hUN
      · rfl
      · exact (hc_supp U hUN).symm
    change MvPolynomial.eval (bitPoint x) (multilinFromCoeffs _) = fS ⟨x, hxS⟩
    rw [hext, hc_ev x hxS]
    simp [fFull, hxS]

/-- **Anstee–Rónyai–Sali Gröbner-downset cardinality and interpolation theorem**
[AnsteeRonyaiSali2002]: for every field `F`, graded multiplicative order `ord`, and finite
`S ⊆ {0, 1}^ι`, `(normalDownset ord F S).card = S.card` and every `f : (ι → Bool) → F` agrees on
`S` with a unique `normalDownset ord F S`-supported multilinear polynomial of total degree
`≤ Nat.log 2 S.card`. -/
public theorem normalDownset_card_and_interpolation (ord : GradedMultOrder ι)
    (F : Type*) [Field F] (S : Finset (ι → Bool)) :
    (normalDownset ord F S).card = S.card ∧
      ∀ f : (ι → Bool) → F, ∃! c : Finset ι → F,
        (∀ U : Finset ι, U ∉ normalDownset ord F S → c U = 0) ∧
        (∀ x ∈ S, MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c) = f x) ∧
        (multilinFromCoeffs c).totalDegree ≤ Nat.log 2 S.card := by
  have hcard_eq : (normalDownset ord F S).card = S.card := by
    have hfin := (LinearEquiv.ofBijective (evalNormalLinearMap ord F S)
      (evalNormalLinearMap_bijective ord F S)).finrank_eq
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe] at hfin
  refine ⟨hcard_eq, fun f => ?_⟩
  obtain ⟨c, hc_supp, hc_ev⟩ := exists_normalDownset_interpolant ord S f
  have hc_deg : (multilinFromCoeffs c).totalDegree ≤ Nat.log 2 S.card := by
    refine totalDegree_multilinFromCoeffs_le c (Nat.log 2 S.card) fun U hcU => ?_
    have hUN : U ∈ normalDownset ord F S :=
      Decidable.byContradiction fun hnotN => hcU (hc_supp U hnotN)
    exact (normalDownset_shattered ord F S U hUN).2.2
  refine ⟨c, ⟨hc_supp, hc_ev, hc_deg⟩, ?_⟩
  rintro c' ⟨hc'_supp, hc'_ev, _⟩
  ext U
  have hdiff_van : ∀ x ∈ S,
      MvPolynomial.eval (bitPoint x) (multilinFromCoeffs fun W => c' W - c W) = 0 := by
    intro x hxS
    rw [eval_bitPoint_multilinFromCoeffs]
    have hlin : (∑ W : Finset ι, (c' W - c W) * monomial F W x) =
        MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c') -
          MvPolynomial.eval (bitPoint x) (multilinFromCoeffs c) := by
      rw [eval_bitPoint_multilinFromCoeffs, eval_bitPoint_multilinFromCoeffs,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun W _ => sub_mul _ _ _
    rw [hlin, hc'_ev x hxS, hc_ev x hxS, sub_self]
  have hdiff_supp : ∀ W : Finset ι, W ∉ normalDownset ord F S → c' W - c W = 0 := fun W hWN => by
    rw [hc'_supp W hWN, hc_supp W hWN, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_normalDownset_vanish ord S _ hdiff_supp hdiff_van U)

end CardinalityAndInterpolation

end Cslib.BooleanAnalysis.GrobnerShattering
