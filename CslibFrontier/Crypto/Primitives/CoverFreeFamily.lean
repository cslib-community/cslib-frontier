/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Order.Antichain

/-!
# Cover-free families and the Kautz–Singleton construction

An `r`-cover-free family (also known as a superimposed code or `r`-disjunct family) is a finite
family `ℱ` of finite sets in which no block `B ∈ ℱ` is contained in the union of at most `r` other
blocks of `ℱ` (Kautz–Singleton, IEEE Trans. Inf. Theory 1964; Erdős–Frankl–Füredi, Israel J. Math.
1985). Equivalently, `0`-cover-free means `∅ ∉ ℱ`, `1`-cover-free means `∅ ∉ ℱ` together with the
Sperner antichain condition on `⊆`, and for every `r` a family `ℱ` is `r`-cover-free iff unioning
up to `r` blocks is uniquely inverted by `decode ℱ Y := ℱ.filter (· ⊆ Y)` (non-adaptive group
testing).

A division-free counting argument shows that if every block has size at least `w`, distinct blocks
intersect in at most `t` elements, and `r * t < w`, then `ℱ` is `r`-cover-free. Applying this to
the graphs `{(i, c i) | i : ι}` of codewords of a Reed–Solomon code `Cslib.Code.reedSolomon pts k`
(reusing `Cslib.Code.le_hammingNorm_of_mem_reedSolomon`) yields the Kautz–Singleton construction: a
Reed–Solomon subcode of degree bound `k` over injective evaluation points `pts : ι → F` is
`r`-cover-free whenever `r * (k - 1) < Fintype.card ι`.

## Scope

This module formalizes finite `Finset (Finset X)` cover-free families, small-`r`
characterizations, non-adaptive union decoding, the intersection-weight counting criterion,
private-element and covering-witness boundaries, and the deterministic Kautz–Singleton Reed–Solomon
construction. Asymptotic probabilistic existence bounds (random coding / Lovász local lemma),
ground-set lower bounds for large families, and sublinear-time group-testing decoding algorithms
are out of scope.

Related modules in `CslibFrontier`:

* Upstream PR #9332 (Foundations/Combinatorics/SetFamily/CoverFree) defines
  `IsRCoverFree` with an added `r + 1 ≤ F.card` guard for non-asymptotic ground-set lower
  bounds (`coverFree_groundSet_lower`) using real logarithms. `IsCoverFree` omits
  `r + 1 ≤ ℱ.card`, which preserves small-family boundary cases (`{∅}`, `k = 0`, `r = 0`) and
  keeps this module free of `Mathlib.Analysis.SpecialFunctions.Log.Base`.
* `CslibFrontier/Foundations/Combinatorics/Design/ReedSolomon.lean` defines `Cslib.IsDesign`,
  `Cslib.polynomialBlock`, and `Cslib.rsDesign` for all polynomials over `ZMod q` on `Fin m`;
  `reedSolomonGraphFamily` generalizes to arbitrary finite evaluation domains `ι`, injective
  points `pts : ι → F`, and arbitrary subcodes `Γ` of `Cslib.Code.reedSolomon pts k`.

## Main definitions

* `Cslib.Crypto.Primitives.CoverFreeFamily.IsCoverFree`: the `r`-cover-free predicate on finite
  set families.
* `Cslib.Crypto.Primitives.CoverFreeFamily.decode`: non-adaptive group-testing decoder returning all
  blocks contained in a union `Y`.
* `Cslib.Crypto.Primitives.CoverFreeFamily.reedSolomonGraph`: the graph `{(i, c i) | i : ι}` of a
  codeword `c : ι → F`.
* `Cslib.Crypto.Primitives.CoverFreeFamily.reedSolomonGraphFamily`: the family of codeword graphs
  for a finite code `Γ : Finset (ι → F)`.

## Main results

* `Cslib.Crypto.Primitives.CoverFreeFamily.isCoverFree_zero_iff`: `0`-cover-free iff `∅ ∉ ℱ`.
* `Cslib.Crypto.Primitives.CoverFreeFamily.isCoverFree_one_iff_antichain`: `1`-cover-free iff
  `∅ ∉ ℱ` and `ℱ` is a `⊆`-antichain.
* `Cslib.Crypto.Primitives.CoverFreeFamily.IsCoverFree.anti_left`,
  `Cslib.Crypto.Primitives.CoverFreeFamily.IsCoverFree.subset`: monotonicity in `r` and in `ℱ`.
* `Cslib.Crypto.Primitives.CoverFreeFamily.IsCoverFree.mem_of_subset_biUnion`: covering a member
  by at most `r` members forces it into the covering subfamily.
* `Cslib.Crypto.Primitives.CoverFreeFamily.decode_biUnion_eq`,
  `Cslib.Crypto.Primitives.CoverFreeFamily.isCoverFree_iff_decode_biUnion_eq`,
  `Cslib.Crypto.Primitives.CoverFreeFamily.biUnion_injOn`,
  `Cslib.Crypto.Primitives.CoverFreeFamily.subset_iff_biUnion_subset`: non-adaptive union decoding,
  iff characterization via `decode`, union-injectivity, and subset preservation up to `r` blocks.
* `Cslib.Crypto.Primitives.CoverFreeFamily.IsCoverFree.exists_private_mem`,
  `Cslib.Crypto.Primitives.CoverFreeFamily.not_isCoverFree_of_subset_biUnion`: private-element
  existence and sharpness refutation from a covering witness.
* `Cslib.Crypto.Primitives.CoverFreeFamily.isCoverFree_of_card_inter_le`: division-free
  intersection/weight criterion (`r * t < w`).
* `Cslib.Crypto.Primitives.CoverFreeFamily.mem_reedSolomonGraph`,
  `Cslib.Crypto.Primitives.CoverFreeFamily.reedSolomonGraph_injective`,
  `Cslib.Crypto.Primitives.CoverFreeFamily.card_reedSolomonGraph`,
  `Cslib.Crypto.Primitives.CoverFreeFamily.card_reedSolomonGraph_inter_add_hammingDist`,
  `Cslib.Crypto.Primitives.CoverFreeFamily.card_reedSolomonGraph_inter_le_of_mem_reedSolomon`,
  `Cslib.Crypto.Primitives.CoverFreeFamily.isCoverFree_reedSolomonGraphFamily`: properties of the
  Kautz–Singleton Reed–Solomon graph family.

## References

* W. H. Kautz and R. C. Singleton, *Nonrandom binary superimposed codes*, IEEE Transactions on
  Information Theory (1964)
* P. Erdős, P. Frankl, and Z. Füredi, *Families of finite sets in which no set is covered by the
  union of `r` others*, Israel Journal of Mathematics (1985)
-/

public section

namespace Cslib.Crypto.Primitives.CoverFreeFamily

open Finset

section Basic

variable {X : Type*} [DecidableEq X]

/-- A finite family `ℱ` of finite sets is `r`-cover-free when no member `B ∈ ℱ` is covered by the
union of `r` or fewer other members of `ℱ`. -/
@[expose] def IsCoverFree (r : ℕ) (ℱ : Finset (Finset X)) : Prop :=
  ∀ B ∈ ℱ, ∀ S ⊆ ℱ.erase B, S.card ≤ r → ¬ B ⊆ S.biUnion id

/-- Non-adaptive group-testing decoder: returns every block of `ℱ` contained in the pooled union
`Y`. -/
@[expose] def decode (ℱ : Finset (Finset X)) (Y : Finset X) : Finset (Finset X) :=
  ℱ.filter (· ⊆ Y)

variable {r r₁ r₂ : ℕ} {ℱ ℱ₁ ℱ₂ : Finset (Finset X)}

/-- A family is `0`-cover-free iff it does not contain the empty set. -/
theorem isCoverFree_zero_iff : IsCoverFree 0 ℱ ↔ ∅ ∉ ℱ := by
  refine ⟨fun h h0 => h ∅ h0 ∅ (empty_subset _) le_rfl (empty_subset _), ?_⟩
  intro h0 B hB S _ hS hsub
  obtain rfl := card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
  rw [biUnion_empty, subset_empty] at hsub
  exact h0 (hsub ▸ hB)

/-- A family is `1`-cover-free iff it omits `∅` and forms a `⊆`-antichain. Note that `{∅}` is an
antichain under `⊆` yet fails `1`-cover-freeness via the empty subfamily `S = ∅`. -/
theorem isCoverFree_one_iff_antichain :
    IsCoverFree 1 ℱ ↔ ∅ ∉ ℱ ∧ IsAntichain (· ⊆ ·) (ℱ : Set (Finset X)) := by
  constructor
  · intro h
    refine ⟨isCoverFree_zero_iff.mp fun B hB S hS hcard =>
      h B hB S hS (hcard.trans (Nat.zero_le 1)), fun A hA B hB hne hsub => ?_⟩
    exact h A hA {B} (singleton_subset_iff.mpr (mem_erase.mpr ⟨hne.symm, hB⟩))
      (card_singleton B).le (by simpa only [singleton_biUnion, id_eq] using hsub)
  · rintro ⟨h0, hant⟩ B hB S hS hcard hsub
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hcard0 | hcard1
    · obtain rfl := card_eq_zero.mp hcard0
      rw [biUnion_empty, subset_empty] at hsub
      exact h0 (hsub ▸ hB)
    · obtain ⟨A, rfl⟩ := card_eq_one.mp hcard1
      obtain ⟨hne, hA⟩ := mem_erase.mp (singleton_subset_iff.mp hS)
      rw [singleton_biUnion, id_eq] at hsub
      exact hant hB hA hne.symm hsub

/-- Monotonicity in the collusion bound `r`: every `r₂`-cover-free family is `r₁`-cover-free for
`r₁ ≤ r₂`. -/
theorem IsCoverFree.anti_left (hr : r₁ ≤ r₂) (h : IsCoverFree r₂ ℱ) : IsCoverFree r₁ ℱ :=
  fun B hB S hS hcard => h B hB S hS (hcard.trans hr)

/-- Monotonicity in the family `ℱ`: every subfamily of an `r`-cover-free family is
`r`-cover-free. -/
theorem IsCoverFree.subset (hsub : ℱ₁ ⊆ ℱ₂) (h : IsCoverFree r ℱ₂) : IsCoverFree r ℱ₁ :=
  fun B hB S hS hcard => h B (hsub hB) S (hS.trans (erase_subset_erase B hsub)) hcard

/-- If `ℱ` is `r`-cover-free and `B ∈ ℱ` is covered by the union of a subfamily `S ⊆ ℱ` of size
at most `r`, then `B` must belong to `S`. -/
theorem IsCoverFree.mem_of_subset_biUnion (h : IsCoverFree r ℱ) {B : Finset X} (hB : B ∈ ℱ)
    {S : Finset (Finset X)} (hS : S ⊆ ℱ) (hcard : S.card ≤ r) (hsub : B ⊆ S.biUnion id) :
    B ∈ S := by
  by_contra hBS
  refine h B hB S (fun A hA => mem_erase.mpr ⟨fun hEq => hBS (hEq ▸ hA), hS hA⟩) hcard hsub

/-- Non-adaptive group-testing correctness: in an `r`-cover-free family, `decode ℱ` recovers any
subfamily `S ⊆ ℱ` of size at most `r` from the union `S.biUnion id`. -/
theorem decode_biUnion_eq (h : IsCoverFree r ℱ) {S : Finset (Finset X)} (hS : S ⊆ ℱ)
    (hcard : S.card ≤ r) : decode ℱ (S.biUnion id) = S := by
  ext B
  rw [decode, mem_filter]
  exact ⟨fun ⟨hB, hsub⟩ => h.mem_of_subset_biUnion hB hS hcard hsub,
    fun hB => ⟨hS hB, subset_biUnion_of_mem id hB⟩⟩

/-- Non-adaptive group-testing characterization: `ℱ` is `r`-cover-free iff `decode ℱ` recovers
every subfamily `S ⊆ ℱ` of size at most `r` from `S.biUnion id`. -/
theorem isCoverFree_iff_decode_biUnion_eq :
    IsCoverFree r ℱ ↔ ∀ S ⊆ ℱ, S.card ≤ r → decode ℱ (S.biUnion id) = S := by
  refine ⟨fun h _ hS hcard => decode_biUnion_eq h hS hcard, fun h B hB S hS hcard hsub => ?_⟩
  have hmem : B ∈ decode ℱ (S.biUnion id) := mem_filter.mpr ⟨hB, hsub⟩
  rw [h S (hS.trans (erase_subset B ℱ)) hcard] at hmem
  obtain ⟨hne, _⟩ := mem_erase.mp (hS hmem)
  exact hne rfl

/-- Union-injectivity: in an `r`-cover-free family, distinct subfamilies of size at most `r` have
distinct unions. -/
theorem biUnion_injOn (h : IsCoverFree r ℱ) {S₁ S₂ : Finset (Finset X)} (h₁ : S₁ ⊆ ℱ)
    (h₂ : S₂ ⊆ ℱ) (hr₁ : S₁.card ≤ r) (hr₂ : S₂.card ≤ r)
    (heq : S₁.biUnion id = S₂.biUnion id) : S₁ = S₂ := by
  rw [← decode_biUnion_eq h h₁ hr₁, ← decode_biUnion_eq h h₂ hr₂, heq]

/-- Union-inclusion characterizes subfamily inclusion whenever the covering subfamily `T` has size
at most `r`. -/
theorem subset_iff_biUnion_subset (h : IsCoverFree r ℱ) {S T : Finset (Finset X)} (hS : S ⊆ ℱ)
    (hT : T ⊆ ℱ) (hrT : T.card ≤ r) : S ⊆ T ↔ S.biUnion id ⊆ T.biUnion id :=
  ⟨fun hST => biUnion_subset_biUnion_of_subset_left id hST, fun hsub _ hB =>
    h.mem_of_subset_biUnion (hS hB) hT hrT ((subset_biUnion_of_mem id hB).trans hsub)⟩

/-- Every block `B ∈ ℱ` in an `r`-cover-free family has a private element omitted by any `r` or
fewer other blocks. -/
theorem IsCoverFree.exists_private_mem (h : IsCoverFree r ℱ) {B : Finset X} (hB : B ∈ ℱ)
    {S : Finset (Finset X)} (hS : S ⊆ ℱ.erase B) (hcard : S.card ≤ r) :
    ∃ x ∈ B, ∀ A ∈ S, x ∉ A := by
  obtain ⟨x, hxB, hxU⟩ := not_subset.mp (h B hB S hS hcard)
  exact ⟨x, hxB, fun A hA hxA => hxU (mem_biUnion.mpr ⟨A, hA, hxA⟩)⟩

/-- Refutation witness: exhibiting a block `B ∈ ℱ` covered by at most `r` other blocks proves
`¬ IsCoverFree r ℱ`. -/
theorem not_isCoverFree_of_subset_biUnion {B : Finset X} (hB : B ∈ ℱ) {S : Finset (Finset X)}
    (hS : S ⊆ ℱ.erase B) (hcard : S.card ≤ r) (hsub : B ⊆ S.biUnion id) :
    ¬ IsCoverFree r ℱ :=
  fun h => h B hB S hS hcard hsub

/-- Division-free counting criterion: if every block in `ℱ` has size at least `w`, distinct blocks
share at most `t` elements, and `r * t < w`, then `ℱ` is `r`-cover-free. -/
theorem isCoverFree_of_card_inter_le {w t : ℕ} (hw : ∀ B ∈ ℱ, w ≤ B.card)
    (ht : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → (A ∩ B).card ≤ t) (hrt : r * t < w) :
    IsCoverFree r ℱ := by
  intro B hB S hS hcard hsub
  have hcov : B = S.biUnion fun A => B ∩ A := by
    ext x
    simp only [mem_biUnion, mem_inter]
    refine ⟨fun hx => ?_, fun ⟨_, _, hx, _⟩ => hx⟩
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp (hsub hx)
    exact ⟨A, hA, hx, hxA⟩
  have hle : B.card ≤ S.card * t := by
    calc B.card
        = (S.biUnion fun A => B ∩ A).card := congrArg card hcov
      _ ≤ ∑ A ∈ S, (B ∩ A).card := card_biUnion_le
      _ ≤ ∑ _ ∈ S, t := by
          refine sum_le_sum fun A hA => ?_
          obtain ⟨hne, hA'⟩ := mem_erase.mp (hS hA)
          exact ht B hB A hA' hne.symm
      _ = S.card * t := by rw [sum_const, smul_eq_mul]
  have hmul : S.card * t ≤ r * t := Nat.mul_le_mul_right t hcard
  have hBw := hw B hB
  omega

end Basic

section ReedSolomon

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq F]

/-- The graph `{(i, c i) | i : ι}` of a word `c : ι → F`. -/
@[expose] def reedSolomonGraph (c : ι → F) : Finset (ι × F) :=
  univ.image fun i => (i, c i)

/-- The Kautz–Singleton family formed by taking the codeword graphs of a finite code
`Γ : Finset (ι → F)`. -/
@[expose] def reedSolomonGraphFamily (Γ : Finset (ι → F)) : Finset (Finset (ι × F)) :=
  Γ.image reedSolomonGraph

/-- Membership characterization for `reedSolomonGraph c`. -/
theorem mem_reedSolomonGraph {c : ι → F} {i : ι} {y : F} :
    (i, y) ∈ reedSolomonGraph c ↔ y = c i := by
  rw [reedSolomonGraph, mem_image]
  constructor
  · rintro ⟨j, -, h⟩
    cases h
    rfl
  · rintro rfl
    exact ⟨i, mem_univ i, rfl⟩

/-- Distinct words produce distinct graphs. -/
theorem reedSolomonGraph_injective :
    Function.Injective (reedSolomonGraph : (ι → F) → Finset (ι × F)) := by
  intro c₁ c₂ h
  ext i
  have hmem : (i, c₁ i) ∈ reedSolomonGraph c₂ := h ▸ mem_reedSolomonGraph.mpr rfl
  exact mem_reedSolomonGraph.mp hmem

/-- Every codeword graph has size `Fintype.card ι`. -/
theorem card_reedSolomonGraph (c : ι → F) : (reedSolomonGraph c).card = Fintype.card ι := by
  rw [reedSolomonGraph, card_image_of_injective _ (fun _ _ h => by cases h; rfl), card_univ]

/-- The intersection size of two codeword graphs plus the Hamming distance of the words equals the
code length `Fintype.card ι`. -/
theorem card_reedSolomonGraph_inter_add_hammingDist (c₁ c₂ : ι → F) :
    (reedSolomonGraph c₁ ∩ reedSolomonGraph c₂).card + hammingDist c₁ c₂ = Fintype.card ι := by
  have hinter : reedSolomonGraph c₁ ∩ reedSolomonGraph c₂ =
      (univ.filter fun i => c₁ i = c₂ i).image fun i => (i, c₁ i) := by
    ext ⟨i, y⟩
    simp only [mem_inter, mem_reedSolomonGraph, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨rfl, hc⟩
      exact ⟨i, hc, rfl⟩
    · rintro ⟨j, hEq, h⟩
      cases h
      exact ⟨rfl, hEq⟩
  rw [hinter, card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
  have hdist : hammingDist c₁ c₂ = (univ.filter fun i => ¬ c₁ i = c₂ i).card := by
    rfl
  rw [hdist, ← card_univ]
  exact card_filter_add_card_filter_not _

/-- Two distinct Reed–Solomon codewords of degree bound `k` over injective evaluation points agree
on at most `k - 1` coordinates, so their graphs intersect in at most `k - 1` elements. -/
theorem card_reedSolomonGraph_inter_le_of_mem_reedSolomon [Field F] {pts : ι → F}
    (hpts : Function.Injective pts) {k : ℕ} {c₁ c₂ : ι → F}
    (hc₁ : c₁ ∈ Cslib.Code.reedSolomon pts k) (hc₂ : c₂ ∈ Cslib.Code.reedSolomon pts k)
    (hne : c₁ ≠ c₂) : (reedSolomonGraph c₁ ∩ reedSolomonGraph c₂).card ≤ k - 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨p₁, hp₁, rfl⟩ := Cslib.Code.mem_reedSolomon.mp hc₁
    obtain ⟨p₂, hp₂, rfl⟩ := Cslib.Code.mem_reedSolomon.mp hc₂
    have hp10 : p₁ = 0 := by simpa using hp₁
    have hp20 : p₂ = 0 := by simpa using hp₂
    exact False.elim (hne (by rw [hp10, hp20]))
  · have hsub : c₁ - c₂ ∈ Cslib.Code.reedSolomon pts k :=
      (Cslib.Code.reedSolomon pts k).sub_mem hc₁ hc₂
    have hnorm := Cslib.Code.le_hammingNorm_of_mem_reedSolomon hpts hsub (sub_ne_zero.mpr hne)
    have hdist : hammingDist c₁ c₂ = hammingNorm (c₁ - c₂) := by
      rw [hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_eq_sub]
    have hsum := card_reedSolomonGraph_inter_add_hammingDist c₁ c₂
    omega

/-- **Kautz–Singleton construction.** For any finite subcode `Γ` of `Cslib.Code.reedSolomon pts k`
on injective evaluation points `pts`, the codeword graph family is `r`-cover-free whenever
`r * (k - 1) < Fintype.card ι`. -/
theorem isCoverFree_reedSolomonGraphFamily [Field F] {pts : ι → F}
    (hpts : Function.Injective pts) {k r : ℕ} {Γ : Finset (ι → F)}
    (hΓ : ∀ c ∈ Γ, c ∈ Cslib.Code.reedSolomon pts k) (hr : r * (k - 1) < Fintype.card ι) :
    IsCoverFree r (reedSolomonGraphFamily Γ) := by
  refine isCoverFree_of_card_inter_le (w := Fintype.card ι) (t := k - 1) ?_ ?_ hr
  · intro B hB
    obtain ⟨c, -, rfl⟩ := mem_image.mp hB
    exact (card_reedSolomonGraph c).ge
  · intro A hA B hB hne
    obtain ⟨c₁, hc₁, rfl⟩ := mem_image.mp hA
    obtain ⟨c₂, hc₂, rfl⟩ := mem_image.mp hB
    exact card_reedSolomonGraph_inter_le_of_mem_reedSolomon hpts (hΓ c₁ hc₁) (hΓ c₂ hc₂)
      fun hEq => hne (congrArg reedSolomonGraph hEq)

end ReedSolomon

end Cslib.Crypto.Primitives.CoverFreeFamily
