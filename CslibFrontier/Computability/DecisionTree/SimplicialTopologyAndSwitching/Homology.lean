/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Support.Equiv
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplicial complexes, Whitehead collapses, and reduced homology

Finite abstract simplicial complexes (`Cslib.Combinatorics.AbstractSimplicialComplex`), their
monotone outside-complex Boolean indicators, Whitehead collapsibility, augmented simplicial
boundary matrices and reduced Betti numbers over arbitrary fields, and the elementary `p`-group
orbit-counting congruence on the reduced Euler characteristic.

## Main definitions

* `Cslib.Combinatorics.AbstractSimplicialComplex`: finite abstract simplicial complexes on a vertex
  type `ι`.
* `Cslib.Combinatorics.AbstractSimplicialComplex.outsideIndicator`: the monotone Boolean function
  indicating subsets outside the complex.
* `Cslib.Combinatorics.AbstractSimplicialComplex.reducedEulerChar`: reduced Euler characteristic
  `∑ σ ∈ Δ.faces, (-1 : ℤ) ^ σ.card`, using the negated sign convention
  `1 - χ(Δ) = -χ̃_std(Δ) = -∑_{k ≥ -1} (-1)^k β̃_k(Δ)` (equivalently `-∑_{k ≥ 0} (-1)^k β̃_k(Δ)`
  when `(Δ.kFaces 1).Nonempty`; `reducedEulerChar ≡ 1 (mod p)` corresponds to
  `χ̃_std(Δ) ≡ -1 (mod p)`).
* `Cslib.Combinatorics.AbstractSimplicialComplex.kFaces`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.linkInduced`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.map`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.singleVertex`: `k`-element faces, induced
  link-deletion subcomplexes, injective pushforwards, and single-vertex complexes `{∅, {v₀}}`.
* `Cslib.Combinatorics.AbstractSimplicialComplex.IsFreeFacePair`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.WhiteheadCollapsible`: elementary free-face
  collapses and inductive Whitehead collapsibility to a single vertex.
* `Cslib.Combinatorics.AbstractSimplicialComplex.boundarySign`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.boundaryMatrix`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.reducedBetti`: oriented incidence signs, augmented
  simplicial boundary matrices over a field `K`, and reduced Betti numbers defined via
  `Matrix.rank`.

## Main results

* `Cslib.Combinatorics.AbstractSimplicialComplex.fourierCoeff_univ_outsideIndicator`: the top
  Fourier coefficient of `Δ.outsideIndicator` is proportional to `Δ.reducedEulerChar`.
* `Cslib.Combinatorics.AbstractSimplicialComplex.boundaryMatrix_mul_succ_eq_zero`: augmented
  chain-complex nilpotence `∂_k * ∂_{k+1} = 0`.
* `Cslib.Combinatorics.AbstractSimplicialComplex.reducedBetti_eq_of_isFreeFacePair`: every
  elementary Whitehead collapse preserves all reduced Betti numbers over every field `K`.
* `Cslib.Combinatorics.AbstractSimplicialComplex.WhiteheadCollapsible.reducedEulerChar_eq_zero`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.WhiteheadCollapsible.reducedBetti_eq_zero`:
  Whitehead collapsibility annihilates reduced Euler characteristic and all reduced Betti numbers
  over every field `K`.
* `Cslib.Combinatorics.AbstractSimplicialComplex.reducedBetti_map`: strictly monotone embeddings
  preserve reduced Betti numbers over every field `K`.
* `Cslib.Combinatorics.AbstractSimplicialComplex.reducedEulerChar_sub_one_dvd_of_pGroup_transitive`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.not_whiteheadCollapsible_of_pGroup_transitive`:
  elementary `p`-group orbit-counting congruence `reducedEulerChar Δ ≡ 1 (mod p)` and
  non-collapsibility under transitive `p`-group symmetry.

## Implementation notes

* `IsFreeFacePair` is a `Prop`-valued `structure` with named fields rather than a multi-conjunct
  definition so collapse proofs read directly through field projections.
* `boundaryMatrix K k` indexes rows by `Δ.kFaces k` and columns by `Δ.kFaces (k + 1)`, so `k = 0`
  is the augmentation map sending each vertex `{v}` to `∅`, and `reducedBetti K k` computes the
  `(k + 1)`-face homology rank via `Matrix.rank` without constructing quotient modules.
* Normal-form `@[simp]` lemmas `mem_kFaces`, `mem_linkInduced_faces`, and `mem_map_faces` normalize
  membership in derived complexes across all submodules.

## References

* [R. L. Rivest, J. Vuillemin, *On recognizing graph properties from adjacency
  matrices*][RivestVuillemin1976]
-/

@[expose] public section

namespace Cslib.Combinatorics

open Finset

/-- Finite abstract simplicial complex on vertex type `ι`: a downward-closed finite collection of
faces containing the empty face. -/
@[ext]
structure AbstractSimplicialComplex (ι : Type*) [DecidableEq ι] where
  /-- Downward-closed nonempty collection of finite faces. -/
  faces : Finset (Finset ι)
  /-- The empty face belongs to the complex. -/
  empty_mem : ∅ ∈ faces
  /-- Subset closure of faces. -/
  down_closed : ∀ {σ τ : Finset ι}, τ ∈ faces → σ ⊆ τ → σ ∈ faces

namespace AbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι]

/-! ### Basic operations and Fourier relation -/

/-- Monotone outside-complex indicator `(ι → Bool) → Bool`: `true` iff `BitString.supportEquiv x`
is not a face of `Δ`. -/
def outsideIndicator [Fintype ι] (Δ : AbstractSimplicialComplex ι) (x : ι → Bool) : Bool :=
  decide (BitString.supportEquiv x ∉ Δ.faces)

/-- Reduced Euler characteristic `∑ σ ∈ Δ.faces, (-1 : ℤ) ^ σ.card`.

Uses the negated sign convention `1 - χ(Δ) = -χ̃_std(Δ) = -∑_{k ≥ -1} (-1)^k β̃_k(Δ)` (equivalently
`-∑_{k ≥ 0} (-1)^k β̃_k(Δ)` when `(Δ.kFaces 1).Nonempty`; on the empty complex `{∅}` we have
`reducedEulerChar = 1` while `reducedBetti K k = 0` for all `k : ℕ`). The empty face contributes
`+1` and each vertex contributes `-1`, so `Δ.reducedEulerChar ≡ 1 (mod p)` corresponds to
`χ̃_std(Δ) ≡ -1 (mod p)` in the standard convention. -/
def reducedEulerChar (Δ : AbstractSimplicialComplex ι) : ℤ :=
  ∑ σ ∈ Δ.faces, (-1 : ℤ) ^ σ.card

/-- Faces of `Δ` of exact cardinality `m`. -/
def kFaces (Δ : AbstractSimplicialComplex ι) (m : ℕ) : Finset (Finset ι) :=
  Δ.faces.filter fun σ => σ.card = m

/-- Membership characterization for `kFaces`. -/
@[simp] theorem mem_kFaces {Δ : AbstractSimplicialComplex ι} {m : ℕ} {σ : Finset ι} :
    σ ∈ Δ.kFaces m ↔ σ ∈ Δ.faces ∧ σ.card = m := by
  simp [kFaces]

/-- Induced link-deletion subcomplex on vertex subset `W` given a fixed positive face `T`.

Represents the induced topological link `{A ⊆ W \ T | T ∪ A ∈ Δ.faces}` whenever `Disjoint T W`;
if `v ∈ T ∩ W`, then `⟨v, _⟩` acts as a cone apex rather than being excluded. -/
def linkInduced (Δ : AbstractSimplicialComplex ι) (T W : Finset ι)
    (hT : T ∈ Δ.faces) : AbstractSimplicialComplex {i : ι // i ∈ W} where
  faces := Finset.univ.powerset.filter fun A =>
    T ∪ A.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ Δ.faces
  empty_mem := by simp [hT]
  down_closed := fun hτ hστ => by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hτ ⊢
    exact Δ.down_closed hτ (Finset.union_subset_union_right (Finset.map_subset_map.mpr hστ))

/-- Membership characterization for faces of `linkInduced`. -/
@[simp] theorem mem_linkInduced_faces {Δ : AbstractSimplicialComplex ι} {T W : Finset ι}
    {hT : T ∈ Δ.faces} {A : Finset {i : ι // i ∈ W}} :
    A ∈ (Δ.linkInduced T W hT).faces ↔
      T ∪ A.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ Δ.faces := by
  simp only [linkInduced, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]

/-- Pushforward of a simplicial complex along an injective map `f : ι' ↪ ι`. -/
def map {ι' : Type*} [DecidableEq ι'] (f : ι' ↪ ι)
    (Δ : AbstractSimplicialComplex ι') : AbstractSimplicialComplex ι where
  faces := Δ.faces.map ⟨Finset.map f, Finset.map_injective f⟩
  empty_mem := Finset.mem_map.2 ⟨∅, Δ.empty_mem, Finset.map_empty f⟩
  down_closed := by
    intro σ τ hτ hστ
    obtain ⟨τ', hτ', rfl⟩ := Finset.mem_map.1 hτ
    refine Finset.mem_map.2 ⟨τ'.filter (fun u => f u ∈ σ),
      Δ.down_closed hτ' (Finset.filter_subset _ _), ?_⟩
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨u, ⟨_, hfu⟩, rfl⟩
      exact hfu
    · intro hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 (hστ hx)
      exact ⟨u, ⟨hu, hx⟩, rfl⟩

/-- Membership characterization for faces of `map`. -/
@[simp] theorem mem_map_faces {ι' : Type*} [DecidableEq ι'] {f : ι' ↪ ι}
    {Δ : AbstractSimplicialComplex ι'} {σ : Finset ι} :
    σ ∈ (Δ.map f).faces ↔ ∃ τ ∈ Δ.faces, τ.map f = σ := by
  simp [map]

/-- Single-vertex simplicial complex `{∅, {v₀}}` on `ι`. -/
def singleVertex (v₀ : ι) : AbstractSimplicialComplex ι where
  faces := {∅, {v₀}}
  empty_mem := Finset.mem_insert_self ∅ {{v₀}}
  down_closed := fun {σ τ} hτ hστ => by
    rcases Finset.mem_insert.1 hτ with rfl | hτ'
    · rw [Finset.subset_empty.1 hστ]
      exact Finset.mem_insert_self ∅ _
    · rw [Finset.mem_singleton.1 hτ'] at hστ
      rcases Finset.subset_singleton_iff.1 hστ with rfl | rfl
      · exact Finset.mem_insert_self ∅ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- Elementary Whitehead free-face pair `(σ, τ)`: `σ` is nonempty, `σ ⊂ τ`, `|τ \ σ| = 1`, and `τ`
is the unique proper coface of `σ` in `Δ`. -/
structure IsFreeFacePair (Δ : AbstractSimplicialComplex ι) (σ τ : Finset ι) : Prop where
  /-- The free face `σ` belongs to `Δ`. -/
  mem_left : σ ∈ Δ.faces
  /-- The unique proper coface `τ` belongs to `Δ`. -/
  mem_right : τ ∈ Δ.faces
  /-- The free face `σ` is nonempty. -/
  nonempty : σ.Nonempty
  /-- `σ` is a proper subset of `τ`. -/
  ssubset : σ ⊂ τ
  /-- `τ` adds exactly one vertex to `σ`. -/
  card_sdiff : (τ \ σ).card = 1
  /-- `τ` is the unique proper coface of `σ` in `Δ`. -/
  unique_coface : ∀ η ∈ Δ.faces, σ ⊂ η → η = τ

private theorem IsFreeFacePair.card_right {Δ : AbstractSimplicialComplex ι} {σ τ : Finset ι}
    (hpair : Δ.IsFreeFacePair σ τ) : τ.card = σ.card + 1 := by
  have := Finset.card_sdiff_add_card_eq_card hpair.ssubset.subset
  have := hpair.card_sdiff
  omega

/-- Inductive Whitehead collapsibility of a simplicial complex to a single vertex `{∅, {v₀}}`. -/
inductive WhiteheadCollapsible : AbstractSimplicialComplex ι → Prop
  | vertex (v₀ : ι) : WhiteheadCollapsible (singleVertex v₀)
  | collapse {Δ Δ' : AbstractSimplicialComplex ι} {σ τ : Finset ι}
      (hpair : Δ.IsFreeFacePair σ τ)
      (hfaces : Δ'.faces = (Δ.faces.erase τ).erase σ)
      (hrec : WhiteheadCollapsible Δ') : WhiteheadCollapsible Δ

private theorem chi_univ_eq_neg_one_pow_card_support [Fintype ι] (x : ι → Bool) :
    BitString.chi ℝ Finset.univ x = (-1 : ℝ) ^ (BitString.supportEquiv x).card := by
  rw [BitString.chi]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset ι))
    (p := fun i => x i = true) (f := fun i => (-1 : ℝ) ^ (x i).toNat)
  rw [← hsplit]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i => x i = true), (-1 : ℝ) ^ (x i).toNat =
      (-1 : ℝ) ^ (BitString.supportEquiv x).card := by
    rw [BitString.supportEquiv_apply]
    calc ∏ i ∈ Finset.univ.filter (fun i => x i = true), (-1 : ℝ) ^ (x i).toNat
        = ∏ _i ∈ Finset.univ.filter (fun i => x i = true), (-1 : ℝ) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.1 hi).2]
          norm_num
      _ = (-1 : ℝ) ^ (Finset.univ.filter (fun i => x i = true)).card := Finset.prod_const _
  have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ x i = true), (-1 : ℝ) ^ (x i).toNat = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    rw [Bool.eq_false_iff.2 (Finset.mem_filter.1 hi).2]
    norm_num
  rw [h1, h2, mul_one]

/-- The top Fourier coefficient of `Δ.outsideIndicator` (read as signs) is proportional to the
reduced Euler characteristic `Δ.reducedEulerChar`. -/
theorem fourierCoeff_univ_outsideIndicator [Fintype ι] [Nonempty ι]
    (Δ : AbstractSimplicialComplex ι) :
    BitString.fourierCoeff (fun x => BitString.signVal (Δ.outsideIndicator x)) Finset.univ =
      (2 * Δ.reducedEulerChar : ℝ) / (2 : ℝ) ^ Fintype.card ι := by
  rw [BitString.fourierCoeff_eq_sum]
  -- Top character sums to zero over the cube.
  have hchi0 : ∑ x : ι → Bool, BitString.chi ℝ Finset.univ x = 0 := by
    have hne : (Finset.univ : Finset ι) ≠ ∅ := Finset.univ_nonempty.ne_empty
    have h0 := BitString.expect_chi_mul_chi (ι := ι) (S := Finset.univ) (T := ∅)
    simp only [hne, ↓reduceIte, BitString.chi_empty, mul_one] at h0
    rw [Finset.expect_univ, Fintype.card_fun, Fintype.card_bool] at h0
    have hpos : ((2 ^ Fintype.card ι : ℕ) : ℝ) ≠ 0 := by positivity
    rw [NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast] at h0
    exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hpos)
  -- Rewrite the signed indicator as `2 * 1_{x ∈ Δ} - 1`.
  have hterm (x : ι → Bool) :
      BitString.signVal (Δ.outsideIndicator x) * BitString.chi ℝ Finset.univ x =
        (if BitString.supportEquiv x ∈ Δ.faces then
            (2 : ℝ) * BitString.chi ℝ Finset.univ x else 0) -
          BitString.chi ℝ Finset.univ x := by
    unfold outsideIndicator
    by_cases hx : BitString.supportEquiv x ∈ Δ.faces
    · simp only [hx, not_true_eq_false, decide_false, BitString.signVal_false, one_mul, ↓reduceIte]
      ring
    · simp [hx, -BitString.supportEquiv_apply]
  -- Evaluate the sum via the bijection `BitString.supportEquiv`.
  have hsum : ∑ x : ι → Bool,
      BitString.signVal (Δ.outsideIndicator x) * BitString.chi ℝ Finset.univ x =
      (2 * Δ.reducedEulerChar : ℝ) := by
    calc ∑ x : ι → Bool,
          BitString.signVal (Δ.outsideIndicator x) * BitString.chi ℝ Finset.univ x
        = ∑ x : ι → Bool,
            ((if BitString.supportEquiv x ∈ Δ.faces then
                (2 : ℝ) * BitString.chi ℝ Finset.univ x else 0) -
              BitString.chi ℝ Finset.univ x) :=
          Finset.sum_congr rfl fun x _ => hterm x
      _ = (∑ x : ι → Bool,
            if BitString.supportEquiv x ∈ Δ.faces then
              (2 : ℝ) * BitString.chi ℝ Finset.univ x else 0) -
          ∑ x : ι → Bool, BitString.chi ℝ Finset.univ x := Finset.sum_sub_distrib _ _
      _ = ∑ x ∈ Finset.univ.filter (fun x => BitString.supportEquiv x ∈ Δ.faces),
            (2 : ℝ) * BitString.chi ℝ Finset.univ x := by
          rw [hchi0, sub_zero, Finset.sum_filter]
      _ = 2 * ∑ x ∈ Finset.univ.filter (fun x => BitString.supportEquiv x ∈ Δ.faces),
            (-1 : ℝ) ^ (BitString.supportEquiv x).card := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun x _ => chi_univ_eq_neg_one_pow_card_support x
      _ = 2 * ∑ σ ∈ Δ.faces, (-1 : ℝ) ^ σ.card := by
          congr 1
          refine Finset.sum_nbij' (fun x => BitString.supportEquiv x) BitString.supportEquiv.symm
            (fun _ hx => (Finset.mem_filter.1 hx).2)
            (fun σ hσ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
              rwa [BitString.supportEquiv.apply_symm_apply]⟩)
            (fun x _ => BitString.supportEquiv.symm_apply_apply x)
            (fun σ _ => BitString.supportEquiv.apply_symm_apply σ)
            (fun _ _ => rfl)
      _ = (2 * Δ.reducedEulerChar : ℝ) := by
          unfold reducedEulerChar
          push_cast
          rfl
  rw [hsum]

/-- Vanishing reduced Euler characteristic implies vanishing top Fourier coefficient. -/
theorem fourierCoeff_univ_outsideIndicator_eq_zero_of_reducedEulerChar_eq_zero
    [Fintype ι] [Nonempty ι] {Δ : AbstractSimplicialComplex ι} (h : Δ.reducedEulerChar = 0) :
    BitString.fourierCoeff (fun x => BitString.signVal (Δ.outsideIndicator x)) Finset.univ = 0 := by
  rw [fourierCoeff_univ_outsideIndicator, h]
  norm_num

/-! ### Augmented simplicial boundary matrices and reduced Betti numbers -/

/-- Oriented incidence coefficient of codimension-1 face `τ` in `σ` over a ring `K`. -/
def boundarySign (K : Type*) [Ring K] [LinearOrder ι] (τ σ : Finset ι) : K :=
  if τ ⊆ σ ∧ (σ \ τ).card = 1 then
    ∑ v ∈ σ \ τ, (-1 : K) ^ (σ.filter fun u => u < v).card
  else 0

/-- Augmented `k`-th boundary matrix over a field `K` (`k = 0` maps `{v}` to `∅`). -/
def boundaryMatrix (K : Type*) [Field K] [LinearOrder ι]
    (Δ : AbstractSimplicialComplex ι) (k : ℕ) :
    Matrix (Δ.kFaces k) (Δ.kFaces (k + 1)) K :=
  Matrix.of fun τ σ => boundarySign K τ.val σ.val

/-- Reduced `k`-th Betti number over a field `K` defined via `Matrix.rank`. -/
noncomputable def reducedBetti (K : Type*) [Field K] [LinearOrder ι]
    (Δ : AbstractSimplicialComplex ι) (k : ℕ) : ℕ :=
  (Δ.kFaces (k + 1)).card -
    (Δ.boundaryMatrix K k).rank - (Δ.boundaryMatrix K (k + 1)).rank

private theorem exists_eq_insert_of_sdiff_card_one {τ σ : Finset ι}
    (hsub : τ ⊆ σ) (hcard : (σ \ τ).card = 1) :
    ∃ v, v ∈ σ ∧ v ∉ τ ∧ σ = insert v τ := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hcard
  have hvmem : v ∈ σ \ τ := hv ▸ Finset.mem_singleton_self v
  refine ⟨v, (Finset.mem_sdiff.1 hvmem).1, (Finset.mem_sdiff.1 hvmem).2, ?_⟩
  ext u
  simp only [Finset.mem_insert]
  constructor
  · intro hu
    by_cases hut : u ∈ τ
    · exact Or.inr hut
    · have : u ∈ σ \ τ := Finset.mem_sdiff.2 ⟨hu, hut⟩
      rw [hv, Finset.mem_singleton] at this
      exact Or.inl this
  · rintro (rfl | hu)
    · exact (Finset.mem_sdiff.1 hvmem).1
    · exact hsub hu

/-- Incidence sign when `σ = insert v τ` with `v ∉ τ`. -/
theorem boundarySign_insert {K : Type*} [Ring K] [LinearOrder ι]
    {τ : Finset ι} {v : ι} (hv : v ∉ τ) :
    boundarySign K τ (insert v τ) = (-1 : K) ^ (τ.filter fun u => u < v).card := by
  have hsdiff : insert v τ \ τ = {v} := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun h => ⟨Or.inl h, h ▸ hv⟩⟩
  unfold boundarySign
  have hcond : τ ⊆ insert v τ ∧ (insert v τ \ τ).card = 1 :=
    ⟨Finset.subset_insert v τ, by rw [hsdiff, Finset.card_singleton]⟩
  rw [ite_eq_left_iff.2 (fun hn => absurd hcond hn), hsdiff, Finset.sum_singleton]
  have hfilt : (insert v τ).filter (fun u => u < v) = τ.filter (fun u => u < v) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h1, hlt⟩ => ⟨h1.resolve_left (ne_of_lt hlt), hlt⟩,
      fun ⟨hu, hlt⟩ => ⟨Or.inr hu, hlt⟩⟩
  rw [hfilt]

private theorem boundarySign_of_eq_insert {K : Type*} [Ring K] [LinearOrder ι]
    {τ σ : Finset ι} {v : ι} (hσ : σ = insert v τ) (hv : v ∉ τ) :
    boundarySign K τ σ = (-1 : K) ^ (τ.filter fun u => u < v).card :=
  hσ ▸ boundarySign_insert hv

/-- The incidence sign vanishes whenever `τ` is not a subset of `σ`. -/
theorem boundarySign_eq_zero_of_not_subset {K : Type*} [Ring K] [LinearOrder ι]
    {τ σ : Finset ι} (h : ¬ τ ⊆ σ) : boundarySign K τ σ = 0 := by
  simp [boundarySign, h]

/-- Codimension-1 incidence signs are nonzero over any field `K`. -/
theorem boundarySign_ne_zero_of_sdiff_card_one {K : Type*} [Field K] [LinearOrder ι]
    {τ σ : Finset ι} (hsub : τ ⊆ σ) (hcard : (σ \ τ).card = 1) :
    boundarySign K τ σ ≠ 0 := by
  obtain ⟨v, _, hvn, rfl⟩ := exists_eq_insert_of_sdiff_card_one hsub hcard
  rw [boundarySign_insert hvn]
  exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)

private theorem map_sdiff_map {ι' : Type*} [DecidableEq ι'] (f : ι' ↪ ι) (σ τ : Finset ι') :
    σ.map f \ τ.map f = (σ \ τ).map f := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_map]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
    exact ⟨u, ⟨hu, fun hut => hnot ⟨u, hut, rfl⟩⟩, rfl⟩
  · rintro ⟨u, ⟨hu, hnut⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, fun ⟨v, hv, hfv⟩ => hnut (f.injective hfv ▸ hv)⟩

/-- Augmented chain-complex nilpotence: `∂_k * ∂_{k+1} = 0` for all `k : ℕ`. -/
theorem boundaryMatrix_mul_succ_eq_zero (K : Type*) [Field K] [LinearOrder ι]
    (Δ : AbstractSimplicialComplex ι) (k : ℕ) :
    Δ.boundaryMatrix K k * Δ.boundaryMatrix K (k + 1) = 0 := by
  ext ρ σ
  simp only [Matrix.mul_apply, Matrix.zero_apply, boundaryMatrix, Matrix.of_apply]
  obtain ⟨hρmem, hρcard⟩ := mem_kFaces.1 ρ.property
  obtain ⟨hσmem, hσcard⟩ := mem_kFaces.1 σ.property
  by_cases hsub : ρ.val ⊆ σ.val
  · -- Extract the two ordered vertices `x < y` in `σ \ ρ` and the two intermediate `(k + 1)`-faces.
    have hdiffcard : (σ.val \ ρ.val).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, hσcard, hρcard]
      omega
    obtain ⟨a, b, hab, hdiff⟩ := Finset.card_eq_two.1 hdiffcard
    obtain ⟨x, y, hxy, hdiffxy⟩ : ∃ x y : ι, x < y ∧ σ.val \ ρ.val = {x, y} := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, hlt, hdiff⟩
      · exact ⟨b, a, hgt, hdiff.trans (Finset.pair_comm a b)⟩
    have hxmem : x ∈ σ.val \ ρ.val := hdiffxy ▸ Finset.mem_insert_self x {y}
    have hymem : y ∈ σ.val \ ρ.val :=
      hdiffxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    obtain ⟨hxσ, hxρ⟩ := Finset.mem_sdiff.1 hxmem
    obtain ⟨hyσ, hyρ⟩ := Finset.mem_sdiff.1 hymem
    let τ₁ : Finset ι := insert x ρ.val
    let τ₂ : Finset ι := insert y ρ.val
    have hτ₁_mem : τ₁ ∈ Δ.kFaces (k + 1) := mem_kFaces.2
      ⟨Δ.down_closed hσmem (Finset.insert_subset hxσ hsub), by
        rw [Finset.card_insert_of_notMem hxρ, hρcard]⟩
    have hτ₂_mem : τ₂ ∈ Δ.kFaces (k + 1) := mem_kFaces.2
      ⟨Δ.down_closed hσmem (Finset.insert_subset hyσ hsub), by
        rw [Finset.card_insert_of_notMem hyρ, hρcard]⟩
    let t₁ : Δ.kFaces (k + 1) := ⟨τ₁, hτ₁_mem⟩
    let t₂ : Δ.kFaces (k + 1) := ⟨τ₂, hτ₂_mem⟩
    have ht12 : t₁ ≠ t₂ := fun heq => by
      have hval : τ₁ = τ₂ := congrArg Subtype.val heq
      have hx2 : x ∈ τ₂ := hval ▸ Finset.mem_insert_self x ρ.val
      rcases Finset.mem_insert.1 hx2 with hxeq | hx'
      · exact ne_of_lt hxy hxeq
      · exact hxρ hx'
    have hσ_eq1 : σ.val = insert y τ₁ := by
      ext u
      simp only [τ₁, Finset.mem_insert]
      constructor
      · intro hu
        by_cases huρ : u ∈ ρ.val
        · exact Or.inr (Or.inr huρ)
        · have hud : u ∈ σ.val \ ρ.val := Finset.mem_sdiff.2 ⟨hu, huρ⟩
          rw [hdiffxy, Finset.mem_insert, Finset.mem_singleton] at hud
          rcases hud with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
      · rintro (rfl | rfl | hu)
        · exact hyσ
        · exact hxσ
        · exact hsub hu
    have hσ_eq2 : σ.val = insert x τ₂ := hσ_eq1.trans (Finset.insert_comm y x ρ.val)
    -- Every intermediate face other than `t₁` and `t₂` contributes `0`.
    have hzero_other : ∀ t : Δ.kFaces (k + 1), t ∉ ({t₁, t₂} : Finset (Δ.kFaces (k + 1))) →
        boundarySign K ρ.val t.val * boundarySign K t.val σ.val = 0 := by
      intro t ht
      by_cases h1 : ρ.val ⊆ t.val
      · by_cases h2 : t.val ⊆ σ.val
        · have htdiff : (t.val \ ρ.val).card = 1 := by
            rw [Finset.card_sdiff_of_subset h1, (mem_kFaces.1 t.property).2, hρcard]
            omega
          obtain ⟨z, hzt, hzρ, ht_eq⟩ := exists_eq_insert_of_sdiff_card_one h1 htdiff
          have hzdiff : z ∈ σ.val \ ρ.val := Finset.mem_sdiff.2 ⟨h2 hzt, hzρ⟩
          rw [hdiffxy, Finset.mem_insert, Finset.mem_singleton] at hzdiff
          rcases hzdiff with rfl | rfl
          · have hteq : t = t₁ := Subtype.ext ht_eq
            exact absurd (hteq.symm ▸ Finset.mem_insert_self t₁ {t₂}) ht
          · have hteq : t = t₂ := Subtype.ext ht_eq
            exact absurd (hteq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t₂)) ht
        · rw [boundarySign_eq_zero_of_not_subset h2, mul_zero]
      · rw [boundarySign_eq_zero_of_not_subset h1, zero_mul]
    -- Collapse the sum to `{t₁, t₂}` and cancel the two opposite sign products.
    rw [← Finset.sum_subset (Finset.subset_univ ({t₁, t₂} : Finset (Δ.kFaces (k + 1))))
      (fun t _ ht => hzero_other t ht), Finset.sum_pair ht12]
    have hyτ₁ : y ∉ τ₁ := by simp [τ₁, ne_of_gt hxy, hyρ]
    have hxτ₂ : x ∉ τ₂ := by simp [τ₂, ne_of_lt hxy, hxρ]
    have hfilt1 : (τ₁.filter fun u => u < y) = insert x (ρ.val.filter fun u => u < y) := by
      ext u
      simp only [τ₁, Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, hlt⟩ => h1.elim (fun h => Or.inl h) (fun hu => Or.inr ⟨hu, hlt⟩),
        fun h => h.elim (fun h => ⟨Or.inl h, h ▸ hxy⟩) (fun ⟨hu, hlt⟩ => ⟨Or.inr hu, hlt⟩)⟩
    have hfilt2 : (τ₂.filter fun u => u < x) = ρ.val.filter fun u => u < x := by
      ext u
      simp only [τ₂, Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h1, hlt⟩ =>
          ⟨h1.resolve_left (fun h => lt_irrefl x (lt_trans hxy (h ▸ hlt))), hlt⟩,
        fun ⟨hu, hlt⟩ => ⟨Or.inr hu, hlt⟩⟩
    have hxnotfilt : x ∉ ρ.val.filter (fun u => u < y) := fun h => hxρ (Finset.mem_filter.1 h).1
    calc boundarySign K ρ.val τ₁ * boundarySign K τ₁ σ.val +
          boundarySign K ρ.val τ₂ * boundarySign K τ₂ σ.val
        = (-1 : K) ^ (ρ.val.filter fun u => u < x).card *
            (-1 : K) ^ (τ₁.filter fun u => u < y).card +
          (-1 : K) ^ (ρ.val.filter fun u => u < y).card *
            (-1 : K) ^ (τ₂.filter fun u => u < x).card := by
            rw [boundarySign_insert hxρ, boundarySign_insert hyρ,
              boundarySign_of_eq_insert hσ_eq1 hyτ₁, boundarySign_of_eq_insert hσ_eq2 hxτ₂]
      _ = (-1 : K) ^ (ρ.val.filter fun u => u < x).card *
            (-1 : K) ^ ((ρ.val.filter fun u => u < y).card + 1) +
          (-1 : K) ^ (ρ.val.filter fun u => u < y).card *
            (-1 : K) ^ (ρ.val.filter fun u => u < x).card := by
            rw [hfilt1, hfilt2, Finset.card_insert_of_notMem hxnotfilt]
      _ = 0 := by
          rw [pow_succ]
          ring
  · refine Finset.sum_eq_zero fun t _ => ?_
    by_cases h1 : ρ.val ⊆ t.val
    · have h2 : ¬ t.val ⊆ σ.val := fun h2 => hsub (h1.trans h2)
      rw [boundarySign_eq_zero_of_not_subset h2, mul_zero]
    · rw [boundarySign_eq_zero_of_not_subset h1, zero_mul]

/-- By chain nilpotence, `rank(∂_k) + rank(∂_{k+1}) ≤ |Δ.kFaces (k + 1)|`. -/
theorem rank_boundaryMatrix_add_succ_le (K : Type*) [Field K] [LinearOrder ι]
    (Δ : AbstractSimplicialComplex ι) (k : ℕ) :
    (Δ.boundaryMatrix K k).rank + (Δ.boundaryMatrix K (k + 1)).rank ≤
      (Δ.kFaces (k + 1)).card := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero
    (Δ.boundaryMatrix_mul_succ_eq_zero K k)
  simpa only [Fintype.card_coe] using h

/-! ### Linear algebra for elementary Whitehead collapses -/

private theorem rank_submatrix_erase_zero_row {α β K : Type*}
    [Finite α] [Finite β] [Field K]
    (A : Matrix α β K) (r₀ : α) (hzero : ∀ c : β, A r₀ c = 0) :
    (A.submatrix (Subtype.val : {r : α // r ≠ r₀} → α) id).rank = A.rank := by
  classical
  rw [← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row]
  have hsp : Submodule.span K (Set.range (A.submatrix
      (Subtype.val : {r : α // r ≠ r₀} → α) id).row) =
      Submodule.span K (Set.range A.row) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro v ⟨⟨r, _⟩, rfl⟩
      exact Submodule.subset_span ⟨r, rfl⟩
    · refine Submodule.span_le.2 ?_
      rintro v ⟨r, rfl⟩
      by_cases hr : r = r₀
      · subst hr
        have hrow0 : A.row r = 0 := funext hzero
        rw [hrow0]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩
  rw [hsp]

private theorem rank_submatrix_erase_dep_col {α β K : Type*}
    [Field K]
    (A : Matrix α β K) (c₀ : β)
    (hdep : A.col c₀ ∈ Submodule.span K (Set.range (A.submatrix id
      (Subtype.val : {c : β // c ≠ c₀} → β)).col)) :
    (A.submatrix id (Subtype.val : {c : β // c ≠ c₀} → β)).rank = A.rank := by
  classical
  rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col]
  have hsp : Submodule.span K (Set.range (A.submatrix id
      (Subtype.val : {c : β // c ≠ c₀} → β)).col) =
      Submodule.span K (Set.range A.col) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro v ⟨⟨c, _⟩, rfl⟩
      exact Submodule.subset_span ⟨c, rfl⟩
    · refine Submodule.span_le.2 ?_
      rintro v ⟨c, rfl⟩
      by_cases hc : c = c₀
      · subst hc
        exact hdep
      · exact Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩
  rw [hsp]

private theorem rank_submatrix_erase_pivot_row_col {α β K : Type*}
    [Finite α] [Finite β] [Field K]
    (A : Matrix α β K) (r₀ : α) (c₀ : β)
    (hpivot : A r₀ c₀ ≠ 0) (hrow : ∀ c : β, c ≠ c₀ → A r₀ c = 0) :
    A.rank = (A.submatrix (Subtype.val : {r : α // r ≠ r₀} → α)
      (Subtype.val : {c : β // c ≠ c₀} → β)).rank + 1 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let A' : Matrix {r : α // r ≠ r₀} {c : β // c ≠ c₀} K :=
    A.submatrix Subtype.val Subtype.val
  let V : Submodule K (β → K) := Submodule.span K (Set.range A.row)
  let V' : Submodule K ({c : β // c ≠ c₀} → K) := Submodule.span K (Set.range A'.row)
  let π : (β → K) →ₗ[K] ({c : β // c ≠ c₀} → K) :=
    { toFun := fun v c => v c.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let φ : V →ₗ[K] ({c : β // c ≠ c₀} → K) := π.domRestrict V
  -- Row `r₀` is a nonzero scalar multiple of `e_{c₀}`, so `e_{c₀} ∈ V`.
  have hsingle_mem : Pi.single c₀ (1 : K) ∈ V := by
    have hrow_eq : A.row r₀ = A r₀ c₀ • Pi.single c₀ (1 : K) := by
      ext c
      by_cases hc : c = c₀
      · subst hc
        simp
      · simp [Pi.single_eq_of_ne hc, hrow c hc]
    have hr₀ : A.row r₀ ∈ V := Submodule.subset_span ⟨r₀, rfl⟩
    rw [hrow_eq] at hr₀
    have hsmul := V.smul_mem (A r₀ c₀)⁻¹ hr₀
    rwa [smul_smul, inv_mul_cancel₀ hpivot, one_smul] at hsmul
  -- Projecting away coordinate `c₀` maps `V` onto the row space `V'` of `A'`.
  have hrange : LinearMap.range φ = V' := by
    apply le_antisymm
    · rintro w ⟨⟨v, hv⟩, rfl⟩
      change π v ∈ V'
      rw [← Submodule.mem_comap]
      refine (Submodule.span_le.2 ?_) hv
      rintro u ⟨r, rfl⟩
      change π (A.row r) ∈ V'
      by_cases hr : r = r₀
      · subst hr
        have hπ0 : π (A.row r) = 0 := funext fun ⟨c, hc⟩ => hrow c hc
        rw [hπ0]
        exact Submodule.zero_mem V'
      · exact Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩
    · refine Submodule.span_le.2 ?_
      rintro w ⟨⟨r, _⟩, rfl⟩
      exact ⟨⟨A.row r, Submodule.subset_span ⟨r, rfl⟩⟩, rfl⟩
  -- The kernel of `φ` is the 1-dimensional span of `e_{c₀}`.
  have hker_eq : LinearMap.ker φ =
      Submodule.span K ({⟨Pi.single c₀ (1 : K), hsingle_mem⟩} : Set V) := by
    apply le_antisymm
    · intro ⟨v, hv⟩ hker
      rw [LinearMap.mem_ker] at hker
      have hv_eq : v = v c₀ • Pi.single c₀ (1 : K) := by
        ext c
        by_cases hc : c = c₀
        · subst hc
          simp
        · simp only [Pi.smul_apply, Pi.single_eq_of_ne hc, smul_eq_mul, mul_zero]
          exact congrFun hker ⟨c, hc⟩
      have hsub : (⟨v, hv⟩ : V) = v c₀ • ⟨Pi.single c₀ (1 : K), hsingle_mem⟩ :=
        Subtype.ext hv_eq
      rw [hsub]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · refine Submodule.span_le.2 ?_
      rintro ⟨v, hv⟩ hmem
      rw [Set.mem_singleton_iff] at hmem
      change φ ⟨v, hv⟩ = 0
      rw [hmem]
      ext ⟨c, hc⟩
      exact Pi.single_eq_of_ne (M := fun _ => K) hc 1
  have hker_rank : Module.finrank K (LinearMap.ker φ) = 1 := by
    rw [hker_eq]
    have hne : (⟨Pi.single c₀ (1 : K), hsingle_mem⟩ : V) ≠ 0 := fun h0 => by
      have := congrFun (congrArg Subtype.val h0) c₀
      simp at this
    exact finrank_span_singleton hne
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, Matrix.finrank_span_range_row A', hker_rank, Matrix.finrank_span_range_row A] at hrn
  exact hrn.symm

private theorem rank_boundaryMatrix_congr {K : Type*} [Field K] [LinearOrder ι]
    {Δ₁ Δ₂ : AbstractSimplicialComplex ι} {k : ℕ}
    (hr : Δ₁.kFaces k = Δ₂.kFaces k) (hc : Δ₁.kFaces (k + 1) = Δ₂.kFaces (k + 1)) :
    (Δ₁.boundaryMatrix K k).rank = (Δ₂.boundaryMatrix K k).rank := by
  let er : Δ₁.kFaces k ≃ Δ₂.kFaces k := Equiv.subtypeEquivRight fun _ => by rw [hr]
  let ec : Δ₁.kFaces (k + 1) ≃ Δ₂.kFaces (k + 1) := Equiv.subtypeEquivRight fun _ => by rw [hc]
  have heq : (Δ₂.boundaryMatrix K k).submatrix er ec = Δ₁.boundaryMatrix K k :=
    Matrix.ext fun _ _ => rfl
  rw [← heq, Matrix.rank_submatrix]

private def kFacesEraseEquiv {Δ Δ' : AbstractSimplicialComplex ι} {j : ℕ} {a : Finset ι}
    (ha : a ∈ Δ.kFaces j) (heq : Δ'.kFaces j = (Δ.kFaces j).erase a) :
    Δ'.kFaces j ≃ {x : Δ.kFaces j // x ≠ ⟨a, ha⟩} where
  toFun x :=
    have hx : x.val ∈ (Δ.kFaces j).erase a := heq ▸ x.property
    ⟨⟨x.val, Finset.mem_of_mem_erase hx⟩,
      fun h => (Finset.mem_erase.1 hx).1 (congrArg Subtype.val h)⟩
  invFun y :=
    ⟨y.val.val, by
      rw [heq]
      exact Finset.mem_erase.2 ⟨fun h => y.property (Subtype.ext h), y.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem kFaces_erase_pair_eq {Δ Δ' : AbstractSimplicialComplex ι} {σ τ : Finset ι}
    (hfaces : Δ'.faces = (Δ.faces.erase τ).erase σ) (j : ℕ) :
    Δ'.kFaces j = ((Δ.kFaces j).erase τ).erase σ := by
  simp only [kFaces, hfaces, Finset.filter_erase]

private theorem rank_boundaryMatrix_collapse_top (K : Type*) [Field K] [LinearOrder ι]
    {Δ Δ' : AbstractSimplicialComplex ι} {σ τ : Finset ι} {m : ℕ}
    (hpair : Δ.IsFreeFacePair σ τ) (hτk : τ ∈ Δ.kFaces (m + 2))
    (hk2 : Δ'.kFaces (m + 2) = (Δ.kFaces (m + 2)).erase τ)
    (hk3 : Δ'.kFaces (m + 3) = Δ.kFaces (m + 3)) :
    (Δ'.boundaryMatrix K (m + 2)).rank = (Δ.boundaryMatrix K (m + 2)).rank := by
  let τsub : Δ.kFaces (m + 2) := ⟨τ, hτk⟩
  have hrow0 : ∀ c : Δ.kFaces (m + 3), (Δ.boundaryMatrix K (m + 2)) τsub c = 0 := by
    intro c
    simp only [boundaryMatrix, Matrix.of_apply]
    apply boundarySign_eq_zero_of_not_subset
    intro hsub
    obtain ⟨hcmem, hccard⟩ := mem_kFaces.1 c.property
    have hcτ := hpair.unique_coface c.val hcmem
      (Finset.ssubset_of_ssubset_of_subset hpair.ssubset hsub)
    have hτcard := (mem_kFaces.1 hτk).2
    rw [hcτ] at hccard
    omega
  let er := kFacesEraseEquiv hτk hk2
  let ec : Δ'.kFaces (m + 3) ≃ Δ.kFaces (m + 3) := Equiv.subtypeEquivRight fun _ => by rw [hk3]
  have heq : ((Δ.boundaryMatrix K (m + 2)).submatrix
      (Subtype.val : {r : Δ.kFaces (m + 2) // r ≠ τsub} → Δ.kFaces (m + 2)) id).submatrix
      er ec = Δ'.boundaryMatrix K (m + 2) :=
    Matrix.ext fun _ _ => rfl
  rw [← heq, Matrix.rank_submatrix, rank_submatrix_erase_zero_row _ τsub hrow0]

private theorem rank_boundaryMatrix_collapse_mid (K : Type*) [Field K] [LinearOrder ι]
    {Δ Δ' : AbstractSimplicialComplex ι} {σ τ : Finset ι} {m : ℕ}
    (hpair : Δ.IsFreeFacePair σ τ)
    (hσk : σ ∈ Δ.kFaces (m + 1)) (hτk : τ ∈ Δ.kFaces (m + 2))
    (hk1 : Δ'.kFaces (m + 1) = (Δ.kFaces (m + 1)).erase σ)
    (hk2 : Δ'.kFaces (m + 2) = (Δ.kFaces (m + 2)).erase τ) :
    (Δ.boundaryMatrix K (m + 1)).rank = (Δ'.boundaryMatrix K (m + 1)).rank + 1 := by
  let σsub : Δ.kFaces (m + 1) := ⟨σ, hσk⟩
  let τsub : Δ.kFaces (m + 2) := ⟨τ, hτk⟩
  have hpivot : (Δ.boundaryMatrix K (m + 1)) σsub τsub ≠ 0 :=
    boundarySign_ne_zero_of_sdiff_card_one hpair.ssubset.subset hpair.card_sdiff
  have hrow : ∀ c : Δ.kFaces (m + 2), c ≠ τsub → (Δ.boundaryMatrix K (m + 1)) σsub c = 0 := by
    intro c hne
    simp only [boundaryMatrix, Matrix.of_apply]
    apply boundarySign_eq_zero_of_not_subset
    intro hsub
    obtain ⟨hcmem, hccard⟩ := mem_kFaces.1 c.property
    have hσcard := (mem_kFaces.1 hσk).2
    have hσc : σ ⊂ c.val := Finset.ssubset_iff_subset_ne.2 ⟨hsub, by
      rintro rfl
      omega⟩
    exact hne (Subtype.ext (hpair.unique_coface c.val hcmem hσc))
  let er := kFacesEraseEquiv hσk hk1
  let ec := kFacesEraseEquiv hτk hk2
  have heq : ((Δ.boundaryMatrix K (m + 1)).submatrix
      (Subtype.val : {r : Δ.kFaces (m + 1) // r ≠ σsub} → Δ.kFaces (m + 1))
      (Subtype.val : {c : Δ.kFaces (m + 2) // c ≠ τsub} → Δ.kFaces (m + 2))).submatrix
      er ec = Δ'.boundaryMatrix K (m + 1) :=
    Matrix.ext fun _ _ => rfl
  rw [← heq, Matrix.rank_submatrix]
  exact rank_submatrix_erase_pivot_row_col _ σsub τsub hpivot hrow

private theorem rank_boundaryMatrix_collapse_bot (K : Type*) [Field K] [LinearOrder ι]
    {Δ Δ' : AbstractSimplicialComplex ι} {σ τ : Finset ι} {m : ℕ}
    (hpair : Δ.IsFreeFacePair σ τ)
    (hσk : σ ∈ Δ.kFaces (m + 1)) (hτk : τ ∈ Δ.kFaces (m + 2))
    (hk0 : Δ'.kFaces m = Δ.kFaces m)
    (hk1 : Δ'.kFaces (m + 1) = (Δ.kFaces (m + 1)).erase σ) :
    (Δ'.boundaryMatrix K m).rank = (Δ.boundaryMatrix K m).rank := by
  let σsub : Δ.kFaces (m + 1) := ⟨σ, hσk⟩
  let τsub : Δ.kFaces (m + 2) := ⟨τ, hτk⟩
  let A := Δ.boundaryMatrix K m
  let B := Δ.boundaryMatrix K (m + 1)
  let A' := A.submatrix id
    (Subtype.val : {c : Δ.kFaces (m + 1) // c ≠ σsub} → Δ.kFaces (m + 1))
  have hmul0 : A * B = 0 := Δ.boundaryMatrix_mul_succ_eq_zero K m
  have hcoeff : B σsub τsub ≠ 0 :=
    boundarySign_ne_zero_of_sdiff_card_one hpair.ssubset.subset hpair.card_sdiff
  -- `∂_m * ∂_{m+1} = 0` evaluated at column `τ` expresses `A.col σ` via the other columns.
  have hdep : A.col σsub ∈ Submodule.span K (Set.range A'.col) := by
    have hcolsum : ∑ c : Δ.kFaces (m + 1), B c τsub • A.col c = 0 := by
      ext r
      have hEntry := congrFun (congrFun hmul0 r) τsub
      simp only [Matrix.mul_apply, Matrix.zero_apply] at hEntry
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hEntry]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σsub)] at hcolsum
    have hsol : A.col σsub =
        -(B σsub τsub)⁻¹ • ∑ c ∈ Finset.univ.erase σsub, B c τsub • A.col c := by
      have hneg := eq_neg_of_add_eq_zero_left hcolsum
      calc A.col σsub
          = (B σsub τsub)⁻¹ • (B σsub τsub • A.col σsub) := by
            rw [smul_smul, inv_mul_cancel₀ hcoeff, one_smul]
        _ = (B σsub τsub)⁻¹ • (- ∑ c ∈ Finset.univ.erase σsub, B c τsub • A.col c) := by
            rw [hneg]
        _ = -(B σsub τsub)⁻¹ • ∑ c ∈ Finset.univ.erase σsub, B c τsub • A.col c := by
            rw [smul_neg, neg_smul]
    rw [hsol]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun c hc => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨⟨c, (Finset.mem_erase.1 hc).1⟩, rfl⟩
  let er : Δ'.kFaces m ≃ Δ.kFaces m := Equiv.subtypeEquivRight fun _ => by rw [hk0]
  let ec := kFacesEraseEquiv hσk hk1
  have heq : A'.submatrix er ec = Δ'.boundaryMatrix K m := Matrix.ext fun _ _ => rfl
  rw [← heq, Matrix.rank_submatrix, rank_submatrix_erase_dep_col A σsub hdep]

/-- Every elementary Whitehead collapse preserves all reduced Betti numbers over every field `K`. -/
theorem reducedBetti_eq_of_isFreeFacePair (K : Type*) [Field K] [LinearOrder ι]
    {Δ Δ' : AbstractSimplicialComplex ι} {σ τ : Finset ι}
    (hpair : Δ.IsFreeFacePair σ τ) (hfaces : Δ'.faces = (Δ.faces.erase τ).erase σ) (k : ℕ) :
    Δ.reducedBetti K k = Δ'.reducedBetti K k := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, σ.card = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero hpair.nonempty.card_pos.ne'
  have hτcard : τ.card = m + 2 := by
    have := hpair.card_right
    omega
  have hσk : σ ∈ Δ.kFaces (m + 1) := mem_kFaces.2 ⟨hpair.mem_left, hm⟩
  have hτk : τ ∈ Δ.kFaces (m + 2) := mem_kFaces.2 ⟨hpair.mem_right, hτcard⟩
  -- Characterize `Δ'.kFaces j` via `kFaces_erase_pair_eq`.
  have hkFaces_other (j : ℕ) (hj1 : j ≠ m + 1) (hj2 : j ≠ m + 2) : Δ'.kFaces j = Δ.kFaces j := by
    rw [kFaces_erase_pair_eq hfaces j,
      Finset.erase_eq_of_notMem (by simp [hm, hj1.symm]),
      Finset.erase_eq_of_notMem (by simp [hτcard, hj2.symm])]
  have hkFaces_m1 : Δ'.kFaces (m + 1) = (Δ.kFaces (m + 1)).erase σ := by
    rw [kFaces_erase_pair_eq hfaces (m + 1),
      Finset.erase_eq_of_notMem (a := τ) (by simp [hτcard])]
  have hkFaces_m2 : Δ'.kFaces (m + 2) = (Δ.kFaces (m + 2)).erase τ := by
    rw [kFaces_erase_pair_eq hfaces (m + 2),
      Finset.erase_eq_of_notMem (a := σ) (by simp [hm])]
  -- Compute rank shifts in the three affected degrees `m + 2`, `m + 1`, and `m`.
  have hrank_m2 := rank_boundaryMatrix_collapse_top K hpair hτk hkFaces_m2
    (hkFaces_other (m + 3) (by omega) (by omega))
  have hrank_m1 := rank_boundaryMatrix_collapse_mid K hpair hσk hτk hkFaces_m1 hkFaces_m2
  have hrank_m := rank_boundaryMatrix_collapse_bot K hpair hσk hτk
    (hkFaces_other m (by omega) (by omega)) hkFaces_m1
  -- Assemble `reducedBetti` for all `k`.
  have hcard_m1 : (Δ'.kFaces (m + 1)).card + 1 = (Δ.kFaces (m + 1)).card := by
    rw [hkFaces_m1, Finset.card_erase_add_one hσk]
  have hcard_m2 : (Δ'.kFaces (m + 2)).card + 1 = (Δ.kFaces (m + 2)).card := by
    rw [hkFaces_m2, Finset.card_erase_add_one hτk]
  unfold reducedBetti
  by_cases hkm : k = m
  · subst hkm
    have hle := Δ'.rank_boundaryMatrix_add_succ_le K k
    rw [hrank_m, hrank_m1]
    omega
  · by_cases hkm1 : k = m + 1
    · subst hkm1
      have hle := Δ'.rank_boundaryMatrix_add_succ_le K (m + 1)
      change (Δ'.boundaryMatrix K (m + 1)).rank + (Δ'.boundaryMatrix K (m + 2)).rank ≤
        (Δ'.kFaces (m + 2)).card at hle
      change (Δ.kFaces (m + 2)).card - (Δ.boundaryMatrix K (m + 1)).rank -
          (Δ.boundaryMatrix K (m + 2)).rank =
        (Δ'.kFaces (m + 2)).card - (Δ'.boundaryMatrix K (m + 1)).rank -
          (Δ'.boundaryMatrix K (m + 2)).rank
      rw [hrank_m1, hrank_m2]
      omega
    · have hc1 : Δ'.kFaces (k + 1) = Δ.kFaces (k + 1) :=
        hkFaces_other (k + 1) (by omega) (by omega)
      have hrk : (Δ'.boundaryMatrix K k).rank = (Δ.boundaryMatrix K k).rank := by
        by_cases hkm2 : k = m + 2
        · exact hkm2 ▸ hrank_m2
        · exact rank_boundaryMatrix_congr (hkFaces_other k (by omega) (by omega)) hc1
      have hrk1 : (Δ'.boundaryMatrix K (k + 1)).rank = (Δ.boundaryMatrix K (k + 1)).rank := by
        by_cases hkm0 : k + 1 = m
        · exact hkm0 ▸ hrank_m
        · exact rank_boundaryMatrix_congr hc1 (hkFaces_other (k + 2) (by omega) (by omega))
      rw [congrArg Finset.card hc1, hrk, hrk1]

/-- Every Whitehead-collapsible complex has zero reduced Euler characteristic. -/
theorem WhiteheadCollapsible.reducedEulerChar_eq_zero {Δ : AbstractSimplicialComplex ι}
    (h : Δ.WhiteheadCollapsible) : Δ.reducedEulerChar = 0 := by
  induction h with
  | vertex v₀ =>
    unfold reducedEulerChar singleVertex
    have hne : (∅ : Finset ι) ≠ {v₀} := (Finset.singleton_nonempty v₀).ne_empty.symm
    rw [Finset.sum_pair hne, Finset.card_empty, Finset.card_singleton]
    norm_num
  | @collapse Δ Δ' σ τ hpair hfaces _ ih =>
    have hσin : σ ∈ Δ.faces.erase τ := Finset.mem_erase.2 ⟨hpair.ssubset.ne, hpair.mem_left⟩
    have hsum1 : Δ.reducedEulerChar =
        (-1 : ℤ) ^ τ.card + ∑ η ∈ Δ.faces.erase τ, (-1 : ℤ) ^ η.card := by
      unfold reducedEulerChar
      exact (Finset.add_sum_erase Δ.faces (fun η => (-1 : ℤ) ^ η.card) hpair.mem_right).symm
    have hsum2 : ∑ η ∈ Δ.faces.erase τ, (-1 : ℤ) ^ η.card =
        (-1 : ℤ) ^ σ.card + Δ'.reducedEulerChar := by
      unfold reducedEulerChar
      rw [hfaces]
      exact (Finset.add_sum_erase (Δ.faces.erase τ) (fun η => (-1 : ℤ) ^ η.card) hσin).symm
    rw [hsum1, hsum2, ih, hpair.card_right, pow_succ]
    ring

/-- Every Whitehead-collapsible complex has all reduced Betti numbers equal to `0` over every
field `K`. -/
theorem WhiteheadCollapsible.reducedBetti_eq_zero (K : Type*) [Field K] [LinearOrder ι]
    {Δ : AbstractSimplicialComplex ι} (h : Δ.WhiteheadCollapsible) (k : ℕ) :
    Δ.reducedBetti K k = 0 := by
  induction h with
  | vertex v₀ =>
    cases k with
    | zero =>
      unfold reducedBetti
      have hk1 : (singleVertex v₀).kFaces 1 = {{v₀}} := by
        ext η
        simp only [mem_kFaces, singleVertex, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hcard⟩
          · simp at hcard
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, Finset.card_singleton v₀⟩
      have hk0 : (singleVertex v₀).kFaces 0 = {∅} := by
        ext η
        simp only [mem_kFaces, singleVertex, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hcard⟩
          · rfl
          · simp at hcard
        · rintro rfl
          exact ⟨Or.inl rfl, Finset.card_empty⟩
      have hrank0 : 1 ≤ ((singleVertex v₀).boundaryMatrix K 0).rank := by
        let r0 : (singleVertex v₀).kFaces 0 := ⟨∅, hk0.symm ▸ Finset.mem_singleton_self ∅⟩
        let c0 : (singleVertex v₀).kFaces 1 := ⟨{v₀}, hk1.symm ▸ Finset.mem_singleton_self {v₀}⟩
        by_contra hlt
        have hr0 : ((singleVertex v₀).boundaryMatrix K 0).rank = 0 := by omega
        rw [← Matrix.finrank_span_range_col] at hr0
        have hbot := Submodule.finrank_eq_zero.1 hr0
        have hcol0 : ((singleVertex v₀).boundaryMatrix K 0).col c0 = 0 := by
          have hmem : ((singleVertex v₀).boundaryMatrix K 0).col c0 ∈
              Submodule.span K (Set.range ((singleVertex v₀).boundaryMatrix K 0).col) :=
            Submodule.subset_span ⟨c0, rfl⟩
          rw [hbot] at hmem
          exact (Submodule.mem_bot K).1 hmem
        have hentry := congrFun hcol0 r0
        simp only [Matrix.col_apply, Pi.zero_apply, boundaryMatrix, Matrix.of_apply,
          r0, c0] at hentry
        exact boundarySign_ne_zero_of_sdiff_card_one (Finset.empty_subset {v₀})
          (by simp) hentry
      rw [congrArg Finset.card hk1, Finset.card_singleton]
      omega
    | succ k =>
      unfold reducedBetti
      have hke : (singleVertex v₀).kFaces (k + 2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro η hη
        obtain ⟨hmem, hcard⟩ := mem_kFaces.1 hη
        rcases Finset.mem_insert.1 hmem with rfl | hmem'
        · simp at hcard
        · rw [Finset.mem_singleton.1 hmem'] at hcard
          simp at hcard
      rw [congrArg Finset.card hke, Finset.card_empty]
      omega
  | @collapse Δ Δ' σ τ hpair hfaces _ ih =>
    rw [reducedBetti_eq_of_isFreeFacePair K hpair hfaces k, ih]

/-- Any positive reduced Betti number over any field `K` certifies non-Whitehead-collapsibility. -/
theorem not_whiteheadCollapsible_of_reducedBetti_pos (K : Type*) [Field K] [LinearOrder ι]
    {Δ : AbstractSimplicialComplex ι} {k : ℕ} (hbetti : 0 < Δ.reducedBetti K k) :
    ¬ Δ.WhiteheadCollapsible := by
  intro hcol
  have h0 := hcol.reducedBetti_eq_zero K k
  omega

/-- Strictly monotone embeddings preserve reduced Betti numbers over every field `K`. -/
theorem reducedBetti_map {ι' : Type*} [DecidableEq ι'] [LinearOrder ι'] [LinearOrder ι]
    (K : Type*) [Field K] (f : ι' ↪o ι) (Δ : AbstractSimplicialComplex ι') (k : ℕ) :
    (Δ.map f.toEmbedding).reducedBetti K k = Δ.reducedBetti K k := by
  have hkFaces (m : ℕ) : (Δ.map f.toEmbedding).kFaces m =
      (Δ.kFaces m).map ⟨Finset.map f.toEmbedding, Finset.map_injective f.toEmbedding⟩ := by
    ext η
    simp only [mem_kFaces, mem_map_faces, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨σ, hσ, rfl⟩, hcard⟩
      exact ⟨σ, ⟨hσ, Finset.card_map f.toEmbedding ▸ hcard⟩, rfl⟩
    · rintro ⟨σ, ⟨hσ, hcard⟩, rfl⟩
      exact ⟨⟨σ, hσ, rfl⟩, (Finset.card_map f.toEmbedding).trans hcard⟩
  have hrank (m : ℕ) : ((Δ.map f.toEmbedding).boundaryMatrix K m).rank =
      (Δ.boundaryMatrix K m).rank := by
    let toMap (j : ℕ) (σ : Δ.kFaces j) : (Δ.map f.toEmbedding).kFaces j :=
      ⟨σ.val.map f.toEmbedding, by
        rw [hkFaces j]
        exact Finset.mem_map.2 ⟨σ.val, σ.property, rfl⟩⟩
    have hbij (j : ℕ) : Function.Bijective (toMap j) := by
      refine ⟨fun σ₁ σ₂ h =>
          Subtype.ext (Finset.map_injective f.toEmbedding (congrArg Subtype.val h)),
        fun τ => ?_⟩
      have hτ : τ.val ∈ (Δ.kFaces j).map
          ⟨Finset.map f.toEmbedding, Finset.map_injective f.toEmbedding⟩ :=
        hkFaces j ▸ τ.property
      obtain ⟨σ, hσ, hσeq⟩ := Finset.mem_map.1 hτ
      exact ⟨⟨σ, hσ⟩, Subtype.ext hσeq⟩
    let em (j : ℕ) : Δ.kFaces j ≃ (Δ.map f.toEmbedding).kFaces j :=
      Equiv.ofBijective (toMap j) (hbij j)
    have hsub : ((Δ.map f.toEmbedding).boundaryMatrix K m).submatrix (em m) (em (m + 1)) =
        Δ.boundaryMatrix K m := by
      ext τ σ
      simp only [Matrix.submatrix_apply, boundaryMatrix, Matrix.of_apply, em,
        Equiv.ofBijective_apply, toMap]
      unfold boundarySign
      have hsdiff_eq := map_sdiff_map f.toEmbedding σ.val τ.val
      have hcond : (τ.val.map f.toEmbedding ⊆ σ.val.map f.toEmbedding ∧
          (σ.val.map f.toEmbedding \ τ.val.map f.toEmbedding).card = 1) ↔
          (τ.val ⊆ σ.val ∧ (σ.val \ τ.val).card = 1) := by
        rw [Finset.map_subset_map, hsdiff_eq, Finset.card_map]
      by_cases h : τ.val ⊆ σ.val ∧ (σ.val \ τ.val).card = 1
      · rw [ite_eq_left_iff.2 (fun hn => absurd (hcond.2 h) hn),
          ite_eq_left_iff.2 (fun hn => absurd h hn), hsdiff_eq, Finset.sum_map]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hfilt : (σ.val.map f.toEmbedding).filter (fun u => u < f.toEmbedding v) =
            (σ.val.filter (fun u => u < v)).map f.toEmbedding := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_map]
          exact ⟨fun ⟨⟨u, hu, hux⟩, hlt⟩ => ⟨u, ⟨hu, f.lt_iff_lt.1 (hux ▸ hlt)⟩, hux⟩,
            fun ⟨u, ⟨hu, hlt⟩, hux⟩ => ⟨⟨u, hu, hux⟩, hux ▸ f.lt_iff_lt.2 hlt⟩⟩
        rw [hfilt, Finset.card_map]
      · rw [ite_eq_right_iff.2 (fun hp => absurd (hcond.1 hp) h),
          ite_eq_right_iff.2 (fun hp => absurd hp h)]
    rw [← hsub, Matrix.rank_submatrix]
  unfold reducedBetti
  rw [congrArg Finset.card (hkFaces (k + 1)), Finset.card_map, hrank k, hrank (k + 1)]

/-! ### Elementary `p`-group orbit-counting Euler-characteristic congruence -/

/-- Under a transitive action of a `p`-group `P` preserving `Δ.faces` with `univ ∉ Δ.faces`,
orbit counting on even- and odd-cardinality faces (`|evenFaces| ≡ 1`, `|oddFaces| ≡ 0 (mod p)`)
gives `Δ.reducedEulerChar ≡ 1 (mod p)` in the negated sign convention `1 - χ(Δ) = -χ̃_std(Δ)`
(corresponding to `χ̃_std(Δ) ≡ -1 (mod p)` in the standard convention). This elementary congruence
already yields `f̂([n]) ≠ 0` and Rivest–Vuillemin evasiveness without homological Smith theory on
the fixed-point complex `Δ^P`. -/
theorem reducedEulerChar_sub_one_dvd_of_pGroup_transitive [Fintype ι] {p : ℕ} [Fact p.Prime]
    {P : Type*} [Group P] [MulAction P ι] (hP : IsPGroup p P)
    [MulAction.IsPretransitive P ι]
    {Δ : AbstractSimplicialComplex ι}
    (hinv : ∀ (g : P) (σ : Finset ι), σ ∈ Δ.faces → σ.image (g • ·) ∈ Δ.faces)
    (hnontriv : Finset.univ ∉ Δ.faces) :
    (p : ℤ) ∣ Δ.reducedEulerChar - 1 := by
  have hcard_smul (g : P) (σ : Finset ι) : (σ.image (g • ·)).card = σ.card :=
    Finset.card_image_of_injective σ (MulAction.injective g)
  let evenFaces : Finset (Finset ι) := Δ.faces.filter fun σ => Even σ.card
  let oddFaces : Finset (Finset ι) := Δ.faces.filter fun σ => ¬ Even σ.card
  let mkAction (q : ℕ → Prop) [DecidablePred q] :
      MulAction P (Δ.faces.filter fun σ => q σ.card) :=
    { smul := fun g σ => ⟨σ.val.image (g • ·), Finset.mem_filter.2
        ⟨hinv g σ.val (Finset.mem_filter.1 σ.property).1,
          (hcard_smul g σ.val).symm ▸ (Finset.mem_filter.1 σ.property).2⟩⟩
      one_smul := fun σ => Subtype.ext <| by
        ext x
        change x ∈ σ.val.image ((1 : P) • ·) ↔ x ∈ σ.val
        simp
      mul_smul := fun g h σ => Subtype.ext <| by
        ext x
        change x ∈ σ.val.image ((g * h) • ·) ↔ x ∈ (σ.val.image (h • ·)).image (g • ·)
        simp only [Finset.mem_image, mul_smul]
        exact ⟨fun ⟨a, ha, hga⟩ => ⟨h • a, ⟨a, ha, rfl⟩, hga⟩,
          fun ⟨_, ⟨a, ha, rfl⟩, hgb⟩ => ⟨a, ha, hgb⟩⟩ }
  let _ : MulAction P evenFaces := mkAction Even
  let _ : MulAction P oddFaces := mkAction (fun n => ¬ Even n)
  -- Transitivity forces the empty face to be the unique `P`-fixed face of `Δ`.
  have hfix_empty : ∀ σ ∈ Δ.faces, (∀ g : P, σ.image (g • ·) = σ) → σ = ∅ := by
    intro σ hσ hfix
    by_contra hne
    obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.1 hne
    have huniv : σ = Finset.univ := by
      ext b
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq P a b
      rw [← hfix g]
      exact Finset.mem_image.2 ⟨a, ha, rfl⟩
    exact hnontriv (huniv ▸ hσ)
  have heven_fix : Nat.card (MulAction.fixedPoints P evenFaces) = 1 := by
    let e0 : evenFaces := ⟨∅, Finset.mem_filter.2 ⟨Δ.empty_mem, Finset.card_empty ▸ ⟨0, rfl⟩⟩⟩
    have huniq : MulAction.fixedPoints P evenFaces = {e0} := by
      ext x
      simp only [MulAction.mem_fixedPoints, Set.mem_singleton_iff]
      constructor
      · intro hx
        exact Subtype.ext (hfix_empty x.val (Finset.mem_filter.1 x.property).1
          (fun g => congrArg Subtype.val (hx g)))
      · rintro rfl g
        exact Subtype.ext (Finset.image_empty _)
    rw [huniq, Nat.card_unique]
  have hodd_fix : Nat.card (MulAction.fixedPoints P oddFaces) = 0 := by
    have _ : IsEmpty (MulAction.fixedPoints P oddFaces) := ⟨fun ⟨x, hx⟩ => by
      have hx0 : x.val = ∅ := hfix_empty x.val (Finset.mem_filter.1 x.property).1
        (fun g => congrArg Subtype.val (hx g))
      have hne := (Finset.mem_filter.1 x.property).2
      rw [hx0, Finset.card_empty] at hne
      exact hne ⟨0, rfl⟩⟩
    exact Nat.card_eq_zero.2 (Or.inl inferInstance)
  -- Apply the `p`-group fixed-point congruence to `evenFaces` and `oddFaces`.
  have hmod_even : evenFaces.card ≡ 1 [MOD p] := by
    have h := hP.card_modEq_card_fixedPoints (α := evenFaces)
    rwa [heven_fix, Nat.card_eq_fintype_card, Fintype.card_coe] at h
  have hmod_odd : oddFaces.card ≡ 0 [MOD p] := by
    have h := hP.card_modEq_card_fixedPoints (α := oddFaces)
    rwa [hodd_fix, Nat.card_eq_fintype_card, Fintype.card_coe] at h
  -- Split `reducedEulerChar` into even- and odd-cardinality contributions.
  have heuler : Δ.reducedEulerChar = (evenFaces.card : ℤ) - (oddFaces.card : ℤ) := by
    unfold reducedEulerChar
    rw [← Finset.sum_filter_add_sum_filter_not Δ.faces (fun σ => Even σ.card)]
    have h1 : ∑ σ ∈ evenFaces, (-1 : ℤ) ^ σ.card = (evenFaces.card : ℤ) := by
      calc ∑ σ ∈ evenFaces, (-1 : ℤ) ^ σ.card
          = ∑ _σ ∈ evenFaces, (1 : ℤ) :=
            Finset.sum_congr rfl fun σ hσ => (Finset.mem_filter.1 hσ).2.neg_one_pow
        _ = (evenFaces.card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ σ ∈ oddFaces, (-1 : ℤ) ^ σ.card = -(oddFaces.card : ℤ) := by
      calc ∑ σ ∈ oddFaces, (-1 : ℤ) ^ σ.card
          = ∑ _σ ∈ oddFaces, (-1 : ℤ) :=
            Finset.sum_congr rfl fun σ hσ =>
              (Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hσ).2).neg_one_pow
        _ = -(oddFaces.card : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
    change (∑ σ ∈ evenFaces, (-1 : ℤ) ^ σ.card) + (∑ σ ∈ oddFaces, (-1 : ℤ) ^ σ.card) = _
    rw [h1, h2]
    ring
  rw [heuler]
  have hdvd1 : (p : ℤ) ∣ (evenFaces.card : ℤ) - 1 := by
    have h := Int.natCast_modEq_iff.2 hmod_even
    rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero] at h
    exact Int.dvd_of_emod_eq_zero (by simpa only [Nat.cast_one] using h)
  have hdvd2 : (p : ℤ) ∣ (oddFaces.card : ℤ) :=
    Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero hmod_odd)
  have hsub : (evenFaces.card : ℤ) - (oddFaces.card : ℤ) - 1 =
      ((evenFaces.card : ℤ) - 1) - (oddFaces.card : ℤ) := by ring
  rw [hsub]
  exact dvd_sub hdvd1 hdvd2

/-- Orbit-counting `p`-group non-collapsibility: any nontrivial simplicial complex invariant under a
transitive `p`-group action has `Δ.reducedEulerChar ≡ 1 (mod p)` and is therefore not
Whitehead-collapsible (proved directly by face-orbit counting, without homological Smith theory on
`Δ^P`). -/
theorem not_whiteheadCollapsible_of_pGroup_transitive [Fintype ι] {p : ℕ} [Fact p.Prime]
    {P : Type*} [Group P] [MulAction P ι] (hP : IsPGroup p P)
    [MulAction.IsPretransitive P ι]
    {Δ : AbstractSimplicialComplex ι}
    (hinv : ∀ (g : P) (σ : Finset ι), σ ∈ Δ.faces → σ.image (g • ·) ∈ Δ.faces)
    (hnontriv : Finset.univ ∉ Δ.faces) : ¬ Δ.WhiteheadCollapsible := by
  intro hcol
  have hdvd := reducedEulerChar_sub_one_dvd_of_pGroup_transitive hP hinv hnontriv
  rw [hcol.reducedEulerChar_eq_zero, zero_sub, dvd_neg] at hdvd
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hle := Int.le_of_dvd (by norm_num) hdvd
  omega

end AbstractSimplicialComplex

end Cslib.Combinatorics
