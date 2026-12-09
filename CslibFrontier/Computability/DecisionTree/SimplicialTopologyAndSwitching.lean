/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Support.Equiv
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.DecisionTree.Restrict
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Counting
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplicial topology, Whitehead collapsibility, evasiveness, and switching bounds

Finite abstract simplicial complexes (`Cslib.Combinatorics.AbstractSimplicialComplex`) connect
combinatorial topology directly to decision-tree evasiveness and unbounded-fan-in constant-depth
circuit lower bounds via multi-stage Håstad switching [Hastad1986], [Jukna2012].

## Main definitions

* `Cslib.Combinatorics.AbstractSimplicialComplex`: finite abstract simplicial complexes on a vertex
  type `ι`.
* `Cslib.Combinatorics.AbstractSimplicialComplex.outsideIndicator`: the monotone Boolean function
  indicating subsets outside the complex.
* `Cslib.Combinatorics.AbstractSimplicialComplex.reducedEulerChar`: reduced Euler characteristic
  `∑ σ ∈ Δ.faces, (-1 : ℤ) ^ σ.card`, using the negated sign convention
  `1 - χ(Δ) = -χ̃_std(Δ) = -∑_{k ≥ -1} (-1)^k β̃_k(Δ)` (equivalently `-∑_{k ≥ 0} (-1)^k β̃_k(Δ)`
  when `Δ` has at least one vertex, `(Δ.kFaces 1).Nonempty`; `reducedEulerChar ≡ 1 (mod p)`
  corresponds to `χ̃_std(Δ) ≡ -1 (mod p)`).
* `Cslib.Combinatorics.AbstractSimplicialComplex.linkInduced`: induced link-deletion subcomplex
  on a vertex subset `W` given a fixed positive face `T` (the induced link `{A ⊆ W \ T | ...}`
  when `Disjoint T W`; vertices in `T ∩ W` act as cone apices).
* `Cslib.Combinatorics.AbstractSimplicialComplex.IsFreeFacePair`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.WhiteheadCollapsible`: elementary free-face
  collapses and inductive Whitehead collapsibility to a single vertex.
* `Cslib.Combinatorics.AbstractSimplicialComplex.boundaryMatrix`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.reducedBetti`: augmented simplicial boundary
  matrices over a field `K` and reduced Betti numbers defined via `Matrix.rank`.
* `Cslib.Combinatorics.AbstractSimplicialComplex.wedgeCircleSphereComplex`: concrete 6-vertex
  complex with `χ̃ = 0` and nonvanishing reduced Betti numbers (`β̃₁ = β̃₂ = 1`) over every
  field `K`.
* `Cslib.Combinatorics.AbstractSimplicialComplex.leftProjection`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.rightProjection`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.wedgeJoinSkeleton`: coordinate projections onto the
  left `6`-vertex and right `m`-vertex blocks, and the asymmetric simplicial join
  `wedgeCircleSphereComplex * Skel_r(Fin m)` (`χ̃ = 0`) whose cardinality-`r` right-block induced
  links recover `wedgeCircleSphereComplex` and hence have `β̃₁ = 1`.
* `Cslib.Combinatorics.AbstractSimplicialComplex.HasLinkPersistenceCount`: purely combinatorial
  count of restriction pairs retaining a non-Whitehead-collapsible induced link.

## Main results

* `Cslib.Combinatorics.AbstractSimplicialComplex.boundaryMatrix_mul_succ_eq_zero`: augmented
  chain-complex nilpotence `∂_k * ∂_{k+1} = 0`.
* `Cslib.Combinatorics.AbstractSimplicialComplex.WhiteheadCollapsible.reducedEulerChar_eq_zero`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.WhiteheadCollapsible.reducedBetti_eq_zero`:
  Whitehead collapsibility annihilates reduced Euler characteristic and all reduced Betti numbers
  over every field `K`.
* `Cslib.Combinatorics.AbstractSimplicialComplex.reducedEulerChar_sub_one_dvd_of_pGroup_transitive`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.not_whiteheadCollapsible_of_pGroup_transitive`:
  elementary `p`-group orbit-counting congruence `reducedEulerChar Δ ≡ 1 (mod p)` (equivalently
  `χ̃_std(Δ) ≡ -1 (mod p)`, already forcing `f̂([n]) ≠ 0` and Rivest–Vuillemin evasiveness without
  homological Smith theory on `Δ^P`) and non-collapsibility under transitive `p`-group symmetry.
* `AbstractSimplicialComplex.exists_queries_eq_univ_of_not_whiteheadCollapsible`,
  `AbstractSimplicialComplex.decisionTree_complexity_eq_card_of_not_whiteheadCollapsible`,
  `AbstractSimplicialComplex.decisionTree_complexity_eq_card_of_reducedBetti_pos`:
  every non-Whitehead-collapsible complex has evasive outside indicator (`D(f_Δ) = |ι|`), strictly
  extending the Rivest–Vuillemin parity criterion [RivestVuillemin1976] to complexes with
  `χ̃(Δ) = 0` (`wedgeCircleSphereComplex`).
* `Cslib.Combinatorics.AbstractSimplicialComplex.exists_depth_le_two_circuit_outsideIndicator`:
  every `Δ.outsideIndicator` is computed by a depth-`≤ 2` `Unbounded.signature` circuit (built as
  a monotone DNF).
* `Cslib.Combinatorics.AbstractSimplicialComplex.ac0_size_lower_bound_of_hasLinkPersistenceCount`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.ac0_size_lower_bound_wedgeJoinSkeleton`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.ac0_size_lower_bound_wedgeJoinSkeleton_half`:
  link-persistence lower bounds for unbounded-fan-in `AC⁰` circuits via multi-stage Håstad
  switching, instantiated both on the `(m, s, d)`-tuned threshold
  `r = (6 + m - (6 + m) / (16 * s + 1) ^ d) / 2` (all `d`) and on the fixed `(s, d)`-independent
  asymmetric zero-Euler-characteristic family `wedgeJoinSkeleton m (m / 2)` (`d ≥ 1`).

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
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

/-- Induced link-deletion subcomplex on vertex subset `W` given a fixed positive face `T`.

Represents the induced topological link `{A ⊆ W \ T | T ∪ A ∈ Δ.faces}` whenever `Disjoint T W`;
if `v ∈ T ∩ W`, then `⟨v, _⟩` acts as a cone apex rather than being excluded. -/
def linkInduced (Δ : AbstractSimplicialComplex ι) (T W : Finset ι)
    (hT : T ∈ Δ.faces) : AbstractSimplicialComplex {i : ι // i ∈ W} where
  faces := Finset.univ.powerset.filter fun A =>
    T ∪ A.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ Δ.faces
  empty_mem := by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset,
      Finset.map_empty, Finset.union_empty, true_and]
    exact hT
  down_closed := fun hτ hστ => by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hτ ⊢
    exact Δ.down_closed hτ (Finset.union_subset_union_right (Finset.map_subset_map.mpr hστ))

/-- Pushforward of a simplicial complex along an injective map `f : ι' ↪ ι`. -/
def map {ι' : Type*} [DecidableEq ι'] (f : ι' ↪ ι)
    (Δ : AbstractSimplicialComplex ι') : AbstractSimplicialComplex ι where
  faces := Δ.faces.map ⟨Finset.map f, Finset.map_injective f⟩
  empty_mem := by
    refine Finset.mem_map.2 ⟨∅, Δ.empty_mem, ?_⟩
    exact Finset.map_empty f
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
      have hx' : x ∈ τ'.map f := hστ hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hx'
      exact ⟨u, ⟨hu, hx⟩, rfl⟩

/-- Elementary Whitehead free-face pair `(σ, τ)`: `σ` is nonempty, `σ ⊂ τ`, `|τ \ σ| = 1`, and `τ`
is the unique proper coface of `σ` in `Δ`. -/
def IsFreeFacePair (Δ : AbstractSimplicialComplex ι) (σ τ : Finset ι) : Prop :=
  σ ∈ Δ.faces ∧ τ ∈ Δ.faces ∧ σ.Nonempty ∧ σ ⊂ τ ∧ (τ \ σ).card = 1 ∧
    ∀ η ∈ Δ.faces, σ ⊂ η → η = τ

/-- Inductive Whitehead collapsibility of a simplicial complex to a single vertex `{∅, {v₀}}`. -/
inductive WhiteheadCollapsible : AbstractSimplicialComplex ι → Prop
  | vertex (v₀ : ι) :
      WhiteheadCollapsible ⟨{∅, {v₀}},
        Finset.mem_insert_self ∅ {{v₀}},
        fun {σ τ} hτ hστ => by
          rcases Finset.mem_insert.1 hτ with rfl | hτ'
          · rw [Finset.subset_empty.1 hστ]
            exact Finset.mem_insert_self ∅ _
          · rw [Finset.mem_singleton.1 hτ'] at hστ
            rcases Finset.subset_singleton_iff.1 hστ with rfl | rfl
            · exact Finset.mem_insert_self ∅ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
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
      _ = (-1 : ℝ) ^ (Finset.univ.filter (fun i => x i = true)).card := by
          rw [Finset.prod_const]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ x i = true), (-1 : ℝ) ^ (x i).toNat = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hfalse : x i = false := Bool.eq_false_iff.2 (Finset.mem_filter.1 hi).2
    rw [hfalse]
    norm_num
  rw [h1, h2, mul_one]

/-- The top Fourier coefficient of `Δ.outsideIndicator` (read as signs) is proportional to the
reduced Euler characteristic `Δ.reducedEulerChar`. -/
theorem fourierCoeff_univ_outsideIndicator [Fintype ι] [Nonempty ι]
    (Δ : AbstractSimplicialComplex ι) :
    BitString.fourierCoeff (fun x => BitString.signVal (Δ.outsideIndicator x)) Finset.univ =
      (2 * Δ.reducedEulerChar : ℝ) / (2 : ℝ) ^ Fintype.card ι := by
  rw [BitString.fourierCoeff_eq_sum]
  have hchi0 : ∑ x : ι → Bool, BitString.chi ℝ Finset.univ x = 0 := by
    have hne : (Finset.univ : Finset ι) ≠ ∅ := Finset.univ_nonempty.ne_empty
    have h0 := BitString.expect_chi_mul_chi (ι := ι) (S := Finset.univ) (T := ∅)
    simp only [hne, ↓reduceIte, BitString.chi_empty, mul_one] at h0
    rw [Finset.expect_univ, Fintype.card_fun, Fintype.card_bool] at h0
    have hpos : ((2 ^ Fintype.card ι : ℕ) : ℝ) ≠ 0 := by positivity
    rw [NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast] at h0
    exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hpos)
  have hterm : ∀ x : ι → Bool,
      BitString.signVal (Δ.outsideIndicator x) * BitString.chi ℝ Finset.univ x =
        (if BitString.supportEquiv x ∈ Δ.faces then
            (2 : ℝ) * BitString.chi ℝ Finset.univ x else 0) -
          BitString.chi ℝ Finset.univ x := by
    intro x
    unfold outsideIndicator
    by_cases hx : BitString.supportEquiv x ∈ Δ.faces
    · simp only [hx, not_true_eq_false, decide_false, BitString.signVal_false, one_mul, ↓reduceIte]
      ring
    · simp only [hx, not_false_eq_true, decide_true, BitString.signVal_true, neg_one_mul,
        ↓reduceIte, zero_sub]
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
          refine Finset.sum_nbij' (fun x => BitString.supportEquiv x)
            (fun σ i => decide (i ∈ σ))
            (fun x hx => (Finset.mem_filter.1 hx).2)
            (fun σ hσ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
              have hsupp : BitString.supportEquiv (fun i => decide (i ∈ σ)) = σ := by
                ext i
                simp only [BitString.mem_supportEquiv, decide_eq_true_eq]
              rwa [hsupp]⟩)
            (fun x _ => by
              funext i
              simp only [BitString.mem_supportEquiv]
              cases x i <;> decide)
            (fun σ _ => by
              ext i
              simp only [BitString.mem_supportEquiv, decide_eq_true_eq])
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

private theorem boundarySign_insert {K : Type*} [Ring K] [LinearOrder ι]
    {τ : Finset ι} {v : ι} (hv : v ∉ τ) :
    boundarySign K τ (insert v τ) = (-1 : K) ^ (τ.filter fun u => u < v).card := by
  have hsdiff : insert v τ \ τ = {v} := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hu, hnu⟩
      · rfl
      · exact absurd hu hnu
    · rintro rfl
      exact ⟨Or.inl rfl, hv⟩
  unfold boundarySign
  have hcond : τ ⊆ insert v τ ∧ (insert v τ \ τ).card = 1 :=
    ⟨Finset.subset_insert v τ, by rw [hsdiff, Finset.card_singleton]⟩
  rw [ite_eq_left_iff.2 (fun hn => absurd hcond hn), hsdiff, Finset.sum_singleton]
  have hfilt : (insert v τ).filter (fun u => u < v) = τ.filter (fun u => u < v) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hu, hlt⟩
      · exact absurd hlt (lt_irrefl u)
      · exact ⟨hu, hlt⟩
    · rintro ⟨hu, hlt⟩
      exact ⟨Or.inr hu, hlt⟩
  rw [hfilt]

private theorem boundarySign_eq_zero_of_not_subset {K : Type*} [Ring K] [LinearOrder ι]
    {τ σ : Finset ι} (h : ¬ τ ⊆ σ) : boundarySign K τ σ = 0 := by
  unfold boundarySign
  have hcond : ¬ (τ ⊆ σ ∧ (σ \ τ).card = 1) := fun h' => h h'.1
  simp only [hcond, ↓reduceIte]

private theorem boundarySign_ne_zero_of_sdiff_card_one {K : Type*} [Field K] [LinearOrder ι]
    {τ σ : Finset ι} (hsub : τ ⊆ σ) (hcard : (σ \ τ).card = 1) :
    boundarySign K τ σ ≠ 0 := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hcard
  have hvmem : v ∈ σ \ τ := hv ▸ Finset.mem_singleton_self v
  have hvn : v ∉ τ := (Finset.mem_sdiff.1 hvmem).2
  have hσ : σ = insert v τ := by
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
  rw [hσ, boundarySign_insert hvn]
  exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)

/-- Augmented chain-complex nilpotence: `∂_k * ∂_{k+1} = 0` for all `k : ℕ`. -/
theorem boundaryMatrix_mul_succ_eq_zero (K : Type*) [Field K] [LinearOrder ι]
    (Δ : AbstractSimplicialComplex ι) (k : ℕ) :
    Δ.boundaryMatrix K k * Δ.boundaryMatrix K (k + 1) = 0 := by
  ext ρ σ
  simp only [Matrix.mul_apply, Matrix.zero_apply, boundaryMatrix, Matrix.of_apply]
  have hρmem : ρ.val ∈ Δ.faces := (Finset.mem_filter.1 ρ.property).1
  have hρcard : ρ.val.card = k := (Finset.mem_filter.1 ρ.property).2
  have hσmem : σ.val ∈ Δ.faces := (Finset.mem_filter.1 σ.property).1
  have hσcard : σ.val.card = k + 2 := (Finset.mem_filter.1 σ.property).2
  by_cases hsub : ρ.val ⊆ σ.val
  · have hdiffcard : (σ.val \ ρ.val).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, hσcard, hρcard]
      omega
    obtain ⟨a, b, hab, hdiff⟩ := Finset.card_eq_two.1 hdiffcard
    -- Order `a` and `b` so `x < y`.
    obtain ⟨x, y, hxy, hdiffxy⟩ : ∃ x y : ι, x < y ∧ σ.val \ ρ.val = {x, y} := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, hlt, hdiff⟩
      · exact ⟨b, a, hgt, hdiff.trans (Finset.pair_comm a b)⟩
    have hxmem : x ∈ σ.val \ ρ.val := hdiffxy ▸ Finset.mem_insert_self x {y}
    have hymem : y ∈ σ.val \ ρ.val :=
      hdiffxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hxσ : x ∈ σ.val := (Finset.mem_sdiff.1 hxmem).1
    have hxρ : x ∉ ρ.val := (Finset.mem_sdiff.1 hxmem).2
    have hyσ : y ∈ σ.val := (Finset.mem_sdiff.1 hymem).1
    have hyρ : y ∉ ρ.val := (Finset.mem_sdiff.1 hymem).2
    let τ₁ : Finset ι := insert x ρ.val
    let τ₂ : Finset ι := insert y ρ.val
    have hτ₁_sub : τ₁ ⊆ σ.val := Finset.insert_subset hxσ hsub
    have hτ₂_sub : τ₂ ⊆ σ.val := Finset.insert_subset hyσ hsub
    have hτ₁_mem : τ₁ ∈ Δ.kFaces (k + 1) :=
      Finset.mem_filter.2 ⟨Δ.down_closed hσmem hτ₁_sub, by
        rw [Finset.card_insert_of_notMem hxρ, hρcard]⟩
    have hτ₂_mem : τ₂ ∈ Δ.kFaces (k + 1) :=
      Finset.mem_filter.2 ⟨Δ.down_closed hσmem hτ₂_sub, by
        rw [Finset.card_insert_of_notMem hyρ, hρcard]⟩
    let t₁ : Δ.kFaces (k + 1) := ⟨τ₁, hτ₁_mem⟩
    let t₂ : Δ.kFaces (k + 1) := ⟨τ₂, hτ₂_mem⟩
    have ht12 : t₁ ≠ t₂ := by
      intro heq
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
    have hσ_eq2 : σ.val = insert x τ₂ := by
      ext u
      simp only [τ₂, Finset.mem_insert]
      constructor
      · intro hu
        by_cases huρ : u ∈ ρ.val
        · exact Or.inr (Or.inr huρ)
        · have hud : u ∈ σ.val \ ρ.val := Finset.mem_sdiff.2 ⟨hu, huρ⟩
          rw [hdiffxy, Finset.mem_insert, Finset.mem_singleton] at hud
          rcases hud with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | hu)
        · exact hxσ
        · exact hyσ
        · exact hsub hu
    have hyτ₁ : y ∉ τ₁ := by
      simp only [τ₁, Finset.mem_insert, not_or]
      exact ⟨ne_of_gt hxy, hyρ⟩
    have hxτ₂ : x ∉ τ₂ := by
      simp only [τ₂, Finset.mem_insert, not_or]
      exact ⟨ne_of_lt hxy, hxρ⟩
    have hzero_other : ∀ t : Δ.kFaces (k + 1), t ∉ ({t₁, t₂} : Finset (Δ.kFaces (k + 1))) →
        boundarySign K ρ.val t.val * boundarySign K t.val σ.val = 0 := by
      intro t ht
      by_cases h1 : ρ.val ⊆ t.val
      · by_cases h2 : t.val ⊆ σ.val
        · have htcard : t.val.card = k + 1 := (Finset.mem_filter.1 t.property).2
          have htdiff : (t.val \ ρ.val).card = 1 := by
            rw [Finset.card_sdiff_of_subset h1, htcard, hρcard]
            omega
          obtain ⟨z, hz⟩ := Finset.card_eq_one.1 htdiff
          have hzmem : z ∈ t.val \ ρ.val := hz ▸ Finset.mem_singleton_self z
          have hzdiff : z ∈ σ.val \ ρ.val :=
            Finset.mem_sdiff.2 ⟨h2 (Finset.mem_sdiff.1 hzmem).1, (Finset.mem_sdiff.1 hzmem).2⟩
          have ht_eq : t.val = insert z ρ.val := by
            ext u
            simp only [Finset.mem_insert]
            constructor
            · intro hu
              by_cases huρ : u ∈ ρ.val
              · exact Or.inr huρ
              · have := Finset.mem_sdiff.2 ⟨hu, huρ⟩
                rw [hz, Finset.mem_singleton] at this
                exact Or.inl this
            · rintro (rfl | hu)
              · exact (Finset.mem_sdiff.1 hzmem).1
              · exact h1 hu
          rw [hdiffxy, Finset.mem_insert, Finset.mem_singleton] at hzdiff
          rcases hzdiff with rfl | rfl
          · have hteq : t = t₁ := Subtype.ext ht_eq
            exact absurd (hteq.symm ▸ Finset.mem_insert_self t₁ {t₂}) ht
          · have hteq : t = t₂ := Subtype.ext ht_eq
            exact absurd (hteq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t₂)) ht
        · rw [boundarySign_eq_zero_of_not_subset h2, mul_zero]
      · rw [boundarySign_eq_zero_of_not_subset h1, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ ({t₁, t₂} : Finset (Δ.kFaces (k + 1))))
      (fun t _ ht => hzero_other t ht)]
    rw [Finset.sum_pair ht12]
    change boundarySign K ρ.val τ₁ * boundarySign K τ₁ σ.val +
      boundarySign K ρ.val τ₂ * boundarySign K τ₂ σ.val = 0
    rw [show boundarySign K ρ.val τ₁ = (-1 : K) ^ (ρ.val.filter fun u => u < x).card from
      boundarySign_insert hxρ]
    rw [show boundarySign K ρ.val τ₂ = (-1 : K) ^ (ρ.val.filter fun u => u < y).card from
      boundarySign_insert hyρ]
    rw [show boundarySign K τ₁ σ.val = (-1 : K) ^ (τ₁.filter fun u => u < y).card from by
      rw [hσ_eq1]; exact boundarySign_insert hyτ₁]
    rw [show boundarySign K τ₂ σ.val = (-1 : K) ^ (τ₂.filter fun u => u < x).card from by
      rw [hσ_eq2]; exact boundarySign_insert hxτ₂]
    have hfilt1 : (τ₁.filter fun u => u < y) = insert x (ρ.val.filter fun u => u < y) := by
      ext u
      simp only [τ₁, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hu, hlt⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hu, hlt⟩
      · rintro (rfl | ⟨hu, hlt⟩)
        · exact ⟨Or.inl rfl, hxy⟩
        · exact ⟨Or.inr hu, hlt⟩
    have hfilt2 : (τ₂.filter fun u => u < x) = ρ.val.filter fun u => u < x := by
      ext u
      simp only [τ₂, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hu, hlt⟩
        · exact absurd (lt_trans hxy hlt) (lt_irrefl x)
        · exact ⟨hu, hlt⟩
      · rintro ⟨hu, hlt⟩
        exact ⟨Or.inr hu, hlt⟩
    have hxnotfilt : x ∉ ρ.val.filter (fun u => u < y) := fun h => hxρ (Finset.mem_filter.1 h).1
    rw [hfilt1, hfilt2, Finset.card_insert_of_notMem hxnotfilt, pow_succ]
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
      rintro v ⟨⟨r, hr⟩, rfl⟩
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
      rintro v ⟨⟨c, hc⟩, rfl⟩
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
  have hV_rank : Module.finrank K V = A.rank := Matrix.finrank_span_range_row A
  have hV'_rank : Module.finrank K V' = A'.rank := Matrix.finrank_span_range_row A'
  have hsingle_mem : Pi.single c₀ (1 : K) ∈ V := by
    have hrow_eq : A.row r₀ = A r₀ c₀ • Pi.single c₀ (1 : K) := by
      ext c
      simp only [Matrix.row_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hc : c = c₀
      · subst hc
        simp only [Pi.single_eq_same, mul_one]
      · simp only [Pi.single_eq_of_ne hc, mul_zero]
        exact hrow c hc
    have hr₀ : A.row r₀ ∈ V := Submodule.subset_span ⟨r₀, rfl⟩
    rw [hrow_eq] at hr₀
    have hsmul := V.smul_mem (A r₀ c₀)⁻¹ hr₀
    rw [smul_smul, inv_mul_cancel₀ hpivot, one_smul] at hsmul
    exact hsmul
  have hrange : LinearMap.range φ = V' := by
    apply le_antisymm
    · rintro w ⟨⟨v, hv⟩, rfl⟩
      change π v ∈ V'
      have hmem : v ∈ V.map LinearMap.id := by
        simpa only [Submodule.map_id] using hv
      rw [← Submodule.mem_comap]
      refine (Submodule.span_le.2 ?_) hv
      rintro u ⟨r, rfl⟩
      change π (A.row r) ∈ V'
      by_cases hr : r = r₀
      · subst hr
        have hπ0 : π (A.row r) = 0 := by
          ext ⟨c, hc⟩
          exact hrow c hc
        rw [hπ0]
        exact Submodule.zero_mem V'
      · exact Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩
    · refine Submodule.span_le.2 ?_
      rintro w ⟨⟨r, hr⟩, rfl⟩
      exact ⟨⟨A.row r, Submodule.subset_span ⟨r, rfl⟩⟩, rfl⟩
  have hker_eq : LinearMap.ker φ =
      Submodule.span K ({⟨Pi.single c₀ (1 : K), hsingle_mem⟩} : Set V) := by
    apply le_antisymm
    · intro ⟨v, hv⟩ hker
      rw [LinearMap.mem_ker] at hker
      have hv_eq : v = v c₀ • Pi.single c₀ (1 : K) := by
        ext c
        by_cases hc : c = c₀
        · subst hc
          simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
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
    have hne : (⟨Pi.single c₀ (1 : K), hsingle_mem⟩ : V) ≠ 0 := by
      intro h0
      have := congrFun (congrArg Subtype.val h0) c₀
      simp only [Pi.single_eq_same, Submodule.coe_zero, Pi.zero_apply, one_ne_zero] at this
    exact finrank_span_singleton hne
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hV'_rank, hker_rank, hV_rank] at hrn
  exact hrn.symm

private theorem rank_boundaryMatrix_congr {K : Type*} [Field K] [LinearOrder ι]
    {Δ₁ Δ₂ : AbstractSimplicialComplex ι} {k : ℕ}
    (hr : Δ₁.kFaces k = Δ₂.kFaces k) (hc : Δ₁.kFaces (k + 1) = Δ₂.kFaces (k + 1)) :
    (Δ₁.boundaryMatrix K k).rank = (Δ₂.boundaryMatrix K k).rank := by
  let er : Δ₁.kFaces k ≃ Δ₂.kFaces k := Equiv.subtypeEquivRight fun _ => by rw [hr]
  let ec : Δ₁.kFaces (k + 1) ≃ Δ₂.kFaces (k + 1) := Equiv.subtypeEquivRight fun _ => by rw [hc]
  have heq : (Δ₂.boundaryMatrix K k).submatrix er ec = Δ₁.boundaryMatrix K k := by
    ext τ σ
    rfl
  rw [← heq, Matrix.rank_submatrix]

/-- Every elementary Whitehead collapse preserves all reduced Betti numbers over every field `K`. -/
theorem reducedBetti_eq_of_isFreeFacePair (K : Type*) [Field K] [LinearOrder ι]
    {Δ Δ' : AbstractSimplicialComplex ι} {σ τ : Finset ι}
    (hpair : Δ.IsFreeFacePair σ τ) (hfaces : Δ'.faces = (Δ.faces.erase τ).erase σ) (k : ℕ) :
    Δ.reducedBetti K k = Δ'.reducedBetti K k := by
  obtain ⟨hσmem, hτmem, hσne, hστ, hdiff1, huniq⟩ := hpair
  have hσsub : σ ⊆ τ := hστ.subset
  have hτcard : τ.card = σ.card + 1 := by
    have := Finset.card_sdiff_add_card_eq_card hσsub
    omega
  have hσneτ : σ ≠ τ := hστ.ne
  obtain ⟨m, hm⟩ : ∃ m : ℕ, σ.card = m + 1 := Nat.exists_eq_succ_of_ne_zero hσne.card_pos.ne'
  have hτcard' : τ.card = m + 2 := by omega
  have hσk : σ ∈ Δ.kFaces (m + 1) := Finset.mem_filter.2 ⟨hσmem, hm⟩
  have hτk : τ ∈ Δ.kFaces (m + 2) := Finset.mem_filter.2 ⟨hτmem, hτcard'⟩
  -- Characterize `Δ'.kFaces j` for every `j`.
  have hkFaces_other : ∀ j : ℕ, j ≠ m + 1 → j ≠ m + 2 → Δ'.kFaces j = Δ.kFaces j := by
    intro j hj1 hj2
    ext η
    simp only [kFaces, hfaces, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, _, hη⟩, hcard⟩
      exact ⟨hη, hcard⟩
    · rintro ⟨hη, hcard⟩
      refine ⟨⟨?_, ?_, hη⟩, hcard⟩
      · intro h; subst h; omega
      · intro h; subst h; omega
  have hkFaces_m1 : Δ'.kFaces (m + 1) = (Δ.kFaces (m + 1)).erase σ := by
    ext η
    simp only [kFaces, hfaces, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨h1, _, hη⟩, hcard⟩
      exact ⟨h1, hη, hcard⟩
    · rintro ⟨h1, hη, hcard⟩
      refine ⟨⟨h1, ?_, hη⟩, hcard⟩
      intro h; subst h; omega
  have hkFaces_m2 : Δ'.kFaces (m + 2) = (Δ.kFaces (m + 2)).erase τ := by
    ext η
    simp only [kFaces, hfaces, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, h2, hη⟩, hcard⟩
      exact ⟨h2, hη, hcard⟩
    · rintro ⟨h2, hη, hcard⟩
      refine ⟨⟨?_, h2, hη⟩, hcard⟩
      intro h; subst h; omega
  -- Rank change for `∂_{m+2}`: row `τ` is all-zero.
  have hrank_m2 : (Δ'.boundaryMatrix K (m + 2)).rank = (Δ.boundaryMatrix K (m + 2)).rank := by
    let τsub : Δ.kFaces (m + 2) := ⟨τ, hτk⟩
    have hrow0 : ∀ c : Δ.kFaces (m + 3), (Δ.boundaryMatrix K (m + 2)) τsub c = 0 := by
      intro c
      simp only [boundaryMatrix, Matrix.of_apply]
      apply boundarySign_eq_zero_of_not_subset
      intro hsub
      have hcmem : c.val ∈ Δ.faces := (Finset.mem_filter.1 c.property).1
      have hccard : c.val.card = m + 3 := (Finset.mem_filter.1 c.property).2
      have hσc : σ ⊂ c.val := Finset.ssubset_of_ssubset_of_subset hστ hsub
      have hcτ := huniq c.val hcmem hσc
      rw [hcτ] at hccard
      omega
    have hreidx : (Δ'.boundaryMatrix K (m + 2)).rank =
        ((Δ.boundaryMatrix K (m + 2)).submatrix
          (Subtype.val : {r : Δ.kFaces (m + 2) // r ≠ τsub} → Δ.kFaces (m + 2)) id).rank := by
      let er : Δ'.kFaces (m + 2) ≃ {r : Δ.kFaces (m + 2) // r ≠ τsub} :=
        { toFun := fun x =>
            have hx : x.val ∈ (Δ.kFaces (m + 2)).erase τ := by
              rw [← hkFaces_m2]; exact x.property
            ⟨⟨x.val, Finset.mem_of_mem_erase hx⟩,
              fun heq => (Finset.mem_erase.1 hx).1 (congrArg Subtype.val heq)⟩
          invFun := fun y =>
            ⟨y.val.val, by
              rw [hkFaces_m2]
              exact Finset.mem_erase.2
                ⟨fun heq => y.property (Subtype.ext heq), y.val.property⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let ec : Δ'.kFaces (m + 3) ≃ Δ.kFaces (m + 3) :=
        Equiv.subtypeEquivRight fun _ => by rw [hkFaces_other (m + 3) (by omega) (by omega)]
      have heq : ((Δ.boundaryMatrix K (m + 2)).submatrix
          (Subtype.val : {r : Δ.kFaces (m + 2) // r ≠ τsub} → Δ.kFaces (m + 2)) id).submatrix
          er ec = Δ'.boundaryMatrix K (m + 2) := by
        ext r c; rfl
      rw [← heq, Matrix.rank_submatrix]
    rw [hreidx, rank_submatrix_erase_zero_row _ τsub hrow0]
  -- Rank change for `∂_{m+1}`: row `σ` has singleton pivot at column `τ`.
  have hrank_m1 : (Δ.boundaryMatrix K (m + 1)).rank =
      (Δ'.boundaryMatrix K (m + 1)).rank + 1 := by
    let σsub : Δ.kFaces (m + 1) := ⟨σ, hσk⟩
    let τsub : Δ.kFaces (m + 2) := ⟨τ, hτk⟩
    have hpivot : (Δ.boundaryMatrix K (m + 1)) σsub τsub ≠ 0 :=
      boundarySign_ne_zero_of_sdiff_card_one hσsub hdiff1
    have hrow : ∀ c : Δ.kFaces (m + 2), c ≠ τsub → (Δ.boundaryMatrix K (m + 1)) σsub c = 0 := by
      intro c hne
      simp only [boundaryMatrix, Matrix.of_apply]
      apply boundarySign_eq_zero_of_not_subset
      intro hsub
      have hcmem : c.val ∈ Δ.faces := (Finset.mem_filter.1 c.property).1
      have hccard : c.val.card = m + 2 := (Finset.mem_filter.1 c.property).2
      have hσc : σ ⊂ c.val := Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => by
        rw [← h] at hccard; omega⟩
      exact hne (Subtype.ext (huniq c.val hcmem hσc))
    have hreidx : (Δ'.boundaryMatrix K (m + 1)).rank =
        ((Δ.boundaryMatrix K (m + 1)).submatrix
          (Subtype.val : {r : Δ.kFaces (m + 1) // r ≠ σsub} → Δ.kFaces (m + 1))
          (Subtype.val : {c : Δ.kFaces (m + 2) // c ≠ τsub} → Δ.kFaces (m + 2))).rank := by
      let er : Δ'.kFaces (m + 1) ≃ {r : Δ.kFaces (m + 1) // r ≠ σsub} :=
        { toFun := fun x =>
            have hx : x.val ∈ (Δ.kFaces (m + 1)).erase σ := by
              rw [← hkFaces_m1]; exact x.property
            ⟨⟨x.val, Finset.mem_of_mem_erase hx⟩,
              fun heq => (Finset.mem_erase.1 hx).1 (congrArg Subtype.val heq)⟩
          invFun := fun y =>
            ⟨y.val.val, by
              rw [hkFaces_m1]
              exact Finset.mem_erase.2
                ⟨fun heq => y.property (Subtype.ext heq), y.val.property⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let ec : Δ'.kFaces (m + 2) ≃ {c : Δ.kFaces (m + 2) // c ≠ τsub} :=
        { toFun := fun x =>
            have hx : x.val ∈ (Δ.kFaces (m + 2)).erase τ := by
              rw [← hkFaces_m2]; exact x.property
            ⟨⟨x.val, Finset.mem_of_mem_erase hx⟩,
              fun heq => (Finset.mem_erase.1 hx).1 (congrArg Subtype.val heq)⟩
          invFun := fun y =>
            ⟨y.val.val, by
              rw [hkFaces_m2]
              exact Finset.mem_erase.2
                ⟨fun heq => y.property (Subtype.ext heq), y.val.property⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have heq : ((Δ.boundaryMatrix K (m + 1)).submatrix
          (Subtype.val : {r : Δ.kFaces (m + 1) // r ≠ σsub} → Δ.kFaces (m + 1))
          (Subtype.val : {c : Δ.kFaces (m + 2) // c ≠ τsub} → Δ.kFaces (m + 2))).submatrix
          er ec = Δ'.boundaryMatrix K (m + 1) := by
        ext r c; rfl
      rw [← heq, Matrix.rank_submatrix]
    rw [hreidx]
    exact rank_submatrix_erase_pivot_row_col _ σsub τsub hpivot hrow
  -- Rank change for `∂_m`: column `σ` is in the span of other columns via `∂_m * ∂_{m+1} = 0`.
  have hrank_m : (Δ'.boundaryMatrix K m).rank = (Δ.boundaryMatrix K m).rank := by
    let σsub : Δ.kFaces (m + 1) := ⟨σ, hσk⟩
    let τsub : Δ.kFaces (m + 2) := ⟨τ, hτk⟩
    let A := Δ.boundaryMatrix K m
    let B := Δ.boundaryMatrix K (m + 1)
    let A' := A.submatrix id
      (Subtype.val : {c : Δ.kFaces (m + 1) // c ≠ σsub} → Δ.kFaces (m + 1))
    have hmul0 : A * B = 0 := Δ.boundaryMatrix_mul_succ_eq_zero K m
    have hcoeff : B σsub τsub ≠ 0 := boundarySign_ne_zero_of_sdiff_card_one hσsub hdiff1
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
        have hneg : B σsub τsub • A.col σsub =
            - ∑ c ∈ Finset.univ.erase σsub, B c τsub • A.col c := eq_neg_of_add_eq_zero_left hcolsum
        calc A.col σsub
            = (B σsub τsub)⁻¹ • (B σsub τsub • A.col σsub) := by
              rw [smul_smul, inv_mul_cancel₀ hcoeff, one_smul]
          _ = (B σsub τsub)⁻¹ • (- ∑ c ∈ Finset.univ.erase σsub, B c τsub • A.col c) := by
              rw [hneg]
          _ = -(B σsub τsub)⁻¹ • ∑ c ∈ Finset.univ.erase σsub, B c τsub • A.col c := by
              rw [smul_neg, neg_smul]
      rw [hsol]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun c hc => ?_)
      refine Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨c, (Finset.mem_erase.1 hc).1⟩, rfl⟩
    have hreidx : (Δ'.boundaryMatrix K m).rank = A'.rank := by
      let er : Δ'.kFaces m ≃ Δ.kFaces m :=
        Equiv.subtypeEquivRight fun _ => by rw [hkFaces_other m (by omega) (by omega)]
      let ec : Δ'.kFaces (m + 1) ≃ {c : Δ.kFaces (m + 1) // c ≠ σsub} :=
        { toFun := fun x =>
            have hx : x.val ∈ (Δ.kFaces (m + 1)).erase σ := by
              rw [← hkFaces_m1]; exact x.property
            ⟨⟨x.val, Finset.mem_of_mem_erase hx⟩,
              fun heq => (Finset.mem_erase.1 hx).1 (congrArg Subtype.val heq)⟩
          invFun := fun y =>
            ⟨y.val.val, by
              rw [hkFaces_m1]
              exact Finset.mem_erase.2
                ⟨fun heq => y.property (Subtype.ext heq), y.val.property⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have heq : A'.submatrix er ec = Δ'.boundaryMatrix K m := by
        ext r c; rfl
      rw [← heq, Matrix.rank_submatrix]
    rw [hreidx, rank_submatrix_erase_dep_col A σsub hdep]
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
    · have hc1 : Δ'.kFaces (k + 1) = Δ.kFaces (k + 1) := hkFaces_other (k + 1) (by omega) (by omega)
      have hrk : (Δ'.boundaryMatrix K k).rank = (Δ.boundaryMatrix K k).rank := by
        by_cases hkm2 : k = m + 2
        · subst hkm2; exact hrank_m2
        · exact rank_boundaryMatrix_congr (hkFaces_other k (by omega) (by omega)) hc1
      have hrk1 : (Δ'.boundaryMatrix K (k + 1)).rank = (Δ.boundaryMatrix K (k + 1)).rank := by
        by_cases hkm0 : k + 1 = m
        · rw [hkm0]; exact hrank_m
        · exact rank_boundaryMatrix_congr hc1 (hkFaces_other (k + 2) (by omega) (by omega))
      rw [congrArg Finset.card hc1, hrk, hrk1]

/-- Every Whitehead-collapsible complex has zero reduced Euler characteristic. -/
theorem WhiteheadCollapsible.reducedEulerChar_eq_zero {Δ : AbstractSimplicialComplex ι}
    (h : Δ.WhiteheadCollapsible) : Δ.reducedEulerChar = 0 := by
  induction h with
  | vertex v₀ =>
    unfold reducedEulerChar
    have hne : (∅ : Finset ι) ≠ {v₀} := (Finset.singleton_nonempty v₀).ne_empty.symm
    rw [Finset.sum_pair hne, Finset.card_empty, Finset.card_singleton]
    norm_num
  | @collapse Δ Δ' σ τ hpair hfaces _ ih =>
    obtain ⟨hσmem, hτmem, _, hστ, hdiff1, _⟩ := hpair
    have hτcard : τ.card = σ.card + 1 := by
      have := Finset.card_sdiff_add_card_eq_card hστ.subset
      omega
    have hσin : σ ∈ Δ.faces.erase τ := Finset.mem_erase.2 ⟨hστ.ne, hσmem⟩
    have hsum1 : Δ.reducedEulerChar =
        (-1 : ℤ) ^ τ.card + ∑ η ∈ Δ.faces.erase τ, (-1 : ℤ) ^ η.card := by
      unfold reducedEulerChar
      exact (Finset.add_sum_erase Δ.faces (fun η => (-1 : ℤ) ^ η.card) hτmem).symm
    have hsum2 : ∑ η ∈ Δ.faces.erase τ, (-1 : ℤ) ^ η.card =
        (-1 : ℤ) ^ σ.card + Δ'.reducedEulerChar := by
      unfold reducedEulerChar
      rw [hfaces]
      exact (Finset.add_sum_erase (Δ.faces.erase τ) (fun η => (-1 : ℤ) ^ η.card) hσin).symm
    rw [hsum1, hsum2, ih, hτcard, pow_succ]
    ring

/-- Every Whitehead-collapsible complex has all reduced Betti numbers equal to `0` over every
field `K`. -/
theorem WhiteheadCollapsible.reducedBetti_eq_zero (K : Type*) [Field K] [LinearOrder ι]
    {Δ : AbstractSimplicialComplex ι} (h : Δ.WhiteheadCollapsible) (k : ℕ) :
    Δ.reducedBetti K k = 0 := by
  induction h with
  | vertex v₀ =>
    let V : AbstractSimplicialComplex ι := ⟨{∅, {v₀}}, Finset.mem_insert_self ∅ {{v₀}},
      fun {σ τ} hτ hστ => by
        rcases Finset.mem_insert.1 hτ with rfl | hτ'
        · rw [Finset.subset_empty.1 hστ]; exact Finset.mem_insert_self ∅ _
        · rw [Finset.mem_singleton.1 hτ'] at hστ
          rcases Finset.subset_singleton_iff.1 hστ with rfl | rfl
          · exact Finset.mem_insert_self ∅ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    cases k with
    | zero =>
      unfold reducedBetti
      have hk1 : V.kFaces 1 = {{v₀}} := by
        ext η
        simp only [kFaces, V, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hcard⟩
          · simp only [Finset.card_empty] at hcard; omega
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, Finset.card_singleton v₀⟩
      have hk0 : V.kFaces 0 = {∅} := by
        ext η
        simp only [kFaces, V, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hcard⟩
          · rfl
          · simp only [Finset.card_singleton] at hcard; omega
        · rintro rfl
          exact ⟨Or.inl rfl, Finset.card_empty⟩
      have hrank0 : 1 ≤ (V.boundaryMatrix K 0).rank := by
        let r0 : V.kFaces 0 := ⟨∅, hk0.symm ▸ Finset.mem_singleton_self ∅⟩
        let c0 : V.kFaces 1 := ⟨{v₀}, hk1.symm ▸ Finset.mem_singleton_self {v₀}⟩
        have hnz : V.boundaryMatrix K 0 ≠ 0 := by
          intro h0
          have hentry := congrFun (congrFun h0 r0) c0
          simp only [Matrix.zero_apply, boundaryMatrix, Matrix.of_apply, r0, c0] at hentry
          have hne : boundarySign K (∅ : Finset ι) {v₀} ≠ 0 :=
            boundarySign_ne_zero_of_sdiff_card_one (Finset.empty_subset {v₀})
              (by simp only [Finset.sdiff_empty, Finset.card_singleton])
          exact hne hentry
        by_contra hlt
        have hr0 : (V.boundaryMatrix K 0).rank = 0 := by omega
        rw [← Matrix.finrank_span_range_col] at hr0
        have hbot := Submodule.finrank_eq_zero.1 hr0
        have hcol0 : (V.boundaryMatrix K 0).col c0 = 0 := by
          have hmem : (V.boundaryMatrix K 0).col c0 ∈
              Submodule.span K (Set.range (V.boundaryMatrix K 0).col) :=
            Submodule.subset_span ⟨c0, rfl⟩
          rw [hbot] at hmem
          exact (Submodule.mem_bot K).1 hmem
        have hentry := congrFun hcol0 r0
        simp only [Matrix.col_apply, Pi.zero_apply, boundaryMatrix, Matrix.of_apply,
          r0, c0] at hentry
        exact boundarySign_ne_zero_of_sdiff_card_one (Finset.empty_subset {v₀})
          (by simp only [Finset.sdiff_empty, Finset.card_singleton]) hentry
      change (V.kFaces 1).card - (V.boundaryMatrix K 0).rank - (V.boundaryMatrix K 1).rank = 0
      rw [congrArg Finset.card hk1, Finset.card_singleton]
      omega
    | succ k =>
      unfold reducedBetti
      have hke : V.kFaces (k + 2) = ∅ := by
        ext η
        simp only [kFaces, V, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl)
        · simp only [Finset.card_empty]; omega
        · simp only [Finset.card_singleton]; omega
      change (V.kFaces (k + 2)).card - (V.boundaryMatrix K (k + 1)).rank -
        (V.boundaryMatrix K (k + 2)).rank = 0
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
  have hkFaces : ∀ m : ℕ, (Δ.map f.toEmbedding).kFaces m =
      (Δ.kFaces m).map ⟨Finset.map f.toEmbedding, Finset.map_injective f.toEmbedding⟩ := by
    intro m
    ext η
    simp only [kFaces, map, Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨σ, hσ, rfl⟩, hcard⟩
      exact ⟨σ, ⟨hσ, by rw [Finset.card_map] at hcard; exact hcard⟩, rfl⟩
    · rintro ⟨σ, ⟨hσ, hcard⟩, rfl⟩
      exact ⟨⟨σ, hσ, rfl⟩, by rw [Finset.card_map]; exact hcard⟩
  have hrank : ∀ m : ℕ, ((Δ.map f.toEmbedding).boundaryMatrix K m).rank =
      (Δ.boundaryMatrix K m).rank := by
    intro m
    let toMap (j : ℕ) (σ : Δ.kFaces j) : (Δ.map f.toEmbedding).kFaces j :=
      ⟨σ.val.map f.toEmbedding, by
        rw [hkFaces j]
        exact Finset.mem_map.2 ⟨σ.val, σ.property, rfl⟩⟩
    have hbij (j : ℕ) : Function.Bijective (toMap j) := by
      refine ⟨fun σ₁ σ₂ h =>
          Subtype.ext (Finset.map_injective f.toEmbedding (congrArg Subtype.val h)),
        fun τ => ?_⟩
      have hτ : τ.val ∈ (Δ.kFaces j).map
          ⟨Finset.map f.toEmbedding, Finset.map_injective f.toEmbedding⟩ := by
        rw [← hkFaces j]; exact τ.property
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
      have hsub_iff : τ.val.map f.toEmbedding ⊆ σ.val.map f.toEmbedding ↔ τ.val ⊆ σ.val :=
        Finset.map_subset_map
      have hsdiff_eq : σ.val.map f.toEmbedding \ τ.val.map f.toEmbedding =
          (σ.val \ τ.val).map f.toEmbedding := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_map]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
          exact ⟨u, ⟨hu, fun hut => hnot ⟨u, hut, rfl⟩⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hnut⟩, rfl⟩
          exact ⟨⟨u, hu, rfl⟩, fun ⟨v, hv, hfv⟩ => hnut (f.injective hfv ▸ hv)⟩
      have hcond : (τ.val.map f.toEmbedding ⊆ σ.val.map f.toEmbedding ∧
          (σ.val.map f.toEmbedding \ τ.val.map f.toEmbedding).card = 1) ↔
          (τ.val ⊆ σ.val ∧ (σ.val \ τ.val).card = 1) := by
        rw [hsub_iff, hsdiff_eq, Finset.card_map]
      by_cases h : τ.val ⊆ σ.val ∧ (σ.val \ τ.val).card = 1
      · have h1 := hcond.2 h
        rw [ite_eq_left_iff.2 (fun hn => absurd h1 hn),
          ite_eq_left_iff.2 (fun hn => absurd h hn), hsdiff_eq, Finset.sum_map]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hfilt : (σ.val.map f.toEmbedding).filter (fun u => u < f.toEmbedding v) =
            (σ.val.filter (fun u => u < v)).map f.toEmbedding := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_map]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, hlt⟩
            exact ⟨u, ⟨hu, f.lt_iff_lt.1 hlt⟩, rfl⟩
          · rintro ⟨u, ⟨hu, hlt⟩, rfl⟩
            exact ⟨⟨u, hu, rfl⟩, f.lt_iff_lt.2 hlt⟩
        rw [hfilt, Finset.card_map]
      · have h1 : ¬ (τ.val.map f.toEmbedding ⊆ σ.val.map f.toEmbedding ∧
            (σ.val.map f.toEmbedding \ τ.val.map f.toEmbedding).card = 1) :=
          fun h' => h (hcond.1 h')
        rw [ite_eq_right_iff.2 (fun hp => absurd hp h1),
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
  have hcard_smul : ∀ (g : P) (σ : Finset ι), (σ.image (g • ·)).card = σ.card := fun g σ =>
    Finset.card_image_of_injective σ (MulAction.injective g)
  let evenFaces : Finset (Finset ι) := Δ.faces.filter fun σ => Even σ.card
  let oddFaces : Finset (Finset ι) := Δ.faces.filter fun σ => ¬ Even σ.card
  let _ : MulAction P evenFaces :=
    { smul := fun g σ => ⟨σ.val.image (g • ·), Finset.mem_filter.2
        ⟨hinv g σ.val (Finset.mem_filter.1 σ.property).1,
          by rw [hcard_smul]; exact (Finset.mem_filter.1 σ.property).2⟩⟩
      one_smul := fun σ => Subtype.ext <| by
        ext x
        change x ∈ σ.val.image ((1 : P) • ·) ↔ x ∈ σ.val
        simp only [Finset.mem_image, one_smul, exists_eq_right]
      mul_smul := fun g h σ => Subtype.ext <| by
        ext x
        change x ∈ σ.val.image ((g * h) • ·) ↔ x ∈ (σ.val.image (h • ·)).image (g • ·)
        simp only [Finset.mem_image, mul_smul]
        exact ⟨fun ⟨a, ha, hga⟩ => ⟨h • a, ⟨a, ha, rfl⟩, hga⟩,
          fun ⟨b, ⟨a, ha, hab⟩, hgb⟩ => ⟨a, ha, by rw [hab, hgb]⟩⟩ }
  let _ : MulAction P oddFaces :=
    { smul := fun g σ => ⟨σ.val.image (g • ·), Finset.mem_filter.2
        ⟨hinv g σ.val (Finset.mem_filter.1 σ.property).1,
          by rw [hcard_smul]; exact (Finset.mem_filter.1 σ.property).2⟩⟩
      one_smul := fun σ => Subtype.ext <| by
        ext x
        change x ∈ σ.val.image ((1 : P) • ·) ↔ x ∈ σ.val
        simp only [Finset.mem_image, one_smul, exists_eq_right]
      mul_smul := fun g h σ => Subtype.ext <| by
        ext x
        change x ∈ σ.val.image ((g * h) • ·) ↔ x ∈ (σ.val.image (h • ·)).image (g • ·)
        simp only [Finset.mem_image, mul_smul]
        exact ⟨fun ⟨a, ha, hga⟩ => ⟨h • a, ⟨a, ha, rfl⟩, hga⟩,
          fun ⟨b, ⟨a, ha, hab⟩, hgb⟩ => ⟨a, ha, by rw [hab, hgb]⟩⟩ }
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
    let e0 : evenFaces := ⟨∅, Finset.mem_filter.2 ⟨Δ.empty_mem, by
      rw [Finset.card_empty]; exact ⟨0, rfl⟩⟩⟩
    have huniq : MulAction.fixedPoints P evenFaces = {e0} := by
      ext x
      simp only [MulAction.mem_fixedPoints, Set.mem_singleton_iff]
      constructor
      · intro hx
        apply Subtype.ext
        exact hfix_empty x.val (Finset.mem_filter.1 x.property).1
          (fun g => congrArg Subtype.val (hx g))
      · rintro rfl g
        apply Subtype.ext
        exact Finset.image_empty _
    rw [huniq, Nat.card_unique]
  have hodd_fix : Nat.card (MulAction.fixedPoints P oddFaces) = 0 := by
    have _ : IsEmpty (MulAction.fixedPoints P oddFaces) := by
      refine ⟨fun ⟨x, hx⟩ => ?_⟩
      have hx0 : x.val = ∅ := hfix_empty x.val (Finset.mem_filter.1 x.property).1
        (fun g => congrArg Subtype.val (hx g))
      have hne := (Finset.mem_filter.1 x.property).2
      rw [hx0, Finset.card_empty] at hne
      exact hne ⟨0, rfl⟩
    exact Nat.card_eq_zero.2 (Or.inl inferInstance)
  have hmod_even : evenFaces.card ≡ 1 [MOD p] := by
    have h := hP.card_modEq_card_fixedPoints (α := evenFaces)
    rw [heven_fix, Nat.card_eq_fintype_card, Fintype.card_coe] at h
    exact h
  have hmod_odd : oddFaces.card ≡ 0 [MOD p] := by
    have h := hP.card_modEq_card_fixedPoints (α := oddFaces)
    rw [hodd_fix, Nat.card_eq_fintype_card, Fintype.card_coe] at h
    exact h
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
        _ = -(oddFaces.card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    change (∑ σ ∈ evenFaces, (-1 : ℤ) ^ σ.card) + (∑ σ ∈ oddFaces, (-1 : ℤ) ^ σ.card) = _
    rw [h1, h2]
    ring
  rw [heuler]
  have hdvd1 : (p : ℤ) ∣ (evenFaces.card : ℤ) - 1 := by
    have h := Int.natCast_modEq_iff.2 hmod_even
    rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero] at h
    exact Int.dvd_of_emod_eq_zero (by simpa only [Nat.cast_one] using h)
  have hdvd2 : (p : ℤ) ∣ (oddFaces.card : ℤ) := by
    have h := Nat.dvd_of_mod_eq_zero hmod_odd
    exact Int.natCast_dvd_natCast.2 h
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

/-! ### Concrete zero-Euler-characteristic witness `wedgeCircleSphereComplex` -/

/-- Concrete 6-vertex complex `∂Δ²_{0,1,2} ∨₀ ∂Δ³_{0,3,4,5}`: wedge of a hollow triangle and a
hollow tetrahedron at vertex `0` (`20` faces: `1 + 6 + 9 + 4`). Its reduced Euler characteristic
vanishes (`χ̃ = 0`, hence top Fourier coefficient `0`), while `β̃₁ = β̃₂ = 1` over every field. -/
def wedgeCircleSphereComplex : AbstractSimplicialComplex (Fin 6) where
  faces := Finset.univ.powerset.filter fun σ =>
    (σ ⊆ ({0, 1, 2} : Finset (Fin 6)) ∧ σ.card ≤ 2) ∨
      (σ ⊆ ({0, 3, 4, 5} : Finset (Fin 6)) ∧ σ.card ≤ 3)
  empty_mem := by decide
  down_closed := fun {σ τ} hτ hστ => by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hτ ⊢
    rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hστ.trans h1, (Finset.card_le_card hστ).trans h2⟩
    · exact Or.inr ⟨hστ.trans h1, (Finset.card_le_card hστ).trans h2⟩

/-- `wedgeCircleSphereComplex` has reduced Euler characteristic `0`. -/
theorem wedgeCircleSphereComplex_reducedEulerChar :
    wedgeCircleSphereComplex.reducedEulerChar = 0 := by
  decide

/-- The Rivest–Vuillemin top Fourier coefficient of `wedgeCircleSphereComplex.outsideIndicator`
vanishes identically. -/
theorem wedgeCircleSphereComplex_fourierCoeff_univ :
    BitString.fourierCoeff
      (fun x => BitString.signVal (wedgeCircleSphereComplex.outsideIndicator x)) Finset.univ = 0 :=
  fourierCoeff_univ_outsideIndicator_eq_zero_of_reducedEulerChar_eq_zero
    wedgeCircleSphereComplex_reducedEulerChar

private theorem wedge_rank_0 (K : Type*) [Field K] :
    (wedgeCircleSphereComplex.boundaryMatrix K 0).rank = 1 := by
  have hk0 : (wedgeCircleSphereComplex.kFaces 0).card = 1 := by decide
  have hle : (wedgeCircleSphereComplex.boundaryMatrix K 0).rank ≤ 1 := by
    have h := Matrix.rank_le_card_height (wedgeCircleSphereComplex.boundaryMatrix K 0)
    rw [Fintype.card_coe, hk0] at h
    exact h
  have hge : 1 ≤ (wedgeCircleSphereComplex.boundaryMatrix K 0).rank := by
    let r0 : Fin 1 → wedgeCircleSphereComplex.kFaces 0 := fun _ => ⟨∅, by decide⟩
    let c0 : Fin 1 → wedgeCircleSphereComplex.kFaces 1 := fun _ => ⟨{0}, by decide⟩
    have hsub : (wedgeCircleSphereComplex.boundaryMatrix K 0).submatrix r0 c0 = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp only [Matrix.submatrix_apply, boundaryMatrix, Matrix.of_apply,
        Matrix.one_apply_eq, r0, c0]
      rw [show ({0} : Finset (Fin 6)) = insert (0 : Fin 6) ∅ from rfl,
        boundarySign_insert (Finset.notMem_empty 0)]
      simp only [Finset.filter_empty, Finset.card_empty, pow_zero]
    have h1 : ((wedgeCircleSphereComplex.boundaryMatrix K 0).submatrix r0 c0).rank = 1 := by
      rw [hsub, Matrix.rank_one, Fintype.card_fin]
    exact h1.symm.le.trans (Matrix.rank_submatrix_le _ r0 c0)
  omega

private theorem wedge_rank_1 (K : Type*) [Field K] :
    (wedgeCircleSphereComplex.boundaryMatrix K 1).rank = 5 := by
  have hk1 : (wedgeCircleSphereComplex.kFaces 1).card = 6 := by decide
  have hle : (wedgeCircleSphereComplex.boundaryMatrix K 1).rank ≤ 5 := by
    have h := wedgeCircleSphereComplex.rank_boundaryMatrix_add_succ_le K 0
    change (wedgeCircleSphereComplex.boundaryMatrix K 0).rank +
      (wedgeCircleSphereComplex.boundaryMatrix K 1).rank ≤
      (wedgeCircleSphereComplex.kFaces 1).card at h
    rw [wedge_rank_0 K, hk1] at h
    omega
  have hge : 5 ≤ (wedgeCircleSphereComplex.boundaryMatrix K 1).rank := by
    let r : Fin 5 → wedgeCircleSphereComplex.kFaces 1 := fun i =>
      ⟨{i.succ}, by fin_cases i <;> decide⟩
    let c : Fin 5 → wedgeCircleSphereComplex.kFaces 2 := fun j =>
      ⟨{0, j.succ}, by fin_cases j <;> decide⟩
    have hsub : (wedgeCircleSphereComplex.boundaryMatrix K 1).submatrix r c = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, boundaryMatrix, Matrix.of_apply, r, c]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq]
        have hne0 : (0 : Fin 6) ∉ ({i.succ} : Finset (Fin 6)) := by
          simp only [Finset.mem_singleton]
          exact (Fin.succ_ne_zero i).symm
        rw [boundarySign_insert hne0]
        have hfilt : ({i.succ} : Finset (Fin 6)).filter (fun u => u < 0) = ∅ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and]
          intro _
          exact Fin.not_lt_zero u
        rw [hfilt, Finset.card_empty, pow_zero]
      · rw [Matrix.one_apply_ne hij]
        apply boundarySign_eq_zero_of_not_subset
        intro hsub'
        have hmem : i.succ ∈ ({0, j.succ} : Finset (Fin 6)) :=
          hsub' (Finset.mem_singleton_self i.succ)
        rcases Finset.mem_insert.1 hmem with h0 | h1
        · exact Fin.succ_ne_zero i h0
        · exact hij (Fin.succ_injective _ (Finset.mem_singleton.1 h1))
    have h5 : ((wedgeCircleSphereComplex.boundaryMatrix K 1).submatrix r c).rank = 5 := by
      rw [hsub, Matrix.rank_one, Fintype.card_fin]
    exact h5.symm.le.trans (Matrix.rank_submatrix_le _ r c)
  omega

private theorem wedge_rank_2 (K : Type*) [Field K] :
    (wedgeCircleSphereComplex.boundaryMatrix K 2).rank = 3 := by
  have hk3 : (wedgeCircleSphereComplex.kFaces 3).card = 4 := by decide
  have hge : 3 ≤ (wedgeCircleSphereComplex.boundaryMatrix K 2).rank := by
    let r : Fin 3 → wedgeCircleSphereComplex.kFaces 2 := fun i =>
      match i with
      | ⟨0, _⟩ => ⟨{3, 4}, by decide⟩
      | ⟨1, _⟩ => ⟨{3, 5}, by decide⟩
      | ⟨2, _⟩ => ⟨{4, 5}, by decide⟩
    let c : Fin 3 → wedgeCircleSphereComplex.kFaces 3 := fun j =>
      match j with
      | ⟨0, _⟩ => ⟨{0, 3, 4}, by decide⟩
      | ⟨1, _⟩ => ⟨{0, 3, 5}, by decide⟩
      | ⟨2, _⟩ => ⟨{0, 4, 5}, by decide⟩
    have hsub : (wedgeCircleSphereComplex.boundaryMatrix K 2).submatrix r c = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.submatrix_apply, boundaryMatrix, Matrix.of_apply, r, c]
      · rw [Matrix.one_apply_eq,
          boundarySign_insert (by decide : (0 : Fin 6) ∉ ({3, 4} : Finset (Fin 6)))]
        have hf : (({3, 4} : Finset (Fin 6)).filter fun u => u < 0) = ∅ := by decide
        rw [hf, Finset.card_empty, pow_zero]
      · rw [Matrix.one_apply_ne (by decide)]
        exact boundarySign_eq_zero_of_not_subset (by decide)
      · rw [Matrix.one_apply_ne (by decide)]
        exact boundarySign_eq_zero_of_not_subset (by decide)
      · rw [Matrix.one_apply_ne (by decide)]
        exact boundarySign_eq_zero_of_not_subset (by decide)
      · rw [Matrix.one_apply_eq,
          boundarySign_insert (by decide : (0 : Fin 6) ∉ ({3, 5} : Finset (Fin 6)))]
        have hf : (({3, 5} : Finset (Fin 6)).filter fun u => u < 0) = ∅ := by decide
        rw [hf, Finset.card_empty, pow_zero]
      · rw [Matrix.one_apply_ne (by decide)]
        exact boundarySign_eq_zero_of_not_subset (by decide)
      · rw [Matrix.one_apply_ne (by decide)]
        exact boundarySign_eq_zero_of_not_subset (by decide)
      · rw [Matrix.one_apply_ne (by decide)]
        exact boundarySign_eq_zero_of_not_subset (by decide)
      · rw [Matrix.one_apply_eq,
          boundarySign_insert (by decide : (0 : Fin 6) ∉ ({4, 5} : Finset (Fin 6)))]
        have hf : (({4, 5} : Finset (Fin 6)).filter fun u => u < 0) = ∅ := by decide
        rw [hf, Finset.card_empty, pow_zero]
    have h3 : ((wedgeCircleSphereComplex.boundaryMatrix K 2).submatrix r c).rank = 3 := by
      rw [hsub, Matrix.rank_one, Fintype.card_fin]
    exact h3.symm.le.trans (Matrix.rank_submatrix_le _ r c)
  -- Upper bound `rank(∂₂) ≤ 3` via the explicit 2-cycle of the hollow tetrahedron `∂Δ³_{0,3,4,5}`.
  have hle : (wedgeCircleSphereComplex.boundaryMatrix K 2).rank ≤ 3 := by
    let f0 : wedgeCircleSphereComplex.kFaces 3 := ⟨{3, 4, 5}, by decide⟩
    let f1 : wedgeCircleSphereComplex.kFaces 3 := ⟨{0, 4, 5}, by decide⟩
    let f2 : wedgeCircleSphereComplex.kFaces 3 := ⟨{0, 3, 5}, by decide⟩
    let f3 : wedgeCircleSphereComplex.kFaces 3 := ⟨{0, 3, 4}, by decide⟩
    let v : wedgeCircleSphereComplex.kFaces 3 → K := fun σ =>
      if σ = f0 then 1 else if σ = f1 then -1 else if σ = f2 then 1 else -1
    have hv_ne : v ≠ 0 := by
      intro h0
      have hv0 := congrFun h0 f0
      simp only [v, ↓reduceIte, Pi.zero_apply, one_ne_zero] at hv0
    have hv_ker : (wedgeCircleSphereComplex.boundaryMatrix K 2).mulVecLin v = 0 := by
      ext e
      change ∑ σ : wedgeCircleSphereComplex.kFaces 3,
        boundarySign K e.val σ.val * v σ = 0
      have huniv : (Finset.univ : Finset (wedgeCircleSphereComplex.kFaces 3)) =
          {f0, f1, f2, f3} := by decide
      rw [huniv]
      have h01 : f0 ≠ f1 := by decide
      have h02 : f0 ≠ f2 := by decide
      have h03 : f0 ≠ f3 := by decide
      have h12 : f1 ≠ f2 := by decide
      have h13 : f1 ≠ f3 := by decide
      have h23 : f2 ≠ f3 := by decide
      have hm0 : f0 ∉ ({f1, f2, f3} : Finset (wedgeCircleSphereComplex.kFaces 3)) := by decide
      have hm1 : f1 ∉ ({f2, f3} : Finset (wedgeCircleSphereComplex.kFaces 3)) := by decide
      have hm2 : f2 ∉ ({f3} : Finset (wedgeCircleSphereComplex.kFaces 3)) := by decide
      rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton]
      have hv0 : v f0 = 1 := by simp only [v, ↓reduceIte]
      have hv1 : v f1 = -1 := by simp only [v, h01.symm, ↓reduceIte]
      have hv2 : v f2 = 1 := by simp only [v, h02.symm, h12.symm, ↓reduceIte]
      have hv3 : v f3 = -1 := by simp only [v, h03.symm, h13.symm, h23.symm, ↓reduceIte]
      rw [hv0, hv1, hv2, hv3]
      -- Case-split over all 9 edges of `wedgeCircleSphereComplex`.
      have he_all : ∀ s ∈ wedgeCircleSphereComplex.kFaces 2,
          s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} ∨
          s = {0, 3} ∨ s = {0, 4} ∨ s = {0, 5} ∨
          s = {3, 4} ∨ s = {3, 5} ∨ s = {4, 5} := by decide
      have he_cases := he_all e.val e.property
      rcases he_cases with h | h | h | h | h | h | h | h | h <;> rw [h]
      · have h0 : boundarySign K ({0, 1} : Finset (Fin 6)) f0.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h1 : boundarySign K ({0, 1} : Finset (Fin 6)) f1.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h2 : boundarySign K ({0, 1} : Finset (Fin 6)) f2.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h3 : boundarySign K ({0, 1} : Finset (Fin 6)) f3.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        rw [h0, h1, h2, h3]; ring
      · have h0 : boundarySign K ({0, 2} : Finset (Fin 6)) f0.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h1 : boundarySign K ({0, 2} : Finset (Fin 6)) f1.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h2 : boundarySign K ({0, 2} : Finset (Fin 6)) f2.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h3 : boundarySign K ({0, 2} : Finset (Fin 6)) f3.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        rw [h0, h1, h2, h3]; ring
      · have h0 : boundarySign K ({1, 2} : Finset (Fin 6)) f0.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h1 : boundarySign K ({1, 2} : Finset (Fin 6)) f1.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h2 : boundarySign K ({1, 2} : Finset (Fin 6)) f2.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h3 : boundarySign K ({1, 2} : Finset (Fin 6)) f3.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        rw [h0, h1, h2, h3]; ring
      · -- `{0, 3}` lies in `f2` (sign `+1`) and `f3` (sign `+1`).
        have h0 : boundarySign K ({0, 3} : Finset (Fin 6)) f0.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h1 : boundarySign K ({0, 3} : Finset (Fin 6)) f1.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h2 : boundarySign K ({0, 3} : Finset (Fin 6)) f2.val = 1 := by
          have heq : f2.val = insert (5 : Fin 6) {0, 3} := by decide
          rw [heq, boundarySign_insert (by decide)]
          have hf : (({0, 3} : Finset (Fin 6)).filter fun u => u < 5).card = 2 := by decide
          rw [hf]; norm_num
        have h3 : boundarySign K ({0, 3} : Finset (Fin 6)) f3.val = 1 := by
          have heq : f3.val = insert (4 : Fin 6) {0, 3} := by decide
          rw [heq, boundarySign_insert (by decide)]
          have hf : (({0, 3} : Finset (Fin 6)).filter fun u => u < 4).card = 2 := by decide
          rw [hf]; norm_num
        rw [h0, h1, h2, h3]; ring
      · -- `{0, 4}` lies in `f1` (sign `+1`) and `f3` (sign `-1`).
        have h0 : boundarySign K ({0, 4} : Finset (Fin 6)) f0.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h1 : boundarySign K ({0, 4} : Finset (Fin 6)) f1.val = 1 := by
          have heq : f1.val = insert (5 : Fin 6) {0, 4} := by decide
          rw [heq, boundarySign_insert (by decide)]
          have hf : (({0, 4} : Finset (Fin 6)).filter fun u => u < 5).card = 2 := by decide
          rw [hf]; norm_num
        have h2 : boundarySign K ({0, 4} : Finset (Fin 6)) f2.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h3 : boundarySign K ({0, 4} : Finset (Fin 6)) f3.val = -1 := by
          have heq : f3.val = insert (3 : Fin 6) {0, 4} := by decide
          rw [heq, boundarySign_insert (by decide)]
          have hf : (({0, 4} : Finset (Fin 6)).filter fun u => u < 3).card = 1 := by decide
          rw [hf]; norm_num
        rw [h0, h1, h2, h3]; ring
      · -- `{0, 5}` lies in `f1` (sign `-1`) and `f2` (sign `-1`).
        have h0 : boundarySign K ({0, 5} : Finset (Fin 6)) f0.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h1 : boundarySign K ({0, 5} : Finset (Fin 6)) f1.val = -1 := by
          have heq : f1.val = insert (4 : Fin 6) {0, 5} := by decide
          rw [heq, boundarySign_insert (by decide)]
          have hf : (({0, 5} : Finset (Fin 6)).filter fun u => u < 4).card = 1 := by decide
          rw [hf]; norm_num
        have h2 : boundarySign K ({0, 5} : Finset (Fin 6)) f2.val = -1 := by
          have heq : f2.val = insert (3 : Fin 6) {0, 5} := by decide
          rw [heq, boundarySign_insert (by decide)]
          have hf : (({0, 5} : Finset (Fin 6)).filter fun u => u < 3).card = 1 := by decide
          rw [hf]; norm_num
        have h3 : boundarySign K ({0, 5} : Finset (Fin 6)) f3.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        rw [h0, h1, h2, h3]; ring
      · -- `{3, 4}` lies in `f0` (sign `+1`) and `f3` (sign `+1`).
        have h0 : boundarySign K ({3, 4} : Finset (Fin 6)) f0.val = 1 := by
          have heq : f0.val = insert (5 : Fin 6) {3, 4} := by decide
          rw [heq, boundarySign_insert (by decide)]
          have hf : (({3, 4} : Finset (Fin 6)).filter fun u => u < 5).card = 2 := by decide
          rw [hf]; norm_num
        have h1 : boundarySign K ({3, 4} : Finset (Fin 6)) f1.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h2 : boundarySign K ({3, 4} : Finset (Fin 6)) f2.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h3 : boundarySign K ({3, 4} : Finset (Fin 6)) f3.val = 1 := by
          have heq : f3.val = insert (0 : Fin 6) {3, 4} := by decide
          rw [heq, boundarySign_insert (by decide)]
          have hf : (({3, 4} : Finset (Fin 6)).filter fun u => u < 0).card = 0 := by decide
          rw [hf]; norm_num
        rw [h0, h1, h2, h3]; ring
      · -- `{3, 5}` lies in `f0` (sign `-1`) and `f2` (sign `+1`).
        have h0 : boundarySign K ({3, 5} : Finset (Fin 6)) f0.val = -1 := by
          have heq : f0.val = insert (4 : Fin 6) {3, 5} := by decide
          rw [heq, boundarySign_insert (by decide)]
          have hf : (({3, 5} : Finset (Fin 6)).filter fun u => u < 4).card = 1 := by decide
          rw [hf]; norm_num
        have h1 : boundarySign K ({3, 5} : Finset (Fin 6)) f1.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h2 : boundarySign K ({3, 5} : Finset (Fin 6)) f2.val = 1 := by
          have heq : f2.val = insert (0 : Fin 6) {3, 5} := by decide
          rw [heq, boundarySign_insert (by decide)]
          have hf : (({3, 5} : Finset (Fin 6)).filter fun u => u < 0).card = 0 := by decide
          rw [hf]; norm_num
        have h3 : boundarySign K ({3, 5} : Finset (Fin 6)) f3.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        rw [h0, h1, h2, h3]; ring
      · -- `{4, 5}` lies in `f0` (sign `+1`) and `f1` (sign `+1`).
        have h0 : boundarySign K ({4, 5} : Finset (Fin 6)) f0.val = 1 := by
          have heq : f0.val = insert (3 : Fin 6) {4, 5} := by decide
          rw [heq, boundarySign_insert (by decide)]
          have hf : (({4, 5} : Finset (Fin 6)).filter fun u => u < 3).card = 0 := by decide
          rw [hf]; norm_num
        have h1 : boundarySign K ({4, 5} : Finset (Fin 6)) f1.val = 1 := by
          have heq : f1.val = insert (0 : Fin 6) {4, 5} := by decide
          rw [heq, boundarySign_insert (by decide)]
          have hf : (({4, 5} : Finset (Fin 6)).filter fun u => u < 0).card = 0 := by decide
          rw [hf]; norm_num
        have h2 : boundarySign K ({4, 5} : Finset (Fin 6)) f2.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        have h3 : boundarySign K ({4, 5} : Finset (Fin 6)) f3.val = 0 :=
          boundarySign_eq_zero_of_not_subset (by decide)
        rw [h0, h1, h2, h3]; ring
    have hker_pos : 1 ≤ Module.finrank K
        (LinearMap.ker (wedgeCircleSphereComplex.boundaryMatrix K 2).mulVecLin) := by
      have hspan_le : Submodule.span K ({v} : Set (wedgeCircleSphereComplex.kFaces 3 → K)) ≤
          LinearMap.ker (wedgeCircleSphereComplex.boundaryMatrix K 2).mulVecLin := by
        refine Submodule.span_le.2 ?_
        rintro u hu
        rw [Set.mem_singleton_iff] at hu
        change (wedgeCircleSphereComplex.boundaryMatrix K 2).mulVecLin u = 0
        rw [hu]
        exact hv_ker
      have h1 : Module.finrank K (Submodule.span K ({v} : Set _)) = 1 :=
        finrank_span_singleton hv_ne
      exact h1.symm.le.trans (Submodule.finrank_mono hspan_le)
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (wedgeCircleSphereComplex.boundaryMatrix K 2).mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      hk3] at hrn
    omega
  omega

private theorem wedge_rank_3 (K : Type*) [Field K] :
    (wedgeCircleSphereComplex.boundaryMatrix K 3).rank = 0 := by
  have hk4 : (wedgeCircleSphereComplex.kFaces 4).card = 0 := by decide
  have hle := Matrix.rank_le_card_width (wedgeCircleSphereComplex.boundaryMatrix K 3)
  rw [Fintype.card_coe, hk4] at hle
  omega

/-- `wedgeCircleSphereComplex` has `β̃₀ = 0` over every field `K`. -/
theorem wedgeCircleSphereComplex_reducedBetti_zero (K : Type*) [Field K] :
    wedgeCircleSphereComplex.reducedBetti K 0 = 0 := by
  unfold reducedBetti
  have hk1 : (wedgeCircleSphereComplex.kFaces 1).card = 6 := by decide
  rw [hk1, wedge_rank_0 K, wedge_rank_1 K]

/-- `wedgeCircleSphereComplex` has `β̃₁ = 1` over every field `K`. -/
theorem wedgeCircleSphereComplex_reducedBetti_one (K : Type*) [Field K] :
    wedgeCircleSphereComplex.reducedBetti K 1 = 1 := by
  unfold reducedBetti
  have hk2 : (wedgeCircleSphereComplex.kFaces 2).card = 9 := by decide
  rw [hk2, wedge_rank_1 K, wedge_rank_2 K]

/-- `wedgeCircleSphereComplex` has `β̃₂ = 1` over every field `K`. -/
theorem wedgeCircleSphereComplex_reducedBetti_two (K : Type*) [Field K] :
    wedgeCircleSphereComplex.reducedBetti K 2 = 1 := by
  unfold reducedBetti
  have hk3 : (wedgeCircleSphereComplex.kFaces 3).card = 4 := by decide
  rw [hk3, wedge_rank_2 K, wedge_rank_3 K]

/-- `wedgeCircleSphereComplex` is not Whitehead-collapsible (despite `χ̃ = 0`). -/
theorem not_whiteheadCollapsible_wedgeCircleSphereComplex :
    ¬ wedgeCircleSphereComplex.WhiteheadCollapsible :=
  not_whiteheadCollapsible_of_reducedBetti_pos ℚ
    (by rw [wedgeCircleSphereComplex_reducedBetti_one ℚ]; norm_num)

/-! ### Simplicial evasiveness: non-collapsibility implies full decision-tree complexity -/

private theorem whiteheadCollapsible_map {ι' : Type*} [DecidableEq ι']
    (f : ι' ↪ ι) {Δ : AbstractSimplicialComplex ι'} (h : Δ.WhiteheadCollapsible) :
    (Δ.map f).WhiteheadCollapsible := by
  induction h with
  | vertex v₀ =>
    have hfaces : (AbstractSimplicialComplex.map f
        ⟨{∅, {v₀}}, Finset.mem_insert_self ∅ {{v₀}}, fun {σ τ} hτ hστ => by
          rcases Finset.mem_insert.1 hτ with rfl | hτ'
          · rw [Finset.subset_empty.1 hστ]; exact Finset.mem_insert_self ∅ _
          · rw [Finset.mem_singleton.1 hτ'] at hστ
            rcases Finset.subset_singleton_iff.1 hστ with rfl | rfl
            · exact Finset.mem_insert_self ∅ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩).faces =
        {∅, {f v₀}} := by
      ext η
      simp only [map, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨σ, rfl | rfl, rfl⟩
        · exact Or.inl (Finset.map_empty f)
        · exact Or.inr (Finset.map_singleton f v₀)
      · rintro (rfl | rfl)
        · exact ⟨∅, Or.inl rfl, Finset.map_empty f⟩
        · exact ⟨{v₀}, Or.inr rfl, Finset.map_singleton f v₀⟩
    have heq : AbstractSimplicialComplex.map f _ =
        ⟨{∅, {f v₀}}, Finset.mem_insert_self ∅ {{f v₀}}, fun {σ τ} hτ hστ => by
          rcases Finset.mem_insert.1 hτ with rfl | hτ'
          · rw [Finset.subset_empty.1 hστ]; exact Finset.mem_insert_self ∅ _
          · rw [Finset.mem_singleton.1 hτ'] at hστ
            rcases Finset.subset_singleton_iff.1 hστ with rfl | rfl
            · exact Finset.mem_insert_self ∅ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ :=
      AbstractSimplicialComplex.ext hfaces
    rw [heq]
    exact WhiteheadCollapsible.vertex (f v₀)
  | @collapse Δ Δ' σ τ hpair hfaces _ ih =>
    obtain ⟨hσmem, hτmem, hσne, hστ, hdiff1, huniq⟩ := hpair
    refine WhiteheadCollapsible.collapse (σ := σ.map f) (τ := τ.map f) ?_ ?_ ih
    · refine ⟨Finset.mem_map.2 ⟨σ, hσmem, rfl⟩, Finset.mem_map.2 ⟨τ, hτmem, rfl⟩,
        hσne.map (f := f), ?_, ?_, ?_⟩
      · exact Finset.ssubset_iff_subset_ne.2
          ⟨Finset.map_subset_map.2 hστ.subset,
            fun h => hστ.ne (Finset.map_injective f h)⟩
      · have hsdiff : τ.map f \ σ.map f = (τ \ σ).map f := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_map]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
            exact ⟨u, ⟨hu, fun hus => hnot ⟨u, hus, rfl⟩⟩, rfl⟩
          · rintro ⟨u, ⟨hu, hnus⟩, rfl⟩
            exact ⟨⟨u, hu, rfl⟩, fun ⟨v, hv, hfv⟩ => hnus (f.injective hfv ▸ hv)⟩
        rw [hsdiff, Finset.card_map, hdiff1]
      · intro η hη hση
        obtain ⟨η', hη', rfl⟩ := Finset.mem_map.1 hη
        have hση' : σ ⊂ η' := Finset.ssubset_iff_subset_ne.2
          ⟨Finset.map_subset_map.1 hση.subset, fun h => hση.ne (congrArg (Finset.map f) h)⟩
        rw [huniq η' hη' hση']
        rfl
    · ext η
      simp only [map, hfaces, Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨η', ⟨h1, h2, hη'⟩, rfl⟩
        exact ⟨fun h => h1 (Finset.map_injective f h),
          fun h => h2 (Finset.map_injective f h), η', hη', rfl⟩
      · rintro ⟨h1, h2, η', hη', rfl⟩
        exact ⟨η', ⟨fun h => h1 (congrArg (Finset.map f) h),
          fun h => h2 (congrArg (Finset.map f) h), hη'⟩, rfl⟩

/-- Any cone complex with apex `v` (`∀ σ ∈ Δ.faces, insert v σ ∈ Δ.faces`) is
Whitehead-collapsible. -/
private theorem whiteheadCollapsible_of_cone (v : ι) :
    ∀ n : ℕ, ∀ Δ : AbstractSimplicialComplex ι, Δ.faces.card = n →
      (∀ σ ∈ Δ.faces, insert v σ ∈ Δ.faces) → Δ.WhiteheadCollapsible := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Δ hcard hcone
    let nonV := Δ.faces.filter fun σ => v ∉ σ ∧ σ.Nonempty
    by_cases hne : nonV.Nonempty
    · obtain ⟨σ, hσin, hσmax⟩ := Finset.exists_max_image nonV Finset.card hne
      have hσmem : σ ∈ Δ.faces := (Finset.mem_filter.1 hσin).1
      have hvσ : v ∉ σ := (Finset.mem_filter.1 hσin).2.1
      have hσne : σ.Nonempty := (Finset.mem_filter.1 hσin).2.2
      let τ := insert v σ
      have hτmem : τ ∈ Δ.faces := hcone σ hσmem
      have hστ : σ ⊂ τ := Finset.ssubset_insert hvσ
      have hdiff1 : (τ \ σ).card = 1 := by
        have hsdiff : τ \ σ = {v} := by
          ext u
          simp only [τ, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun h => ⟨Or.inl h, h ▸ hvσ⟩⟩
        rw [hsdiff, Finset.card_singleton]
      have huniq : ∀ η ∈ Δ.faces, σ ⊂ η → η = τ := by
        intro η hη hση
        by_cases hvη : v ∈ η
        · let η' := η.erase v
          have hη'mem : η' ∈ Δ.faces := Δ.down_closed hη (Finset.erase_subset v η)
          have hση' : σ ⊆ η' := Finset.subset_erase.2 ⟨hση.subset, hvσ⟩
          have hη'in : η' ∈ nonV := Finset.mem_filter.2
            ⟨hη'mem, Finset.notMem_erase v η, Finset.Nonempty.mono hση' hσne⟩
          have hcle := hσmax η' hη'in
          have hceq : σ = η' := Finset.eq_of_subset_of_card_le hση' hcle
          calc η = insert v η' := (Finset.insert_erase hvη).symm
            _ = τ := congrArg (insert v) hceq.symm
        · have hηin : η ∈ nonV := Finset.mem_filter.2
            ⟨hη, hvη, Finset.Nonempty.mono hση.subset hσne⟩
          have hcle := hσmax η hηin
          have hclt := Finset.card_lt_card hση
          omega
      have hpair : Δ.IsFreeFacePair σ τ := ⟨hσmem, hτmem, hσne, hστ, hdiff1, huniq⟩
      let Δ' : AbstractSimplicialComplex ι :=
        { faces := (Δ.faces.erase τ).erase σ
          empty_mem := Finset.mem_erase.2 ⟨hσne.ne_empty.symm,
            Finset.mem_erase.2 ⟨(Finset.insert_nonempty v σ).ne_empty.symm, Δ.empty_mem⟩⟩
          down_closed := fun {α β} hβ hαβ => by
            have hβ1 := Finset.mem_erase.1 hβ
            have hβ2 := Finset.mem_erase.1 hβ1.2
            have hαmem : α ∈ Δ.faces := Δ.down_closed hβ2.2 hαβ
            refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hαmem⟩⟩
            · intro hασ
              subst hασ
              have hσβ : α ⊂ β := Finset.ssubset_iff_subset_ne.2 ⟨hαβ, fun h => hβ1.1 h.symm⟩
              exact hβ2.1 (huniq β hβ2.2 hσβ)
            · intro hατ
              subst hατ
              have hσβ : σ ⊂ β := Finset.ssubset_of_ssubset_of_subset hστ hαβ
              exact hβ2.1 (huniq β hβ2.2 hσβ) }
      have hcone' : ∀ α ∈ Δ'.faces, insert v α ∈ Δ'.faces := by
        intro α hα
        have hα1 := Finset.mem_erase.1 hα
        have hα2 := Finset.mem_erase.1 hα1.2
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hcone α hα2.2⟩⟩
        · intro heq
          exact hvσ (heq ▸ Finset.mem_insert_self v α)
        · intro heq
          by_cases hvα : v ∈ α
          · rw [Finset.insert_eq_of_mem hvα] at heq
            exact hα2.1 heq
          · have hαeq : α = σ := by
              have h1 := congrArg (fun s => Finset.erase s v) heq
              rw [Finset.erase_insert hvα, Finset.erase_insert hvσ] at h1
              exact h1
            exact hα1.1 hαeq
      have hσin_er : σ ∈ Δ.faces.erase τ := Finset.mem_erase.2 ⟨hστ.ne, hσmem⟩
      have hcard' : Δ'.faces.card < n := by
        have h1 : Δ'.faces.card + 1 = (Δ.faces.erase τ).card := Finset.card_erase_add_one hσin_er
        have h2 : (Δ.faces.erase τ).card + 1 = Δ.faces.card := Finset.card_erase_add_one hτmem
        omega
      exact WhiteheadCollapsible.collapse hpair rfl (ih Δ'.faces.card hcard' Δ' rfl hcone')
    · -- Only `∅` and `{v}` can lie in `Δ.faces`.
      have hfaces : Δ.faces = {∅, {v}} := by
        ext η
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hη
          by_cases hvη : v ∈ η
          · let η' := η.erase v
            have hη'mem : η' ∈ Δ.faces := Δ.down_closed hη (Finset.erase_subset v η)
            have hη'emp : η' = ∅ := by
              by_contra hne'
              exact hne ⟨η', Finset.mem_filter.2
                ⟨hη'mem, Finset.notMem_erase v η, Finset.ne_empty_iff_nonempty.1 hne'⟩⟩
            have hηv : η = {v} := by
              rw [← Finset.insert_erase hvη]
              change insert v η' = {v}
              rw [hη'emp]
              rfl
            exact Or.inr hηv
          · by_contra hnot
            push Not at hnot
            exact hne ⟨η, Finset.mem_filter.2 ⟨hη, hvη, hnot.1⟩⟩
        · rintro (rfl | rfl)
          · exact Δ.empty_mem
          · exact hcone ∅ Δ.empty_mem
      have heq : Δ = ⟨{∅, {v}}, Finset.mem_insert_self ∅ {{v}}, fun {σ τ} hτ hστ => by
          rcases Finset.mem_insert.1 hτ with rfl | hτ'
          · rw [Finset.subset_empty.1 hστ]; exact Finset.mem_insert_self ∅ _
          · rw [Finset.mem_singleton.1 hτ'] at hστ
            rcases Finset.subset_singleton_iff.1 hστ with rfl | rfl
            · exact Finset.mem_insert_self ∅ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ :=
        AbstractSimplicialComplex.ext hfaces
      rw [heq]
      exact WhiteheadCollapsible.vertex v

/-- Cone-gluing collapse lemma (Kahn, Saks, and Sturtevant, 1984, Prop. 2.1): if `D` is a complex
avoiding `v` and `L` is a collapsible subcomplex of `D`, then `D ∪ (v * L)` collapses onto `D`. -/
private theorem whiteheadCollapsible_union_cone_of_collapsible
    (v : ι) (D : AbstractSimplicialComplex ι)
    (hDv : ∀ σ ∈ D.faces, v ∉ σ) (hDcol : D.WhiteheadCollapsible)
    {L : AbstractSimplicialComplex {i : ι // i ≠ v}}
    (hLsub : ∀ σ ∈ L.faces, σ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ D.faces)
    (hLcol : L.WhiteheadCollapsible) :
    ∀ Δ : AbstractSimplicialComplex ι,
      Δ.faces = D.faces ∪
        L.faces.image (fun σ => insert v (σ.map ⟨Subtype.val, Subtype.val_injective⟩)) →
      Δ.WhiteheadCollapsible := by
  let emb : {i : ι // i ≠ v} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have hv_not_map : ∀ σ : Finset {i : ι // i ≠ v}, v ∉ σ.map emb := by
    intro σ hmem
    obtain ⟨u, _, hu⟩ := Finset.mem_map.1 hmem
    exact u.property hu
  induction hLcol with
  | vertex w =>
    intro Δ hΔfaces
    have hΔfaces' : Δ.faces = D.faces ∪ {{v}, {v, w.val}} := by
      rw [hΔfaces]
      congr 1
      ext η
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨σ, rfl | rfl, rfl⟩
        · exact Or.inl (by rw [Finset.map_empty]; rfl)
        · exact Or.inr (by simp only [Finset.map_singleton, Function.Embedding.coeFn_mk])
      · rintro (rfl | rfl)
        · exact ⟨∅, Or.inl rfl, by rw [Finset.map_empty]; rfl⟩
        · exact ⟨{w}, Or.inr rfl, by simp only [Finset.map_singleton, Function.Embedding.coeFn_mk]⟩
    have hv_ne_w : v ≠ w.val := w.property.symm
    have hpair : Δ.IsFreeFacePair {v} {v, w.val} := by
      refine ⟨?_, ?_, Finset.singleton_nonempty v, ?_, ?_, ?_⟩
      · rw [hΔfaces']; exact Finset.mem_union_right _ (Finset.mem_insert_self {v} _)
      · rw [hΔfaces']
        exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
        · intro u hu
          rw [Finset.mem_singleton.1 hu]
          exact Finset.mem_insert_self v _
        · intro heq
          have hwmem : w.val ∈ ({v} : Finset ι) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w.val)
          exact w.property (Finset.mem_singleton.1 hwmem)
      · have hsdiff : ({v, w.val} : Finset ι) \ {v} = {w.val} := by
          ext u
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2, fun h => ⟨Or.inr h, h ▸ w.property⟩⟩
        rw [hsdiff, Finset.card_singleton]
      · intro η hη hvη
        rw [hΔfaces'] at hη
        rcases Finset.mem_union.1 hη with hDη | hCη
        · exact absurd (hvη.subset (Finset.mem_singleton_self v)) (hDv η hDη)
        · rcases Finset.mem_insert.1 hCη with rfl | h2
          · exact absurd rfl hvη.ne
          · exact Finset.mem_singleton.1 h2
    have hD_er : D.faces = (Δ.faces.erase {v, w.val}).erase {v} := by
      ext η
      simp only [hΔfaces', Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hη
        refine ⟨fun h => hDv η hη (h ▸ Finset.mem_singleton_self v),
          fun h => hDv η hη (h ▸ Finset.mem_insert_self v _), Or.inl hη⟩
      · rintro ⟨h1, h2, hDη | rfl | rfl⟩
        · exact hDη
        · exact absurd rfl h1
        · exact absurd rfl h2
    exact WhiteheadCollapsible.collapse hpair hD_er hDcol
  | @collapse L L' σ τ hpairL hfacesL _ ih =>
    intro Δ hΔfaces
    obtain ⟨hσL, hτL, hσne, hστ, hdiff1, huniqL⟩ := hpairL
    let σ' := insert v (σ.map emb)
    let τ' := insert v (τ.map emb)
    have hpairΔ : Δ.IsFreeFacePair σ' τ' := by
      refine ⟨?_, ?_, Finset.insert_nonempty v _, ?_, ?_, ?_⟩
      · rw [hΔfaces]
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨σ, hσL, rfl⟩)
      · rw [hΔfaces]
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨τ, hτL, rfl⟩)
      · refine Finset.ssubset_iff_subset_ne.2
          ⟨Finset.insert_subset_insert v (Finset.map_subset_map.2 hστ.subset), ?_⟩
        intro heq
        have h1 := congrArg (fun s => Finset.erase s v) heq
        rw [Finset.erase_insert (hv_not_map σ), Finset.erase_insert (hv_not_map τ)] at h1
        exact hστ.ne (Finset.map_injective emb h1)
      · have hsdiff : τ' \ σ' = (τ \ σ).map emb := by
          ext x
          simp only [τ', σ', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_map]
          constructor
          · rintro ⟨rfl | ⟨u, hu, rfl⟩, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact ⟨u, ⟨hu, fun hus => hnot (Or.inr ⟨u, hus, rfl⟩)⟩, rfl⟩
          · rintro ⟨u, ⟨hu, hnus⟩, rfl⟩
            refine ⟨Or.inr ⟨u, hu, rfl⟩, ?_⟩
            rintro (heq | ⟨w, hw, hfw⟩)
            · exact u.property heq
            · exact hnus (emb.injective hfw ▸ hw)
        rw [hsdiff, Finset.card_map, hdiff1]
      · intro η hη hσ'η
        rw [hΔfaces] at hη
        rcases Finset.mem_union.1 hη with hDη | hCη
        · exact absurd (hσ'η.subset (Finset.mem_insert_self v _)) (hDv η hDη)
        · obtain ⟨η₀, hη₀L, rfl⟩ := Finset.mem_image.1 hCη
          have hση₀ : σ ⊂ η₀ := by
            refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
            · intro u hu
              have hmem : emb u ∈ insert v (η₀.map emb) :=
                hσ'η.subset (Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨u, hu, rfl⟩))
              rcases Finset.mem_insert.1 hmem with heq | hmap
              · exact absurd heq u.property
              · obtain ⟨w, hw, hfw⟩ := Finset.mem_map.1 hmap
                exact emb.injective hfw ▸ hw
            · intro heq
              subst heq
              exact hσ'η.ne rfl
          rw [huniqL η₀ hη₀L hση₀]
    have hL'sub : ∀ α ∈ L'.faces, α.map emb ∈ D.faces := by
      intro α hα
      rw [hfacesL] at hα
      exact hLsub α (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hα))
    let Δ' : AbstractSimplicialComplex ι :=
      { faces := D.faces ∪ L'.faces.image (fun α => insert v (α.map emb))
        empty_mem := Finset.mem_union_left _ D.empty_mem
        down_closed := fun {α β} hβ hαβ => by
          rcases Finset.mem_union.1 hβ with hDβ | hCβ
          · exact Finset.mem_union_left _ (D.down_closed hDβ hαβ)
          · obtain ⟨β₀, hβ₀L', rfl⟩ := Finset.mem_image.1 hCβ
            by_cases hvα : v ∈ α
            · let α₀ : Finset {i : ι // i ≠ v} :=
                β₀.filter fun u => u.val ∈ α
              have hα₀L' : α₀ ∈ L'.faces := L'.down_closed hβ₀L' (Finset.filter_subset _ _)
              have hαeq : α = insert v (α₀.map emb) := by
                ext x
                simp only [Finset.mem_insert, Finset.mem_map, α₀, Finset.mem_filter, emb,
                  Function.Embedding.coeFn_mk]
                constructor
                · intro hx
                  by_cases hxv : x = v
                  · exact Or.inl hxv
                  · have hxβ := hαβ hx
                    rcases Finset.mem_insert.1 hxβ with rfl | hmap
                    · exact absurd rfl hxv
                    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hmap
                      exact Or.inr ⟨u, ⟨hu, hx⟩, rfl⟩
                · rintro (rfl | ⟨u, ⟨_, huα⟩, rfl⟩)
                  · exact hvα
                  · exact huα
              exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨α₀, hα₀L', hαeq.symm⟩)
            · have hαsub : α ⊆ β₀.map emb := by
                intro x hx
                rcases Finset.mem_insert.1 (hαβ hx) with rfl | hmap
                · exact absurd hx hvα
                · exact hmap
              exact Finset.mem_union_left _ (D.down_closed (hL'sub β₀ hβ₀L') hαsub) }
    have hΔ'faces : Δ'.faces = (Δ.faces.erase τ').erase σ' := by
      ext η
      simp only [Δ', hΔfaces, hfacesL, Finset.mem_union, Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro (hDη | ⟨α, ⟨h1, h2, hαL⟩, rfl⟩)
        · refine ⟨fun h => hDv η hDη (h ▸ Finset.mem_insert_self v _),
            fun h => hDv η hDη (h ▸ Finset.mem_insert_self v _), Or.inl hDη⟩
        · refine ⟨?_, ?_, Or.inr ⟨α, hαL, rfl⟩⟩
          · intro heq
            have h := congrArg (fun s => Finset.erase s v) heq
            rw [Finset.erase_insert (hv_not_map α), Finset.erase_insert (hv_not_map σ)] at h
            exact h1 (Finset.map_injective emb h)
          · intro heq
            have h := congrArg (fun s => Finset.erase s v) heq
            rw [Finset.erase_insert (hv_not_map α), Finset.erase_insert (hv_not_map τ)] at h
            exact h2 (Finset.map_injective emb h)
      · rintro ⟨h1, h2, hDη | ⟨α, hαL, rfl⟩⟩
        · exact Or.inl hDη
        · refine Or.inr ⟨α, ⟨?_, ?_, hαL⟩, rfl⟩
          · intro heq; subst heq; exact h1 rfl
          · intro heq; subst heq; exact h2 rfl
    exact WhiteheadCollapsible.collapse hpairΔ hΔ'faces (ih hL'sub Δ' rfl)

/-- Restrict a decision tree on `ι` to `{i : ι // i ≠ v}` by fixing coordinate `v` to `b`. -/
private def restrictTreeAt (v : ι) (b : Bool) :
    Cslib.DecisionTree ι Bool → Cslib.DecisionTree {i : ι // i ≠ v} Bool
  | .leaf c => .leaf c
  | .node i t₀ t₁ =>
    if h : i = v then
      cond b (restrictTreeAt v b t₁) (restrictTreeAt v b t₀)
    else
      .node ⟨i, h⟩ (restrictTreeAt v b t₀) (restrictTreeAt v b t₁)

private def extendBit (v : ι) (b : Bool) (y : {i : ι // i ≠ v} → Bool) (i : ι) : Bool :=
  if h : i = v then b else y ⟨i, h⟩

private theorem eval_restrictTreeAt (v : ι) (b : Bool) (t : Cslib.DecisionTree ι Bool)
    (y : {i : ι // i ≠ v} → Bool) :
    (restrictTreeAt v b t).eval y = t.eval (extendBit v b y) := by
  induction t with
  | leaf c => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    unfold restrictTreeAt
    split_ifs with h
    · subst h
      simp only [Cslib.DecisionTree.eval_node, extendBit, ↓reduceDIte]
      cases b <;> simp only [Bool.cond_false, Bool.cond_true, ih₀, ih₁]
    · simp only [Cslib.DecisionTree.eval_node, extendBit, h, ↓reduceDIte]
      cases y ⟨i, h⟩ <;> simp only [Bool.cond_false, Bool.cond_true, ih₀, ih₁]

private theorem queries_restrictTreeAt_subset (v : ι) (b : Bool) (t : Cslib.DecisionTree ι Bool)
    (y : {i : ι // i ≠ v} → Bool) (u : {i : ι // i ≠ v})
    (hu : u ∈ (restrictTreeAt v b t).queries y) :
    u.val ∈ t.queries (extendBit v b y) := by
  induction t with
  | leaf c =>
    exact absurd hu (Finset.notMem_empty u)
  | node i t₀ t₁ ih₀ ih₁ =>
    unfold restrictTreeAt at hu
    split_ifs at hu with h
    · subst h
      simp only [Cslib.DecisionTree.queries_node, extendBit, ↓reduceDIte]
      refine Finset.mem_insert_of_mem ?_
      cases b
      · exact ih₀ hu
      · exact ih₁ hu
    · simp only [Cslib.DecisionTree.queries_node, Finset.mem_insert] at hu
      simp only [Cslib.DecisionTree.queries_node, extendBit, h, ↓reduceDIte, Finset.mem_insert]
      rcases hu with rfl | hrest
      · exact Or.inl rfl
      · refine Or.inr ?_
        cases hy : y ⟨i, h⟩
        · rw [hy, Bool.cond_false] at hrest
          exact ih₀ hrest
        · rw [hy, Bool.cond_true] at hrest
          exact ih₁ hrest

private theorem whiteheadCollapsible_of_forall_queries_ne_univ :
    ∀ n : ℕ, ∀ {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
      (Δ : AbstractSimplicialComplex ι), Fintype.card ι = n →
      ∀ t : Cslib.DecisionTree ι Bool, t.Computes Δ.outsideIndicator →
      (∀ x, t.queries x ≠ Finset.univ) → Δ.WhiteheadCollapsible := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ hne _ hcard
    have hpos := Fintype.card_pos (α := ι)
    omega
  | succ m ih =>
    intro ι _ _ hne Δ hcard t ht hnoall
    cases t with
    | leaf b =>
      -- Since `∅ ∈ Δ.faces`, `outsideIndicator (fun _ => false) = false`, so `b = false`.
      have hb0 : b = false := by
        have h0 := ht (fun _ => false)
        simp only [Cslib.DecisionTree.eval_leaf, outsideIndicator] at h0
        have hemp : BitString.supportEquiv (fun _ : ι => false) = ∅ := by
          ext i
          simp only [BitString.mem_supportEquiv, Finset.notMem_empty, Bool.false_eq_true]
        rw [hemp] at h0
        simp only [Δ.empty_mem, not_true_eq_false, decide_false] at h0
        exact h0
      have hall : ∀ σ : Finset ι, σ ∈ Δ.faces := by
        intro σ
        have hσ := ht (fun i => decide (i ∈ σ))
        simp only [Cslib.DecisionTree.eval_leaf, hb0, outsideIndicator] at hσ
        have hsupp : BitString.supportEquiv (fun i => decide (i ∈ σ)) = σ := by
          ext i
          simp only [BitString.mem_supportEquiv, decide_eq_true_eq]
        rw [hsupp] at hσ
        by_contra hnot
        simp only [hnot, not_false_eq_true, decide_true, Bool.false_eq_true] at hσ
      obtain ⟨v₀⟩ := hne
      exact whiteheadCollapsible_of_cone v₀ Δ.faces.card Δ rfl (fun σ _ => hall (insert v₀ σ))
    | node v t₀ t₁ =>
      cases m with
      | zero =>
        -- `Fintype.card ι = 1`, so querying `v` already queries `Finset.univ`.
        exfalso
        apply hnoall (fun _ => false)
        apply Finset.eq_univ_of_card
        have hvmem : v ∈ (Cslib.DecisionTree.node v t₀ t₁).queries (fun _ => false) :=
          Finset.mem_insert_self v _
        have h1 : 1 ≤ ((Cslib.DecisionTree.node v t₀ t₁).queries (fun _ => false)).card :=
          Finset.card_pos.2 ⟨v, hvmem⟩
        have hle := Finset.card_le_univ ((Cslib.DecisionTree.node v t₀ t₁).queries (fun _ => false))
        omega
      | succ m' =>
        let ι' := {i : ι // i ≠ v}
        let emb : ι' ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
        have hcard' : Fintype.card ι' = m' + 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
          omega
        have _ : Nonempty ι' := Fintype.card_pos_iff.1 (by omega)
        -- Deletion subcomplex `del_v(Δ)` on `ι'`.
        let del : AbstractSimplicialComplex ι' :=
          { faces := Finset.univ.powerset.filter fun A => A.map emb ∈ Δ.faces
            empty_mem := by
              simp only [Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset,
                Finset.map_empty, true_and]
              exact Δ.empty_mem
            down_closed := fun {A B} hB hAB => by
              simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
                at hB ⊢
              exact Δ.down_closed hB (Finset.map_subset_map.2 hAB) }
        have hsupp_ext_false : ∀ y : ι' → Bool,
            BitString.supportEquiv (extendBit v false y) = (BitString.supportEquiv y).map emb := by
          intro y
          ext i
          simp only [BitString.mem_supportEquiv, extendBit, Finset.mem_map, emb,
            Function.Embedding.coeFn_mk]
          by_cases h : i = v
          · simp only [h, ↓reduceDIte]
            constructor
            · intro hf; exact absurd hf Bool.false_ne_true
            · rintro ⟨u, _, hu⟩; exact absurd hu u.property
          · simp only [h, ↓reduceDIte]
            constructor
            · intro hy; exact ⟨⟨i, h⟩, hy, rfl⟩
            · rintro ⟨u, hu, rfl⟩; exact hu
        have ht0_comp : (restrictTreeAt v false t₀).Computes del.outsideIndicator := by
          intro y
          rw [eval_restrictTreeAt]
          have hnode := ht (extendBit v false y)
          simp only [Cslib.DecisionTree.eval_node, extendBit, ↓reduceDIte, Bool.cond_false] at hnode
          rw [hnode]
          unfold outsideIndicator
          rw [hsupp_ext_false y]
          simp only [del, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
        have ht0_noall : ∀ y : ι' → Bool, (restrictTreeAt v false t₀).queries y ≠ Finset.univ := by
          intro y hall
          apply hnoall (extendBit v false y)
          ext i
          simp only [Finset.mem_univ, iff_true, Cslib.DecisionTree.queries_node, extendBit,
            ↓reduceDIte, Bool.cond_false, Finset.mem_insert]
          by_cases hiv : i = v
          · exact Or.inl hiv
          · refine Or.inr (queries_restrictTreeAt_subset v false t₀ y ⟨i, hiv⟩ ?_)
            rw [hall]
            exact Finset.mem_univ _
        have hdel_col : del.WhiteheadCollapsible :=
          ih del hcard' (restrictTreeAt v false t₀) ht0_comp ht0_noall
        by_cases hvface : ({v} : Finset ι) ∈ Δ.faces
        · -- Link subcomplex `lk_v(Δ)` on `ι'`.
          let lk : AbstractSimplicialComplex ι' :=
            { faces := Finset.univ.powerset.filter fun A => insert v (A.map emb) ∈ Δ.faces
              empty_mem := by
                simp only [Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset,
                  Finset.map_empty, true_and]
                exact hvface
              down_closed := fun {A B} hB hAB => by
                simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
                  at hB ⊢
                exact Δ.down_closed hB
                  (Finset.insert_subset_insert v (Finset.map_subset_map.2 hAB)) }
          have hsupp_ext_true : ∀ y : ι' → Bool,
              BitString.supportEquiv (extendBit v true y) =
                insert v ((BitString.supportEquiv y).map emb) := by
            intro y
            ext i
            simp only [BitString.mem_supportEquiv, extendBit, Finset.mem_insert,
              Finset.mem_map, emb, Function.Embedding.coeFn_mk]
            by_cases h : i = v
            · simp only [h, ↓reduceDIte, true_or]
            · simp only [h, ↓reduceDIte, false_or]
              constructor
              · intro hy; exact ⟨⟨i, h⟩, hy, rfl⟩
              · rintro ⟨u, hu, rfl⟩; exact hu
          have ht1_comp : (restrictTreeAt v true t₁).Computes lk.outsideIndicator := by
            intro y
            rw [eval_restrictTreeAt]
            have hnode := ht (extendBit v true y)
            simp only [Cslib.DecisionTree.eval_node, extendBit, ↓reduceDIte,
              Bool.cond_true] at hnode
            rw [hnode]
            unfold outsideIndicator
            rw [hsupp_ext_true y]
            simp only [lk, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
          have ht1_noall : ∀ y : ι' → Bool, (restrictTreeAt v true t₁).queries y ≠ Finset.univ := by
            intro y hall
            apply hnoall (extendBit v true y)
            ext i
            simp only [Finset.mem_univ, iff_true, Cslib.DecisionTree.queries_node, extendBit,
              ↓reduceDIte, Bool.cond_true, Finset.mem_insert]
            by_cases hiv : i = v
            · exact Or.inl hiv
            · refine Or.inr (queries_restrictTreeAt_subset v true t₁ y ⟨i, hiv⟩ ?_)
              rw [hall]
              exact Finset.mem_univ _
          have hlk_col : lk.WhiteheadCollapsible :=
            ih lk hcard' (restrictTreeAt v true t₁) ht1_comp ht1_noall
          have hDv : ∀ σ ∈ (del.map emb).faces, v ∉ σ := by
            intro σ hσ hvσ
            obtain ⟨A, _, rfl⟩ := Finset.mem_map.1 hσ
            obtain ⟨u, _, hu⟩ := Finset.mem_map.1 hvσ
            exact u.property hu
          have hLsub : ∀ A ∈ lk.faces, A.map emb ∈ (del.map emb).faces := by
            intro A hA
            have hA' : insert v (A.map emb) ∈ Δ.faces := (Finset.mem_filter.1 hA).2
            have hAdel : A ∈ del.faces :=
              Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ A),
                Δ.down_closed hA' (Finset.subset_insert v _)⟩
            exact Finset.mem_map.2 ⟨A, hAdel, rfl⟩
          have hΔeq : Δ.faces = (del.map emb).faces ∪
              lk.faces.image (fun A => insert v (A.map emb)) := by
            ext σ
            simp only [Finset.mem_union, map, Finset.mem_map, Finset.mem_image,
              Function.Embedding.coeFn_mk]
            constructor
            · intro hσ
              by_cases hvσ : v ∈ σ
              · refine Or.inr ⟨Finset.univ.filter (fun u : ι' => u.val ∈ σ), ?_, ?_⟩
                · simp only [lk, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
                    true_and]
                  have heq : insert v
                      ((Finset.univ.filter fun u : ι' => u.val ∈ σ).map emb) = σ := by
                    ext x
                    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
                      Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
                    constructor
                    · rintro (rfl | ⟨u, hu, rfl⟩)
                      · exact hvσ
                      · exact hu
                    · intro hx
                      by_cases hxv : x = v
                      · exact Or.inl hxv
                      · exact Or.inr ⟨⟨x, hxv⟩, hx, rfl⟩
                  rw [heq]
                  exact hσ
                · ext x
                  simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
                    Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
                  constructor
                  · rintro (rfl | ⟨u, hu, rfl⟩)
                    · exact hvσ
                    · exact hu
                  · intro hx
                    by_cases hxv : x = v
                    · exact Or.inl hxv
                    · exact Or.inr ⟨⟨x, hxv⟩, hx, rfl⟩
              · refine Or.inl ⟨Finset.univ.filter (fun u : ι' => u.val ∈ σ), ?_, ?_⟩
                · simp only [del, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
                    true_and]
                  have heq : (Finset.univ.filter fun u : ι' => u.val ∈ σ).map emb = σ := by
                    ext x
                    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
                      Function.Embedding.coeFn_mk]
                    constructor
                    · rintro ⟨u, hu, rfl⟩; exact hu
                    · intro hx
                      have hxv : x ≠ v := fun h => hvσ (h ▸ hx)
                      exact ⟨⟨x, hxv⟩, hx, rfl⟩
                  rw [heq]
                  exact hσ
                · ext x
                  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
                    Function.Embedding.coeFn_mk]
                  constructor
                  · rintro ⟨u, hu, rfl⟩; exact hu
                  · intro hx
                    have hxv : x ≠ v := fun h => hvσ (h ▸ hx)
                    exact ⟨⟨x, hxv⟩, hx, rfl⟩
            · rintro (⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩)
              · exact (Finset.mem_filter.1 hA).2
              · exact (Finset.mem_filter.1 hA).2
          exact whiteheadCollapsible_union_cone_of_collapsible v (del.map emb) hDv
            (whiteheadCollapsible_map emb hdel_col) hLsub hlk_col Δ hΔeq
        · -- `{v} ∉ Δ.faces`, so no face of `Δ` contains `v`, hence `Δ = del.map emb`.
          have hΔeq : Δ = del.map emb := by
            apply AbstractSimplicialComplex.ext
            ext σ
            simp only [map, Finset.mem_map, Function.Embedding.coeFn_mk]
            constructor
            · intro hσ
              have hvσ : v ∉ σ := fun hv =>
                hvface (Δ.down_closed hσ (Finset.singleton_subset_iff.2 hv))
              refine ⟨Finset.univ.filter (fun u : ι' => u.val ∈ σ), ?_, ?_⟩
              · simp only [del, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
                  true_and]
                have heq : (Finset.univ.filter fun u : ι' => u.val ∈ σ).map emb = σ := by
                  ext x
                  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
                    Function.Embedding.coeFn_mk]
                  constructor
                  · rintro ⟨u, hu, rfl⟩; exact hu
                  · intro hx
                    have hxv : x ≠ v := fun h => hvσ (h ▸ hx)
                    exact ⟨⟨x, hxv⟩, hx, rfl⟩
                rw [heq]
                exact hσ
              · ext x
                simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
                  Function.Embedding.coeFn_mk]
                constructor
                · rintro ⟨u, hu, rfl⟩; exact hu
                · intro hx
                  have hxv : x ≠ v := fun h => hvσ (h ▸ hx)
                  exact ⟨⟨x, hxv⟩, hx, rfl⟩
            · rintro ⟨A, hA, rfl⟩
              exact (Finset.mem_filter.1 hA).2
          rw [hΔeq]
          exact whiteheadCollapsible_map emb hdel_col

/-- Strong per-input evasiveness: if `Δ` is not Whitehead-collapsible, every decision tree
computing `Δ.outsideIndicator` queries all variables on some input. -/
theorem exists_queries_eq_univ_of_not_whiteheadCollapsible [Fintype ι] [Nonempty ι]
    {Δ : AbstractSimplicialComplex ι} (hnc : ¬ Δ.WhiteheadCollapsible)
    {t : Cslib.DecisionTree ι Bool} (ht : t.Computes Δ.outsideIndicator) :
    ∃ x : ι → Bool, t.queries x = Finset.univ := by
  by_contra h
  push Not at h
  exact hnc (whiteheadCollapsible_of_forall_queries_ne_univ (Fintype.card ι) Δ rfl t ht h)

/-- Any non-Whitehead-collapsible complex has full decision-tree complexity `|ι|`. -/
theorem decisionTree_complexity_eq_card_of_not_whiteheadCollapsible [Fintype ι] [Nonempty ι]
    {Δ : AbstractSimplicialComplex ι} (hnc : ¬ Δ.WhiteheadCollapsible) :
    Cslib.DecisionTree.complexity Δ.outsideIndicator = Fintype.card ι := by
  refine le_antisymm (Cslib.DecisionTree.complexity_le_card _) ?_
  obtain ⟨t, ht, hd⟩ := Cslib.DecisionTree.exists_computes_depth_eq_complexity Δ.outsideIndicator
  obtain ⟨x, hx⟩ := exists_queries_eq_univ_of_not_whiteheadCollapsible hnc ht
  rw [← hd, ← Finset.card_univ, ← hx]
  exact Cslib.DecisionTree.card_queries_le_depth t x

/-- Any positive reduced Betti number over any field `K` forces full decision-tree complexity. -/
theorem decisionTree_complexity_eq_card_of_reducedBetti_pos [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (K : Type*) [Field K] {Δ : AbstractSimplicialComplex ι} {k : ℕ}
    (hbetti : 0 < Δ.reducedBetti K k) :
    Cslib.DecisionTree.complexity Δ.outsideIndicator = Fintype.card ι :=
  decisionTree_complexity_eq_card_of_not_whiteheadCollapsible
    (not_whiteheadCollapsible_of_reducedBetti_pos K hbetti)

/-- `wedgeCircleSphereComplex.outsideIndicator` has full decision-tree complexity `6`, despite
having vanishing reduced Euler characteristic and vanishing top Fourier coefficient. -/
theorem decisionTree_complexity_wedgeCircleSphereComplex :
    Cslib.DecisionTree.complexity wedgeCircleSphereComplex.outsideIndicator = 6 :=
  decisionTree_complexity_eq_card_of_not_whiteheadCollapsible
    not_whiteheadCollapsible_wedgeCircleSphereComplex

/-! ### Simplicial link-persistence to multi-stage Håstad `AC⁰` lower bounds -/

/-- Purely combinatorial link-persistence count: there exists a family of at least `M` disjoint
pairs `(T, F)` of subsets of `Fin n` with `|(T ∪ F)ᶜ| = ℓ` such that `T ∈ Δ.faces` and some
`W ⊆ (T ∪ F)ᶜ` of size at least `s` has non-Whitehead-collapsible induced link
`Δ.linkInduced T W hT`. -/
def HasLinkPersistenceCount {n : ℕ} (Δ : AbstractSimplicialComplex (Fin n))
    (ℓ s M : ℕ) : Prop :=
  ∃ S : Finset (Finset (Fin n) × Finset (Fin n)),
    M ≤ S.card ∧ ∀ T F, (T, F) ∈ S →
      Disjoint T F ∧ (T ∪ F)ᶜ.card = ℓ ∧
      ∃ (hT : T ∈ Δ.faces) (W : Finset (Fin n)),
        W ⊆ (T ∪ F)ᶜ ∧ s ≤ W.card ∧ ¬ (Δ.linkInduced T W hT).WhiteheadCollapsible

private def restrictTreeToSubtype {ι' : Type*} [DecidableEq ι'] (W : Finset ι') :
    Cslib.DecisionTree ι' Bool → Cslib.DecisionTree {i : ι' // i ∈ W} Bool
  | .leaf c => .leaf c
  | .node i t₀ t₁ =>
    if h : i ∈ W then
      .node ⟨i, h⟩ (restrictTreeToSubtype W t₀) (restrictTreeToSubtype W t₁)
    else
      restrictTreeToSubtype W t₀

private def extendFromSubtype {ι' : Type*} [DecidableEq ι'] (W : Finset ι')
    (y : {i : ι' // i ∈ W} → Bool) (i : ι') : Bool :=
  if h : i ∈ W then y ⟨i, h⟩ else false

private theorem eval_restrictTreeToSubtype {ι' : Type*} [DecidableEq ι'] (W : Finset ι')
    (t : Cslib.DecisionTree ι' Bool) (y : {i : ι' // i ∈ W} → Bool) :
    (restrictTreeToSubtype W t).eval y = t.eval (extendFromSubtype W y) := by
  induction t with
  | leaf c => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    unfold restrictTreeToSubtype
    split_ifs with h
    · simp only [Cslib.DecisionTree.eval_node, extendFromSubtype, h, ↓reduceDIte]
      cases y ⟨i, h⟩ <;> simp only [Bool.cond_false, Bool.cond_true, ih₀, ih₁]
    · simp only [Cslib.DecisionTree.eval_node, extendFromSubtype, h, ↓reduceDIte,
        Bool.cond_false, ih₀]

private theorem depth_restrictTreeToSubtype_le {ι' : Type*} [DecidableEq ι'] (W : Finset ι')
    (t : Cslib.DecisionTree ι' Bool) :
    (restrictTreeToSubtype W t).depth ≤ t.depth := by
  induction t with
  | leaf c => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    unfold restrictTreeToSubtype
    split_ifs with h
    · simp only [Cslib.DecisionTree.depth_node]
      omega
    · simp only [Cslib.DecisionTree.depth_node]
      omega

private theorem card_le_complexity_fill_of_not_whiteheadCollapsible_linkInduced
    {n : ℕ} {Δ : AbstractSimplicialComplex (Fin n)} {T W : Finset (Fin n)}
    (hTW : Disjoint T W) (hT : T ∈ Δ.faces) (hWne : W.Nonempty)
    (hnc : ¬ (Δ.linkInduced T W hT).WhiteheadCollapsible)
    {ρ : BitString.PartialAssignment (Fin n)}
    (hρ_true : ∀ i, ρ i = some true ↔ i ∈ T)
    (hρW : ∀ i ∈ W, ρ i = none) :
    W.card ≤ Cslib.DecisionTree.complexity (fun x => Δ.outsideIndicator (ρ.fill x)) := by
  have _ : Nonempty {i : Fin n // i ∈ W} := ⟨⟨hWne.choose, hWne.choose_spec⟩⟩
  -- Extend `ρ` to `ρ'` fixing all free coordinates outside `W` to `false`.
  let ρ' : BitString.PartialAssignment (Fin n) := fun i =>
    if i ∈ W then none else match ρ i with
      | some b => some b
      | none => some false
  have hExt : ρ'.Extends ρ := by
    intro i b hi
    have hiW : i ∉ W := fun hw => by
      simp only [hρW i hw, reduceCtorEq] at hi
    simp only [ρ', hiW, ↓reduceIte, hi]
  -- Further restriction only lowers decision-tree complexity.
  have hstep1 : Cslib.DecisionTree.complexity (fun x => Δ.outsideIndicator (ρ'.fill x)) ≤
      Cslib.DecisionTree.complexity (fun x => Δ.outsideIndicator (ρ.fill x)) := by
    have hcomp := Cslib.DecisionTree.complexity_comp_fill_le ρ'
      (fun y => Δ.outsideIndicator (ρ.fill y))
    have hfun : ((fun y => Δ.outsideIndicator (ρ.fill y)) ∘ ρ'.fill) =
        fun x => Δ.outsideIndicator (ρ'.fill x) := by
      funext x
      simp only [Function.comp_apply, BitString.PartialAssignment.fill_fill_of_extends hExt]
    rwa [hfun] at hcomp
  -- Relate `Δ.outsideIndicator ∘ ρ'.fill` on `extendFromSubtype W y` to `linkInduced`.
  have hlink_eq : ∀ y : {i : Fin n // i ∈ W} → Bool,
      Δ.outsideIndicator (ρ'.fill (extendFromSubtype W y)) =
        (Δ.linkInduced T W hT).outsideIndicator y := by
    intro y
    unfold outsideIndicator
    have hsupp : BitString.supportEquiv (ρ'.fill (extendFromSubtype W y)) =
        T ∪ (BitString.supportEquiv y).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext i
      unfold BitString.PartialAssignment.fill extendFromSubtype
      simp only [ρ', BitString.mem_supportEquiv, Finset.mem_union,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      by_cases hiW : i ∈ W
      · have hiT : i ∉ T := Finset.disjoint_right.1 hTW hiW
        simp only [hiW, ↓reduceIte, ↓reduceDIte, Option.getD_none, hiT, false_or]
        exact ⟨fun hy => ⟨⟨i, hiW⟩, hy, rfl⟩, fun ⟨u, hu, huv⟩ => by
          have : u = ⟨i, hiW⟩ := Subtype.ext huv
          rwa [← this]⟩
      · simp only [hiW, ↓reduceIte]
        by_cases hiT : i ∈ T
        · rw [(hρ_true i).2 hiT]
          simp only [Option.getD_some, hiT, true_or]
        · simp only [hiT, false_or]
          constructor
          · intro h
            cases hρi : ρ i with
            | none =>
              rw [hρi] at h
              exact absurd h Bool.false_ne_true
            | some b =>
              cases b
              · rw [hρi] at h
                exact absurd h Bool.false_ne_true
              · exact absurd ((hρ_true i).1 hρi) hiT
          · rintro ⟨u, _, rfl⟩
            exact absurd u.property hiW
    rw [hsupp]
    simp only [linkInduced, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
  -- Any tree for `Δ.outsideIndicator ∘ ρ'.fill` restricts to `(Δ.linkInduced T W hT)`.
  have hstep2 : Cslib.DecisionTree.complexity (Δ.linkInduced T W hT).outsideIndicator ≤
      Cslib.DecisionTree.complexity (fun x => Δ.outsideIndicator (ρ'.fill x)) := by
    obtain ⟨t, ht, hd⟩ := Cslib.DecisionTree.exists_computes_depth_eq_complexity
      (fun x => Δ.outsideIndicator (ρ'.fill x))
    refine (Cslib.DecisionTree.complexity_le_depth (t := restrictTreeToSubtype W t) ?_).trans
      ((depth_restrictTreeToSubtype_le W t).trans hd.le)
    intro y
    rw [eval_restrictTreeToSubtype, ht]
    exact hlink_eq y
  have hev : Cslib.DecisionTree.complexity (Δ.linkInduced T W hT).outsideIndicator = W.card := by
    have h := decisionTree_complexity_eq_card_of_not_whiteheadCollapsible hnc
    rwa [Fintype.card_coe] at h
  omega

/-- Partial assignment encoding a disjoint pair `(T, F)`: `true` on `T`, `false` on `F`, and free
elsewhere. -/
private def pairToPartialAssignment {n : ℕ} (T F : Finset (Fin n)) :
    BitString.PartialAssignment (Fin n) :=
  fun i => if i ∈ T then some true else if i ∈ F then some false else none

private theorem pairToPartialAssignment_free {n : ℕ} {T F : Finset (Fin n)} :
    (pairToPartialAssignment T F).free = (T ∪ F)ᶜ := by
  ext i
  simp only [BitString.PartialAssignment.mem_free, pairToPartialAssignment, Finset.mem_compl,
    Finset.mem_union, not_or]
  by_cases hiT : i ∈ T <;> by_cases hiF : i ∈ F <;>
    simp only [hiT, hiF, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_self, and_false,
      false_and, Option.some_ne_none]

private theorem pairToPartialAssignment_true_iff {n : ℕ} {T F : Finset (Fin n)} (i : Fin n) :
    pairToPartialAssignment T F i = some true ↔ i ∈ T := by
  unfold pairToPartialAssignment
  by_cases hiT : i ∈ T
  · simp only [hiT, ↓reduceIte]
  · by_cases hiF : i ∈ F
    · simp only [hiT, hiF, ↓reduceIte, Option.some.injEq, Bool.false_eq_true]
    · simp only [hiT, hiF, ↓reduceIte, reduceCtorEq]

private theorem pairToPartialAssignment_false_iff {n : ℕ} {T F : Finset (Fin n)}
    (hTF : Disjoint T F) (i : Fin n) :
    pairToPartialAssignment T F i = some false ↔ i ∈ F := by
  unfold pairToPartialAssignment
  by_cases hiT : i ∈ T
  · have hiF : i ∉ F := Finset.disjoint_left.1 hTF hiT
    simp only [hiT, hiF, ↓reduceIte, Option.some.injEq, Bool.true_eq_false]
  · by_cases hiF : i ∈ F
    · simp only [hiT, hiF, ↓reduceIte]
    · simp only [hiT, hiF, ↓reduceIte, reduceCtorEq]

/-- Multi-stage Håstad switching lower bound from purely combinatorial simplicial
link-persistence. -/
theorem ac0_size_lower_bound_of_hasLinkPersistenceCount {n s d M : ℕ}
    {Δ : AbstractSimplicialComplex (Fin n)}
    {C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1}
    (hC : C.Computes Cslib.Circuits.Boolean.Unbounded.interpretation
      (Cslib.Circuits.single Δ.outsideIndicator))
    (hd : C.depth ≤ d) (hs : 2 ≤ s) (hn : s * (16 * s + 1) ^ d ≤ n)
    (hpers : HasLinkPersistenceCount Δ (n / (16 * s + 1) ^ d) s M) :
    2 ^ s * M ≤ C.size *
      (n.choose (n / (16 * s + 1) ^ d) * 2 ^ (n - n / (16 * s + 1) ^ d)) := by
  set ℓ := n / (16 * s + 1) ^ d
  obtain ⟨S, hMS, hS⟩ := hpers
  let Bad := (BitString.PartialAssignment.withFree (Fin n) ℓ).filter fun ρ =>
    ∃ k, C.program.depths k ≤ d ∧
      ¬ Cslib.Circuits.Boolean.Shallow s ρ
        fun x => C.program.eval Cslib.Circuits.Boolean.Unbounded.interpretation x k
  -- Inject `S` into `Bad` via `(T, F) ↦ pairToPartialAssignment T F`.
  have hM_le_Bad : S.card ≤ Bad.card := by
    refine Finset.card_le_card_of_injOn (fun p => pairToPartialAssignment p.1 p.2) ?_ ?_
    · intro p hp
      obtain ⟨hTF, hcompl, hT, W, hWsub, hsW, hnc⟩ := hS p.1 p.2 hp
      let ρ := pairToPartialAssignment p.1 p.2
      have hfree : ρ.free = (p.1 ∪ p.2)ᶜ := pairToPartialAssignment_free
      have hρ_withFree : ρ ∈ BitString.PartialAssignment.withFree (Fin n) ℓ :=
        BitString.PartialAssignment.mem_withFree.2 (hfree ▸ hcompl)
      have hTW : Disjoint p.1 W :=
        Finset.disjoint_of_subset_right hWsub
          (Finset.disjoint_of_subset_left Finset.subset_union_left disjoint_compl_right)
      have hWne : W.Nonempty := Finset.card_pos.1 (by omega)
      have hρW : ∀ i ∈ W, ρ i = none := fun i hi =>
        BitString.PartialAssignment.mem_free.1 (hfree ▸ hWsub hi)
      have hdeep_out : ¬ Cslib.Circuits.Boolean.Shallow s ρ Δ.outsideIndicator := by
        intro hsh
        have hcomp := card_le_complexity_fill_of_not_whiteheadCollapsible_linkInduced
          hTW hT hWne hnc (pairToPartialAssignment_true_iff (T := p.1) (F := p.2)) hρW
        change Cslib.DecisionTree.complexity
          (fun x => Δ.outsideIndicator ((pairToPartialAssignment p.1 p.2).fill x)) < s at hsh
        omega
      have hout_eq : (fun x => C.program.trace
          Cslib.Circuits.Boolean.Unbounded.interpretation x (C.outputs 0)) =
          Δ.outsideIndicator :=
        funext fun x => congrFun (hC x) 0
      have hex : ∃ k, C.program.depths k ≤ d ∧
          ¬ Cslib.Circuits.Boolean.Shallow s ρ
            fun x => C.program.eval Cslib.Circuits.Boolean.Unbounded.interpretation x k := by
        by_contra hall
        push Not at hall
        have hsh := Cslib.Circuits.Boolean.Unbounded.shallow_output (C := C) hs
          (fun k hk => hall k (hk.trans hd))
        rw [hout_eq] at hsh
        exact hdeep_out hsh
      exact Finset.mem_filter.2 ⟨hρ_withFree, hex⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have hTF₁ := (hS p₁.1 p₁.2 hp₁).1
      have hTF₂ := (hS p₂.1 p₂.2 hp₂).1
      have h1 : p₁.1 = p₂.1 := by
        ext i
        rw [← pairToPartialAssignment_true_iff (F := p₁.2),
          ← pairToPartialAssignment_true_iff (F := p₂.2), heq]
      have h2 : p₁.2 = p₂.2 := by
        ext i
        rw [← pairToPartialAssignment_false_iff hTF₁,
          ← pairToPartialAssignment_false_iff hTF₂, heq]
      exact Prod.ext h1 h2
  have hsw := Cslib.Circuits.Boolean.Unbounded.two_pow_mul_card_filter_exists_not_shallow_le
    (p := C.program) hs hn d le_rfl
  have hG : (#{k : Fin C.size | C.program.depths k ≤ d}) ≤ C.size := by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin C.size))
      (fun k => C.program.depths k ≤ d)
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  have hWcard : #(BitString.PartialAssignment.withFree (Fin n) ℓ) =
      n.choose ℓ * 2 ^ (n - ℓ) := by
    rw [BitString.PartialAssignment.card_withFree, Fintype.card_fin]
  calc 2 ^ s * M
      ≤ 2 ^ s * S.card := Nat.mul_le_mul_left _ hMS
    _ ≤ 2 ^ s * Bad.card := Nat.mul_le_mul_left _ hM_le_Bad
    _ ≤ (#{k : Fin C.size | C.program.depths k ≤ d}) *
          #(BitString.PartialAssignment.withFree (Fin n) ℓ) := hsw
    _ ≤ C.size * (n.choose ℓ * 2 ^ (n - ℓ)) := by
        rw [hWcard]
        exact Nat.mul_le_mul_right _ hG

/-- Every simplicial complex outside indicator `Δ.outsideIndicator` is computed by a depth-`≤ 2`
`Unbounded.signature` circuit (built as a monotone DNF: disjunction over non-faces of conjunctions
of their vertex coordinates). -/
theorem exists_depth_le_two_circuit_outsideIndicator {n : ℕ}
    (Δ : AbstractSimplicialComplex (Fin n)) :
    ∃ C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1,
      C.Computes Cslib.Circuits.Boolean.Unbounded.interpretation
        (Cslib.Circuits.single Δ.outsideIndicator) ∧ C.depth ≤ 2 := by
  let nonFaces : List (Finset (Fin n)) :=
    (Finset.univ.powerset.filter fun σ => σ ∉ Δ.faces).toList
  let term (σ : Finset (Fin n)) :
      Cslib.Circuits.Formula Cslib.Circuits.Boolean.Unbounded.signature n :=
    .gate (.and σ.toList.length) fun j => .input (σ.toList.get j)
  let F : Cslib.Circuits.Formula Cslib.Circuits.Boolean.Unbounded.signature n :=
    .gate (.or nonFaces.length) fun k => term (nonFaces.get k)
  refine ⟨F.toCircuit, Cslib.Circuits.Formula.Computes.toCircuit ?_, ?_⟩
  · intro x
    rw [Bool.eq_iff_iff]
    have hterm : ∀ σ : Finset (Fin n),
        (term σ).eval Cslib.Circuits.Boolean.Unbounded.interpretation x = true ↔
          ∀ i ∈ σ, x i = true := by
      intro σ
      simp only [term, Cslib.Circuits.Formula.eval_gate,
        Cslib.Circuits.Boolean.Unbounded.interpretation_and,
        Cslib.Circuits.Formula.eval_input, decide_eq_true_eq]
      constructor
      · intro h i hi
        obtain ⟨j, rfl⟩ := List.mem_iff_get.1 (Finset.mem_toList.2 hi)
        exact h j
      · intro h j
        exact h _ (Finset.mem_toList.1 (List.get_mem _ j))
    have hF : F.eval Cslib.Circuits.Boolean.Unbounded.interpretation x = true ↔
        ∃ σ, σ ∉ Δ.faces ∧ ∀ i ∈ σ, x i = true := by
      simp only [F, Cslib.Circuits.Formula.eval_gate,
        Cslib.Circuits.Boolean.Unbounded.interpretation_or, decide_eq_true_eq]
      constructor
      · rintro ⟨k, hk⟩
        have hmem := Finset.mem_toList.1 (List.get_mem nonFaces k)
        exact ⟨nonFaces.get k, (Finset.mem_filter.1 hmem).2, (hterm _).1 hk⟩
      · rintro ⟨σ, hσnot, hσx⟩
        have hmem : σ ∈ nonFaces := Finset.mem_toList.2 <|
          Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ σ), hσnot⟩
        obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hmem
        exact ⟨k, (hterm _).2 hσx⟩
    rw [hF]
    unfold outsideIndicator
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨σ, hσnot, hσx⟩ hsupp
      have hsub : σ ⊆ BitString.supportEquiv x := fun i hi =>
        (BitString.mem_supportEquiv x i).2 (hσx i hi)
      exact hσnot (Δ.down_closed hsupp hsub)
    · intro hnot
      exact ⟨BitString.supportEquiv x, hnot, fun i hi => (BitString.mem_supportEquiv x i).1 hi⟩
  · refine (Cslib.Circuits.Formula.depth_toCircuit_le F).trans ?_
    have hterm_le : ∀ σ : Finset (Fin n), (term σ).depth ≤ 1 := fun σ => by
      rw [Cslib.Circuits.Formula.depth_gate]
      exact Nat.add_le_add_right (Finset.sup_le fun _ _ => le_rfl) 1
    rw [Cslib.Circuits.Formula.depth_gate]
    exact Nat.add_le_add_right (Finset.sup_le fun k _ => hterm_le (nonFaces.get k)) 1

/-! ### Asymmetric zero-Euler-characteristic instantiation `wedgeJoinSkeleton` -/

/-- Projection of the first `6` coordinates of a face in `Fin (6 + m)`. -/
def leftProjection {m : ℕ} (σ : Finset (Fin (6 + m))) : Finset (Fin 6) :=
  Finset.univ.filter fun i : Fin 6 => Fin.castAdd m i ∈ σ

/-- Projection of the last `m` coordinates of a face in `Fin (6 + m)`. -/
def rightProjection {m : ℕ} (σ : Finset (Fin (6 + m))) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m => Fin.natAdd 6 j ∈ σ

/-- Simplicial join `wedgeCircleSphereComplex * Skel_r(Fin m)` on `6 + m` vertices: a face
restricts to a face of `wedgeCircleSphereComplex` on the first `6` vertices and has at most `r`
vertices among the remaining `m` coordinates. -/
def wedgeJoinSkeleton (m r : ℕ) : AbstractSimplicialComplex (Fin (6 + m)) where
  faces := Finset.univ.powerset.filter fun σ =>
    leftProjection σ ∈ wedgeCircleSphereComplex.faces ∧ (rightProjection σ).card ≤ r
  empty_mem := by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
    have hL : leftProjection (m := m) ∅ = ∅ := by
      ext i; simp only [leftProjection, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty]
    have hR : rightProjection (m := m) ∅ = ∅ := by
      ext j; simp only [rightProjection, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty]
    rw [hL, hR, Finset.card_empty]
    exact ⟨wedgeCircleSphereComplex.empty_mem, Nat.zero_le r⟩
  down_closed := fun {σ τ} hτ hστ => by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hτ ⊢
    have hLsub : leftProjection σ ⊆ leftProjection τ := fun i hi => by
      simp only [leftProjection, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hστ hi
    have hRsub : rightProjection σ ⊆ rightProjection τ := fun j hj => by
      simp only [rightProjection, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hστ hj
    exact ⟨wedgeCircleSphereComplex.down_closed hτ.1 hLsub,
      (Finset.card_le_card hRsub).trans hτ.2⟩

/-- Every `wedgeJoinSkeleton m r` has reduced Euler characteristic `0`. -/
theorem wedgeJoinSkeleton_reducedEulerChar (m r : ℕ) :
    (wedgeJoinSkeleton m r).reducedEulerChar = 0 := by
  let skel : Finset (Finset (Fin m)) := Finset.univ.powerset.filter fun B => B.card ≤ r
  let combine : Finset (Fin 6) × Finset (Fin m) → Finset (Fin (6 + m)) := fun p =>
    p.1.map (Fin.castAddEmb m) ∪ p.2.map (Fin.natAddEmb 6)
  have hdisj : ∀ (A : Finset (Fin 6)) (B : Finset (Fin m)),
      Disjoint (A.map (Fin.castAddEmb m)) (B.map (Fin.natAddEmb 6)) := by
    intro A B
    refine Finset.disjoint_left.2 fun x hxA hxB => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hxA
    obtain ⟨j, _, hj⟩ := Finset.mem_map.1 hxB
    have hval := congrArg Fin.val hj
    simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  have hleft_comb : ∀ A B, leftProjection (combine (A, B)) = A := by
    intro A B
    ext i
    simp only [leftProjection, combine, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
    constructor
    · rintro (⟨i', hi', hEq⟩ | ⟨j, _, hEq⟩)
      · exact (Fin.castAdd_injective 6 m hEq) ▸ hi'
      · have hval := congrArg Fin.val hEq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
    · intro hi
      exact Or.inl ⟨i, hi, rfl⟩
  have hright_comb : ∀ A B, rightProjection (combine (A, B)) = B := by
    intro A B
    ext j
    simp only [rightProjection, combine, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
    constructor
    · rintro (⟨i, _, hEq⟩ | ⟨j', hj', hEq⟩)
      · have hval := congrArg Fin.val hEq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      · exact (Fin.natAdd_injective m 6 hEq) ▸ hj'
    · intro hj
      exact Or.inr ⟨j, hj, rfl⟩
  have hcomb_proj : ∀ σ : Finset (Fin (6 + m)),
      combine (leftProjection σ, rightProjection σ) = σ := by
    intro σ
    ext x
    simp only [combine, leftProjection, rightProjection, Finset.mem_union, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact hi
      · exact hj
    · intro hx
      by_cases h6 : x.val < 6
      · refine Or.inl ⟨⟨x.val, h6⟩, ?_, ?_⟩
        · have heq : Fin.castAdd m ⟨x.val, h6⟩ = x := Fin.ext rfl
          rwa [heq]
        · exact Fin.ext rfl
      · refine Or.inr ⟨⟨x.val - 6, by omega⟩, ?_, ?_⟩
        · have heq : Fin.natAdd 6 ⟨x.val - 6, by omega⟩ = x :=
            Fin.ext (by simp only [Fin.val_natAdd]; omega)
          rwa [heq]
        · exact Fin.ext (by simp only [Fin.val_natAdd]; omega)
  unfold reducedEulerChar
  have hbij : ∑ σ ∈ (wedgeJoinSkeleton m r).faces, (-1 : ℤ) ^ σ.card =
      ∑ p ∈ wedgeCircleSphereComplex.faces ×ˢ skel,
        (-1 : ℤ) ^ (p.1.card + p.2.card) := by
    refine Finset.sum_nbij' (fun σ => (leftProjection σ, rightProjection σ)) combine
      (fun σ hσ => ?_) (fun p hp => ?_) (fun σ _ => hcomb_proj σ)
      (fun p _ => Prod.ext (hleft_comb p.1 p.2) (hright_comb p.1 p.2))
      (fun σ _ => ?_)
    · simp only [wedgeJoinSkeleton, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and] at hσ
      exact Finset.mem_product.2 ⟨hσ.1, Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hσ.2⟩⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      simp only [skel, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at h2
      simp only [wedgeJoinSkeleton, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and, hleft_comb, hright_comb]
      exact ⟨h1, h2⟩
    · have hcard : σ.card = (leftProjection σ).card + (rightProjection σ).card := by
        conv_lhs => rw [← hcomb_proj σ]
        dsimp only [combine]
        rw [Finset.card_union_of_disjoint (hdisj _ _), Finset.card_map, Finset.card_map]
      rw [hcard]
  rw [hbij, Finset.sum_product]
  have hfact : ∑ A ∈ wedgeCircleSphereComplex.faces, ∑ B ∈ skel, (-1 : ℤ) ^ (A.card + B.card) =
      wedgeCircleSphereComplex.reducedEulerChar * ∑ B ∈ skel, (-1 : ℤ) ^ B.card := by
    unfold reducedEulerChar
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun B _ => pow_add (-1 : ℤ) A.card B.card
  rw [hfact, wedgeCircleSphereComplex_reducedEulerChar, zero_mul]

/-- The top Fourier coefficient of `(wedgeJoinSkeleton m r).outsideIndicator` vanishes
identically for all `m, r`. -/
theorem wedgeJoinSkeleton_fourierCoeff_univ (m r : ℕ) :
    BitString.fourierCoeff
      (fun x => BitString.signVal ((wedgeJoinSkeleton m r).outsideIndicator x)) Finset.univ = 0 :=
  fourierCoeff_univ_outsideIndicator_eq_zero_of_reducedEulerChar_eq_zero
    (wedgeJoinSkeleton_reducedEulerChar m r)

/-- `(wedgeJoinSkeleton m r).outsideIndicator` is asymmetric: it takes different values on two
inputs of equal Hamming weight `3` (`{0, 1, 2}` vs. `{0, 3, 4}`). -/
theorem wedgeJoinSkeleton_outsideIndicator_not_symmetric (m r : ℕ) :
    let x : Fin (6 + m) → Bool := fun i => decide (i.val ∈ ({0, 1, 2} : Finset ℕ))
    let y : Fin (6 + m) → Bool := fun i => decide (i.val ∈ ({0, 3, 4} : Finset ℕ))
    (BitString.supportEquiv x).card = (BitString.supportEquiv y).card ∧
      (wedgeJoinSkeleton m r).outsideIndicator x ≠ (wedgeJoinSkeleton m r).outsideIndicator y := by
  intro x y
  have hx_supp :
      BitString.supportEquiv x = ({0, 1, 2} : Finset (Fin 6)).map (Fin.castAddEmb m) := by
    ext i
    simp only [BitString.mem_supportEquiv, x, decide_eq_true_eq,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, Fin.castAddEmb_apply]
    constructor
    · rintro (h | h | h)
      · exact ⟨0, Or.inl rfl, Fin.ext h.symm⟩
      · exact ⟨1, Or.inr (Or.inl rfl), Fin.ext h.symm⟩
      · exact ⟨2, Or.inr (Or.inr rfl), Fin.ext h.symm⟩
    · rintro ⟨u, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hy_supp :
      BitString.supportEquiv y = ({0, 3, 4} : Finset (Fin 6)).map (Fin.castAddEmb m) := by
    ext i
    simp only [BitString.mem_supportEquiv, y, decide_eq_true_eq,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, Fin.castAddEmb_apply]
    constructor
    · rintro (h | h | h)
      · exact ⟨0, Or.inl rfl, Fin.ext h.symm⟩
      · exact ⟨3, Or.inr (Or.inl rfl), Fin.ext h.symm⟩
      · exact ⟨4, Or.inr (Or.inr rfl), Fin.ext h.symm⟩
    · rintro ⟨u, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  refine ⟨?_, ?_⟩
  · rw [hx_supp, hy_supp, Finset.card_map, Finset.card_map]
    decide
  · unfold outsideIndicator
    rw [hx_supp, hy_supp]
    have hx_not : ({0, 1, 2} : Finset (Fin 6)).map (Fin.castAddEmb m) ∉
        (wedgeJoinSkeleton m r).faces := by
      intro hmem
      have hL := (Finset.mem_filter.1 hmem).2.1
      have hLeq : leftProjection (({0, 1, 2} : Finset (Fin 6)).map (Fin.castAddEmb m)) =
          {0, 1, 2} := by
        ext i
        simp only [leftProjection, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castAddEmb_apply]
        exact ⟨fun ⟨u, hu, heq⟩ => Fin.castAdd_injective 6 m heq ▸ hu, fun hi => ⟨i, hi, rfl⟩⟩
      rw [hLeq] at hL
      exact absurd hL (by decide)
    have hy_in : ({0, 3, 4} : Finset (Fin 6)).map (Fin.castAddEmb m) ∈
        (wedgeJoinSkeleton m r).faces := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_, ?_⟩
      · have hLeq : leftProjection (({0, 3, 4} : Finset (Fin 6)).map (Fin.castAddEmb m)) =
            {0, 3, 4} := by
          ext i
          simp only [leftProjection, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castAddEmb_apply]
          exact ⟨fun ⟨u, hu, heq⟩ => Fin.castAdd_injective 6 m heq ▸ hu, fun hi => ⟨i, hi, rfl⟩⟩
        rw [hLeq]
        decide
      · have hReq : rightProjection (({0, 3, 4} : Finset (Fin 6)).map (Fin.castAddEmb m)) = ∅ := by
          ext j
          simp only [rightProjection, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castAddEmb_apply, Finset.notMem_empty, iff_false]
          rintro ⟨u, _, heq⟩
          have hval := congrArg Fin.val heq
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        rw [hReq, Finset.card_empty]
        exact Nat.zero_le r
    simp only [hx_not, not_false_eq_true, decide_true, hy_in, not_true_eq_false, decide_false,
      ne_eq, Bool.true_eq_false, not_false_eq_true]

/-- Link-persistence count for `wedgeJoinSkeleton m r`: every restriction leaving all `6` vertices
of `wedgeCircleSphereComplex` free and fixing exactly `r` of the remaining `6 + m - ℓ` fixed
vertices to `true` yields an induced link with `β̃₁ = 1`. -/
theorem wedgeJoinSkeleton_hasLinkPersistenceCount {m r ℓ s : ℕ}
    (hs : 6 ≤ s) (hsℓ : s ≤ ℓ) (hℓ : ℓ ≤ 6 + m) :
    HasLinkPersistenceCount (wedgeJoinSkeleton m r) ℓ s
      (m.choose (ℓ - 6) * (6 + m - ℓ).choose r) := by
  set Δ := wedgeJoinSkeleton m r
  -- Choose `U ⊆ Fin m` of size `6 + m - ℓ` (fixed coordinates in the right block) and
  -- `A ⊆ U` of size `r` (`T = natAdd 6 '' A`, `F = natAdd 6 '' (U \ A)`).
  let fixedSets : Finset (Finset (Fin m)) := Finset.univ.powersetCard (6 + m - ℓ)
  let pairsSig : Finset ((U : Finset (Fin m)) × Finset (Fin m)) :=
    fixedSets.sigma fun U => U.powersetCard r
  let toPair : ((U : Finset (Fin m)) × Finset (Fin m)) →
      Finset (Fin (6 + m)) × Finset (Fin (6 + m)) := fun p =>
    (p.2.map (Fin.natAddEmb 6), (p.1 \ p.2).map (Fin.natAddEmb 6))
  have hinj : Set.InjOn toPair (pairsSig : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hU₁, hA₁⟩ := Finset.mem_sigma.1 hp₁
    obtain ⟨hU₂, hA₂⟩ := Finset.mem_sigma.1 hp₂
    have hA₁sub : p₁.2 ⊆ p₁.1 := (Finset.mem_powersetCard.1 hA₁).1
    have hA₂sub : p₂.2 ⊆ p₂.1 := (Finset.mem_powersetCard.1 hA₂).1
    have h1 : p₁.2 = p₂.2 := Finset.map_injective (Fin.natAddEmb 6) (congrArg Prod.fst heq)
    have h2 : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 :=
      Finset.map_injective (Fin.natAddEmb 6) (congrArg Prod.snd heq)
    have hU : p₁.1 = p₂.1 := by
      rw [← Finset.union_sdiff_of_subset hA₁sub, ← Finset.union_sdiff_of_subset hA₂sub, h2, h1]
    exact Sigma.ext hU (by rw [h1])
  let S : Finset (Finset (Fin (6 + m)) × Finset (Fin (6 + m))) := pairsSig.image toPair
  have hScard : S.card = m.choose (ℓ - 6) * (6 + m - ℓ).choose r := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_sigma]
    have hsum : ∑ U ∈ fixedSets, (U.powersetCard r).card =
        fixedSets.card * (6 + m - ℓ).choose r := by
      calc ∑ U ∈ fixedSets, (U.powersetCard r).card
          = ∑ _U ∈ fixedSets, (6 + m - ℓ).choose r := by
            refine Finset.sum_congr rfl fun U hU => ?_
            rw [Finset.card_powersetCard, (Finset.mem_powersetCard.1 hU).2]
        _ = fixedSets.card * (6 + m - ℓ).choose r := by rw [Finset.sum_const, smul_eq_mul]
    rw [hsum, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hsymm : m.choose (6 + m - ℓ) = m.choose (ℓ - 6) := by
      have hle : ℓ - 6 ≤ m := by omega
      have hsub : m - (ℓ - 6) = 6 + m - ℓ := by omega
      rw [← hsub, Nat.choose_symm hle]
    rw [hsymm]
  refine ⟨S, hScard.ge, ?_⟩
  intro T F hTFmem
  obtain ⟨⟨U, A⟩, hUA, hpairEq⟩ := Finset.mem_image.1 hTFmem
  obtain ⟨hUmem, hAmem⟩ := Finset.mem_sigma.1 hUA
  have hUcard : U.card = 6 + m - ℓ := (Finset.mem_powersetCard.1 hUmem).2
  have hAsub : A ⊆ U := (Finset.mem_powersetCard.1 hAmem).1
  have hAcard : A.card = r := (Finset.mem_powersetCard.1 hAmem).2
  have hTeq : T = A.map (Fin.natAddEmb 6) := (congrArg Prod.fst hpairEq).symm
  have hFeq : F = (U \ A).map (Fin.natAddEmb 6) := (congrArg Prod.snd hpairEq).symm
  have hTFdisj : Disjoint T F := by
    rw [hTeq, hFeq]
    exact (Finset.disjoint_map (Fin.natAddEmb 6)).2 disjoint_sdiff_self_right
  have hTUFeq : T ∪ F = U.map (Fin.natAddEmb 6) := by
    rw [hTeq, hFeq, ← Finset.map_union, Finset.union_sdiff_of_subset hAsub]
  have hcompl : (T ∪ F)ᶜ.card = ℓ := by
    rw [Finset.card_compl, Fintype.card_fin, hTUFeq, Finset.card_map, hUcard]
    omega
  have hTmem : T ∈ Δ.faces := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_, ?_⟩
    · have hL : leftProjection T = ∅ := by
        ext i
        simp only [leftProjection, hTeq, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, Fin.natAddEmb_apply, Finset.notMem_empty, iff_false]
        rintro ⟨j, _, heq⟩
        have hval := congrArg Fin.val heq
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
        omega
      rw [hL]
      exact wedgeCircleSphereComplex.empty_mem
    · have hR : rightProjection T = A := by
        ext j
        simp only [rightProjection, hTeq, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, Fin.natAddEmb_apply]
        exact ⟨fun ⟨j', hj', heq⟩ => Fin.natAdd_injective m 6 heq ▸ hj', fun hj => ⟨j, hj, rfl⟩⟩
      rw [hR, hAcard]
  let W := (T ∪ F)ᶜ
  have hcast_mem_W : ∀ i : Fin 6, Fin.castAdd m i ∈ W := by
    intro i
    simp only [W, Finset.mem_compl, hTUFeq, Finset.mem_map, Fin.natAddEmb_apply]
    rintro ⟨j, _, heq⟩
    have hval := congrArg Fin.val heq
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
    omega
  refine ⟨hTFdisj, hcompl, hTmem, W, Finset.Subset.refl W, by change s ≤ (T ∪ F)ᶜ.card; omega, ?_⟩
  -- Embed `wedgeCircleSphereComplex` order-preservingly into `W`, identifying `Δ.linkInduced T W`.
  let embW : Fin 6 ↪o {x : Fin (6 + m) // x ∈ W} :=
    { toFun := fun i => ⟨Fin.castAdd m i, hcast_mem_W i⟩
      inj' := fun i j h => Fin.castAdd_injective 6 m (congrArg Subtype.val h)
      map_rel_iff' := by intro i j; rfl }
  have hlink_eq : Δ.linkInduced T W hTmem = wedgeCircleSphereComplex.map embW.toEmbedding := by
    apply AbstractSimplicialComplex.ext
    ext B
    simp only [linkInduced, map, Δ, wedgeJoinSkeleton, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hL, hR⟩
      -- Since `T` already contributes `r` elements in the right block disjoint from `W`, `B` cannot
      -- contain any element of the right block.
      have hB_left : ∀ x ∈ B, x.val.val < 6 := by
        intro x hxB
        by_contra hge
        have hxW : x.val ∈ W := x.property
        have hxnotT : x.val ∉ T := fun hxT =>
          (Finset.mem_compl.1 hxW) (Finset.mem_union_left F hxT)
        let j₀ : Fin m := ⟨x.val.val - 6, by omega⟩
        have hj₀eq : Fin.natAdd 6 j₀ = x.val := Fin.ext (by simp only [j₀, Fin.val_natAdd]; omega)
        have hj₀_notA : j₀ ∉ A := by
          intro hj₀A
          exact hxnotT (hTeq.symm ▸ Finset.mem_map.2 ⟨j₀, hj₀A, hj₀eq⟩)
        have hAsubR : insert j₀ A ⊆ rightProjection
            (T ∪ B.map ⟨Subtype.val, Subtype.val_injective⟩) := by
          intro j hj
          simp only [rightProjection, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
          rcases Finset.mem_insert.1 hj with rfl | hjA
          · exact Or.inr ⟨x, hxB, hj₀eq.symm⟩
          · exact Or.inl (hTeq.symm ▸ Finset.mem_map.2 ⟨j, hjA, rfl⟩)
        have hcard_lt := Finset.card_le_card hAsubR
        rw [Finset.card_insert_of_notMem hj₀_notA, hAcard] at hcard_lt
        omega
      let B₀ : Finset (Fin 6) :=
        leftProjection (T ∪ B.map ⟨Subtype.val, Subtype.val_injective⟩)
      refine ⟨B₀, hL, ?_⟩
      ext x
      simp only [Finset.mem_map, B₀, leftProjection, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, embW, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨i, hiT | ⟨y, hyB, hyi⟩, rfl⟩
        · exfalso
          rw [hTeq] at hiT
          obtain ⟨j, _, hj⟩ := Finset.mem_map.1 hiT
          have hval := congrArg Fin.val hj
          simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hval
          omega
        · have hyx : y = ⟨Fin.castAdd m i, hcast_mem_W i⟩ := Subtype.ext hyi
          change ⟨Fin.castAdd m i, hcast_mem_W i⟩ ∈ B
          rwa [← hyx]
      · intro hxB
        let i : Fin 6 := ⟨x.val.val, hB_left x hxB⟩
        have hix : Fin.castAdd m i = x.val := Fin.ext rfl
        refine ⟨i, Or.inr ⟨x, hxB, hix.symm⟩, Subtype.ext hix⟩
    · rintro ⟨B₀, hB₀, rfl⟩
      have hL : leftProjection
          (T ∪ (B₀.map embW.toEmbedding).map ⟨Subtype.val, Subtype.val_injective⟩) = B₀ := by
        ext i
        simp only [leftProjection, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, hTeq, Fin.natAddEmb_apply, embW, Function.Embedding.coeFn_mk]
        constructor
        · rintro (⟨j, _, heq⟩ | ⟨y, ⟨i', hi', rfl⟩, heq⟩)
          · have hval := congrArg Fin.val heq
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
            omega
          · exact Fin.castAdd_injective 6 m heq ▸ hi'
        · intro hi
          exact Or.inr ⟨⟨Fin.castAdd m i, hcast_mem_W i⟩, ⟨i, hi, rfl⟩, rfl⟩
      have hR : rightProjection
          (T ∪ (B₀.map embW.toEmbedding).map ⟨Subtype.val, Subtype.val_injective⟩) = A := by
        ext j
        simp only [rightProjection, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, hTeq, Fin.natAddEmb_apply, embW, Function.Embedding.coeFn_mk]
        constructor
        · rintro (⟨j', hj', heq⟩ | ⟨y, ⟨i', _, rfl⟩, heq⟩)
          · exact Fin.natAdd_injective m 6 heq ▸ hj'
          · have hval := congrArg Fin.val heq
            change i'.val = 6 + j.val at hval
            have := i'.isLt
            omega
        · intro hj
          exact Or.inl ⟨j, hj, rfl⟩
      rw [hL, hR, hAcard]
      exact ⟨hB₀, le_rfl⟩
  have hbetti : (Δ.linkInduced T W hTmem).reducedBetti ℚ 1 = 1 := by
    rw [hlink_eq, reducedBetti_map ℚ embW wedgeCircleSphereComplex 1,
      wedgeCircleSphereComplex_reducedBetti_one ℚ]
  exact not_whiteheadCollapsible_of_reducedBetti_pos ℚ (hbetti ▸ Nat.zero_lt_one)

private theorem choose_le_pow_mul_choose_sub (k : ℕ) :
    ∀ {n ℓ : ℕ}, k ≤ ℓ → ℓ ≤ n → n.choose ℓ ≤ n ^ k * (n - k).choose (ℓ - k) := by
  induction k with
  | zero =>
    intro n ℓ _ _
    simp only [pow_zero, Nat.sub_zero, one_mul, le_refl]
  | succ k ih =>
    intro n ℓ hk hℓn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hstep : (n' + 1).choose (ℓ' + 1) ≤ (n' + 1) * n'.choose ℓ' := by
      have hmul : (n' + 1).choose (ℓ' + 1) * (ℓ' + 1) = (n' + 1) * n'.choose ℓ' :=
        (Nat.add_one_mul_choose_eq n' ℓ').symm
      calc (n' + 1).choose (ℓ' + 1)
          ≤ (n' + 1).choose (ℓ' + 1) * (ℓ' + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos ℓ')
        _ = (n' + 1) * n'.choose ℓ' := hmul
    have hrec := ih (n := n') (ℓ := ℓ') (by omega) (by omega)
    have hpow : n' ^ k ≤ (n' + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n') k
    calc (n' + 1).choose (ℓ' + 1)
        ≤ (n' + 1) * n'.choose ℓ' := hstep
      _ ≤ (n' + 1) * (n' ^ k * (n' - k).choose (ℓ' - k)) := Nat.mul_le_mul_left _ hrec
      _ ≤ (n' + 1) * ((n' + 1) ^ k * (n' - k).choose (ℓ' - k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
      _ = (n' + 1) ^ (k + 1) * (n' + 1 - (k + 1)).choose (ℓ' + 1 - (k + 1)) := by
          rw [Nat.succ_sub_succ, Nat.succ_sub_succ, pow_succ']
          ring

private theorem two_pow_le_succ_mul_choose_half (t : ℕ) :
    2 ^ t ≤ (t + 1) * t.choose (t / 2) := by
  calc 2 ^ t
      = ∑ i ∈ Finset.range (t + 1), t.choose i := (Nat.sum_range_choose t).symm
    _ ≤ ∑ _i ∈ Finset.range (t + 1), t.choose (t / 2) :=
        Finset.sum_le_sum fun i _ => Nat.choose_le_middle i t
    _ = (t + 1) * t.choose (t / 2) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Unbounded-fan-in `AC⁰` circuit size lower bound `2 ^ s ≤ (6 + m + 1) ^ 7 * C.size` on the
asymmetric, zero-Euler-characteristic complex `wedgeJoinSkeleton m r` with `(m, s, d)`-tuned
threshold `r = (6 + m - (6 + m) / (16 * s + 1) ^ d) / 2` (valid for all `d`, including `d = 0`).

This is a per-`(m, s, d)` depth-`≤ d` circuit lower bound rather than a single `(s, d)`-independent
family across all depths; for the fixed `(s, d)`-independent family `wedgeJoinSkeleton m (m / 2)`
at all depths `d ≥ 1`, see `ac0_size_lower_bound_wedgeJoinSkeleton_half`. -/
theorem ac0_size_lower_bound_wedgeJoinSkeleton {m s d : ℕ}
    (hs : 6 ≤ s) (hn : s * (16 * s + 1) ^ d ≤ 6 + m)
    {C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature (6 + m) 1}
    (hC : C.Computes Cslib.Circuits.Boolean.Unbounded.interpretation
      (Cslib.Circuits.single
        (wedgeJoinSkeleton m ((6 + m - (6 + m) / (16 * s + 1) ^ d) / 2)).outsideIndicator))
    (hd : C.depth ≤ d) :
    2 ^ s ≤ (6 + m + 1) ^ 7 * C.size := by
  let n := 6 + m
  let ℓ := n / (16 * s + 1) ^ d
  have hsℓ : s ≤ ℓ := Nat.le_div_pow_of_mul_pow_le (by omega) le_rfl hn
  have hℓn : ℓ ≤ n := Nat.div_le_self n _
  have hpers := wedgeJoinSkeleton_hasLinkPersistenceCount
    (m := m) (r := (n - ℓ) / 2) (ℓ := ℓ) (s := s) hs hsℓ hℓn
  have hlb := ac0_size_lower_bound_of_hasLinkPersistenceCount hC hd (by omega) hn hpers
  let M := m.choose (ℓ - 6) * (n - ℓ).choose ((n - ℓ) / 2)
  let Ntot := n.choose ℓ * 2 ^ (n - ℓ)
  have hNpos : 0 < Ntot :=
    Nat.mul_pos (Nat.choose_pos hℓn) (pow_pos (by norm_num) (n - ℓ))
  have hratio : Ntot ≤ (n + 1) ^ 7 * M := by
    have hc1 : n.choose ℓ ≤ n ^ 6 * m.choose (ℓ - 6) := by
      have h := choose_le_pow_mul_choose_sub 6 (n := n) (ℓ := ℓ) (by omega) hℓn
      simpa only [n, Nat.add_sub_cancel_left] using h
    have hc2 : 2 ^ (n - ℓ) ≤ (n - ℓ + 1) * (n - ℓ).choose ((n - ℓ) / 2) :=
      two_pow_le_succ_mul_choose_half (n - ℓ)
    have hpow : n ^ 6 * (n - ℓ + 1) ≤ (n + 1) ^ 7 := by
      have h1 : n ^ 6 ≤ (n + 1) ^ 6 := Nat.pow_le_pow_left (Nat.le_succ n) 6
      have h2 : n - ℓ + 1 ≤ n + 1 := by omega
      calc n ^ 6 * (n - ℓ + 1)
          ≤ (n + 1) ^ 6 * (n + 1) := Nat.mul_le_mul h1 h2
        _ = (n + 1) ^ 7 := by ring
    calc Ntot
        = n.choose ℓ * 2 ^ (n - ℓ) := rfl
      _ ≤ (n ^ 6 * m.choose (ℓ - 6)) * ((n - ℓ + 1) * (n - ℓ).choose ((n - ℓ) / 2)) :=
          Nat.mul_le_mul hc1 hc2
      _ = (n ^ 6 * (n - ℓ + 1)) * M := by ring
      _ ≤ (n + 1) ^ 7 * M := Nat.mul_le_mul_right M hpow
  refine Nat.le_of_mul_le_mul_right (?_ : 2 ^ s * Ntot ≤ (n + 1) ^ 7 * C.size * Ntot) hNpos
  calc 2 ^ s * Ntot
      ≤ 2 ^ s * ((n + 1) ^ 7 * M) := Nat.mul_le_mul_left _ hratio
    _ = (n + 1) ^ 7 * (2 ^ s * M) := by ring
    _ ≤ (n + 1) ^ 7 * (C.size * Ntot) := Nat.mul_le_mul_left _ hlb
    _ = (n + 1) ^ 7 * C.size * Ntot := by ring

private theorem pow_le_sub_pow_add_mul (x y : ℕ) (hy : y ≤ x) :
    ∀ k : ℕ, x ^ (k + 1) ≤ (x - y) ^ (k + 1) + (k + 1) * y * x ^ k
  | 0 => by simp only [Nat.zero_add, pow_one, pow_zero, one_mul, mul_one]; omega
  | k + 1 => by
    have ih := pow_le_sub_pow_add_mul x y hy k
    have hsplit : x = (x - y) + y := (Nat.sub_add_cancel hy).symm
    have hsub_le : (x - y) ^ (k + 1) ≤ x ^ (k + 1) := Nat.pow_le_pow_left (Nat.sub_le x y) _
    have hmul : x * (x - y) ^ (k + 1) = (x - y) ^ (k + 2) + y * (x - y) ^ (k + 1) := by
      calc x * (x - y) ^ (k + 1)
          = ((x - y) + y) * (x - y) ^ (k + 1) := congrArg (· * _) hsplit
        _ = (x - y) ^ (k + 2) + y * (x - y) ^ (k + 1) := by ring
    calc x ^ (k + 2)
        = x * x ^ (k + 1) := by ring
      _ ≤ x * ((x - y) ^ (k + 1) + (k + 1) * y * x ^ k) := Nat.mul_le_mul_left x ih
      _ = x * (x - y) ^ (k + 1) + (k + 1) * y * x ^ (k + 1) := by ring
      _ = (x - y) ^ (k + 2) + y * (x - y) ^ (k + 1) + (k + 1) * y * x ^ (k + 1) := by rw [hmul]
      _ ≤ (x - y) ^ (k + 2) + y * x ^ (k + 1) + (k + 1) * y * x ^ (k + 1) :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left y hsub_le) _) _
      _ = (x - y) ^ (k + 2) + (k + 1 + 1) * y * x ^ (k + 1) := by ring

private theorem pow_le_two_mul_sub_pow {x y k : ℕ} (hy : y ≤ x) (h : 2 * k * y ≤ x) :
    x ^ k ≤ 2 * (x - y) ^ k := by
  cases k with
  | zero => simp only [pow_zero, mul_one, Nat.one_le_ofNat]
  | succ k =>
    have h1 := pow_le_sub_pow_add_mul x y hy k
    have h2 : 2 * ((k + 1) * y * x ^ k) ≤ x ^ (k + 1) := by
      calc 2 * ((k + 1) * y * x ^ k)
          = (2 * (k + 1) * y) * x ^ k := by ring
        _ ≤ x * x ^ k := Nat.mul_le_mul_right _ h
        _ = x ^ (k + 1) := by ring
    omega

private theorem choose_half_le_two_mul_choose_half_right {m ℓ : ℕ}
    (hℓ6 : 6 ≤ ℓ) (h2ℓ : 2 * ℓ ^ 2 ≤ m) :
    (6 + m - ℓ).choose ((6 + m - ℓ) / 2) ≤ 2 * (6 + m - ℓ).choose (m / 2) := by
  set t := 6 + m - ℓ
  set a := t / 2
  set b := m / 2
  have hℓsq : ℓ ≤ ℓ ^ 2 := by
    calc ℓ = ℓ * 1 := (mul_one ℓ).symm
      _ ≤ ℓ * ℓ := Nat.mul_le_mul_left ℓ (by omega)
      _ = ℓ ^ 2 := by ring
  have hbt : b ≤ t := by omega
  have hab : a ≤ b := by omega
  set δ := b - a
  have hratio : t.choose a * (t - b + 1) ^ δ ≤ t.choose b * b ^ δ := by
    have h := Nat.choose_sub_mul_pow_le (m := t) (ℓ := b) (s := δ) (Nat.sub_le b a) hbt
    rwa [Nat.sub_sub_self hab] at h
  have hpow : b ^ δ ≤ 2 * (t - b + 1) ^ δ := by
    by_cases hle : b ≤ t - b + 1
    · calc b ^ δ
          ≤ (t - b + 1) ^ δ := Nat.pow_le_pow_left hle δ
        _ ≤ 2 * (t - b + 1) ^ δ := Nat.le_mul_of_pos_left _ (by omega)
    · set y := b - (t - b + 1)
      have hy : y ≤ b := Nat.sub_le _ _
      have hby : b - y = t - b + 1 := Nat.sub_sub_self (by omega)
      have h2δ : 2 * δ ≤ ℓ := by omega
      have hyℓ : y ≤ ℓ := by omega
      have h2δy : 2 * δ * y ≤ b := by
        calc 2 * δ * y
            ≤ ℓ * ℓ := Nat.mul_le_mul h2δ hyℓ
          _ = ℓ ^ 2 := by ring
          _ ≤ b := by omega
      have hres := pow_le_two_mul_sub_pow hy h2δy
      rwa [hby] at hres
  have hpos : 0 < (t - b + 1) ^ δ := pow_pos (Nat.succ_pos _) δ
  refine Nat.le_of_mul_le_mul_right (?_ :
    t.choose a * (t - b + 1) ^ δ ≤ 2 * t.choose b * (t - b + 1) ^ δ) hpos
  calc t.choose a * (t - b + 1) ^ δ
      ≤ t.choose b * b ^ δ := hratio
    _ ≤ t.choose b * (2 * (t - b + 1) ^ δ) := Nat.mul_le_mul_left _ hpow
    _ = 2 * t.choose b * (t - b + 1) ^ δ := by ring

private theorem exists_max_switching_param {m s d : ℕ}
    (hs : 6 ≤ s) (hd1 : 1 ≤ d) (hn : s * (16 * s + 1) ^ d ≤ 6 + m) :
    ∃ s', s ≤ s' ∧ s' * (16 * s' + 1) ^ d ≤ 6 + m ∧
      2 * ((6 + m) / (16 * s' + 1) ^ d) ^ 2 ≤ m := by
  let n := 6 + m
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun s' => s' * (16 * s' + 1) ^ d ≤ n
  have hs_le_n : s ≤ n :=
    (Nat.le_mul_of_pos_right s (pow_pos (by omega) d)).trans hn
  have hs_mem : s ∈ S :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hn⟩
  let s' := S.max' ⟨s, hs_mem⟩
  have hs'_mem : s' ∈ S := Finset.max'_mem S ⟨s, hs_mem⟩
  have hss' : s ≤ s' := Finset.le_max' S s hs_mem
  have hs'_le : s' * (16 * s' + 1) ^ d ≤ n := (Finset.mem_filter.1 hs'_mem).2
  have hs'_gt : n < (s' + 1) * (16 * (s' + 1) + 1) ^ d := by
    by_contra hle
    push Not at hle
    have hsucc_le_n : s' + 1 ≤ n :=
      (Nat.le_mul_of_pos_right (s' + 1) (pow_pos (by omega) d)).trans hle
    have hsucc_mem : s' + 1 ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hle⟩
    have hle_max := Finset.le_max' S (s' + 1) hsucc_mem
    omega
  refine ⟨s', hss', hs'_le, ?_⟩
  set q := 16 * s' + 1
  set ℓ := n / q ^ d
  have hq : 97 ≤ q := by omega
  have hq16 : (q + 16) ^ 2 ≤ 2 * q ^ 2 := by
    have h32 : 32 * q + 256 ≤ q * q := by
      calc 32 * q + 256
          ≤ 32 * q + 3 * q := by omega
        _ = 35 * q := by ring
        _ ≤ q * q := Nat.mul_le_mul_right q (by omega)
    calc (q + 16) ^ 2
        = q * q + (32 * q + 256) := by ring
      _ ≤ q * q + q * q := Nat.add_le_add_left h32 _
      _ = 2 * q ^ 2 := by ring
  have hqpow : (q + 16) ^ (2 * d) ≤ 2 ^ d * q ^ (2 * d) := by
    calc (q + 16) ^ (2 * d)
        = ((q + 16) ^ 2) ^ d := pow_mul _ _ _
      _ ≤ (2 * q ^ 2) ^ d := Nat.pow_le_pow_left hq16 d
      _ = 2 ^ d * (q ^ 2) ^ d := mul_pow _ _ _
      _ = 2 ^ d * q ^ (2 * d) := by rw [← pow_mul]
  have hℓmul : ℓ * q ^ d ≤ (s' + 1) * (q + 16) ^ d := by
    have h1 : ℓ * q ^ d ≤ n := Nat.div_mul_le_self n (q ^ d)
    have hqeq : 16 * (s' + 1) + 1 = q + 16 := by omega
    rw [hqeq] at hs'_gt
    exact h1.trans hs'_gt.le
  have hℓsq : ℓ ^ 2 ≤ (s' + 1) ^ 2 * 2 ^ d := by
    have hpos : 0 < q ^ (2 * d) := pow_pos (by omega) (2 * d)
    refine Nat.le_of_mul_le_mul_right (?_ :
      ℓ ^ 2 * q ^ (2 * d) ≤ (s' + 1) ^ 2 * 2 ^ d * q ^ (2 * d)) hpos
    calc ℓ ^ 2 * q ^ (2 * d)
        = (ℓ * q ^ d) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm d 2]
      _ ≤ ((s' + 1) * (q + 16) ^ d) ^ 2 := Nat.pow_le_pow_left hℓmul 2
      _ = (s' + 1) ^ 2 * (q + 16) ^ (2 * d) := by rw [mul_pow, ← pow_mul, mul_comm d 2]
      _ ≤ (s' + 1) ^ 2 * (2 ^ d * q ^ (2 * d)) := Nat.mul_le_mul_left _ hqpow
      _ = (s' + 1) ^ 2 * 2 ^ d * q ^ (2 * d) := by ring
  have hbase_all : ∀ k : ℕ, 2 * (s' + 1) ^ 2 * 2 ^ (k + 1) + 6 ≤ s' * q ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      have hs6 : 6 ≤ s' := by omega
      have h1 : 8 * s' + 10 ≤ 12 * s' * s' := by
        calc 8 * s' + 10
            ≤ 8 * s' + 2 * s' := by omega
          _ = 10 * s' := by ring
          _ ≤ (12 * s') * s' := Nat.mul_le_mul_right s' (by omega)
      have hsq : 4 * (s' + 1) ^ 2 + 6 ≤ s' * (16 * s' + 1) := by
        calc 4 * (s' + 1) ^ 2 + 6
            = 4 * s' * s' + (8 * s' + 10) := by ring
          _ ≤ 4 * s' * s' + 12 * s' * s' := Nat.add_le_add_left h1 _
          _ = 16 * s' * s' := by ring
          _ ≤ s' * (16 * s' + 1) := by
              have : s' * (16 * s' + 1) = 16 * s' * s' + s' := by ring
              omega
      have hsq' : 2 * (s' + 1) ^ 2 * 2 + 6 ≤ s' * (16 * s' + 1) := by omega
      simpa only [Nat.zero_add, pow_one, q] using hsq'
    | succ k ih =>
      calc 2 * (s' + 1) ^ 2 * 2 ^ (k + 2) + 6
          ≤ 2 * (2 * (s' + 1) ^ 2 * 2 ^ (k + 1) + 6) := by
            have : 2 * (s' + 1) ^ 2 * 2 ^ (k + 2) = 2 * (2 * (s' + 1) ^ 2 * 2 ^ (k + 1)) := by
              rw [pow_succ]; ring
            omega
        _ ≤ 2 * (s' * q ^ (k + 1)) := Nat.mul_le_mul_left 2 ih
        _ ≤ q * (s' * q ^ (k + 1)) := Nat.mul_le_mul_right _ (by omega)
        _ = s' * q ^ (k + 2) := by rw [pow_succ]; ring
  have hbase : 2 * (s' + 1) ^ 2 * 2 ^ d + 6 ≤ s' * q ^ d := by
    have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel hd1
    simpa only [hd_eq] using hbase_all (d - 1)
  have hfinal : 2 * ℓ ^ 2 + 6 ≤ n := by
    calc 2 * ℓ ^ 2 + 6
        ≤ 2 * ((s' + 1) ^ 2 * 2 ^ d) + 6 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hℓsq) 6
      _ = 2 * (s' + 1) ^ 2 * 2 ^ d + 6 := by ring
      _ ≤ s' * q ^ d := hbase
      _ ≤ n := hs'_le
  omega

/-- Unbounded-fan-in `AC⁰` circuit size lower bound `2 ^ s ≤ 2 * (6 + m + 1) ^ 7 * C.size` on the
fixed `(s, d)`-independent asymmetric, zero-Euler-characteristic family
`wedgeJoinSkeleton m (m / 2)` for every depth `d ≥ 1`.

Unlike `ac0_size_lower_bound_wedgeJoinSkeleton`, the threshold `r = m / 2` depends only on `m` (not
on `s` or `d`), establishing a finite exponential depth-`d` size lower bound across all `6 ≤ s`,
`1 ≤ d`, `s * (16 * s + 1) ^ d ≤ 6 + m` on the single `m`-indexed family
`(wedgeJoinSkeleton m (m / 2)).outsideIndicator`. -/
theorem ac0_size_lower_bound_wedgeJoinSkeleton_half {m s d : ℕ}
    (hs : 6 ≤ s) (hd1 : 1 ≤ d) (hn : s * (16 * s + 1) ^ d ≤ 6 + m)
    {C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature (6 + m) 1}
    (hC : C.Computes Cslib.Circuits.Boolean.Unbounded.interpretation
      (Cslib.Circuits.single (wedgeJoinSkeleton m (m / 2)).outsideIndicator))
    (hd : C.depth ≤ d) :
    2 ^ s ≤ 2 * (6 + m + 1) ^ 7 * C.size := by
  obtain ⟨s', hss', hs'_le, h2ℓ⟩ := exists_max_switching_param hs hd1 hn
  let n := 6 + m
  let ℓ := n / (16 * s' + 1) ^ d
  have hs'6 : 6 ≤ s' := hs.trans hss'
  have hs'ℓ : s' ≤ ℓ := Nat.le_div_pow_of_mul_pow_le (by omega) le_rfl hs'_le
  have hℓn : ℓ ≤ n := Nat.div_le_self n _
  have hpers := wedgeJoinSkeleton_hasLinkPersistenceCount
    (m := m) (r := m / 2) (ℓ := ℓ) (s := s') hs'6 hs'ℓ hℓn
  have hlb := ac0_size_lower_bound_of_hasLinkPersistenceCount hC hd (by omega) hs'_le hpers
  let M := m.choose (ℓ - 6) * (n - ℓ).choose (m / 2)
  let Ntot := n.choose ℓ * 2 ^ (n - ℓ)
  have hNpos : 0 < Ntot :=
    Nat.mul_pos (Nat.choose_pos hℓn) (pow_pos (by norm_num) (n - ℓ))
  have hratio : Ntot ≤ 2 * (n + 1) ^ 7 * M := by
    have hc1 : n.choose ℓ ≤ n ^ 6 * m.choose (ℓ - 6) := by
      have h := choose_le_pow_mul_choose_sub 6 (n := n) (ℓ := ℓ) (by omega) hℓn
      simpa only [n, Nat.add_sub_cancel_left] using h
    have hc2 : 2 ^ (n - ℓ) ≤ (n - ℓ + 1) * (n - ℓ).choose ((n - ℓ) / 2) :=
      two_pow_le_succ_mul_choose_half (n - ℓ)
    have hc3 : (n - ℓ).choose ((n - ℓ) / 2) ≤ 2 * (n - ℓ).choose (m / 2) :=
      choose_half_le_two_mul_choose_half_right (by omega) h2ℓ
    have hpow : n ^ 6 * (n - ℓ + 1) ≤ (n + 1) ^ 7 := by
      have h1 : n ^ 6 ≤ (n + 1) ^ 6 := Nat.pow_le_pow_left (Nat.le_succ n) 6
      have h2 : n - ℓ + 1 ≤ n + 1 := by omega
      calc n ^ 6 * (n - ℓ + 1)
          ≤ (n + 1) ^ 6 * (n + 1) := Nat.mul_le_mul h1 h2
        _ = (n + 1) ^ 7 := by ring
    calc Ntot
        = n.choose ℓ * 2 ^ (n - ℓ) := rfl
      _ ≤ (n ^ 6 * m.choose (ℓ - 6)) * ((n - ℓ + 1) * (n - ℓ).choose ((n - ℓ) / 2)) :=
          Nat.mul_le_mul hc1 hc2
      _ ≤ (n ^ 6 * m.choose (ℓ - 6)) * ((n - ℓ + 1) * (2 * (n - ℓ).choose (m / 2))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc3)
      _ = 2 * (n ^ 6 * (n - ℓ + 1)) * M := by ring
      _ ≤ 2 * (n + 1) ^ 7 * M :=
          Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 hpow)
  have hmain : 2 ^ s' ≤ 2 * (n + 1) ^ 7 * C.size := by
    refine Nat.le_of_mul_le_mul_right
      (?_ : 2 ^ s' * Ntot ≤ 2 * (n + 1) ^ 7 * C.size * Ntot) hNpos
    calc 2 ^ s' * Ntot
        ≤ 2 ^ s' * (2 * (n + 1) ^ 7 * M) := Nat.mul_le_mul_left _ hratio
      _ = 2 * (n + 1) ^ 7 * (2 ^ s' * M) := by ring
      _ ≤ 2 * (n + 1) ^ 7 * (C.size * Ntot) := Nat.mul_le_mul_left _ hlb
      _ = 2 * (n + 1) ^ 7 * C.size * Ntot := by ring
  exact (Nat.pow_le_pow_right (by omega) hss').trans hmain

end AbstractSimplicialComplex

end Cslib.Combinatorics
