/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.SubspaceRankEntropy
import CslibFrontier.Foundations.LinearAlgebra.FinSpan
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Finite-Field Extreme Rays of `IngletonCone 4`

This module constructs explicit subspace arrangements over $\mathbb{F}_2$ and $\mathbb{F}_3$
realizing the rank-1 rays and the 8 canonical non-rank-1 extreme rays of `IngletonCone 4` inside
`SubspaceRankCone 4`:
- rank-1 rays (`muToVec_mem_of_nonneg`): every nonnegative atom assignment yields a vector in
  `SubspaceRankCone 4` over $\mathbb{F}_2$;
- six small-ambient rays (`rayU34B`, `rayU24B`, `rayU23B`, `rayU23SpanB`, `rayPlaneB`, `rayDupB`),
  certified over $\mathbb{F}_2$ or $\mathbb{F}_3$ by explicit span enumeration (`spanList`);
- two higher-dimensional rays (`rayStar4B` in $\mathbb{F}_2^4$ and `rayQuad5B` in $\mathbb{F}_2^5$),
  certified via pivot bases (`IsPivotBasis`, `IsFullPivotBasis`).

## Main definitions

- `Cslib.Probability.PMF.IngletonConeFour.evalBool4`: evaluates a four-Boolean rank table on
  `Finset (Fin 4)`.
- `Cslib.Probability.PMF.IngletonConeFour.muToVec`: sums an atom measure `μ : Finset (Fin 4) → ℝ`
  over all atoms meeting `S`.
- `Cslib.Probability.PMF.IngletonConeFour.rayU34B`, `rayU24B`, `rayU23B`, `rayU23SpanB`,
  `rayStar4B`, `rayPlaneB`, `rayDupB`, `rayQuad5B`: Boolean rank tables for the 8 canonical
  non-rank-1 extreme rays of `IngletonCone 4`.

## Main results

- `Cslib.Probability.PMF.IngletonConeFour.muToVec_mem_of_nonneg`: nonnegative atom measures belong
  to `SubspaceRankCone 4`.
- `Cslib.Probability.PMF.IngletonConeFour.rayU34_mem`, `rayU24_mem`, `rayU23_mem`,
  `rayU23Span_mem`, `rayStar4_mem`, `rayPlane_mem`, `rayDup_mem`, `rayQuad5_mem`: membership of
  each canonical extreme ray in `SubspaceRankCone 4`.

## Implementation notes

The six rays in ambient dimension $\le 3$ are verified in one kernel `decide` call each by
comparing `spanList` cardinality against $p^{f(b_0,b_1,b_2,b_3)}$ via `selectGens`. For the
4- and 5-dimensional rays (`rayStar4B`, `rayQuad5B`), enumerating full spans over $\mathbb{F}_2$
is avoided by supplying explicit triangular pivot witnesses packaged in the `Prop`-valued
structures `IsPivotBasis` and `IsFullPivotBasis`.

## References

- [HammerRomashchenkoShenVereshchagin2000] D. Hammer, A. Romashchenko, A. Shen, and
  N. Vereshchagin, *Inequalities for Shannon entropy and Kolmogorov complexity*, J. Comput. System
  Sci. 60(2):442–464, 2000 (not inspected directly; consulted via [Kinser2011], §1.2, p. 2).
- [Kinser2011] R. Kinser, *New inequalities for subspace arrangements*, J. Combin. Theory Ser. A
  118(1):152–161, 2011 (`arXiv:0905.1519v3`).
-/

public section

namespace Cslib.Probability.PMF.IngletonConeFour

open scoped BigOperators
open Cslib.LinearAlgebra

/-! ### Boolean Rank Tables and Rank-1 Rays -/

/-- Evaluates a four-Boolean rank table `f` on a subset `S : Finset (Fin 4)` as a real vector. -/
@[expose] def evalBool4 (f : Bool → Bool → Bool → Bool → ℕ) (S : Finset (Fin 4)) : ℝ :=
  (f (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
     (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S)) : ℝ)

/-- Concatenates the generator lists selected by the four Boolean membership flags. -/
private def selectGens {α : Type*} (gens : Fin 4 → List α) (b0 b1 b2 b3 : Bool) : List α :=
  (if b0 then gens 0 else []) ++ (if b1 then gens 1 else []) ++
  (if b2 then gens 2 else []) ++ (if b3 then gens 3 else [])

private lemma fin4_iSup_eq_of_mem {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (W : Fin 4 → Submodule R M) (S : Finset (Fin 4)) :
    (⨆ i ∈ S, W i) =
      (if (0 : Fin 4) ∈ S then W 0 else ⊥) ⊔ (if (1 : Fin 4) ∈ S then W 1 else ⊥) ⊔
      (if (2 : Fin 4) ∈ S then W 2 else ⊥) ⊔ (if (3 : Fin 4) ∈ S then W 3 else ⊥) := by
  apply le_antisymm
  · refine iSup₂_le fun i hi => ?_
    fin_cases i
    · exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (by simp_all)))
    · exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_right (by simp_all)))
    · exact le_sup_of_le_left (le_sup_of_le_right (by simp_all))
    · exact le_sup_of_le_right (by simp_all)
  · refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;>
      · split_ifs with h
        · exact le_biSup W h
        · exact bot_le

private lemma evalBool4_mem_of_spanList {p m : ℕ} [Fact (Nat.Prime p)]
    (gens : Fin 4 → List (Fin m → ZMod p))
    (f : Bool → Bool → Bool → Bool → ℕ)
    (hcheck : ∀ b0 b1 b2 b3 : Bool,
      (spanList (selectGens gens b0 b1 b2 b3)).length = p ^ f b0 b1 b2 b3) :
    evalBool4 f ∈ SubspaceRankCone 4 := by
  let W : Fin 4 → Submodule (ZMod p) (Fin m → ZMod p) :=
    fun i => Submodule.span (ZMod p) ((gens i).toFinset : Set (Fin m → ZMod p))
  -- Identify `subspaceRankVec W` pointwise with `evalBool4 f` via `spanList` cardinality.
  have heq : subspaceRankVec W = evalBool4 f := by
    funext S
    let b0 := decide ((0 : Fin 4) ∈ S)
    let b1 := decide ((1 : Fin 4) ∈ S)
    let b2 := decide ((2 : Fin 4) ∈ S)
    let b3 := decide ((3 : Fin 4) ∈ S)
    let vs := selectGens gens b0 b1 b2 b3
    have hif : ∀ i : Fin 4,
        Submodule.span (ZMod p)
          (((if decide (i ∈ S) then gens i else []).toFinset : Set (Fin m → ZMod p))) =
        if i ∈ S then W i else ⊥ := fun i => by
      by_cases hi : i ∈ S <;> simp [W, hi]
    have hU_eq :
        (⨆ i ∈ S, W i) = Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p)) := by
      rw [fin4_iSup_eq_of_mem]
      simp only [vs, selectGens, b0, b1, b2, b3, List.toFinset_append, Finset.coe_union,
        Submodule.span_union, hif]
    unfold subspaceRankVec evalBool4
    rw [hU_eq, finrank_span_eq_of_spanList_length vs (hcheck b0 b1 b2 b3)]
  rw [← heq]
  exact IsSubspaceRankCone.of_subspace ⟨ZMod p, inferInstance, inferInstance, m, W, rfl⟩

private def rayRank1 (M : Finset (Fin 4)) : Finset (Fin 4) → ℝ :=
  fun S => if (M ∩ S).Nonempty then 1 else 0

private lemma rayRank1_mem (M : Finset (Fin 4)) : rayRank1 M ∈ SubspaceRankCone 4 := by
  let W : Fin 4 → Submodule (ZMod 2) (Fin 1 → ZMod 2) :=
    fun i => if i ∈ M then ⊤ else ⊥
  refine IsSubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 1, W, ?_⟩
  funext S
  unfold rayRank1 subspaceRankVec
  by_cases hne : (M ∩ S).Nonempty
  · simp only [hne, ↓reduceIte]
    obtain ⟨i, hi⟩ := hne
    have htop : (⨆ j ∈ S, W j) = ⊤ := top_unique (by
      have hiM : i ∈ M := (Finset.mem_inter.mp hi).1
      have hiS : i ∈ S := (Finset.mem_inter.mp hi).2
      have hWi : W i = ⊤ := by simp [W, hiM]
      exact hWi ▸ le_biSup W hiS)
    rw [htop, finrank_top, Module.finrank_pi]
    norm_num
  · simp only [hne, ↓reduceIte]
    have hbot : (⨆ j ∈ S, W j) = ⊥ := bot_unique (iSup₂_le fun j hj => by
      have hjM : j ∉ M := fun hm => hne ⟨j, Finset.mem_inter.mpr ⟨hm, hj⟩⟩
      simp [W, hjM])
    rw [hbot]
    simp

/-- Entropy-style set function induced by an atom assignment `μ : Finset (Fin 4) → ℝ`,
summing `μ A` over all subsets `A` intersecting `S`. -/
@[expose] def muToVec (μ : Finset (Fin 4) → ℝ) : Finset (Fin 4) → ℝ :=
  fun S => ∑ A ∈ (Finset.univ.filter fun A : Finset (Fin 4) => (A ∩ S).Nonempty), μ A

private lemma muToVec_eq_sum_rayRank1 (μ : Finset (Fin 4) → ℝ) :
    muToVec μ = fun S => ∑ A : Finset (Fin 4), μ A * rayRank1 A S := by
  funext S
  unfold muToVec rayRank1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring

/-- Any nonnegative atom assignment induces a vector in `SubspaceRankCone 4` as a conic
combination of the 15 rank-1 subspace rays over $\mathbb{F}_2$. -/
theorem muToVec_mem_of_nonneg {μ : Finset (Fin 4) → ℝ} (hnn : ∀ A, 0 ≤ μ A) :
    muToVec μ ∈ SubspaceRankCone 4 := by
  rw [muToVec_eq_sum_rayRank1]
  exact subspaceRankCone_sum_mem Finset.univ fun A _ =>
    IsSubspaceRankCone.smul (hnn A) (rayRank1_mem A)

/-- Explicit 16-case enumeration of all subsets of `Fin 4`. -/
theorem finset_fin4_cases (A : Finset (Fin 4)) :
    A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {3} ∨
    A = {0, 1} ∨ A = {0, 2} ∨ A = {0, 3} ∨ A = {1, 2} ∨ A = {1, 3} ∨ A = {2, 3} ∨
    A = {1, 2, 3} ∨ A = {0, 2, 3} ∨ A = {0, 1, 3} ∨ A = {0, 1, 2} ∨ A = Finset.univ := by
  have hall : (Finset.univ : Finset (Finset (Fin 4))) =
      {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
       {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}, Finset.univ} := by decide
  have hmem : A ∈ ({∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
      {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}, Finset.univ} : Finset (Finset (Fin 4))) :=
    hall ▸ Finset.mem_univ A
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

/-! ### Boolean Rank Tables of the 8 Canonical Non-Rank-1 Extreme Rays -/

/-- Number of `true` flags among four Booleans. -/
@[expose] def bcount (b0 b1 b2 b3 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0)

/-- Rank table of the uniform matroid $U_{3,4}$. -/
@[expose] def rayU34B (b0 b1 b2 b3 : Bool) : ℕ := min 3 (bcount b0 b1 b2 b3)

/-- Rank table of the uniform matroid $U_{2,4}$ (realized over $\mathbb{F}_3$). -/
@[expose] def rayU24B (b0 b1 b2 b3 : Bool) : ℕ := min 2 (bcount b0 b1 b2 b3)

/-- Rank table of $U_{2,3}$ supported on `{1, 2, 3}` with coordinate `0` trivial. -/
@[expose] def rayU23B (_ b1 b2 b3 : Bool) : ℕ := min 2 (bcount false b1 b2 b3)

/-- Rank table of spanned $U_{2,3}$ with coordinate `0` spanning the full 2-dimensional ambient
space. -/
@[expose] def rayU23SpanB (b0 b1 b2 b3 : Bool) : ℕ :=
  if b0 then 2 else min 2 (bcount false b1 b2 b3)

/-- Rank table of the 4-dimensional star ray with 1-dimensional center at coordinate `0`. -/
@[expose] def rayStar4B (b0 b1 b2 b3 : Bool) : ℕ :=
  let c := bcount b0 b1 b2 b3
  if c = 0 then 0 else if b0 ∧ c = 1 then 1 else if c = 1 then 2 else if b0 ∧ c = 2 then 3 else 4

/-- Rank table of the 3-dimensional plane ray with 2-dimensional center at coordinate `0`. -/
@[expose] def rayPlaneB (b0 b1 b2 b3 : Bool) : ℕ :=
  let c := bcount b0 b1 b2 b3
  if c = 0 then 0 else if b0 ∧ c = 1 then 2 else if c = 1 then 1 else if !b0 ∧ c = 2 then 2 else 3

/-- Rank table of the duplicated-element ray over $\mathbb{F}_2^2$ with coordinates `0` and `1`
coinciding. -/
@[expose] def rayDupB (b0 b1 b2 b3 : Bool) : ℕ :=
  if !(b0 || b1 || b2 || b3) then 0
  else if (!b2 && !b3) || (!b0 && !b1 && (b2 != b3)) then 1 else 2

/-- Rank table of the 5-dimensional pairwise-4 ray (four 2-dimensional subspaces in $\mathbb{F}_2^5$
whose pairwise sums have dimension 4 and whose triple sums span the whole space). -/
@[expose] def rayQuad5B (b0 b1 b2 b3 : Bool) : ℕ :=
  let c := bcount b0 b1 b2 b3
  if c = 0 then 0 else if c = 1 then 2 else if c = 2 then 4 else 5

/-! ### Realizations of the Six Small-Ambient Rays via `spanList` -/

/-- $U_{3,4}$ lies in `SubspaceRankCone 4` (realized over $\mathbb{F}_2^3$). -/
theorem rayU34_mem : evalBool4 rayU34B ∈ SubspaceRankCone 4 :=
  evalBool4_mem_of_spanList (p := 2) (m := 3)
    ![[![1, 0, 0]], [![0, 1, 0]], [![0, 0, 1]], [![1, 1, 1]]] rayU34B (by decide)

/-- $U_{2,4}$ lies in `SubspaceRankCone 4` (realized over $\mathbb{F}_3^2$). -/
theorem rayU24_mem : evalBool4 rayU24B ∈ SubspaceRankCone 4 :=
  @evalBool4_mem_of_spanList 3 2 ⟨Nat.prime_three⟩
    ![[![1, 0]], [![0, 1]], [![1, 1]], [![1, 2]]] rayU24B (by decide)

/-- $U_{2,3}$ on `{1, 2, 3}` lies in `SubspaceRankCone 4` (realized over $\mathbb{F}_2^2$). -/
theorem rayU23_mem : evalBool4 rayU23B ∈ SubspaceRankCone 4 :=
  evalBool4_mem_of_spanList (p := 2) (m := 2)
    ![[], [![1, 0]], [![0, 1]], [![1, 1]]] rayU23B (by decide)

/-- Spanned $U_{2,3}$ lies in `SubspaceRankCone 4` (realized over $\mathbb{F}_2^2$). -/
theorem rayU23Span_mem : evalBool4 rayU23SpanB ∈ SubspaceRankCone 4 :=
  evalBool4_mem_of_spanList (p := 2) (m := 2)
    ![[![1, 0], ![0, 1]], [![1, 0]], [![0, 1]], [![1, 1]]] rayU23SpanB (by decide)

/-- The 3-dimensional plane ray lies in `SubspaceRankCone 4` (realized over $\mathbb{F}_2^3$). -/
theorem rayPlane_mem : evalBool4 rayPlaneB ∈ SubspaceRankCone 4 :=
  evalBool4_mem_of_spanList (p := 2) (m := 3)
    ![[![1, 1, 0], ![0, 1, 1]], [![1, 0, 0]], [![0, 1, 0]], [![0, 0, 1]]] rayPlaneB (by decide)

/-- The duplicated-element ray lies in `SubspaceRankCone 4` (realized over $\mathbb{F}_2^2$). -/
theorem rayDup_mem : evalBool4 rayDupB ∈ SubspaceRankCone 4 :=
  evalBool4_mem_of_spanList (p := 2) (m := 2)
    ![[![1, 0]], [![1, 0]], [![0, 1]], [![1, 1]]] rayDupB (by decide)

/-! ### Pivot-Basis Realizations of the 4- and 5-Dimensional Rays -/

section PivotRealizations

variable {m : ℕ} (G : Fin 4 → Fin 2 → Fin m → ZMod 2)

/-- Certificate that `π` selects a `d`-element triangular pivot basis spanning all generators of
`G` indexed by `S`. -/
private structure IsPivotBasis {d : ℕ} (S : Finset (Fin 4))
    (π : Fin d → Fin 4 × Fin 2) (j : Fin d → Fin m) : Prop where
  mem_set : ∀ r, (π r).1 ∈ S
  covers : ∀ k : Fin 4, k ∈ S → ∀ t : Fin 2, ∃ r, G (π r).1 (π r).2 = G k t
  diag_ne_zero : ∀ r, G (π r).1 (π r).2 (j r) ≠ 0
  lower_eq_zero : ∀ r s, r < s → G (π s).1 (π s).2 (j r) = 0

private instance instDecidableIsPivotBasis {d : ℕ} (S : Finset (Fin 4))
    (π : Fin d → Fin 4 × Fin 2) (j : Fin d → Fin m) :
    Decidable (IsPivotBasis G S π j) :=
  decidable_of_iff
    ((∀ r, (π r).1 ∈ S) ∧
      (∀ k : Fin 4, k ∈ S → ∀ t : Fin 2, ∃ r, G (π r).1 (π r).2 = G k t) ∧
      (∀ r, G (π r).1 (π r).2 (j r) ≠ 0) ∧
      (∀ r s, r < s → G (π s).1 (π s).2 (j r) = 0))
    ⟨fun ⟨hS, hcov, hd, ht⟩ => ⟨hS, hcov, hd, ht⟩,
     fun h => ⟨h.mem_set, h.covers, h.diag_ne_zero, h.lower_eq_zero⟩⟩

/-- Certificate that `π` selects `m` linearly independent triangular-pivot generators from `S`,
forcing the spanned subspace to have full dimension `m`. -/
private structure IsFullPivotBasis (S : Finset (Fin 4))
    (π : Fin m → Fin 4 × Fin 2) (j : Fin m → Fin m) : Prop where
  mem_set : ∀ r, (π r).1 ∈ S
  diag_ne_zero : ∀ r, G (π r).1 (π r).2 (j r) ≠ 0
  lower_eq_zero : ∀ r s, r < s → G (π s).1 (π s).2 (j r) = 0

private instance instDecidableIsFullPivotBasis (S : Finset (Fin 4))
    (π : Fin m → Fin 4 × Fin 2) (j : Fin m → Fin m) :
    Decidable (IsFullPivotBasis G S π j) :=
  decidable_of_iff
    ((∀ r, (π r).1 ∈ S) ∧
      (∀ r, G (π r).1 (π r).2 (j r) ≠ 0) ∧
      (∀ r s, r < s → G (π s).1 (π s).2 (j r) = 0))
    ⟨fun ⟨hS, hd, ht⟩ => ⟨hS, hd, ht⟩,
     fun h => ⟨h.mem_set, h.diag_ne_zero, h.lower_eq_zero⟩⟩

private lemma evalBool4_mem_of_gens (f : Bool → Bool → Bool → Bool → ℕ)
    (h : ∀ S : Finset (Fin 4),
      Module.finrank (ZMod 2) ↥(⨆ k ∈ S, Submodule.span (ZMod 2) (Set.range (G k))) =
        f (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
          (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S))) :
    evalBool4 f ∈ SubspaceRankCone 4 := by
  refine IsSubspaceRankCone.of_subspace
    ⟨ZMod 2, inferInstance, inferInstance, m,
      fun i => Submodule.span (ZMod 2) (Set.range (G i)), ?_⟩
  funext S
  simp only [subspaceRankVec, evalBool4, h S]

private lemma finrank_iSup_eq_of_pivot {d k : ℕ} (S : Finset (Fin 4))
    (π : Fin d → Fin 4 × Fin 2) (j : Fin d → Fin m) (hchk : IsPivotBasis G S π j)
    (hdk : d = k := by decide) :
    Module.finrank (ZMod 2) ↥(⨆ i ∈ S, Submodule.span (ZMod 2) (Set.range (G i))) = k :=
  hdk ▸ finrank_eq_of_pivot (b := fun r => G (π r).1 (π r).2)
    (fun r => le_biSup (fun i => Submodule.span (ZMod 2) (Set.range (G i))) (hchk.mem_set r)
      (Submodule.subset_span ⟨(π r).2, rfl⟩))
    (iSup₂_le fun i hi => Submodule.span_le.mpr (Set.range_subset_iff.mpr fun t => by
      obtain ⟨r, hr⟩ := hchk.covers i hi t
      exact Submodule.subset_span ⟨r, hr⟩))
    j hchk.diag_ne_zero hchk.lower_eq_zero

private lemma finrank_iSup_full_of_pivot (S : Finset (Fin 4))
    (π : Fin m → Fin 4 × Fin 2) (j : Fin m → Fin m) (hchk : IsFullPivotBasis G S π j) :
    Module.finrank (ZMod 2) ↥(⨆ k ∈ S, Submodule.span (ZMod 2) (Set.range (G k))) = m := by
  let v : Fin m → Fin m → ZMod 2 := fun r => G (π r).1 (π r).2
  refine le_antisymm
    (by simpa using Submodule.finrank_le (⨆ k ∈ S, Submodule.span (ZMod 2) (Set.range (G k)))) ?_
  calc m = Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (Set.range v)) := by
        simpa using
          (finrank_span_eq_card
            (linearIndependent_of_pivot v j hchk.diag_ne_zero hchk.lower_eq_zero)).symm
    _ ≤ Module.finrank (ZMod 2) ↥(⨆ k ∈ S, Submodule.span (ZMod 2) (Set.range (G k))) :=
        Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun r =>
          le_biSup (fun k => Submodule.span (ZMod 2) (Set.range (G k))) (hchk.mem_set r)
            (Submodule.subset_span ⟨(π r).2, rfl⟩)))

end PivotRealizations

private def star4G : Fin 4 → Fin 2 → Fin 4 → ZMod 2
  | 0 => ![![1, 0, 1, 1], ![1, 0, 1, 1]]
  | 1 => ![![1, 0, 0, 0], ![0, 1, 0, 0]]
  | 2 => ![![0, 0, 1, 0], ![0, 0, 0, 1]]
  | 3 => ![![1, 0, 1, 0], ![0, 1, 0, 1]]

/-- The 4-dimensional star ray lies in `SubspaceRankCone 4` (realized over $\mathbb{F}_2^4$). -/
theorem rayStar4_mem : evalBool4 rayStar4B ∈ SubspaceRankCone 4 := by
  refine evalBool4_mem_of_gens star4G rayStar4B fun S => ?_
  -- Verify each of the 16 subsets via an explicit triangular pivot witness.
  rcases finset_fin4_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [rayStar4B, bcount]
  · exact finrank_iSup_eq_of_pivot star4G {0} ![(0, 0)] ![0] (by decide)
  · exact finrank_iSup_eq_of_pivot star4G {1} ![(1, 0), (1, 1)] ![0, 1] (by decide)
  · exact finrank_iSup_eq_of_pivot star4G {2} ![(2, 0), (2, 1)] ![2, 3] (by decide)
  · exact finrank_iSup_eq_of_pivot star4G {3} ![(3, 0), (3, 1)] ![0, 1] (by decide)
  · exact finrank_iSup_eq_of_pivot star4G {0, 1} ![(0, 0), (1, 0), (1, 1)] ![2, 0, 1] (by decide)
  · exact finrank_iSup_eq_of_pivot star4G {0, 2} ![(0, 0), (2, 0), (2, 1)] ![0, 2, 3] (by decide)
  · exact finrank_iSup_eq_of_pivot star4G {0, 3} ![(3, 1), (0, 0), (3, 0)] ![1, 3, 0] (by decide)
  · exact finrank_iSup_full_of_pivot star4G {1, 2}
      ![(1, 0), (1, 1), (2, 0), (2, 1)] ![0, 1, 2, 3] (by decide)
  · exact finrank_iSup_full_of_pivot star4G {1, 3}
      ![(3, 0), (3, 1), (1, 0), (1, 1)] ![2, 3, 0, 1] (by decide)
  · exact finrank_iSup_full_of_pivot star4G {2, 3}
      ![(3, 0), (3, 1), (2, 0), (2, 1)] ![0, 1, 2, 3] (by decide)
  · exact finrank_iSup_full_of_pivot star4G {1, 2, 3}
      ![(1, 0), (1, 1), (2, 0), (2, 1)] ![0, 1, 2, 3] (by decide)
  · exact finrank_iSup_full_of_pivot star4G {0, 2, 3}
      ![(3, 0), (3, 1), (2, 0), (2, 1)] ![0, 1, 2, 3] (by decide)
  · exact finrank_iSup_full_of_pivot star4G {0, 1, 3}
      ![(3, 0), (3, 1), (1, 0), (1, 1)] ![2, 3, 0, 1] (by decide)
  · exact finrank_iSup_full_of_pivot star4G {0, 1, 2}
      ![(1, 0), (1, 1), (2, 0), (2, 1)] ![0, 1, 2, 3] (by decide)
  · exact finrank_iSup_full_of_pivot star4G Finset.univ
      ![(1, 0), (1, 1), (2, 0), (2, 1)] ![0, 1, 2, 3] (by decide)

private def quad5G : Fin 4 → Fin 2 → Fin 5 → ZMod 2
  | 0 => ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0]]
  | 1 => ![![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]]
  | 2 => ![![0, 0, 0, 0, 1], ![1, 0, 1, 0, 0]]
  | 3 => ![![0, 1, 1, 0, 0], ![0, 0, 0, 1, 1]]

/-- The 5-dimensional pairwise-4 ray lies in `SubspaceRankCone 4` (realized over
$\mathbb{F}_2^5$). -/
theorem rayQuad5_mem : evalBool4 rayQuad5B ∈ SubspaceRankCone 4 := by
  refine evalBool4_mem_of_gens quad5G rayQuad5B fun S => ?_
  -- Verify each of the 16 subsets via an explicit triangular pivot witness.
  rcases finset_fin4_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [rayQuad5B, bcount]
  · exact finrank_iSup_eq_of_pivot quad5G {0} ![(0, 0), (0, 1)] ![0, 1] (by decide)
  · exact finrank_iSup_eq_of_pivot quad5G {1} ![(1, 0), (1, 1)] ![2, 3] (by decide)
  · exact finrank_iSup_eq_of_pivot quad5G {2} ![(2, 0), (2, 1)] ![4, 0] (by decide)
  · exact finrank_iSup_eq_of_pivot quad5G {3} ![(3, 0), (3, 1)] ![1, 3] (by decide)
  · exact finrank_iSup_eq_of_pivot quad5G {0, 1}
      ![(0, 0), (0, 1), (1, 0), (1, 1)] ![0, 1, 2, 3] (by decide)
  · exact finrank_iSup_eq_of_pivot quad5G {0, 2}
      ![(0, 1), (2, 0), (2, 1), (0, 0)] ![1, 4, 2, 0] (by decide)
  · exact finrank_iSup_eq_of_pivot quad5G {0, 3}
      ![(0, 0), (3, 1), (3, 0), (0, 1)] ![0, 3, 2, 1] (by decide)
  · exact finrank_iSup_eq_of_pivot quad5G {1, 2}
      ![(1, 1), (2, 0), (2, 1), (1, 0)] ![3, 4, 0, 2] (by decide)
  · exact finrank_iSup_eq_of_pivot quad5G {1, 3}
      ![(3, 0), (1, 0), (3, 1), (1, 1)] ![1, 2, 4, 3] (by decide)
  · exact finrank_iSup_eq_of_pivot quad5G {2, 3}
      ![(2, 1), (3, 0), (3, 1), (2, 0)] ![0, 1, 3, 4] (by decide)
  · exact finrank_iSup_full_of_pivot quad5G {1, 2, 3}
      ![(2, 1), (3, 0), (1, 0), (1, 1), (2, 0)] ![0, 1, 2, 3, 4] (by decide)
  · exact finrank_iSup_full_of_pivot quad5G {0, 2, 3}
      ![(0, 1), (2, 1), (0, 0), (3, 1), (2, 0)] ![1, 2, 0, 3, 4] (by decide)
  · exact finrank_iSup_full_of_pivot quad5G {0, 1, 3}
      ![(0, 0), (0, 1), (1, 0), (3, 1), (1, 1)] ![0, 1, 2, 4, 3] (by decide)
  · exact finrank_iSup_full_of_pivot quad5G {0, 1, 2}
      ![(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)] ![0, 1, 2, 3, 4] (by decide)
  · exact finrank_iSup_full_of_pivot quad5G Finset.univ
      ![(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)] ![0, 1, 2, 3, 4] (by decide)

end Cslib.Probability.PMF.IngletonConeFour
