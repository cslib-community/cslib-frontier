/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.SubspaceRankEntropy
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Foundations.LinearAlgebra.FinSpan
import CslibFrontier.Probability.EntropicConeNonClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four-Variable Ingleton Characterization (`SubspaceRankCone 4 = IngletonCone 4`)

This module extends `CslibFrontier/Probability/SubspaceRankEntropy.lean` and
`CslibFrontier/Probability/EntropicConeNonClosure.lean` in namespace `Cslib.Probability.PMF` with:

1. **Constructive four-variable Ingleton characterization**
   ([HammerRomashchenkoShenVereshchagin2000], consulted via [Kinser2011], `arXiv:0905.1519v3`, §1.2,
   p. 2):
   - `mem_subspaceRankCone_four_iff`: a four-variable vector `h : Finset (Fin 4) → ℝ` lies in
     `SubspaceRankCone 4` ($L_4$) if and only if `IsPolymatroid h` and `h` satisfies all six
     singleton Ingleton inequalities `0 ≤ ingletonExpr h {i} {j} {k} {l}`.
   - `subspaceRankCone_four_eq_ingletonCone`: `SubspaceRankCone 4 = IngletonCone 4`, showing that
     for four variables the finite-field subspace-rank cone coincides with the polyhedral cone cut
     out by the Shannon and Ingleton inequalities (in sharp contrast to `n ≥ 5`, where
     `subspaceRankCone_ssubset_ingletonCone` in `KinserSubspaceInequality.lean` shows strict
     containment).
   - `ingletonCone_four_subset_almostEntropic`: every four-variable polymatroid satisfying the
     Ingleton inequalities lies in `AlmostEntropicCone 4` ($\overline{\Gamma^*_4}$).

2. **Strict entropic cone hierarchy (`n ≥ 4`)**:
   - `almostEntropicCone_subset_polymatroids` and `almostEntropicCone_ssubset_polymatroids`:
     $\overline{\Gamma^*_n} \subsetneq \Gamma_n$ for all $n \ge 4$.
   - `entropic_cone_strict_hierarchy`: combines the strict inclusions across `SubspaceRankEntropy`,
     `EntropicConeNonClosure`, and `NonShannon`:
     $$L_n^{\mathrm{lin}} \subsetneq \Upsilon_n \subseteq \Gamma^*_n \subsetneq
       \overline{\Gamma^*_n} \subsetneq \Gamma_n \quad\text{and}\quad
       L_n \subsetneq \overline{\Gamma^*_n}$$
     for all $n \ge 4$.

## Proof Overview

The reverse inclusion `IngletonCone 4 ⊆ SubspaceRankCone 4` works directly in four-variable
$I$-measure (Möbius-inversion) coordinates `IMeas4` (15 nonempty atoms: 4 singletons, 6 pairs,
4 triples, and the quadruple atom `q`):
1. Every vector with all 15 atoms nonnegative is a nonnegative combination of the 15 rank-1
   subspace-rank rays over $\mathbb{F}_2$.
2. We construct 8 canonical non-rank-1 extreme rays of $\mathrm{Ingleton}_4$ over $\mathbb{F}_2$
   and $\mathbb{F}_3$ ($U_{3,4}$, $U_{2,4}$, $U_{2,3}$, spanned $U_{2,3}$, the 4-dimensional star,
   the 3-dimensional plane, the duplicated-element ray, and the 5-dimensional pairwise-4 ray) and
   close them under `Equiv.Perm (Fin 4)` via `subspaceRankCone_pullback_map` to obtain the explicit
   non-rank-1 rays in `SubspaceRankCone 4` used in Stages 1 and 2.
3. **Stage 1** permutes a minimum pair atom to `{0, 1}` via `subspaceRankCone_pullback_map`, then
   peels $U_{3,4}$ and at most two $U_{2,3}$ rays to reduce any Ingleton polymatroid to one with all
   four triple atoms nonnegative (`Stage2Valid`).
4. **Stage 2** greedily peels the remaining 20 rays (one $U_{2,4}$, four stars, four planes, one
   quad-5, six duplicated rays, and four spanned $U_{2,3}$ rays) in sequence while maintaining
   `Stage2Valid`; an exhaustive sign analysis on the four triple atoms forces the quadruple atom
   `q = 0`, landing in the nonnegative-atom cone.

## References

- [HammerRomashchenkoShenVereshchagin2000] D. Hammer, A. Romashchenko, A. Shen, and
  N. Vereshchagin, *Inequalities for Shannon entropy and Kolmogorov complexity*, J. Comput. System
  Sci. 60(2):442–464, 2000 (not inspected directly; consulted via [Kinser2011], §1.2, p. 2).
- [Kinser2011] R. Kinser, *New inequalities for subspace arrangements*, J. Combin. Theory Ser. A
  118(1):152–161, 2011 (`arXiv:0905.1519v3`).
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators

/-! ### Section 1: Explicit Extreme Rays of `IngletonCone 4` in `SubspaceRankCone 4` -/

section ExtremeRays

open Cslib.LinearAlgebra

private def evalBool4 (f : Bool → Bool → Bool → Bool → ℕ) (S : Finset (Fin 4)) : ℝ :=
  (f (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
     (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S)) : ℝ)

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
      let vs := (if b0 then gens 0 else []) ++ (if b1 then gens 1 else []) ++
        (if b2 then gens 2 else []) ++ (if b3 then gens 3 else [])
      (spanList vs).length = p ^ f b0 b1 b2 b3) :
    evalBool4 f ∈ SubspaceRankCone 4 := by
  let W : Fin 4 → Submodule (ZMod p) (Fin m → ZMod p) :=
    fun i => Submodule.span (ZMod p) ((gens i).toFinset : Set (Fin m → ZMod p))
  have heq : subspaceRankVec W = evalBool4 f := by
    funext S
    let b0 := decide ((0 : Fin 4) ∈ S)
    let b1 := decide ((1 : Fin 4) ∈ S)
    let b2 := decide ((2 : Fin 4) ∈ S)
    let b3 := decide ((3 : Fin 4) ∈ S)
    let vs := (if b0 then gens 0 else []) ++ (if b1 then gens 1 else []) ++
      (if b2 then gens 2 else []) ++ (if b3 then gens 3 else [])
    have hif : ∀ i : Fin 4,
        Submodule.span (ZMod p)
          (((if decide (i ∈ S) then gens i else []).toFinset : Set (Fin m → ZMod p))) =
        if i ∈ S then W i else ⊥ := fun i => by
      by_cases hi : i ∈ S <;> simp [W, hi]
    have hU_eq : (⨆ i ∈ S, W i) = Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p)) := by
      rw [fin4_iSup_eq_of_mem]
      simp only [vs, b0, b1, b2, b3, List.toFinset_append, Finset.coe_union, Submodule.span_union,
        hif]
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

private def muToVec (μ : Finset (Fin 4) → ℝ) : Finset (Fin 4) → ℝ :=
  fun S => ∑ A ∈ (Finset.univ.filter fun A : Finset (Fin 4) => (A ∩ S).Nonempty), μ A

private lemma muToVec_eq_sum_rayRank1 (μ : Finset (Fin 4) → ℝ) :
    muToVec μ = fun S => ∑ A : Finset (Fin 4), μ A * rayRank1 A S := by
  funext S
  unfold muToVec rayRank1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring

private lemma muToVec_mem_of_nonneg {μ : Finset (Fin 4) → ℝ} (hnn : ∀ A, 0 ≤ μ A) :
    muToVec μ ∈ SubspaceRankCone 4 := by
  rw [muToVec_eq_sum_rayRank1]
  exact subspaceRankCone_sum_mem Finset.univ fun A _ =>
    IsSubspaceRankCone.smul (hnn A) (rayRank1_mem A)

private lemma finset_fin4_cases (A : Finset (Fin 4)) :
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

private def bcount (b0 b1 b2 b3 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0)

private def rayU34B (b0 b1 b2 b3 : Bool) : ℕ := min 3 (bcount b0 b1 b2 b3)
private def rayU24B (b0 b1 b2 b3 : Bool) : ℕ := min 2 (bcount b0 b1 b2 b3)
private def rayU23B (_ b1 b2 b3 : Bool) : ℕ := min 2 (bcount false b1 b2 b3)
private def rayU23SpanB (b0 b1 b2 b3 : Bool) : ℕ :=
  if b0 then 2 else min 2 (bcount false b1 b2 b3)
private def rayStar4B (b0 b1 b2 b3 : Bool) : ℕ :=
  let c := bcount b0 b1 b2 b3
  if c = 0 then 0 else if b0 ∧ c = 1 then 1 else if c = 1 then 2 else if b0 ∧ c = 2 then 3 else 4
private def rayPlaneB (b0 b1 b2 b3 : Bool) : ℕ :=
  let c := bcount b0 b1 b2 b3
  if c = 0 then 0 else if b0 ∧ c = 1 then 2 else if c = 1 then 1 else if !b0 ∧ c = 2 then 2 else 3
private def rayDupB (b0 b1 b2 b3 : Bool) : ℕ :=
  if !(b0 || b1 || b2 || b3) then 0
  else if (!b2 && !b3) || (!b0 && !b1 && (b2 != b3)) then 1 else 2
private def rayQuad5B (b0 b1 b2 b3 : Bool) : ℕ :=
  let c := bcount b0 b1 b2 b3
  if c = 0 then 0 else if c = 1 then 2 else if c = 2 then 4 else 5

private lemma rayU34_mem : evalBool4 rayU34B ∈ SubspaceRankCone 4 :=
  evalBool4_mem_of_spanList (p := 2) (m := 3)
    ![[![1, 0, 0]], [![0, 1, 0]], [![0, 0, 1]], [![1, 1, 1]]] rayU34B (by decide)

private lemma rayU24_mem : evalBool4 rayU24B ∈ SubspaceRankCone 4 :=
  @evalBool4_mem_of_spanList 3 2 ⟨Nat.prime_three⟩
    ![[![1, 0]], [![0, 1]], [![1, 1]], [![1, 2]]] rayU24B (by decide)

private lemma rayU23_mem : evalBool4 rayU23B ∈ SubspaceRankCone 4 :=
  evalBool4_mem_of_spanList (p := 2) (m := 2)
    ![[], [![1, 0]], [![0, 1]], [![1, 1]]] rayU23B (by decide)

private lemma rayU23Span_mem : evalBool4 rayU23SpanB ∈ SubspaceRankCone 4 :=
  evalBool4_mem_of_spanList (p := 2) (m := 2)
    ![[![1, 0], ![0, 1]], [![1, 0]], [![0, 1]], [![1, 1]]] rayU23SpanB (by decide)

private lemma rayPlane_mem : evalBool4 rayPlaneB ∈ SubspaceRankCone 4 :=
  evalBool4_mem_of_spanList (p := 2) (m := 3)
    ![[![1, 1, 0], ![0, 1, 1]], [![1, 0, 0]], [![0, 1, 0]], [![0, 0, 1]]] rayPlaneB (by decide)

private lemma rayDup_mem : evalBool4 rayDupB ∈ SubspaceRankCone 4 :=
  evalBool4_mem_of_spanList (p := 2) (m := 2)
    ![[![1, 0]], [![1, 0]], [![0, 1]], [![1, 1]]] rayDupB (by decide)

private lemma evalBool4_mem_of_gens {m : ℕ} (G : Fin 4 → Fin 2 → Fin m → ZMod 2)
    (f : Bool → Bool → Bool → Bool → ℕ)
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

private lemma finrank_iSup_eq_of_pivot {m d : ℕ} (G : Fin 4 → Fin 2 → Fin m → ZMod 2)
    (S : Finset (Fin 4)) (π : Fin d → Fin 4 × Fin 2) (j : Fin d → Fin m)
    (hchk : (∀ r, (π r).1 ∈ S) ∧
      (∀ k : Fin 4, k ∈ S → ∀ t : Fin 2, ∃ r, G (π r).1 (π r).2 = G k t) ∧
      (∀ r, G (π r).1 (π r).2 (j r) ≠ 0) ∧
      (∀ r s, r < s → G (π s).1 (π s).2 (j r) = 0)) :
    Module.finrank (ZMod 2) ↥(⨆ k ∈ S, Submodule.span (ZMod 2) (Set.range (G k))) = d :=
  let ⟨hS, hcov, hd, ht⟩ := hchk
  finrank_eq_of_pivot (b := fun r => G (π r).1 (π r).2)
    (fun r => le_biSup (fun k => Submodule.span (ZMod 2) (Set.range (G k))) (hS r)
      (Submodule.subset_span ⟨(π r).2, rfl⟩))
    (iSup₂_le fun k hk => Submodule.span_le.mpr (Set.range_subset_iff.mpr fun t => by
      obtain ⟨r, hr⟩ := hcov k hk t
      exact Submodule.subset_span ⟨r, hr⟩))
    j hd ht

private lemma finrank_iSup_full_of_pivot {m : ℕ} (G : Fin 4 → Fin 2 → Fin m → ZMod 2)
    (S : Finset (Fin 4)) (π : Fin m → Fin 4 × Fin 2) (j : Fin m → Fin m)
    (hchk : (∀ r, (π r).1 ∈ S) ∧
      (∀ r, G (π r).1 (π r).2 (j r) ≠ 0) ∧
      (∀ r s, r < s → G (π s).1 (π s).2 (j r) = 0)) :
    Module.finrank (ZMod 2) ↥(⨆ k ∈ S, Submodule.span (ZMod 2) (Set.range (G k))) = m := by
  rcases hchk with ⟨hS, hd, ht⟩
  let v : Fin m → Fin m → ZMod 2 := fun r => G (π r).1 (π r).2
  refine le_antisymm
    (by simpa using Submodule.finrank_le (⨆ k ∈ S, Submodule.span (ZMod 2) (Set.range (G k)))) ?_
  calc m = Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (Set.range v)) := by
        simpa using (finrank_span_eq_card (linearIndependent_of_pivot v j hd ht)).symm
    _ ≤ Module.finrank (ZMod 2) ↥(⨆ k ∈ S, Submodule.span (ZMod 2) (Set.range (G k))) :=
        Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun r =>
          le_biSup (fun k => Submodule.span (ZMod 2) (Set.range (G k))) (hS r)
            (Submodule.subset_span ⟨(π r).2, rfl⟩)))

private def star4G : Fin 4 → Fin 2 → Fin 4 → ZMod 2
  | 0 => ![![1, 0, 1, 1], ![1, 0, 1, 1]]
  | 1 => ![![1, 0, 0, 0], ![0, 1, 0, 0]]
  | 2 => ![![0, 0, 1, 0], ![0, 0, 0, 1]]
  | 3 => ![![1, 0, 1, 0], ![0, 1, 0, 1]]

private lemma rayStar4_mem : evalBool4 rayStar4B ∈ SubspaceRankCone 4 := by
  refine evalBool4_mem_of_gens star4G rayStar4B fun S => ?_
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

private lemma rayQuad5_mem : evalBool4 rayQuad5B ∈ SubspaceRankCone 4 := by
  refine evalBool4_mem_of_gens quad5G rayQuad5B fun S => ?_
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

end ExtremeRays

/-! ### Section 2: Four-Variable $I$-Measure Coordinates and Explicit Extreme Rays -/

section IMeasure4

private def iAtom (h : Finset (Fin 4) → ℝ) (A : Finset (Fin 4)) : ℝ :=
  Cslib.BitString.subsetMobius (fun T => h Finset.univ - h (Finset.univ \ T)) A

private lemma muToVec_iAtom (h : Finset (Fin 4) → ℝ) (h0 : h ∅ = 0) :
    muToVec (iAtom h) = h := by
  funext S
  let g : Finset (Fin 4) → ℝ := fun T => h Finset.univ - h (Finset.univ \ T)
  have hsplit :
      (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin 4) => (A ∩ S).Nonempty), iAtom h A) +
      (∑ A ∈ (Finset.univ \ S).powerset, iAtom h A) =
      ∑ A ∈ (Finset.univ : Finset (Fin 4)).powerset, iAtom h A := by
    rw [← Finset.sum_union]
    · congr 1
      ext A
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powerset, Finset.subset_univ, iff_true]
      by_cases hne : (A ∩ S).Nonempty
      · exact Or.inl hne
      · right
        intro x hx
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ x, fun hxS => hne ⟨x, Finset.mem_inter.mpr ⟨hx, hxS⟩⟩⟩
    · rw [Finset.disjoint_left]
      intro A hA1 hA2
      rw [Finset.mem_filter] at hA1
      rw [Finset.mem_powerset] at hA2
      obtain ⟨x, hx⟩ := hA1.2
      exact (Finset.mem_sdiff.mp (hA2 (Finset.mem_inter.mp hx).1)).2 (Finset.mem_inter.mp hx).2
  have hfull : ∑ A ∈ (Finset.univ : Finset (Fin 4)).powerset, iAtom h A = g Finset.univ :=
    Cslib.BitString.sum_powerset_subsetMobius g Finset.univ
  have hrest : ∑ A ∈ (Finset.univ \ S).powerset, iAtom h A = g (Finset.univ \ S) :=
    Cslib.BitString.sum_powerset_subsetMobius g (Finset.univ \ S)
  rw [hfull, hrest] at hsplit
  have hss : Finset.univ \ (Finset.univ \ S) = S := by
    ext x
    simp
  have huf : Finset.univ \ (Finset.univ : Finset (Fin 4)) = ∅ := by simp
  simp only [g, hss, huf, h0, sub_zero] at hsplit
  unfold muToVec
  linarith

private lemma iAtom_perm (h : Finset (Fin 4) → ℝ) (σ : Equiv.Perm (Fin 4)) (A : Finset (Fin 4)) :
    iAtom (fun S => h (S.image σ)) A = iAtom h (A.image σ) := by
  unfold iAtom Cslib.BitString.subsetMobius
  have himg_univ : (Finset.univ : Finset (Fin 4)).image σ = Finset.univ := by ext x; simp
  have himg_sdiff (T : Finset (Fin 4)) :
      (Finset.univ \ T).image σ = Finset.univ \ T.image σ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, hy, hxy⟩ => fun ⟨z, hz, hxz⟩ => hy (σ.injective (hxy.trans hxz.symm) ▸ hz),
      fun hx => ⟨σ.symm x, fun hy => hx ⟨σ.symm x, hy, by simp⟩, by simp⟩⟩
  refine Finset.sum_nbij' (fun B => B.image σ) (fun B => B.image σ.symm)
    (fun B hB => Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hB)))
    (fun B hB => Finset.mem_powerset.mpr fun x hx => ?_)
    (fun B _ => by simp [Finset.image_image])
    (fun B _ => by simp [Finset.image_image])
    (fun B _ => by
      dsimp only
      rw [Finset.card_image_of_injective _ σ.injective,
        Finset.card_image_of_injective _ σ.injective, himg_univ, himg_sdiff])
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨z, hz, hyz⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hB hy)
  simpa [← hyz] using hz

private structure IMeas4 where
  s0 : ℝ
  s1 : ℝ
  s2 : ℝ
  s3 : ℝ
  p01 : ℝ
  p02 : ℝ
  p03 : ℝ
  p12 : ℝ
  p13 : ℝ
  p23 : ℝ
  t0 : ℝ
  t1 : ℝ
  t2 : ℝ
  t3 : ℝ
  q : ℝ

private def fin4Mask (A : Finset (Fin 4)) : ℕ :=
  (if (0 : Fin 4) ∈ A then 1 else 0) + (if (1 : Fin 4) ∈ A then 2 else 0) +
  (if (2 : Fin 4) ∈ A then 4 else 0) + (if (3 : Fin 4) ∈ A then 8 else 0)

private def IMeas4.toAtom (m : IMeas4) (A : Finset (Fin 4)) : ℝ :=
  match fin4Mask A with
  | 1 => m.s0
  | 2 => m.s1
  | 4 => m.s2
  | 8 => m.s3
  | 3 => m.p01
  | 5 => m.p02
  | 9 => m.p03
  | 6 => m.p12
  | 10 => m.p13
  | 12 => m.p23
  | 14 => m.t0
  | 13 => m.t1
  | 11 => m.t2
  | 7 => m.t3
  | 15 => m.q
  | _ => 0

private def IMeas4.toVec (m : IMeas4) : Finset (Fin 4) → ℝ := muToVec m.toAtom

private def IMeas4.ofVec (h : Finset (Fin 4) → ℝ) : IMeas4 where
  s0 := iAtom h {0}
  s1 := iAtom h {1}
  s2 := iAtom h {2}
  s3 := iAtom h {3}
  p01 := iAtom h {0, 1}
  p02 := iAtom h {0, 2}
  p03 := iAtom h {0, 3}
  p12 := iAtom h {1, 2}
  p13 := iAtom h {1, 3}
  p23 := iAtom h {2, 3}
  t0 := iAtom h {1, 2, 3}
  t1 := iAtom h {0, 2, 3}
  t2 := iAtom h {0, 1, 3}
  t3 := iAtom h {0, 1, 2}
  q := iAtom h Finset.univ

private lemma IMeas4.ofVec_toVec (h : Finset (Fin 4) → ℝ) (h0 : h ∅ = 0) :
    (IMeas4.ofVec h).toVec = h := by
  conv_rhs => rw [← muToVec_iAtom h h0]
  unfold IMeas4.toVec muToVec
  funext S
  refine Finset.sum_congr rfl fun A _ => ?_
  rcases finset_fin4_cases A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
  · simp [IMeas4.toAtom, fin4Mask, iAtom, Cslib.BitString.subsetMobius]
  all_goals simp [IMeas4.toAtom, IMeas4.ofVec, fin4Mask]

private def IMeas4.tAt (m : IMeas4) : Fin 4 → ℝ
  | 0 => m.t0 | 1 => m.t1 | 2 => m.t2 | 3 => m.t3

private def IMeas4.pAt (m : IMeas4) (i j : Fin 4) : ℝ := m.toAtom {i, j}

private lemma IMeas4.pAt_symm (m : IMeas4) (i j : Fin 4) : m.pAt i j = m.pAt j i := by
  simp only [IMeas4.pAt, Finset.pair_comm]

private lemma IMeas4.ofVec_pAt (h : Finset (Fin 4) → ℝ) {i j : Fin 4} (hij : i ≠ j) :
    (IMeas4.ofVec h).pAt i j = iAtom h {i, j} := by
  wlog hlt : i < j generalizing i j
  · rw [IMeas4.pAt_symm, Finset.pair_comm]
    exact this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  fin_cases i <;> fin_cases j <;> simp_all [IMeas4.pAt, IMeas4.toAtom, IMeas4.ofVec, fin4Mask]

private lemma imeas_toVec_expand (r : IMeas4) (S : Finset (Fin 4)) :
    r.toVec S =
      (if (0 : Fin 4) ∈ S then r.s0 else 0) + (if (1 : Fin 4) ∈ S then r.s1 else 0) +
      (if (2 : Fin 4) ∈ S then r.s2 else 0) + (if (3 : Fin 4) ∈ S then r.s3 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S then r.p01 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then r.p02 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then r.p03 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then r.p12 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then r.p13 else 0) +
      (if (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then r.p23 else 0) +
      (if (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then r.t0 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then r.t1 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S then r.t2 else 0) +
      (if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S then r.t3 else 0) +
      (if S.Nonempty then r.q else 0) := by
  have hall : (Finset.univ : Finset (Finset (Fin 4))) =
      {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
       {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}, Finset.univ} := by decide
  have h1 : ∀ a : Fin 4, (({a} : Finset (Fin 4)) ∩ S).Nonempty ↔ a ∈ S := fun a => by
    simp [Finset.Nonempty]
  have h2 : ∀ a b : Fin 4, (({a, b} : Finset (Fin 4)) ∩ S).Nonempty ↔ a ∈ S ∨ b ∈ S := fun a b => by
    simp [Finset.Nonempty, or_and_right, exists_or]
  have h3 : ∀ a b c : Fin 4,
      (({a, b, c} : Finset (Fin 4)) ∩ S).Nonempty ↔ a ∈ S ∨ b ∈ S ∨ c ∈ S := fun a b c => by
    simp [Finset.Nonempty, or_and_right, exists_or]
  have hta : r.toAtom {0} = r.s0 ∧ r.toAtom {1} = r.s1 ∧ r.toAtom {2} = r.s2 ∧
      r.toAtom {3} = r.s3 ∧ r.toAtom {0, 1} = r.p01 ∧ r.toAtom {0, 2} = r.p02 ∧
      r.toAtom {0, 3} = r.p03 ∧ r.toAtom {1, 2} = r.p12 ∧ r.toAtom {1, 3} = r.p13 ∧
      r.toAtom {2, 3} = r.p23 ∧ r.toAtom {1, 2, 3} = r.t0 ∧ r.toAtom {0, 2, 3} = r.t1 ∧
      r.toAtom {0, 1, 3} = r.t2 ∧ r.toAtom {0, 1, 2} = r.t3 ∧ r.toAtom Finset.univ = r.q := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [IMeas4.toAtom, fin4Mask]
  unfold IMeas4.toVec muToVec
  rw [Finset.sum_filter, hall]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Finset.empty_inter, Finset.not_nonempty_empty, Finset.univ_inter, h1, h2, h3,
    ↓reduceIte, hta.1, hta.2.1, hta.2.2.1, hta.2.2.2.1, hta.2.2.2.2.1, hta.2.2.2.2.2.1,
    hta.2.2.2.2.2.2.1, hta.2.2.2.2.2.2.2.1, hta.2.2.2.2.2.2.2.2.1, hta.2.2.2.2.2.2.2.2.2.1,
    hta.2.2.2.2.2.2.2.2.2.2.1, hta.2.2.2.2.2.2.2.2.2.2.2.1, hta.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hta.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hta.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  ring

private structure IMeas4.IsIng4 (m : IMeas4) : Prop where
  s0 : 0 ≤ m.s0
  s1 : 0 ≤ m.s1
  s2 : 0 ≤ m.s2
  s3 : 0 ≤ m.s3
  p01 : 0 ≤ m.p01
  p02 : 0 ≤ m.p02
  p03 : 0 ≤ m.p03
  p12 : 0 ≤ m.p12
  p13 : 0 ≤ m.p13
  p23 : 0 ≤ m.p23
  a01_2 : 0 ≤ m.p01 + m.t2
  a01_3 : 0 ≤ m.p01 + m.t3
  a02_1 : 0 ≤ m.p02 + m.t1
  a02_3 : 0 ≤ m.p02 + m.t3
  a03_1 : 0 ≤ m.p03 + m.t1
  a03_2 : 0 ≤ m.p03 + m.t2
  a12_0 : 0 ≤ m.p12 + m.t0
  a12_3 : 0 ≤ m.p12 + m.t3
  a13_0 : 0 ≤ m.p13 + m.t0
  a13_2 : 0 ≤ m.p13 + m.t2
  a23_0 : 0 ≤ m.p23 + m.t0
  a23_1 : 0 ≤ m.p23 + m.t1
  i01 : 0 ≤ m.p01 + m.t2 + m.t3 + m.q
  i02 : 0 ≤ m.p02 + m.t1 + m.t3 + m.q
  i03 : 0 ≤ m.p03 + m.t1 + m.t2 + m.q
  i12 : 0 ≤ m.p12 + m.t0 + m.t3 + m.q
  i13 : 0 ≤ m.p13 + m.t0 + m.t2 + m.q
  i23 : 0 ≤ m.p23 + m.t0 + m.t1 + m.q
  g01 : 0 ≤ m.p01 + m.p23 + m.t0 + m.t1
  g01b : 0 ≤ m.p01 + m.p23 + m.t2 + m.t3
  g02 : 0 ≤ m.p02 + m.p13 + m.t0 + m.t2
  g02b : 0 ≤ m.p02 + m.p13 + m.t1 + m.t3
  g03 : 0 ≤ m.p03 + m.p12 + m.t0 + m.t3
  g03b : 0 ≤ m.p03 + m.p12 + m.t1 + m.t2

private def IMeas4.evalB (r : IMeas4) (b0 b1 b2 b3 : Bool) : ℝ :=
  (if b0 then r.s0 else 0) + (if b1 then r.s1 else 0) +
  (if b2 then r.s2 else 0) + (if b3 then r.s3 else 0) +
  (if b0 || b1 then r.p01 else 0) + (if b0 || b2 then r.p02 else 0) +
  (if b0 || b3 then r.p03 else 0) + (if b1 || b2 then r.p12 else 0) +
  (if b1 || b3 then r.p13 else 0) + (if b2 || b3 then r.p23 else 0) +
  (if b1 || b2 || b3 then r.t0 else 0) + (if b0 || b2 || b3 then r.t1 else 0) +
  (if b0 || b1 || b3 then r.t2 else 0) + (if b0 || b1 || b2 then r.t3 else 0) +
  (if b0 || b1 || b2 || b3 then r.q else 0)

private lemma imeas_toVec_bools (r : IMeas4) (S : Finset (Fin 4)) :
    r.toVec S = r.evalB (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
      (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S)) := by
  have hne : S.Nonempty ↔ (decide ((0 : Fin 4) ∈ S) || decide ((1 : Fin 4) ∈ S) ||
      decide ((2 : Fin 4) ∈ S) || decide ((3 : Fin 4) ∈ S)) = true := by
    rcases finset_fin4_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [imeas_toVec_expand, IMeas4.evalB]
  simp only [hne, Bool.or_eq_true, decide_eq_true_eq, or_assoc]

private lemma imeas_ev {h : Finset (Fin 4) → ℝ} {m : IMeas4} (hv : ∀ S, h S = m.toVec S)
    {S : Finset (Fin 4)} (b0 b1 b2 b3 : Bool) {r : ℝ}
    (hr : m.evalB b0 b1 b2 b3 = r := by simp [IMeas4.evalB])
    (h0 : decide ((0 : Fin 4) ∈ S) = b0 := by decide)
    (h1 : decide ((1 : Fin 4) ∈ S) = b1 := by decide)
    (h2 : decide ((2 : Fin 4) ∈ S) = b2 := by decide)
    (h3 : decide ((3 : Fin 4) ∈ S) = b3 := by decide) :
    h S = r := by
  rw [hv S, imeas_toVec_bools, h0, h1, h2, h3, hr]

private lemma mono4_r {h : Finset (Fin 4) → ℝ} (hpm : IsPolymatroid h) {S : Finset (Fin 4)}
    {a b : ℝ} (ha : h S = a) (hb : h Finset.univ = b) : a ≤ b := by
  subst ha hb
  exact hpm.mono (Finset.subset_univ S)

private lemma cmi4_r {h : Finset (Fin 4) → ℝ} (hpm : IsPolymatroid h)
    (A B C : Finset (Fin 4)) {AC BC ABC : Finset (Fin 4)} {a b c d : ℝ}
    (ha : h AC = a) (hb : h BC = b) (hc : h C = c) (hd : h ABC = d)
    (h1 : A ∪ C = AC := by decide) (h2 : B ∪ C = BC := by decide)
    (h3 : A ∪ B ∪ C = ABC := by decide) : 0 ≤ a + b - c - d := by
  subst ha hb hc hd
  rw [← h1, ← h2, ← h3]
  exact hpm.vecCondMutualInfo_nonneg A B C

private lemma mi4_r {h : Finset (Fin 4) → ℝ} (hpm : IsPolymatroid h)
    (A B : Finset (Fin 4)) {AB : Finset (Fin 4)} {a b c : ℝ}
    (ha : h A = a) (hb : h B = b) (hc : h AB = c)
    (h1 : A ∪ B = AB := by decide) : 0 ≤ a + b - c := by
  subst ha hb hc
  rw [← h1]
  have h0 := hpm.vecCondMutualInfo_nonneg A B ∅
  simp only [vecCondMutualInfo, Finset.union_empty, hpm.empty_eq, sub_zero] at h0
  exact h0

private lemma ing4_r {h : Finset (Fin 4) → ℝ}
    (hing : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      0 ≤ ingletonExpr h {i} {j} {k} {l}) (i j k l : Fin 4)
    {IK JK IL JL IJ KL IJK IJL : Finset (Fin 4)} {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℝ}
    (h1 : h IK = a1) (h2 : h JK = a2) (h3 : h {k} = a3) (h4 : h IJK = a4)
    (h5 : h IL = a5) (h6 : h JL = a6) (h7 : h {l} = a7) (h8 : h IJL = a8)
    (h9 : h KL = a9) (h10 : h {i} = a10) (h11 : h {j} = a11) (h12 : h IJ = a12)
    (hn : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by decide)
    (e1 : ({i} ∪ {k} : Finset (Fin 4)) = IK := by decide)
    (e2 : ({j} ∪ {k} : Finset (Fin 4)) = JK := by decide)
    (e3 : ({i} ∪ {l} : Finset (Fin 4)) = IL := by decide)
    (e4 : ({j} ∪ {l} : Finset (Fin 4)) = JL := by decide)
    (e5 : ({i} ∪ {j} : Finset (Fin 4)) = IJ := by decide)
    (e6 : ({k} ∪ {l} : Finset (Fin 4)) = KL := by decide)
    (e7 : ({i} ∪ {j} ∪ {k} : Finset (Fin 4)) = IJK := by decide)
    (e8 : ({i} ∪ {j} ∪ {l} : Finset (Fin 4)) = IJL := by decide) :
    0 ≤ (a1 + a2 - a3 - a4) + (a5 + a6 - a7 - a8) + (a3 + a7 - a9) - (a10 + a11 - a12) := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have t := hing i j k l hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2
  dsimp only [ingletonExpr, vecCondMutualInfo, vecMutualInfo] at t
  rwa [e7, e8, e1, e2, e3, e4, e5, e6] at t

private structure IMeas4Evals (h : Finset (Fin 4) → ℝ) (m : IMeas4) : Prop where
  v0 : h {0} = m.s0 + m.p01 + m.p02 + m.p03 + m.t1 + m.t2 + m.t3 + m.q
  v1 : h {1} = m.s1 + m.p01 + m.p12 + m.p13 + m.t0 + m.t2 + m.t3 + m.q
  v2 : h {2} = m.s2 + m.p02 + m.p12 + m.p23 + m.t0 + m.t1 + m.t3 + m.q
  v3 : h {3} = m.s3 + m.p03 + m.p13 + m.p23 + m.t0 + m.t1 + m.t2 + m.q
  v01 : h {0, 1} =
    m.s0 + m.s1 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v02 : h {0, 2} =
    m.s0 + m.s2 + m.p01 + m.p02 + m.p03 + m.p12 + m.p23 + m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v03 : h {0, 3} =
    m.s0 + m.s3 + m.p01 + m.p02 + m.p03 + m.p13 + m.p23 + m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v12 : h {1, 2} =
    m.s1 + m.s2 + m.p01 + m.p02 + m.p12 + m.p13 + m.p23 + m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v13 : h {1, 3} =
    m.s1 + m.s3 + m.p01 + m.p03 + m.p12 + m.p13 + m.p23 + m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v23 : h {2, 3} =
    m.s2 + m.s3 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 + m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v123 : h {1, 2, 3} =
    m.s1 + m.s2 + m.s3 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 +
    m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v023 : h {0, 2, 3} =
    m.s0 + m.s2 + m.s3 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 +
    m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v013 : h {0, 1, 3} =
    m.s0 + m.s1 + m.s3 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 +
    m.t0 + m.t1 + m.t2 + m.t3 + m.q
  v012 : h {0, 1, 2} =
    m.s0 + m.s1 + m.s2 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 +
    m.t0 + m.t1 + m.t2 + m.t3 + m.q
  vU : h Finset.univ =
    m.s0 + m.s1 + m.s2 + m.s3 + m.p01 + m.p02 + m.p03 + m.p12 + m.p13 + m.p23 +
    m.t0 + m.t1 + m.t2 + m.t3 + m.q

private lemma ofVec_evals {h : Finset (Fin 4) → ℝ} (h0 : h ∅ = 0) :
    IMeas4Evals h (IMeas4.ofVec h) := by
  have hv : ∀ S : Finset (Fin 4), h S = (IMeas4.ofVec h).toVec S := fun S =>
    (congrFun (IMeas4.ofVec_toVec h h0) S).symm
  exact
    { v0 := imeas_ev hv true false false false
      v1 := imeas_ev hv false true false false
      v2 := imeas_ev hv false false true false
      v3 := imeas_ev hv false false false true
      v01 := imeas_ev hv true true false false
      v02 := imeas_ev hv true false true false
      v03 := imeas_ev hv true false false true
      v12 := imeas_ev hv false true true false
      v13 := imeas_ev hv false true false true
      v23 := imeas_ev hv false false true true
      v123 := imeas_ev hv false true true true
      v023 := imeas_ev hv true false true true
      v013 := imeas_ev hv true true false true
      v012 := imeas_ev hv true true true false
      vU := imeas_ev hv true true true true }

private lemma ofVec_isIng4 {h : Finset (Fin 4) → ℝ} (hpm : IsPolymatroid h)
    (hing : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      0 ≤ ingletonExpr h {i} {j} {k} {l}) :
    (IMeas4.ofVec h).IsIng4 := by
  have e := ofVec_evals hpm.empty_eq
  refine
    { s0 := by linarith [mono4_r hpm e.v123 e.vU]
      s1 := by linarith [mono4_r hpm e.v023 e.vU]
      s2 := by linarith [mono4_r hpm e.v013 e.vU]
      s3 := by linarith [mono4_r hpm e.v012 e.vU]
      p01 := by linarith [cmi4_r hpm {0} {1} {2, 3} e.v023 e.v123 e.v23 e.vU]
      p02 := by linarith [cmi4_r hpm {0} {2} {1, 3} e.v013 e.v123 e.v13 e.vU]
      p03 := by linarith [cmi4_r hpm {0} {3} {1, 2} e.v012 e.v123 e.v12 e.vU]
      p12 := by linarith [cmi4_r hpm {1} {2} {0, 3} e.v013 e.v023 e.v03 e.vU]
      p13 := by linarith [cmi4_r hpm {1} {3} {0, 2} e.v012 e.v023 e.v02 e.vU]
      p23 := by linarith [cmi4_r hpm {2} {3} {0, 1} e.v012 e.v013 e.v01 e.vU]
      a01_2 := by linarith [cmi4_r hpm {0} {1} {2} e.v02 e.v12 e.v2 e.v012]
      a01_3 := by linarith [cmi4_r hpm {0} {1} {3} e.v03 e.v13 e.v3 e.v013]
      a02_1 := by linarith [cmi4_r hpm {0} {2} {1} e.v01 e.v12 e.v1 e.v012]
      a02_3 := by linarith [cmi4_r hpm {0} {2} {3} e.v03 e.v23 e.v3 e.v023]
      a03_1 := by linarith [cmi4_r hpm {0} {3} {1} e.v01 e.v13 e.v1 e.v013]
      a03_2 := by linarith [cmi4_r hpm {0} {3} {2} e.v02 e.v23 e.v2 e.v023]
      a12_0 := by linarith [cmi4_r hpm {1} {2} {0} e.v01 e.v02 e.v0 e.v012]
      a12_3 := by linarith [cmi4_r hpm {1} {2} {3} e.v13 e.v23 e.v3 e.v123]
      a13_0 := by linarith [cmi4_r hpm {1} {3} {0} e.v01 e.v03 e.v0 e.v013]
      a13_2 := by linarith [cmi4_r hpm {1} {3} {2} e.v12 e.v23 e.v2 e.v123]
      a23_0 := by linarith [cmi4_r hpm {2} {3} {0} e.v02 e.v03 e.v0 e.v023]
      a23_1 := by linarith [cmi4_r hpm {2} {3} {1} e.v12 e.v13 e.v1 e.v123]
      i01 := by linarith [mi4_r hpm {0} {1} e.v0 e.v1 e.v01]
      i02 := by linarith [mi4_r hpm {0} {2} e.v0 e.v2 e.v02]
      i03 := by linarith [mi4_r hpm {0} {3} e.v0 e.v3 e.v03]
      i12 := by linarith [mi4_r hpm {1} {2} e.v1 e.v2 e.v12]
      i13 := by linarith [mi4_r hpm {1} {3} e.v1 e.v3 e.v13]
      i23 := by linarith [mi4_r hpm {2} {3} e.v2 e.v3 e.v23]
      g01 := by
        linarith [ing4_r hing 0 1 2 3 e.v02 e.v12 e.v2 e.v012 e.v03 e.v13 e.v3 e.v013
          e.v23 e.v0 e.v1 e.v01]
      g01b := by
        linarith [ing4_r hing 2 3 0 1 e.v02 e.v03 e.v0 e.v023 e.v12 e.v13 e.v1 e.v123
          e.v01 e.v2 e.v3 e.v23]
      g02 := by
        linarith [ing4_r hing 0 2 1 3 e.v01 e.v12 e.v1 e.v012 e.v03 e.v23 e.v3 e.v023
          e.v13 e.v0 e.v2 e.v02]
      g02b := by
        linarith [ing4_r hing 1 3 0 2 e.v01 e.v03 e.v0 e.v013 e.v12 e.v23 e.v2 e.v123
          e.v02 e.v1 e.v3 e.v13]
      g03 := by
        linarith [ing4_r hing 0 3 1 2 e.v01 e.v13 e.v1 e.v013 e.v02 e.v23 e.v2 e.v023
          e.v12 e.v0 e.v3 e.v03]
      g03b := by
        linarith [ing4_r hing 1 2 0 3 e.v01 e.v02 e.v0 e.v012 e.v13 e.v23 e.v3 e.v123
          e.v03 e.v1 e.v2 e.v12] }

private structure IMeas4Int where
  s0 : ℤ
  s1 : ℤ
  s2 : ℤ
  s3 : ℤ
  p01 : ℤ
  p02 : ℤ
  p03 : ℤ
  p12 : ℤ
  p13 : ℤ
  p23 : ℤ
  t0 : ℤ
  t1 : ℤ
  t2 : ℤ
  t3 : ℤ
  q : ℤ
  deriving DecidableEq

private def IMeas4Int.toR (a : IMeas4Int) : IMeas4 :=
  ⟨a.s0, a.s1, a.s2, a.s3, a.p01, a.p02, a.p03, a.p12, a.p13, a.p23, a.t0, a.t1, a.t2, a.t3, a.q⟩

private def IMeas4Int.evalB (a : IMeas4Int) (b0 b1 b2 b3 : Bool) : ℤ :=
  (if b0 then a.s0 else 0) + (if b1 then a.s1 else 0) +
  (if b2 then a.s2 else 0) + (if b3 then a.s3 else 0) +
  (if b0 || b1 then a.p01 else 0) + (if b0 || b2 then a.p02 else 0) +
  (if b0 || b3 then a.p03 else 0) + (if b1 || b2 then a.p12 else 0) +
  (if b1 || b3 then a.p13 else 0) + (if b2 || b3 then a.p23 else 0) +
  (if b1 || b2 || b3 then a.t0 else 0) + (if b0 || b2 || b3 then a.t1 else 0) +
  (if b0 || b1 || b3 then a.t2 else 0) + (if b0 || b1 || b2 then a.t3 else 0) +
  (if b0 || b1 || b2 || b3 then a.q else 0)

private lemma imeas_toVec_eq_int (a : IMeas4Int) (S : Finset (Fin 4)) :
    a.toR.toVec S = ((a.evalB (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
      (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S)) : ℤ) : ℝ) := by
  rw [imeas_toVec_bools]
  simp only [IMeas4.evalB, IMeas4Int.toR, IMeas4Int.evalB]
  push_cast
  simp

private lemma rayIMeas_mem_bool (a : IMeas4Int) (f : Bool → Bool → Bool → Bool → ℕ)
    (hf : evalBool4 f ∈ SubspaceRankCone 4)
    (hchk : ∀ b0 b1 b2 b3 : Bool, a.evalB b0 b1 b2 b3 = (f b0 b1 b2 b3 : ℤ) := by decide) :
    a.toR.toVec ∈ SubspaceRankCone 4 := by
  have heq : a.toR.toVec = evalBool4 f := funext fun S => by
    rw [imeas_toVec_eq_int, hchk]
    rfl
  rwa [heq]

private lemma rayIMeas_perm_bool (a : IMeas4Int) (σ : Equiv.Perm (Fin 4)) (i0 i1 i2 i3 : Fin 4)
    (f : Bool → Bool → Bool → Bool → ℕ) (hf : evalBool4 f ∈ SubspaceRankCone 4)
    (hi0 : σ.symm 0 = i0 := by rfl) (hi1 : σ.symm 1 = i1 := by rfl)
    (hi2 : σ.symm 2 = i2 := by rfl) (hi3 : σ.symm 3 = i3 := by rfl)
    (hchk : ∀ b0 b1 b2 b3 : Bool,
      let pick : Fin 4 → Bool | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
      a.evalB b0 b1 b2 b3 = (f (pick i0) (pick i1) (pick i2) (pick i3) : ℤ) := by decide) :
    a.toR.toVec ∈ SubspaceRankCone 4 := by
  have hpull : (fun S => evalBool4 f (S.image σ)) ∈ SubspaceRankCone 4 :=
    subspaceRankCone_pullback_map σ hf
  have heq : a.toR.toVec = fun S => evalBool4 f (S.image σ) := funext fun S => by
    rw [imeas_toVec_eq_int, hchk]
    simp only [evalBool4]
    have mem_im : ∀ k : Fin 4, k ∈ S.image σ ↔ σ.symm k ∈ S := fun k =>
      ⟨fun h => by
        rcases Finset.mem_image.mp h with ⟨x, hx, rfl⟩
        simpa using hx,
       fun h => Finset.mem_image.mpr ⟨σ.symm k, h, by simp⟩⟩
    have p0 := hi0 ▸ mem_im 0
    have p1 := hi1 ▸ mem_im 1
    have p2 := hi2 ▸ mem_im 2
    have p3 := hi3 ▸ mem_im 3
    have hp : ∀ k : Fin 4,
        (match k with
         | 0 => decide ((0 : Fin 4) ∈ S)
         | 1 => decide ((1 : Fin 4) ∈ S)
         | 2 => decide ((2 : Fin 4) ∈ S)
         | _ => decide ((3 : Fin 4) ∈ S)) = decide (k ∈ S) := by
      intro k
      fin_cases k <;> rfl
    simp only [hp, p0, p1, p2, p3]
    norm_cast
  rwa [heq]

private def iuU34 : IMeas4Int := ⟨0, 0, 0, 0, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1⟩
private def iuU24 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, -2⟩
private def iuQuad5 : IMeas4Int := ⟨0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1⟩
private def iuU23_0 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0⟩
private def iuU23_1 : IMeas4Int := ⟨0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, -1, 0, 0, 0⟩
private def iuStar_0 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, -2⟩
private def iuStar_1 : IMeas4Int := ⟨0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, -2⟩
private def iuStar_2 : IMeas4Int := ⟨0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, -2⟩
private def iuStar_3 : IMeas4Int := ⟨0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, -2⟩
private def iuPlane_0 : IMeas4Int := ⟨0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, -1⟩
private def iuPlane_1 : IMeas4Int := ⟨0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, -1⟩
private def iuPlane_2 : IMeas4Int := ⟨0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, -1⟩
private def iuPlane_3 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, -1⟩
private def iuSpan_0 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -1⟩
private def iuSpan_1 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, -1⟩
private def iuSpan_2 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1⟩
private def iuSpan_3 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, -1⟩
private def iuDup_01 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, -1⟩
private def iuDup_02 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, -1⟩
private def iuDup_03 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, -1⟩
private def iuDup_12 : IMeas4Int := ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, -1⟩
private def iuDup_13 : IMeas4Int := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, -1⟩
private def iuDup_23 : IMeas4Int := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1⟩

private def stage2Rays : List IMeas4Int :=
  [iuU24, iuStar_0, iuStar_1, iuStar_2, iuStar_3,
   iuPlane_0, iuPlane_1, iuPlane_2, iuPlane_3, iuQuad5,
   iuDup_01, iuDup_02, iuDup_03, iuDup_12, iuDup_13, iuDup_23,
   iuSpan_0, iuSpan_1, iuSpan_2, iuSpan_3]

private lemma iuU34_mem : iuU34.toR.toVec ∈ SubspaceRankCone 4 :=
  rayIMeas_mem_bool iuU34 rayU34B rayU34_mem

private lemma iuU23_0_mem : iuU23_0.toR.toVec ∈ SubspaceRankCone 4 :=
  rayIMeas_mem_bool iuU23_0 rayU23B rayU23_mem

private lemma iuU23_1_mem : iuU23_1.toR.toVec ∈ SubspaceRankCone 4 :=
  rayIMeas_perm_bool iuU23_1 (Equiv.swap 0 1) 1 0 2 3 rayU23B rayU23_mem

private lemma stage2Rays_mem : ∀ a ∈ stage2Rays, a.toR.toVec ∈ SubspaceRankCone 4 := by
  intro a ha
  simp only [stage2Rays, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rayIMeas_mem_bool iuU24 rayU24B rayU24_mem
  · exact rayIMeas_mem_bool iuStar_0 rayStar4B rayStar4_mem
  · exact rayIMeas_perm_bool iuStar_1 (Equiv.swap 0 1) 1 0 2 3 rayStar4B rayStar4_mem
  · exact rayIMeas_perm_bool iuStar_2 (Equiv.swap 0 2) 2 1 0 3 rayStar4B rayStar4_mem
  · exact rayIMeas_perm_bool iuStar_3 (Equiv.swap 0 3) 3 1 2 0 rayStar4B rayStar4_mem
  · exact rayIMeas_mem_bool iuPlane_0 rayPlaneB rayPlane_mem
  · exact rayIMeas_perm_bool iuPlane_1 (Equiv.swap 0 1) 1 0 2 3 rayPlaneB rayPlane_mem
  · exact rayIMeas_perm_bool iuPlane_2 (Equiv.swap 0 2) 2 1 0 3 rayPlaneB rayPlane_mem
  · exact rayIMeas_perm_bool iuPlane_3 (Equiv.swap 0 3) 3 1 2 0 rayPlaneB rayPlane_mem
  · exact rayIMeas_mem_bool iuQuad5 rayQuad5B rayQuad5_mem
  · exact rayIMeas_mem_bool iuDup_01 rayDupB rayDup_mem
  · exact rayIMeas_perm_bool iuDup_02 (Equiv.swap 1 2) 0 2 1 3 rayDupB rayDup_mem
  · exact rayIMeas_perm_bool iuDup_03 (Equiv.swap 1 3) 0 3 2 1 rayDupB rayDup_mem
  · exact rayIMeas_perm_bool iuDup_12 (Equiv.swap 0 2) 2 1 0 3 rayDupB rayDup_mem
  · exact rayIMeas_perm_bool iuDup_13 (Equiv.swap 0 3) 3 1 2 0 rayDupB rayDup_mem
  · exact rayIMeas_perm_bool iuDup_23 ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) 2 3 0 1
      rayDupB rayDup_mem
  · exact rayIMeas_mem_bool iuSpan_0 rayU23SpanB rayU23Span_mem
  · exact rayIMeas_perm_bool iuSpan_1 (Equiv.swap 0 1) 1 0 2 3 rayU23SpanB rayU23Span_mem
  · exact rayIMeas_perm_bool iuSpan_2 (Equiv.swap 0 2) 2 1 0 3 rayU23SpanB rayU23Span_mem
  · exact rayIMeas_perm_bool iuSpan_3 (Equiv.swap 0 3) 3 1 2 0 rayU23SpanB rayU23Span_mem

private def peelStep (m r : IMeas4) (c : ℝ) : IMeas4 where
  s0 := m.s0 - c * r.s0
  s1 := m.s1 - c * r.s1
  s2 := m.s2 - c * r.s2
  s3 := m.s3 - c * r.s3
  p01 := m.p01 - c * r.p01
  p02 := m.p02 - c * r.p02
  p03 := m.p03 - c * r.p03
  p12 := m.p12 - c * r.p12
  p13 := m.p13 - c * r.p13
  p23 := m.p23 - c * r.p23
  t0 := m.t0 - c * r.t0
  t1 := m.t1 - c * r.t1
  t2 := m.t2 - c * r.t2
  t3 := m.t3 - c * r.t3
  q := m.q - c * r.q

private lemma peelStep_toVec (m r : IMeas4) (c : ℝ) :
    (peelStep m r c).toVec = fun S => m.toVec S - c * r.toVec S := by
  funext S
  unfold IMeas4.toVec muToVec
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  unfold IMeas4.toAtom peelStep
  split <;> ring

private lemma peelStep_mem {m r : IMeas4} {c : ℝ} (hc : 0 ≤ c) (hr : r.toVec ∈ SubspaceRankCone 4)
    (hrem : (peelStep m r c).toVec ∈ SubspaceRankCone 4) : m.toVec ∈ SubspaceRankCone 4 := by
  have heq : m.toVec = c • r.toVec + (peelStep m r c).toVec := by
    funext S
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, peelStep_toVec]
    ring
  rw [heq]
  exact IsSubspaceRankCone.add (IsSubspaceRankCone.smul hc hr) hrem

end IMeasure4

/-! ### Section 3: Stage 2 Greedy Peeling (`t₀, t₁, t₂, t₃ ≥ 0`, `q ≤ 0`) -/

section Stage2

private def stage2Coords (m : IMeas4) (k : Fin 17) : ℝ :=
  match k.val with
  | 0 => -m.q
  | 1 => m.p01 | 2 => m.p02 | 3 => m.p03 | 4 => m.p12 | 5 => m.p13 | 6 => m.p23
  | 7 => m.t0  | 8 => m.t1  | 9 => m.t2  | 10 => m.t3
  | 11 => m.p01 + m.t2 + m.t3 + m.q
  | 12 => m.p02 + m.t1 + m.t3 + m.q
  | 13 => m.p03 + m.t1 + m.t2 + m.q
  | 14 => m.p12 + m.t0 + m.t3 + m.q
  | 15 => m.p13 + m.t0 + m.t2 + m.q
  | _ => m.p23 + m.t0 + m.t1 + m.q

private def stage2Coeffs (a : IMeas4Int) (k : Fin 17) : ℤ :=
  match k.val with
  | 0 => -a.q
  | 1 => a.p01 | 2 => a.p02 | 3 => a.p03 | 4 => a.p12 | 5 => a.p13 | 6 => a.p23
  | 7 => a.t0  | 8 => a.t1  | 9 => a.t2  | 10 => a.t3
  | 11 => a.p01 + a.t2 + a.t3 + a.q
  | 12 => a.p02 + a.t1 + a.t3 + a.q
  | 13 => a.p03 + a.t1 + a.t2 + a.q
  | 14 => a.p12 + a.t0 + a.t3 + a.q
  | 15 => a.p13 + a.t0 + a.t2 + a.q
  | _ => a.p23 + a.t0 + a.t1 + a.q

private lemma stage2Coords_peelStep (m : IMeas4) (a : IMeas4Int) (c : ℝ) (k : Fin 17) :
    stage2Coords (peelStep m a.toR c) k = stage2Coords m k - c * (stage2Coeffs a k : ℝ) := by
  fin_cases k <;> dsimp [stage2Coords, stage2Coeffs, peelStep, IMeas4Int.toR] <;> push_cast <;> ring

private structure Stage2Valid (m : IMeas4) : Prop where
  s0 : 0 ≤ m.s0
  s1 : 0 ≤ m.s1
  s2 : 0 ≤ m.s2
  s3 : 0 ≤ m.s3
  coords : ∀ k : Fin 17, 0 ≤ stage2Coords m k

private def IMeas4Int.isStage2Ray (a : IMeas4Int) : Bool :=
  a.s0 == 0 && a.s1 == 0 && a.s2 == 0 && a.s3 == 0 &&
  decide (0 < stage2Coeffs a 0) && (List.finRange 17).all (fun k => decide (0 ≤ stage2Coeffs a k))

private lemma stage2_greedy_step {m : IMeas4} (hm : Stage2Valid m) {a : IMeas4Int}
    (hr : a.toR.toVec ∈ SubspaceRankCone 4) (hspec : a.isStage2Ray = true) :
    ∃ m' : IMeas4, Stage2Valid m' ∧ (∀ k, stage2Coords m' k ≤ stage2Coords m k) ∧
      (∃ k : Fin 17, 0 < stage2Coeffs a k ∧ stage2Coords m' k = 0) ∧
      (m'.toVec ∈ SubspaceRankCone 4 → m.toVec ∈ SubspaceRankCone 4) := by
  simp only [IMeas4Int.isStage2Ray, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, forall_true_left] at hspec
  obtain ⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, h0⟩, hnn⟩ := hspec
  let supp : Finset (Fin 17) := Finset.univ.filter fun k => 0 < stage2Coeffs a k
  have hne : supp.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  let f : Fin 17 → ℝ := fun k => stage2Coords m k / (stage2Coeffs a k : ℝ)
  let c : ℝ := supp.inf' hne f
  have hc : 0 ≤ c := (Finset.le_inf'_iff _ _).mpr fun k hk =>
    div_nonneg (hm.coords k) (by exact_mod_cast (Finset.mem_filter.mp hk).2.le)
  refine ⟨peelStep m a.toR c, ⟨by simp [peelStep, IMeas4Int.toR, hs0, hm.s0],
      by simp [peelStep, IMeas4Int.toR, hs1, hm.s1],
      by simp [peelStep, IMeas4Int.toR, hs2, hm.s2],
      by simp [peelStep, IMeas4Int.toR, hs3, hm.s3], fun k => ?_⟩,
    fun k => by
      rw [stage2Coords_peelStep]
      exact sub_le_self _ (mul_nonneg hc (by exact_mod_cast hnn k)),
    ?_, peelStep_mem hc hr⟩
  · rw [stage2Coords_peelStep]
    rcases eq_or_lt_of_le (hnn k) with hk0 | hkpos
    · rw [← hk0]
      simp [hm.coords k]
    · have hle : c ≤ f k := Finset.inf'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkpos⟩)
      exact sub_nonneg.mpr ((le_div_iff₀ (by exact_mod_cast hkpos)).mp hle)
  · obtain ⟨k, hk, hck⟩ := Finset.exists_mem_eq_inf' hne f
    have hkpos : 0 < stage2Coeffs a k := (Finset.mem_filter.mp hk).2
    refine ⟨k, hkpos, ?_⟩
    rw [stage2Coords_peelStep]
    dsimp only [c]
    rw [hck, div_mul_cancel₀ _ (by exact_mod_cast hkpos.ne'), sub_self]

private lemma stage2_peel_list (rs : List IMeas4Int)
    (hmem : ∀ a ∈ rs, a.toR.toVec ∈ SubspaceRankCone 4)
    (hspec : ∀ a ∈ rs, a.isStage2Ray = true)
    {m : IMeas4} (hm : Stage2Valid m) :
    ∃ m' : IMeas4, Stage2Valid m' ∧ (∀ k, stage2Coords m' k ≤ stage2Coords m k) ∧
      (∀ a ∈ rs, ∃ k : Fin 17, 0 < stage2Coeffs a k ∧ stage2Coords m' k = 0) ∧
      (m'.toVec ∈ SubspaceRankCone 4 → m.toVec ∈ SubspaceRankCone 4) := by
  induction rs generalizing m with
  | nil => exact ⟨m, hm, fun _ => le_rfl, fun _ h => (List.not_mem_nil h).elim, id⟩
  | cons a rest ih =>
    obtain ⟨m1, hm1, hle1, ⟨k0, hk0, hzk0⟩, hw1⟩ := stage2_greedy_step hm
      (hmem a (by simp)) (hspec a (by simp))
    obtain ⟨m', hm', hle', hzero', hw'⟩ := ih
      (fun b hb => hmem b (by simp [hb])) (fun b hb => hspec b (by simp [hb])) hm1
    refine ⟨m', hm', fun k => (hle' k).trans (hle1 k), fun b hb => ?_, fun h => hw1 (hw' h)⟩
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨k0, hk0, le_antisymm ((hle' k0).trans_eq hzk0) (hm'.coords k0)⟩
    · exact hzero' b hb'

private def triIdx : Fin 4 → Fin 17
  | 0 => 7 | 1 => 8 | 2 => 9 | 3 => 10

private def pairIdx (i j : Fin 4) : Fin 17 :=
  match fin4Mask {i, j} with
  | 3 => 1 | 5 => 2 | 9 => 3 | 6 => 4 | 10 => 5 | _ => 6

private def ingIdx (i j : Fin 4) : Fin 17 :=
  match fin4Mask {i, j} with
  | 3 => 11 | 5 => 12 | 9 => 13 | 6 => 14 | 10 => 15 | _ => 16

private def planeRay : Fin 4 → IMeas4Int
  | 0 => iuPlane_0 | 1 => iuPlane_1 | 2 => iuPlane_2 | 3 => iuPlane_3

private def starRay : Fin 4 → IMeas4Int
  | 0 => iuStar_0 | 1 => iuStar_1 | 2 => iuStar_2 | 3 => iuStar_3

private def spanRay : Fin 4 → IMeas4Int
  | 0 => iuSpan_0 | 1 => iuSpan_1 | 2 => iuSpan_2 | 3 => iuSpan_3

private def dupRay (i j : Fin 4) : IMeas4Int :=
  match fin4Mask {i, j} with
  | 3 => iuDup_01 | 5 => iuDup_02 | 9 => iuDup_03
  | 6 => iuDup_12 | 10 => iuDup_13 | _ => iuDup_23

private lemma stage2Coords_triIdx (m : IMeas4) (i : Fin 4) :
    stage2Coords m (triIdx i) = m.tAt i := by
  fin_cases i <;> rfl

private lemma stage2Coords_pairIdx (m : IMeas4) {i j : Fin 4} (hij : i ≠ j) :
    stage2Coords m (pairIdx i j) = m.pAt i j := by
  fin_cases i <;> fin_cases j <;>
    simp_all [pairIdx, stage2Coords, IMeas4.pAt, IMeas4.toAtom, fin4Mask]

private abbrev Quad4 (a b c d : Fin 4) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

private lemma quad4_swap_ab {a b c d : Fin 4} (h : Quad4 a b c d) : Quad4 b a c d :=
  ⟨h.1.symm, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩

private lemma quad4_swap_cd {a b c d : Fin 4} (h : Quad4 a b c d) : Quad4 a b d c :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.symm⟩

private lemma quad4_swap_bc {a b c d : Fin 4} (h : Quad4 a b c d) : Quad4 a c b d :=
  ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1.symm, h.2.2.2.2.2, h.2.2.2.2.1⟩

private lemma quad4_swap_pairs {a b c d : Fin 4} (h : Quad4 a b c d) : Quad4 c d a b :=
  ⟨h.2.2.2.2.2, h.2.1.symm, h.2.2.2.1.symm, h.2.2.1.symm, h.2.2.2.2.1.symm, h.1⟩

private lemma stage2Coords_ingIdx (m : IMeas4) {a b c d : Fin 4} (h : Quad4 a b c d) :
    stage2Coords m (ingIdx a b) = m.pAt a b + m.tAt c + m.tAt d + m.q := by
  wlog hab : a < b generalizing a b
  · rw [ingIdx, Finset.pair_comm, m.pAt_symm]
    exact this (quad4_swap_ab h) (lt_of_le_of_ne (not_lt.mp hab) h.1.symm)
  wlog hcd : c < d generalizing c d
  · rw [add_right_comm (m.pAt a b) (m.tAt c) (m.tAt d)]
    exact this (quad4_swap_cd h) (lt_of_le_of_ne (not_lt.mp hcd) h.2.2.2.2.2.symm)
  fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide)) <;>
    fin_cases c <;> fin_cases d <;> (try exact absurd hcd (by decide)) <;>
    (try exact absurd h (by decide)) <;>
    simp [ingIdx, stage2Coords, IMeas4.pAt, IMeas4.tAt, IMeas4.toAtom, fin4Mask]

private lemma stage2_i_le {m : IMeas4} (hv : Stage2Valid m) {a b c d : Fin 4} (h : Quad4 a b c d) :
    -m.q ≤ m.pAt a b + m.tAt c + m.tAt d := by
  have h0 := hv.coords (ingIdx a b)
  rw [stage2Coords_ingIdx m h] at h0
  linarith

private lemma exists_quad4_of_ne {a b : Fin 4} (hab : a ≠ b) :
    ∃ c d : Fin 4, Quad4 a b c d :=
  (by decide : ∀ a b : Fin 4, a ≠ b → ∃ c d : Fin 4, Quad4 a b c d) a b hab

private lemma exists_fourth {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : Fin 4, Quad4 a b c d :=
  (by decide : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ∃ d : Fin 4, Quad4 a b c d) a b c hab hac
    hbc

private lemma fin4_bool_cases (f : Fin 4 → Bool) :
    (∀ i, f i = false) ∨ (∀ i, f i = true) ∨
    (∃ a b c d : Fin 4, Quad4 a b c d ∧
      f a = false ∧ f b = true ∧ f c = true ∧ f d = true) ∨
    (∃ a b c d : Fin 4, Quad4 a b c d ∧
      f a = true ∧ f b = true ∧ f c = false ∧ f d = false) ∨
    (∃ a b c d : Fin 4, Quad4 a b c d ∧
      f a = true ∧ f b = false ∧ f c = false ∧ f d = false) := by
  have hall (c : Bool) (h0 : f 0 = c) (h1 : f 1 = c) (h2 : f 2 = c) (h3 : f 3 = c) :
      ∀ i, f i = c := fun i => by fin_cases i <;> assumption
  rcases h0 : f 0 <;> rcases h1 : f 1 <;> rcases h2 : f 2 <;> rcases h3 : f 3
  · exact Or.inl (hall false h0 h1 h2 h3)
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨3, 0, 1, 2, by decide, h3, h0, h1, h2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨2, 0, 1, 3, by decide, h2, h0, h1, h3⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨2, 3, 0, 1, by decide, h2, h3, h0, h1⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨1, 0, 2, 3, by decide, h1, h0, h2, h3⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨1, 3, 0, 2, by decide, h1, h3, h0, h2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨1, 2, 0, 3, by decide, h1, h2, h0, h3⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨0, 1, 2, 3, by decide, h0, h1, h2, h3⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨0, 1, 2, 3, by decide, h0, h1, h2, h3⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨0, 3, 1, 2, by decide, h0, h3, h1, h2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨0, 2, 1, 3, by decide, h0, h2, h1, h3⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨1, 0, 2, 3, by decide, h1, h0, h2, h3⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨0, 1, 2, 3, by decide, h0, h1, h2, h3⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨2, 0, 1, 3, by decide, h2, h0, h1, h3⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨3, 0, 1, 2, by decide, h3, h0, h1, h2⟩
  · exact Or.inr <| Or.inl (hall true h0 h1 h2 h3)

private lemma stage2_plane_zero {m : IMeas4} (hD : 0 < -m.q)
    (hz : ∀ a ∈ stage2Rays, ∃ k : Fin 17, 0 < stage2Coeffs a k ∧ stage2Coords m k = 0)
    (i : Fin 4) (ht : 0 < m.tAt i) : ∃ j : Fin 4, j ≠ i ∧ m.pAt i j = 0 := by
  obtain ⟨k, hk, hzk⟩ := hz (planeRay i) ((by decide : ∀ x, planeRay x ∈ stage2Rays) i)
  have hcases := (by decide : ∀ x k, 0 < stage2Coeffs (planeRay x) k →
    k = 0 ∨ k = triIdx x ∨ ∃ j : Fin 4, j ≠ x ∧ k = pairIdx x j) i k hk
  rcases hcases with rfl | rfl | ⟨j, hji, rfl⟩
  · exact absurd hzk hD.ne'
  · exact absurd (by rwa [stage2Coords_triIdx] at hzk) ht.ne'
  · exact ⟨j, hji, by rwa [stage2Coords_pairIdx m hji.symm] at hzk⟩

private lemma stage2_star_zero {m : IMeas4} (hD : 0 < -m.q)
    (hz : ∀ a ∈ stage2Rays, ∃ k : Fin 17, 0 < stage2Coeffs a k ∧ stage2Coords m k = 0)
    (i : Fin 4) (ht : ∀ j ≠ i, 0 < m.tAt j) :
    ∃ u v : Fin 4, u ≠ i ∧ v ≠ i ∧ u ≠ v ∧ m.pAt u v = 0 := by
  obtain ⟨k, hk, hzk⟩ := hz (starRay i) ((by decide : ∀ x, starRay x ∈ stage2Rays) i)
  have hcases := (by decide : ∀ x k, 0 < stage2Coeffs (starRay x) k →
    k = 0 ∨ (∃ j : Fin 4, j ≠ x ∧ k = triIdx j) ∨
      ∃ u v : Fin 4, u ≠ x ∧ v ≠ x ∧ u ≠ v ∧ k = pairIdx u v) i k hk
  rcases hcases with rfl | ⟨j, hji, rfl⟩ | ⟨u, v, hui, hvi, huv, rfl⟩
  · exact absurd hzk hD.ne'
  · exact absurd (by rwa [stage2Coords_triIdx] at hzk) (ht j hji).ne'
  · exact ⟨u, v, hui, hvi, huv, by rwa [stage2Coords_pairIdx m huv] at hzk⟩

private lemma stage2_dup_zero {m : IMeas4} (hD : 0 < -m.q)
    (hz : ∀ a ∈ stage2Rays, ∃ k : Fin 17, 0 < stage2Coeffs a k ∧ stage2Coords m k = 0)
    {a b c d : Fin 4} (h : Quad4 a b c d)
    (hc : 0 < m.tAt c) (hd : 0 < m.tAt d) :
    m.pAt c d = 0 ∨ m.pAt a b + m.tAt c + m.tAt d = -m.q := by
  have hmem := (by decide : ∀ a b : Fin 4, a ≠ b → dupRay a b ∈ stage2Rays) a b h.1
  obtain ⟨k, hk, hzk⟩ := hz (dupRay a b) hmem
  have hcases := (by decide : ∀ a b c d : Fin 4, Quad4 a b c d →
    ∀ k, 0 < stage2Coeffs (dupRay a b) k →
      k = 0 ∨ k = pairIdx c d ∨ k = triIdx c ∨ k = triIdx d ∨ k = ingIdx a b) a b c d h k hk
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact absurd hzk hD.ne'
  · exact Or.inl (by rwa [stage2Coords_pairIdx m h.2.2.2.2.2] at hzk)
  · exact absurd (by rwa [stage2Coords_triIdx] at hzk) hc.ne'
  · exact absurd (by rwa [stage2Coords_triIdx] at hzk) hd.ne'
  · exact Or.inr (by rw [stage2Coords_ingIdx m h] at hzk; linarith)

private lemma stage2_span_zero {m : IMeas4} (hD : 0 < -m.q)
    (hz : ∀ a ∈ stage2Rays, ∃ k : Fin 17, 0 < stage2Coeffs a k ∧ stage2Coords m k = 0)
    (a : Fin 4) (ht : ∀ j ≠ a, 0 < m.tAt j) :
    ∃ x y z : Fin 4, Quad4 a x y z ∧ m.pAt a x + m.tAt y + m.tAt z = -m.q := by
  obtain ⟨k, hk, hzk⟩ := hz (spanRay a) ((by decide : ∀ x, spanRay x ∈ stage2Rays) a)
  have hcases := (by decide : ∀ x k, 0 < stage2Coeffs (spanRay x) k →
    k = 0 ∨ (∃ j : Fin 4, j ≠ x ∧ k = triIdx j) ∨
      ∃ u y z : Fin 4, Quad4 x u y z ∧ k = ingIdx x u) a k hk
  rcases hcases with rfl | ⟨j, hja, rfl⟩ | ⟨x, y, z, hq, rfl⟩
  · exact absurd hzk hD.ne'
  · exact absurd (by rwa [stage2Coords_triIdx] at hzk) (ht j hja).ne'
  · exact ⟨x, y, z, hq, by rw [stage2Coords_ingIdx m hq] at hzk; linarith⟩

private lemma quad4_mem_of_ne {a b c d x : Fin 4} (h : Quad4 a b c d) (hx : x ≠ a) :
    x = b ∨ x = c ∨ x = d :=
  (by decide : ∀ a b c d x : Fin 4, Quad4 a b c d → x ≠ a → x = b ∨ x = c ∨ x = d) a b c d x h hx

private lemma stage2_contradiction_of_rays {m : IMeas4} (hv : Stage2Valid m) (hD : 0 < -m.q)
    (hz : ∀ a ∈ stage2Rays, ∃ k : Fin 17, 0 < stage2Coeffs a k ∧ stage2Coords m k = 0) : False := by
  have hp_nn {i j : Fin 4} (hij : i ≠ j) : 0 ≤ m.pAt i j :=
    stage2Coords_pairIdx m hij ▸ hv.coords (pairIdx i j)
  have ht_pos {i : Fin 4} (h : decide (m.tAt i = 0) = false) : 0 < m.tAt i :=
    lt_of_le_of_ne (stage2Coords_triIdx m i ▸ hv.coords (triIdx i)) (Ne.symm (of_decide_eq_false h))
  have ht_zero {i : Fin 4} (h : decide (m.tAt i = 0) = true) : m.tAt i = 0 := of_decide_eq_true h
  rcases fin4_bool_cases (fun i => decide (m.tAt i = 0)) with h0 | h4 |
      ⟨a, b, c, d, hq, ha, hb, hc, hd⟩ | ⟨a, b, c, d, hq, ha, hb, hc, hd⟩ |
      ⟨a, b, c, d, hq, ha, hb, hc, hd⟩
  · obtain ⟨k, hk, hzk⟩ := hz iuU24 (by decide)
    rcases (by decide : ∀ k, 0 < stage2Coeffs iuU24 k → k = 0 ∨ ∃ i, k = triIdx i) k hk with
      rfl | ⟨i, rfl⟩
    · exact hD.ne' hzk
    · exact (ht_pos (h0 i)).ne' (stage2Coords_triIdx m i ▸ hzk)
  · obtain ⟨k, hk, hzk⟩ := hz iuQuad5 (by decide)
    rcases (by decide : ∀ k, 0 < stage2Coeffs iuQuad5 k →
        k = 0 ∨ ∃ i j, i ≠ j ∧ k = pairIdx i j) k hk with rfl | ⟨i, j, hij, rfl⟩
    · exact hD.ne' hzk
    · obtain ⟨u, v, hquv⟩ := exists_quad4_of_ne hij
      linarith [stage2_i_le hv hquv, stage2Coords_pairIdx m hij ▸ hzk,
        ht_zero (h4 u), ht_zero (h4 v)]
  · obtain ⟨j, hja, hp⟩ := stage2_plane_zero hD hz a (ht_pos ha)
    obtain ⟨u, v, hquv⟩ := exists_quad4_of_ne hja.symm
    have hzero_ne (x : Fin 4) (hx : x ≠ a) : m.tAt x = 0 := by
      rcases quad4_mem_of_ne hq hx with rfl | rfl | rfl <;> exact ht_zero ‹_›
    linarith [stage2_i_le hv hquv, hzero_ne u hquv.2.1.symm, hzero_ne v hquv.2.2.1.symm]
  · have hstep2 : ∀ {x y : Fin 4}, Quad4 a b x y → 0 < m.tAt x → -m.q ≤ m.tAt y :=
      fun {x y} hxy htx => by
        obtain ⟨j, hjx, hp⟩ := stage2_plane_zero hD hz x htx
        rcases quad4_mem_of_ne (quad4_swap_pairs hxy) hjx with rfl | rfl | rfl
        · linarith [stage2_i_le hv (quad4_swap_pairs hxy), ht_zero ha, ht_zero hb]
        · linarith [stage2_i_le hv (quad4_swap_bc (quad4_swap_pairs hxy)), ht_zero hb]
        · linarith [stage2_i_le hv (quad4_swap_bc (quad4_swap_cd (quad4_swap_pairs hxy))),
            ht_zero ha]
    have htd : -m.q ≤ m.tAt d := hstep2 hq (ht_pos hc)
    have htc : -m.q ≤ m.tAt c := hstep2 (quad4_swap_cd hq) (ht_pos hd)
    rcases stage2_dup_zero hD hz hq (ht_pos hc) (ht_pos hd) with hpcd | hsum
    · linarith [stage2_i_le hv (quad4_swap_pairs hq), ht_zero ha, ht_zero hb]
    · linarith [hp_nn hq.1]
  · have hpos_ne (x : Fin 4) (hx : x ≠ a) : 0 < m.tAt x := by
      rcases quad4_mem_of_ne hq hx with rfl | rfl | rfl <;> exact ht_pos ‹_›
    obtain ⟨u, v, hua, hva, huv, hpuv⟩ := stage2_star_zero hD hz a hpos_ne
    obtain ⟨w, hqw⟩ := exists_fourth hua.symm hva.symm huv
    have htw : -m.q ≤ m.tAt w := by
      linarith [stage2_i_le hv (quad4_swap_pairs (quad4_swap_bc (quad4_swap_cd hqw))), ht_zero ha]
    have htu : -m.q ≤ m.tAt u := by
      rcases stage2_dup_zero hD hz hqw (hpos_ne v hva) (hpos_ne w hqw.2.2.1.symm) with hpvw | hsum
      · linarith [stage2_i_le hv (quad4_swap_pairs hqw), ht_zero ha]
      · linarith [hp_nn hua.symm, hpos_ne v hva]
    have htv : -m.q ≤ m.tAt v := by
      rcases stage2_dup_zero hD hz (quad4_swap_bc hqw) (hpos_ne u hua)
          (hpos_ne w hqw.2.2.1.symm) with hpuw | hsum
      · linarith [stage2_i_le hv (quad4_swap_pairs (quad4_swap_bc hqw)), ht_zero ha]
      · linarith [hp_nn hva.symm, hpos_ne u hua]
    obtain ⟨x, y, z, hqxyz, hsum⟩ := stage2_span_zero hD hz a hpos_ne
    have hge (t : Fin 4) (ht : t ≠ a) : -m.q ≤ m.tAt t := by
      rcases quad4_mem_of_ne hqw ht with rfl | rfl | rfl <;> assumption
    linarith [hp_nn hqxyz.1, hge y hqxyz.2.1.symm, hge z hqxyz.2.2.1.symm]

private lemma imeas_toVec_mem_of_nonneg (m : IMeas4)
    (hs0 : 0 ≤ m.s0) (hs1 : 0 ≤ m.s1) (hs2 : 0 ≤ m.s2) (hs3 : 0 ≤ m.s3)
    (hp01 : 0 ≤ m.p01) (hp02 : 0 ≤ m.p02) (hp03 : 0 ≤ m.p03)
    (hp12 : 0 ≤ m.p12) (hp13 : 0 ≤ m.p13) (hp23 : 0 ≤ m.p23)
    (ht0 : 0 ≤ m.t0) (ht1 : 0 ≤ m.t1) (ht2 : 0 ≤ m.t2) (ht3 : 0 ≤ m.t3)
    (hq : 0 ≤ m.q) : m.toVec ∈ SubspaceRankCone 4 := by
  refine muToVec_mem_of_nonneg fun A => ?_
  unfold IMeas4.toAtom
  split <;> first | assumption | exact le_rfl

private lemma stage2_peel_complete {m : IMeas4} (hv : Stage2Valid m) :
    m.toVec ∈ SubspaceRankCone 4 := by
  have hspec : ∀ a ∈ stage2Rays, a.isStage2Ray = true := List.all_eq_true.mp (by decide)
  obtain ⟨m', hv', _, hzero', hw⟩ := stage2_peel_list stage2Rays stage2Rays_mem hspec hv
  have hq0 : m'.q = 0 := by
    by_contra hne
    have hqle : m'.q ≤ 0 := neg_nonneg.mp (hv'.coords 0)
    exact stage2_contradiction_of_rays hv' (neg_pos.mpr (lt_of_le_of_ne hqle hne)) hzero'
  exact hw (imeas_toVec_mem_of_nonneg m' hv'.s0 hv'.s1 hv'.s2 hv'.s3
    (hv'.coords 1) (hv'.coords 2) (hv'.coords 3) (hv'.coords 4) (hv'.coords 5) (hv'.coords 6)
    (hv'.coords 7) (hv'.coords 8) (hv'.coords 9) (hv'.coords 10) hq0.ge)

end Stage2

/-! ### Section 4: Stage 1 Peeling and the Four-Variable Ingleton Characterization -/

section Stage1AndMain

private lemma stage1_finish (y : IMeas4)
    (hs0 : 0 ≤ y.s0) (hs1 : 0 ≤ y.s1) (hs2 : 0 ≤ y.s2) (hs3 : 0 ≤ y.s3)
    (hp01 : 0 ≤ y.p01) (hp02 : 0 ≤ y.p02) (hp03 : 0 ≤ y.p03)
    (hp12 : 0 ≤ y.p12) (hp13 : 0 ≤ y.p13) (hp23 : 0 ≤ y.p23)
    (ht0 : 0 ≤ y.t0) (ht1 : 0 ≤ y.t1) (ht2 : 0 ≤ y.t2) (ht3 : 0 ≤ y.t3)
    (hi01 : 0 ≤ y.p01 + y.t2 + y.t3 + y.q) (hi02 : 0 ≤ y.p02 + y.t1 + y.t3 + y.q)
    (hi03 : 0 ≤ y.p03 + y.t1 + y.t2 + y.q) (hi12 : 0 ≤ y.p12 + y.t0 + y.t3 + y.q)
    (hi13 : 0 ≤ y.p13 + y.t0 + y.t2 + y.q) (hi23 : 0 ≤ y.p23 + y.t0 + y.t1 + y.q) :
    y.toVec ∈ SubspaceRankCone 4 := by
  rcases le_or_gt 0 y.q with hq | hq
  · exact imeas_toVec_mem_of_nonneg y hs0 hs1 hs2 hs3 hp01 hp02 hp03 hp12 hp13 hp23
      ht0 ht1 ht2 ht3 hq
  · refine stage2_peel_complete ⟨hs0, hs1, hs2, hs3, fun k => ?_⟩
    fin_cases k <;> simp [stage2Coords] <;> linarith

private lemma stage1_peel_p01 (x : IMeas4) (hx : x.IsIng4)
    (hp : x.p01 = 0) : x.toVec ∈ SubspaceRankCone 4 := by
  have ht2 : 0 ≤ x.t2 := by linarith [hx.a01_2]
  have ht3 : 0 ≤ x.t3 := by linarith [hx.a01_3]
  refine peelStep_mem (le_max_left 0 (-x.t0)) iuU23_0_mem
    (peelStep_mem (le_max_left 0 (-x.t1)) iuU23_1_mem ?_)
  have hc01 : max 0 (-x.t0) + max 0 (-x.t1) ≤ x.p23 := by
    rcases le_total 0 (-x.t0) with h0 | h0 <;> rcases le_total 0 (-x.t1) with h1 | h1
    · rw [max_eq_right h0, max_eq_right h1]
      linarith [hx.g01]
    · rw [max_eq_right h0, max_eq_left h1]
      linarith [hx.a23_0]
    · rw [max_eq_left h0, max_eq_right h1]
      linarith [hx.a23_1]
    · rw [max_eq_left h0, max_eq_left h1]
      linarith [hx.p23]
  dsimp [peelStep, IMeas4Int.toR, iuU23_0, iuU23_1]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero,
    sub_neg_eq_add]
  refine stage1_finish _ hx.s0 hx.s1 hx.s2 hx.s3
    hx.p01 (sub_nonneg.mpr (max_le hx.p02 (by linarith [hx.a02_1])))
    (sub_nonneg.mpr (max_le hx.p03 (by linarith [hx.a03_1])))
    (sub_nonneg.mpr (max_le hx.p12 (by linarith [hx.a12_0])))
    (sub_nonneg.mpr (max_le hx.p13 (by linarith [hx.a13_0])))
    (by linarith) (by linarith [le_max_right 0 (-x.t0)])
    (by linarith [le_max_right 0 (-x.t1)]) ht2 ht3
    hx.i01 (by linarith [hx.i02]) (by linarith [hx.i03])
    (by linarith [hx.i12]) (by linarith [hx.i13]) (by linarith [hx.i23])

private lemma stage1_u34_valid {m : IMeas4} (hi : m.IsIng4) {cU : ℝ}
    (h01 : cU ≤ m.p01) (h02 : cU ≤ m.p02) (h03 : cU ≤ m.p03)
    (h12 : cU ≤ m.p12) (h13 : cU ≤ m.p13) (h23 : cU ≤ m.p23) :
    (peelStep m iuU34.toR cU).IsIng4 := by
  dsimp [peelStep, IMeas4Int.toR, iuU34]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero,
    sub_neg_eq_add]
  exact
    { s0 := hi.s0, s1 := hi.s1, s2 := hi.s2, s3 := hi.s3
      p01 := by linarith, p02 := by linarith, p03 := by linarith
      p12 := by linarith, p13 := by linarith, p23 := by linarith
      a01_2 := by linarith [hi.a01_2], a01_3 := by linarith [hi.a01_3]
      a02_1 := by linarith [hi.a02_1], a02_3 := by linarith [hi.a02_3]
      a03_1 := by linarith [hi.a03_1], a03_2 := by linarith [hi.a03_2]
      a12_0 := by linarith [hi.a12_0], a12_3 := by linarith [hi.a12_3]
      a13_0 := by linarith [hi.a13_0], a13_2 := by linarith [hi.a13_2]
      a23_0 := by linarith [hi.a23_0], a23_1 := by linarith [hi.a23_1]
      i01 := by linarith [hi.i01], i02 := by linarith [hi.i02], i03 := by linarith [hi.i03]
      i12 := by linarith [hi.i12], i13 := by linarith [hi.i13], i23 := by linarith [hi.i23]
      g01 := by linarith [hi.g01], g01b := by linarith [hi.g01b], g02 := by linarith [hi.g02]
      g02b := by linarith [hi.g02b], g03 := by linarith [hi.g03], g03b := by linarith [hi.g03b] }

private lemma stage1_peel_min_p01 {m : IMeas4} (hi : m.IsIng4)
    (hp_le : ∀ i j : Fin 4, i ≠ j → m.p01 ≤ m.pAt i j) : m.toVec ∈ SubspaceRankCone 4 := by
  have h02 : m.p01 ≤ m.p02 := hp_le 0 2 (by decide)
  have h03 : m.p01 ≤ m.p03 := hp_le 0 3 (by decide)
  have h12 : m.p01 ≤ m.p12 := hp_le 1 2 (by decide)
  have h13 : m.p01 ≤ m.p13 := hp_le 1 3 (by decide)
  have h23 : m.p01 ≤ m.p23 := hp_le 2 3 (by decide)
  let cT : ℝ := max 0 (-(min (min m.t0 m.t1) (min m.t2 m.t3)))
  rcases le_total cT m.p01 with hle | _
  · refine peelStep_mem (c := cT) (le_max_left _ _) iuU34_mem ?_
    have hi1 := stage1_u34_valid hi hle (hle.trans h02) (hle.trans h03)
      (hle.trans h12) (hle.trans h13) (hle.trans h23)
    have hgeT : -(min (min m.t0 m.t1) (min m.t2 m.t3)) ≤ cT := le_max_right _ _
    refine stage1_finish _ hi1.s0 hi1.s1 hi1.s2 hi1.s3
      hi1.p01 hi1.p02 hi1.p03 hi1.p12 hi1.p13 hi1.p23 ?_ ?_ ?_ ?_
      hi1.i01 hi1.i02 hi1.i03 hi1.i12 hi1.i13 hi1.i23
    all_goals
      dsimp [peelStep, IMeas4Int.toR, iuU34]
      simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, sub_neg_eq_add]
      linarith [min_le_left (min m.t0 m.t1) (min m.t2 m.t3),
        min_le_right (min m.t0 m.t1) (min m.t2 m.t3),
        min_le_left m.t0 m.t1, min_le_right m.t0 m.t1,
        min_le_left m.t2 m.t3, min_le_right m.t2 m.t3]
  · refine peelStep_mem hi.p01 iuU34_mem ?_
    exact stage1_peel_p01 _ (stage1_u34_valid hi le_rfl h02 h03 h12 h13 h23)
      (by simp [peelStep, IMeas4Int.toR, iuU34])

private lemma stage1_from_poly {h : Finset (Fin 4) → ℝ} (hpm : IsPolymatroid h)
    (hing : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      0 ≤ ingletonExpr h {i} {j} {k} {l}) : h ∈ SubspaceRankCone 4 := by
  let pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hne : pairs.Nonempty := ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
  obtain ⟨⟨a, b⟩, hab_mem, hmin⟩ :=
    Finset.exists_min_image pairs (fun p => (IMeas4.ofVec h).pAt p.1 p.2) hne
  have hab : a ≠ b := (Finset.mem_filter.mp hab_mem).2
  have hminP (i j : Fin 4) (hij : i ≠ j) :
      (IMeas4.ofVec h).pAt a b ≤ (IMeas4.ofVec h).pAt i j :=
    hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 a
  let b' : Fin 4 := σ₁.symm b
  have hb' : b' ≠ 0 := fun hb0 => hab (by simpa [b', σ₁] using (congrArg σ₁ hb0).symm)
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 1 b').trans σ₁
  have hσ0 : σ 0 = a := by
    simp [σ, σ₁, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hb'.symm]
  have hσ1 : σ 1 = b := by simp [σ, b']
  let h' : Finset (Fin 4) → ℝ := fun S => h (S.image σ)
  have hpm' : IsPolymatroid h' :=
    { empty_eq := by simpa [h'] using hpm.empty_eq
      mono := fun hST => hpm.mono (Finset.image_subset_image hST)
      submod := fun S T => by
        simp only [h', Finset.image_union, Finset.image_inter _ _ σ.injective]
        exact hpm.submod (S.image σ) (T.image σ) }
  have hing' : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      0 ≤ ingletonExpr h' {i} {j} {k} {l} := fun i j k l h1 h2 h3 h4 h5 h6 => by
    simpa only [h', ingletonExpr, vecCondMutualInfo, vecMutualInfo, Finset.image_union,
      Finset.image_singleton] using
      hing (σ i) (σ j) (σ k) (σ l) (σ.injective.ne h1) (σ.injective.ne h2)
        (σ.injective.ne h3) (σ.injective.ne h4) (σ.injective.ne h5) (σ.injective.ne h6)
  suffices hmem' : h' ∈ SubspaceRankCone 4 by
    have heq : h = fun S => h' (S.image σ.symm) := funext fun S => by
      simp [h', Finset.image_image]
    rw [heq]
    exact subspaceRankCone_pullback_map σ.symm hmem'
  rw [← IMeas4.ofVec_toVec h' hpm'.empty_eq]
  have hp_le (i j : Fin 4) (hij : i ≠ j) : (IMeas4.ofVec h').p01 ≤ (IMeas4.ofVec h').pAt i j := by
    have h1 : (IMeas4.ofVec h').p01 = (IMeas4.ofVec h).pAt a b := by
      rw [show (IMeas4.ofVec h').p01 = iAtom h' {0, 1} from rfl,
        iAtom_perm, Finset.image_insert, Finset.image_singleton, hσ0, hσ1, IMeas4.ofVec_pAt h hab]
    have h2 : (IMeas4.ofVec h').pAt i j = (IMeas4.ofVec h).pAt (σ i) (σ j) := by
      rw [IMeas4.ofVec_pAt h' hij, iAtom_perm, Finset.image_insert, Finset.image_singleton,
        IMeas4.ofVec_pAt h (σ.injective.ne hij)]
    rw [h1, h2]
    exact hminP (σ i) (σ j) (σ.injective.ne hij)
  exact stage1_peel_min_p01 (ofVec_isIng4 hpm' hing') hp_le

/-- **Four-variable Ingleton characterization (`L_4 = Ingleton_4`)**
([HammerRomashchenkoShenVereshchagin2000], consulted via [Kinser2011], `arXiv:0905.1519v3`, §1.2,
p. 2): a four-variable vector `h : Finset (Fin 4) → ℝ` lies in `SubspaceRankCone 4` if and only if
`IsPolymatroid h` and `h` satisfies all six singleton Ingleton inequalities. -/
theorem mem_subspaceRankCone_four_iff (h : Finset (Fin 4) → ℝ) :
    h ∈ SubspaceRankCone 4 ↔
      IsPolymatroid h ∧
        ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
          0 ≤ ingletonExpr h {i} {j} {k} {l} := by
  constructor
  · intro hL
    have hing := subspaceRankCone_subset_ingletonCone 4 hL
    exact ⟨hing.1, fun i j k l _ _ _ _ _ _ => hing.2 {k} {l} {i} {j}⟩
  · rintro ⟨hpm, hing⟩
    exact stage1_from_poly hpm hing

/-- **Exact cone equality `SubspaceRankCone 4 = IngletonCone 4`**
([HammerRomashchenkoShenVereshchagin2000], consulted via [Kinser2011], `arXiv:0905.1519v3`, §1.2,
p. 2). Contrasts with `subspaceRankCone_ssubset_ingletonCone` in `KinserSubspaceInequality.lean`,
which proves strict inclusion `SubspaceRankCone n ⊂ IngletonCone n` for all `n ≥ 5`. -/
theorem subspaceRankCone_four_eq_ingletonCone :
    SubspaceRankCone 4 = IngletonCone 4 := by
  refine Set.Subset.antisymm (subspaceRankCone_subset_ingletonCone 4) ?_
  rintro h ⟨hpm, hing⟩
  exact (mem_subspaceRankCone_four_iff h).mpr
    ⟨hpm, fun i j k l _ _ _ _ _ _ => hing {k} {l} {i} {j}⟩

/-- Every vector in `IngletonCone 4` lies in `AlmostEntropicCone 4` ($\overline{\Gamma^*_4}$). -/
theorem ingletonCone_four_subset_almostEntropic :
    IngletonCone 4 ⊆ AlmostEntropicCone 4 := by
  rw [← subspaceRankCone_four_eq_ingletonCone]
  exact subspaceRankCone_subset_almostEntropic

end Stage1AndMain

/-! ### Section 5: Master Strict Entropic Cone Hierarchy (`n ≥ 4`) -/

section StrictHierarchy

/-- Every vector in `AlmostEntropicCone n` ($\overline{\Gamma^*_n}$) is a Shannon polymatroid. -/
theorem almostEntropicCone_subset_polymatroids (n : ℕ) :
    AlmostEntropicCone n ⊆ {h | IsPolymatroid h} := by
  have hclosed : IsClosed {h : Finset (Fin n) → ℝ | IsPolymatroid h} := by
    have heq : {h : Finset (Fin n) → ℝ | IsPolymatroid h} =
        {h | h ∅ = 0} ∩
        (⋂ (S : Finset (Fin n)) (T : Finset (Fin n)) (_ : S ⊆ T), {h | h S ≤ h T}) ∩
        (⋂ (S : Finset (Fin n)) (T : Finset (Fin n)),
          {h | h (S ∪ T) + h (S ∩ T) ≤ h S + h T}) := by
      ext h
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun hp => ⟨⟨hp.empty_eq, fun _ _ hST => hp.mono hST⟩, fun S T => hp.submod S T⟩,
        fun ⟨⟨he, hm⟩, hs⟩ => ⟨he, fun hST => hm _ _ hST, hs⟩⟩
    rw [heq]
    refine ((isClosed_eq (continuous_apply ∅) continuous_const).inter ?_).inter ?_
    · exact isClosed_iInter fun S => isClosed_iInter fun T => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply S) (continuous_apply T)
    · exact isClosed_iInter fun S => isClosed_iInter fun T =>
        isClosed_le ((continuous_apply (S ∪ T)).add (continuous_apply (S ∩ T)))
          ((continuous_apply S).add (continuous_apply T))
  refine closure_minimal ?_ hclosed
  rintro h ⟨α, _, P, rfl⟩
  exact entVec_isPolymatroid P

/-- For every `n ≥ 4`, `AlmostEntropicCone n` is a strict subset of the Shannon polymatroid cone
`{h | IsPolymatroid h}` ([ZhangYeung1998], Section II, Theorem 4, eq. (26), p. 1443). -/
theorem almostEntropicCone_ssubset_polymatroids {n : ℕ} (hn : 4 ≤ n) :
    AlmostEntropicCone n ⊂ {h | IsPolymatroid h} :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨almostEntropicCone_subset_polymatroids n, almostEntropicCone_ne_polymatroids hn⟩

/-- **Strict entropic cone hierarchy for all `n ≥ 4`**, combining the separations across
`SubspaceRankEntropy`, `EntropicConeNonClosure`, and `NonShannon`:
$$L_n^{\mathrm{lin}} \subsetneq \Upsilon_n \subseteq \Gamma^*_n \subsetneq
  \overline{\Gamma^*_n} \subsetneq \Gamma_n \quad\text{and}\quad
  L_n \subsetneq \overline{\Gamma^*_n}.$$ -/
theorem entropic_cone_strict_hierarchy {n : ℕ} (hn : 4 ≤ n) :
    LinearEntropicRegion n ⊂ GroupCharacterizableRegion n ∧
      GroupCharacterizableRegion n ⊆ EntropicRegion n ∧
      EntropicRegion n ⊂ AlmostEntropicCone n ∧
      AlmostEntropicCone n ⊂ {h | IsPolymatroid h} ∧
      SubspaceRankCone n ⊂ AlmostEntropicCone n :=
  ⟨linearEntropic_ssubset_groupCharacterizable hn,
    groupCharacterizable_subset_entropic,
    entropicRegion_ssubset_almostEntropic (by omega),
    almostEntropicCone_ssubset_polymatroids hn,
    subspaceRankCone_ssubset_almostEntropic hn⟩

end StrictHierarchy

end Cslib.Probability.PMF
