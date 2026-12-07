/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.SubspaceRankEntropy
import CslibFrontier.Probability.EntropicConeNonClosure
import Mathlib.Data.ZMod.Basic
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
   close them under `Equiv.Perm (Fin 4)` via `subspaceRankCone_pullback_map` to obtain 25 explicit
   rays in `SubspaceRankCone 4`.
3. **Stage 1** peels $U_{3,4}$ and at most two $U_{2,3}$ rays to reduce any Ingleton polymatroid to
   one with all four triple atoms nonnegative (`Stage2Valid`).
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

/-- Computable deduplicated span list of vectors in `Fin m → ZMod p`, used to certify exact
`Module.finrank` over `ZMod 2` and `ZMod 3` for extreme rays of `IngletonCone 4`. -/
private def spanList {p m : ℕ} [NeZero p] : List (Fin m → ZMod p) → List (Fin m → ZMod p)
  | [] => [0]
  | v :: vs =>
      let prev := spanList vs
      (prev.flatMap fun u => (List.finRange p).map fun c => u + (c.val : ZMod p) • v).dedup

private lemma mem_spanList_iff {p m : ℕ} [Fact (Nat.Prime p)]
    (vs : List (Fin m → ZMod p)) (x : Fin m → ZMod p) :
    x ∈ spanList vs ↔ x ∈ Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p)) := by
  induction vs generalizing x with
  | nil =>
      simp only [spanList, List.mem_singleton, List.toFinset_nil, Finset.coe_empty,
        Submodule.span_empty, Submodule.mem_bot]
  | cons v vs ih =>
      simp only [spanList, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and]
      have hset : ((v :: vs).toFinset : Set (Fin m → ZMod p)) =
          insert v (vs.toFinset : Set (Fin m → ZMod p)) := by
        ext y
        simp
      rw [hset, Submodule.mem_span_insert]
      constructor
      · rintro ⟨u, hu, c, rfl⟩
        exact ⟨(c.val : ZMod p), u, (ih u).mp hu, add_comm _ _⟩
      · rintro ⟨a, y, hy, rfl⟩
        refine ⟨y, (ih y).mpr hy, ⟨a.val, ZMod.val_lt a⟩, ?_⟩
        simp only [ZMod.natCast_zmod_val, add_comm]

private lemma spanList_nodup {p m : ℕ} [NeZero p] (vs : List (Fin m → ZMod p)) :
    (spanList vs).Nodup := by
  cases vs with
  | nil => simp [spanList]
  | cons _ _ => exact List.nodup_dedup _

private def evalBool4 (f : Bool → Bool → Bool → Bool → ℕ) (S : Finset (Fin 4)) : ℝ :=
  (f (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
     (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S)) : ℝ)

private lemma iSup_span_eq_span_append {p m : ℕ} [Fact (Nat.Prime p)]
    (gens : Fin 4 → List (Fin m → ZMod p)) (S : Finset (Fin 4)) :
    let W : Fin 4 → Submodule (ZMod p) (Fin m → ZMod p) :=
      fun i => Submodule.span (ZMod p) ((gens i).toFinset : Set (Fin m → ZMod p))
    let vs :=
      (if decide ((0 : Fin 4) ∈ S) then gens 0 else []) ++
      (if decide ((1 : Fin 4) ∈ S) then gens 1 else []) ++
      (if decide ((2 : Fin 4) ∈ S) then gens 2 else []) ++
      (if decide ((3 : Fin 4) ∈ S) then gens 3 else [])
    (⨆ i ∈ S, W i) = Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p)) := by
  intro W vs
  apply le_antisymm
  · refine iSup₂_le fun i hi => Submodule.span_le.mpr fun x hx => Submodule.subset_span ?_
    simp only [Finset.mem_coe, List.mem_toFinset] at hx ⊢
    fin_cases i
    · change (0 : Fin 4) ∈ S at hi
      change x ∈ gens 0 at hx
      simp only [vs, hi, decide_true, ↓reduceIte, List.mem_append]
      exact Or.inl (Or.inl (Or.inl hx))
    · change (1 : Fin 4) ∈ S at hi
      change x ∈ gens 1 at hx
      simp only [vs, hi, decide_true, ↓reduceIte, List.mem_append]
      exact Or.inl (Or.inl (Or.inr hx))
    · change (2 : Fin 4) ∈ S at hi
      change x ∈ gens 2 at hx
      simp only [vs, hi, decide_true, ↓reduceIte, List.mem_append]
      exact Or.inl (Or.inr hx)
    · change (3 : Fin 4) ∈ S at hi
      change x ∈ gens 3 at hx
      simp only [vs, hi, decide_true, ↓reduceIte, List.mem_append]
      exact Or.inr hx
  · refine Submodule.span_le.mpr fun x hx => ?_
    simp only [Finset.mem_coe, List.mem_toFinset, vs, List.mem_append] at hx
    rcases hx with ((h0 | h1) | h2) | h3
    · by_cases hm : (0 : Fin 4) ∈ S
      · simp only [hm, decide_true, ↓reduceIte] at h0
        exact le_biSup W hm (Submodule.subset_span (by simpa using h0))
      · simp [hm] at h0
    · by_cases hm : (1 : Fin 4) ∈ S
      · simp only [hm, decide_true, ↓reduceIte] at h1
        exact le_biSup W hm (Submodule.subset_span (by simpa using h1))
      · simp [hm] at h1
    · by_cases hm : (2 : Fin 4) ∈ S
      · simp only [hm, decide_true, ↓reduceIte] at h2
        exact le_biSup W hm (Submodule.subset_span (by simpa using h2))
      · simp [hm] at h2
    · by_cases hm : (3 : Fin 4) ∈ S
      · simp only [hm, decide_true, ↓reduceIte] at h3
        exact le_biSup W hm (Submodule.subset_span (by simpa using h3))
      · simp [hm] at h3

private lemma finrank_iSup_of_spanList {p m : ℕ} [Fact (Nat.Prime p)]
    (gens : Fin 4 → List (Fin m → ZMod p))
    (f : Bool → Bool → Bool → Bool → ℕ)
    (hcheck : ∀ b0 b1 b2 b3 : Bool,
      let vs := (if b0 then gens 0 else []) ++ (if b1 then gens 1 else []) ++
        (if b2 then gens 2 else []) ++ (if b3 then gens 3 else [])
      (spanList vs).length = p ^ f b0 b1 b2 b3) :
    let W : Fin 4 → Submodule (ZMod p) (Fin m → ZMod p) :=
      fun i => Submodule.span (ZMod p) ((gens i).toFinset : Set (Fin m → ZMod p))
    subspaceRankVec W = evalBool4 f := by
  classical
  intro W
  funext S
  let b0 := decide ((0 : Fin 4) ∈ S)
  let b1 := decide ((1 : Fin 4) ∈ S)
  let b2 := decide ((2 : Fin 4) ∈ S)
  let b3 := decide ((3 : Fin 4) ∈ S)
  let vs := (if b0 then gens 0 else []) ++ (if b1 then gens 1 else []) ++
    (if b2 then gens 2 else []) ++ (if b3 then gens 3 else [])
  have hU_eq : (⨆ i ∈ S, W i) = Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p)) :=
    iSup_span_eq_span_append gens S
  have hcard_eq : Fintype.card ↥(⨆ i ∈ S, W i) = (spanList vs).length := by
    rw [hU_eq, Fintype.card_subtype, ← List.toFinset_card_of_nodup (spanList_nodup vs)]
    congr 1
    ext x
    simp [mem_spanList_iff]
  have hpow : p ^ Module.finrank (ZMod p) ↥(⨆ i ∈ S, W i) = p ^ f b0 b1 b2 b3 := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := ↥(⨆ i ∈ S, W i))
    rw [ZMod.card, hcard_eq] at hc
    rw [← hc]
    exact hcheck b0 b1 b2 b3
  have hrk : Module.finrank (ZMod p) ↥(⨆ i ∈ S, W i) = f b0 b1 b2 b3 :=
    Nat.pow_right_injective (Nat.Prime.one_lt Fact.out) hpow
  unfold subspaceRankVec evalBool4
  rw [hrk]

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
  have hsum : ∀ T : Finset (Finset (Fin 4)),
      (fun S => ∑ A ∈ T, μ A * rayRank1 A S) ∈ SubspaceRankCone 4 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact IsSubspaceRankCone.zero
    | insert a s ha ih =>
        have heq : (fun S => ∑ A ∈ insert a s, μ A * rayRank1 A S) =
            μ a • rayRank1 a + fun S => ∑ A ∈ s, μ A * rayRank1 A S := by
          funext S
          simp [Finset.sum_insert ha]
        rw [heq]
        exact IsSubspaceRankCone.add (IsSubspaceRankCone.smul (hnn a) (rayRank1_mem a)) ih
  exact hsum Finset.univ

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

private lemma rayU34_mem : evalBool4 rayU34B ∈ SubspaceRankCone 4 := by
  let gens : Fin 4 → List (Fin 3 → ZMod 2) := fun i =>
    match i.val with
    | 0 => [![1, 0, 0]]
    | 1 => [![0, 1, 0]]
    | 2 => [![0, 0, 1]]
    | _ => [![1, 1, 1]]
  have heq := finrank_iSup_of_spanList gens rayU34B (by decide)
  rw [← heq]
  exact IsSubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 3, _, rfl⟩

private lemma rayU24_mem : evalBool4 rayU24B ∈ SubspaceRankCone 4 := by
  let gens : Fin 4 → List (Fin 2 → ZMod 3) := fun i =>
    match i.val with
    | 0 => [![1, 0]]
    | 1 => [![0, 1]]
    | 2 => [![1, 1]]
    | _ => [![1, 2]]
  have heq := @finrank_iSup_of_spanList 3 2 ⟨Nat.prime_three⟩ gens rayU24B (by decide)
  rw [← heq]
  exact IsSubspaceRankCone.of_subspace ⟨ZMod 3, inferInstance, inferInstance, 2, _, rfl⟩

private lemma rayU23_mem : evalBool4 rayU23B ∈ SubspaceRankCone 4 := by
  let gens : Fin 4 → List (Fin 2 → ZMod 2) := fun i =>
    match i.val with
    | 0 => []
    | 1 => [![1, 0]]
    | 2 => [![0, 1]]
    | _ => [![1, 1]]
  have heq := finrank_iSup_of_spanList gens rayU23B (by decide)
  rw [← heq]
  exact IsSubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 2, _, rfl⟩

private lemma rayU23Span_mem : evalBool4 rayU23SpanB ∈ SubspaceRankCone 4 := by
  let gens : Fin 4 → List (Fin 2 → ZMod 2) := fun i =>
    match i.val with
    | 0 => [![1, 0], ![0, 1]]
    | 1 => [![1, 0]]
    | 2 => [![0, 1]]
    | _ => [![1, 1]]
  have heq := finrank_iSup_of_spanList gens rayU23SpanB (by decide)
  rw [← heq]
  exact IsSubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 2, _, rfl⟩

private lemma rayPlane_mem : evalBool4 rayPlaneB ∈ SubspaceRankCone 4 := by
  let gens : Fin 4 → List (Fin 3 → ZMod 2) := fun i =>
    match i.val with
    | 0 => [![1, 1, 0], ![0, 1, 1]]
    | 1 => [![1, 0, 0]]
    | 2 => [![0, 1, 0]]
    | _ => [![0, 0, 1]]
  have heq := finrank_iSup_of_spanList gens rayPlaneB (by decide)
  rw [← heq]
  exact IsSubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 3, _, rfl⟩

private lemma rayDup_mem : evalBool4 rayDupB ∈ SubspaceRankCone 4 := by
  let gens : Fin 4 → List (Fin 2 → ZMod 2) := fun i =>
    match i.val with
    | 0 => [![1, 0]]
    | 1 => [![1, 0]]
    | 2 => [![0, 1]]
    | _ => [![1, 1]]
  have heq := finrank_iSup_of_spanList gens rayDupB (by decide)
  rw [← heq]
  exact IsSubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 2, _, rfl⟩

private lemma z2_finrank_span_eq_card {m k : ℕ} {b : Fin k → (Fin m → ZMod 2)}
    (hb : LinearIndependent (ZMod 2) b) {U : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (hsub : ∀ i, b i ∈ U) (hU : U ≤ Submodule.span (ZMod 2) (Set.range b)) :
    Module.finrank (ZMod 2) ↥U = k := by
  have hsp : Submodule.span (ZMod 2) (Set.range b) = U :=
    le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)) hU
  rw [← hsp, finrank_span_eq_card hb, Fintype.card_fin]

private lemma z2_li_of {m k : ℕ} (b : Fin k → (Fin m → ZMod 2))
    (h : ∀ g : Fin k → ZMod 2, (∀ j : Fin m, (∑ i : Fin k, g i • b i) j = 0) → ∀ i, g i = 0) :
    LinearIndependent (ZMod 2) b :=
  Fintype.linearIndependent_iff.mpr fun g hg => h g (fun j => congrFun hg j)

private lemma z2_rk1 {m : ℕ} {a : Fin m → ZMod 2} {U : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (ha : a ∈ U) (hU : U ≤ Submodule.span (ZMod 2) {a}) (j : Fin m) (hj : a j = 1) :
    Module.finrank (ZMod 2) ↥U = 1 :=
  z2_finrank_span_eq_card (b := ![a])
    (z2_li_of _ fun g h i => by
      have e := h j
      simp only [Fin.sum_univ_one, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_fin_one, hj, mul_one] at e
      fin_cases i
      exact e)
    (fun i => by
      fin_cases i
      exact ha)
    (hU.trans (Submodule.span_le.mpr fun _ hx => by
      rw [Set.mem_singleton_iff.mp hx]
      exact Submodule.subset_span ⟨0, rfl⟩))

private lemma z2_rk2 {m : ℕ} {a b : Fin m → ZMod 2} {U : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (ha : a ∈ U) (hb : b ∈ U) (hU : U ≤ Submodule.span (ZMod 2) (Set.range ![a, b]))
    (j0 j1 : Fin m)
    (h0 : a j0 = 1 := by rfl) (h1 : b j0 = 0 := by rfl) (h2 : b j1 = 1 := by rfl) :
    Module.finrank (ZMod 2) ↥U = 2 :=
  z2_finrank_span_eq_card
    (z2_li_of ![a, b] fun g h i => by
      have e0 := h j0
      have e1 := h j1
      simp only [Finset.sum_apply, Pi.smul_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, h2,
        smul_eq_mul, mul_one, mul_zero, add_zero] at e0 e1
      rw [e0, zero_mul, zero_add] at e1
      fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption) hU

private lemma z2_rk3 {m : ℕ} {a b c : Fin m → ZMod 2} {U : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hU : U ≤ Submodule.span (ZMod 2) (Set.range ![a, b, c]))
    (j0 j1 j2 : Fin m)
    (h0a : a j0 = 1 := by rfl) (h0b : b j0 = 0 := by rfl) (h0c : c j0 = 0 := by rfl)
    (h1b : b j1 = 1 := by rfl) (h1c : c j1 = 0 := by rfl) (h2c : c j2 = 1 := by rfl) :
    Module.finrank (ZMod 2) ↥U = 3 :=
  z2_finrank_span_eq_card
    (z2_li_of ![a, b, c] fun g h i => by
      have e0 := h j0
      have e1 := h j1
      have e2 := h j2
      simp only [Finset.sum_apply, Pi.smul_apply, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, h0a, h0b, h0c, h1b, h1c, h2c, smul_eq_mul, mul_one, mul_zero,
        add_zero] at e0 e1 e2
      rw [e0, zero_mul, zero_add] at e1 e2
      rw [e1, zero_mul, zero_add] at e2
      fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption) hU

private lemma z2_rk4 {m : ℕ} {a b c d : Fin m → ZMod 2} {U : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U)
    (hU : U ≤ Submodule.span (ZMod 2) (Set.range ![a, b, c, d]))
    (j0 j1 j2 j3 : Fin m)
    (h0a : a j0 = 1 := by rfl) (h0b : b j0 = 0 := by rfl)
    (h0c : c j0 = 0 := by rfl) (h0d : d j0 = 0 := by rfl)
    (h1b : b j1 = 1 := by rfl) (h1c : c j1 = 0 := by rfl) (h1d : d j1 = 0 := by rfl)
    (h2c : c j2 = 1 := by rfl) (h2d : d j2 = 0 := by rfl) (h3d : d j3 = 1 := by rfl) :
    Module.finrank (ZMod 2) ↥U = 4 :=
  z2_finrank_span_eq_card
    (z2_li_of ![a, b, c, d] fun g h i => by
      have e0 := h j0
      have e1 := h j1
      have e2 := h j2
      have e3 := h j3
      simp only [Finset.sum_apply, Pi.smul_apply, Fin.sum_univ_four, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.tail_cons, Matrix.head_cons, h0a, h0b, h0c, h0d, h1b, h1c, h1d, h2c, h2d, h3d,
        smul_eq_mul, mul_one, mul_zero, add_zero] at e0 e1 e2 e3
      rw [e0, zero_mul, zero_add] at e1 e2 e3
      rw [e1, zero_mul, zero_add] at e2 e3
      rw [e2, zero_mul, zero_add] at e3
      fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption) hU

private lemma z2_rk4_sup {m : ℕ} {a b c d : Fin m → ZMod 2}
    {U V : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (ha : a ∈ U ⊔ V) (hb : b ∈ U ⊔ V) (hc : c ∈ U ⊔ V) (hd : d ∈ U ⊔ V)
    (hU : U ≤ Submodule.span (ZMod 2) (Set.range ![a, b, c, d]))
    (hV : V ≤ Submodule.span (ZMod 2) (Set.range ![a, b, c, d]))
    (j0 j1 j2 j3 : Fin m)
    (h0a : a j0 = 1 := by rfl) (h0b : b j0 = 0 := by rfl)
    (h0c : c j0 = 0 := by rfl) (h0d : d j0 = 0 := by rfl)
    (h1b : b j1 = 1 := by rfl) (h1c : c j1 = 0 := by rfl) (h1d : d j1 = 0 := by rfl)
    (h2c : c j2 = 1 := by rfl) (h2d : d j2 = 0 := by rfl) (h3d : d j3 = 1 := by rfl) :
    Module.finrank (ZMod 2) ↥(U ⊔ V) = 4 :=
  z2_rk4 ha hb hc hd (sup_le hU hV) j0 j1 j2 j3 h0a h0b h0c h0d h1b h1c h1d h2c h2d h3d

private lemma z2_sp2 {V : Type*} [AddCommMonoid V] [Module (ZMod 2) V]
    {a b : V} {U : Submodule (ZMod 2) V}
    (ha : a ∈ U) (hb : b ∈ U) : Submodule.span (ZMod 2) {a, b} ≤ U :=
  Submodule.span_le.mpr fun _ hx => by
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ha
    · rw [Set.mem_singleton_iff.mp hx]
      exact hb

private lemma z2_sp1 {V : Type*} [AddCommMonoid V] [Module (ZMod 2) V]
    {a : V} {U : Submodule (ZMod 2) V}
    (ha : a ∈ U) : Submodule.span (ZMod 2) {a} ≤ U :=
  Submodule.span_le.mpr fun _ hx => by
    rw [Set.mem_singleton_iff.mp hx]
    exact ha

private lemma z2_rk_top {m : ℕ} {U V : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (hUV : U = ⊤) (hle : U ≤ V) : Module.finrank (ZMod 2) ↥V = m := by
  have htop : V = ⊤ := top_unique (hUV ▸ hle)
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

private lemma z2_iSup_eq_of_mem {m : ℕ} (W : Fin 4 → Submodule (ZMod 2) (Fin m → ZMod 2))
    (S : Finset (Fin 4)) :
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

private lemma finrank_iSup_of_table {m : ℕ} (W : Fin 4 → Submodule (ZMod 2) (Fin m → ZMod 2))
    (f : Bool → Bool → Bool → Bool → ℕ)
    (h0000 : f false false false false = 0)
    (h1000 : Module.finrank (ZMod 2) ↥(W 0) = f true false false false)
    (h0100 : Module.finrank (ZMod 2) ↥(W 1) = f false true false false)
    (h0010 : Module.finrank (ZMod 2) ↥(W 2) = f false false true false)
    (h0001 : Module.finrank (ZMod 2) ↥(W 3) = f false false false true)
    (h1100 : Module.finrank (ZMod 2) ↥(W 0 ⊔ W 1) = f true true false false)
    (h1010 : Module.finrank (ZMod 2) ↥(W 0 ⊔ W 2) = f true false true false)
    (h1001 : Module.finrank (ZMod 2) ↥(W 0 ⊔ W 3) = f true false false true)
    (h0110 : Module.finrank (ZMod 2) ↥(W 1 ⊔ W 2) = f false true true false)
    (h0101 : Module.finrank (ZMod 2) ↥(W 1 ⊔ W 3) = f false true false true)
    (h0011 : Module.finrank (ZMod 2) ↥(W 2 ⊔ W 3) = f false false true true)
    (h0111 : Module.finrank (ZMod 2) ↥(W 1 ⊔ W 2 ⊔ W 3) = f false true true true)
    (h1011 : Module.finrank (ZMod 2) ↥(W 0 ⊔ W 2 ⊔ W 3) = f true false true true)
    (h1101 : Module.finrank (ZMod 2) ↥(W 0 ⊔ W 1 ⊔ W 3) = f true true false true)
    (h1110 : Module.finrank (ZMod 2) ↥(W 0 ⊔ W 1 ⊔ W 2) = f true true true false)
    (h1111 : Module.finrank (ZMod 2) ↥(W 0 ⊔ W 1 ⊔ W 2 ⊔ W 3) = f true true true true) :
    subspaceRankVec W = evalBool4 f := by
  funext S
  unfold subspaceRankVec evalBool4
  congr 1
  have mk : ∀ {U V : Submodule (ZMod 2) (Fin m → ZMod 2)} {k : ℕ},
      U = V → Module.finrank (ZMod 2) ↥V = k → Module.finrank (ZMod 2) ↥U = k := by
    rintro U V k rfl h
    exact h
  have eqU : ∀ (T : Finset (Fin 4)) (V : Submodule (ZMod 2) (Fin m → ZMod 2)),
      ((if (0 : Fin 4) ∈ T then W 0 else ⊥) ⊔ (if (1 : Fin 4) ∈ T then W 1 else ⊥) ⊔
       (if (2 : Fin 4) ∈ T then W 2 else ⊥) ⊔ (if (3 : Fin 4) ∈ T then W 3 else ⊥)) = V →
      (⨆ i ∈ T, W i) = V := fun T V h => (z2_iSup_eq_of_mem W T).trans h
  rcases finset_fin4_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.notMem_empty, Finset.mem_singleton, Finset.mem_insert, Finset.mem_univ,
      Fin.reduceEq, or_false, or_true, decide_true, decide_false]
  · exact mk (V := ⊥) (eqU _ _ (by simp)) (by rw [finrank_bot, h0000])
  · exact mk (eqU _ _ (by simp)) h1000
  · exact mk (eqU _ _ (by simp)) h0100
  · exact mk (eqU _ _ (by simp)) h0010
  · exact mk (eqU _ _ (by simp)) h0001
  · exact mk (eqU _ _ (by simp)) h1100
  · exact mk (eqU _ _ (by simp)) h1010
  · exact mk (eqU _ _ (by simp)) h1001
  · exact mk (eqU _ _ (by simp)) h0110
  · exact mk (eqU _ _ (by simp)) h0101
  · exact mk (eqU _ _ (by simp)) h0011
  · exact mk (eqU _ _ (by simp [sup_assoc])) h0111
  · exact mk (eqU _ _ (by simp [sup_assoc])) h1011
  · exact mk (eqU _ _ (by simp [sup_assoc])) h1101
  · exact mk (eqU _ _ (by simp)) h1110
  · exact mk (eqU _ _ (by simp)) h1111

private def star4W : Fin 4 → Submodule (ZMod 2) (Fin 4 → ZMod 2)
  | ⟨0, _⟩ => Submodule.span (ZMod 2) {![1, 0, 1, 1]}
  | ⟨1, _⟩ => Submodule.span (ZMod 2) {![1, 0, 0, 0], ![0, 1, 0, 0]}
  | ⟨2, _⟩ => Submodule.span (ZMod 2) {![0, 0, 1, 0], ![0, 0, 0, 1]}
  | ⟨3, _⟩ => Submodule.span (ZMod 2) {![1, 0, 1, 0], ![0, 1, 0, 1]}

private lemma z2_add4_mem {m : ℕ} {a b c d : Fin m → ZMod 2}
    {U : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) (x y z w : ZMod 2) :
    x • a + y • b + z • c + w • d ∈ U :=
  Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ x ha) (Submodule.smul_mem _ y hb))
    (Submodule.smul_mem _ z hc)) (Submodule.smul_mem _ w hd)

private lemma z2_add5_mem {m : ℕ} {a b c d e : Fin m → ZMod 2}
    {U : Submodule (ZMod 2) (Fin m → ZMod 2)}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) (he : e ∈ U) (x y z w u : ZMod 2) :
    x • a + y • b + z • c + w • d + u • e ∈ U :=
  Submodule.add_mem _ (z2_add4_mem ha hb hc hd x y z w) (Submodule.smul_mem _ u he)

private lemma star4W_tops :
    star4W 1 ⊔ star4W 2 = ⊤ ∧ star4W 1 ⊔ star4W 3 = ⊤ ∧ star4W 2 ⊔ star4W 3 = ⊤ := by
  have hv1a : (![1, 0, 0, 0] : Fin 4 → ZMod 2) ∈ star4W 1 := Submodule.subset_span (by simp)
  have hv1b : (![0, 1, 0, 0] : Fin 4 → ZMod 2) ∈ star4W 1 := Submodule.subset_span (by simp)
  have hv2a : (![0, 0, 1, 0] : Fin 4 → ZMod 2) ∈ star4W 2 := Submodule.subset_span (by simp)
  have hv2b : (![0, 0, 0, 1] : Fin 4 → ZMod 2) ∈ star4W 2 := Submodule.subset_span (by simp)
  have hv3a : (![1, 0, 1, 0] : Fin 4 → ZMod 2) ∈ star4W 3 := Submodule.subset_span (by simp)
  have hv3b : (![0, 1, 0, 1] : Fin 4 → ZMod 2) ∈ star4W 3 := Submodule.subset_span (by simp)
  refine ⟨top_unique fun v _ => ?_, top_unique fun v _ => ?_, top_unique fun v _ => ?_⟩
  · rw [show v = v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] +
        v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1] by ext j; fin_cases j <;> simp]
    exact z2_add4_mem (Submodule.mem_sup_left hv1a) (Submodule.mem_sup_left hv1b)
      (Submodule.mem_sup_right hv2a) (Submodule.mem_sup_right hv2b) _ _ _ _
  · rw [show v = (v 0 + v 2) • ![1, 0, 0, 0] + (v 1 + v 3) • ![0, 1, 0, 0] +
        v 2 • ![1, 0, 1, 0] + v 3 • ![0, 1, 0, 1] by
      ext j; fin_cases j <;> simp [add_assoc, CharTwo.add_self_eq_zero]]
    exact z2_add4_mem (Submodule.mem_sup_left hv1a) (Submodule.mem_sup_left hv1b)
      (Submodule.mem_sup_right hv3a) (Submodule.mem_sup_right hv3b) _ _ _ _
  · rw [show v = (v 2 + v 0) • ![0, 0, 1, 0] + (v 3 + v 1) • ![0, 0, 0, 1] +
        v 0 • ![1, 0, 1, 0] + v 1 • ![0, 1, 0, 1] by
      ext j; fin_cases j <;> simp [add_assoc, CharTwo.add_self_eq_zero]]
    exact z2_add4_mem (Submodule.mem_sup_left hv2a) (Submodule.mem_sup_left hv2b)
      (Submodule.mem_sup_right hv3a) (Submodule.mem_sup_right hv3b) _ _ _ _

private lemma rayStar4_mem : evalBool4 rayStar4B ∈ SubspaceRankCone 4 := by
  have hv0 : (![1, 0, 1, 1] : Fin 4 → ZMod 2) ∈ star4W 0 := Submodule.subset_span rfl
  have hv1a : (![1, 0, 0, 0] : Fin 4 → ZMod 2) ∈ star4W 1 := Submodule.subset_span (by simp)
  have hv1b : (![0, 1, 0, 0] : Fin 4 → ZMod 2) ∈ star4W 1 := Submodule.subset_span (by simp)
  have hv2a : (![0, 0, 1, 0] : Fin 4 → ZMod 2) ∈ star4W 2 := Submodule.subset_span (by simp)
  have hv2b : (![0, 0, 0, 1] : Fin 4 → ZMod 2) ∈ star4W 2 := Submodule.subset_span (by simp)
  have hv3a : (![1, 0, 1, 0] : Fin 4 → ZMod 2) ∈ star4W 3 := Submodule.subset_span (by simp)
  have hv3b : (![0, 1, 0, 1] : Fin 4 → ZMod 2) ∈ star4W 3 := Submodule.subset_span (by simp)
  obtain ⟨htop12, htop13, htop23⟩ := star4W_tops
  let sp : ∀ {n} {f : Fin n → Fin 4 → ZMod 2} (i : Fin n),
      f i ∈ Submodule.span (ZMod 2) (Set.range f) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have heq := finrank_iSup_of_table star4W rayStar4B rfl
    (z2_rk1 hv0 le_rfl 0 rfl)
    (z2_rk2 hv1a hv1b (z2_sp2 (sp 0) (sp 1)) 0 1)
    (z2_rk2 hv2a hv2b (z2_sp2 (sp 0) (sp 1)) 2 3)
    (z2_rk2 hv3a hv3b (z2_sp2 (sp 0) (sp 1)) 0 1)
    (z2_rk3 (Submodule.mem_sup_left hv0) (Submodule.mem_sup_right hv1a)
      (Submodule.mem_sup_right hv1b) (sup_le (z2_sp1 (sp 0)) (z2_sp2 (sp 1) (sp 2))) 2 0 1)
    (z2_rk3 (Submodule.mem_sup_left hv0) (Submodule.mem_sup_right hv2a)
      (Submodule.mem_sup_right hv2b) (sup_le (z2_sp1 (sp 0)) (z2_sp2 (sp 1) (sp 2))) 0 2 3)
    (z2_rk3 (Submodule.mem_sup_right hv3b) (Submodule.mem_sup_left hv0)
      (Submodule.mem_sup_right hv3a) (sup_le (z2_sp1 (sp 1)) (z2_sp2 (sp 2) (sp 0))) 1 3 0)
    (z2_rk_top htop12 le_rfl) (z2_rk_top htop13 le_rfl) (z2_rk_top htop23 le_rfl)
    (z2_rk_top htop12 (sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_left le_sup_right)))
    (z2_rk_top htop23 (sup_le (le_sup_of_le_left le_sup_right) le_sup_right))
    (z2_rk_top htop13 (sup_le (le_sup_of_le_left le_sup_right) le_sup_right))
    (z2_rk_top htop12 (sup_le (le_sup_of_le_left le_sup_right) le_sup_right))
    (z2_rk_top htop12 (sup_le (le_sup_of_le_left (le_sup_of_le_left le_sup_right))
      (le_sup_of_le_left le_sup_right)))
  rw [← heq]
  exact IsSubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 4, star4W, rfl⟩

private def quad5W : Fin 4 → Submodule (ZMod 2) (Fin 5 → ZMod 2)
  | ⟨0, _⟩ => Submodule.span (ZMod 2) {![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0]}
  | ⟨1, _⟩ => Submodule.span (ZMod 2) {![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]}
  | ⟨2, _⟩ => Submodule.span (ZMod 2) {![0, 0, 0, 0, 1], ![1, 0, 1, 0, 0]}
  | ⟨3, _⟩ => Submodule.span (ZMod 2) {![0, 1, 1, 0, 0], ![0, 0, 0, 1, 1]}

private lemma quad5W_tops :
    quad5W 0 ⊔ quad5W 1 ⊔ quad5W 2 = ⊤ ∧ quad5W 0 ⊔ quad5W 1 ⊔ quad5W 3 = ⊤ ∧
    quad5W 0 ⊔ quad5W 2 ⊔ quad5W 3 = ⊤ ∧ quad5W 1 ⊔ quad5W 2 ⊔ quad5W 3 = ⊤ := by
  have hv0a : (![1, 0, 0, 0, 0] : Fin 5 → ZMod 2) ∈ quad5W 0 := Submodule.subset_span (by simp)
  have hv0b : (![0, 1, 0, 0, 0] : Fin 5 → ZMod 2) ∈ quad5W 0 := Submodule.subset_span (by simp)
  have hv1a : (![0, 0, 1, 0, 0] : Fin 5 → ZMod 2) ∈ quad5W 1 := Submodule.subset_span (by simp)
  have hv1b : (![0, 0, 0, 1, 0] : Fin 5 → ZMod 2) ∈ quad5W 1 := Submodule.subset_span (by simp)
  have hv2a : (![0, 0, 0, 0, 1] : Fin 5 → ZMod 2) ∈ quad5W 2 := Submodule.subset_span (by simp)
  have hv2b : (![1, 0, 1, 0, 0] : Fin 5 → ZMod 2) ∈ quad5W 2 := Submodule.subset_span (by simp)
  have hv3a : (![0, 1, 1, 0, 0] : Fin 5 → ZMod 2) ∈ quad5W 3 := Submodule.subset_span (by simp)
  have hv3b : (![0, 0, 0, 1, 1] : Fin 5 → ZMod 2) ∈ quad5W 3 := Submodule.subset_span (by simp)
  refine ⟨top_unique fun v _ => ?_, top_unique fun v _ => ?_,
    top_unique fun v _ => ?_, top_unique fun v _ => ?_⟩
  · rw [show v = v 0 • ![1, 0, 0, 0, 0] + v 1 • ![0, 1, 0, 0, 0] + v 2 • ![0, 0, 1, 0, 0] +
        v 3 • ![0, 0, 0, 1, 0] + v 4 • ![0, 0, 0, 0, 1] by ext j; fin_cases j <;> simp]
    exact z2_add5_mem (Submodule.mem_sup_left (Submodule.mem_sup_left hv0a))
      (Submodule.mem_sup_left (Submodule.mem_sup_left hv0b))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hv1a))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hv1b))
      (Submodule.mem_sup_right hv2a) _ _ _ _ _
  · rw [show v = v 0 • ![1, 0, 0, 0, 0] + v 1 • ![0, 1, 0, 0, 0] + v 2 • ![0, 0, 1, 0, 0] +
        (v 3 + v 4) • ![0, 0, 0, 1, 0] + v 4 • ![0, 0, 0, 1, 1] by
      ext j; fin_cases j <;> simp [add_assoc, CharTwo.add_self_eq_zero]]
    exact z2_add5_mem (Submodule.mem_sup_left (Submodule.mem_sup_left hv0a))
      (Submodule.mem_sup_left (Submodule.mem_sup_left hv0b))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hv1a))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hv1b))
      (Submodule.mem_sup_right hv3b) _ _ _ _ _
  · rw [show v = (v 0 + v 2) • ![1, 0, 0, 0, 0] + v 1 • ![0, 1, 0, 0, 0] +
        (v 4 + v 3) • ![0, 0, 0, 0, 1] + v 2 • ![1, 0, 1, 0, 0] + v 3 • ![0, 0, 0, 1, 1] by
      ext j; fin_cases j <;> simp [add_assoc, CharTwo.add_self_eq_zero]]
    exact z2_add5_mem (Submodule.mem_sup_left (Submodule.mem_sup_left hv0a))
      (Submodule.mem_sup_left (Submodule.mem_sup_left hv0b))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hv2a))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hv2b))
      (Submodule.mem_sup_right hv3b) _ _ _ _ _
  · rw [show v = (v 2 + v 1 + v 0) • ![0, 0, 1, 0, 0] + v 3 • ![0, 0, 0, 1, 0] +
        v 4 • ![0, 0, 0, 0, 1] + v 0 • ![1, 0, 1, 0, 0] + v 1 • ![0, 1, 1, 0, 0] by
      ext j; fin_cases j <;> simp [add_assoc, CharTwo.add_self_eq_zero]]
    exact z2_add5_mem (Submodule.mem_sup_left (Submodule.mem_sup_left hv1a))
      (Submodule.mem_sup_left (Submodule.mem_sup_left hv1b))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hv2a))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hv2b))
      (Submodule.mem_sup_right hv3a) _ _ _ _ _

private lemma rayQuad5_mem : evalBool4 rayQuad5B ∈ SubspaceRankCone 4 := by
  have hv0a : (![1, 0, 0, 0, 0] : Fin 5 → ZMod 2) ∈ quad5W 0 := Submodule.subset_span (by simp)
  have hv0b : (![0, 1, 0, 0, 0] : Fin 5 → ZMod 2) ∈ quad5W 0 := Submodule.subset_span (by simp)
  have hv1a : (![0, 0, 1, 0, 0] : Fin 5 → ZMod 2) ∈ quad5W 1 := Submodule.subset_span (by simp)
  have hv1b : (![0, 0, 0, 1, 0] : Fin 5 → ZMod 2) ∈ quad5W 1 := Submodule.subset_span (by simp)
  have hv2a : (![0, 0, 0, 0, 1] : Fin 5 → ZMod 2) ∈ quad5W 2 := Submodule.subset_span (by simp)
  have hv2b : (![1, 0, 1, 0, 0] : Fin 5 → ZMod 2) ∈ quad5W 2 := Submodule.subset_span (by simp)
  have hv3a : (![0, 1, 1, 0, 0] : Fin 5 → ZMod 2) ∈ quad5W 3 := Submodule.subset_span (by simp)
  have hv3b : (![0, 0, 0, 1, 1] : Fin 5 → ZMod 2) ∈ quad5W 3 := Submodule.subset_span (by simp)
  obtain ⟨htop012, htop013, htop023, htop123⟩ := quad5W_tops
  let sp : ∀ {n} {f : Fin n → Fin 5 → ZMod 2} (i : Fin n),
      f i ∈ Submodule.span (ZMod 2) (Set.range f) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have heq := finrank_iSup_of_table quad5W rayQuad5B rfl
    (z2_rk2 hv0a hv0b (z2_sp2 (sp 0) (sp 1)) 0 1)
    (z2_rk2 hv1a hv1b (z2_sp2 (sp 0) (sp 1)) 2 3)
    (z2_rk2 hv2a hv2b (z2_sp2 (sp 0) (sp 1)) 4 0)
    (z2_rk2 hv3a hv3b (z2_sp2 (sp 0) (sp 1)) 1 3)
    (z2_rk4_sup (Submodule.mem_sup_left hv0a) (Submodule.mem_sup_left hv0b)
      (Submodule.mem_sup_right hv1a) (Submodule.mem_sup_right hv1b)
      (z2_sp2 (sp 0) (sp 1)) (z2_sp2 (sp 2) (sp 3)) 0 1 2 3)
    (z2_rk4_sup (Submodule.mem_sup_left hv0b) (Submodule.mem_sup_right hv2a)
      (Submodule.mem_sup_right hv2b) (Submodule.mem_sup_left hv0a)
      (z2_sp2 (sp 3) (sp 0)) (z2_sp2 (sp 1) (sp 2)) 1 4 2 0)
    (z2_rk4_sup (Submodule.mem_sup_left hv0a) (Submodule.mem_sup_right hv3b)
      (Submodule.mem_sup_right hv3a) (Submodule.mem_sup_left hv0b)
      (z2_sp2 (sp 0) (sp 3)) (z2_sp2 (sp 2) (sp 1)) 0 3 2 1)
    (z2_rk4_sup (Submodule.mem_sup_left hv1b) (Submodule.mem_sup_right hv2a)
      (Submodule.mem_sup_right hv2b) (Submodule.mem_sup_left hv1a)
      (z2_sp2 (sp 3) (sp 0)) (z2_sp2 (sp 1) (sp 2)) 3 4 0 2)
    (z2_rk4_sup (Submodule.mem_sup_right hv3a) (Submodule.mem_sup_left hv1a)
      (Submodule.mem_sup_right hv3b) (Submodule.mem_sup_left hv1b)
      (z2_sp2 (sp 1) (sp 3)) (z2_sp2 (sp 0) (sp 2)) 1 2 4 3)
    (z2_rk4_sup (Submodule.mem_sup_left hv2b) (Submodule.mem_sup_right hv3a)
      (Submodule.mem_sup_right hv3b) (Submodule.mem_sup_left hv2a)
      (z2_sp2 (sp 3) (sp 0)) (z2_sp2 (sp 1) (sp 2)) 0 1 3 4)
    (z2_rk_top htop123 le_rfl) (z2_rk_top htop023 le_rfl)
    (z2_rk_top htop013 le_rfl) (z2_rk_top htop012 le_rfl) (z2_rk_top htop012 le_sup_left)
  rw [← heq]
  exact IsSubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 5, quad5W, rfl⟩

end ExtremeRays

/-! ### Section 2: Four-Variable $I$-Measure Coordinates and the 25 Extreme Rays -/

section IMeasure4

private def iAtom (h : Finset (Fin 4) → ℝ) (A : Finset (Fin 4)) : ℝ :=
  if A = ∅ then 0
  else ∑ T ∈ A.powerset, (-1 : ℝ) ^ (A.card - T.card) * (h Finset.univ - h (Finset.univ \ T))

private lemma powerset_sum_neg_one_pow {α : Type*} {W : Finset α}
    (hW : W.Nonempty) : ∑ D ∈ W.powerset, (-1 : ℝ) ^ D.card = 0 := by
  classical
  obtain ⟨a, ha⟩ := hW
  let W' := W.erase a
  have haW' : a ∉ W' := Finset.notMem_erase a W
  have hWeq : insert a W' = W := Finset.insert_erase ha
  rw [← hWeq, Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun D hD => ?_
      have haD : a ∉ D := fun h => haW' (Finset.mem_powerset.mp hD h)
      rw [Finset.card_insert_of_notMem haD, pow_succ]
      ring
    · intro D₁ hD₁ D₂ hD₂ heq
      have ha₁ : a ∉ D₁ := fun h => haW' (Finset.mem_powerset.mp hD₁ h)
      have ha₂ : a ∉ D₂ := fun h => haW' (Finset.mem_powerset.mp hD₂ h)
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using congrArg (·.erase a) heq
  · rw [Finset.disjoint_left]
    intro D hD1 hD2
    rcases Finset.mem_image.mp hD2 with ⟨E, _, rfl⟩
    exact haW' (Finset.mem_powerset.mp hD1 (Finset.mem_insert_self a E))

private lemma powerset_filter_sum_neg_one_pow {α : Type*} [DecidableEq α]
    {U T : Finset α} (hTU : T ⊆ U) :
    (∑ A ∈ U.powerset.filter (fun A => T ⊆ A), (-1 : ℝ) ^ (A.card - T.card)) =
      if T = U then 1 else 0 := by
  have hbij : ∑ A ∈ U.powerset.filter (fun A => T ⊆ A), (-1 : ℝ) ^ (A.card - T.card) =
      ∑ D ∈ (U \ T).powerset, (-1 : ℝ) ^ D.card := by
    refine Finset.sum_bij (fun A _ => A \ T) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hA.1 (Finset.Subset.refl T))
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [Finset.mem_filter, Finset.mem_powerset] at hA₁ hA₂
      rw [← Finset.union_sdiff_of_subset hA₁.2, ← Finset.union_sdiff_of_subset hA₂.2, heq]
    · intro D hD
      have hDsub : D ⊆ U \ T := Finset.mem_powerset.mp hD
      refine ⟨T ∪ D, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset hTsub (hDsub.trans Finset.sdiff_subset),
          Finset.subset_union_left⟩
      · have hdisj : Disjoint T D :=
          Finset.disjoint_right.mpr fun x hxD => (Finset.mem_sdiff.mp (hDsub hxD)).2
        exact Finset.union_sdiff_cancel_left hdisj
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA.2]
  rw [hbij]
  by_cases hTUeq : T = U
  · subst hTUeq
    simp
  · simp only [hTUeq, ↓reduceIte]
    exact powerset_sum_neg_one_pow
      (Finset.sdiff_nonempty.mpr fun h => hTUeq (Finset.Subset.antisymm hTU h))
  where
    hTsub : T ⊆ U := hTU

private lemma mobius_sum_powerset {α : Type*} [DecidableEq α] (g : Finset α → ℝ)
    (hg0 : g ∅ = 0) (U : Finset α) :
    ∑ A ∈ U.powerset,
        (if A = ∅ then 0 else ∑ T ∈ A.powerset, (-1 : ℝ) ^ (A.card - T.card) * g T) = g U := by
  have hdrop :
      (∑ A ∈ U.powerset, if A = ∅ then 0 else
          ∑ T ∈ A.powerset, (-1 : ℝ) ^ (A.card - T.card) * g T) =
        ∑ A ∈ U.powerset, ∑ T ∈ A.powerset, (-1 : ℝ) ^ (A.card - T.card) * g T := by
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hA : A = ∅
    · subst hA
      simp [hg0]
    · simp [hA]
  rw [hdrop]
  have hswap : (∑ A ∈ U.powerset, ∑ T ∈ A.powerset, (-1 : ℝ) ^ (A.card - T.card) * g T) =
      ∑ T ∈ U.powerset,
        g T * ∑ A ∈ U.powerset.filter (fun A => T ⊆ A), (-1 : ℝ) ^ (A.card - T.card) := by
    trans ∑ A ∈ U.powerset, ∑ T ∈ U.powerset,
        if T ⊆ A then (-1 : ℝ) ^ (A.card - T.card) * g T else 0
    · refine Finset.sum_congr rfl fun A hA => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hTA => ⟨hTA.trans (Finset.mem_powerset.mp hA), hTA⟩, fun h => h.2⟩
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hswap]
  rw [Finset.sum_congr rfl fun T hT => by
    rw [powerset_filter_sum_neg_one_pow (Finset.mem_powerset.mp hT)]]
  simp

private lemma muToVec_iAtom (h : Finset (Fin 4) → ℝ) (h0 : h ∅ = 0) :
    muToVec (iAtom h) = h := by
  funext S
  let g : Finset (Fin 4) → ℝ := fun T => h Finset.univ - h (Finset.univ \ T)
  have hg0 : g ∅ = 0 := by simp [g]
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
    mobius_sum_powerset g hg0 Finset.univ
  have hrest : ∑ A ∈ (Finset.univ \ S).powerset, iAtom h A = g (Finset.univ \ S) :=
    mobius_sum_powerset g hg0 (Finset.univ \ S)
  rw [hfull, hrest] at hsplit
  have hss : Finset.univ \ (Finset.univ \ S) = S := by
    ext x
    simp
  have huf : Finset.univ \ (Finset.univ : Finset (Fin 4)) = ∅ := by simp
  simp only [g, hss, huf, h0, sub_zero] at hsplit
  unfold muToVec
  linarith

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
  · simp [IMeas4.toAtom, fin4Mask, iAtom]
  all_goals simp [IMeas4.toAtom, IMeas4.ofVec, fin4Mask]

private lemma IMeas4.toVec_sub (a b : IMeas4) :
    (⟨a.s0 - b.s0, a.s1 - b.s1, a.s2 - b.s2, a.s3 - b.s3,
      a.p01 - b.p01, a.p02 - b.p02, a.p03 - b.p03, a.p12 - b.p12, a.p13 - b.p13, a.p23 - b.p23,
      a.t0 - b.t0, a.t1 - b.t1, a.t2 - b.t2, a.t3 - b.t3, a.q - b.q⟩ : IMeas4).toVec =
    fun S => a.toVec S - b.toVec S := by
  funext S
  unfold IMeas4.toVec muToVec
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  unfold IMeas4.toAtom
  split <;> simp only [sub_zero]

private lemma IMeas4.toVec_add_of_sub {a b : IMeas4} (hb : b.toVec ∈ SubspaceRankCone 4)
    (hrem :
      (⟨a.s0 - b.s0, a.s1 - b.s1, a.s2 - b.s2, a.s3 - b.s3,
        a.p01 - b.p01, a.p02 - b.p02, a.p03 - b.p03, a.p12 - b.p12, a.p13 - b.p13, a.p23 - b.p23,
        a.t0 - b.t0, a.t1 - b.t1, a.t2 - b.t2, a.t3 - b.t3, a.q - b.q⟩ : IMeas4).toVec ∈
        SubspaceRankCone 4) :
    a.toVec ∈ SubspaceRankCone 4 := by
  have heq : a.toVec = b.toVec + (fun S => a.toVec S - b.toVec S) := by
    funext S
    simp
  rw [heq]
  rw [IMeas4.toVec_sub] at hrem
  exact IsSubspaceRankCone.add hb hrem

private lemma IMeas4.toVec_smul (c : ℝ) (a : IMeas4) :
    (⟨c * a.s0, c * a.s1, c * a.s2, c * a.s3,
      c * a.p01, c * a.p02, c * a.p03, c * a.p12, c * a.p13, c * a.p23,
      c * a.t0, c * a.t1, c * a.t2, c * a.t3, c * a.q⟩ : IMeas4).toVec =
    c • a.toVec := by
  funext S
  unfold IMeas4.toVec muToVec
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  unfold IMeas4.toAtom
  split <;> simp only [mul_zero]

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
private def iuU23_2 : IMeas4Int := ⟨0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0⟩
private def iuU23_3 : IMeas4Int := ⟨0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, -1, 0⟩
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

private structure ImRaysMem : Prop where
  u34 : iuU34.toR.toVec ∈ SubspaceRankCone 4
  u24 : iuU24.toR.toVec ∈ SubspaceRankCone 4
  quad5 : iuQuad5.toR.toVec ∈ SubspaceRankCone 4
  u23_0 : iuU23_0.toR.toVec ∈ SubspaceRankCone 4
  u23_1 : iuU23_1.toR.toVec ∈ SubspaceRankCone 4
  u23_2 : iuU23_2.toR.toVec ∈ SubspaceRankCone 4
  u23_3 : iuU23_3.toR.toVec ∈ SubspaceRankCone 4
  star0 : iuStar_0.toR.toVec ∈ SubspaceRankCone 4
  star1 : iuStar_1.toR.toVec ∈ SubspaceRankCone 4
  star2 : iuStar_2.toR.toVec ∈ SubspaceRankCone 4
  star3 : iuStar_3.toR.toVec ∈ SubspaceRankCone 4
  plane0 : iuPlane_0.toR.toVec ∈ SubspaceRankCone 4
  plane1 : iuPlane_1.toR.toVec ∈ SubspaceRankCone 4
  plane2 : iuPlane_2.toR.toVec ∈ SubspaceRankCone 4
  plane3 : iuPlane_3.toR.toVec ∈ SubspaceRankCone 4
  span0 : iuSpan_0.toR.toVec ∈ SubspaceRankCone 4
  span1 : iuSpan_1.toR.toVec ∈ SubspaceRankCone 4
  span2 : iuSpan_2.toR.toVec ∈ SubspaceRankCone 4
  span3 : iuSpan_3.toR.toVec ∈ SubspaceRankCone 4
  dup01 : iuDup_01.toR.toVec ∈ SubspaceRankCone 4
  dup02 : iuDup_02.toR.toVec ∈ SubspaceRankCone 4
  dup03 : iuDup_03.toR.toVec ∈ SubspaceRankCone 4
  dup12 : iuDup_12.toR.toVec ∈ SubspaceRankCone 4
  dup13 : iuDup_13.toR.toVec ∈ SubspaceRankCone 4
  dup23 : iuDup_23.toR.toVec ∈ SubspaceRankCone 4

private lemma imRays_mem : ImRaysMem where
  u34 := rayIMeas_mem_bool iuU34 rayU34B rayU34_mem
  u24 := rayIMeas_mem_bool iuU24 rayU24B rayU24_mem
  quad5 := rayIMeas_mem_bool iuQuad5 rayQuad5B rayQuad5_mem
  u23_0 := rayIMeas_mem_bool iuU23_0 rayU23B rayU23_mem
  u23_1 := rayIMeas_perm_bool iuU23_1 (Equiv.swap 0 1) 1 0 2 3 rayU23B rayU23_mem
  u23_2 := rayIMeas_perm_bool iuU23_2 (Equiv.swap 0 2) 2 1 0 3 rayU23B rayU23_mem
  u23_3 := rayIMeas_perm_bool iuU23_3 (Equiv.swap 0 3) 3 1 2 0 rayU23B rayU23_mem
  star0 := rayIMeas_mem_bool iuStar_0 rayStar4B rayStar4_mem
  star1 := rayIMeas_perm_bool iuStar_1 (Equiv.swap 0 1) 1 0 2 3 rayStar4B rayStar4_mem
  star2 := rayIMeas_perm_bool iuStar_2 (Equiv.swap 0 2) 2 1 0 3 rayStar4B rayStar4_mem
  star3 := rayIMeas_perm_bool iuStar_3 (Equiv.swap 0 3) 3 1 2 0 rayStar4B rayStar4_mem
  plane0 := rayIMeas_mem_bool iuPlane_0 rayPlaneB rayPlane_mem
  plane1 := rayIMeas_perm_bool iuPlane_1 (Equiv.swap 0 1) 1 0 2 3 rayPlaneB rayPlane_mem
  plane2 := rayIMeas_perm_bool iuPlane_2 (Equiv.swap 0 2) 2 1 0 3 rayPlaneB rayPlane_mem
  plane3 := rayIMeas_perm_bool iuPlane_3 (Equiv.swap 0 3) 3 1 2 0 rayPlaneB rayPlane_mem
  span0 := rayIMeas_mem_bool iuSpan_0 rayU23SpanB rayU23Span_mem
  span1 := rayIMeas_perm_bool iuSpan_1 (Equiv.swap 0 1) 1 0 2 3 rayU23SpanB rayU23Span_mem
  span2 := rayIMeas_perm_bool iuSpan_2 (Equiv.swap 0 2) 2 1 0 3 rayU23SpanB rayU23Span_mem
  span3 := rayIMeas_perm_bool iuSpan_3 (Equiv.swap 0 3) 3 1 2 0 rayU23SpanB rayU23Span_mem
  dup01 := rayIMeas_mem_bool iuDup_01 rayDupB rayDup_mem
  dup02 := rayIMeas_perm_bool iuDup_02 (Equiv.swap 1 2) 0 2 1 3 rayDupB rayDup_mem
  dup03 := rayIMeas_perm_bool iuDup_03 (Equiv.swap 1 3) 0 3 2 1 rayDupB rayDup_mem
  dup12 := rayIMeas_perm_bool iuDup_12 (Equiv.swap 0 2) 2 1 0 3 rayDupB rayDup_mem
  dup13 := rayIMeas_perm_bool iuDup_13 (Equiv.swap 0 3) 3 1 2 0 rayDupB rayDup_mem
  dup23 :=
    rayIMeas_perm_bool iuDup_23 ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) 2 3 0 1 rayDupB rayDup_mem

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

private lemma peelStep_mem {m r : IMeas4} {c : ℝ} (hc : 0 ≤ c) (hr : r.toVec ∈ SubspaceRankCone 4)
    (hrem : (peelStep m r c).toVec ∈ SubspaceRankCone 4) : m.toVec ∈ SubspaceRankCone 4 := by
  have hcr :
      (⟨c * r.s0, c * r.s1, c * r.s2, c * r.s3, c * r.p01, c * r.p02, c * r.p03, c * r.p12,
        c * r.p13, c * r.p23, c * r.t0, c * r.t1, c * r.t2, c * r.t3, c * r.q⟩ : IMeas4).toVec ∈
        SubspaceRankCone 4 := by
    rw [IMeas4.toVec_smul]
    exact IsSubspaceRankCone.smul hc hr
  exact IMeas4.toVec_add_of_sub hcr hrem

end IMeasure4

/-! ### Section 3: Stage 2 Greedy Peeling (`t₀, t₁, t₂, t₃ ≥ 0`, `q ≤ 0`) -/

section Stage2

private structure Stage2Valid (m : IMeas4) : Prop where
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
  t0 : 0 ≤ m.t0
  t1 : 0 ≤ m.t1
  t2 : 0 ≤ m.t2
  t3 : 0 ≤ m.t3
  q : m.q ≤ 0
  i01 : 0 ≤ m.p01 + m.t2 + m.t3 + m.q
  i02 : 0 ≤ m.p02 + m.t1 + m.t3 + m.q
  i03 : 0 ≤ m.p03 + m.t1 + m.t2 + m.q
  i12 : 0 ≤ m.p12 + m.t0 + m.t3 + m.q
  i13 : 0 ≤ m.p13 + m.t0 + m.t2 + m.q
  i23 : 0 ≤ m.p23 + m.t0 + m.t1 + m.q

private structure Stage2ZeroBounds (m : IMeas4) : Prop where
  u24 : min (-m.q / 2) (min (min m.t0 m.t1) (min m.t2 m.t3)) = 0
  s0 : min (-m.q / 2) (min (min m.t1 (min m.t2 m.t3)) (min m.p12 (min m.p13 m.p23))) = 0
  s1 : min (-m.q / 2) (min (min m.t0 (min m.t2 m.t3)) (min m.p02 (min m.p03 m.p23))) = 0
  s2 : min (-m.q / 2) (min (min m.t0 (min m.t1 m.t3)) (min m.p01 (min m.p03 m.p13))) = 0
  s3 : min (-m.q / 2) (min (min m.t0 (min m.t1 m.t2)) (min m.p01 (min m.p02 m.p12))) = 0
  p0 : min (-m.q) (min m.t0 (min m.p01 (min m.p02 m.p03))) = 0
  p1 : min (-m.q) (min m.t1 (min m.p01 (min m.p12 m.p13))) = 0
  p2 : min (-m.q) (min m.t2 (min m.p02 (min m.p12 m.p23))) = 0
  p3 : min (-m.q) (min m.t3 (min m.p03 (min m.p13 m.p23))) = 0
  q5 : min (-m.q) (min (min m.p01 (min m.p02 m.p03)) (min m.p12 (min m.p13 m.p23))) = 0
  d01 : min (-m.q) (min m.p23 (min m.t2 (min m.t3 (m.p01 + m.t2 + m.t3 + m.q)))) = 0
  d02 : min (-m.q) (min m.p13 (min m.t1 (min m.t3 (m.p02 + m.t1 + m.t3 + m.q)))) = 0
  d03 : min (-m.q) (min m.p12 (min m.t1 (min m.t2 (m.p03 + m.t1 + m.t2 + m.q)))) = 0
  d12 : min (-m.q) (min m.p03 (min m.t0 (min m.t3 (m.p12 + m.t0 + m.t3 + m.q)))) = 0
  d13 : min (-m.q) (min m.p02 (min m.t0 (min m.t2 (m.p13 + m.t0 + m.t2 + m.q)))) = 0
  d23 : min (-m.q) (min m.p01 (min m.t0 (min m.t1 (m.p23 + m.t0 + m.t1 + m.q)))) = 0
  sp0 : min (-m.q) (min (min m.t1 (min m.t2 m.t3))
    (min (m.p01 + m.t2 + m.t3 + m.q) (min (m.p02 + m.t1 + m.t3 + m.q)
      (m.p03 + m.t1 + m.t2 + m.q)))) = 0
  sp1 : min (-m.q) (min (min m.t0 (min m.t2 m.t3))
    (min (m.p01 + m.t2 + m.t3 + m.q) (min (m.p12 + m.t0 + m.t3 + m.q)
      (m.p13 + m.t0 + m.t2 + m.q)))) = 0
  sp2 : min (-m.q) (min (min m.t0 (min m.t1 m.t3))
    (min (m.p02 + m.t1 + m.t3 + m.q) (min (m.p12 + m.t0 + m.t3 + m.q)
      (m.p23 + m.t0 + m.t1 + m.q)))) = 0
  sp3 : min (-m.q) (min (min m.t0 (min m.t1 m.t2))
    (min (m.p03 + m.t1 + m.t2 + m.q) (min (m.p13 + m.t0 + m.t2 + m.q)
      (m.p23 + m.t0 + m.t1 + m.q)))) = 0

private lemma stage2_h1zero_case (tb tc td : ℝ) {pa pb pc pd D : ℝ}
    (htb : 0 < tb) (htc : 0 < tc) (hpa : 0 ≤ pa) (hpb : 0 ≤ pb) (hpc : 0 ≤ pc)
    (h4 : D ≤ td) (h5 : D ≤ pd + tc)
    (hSp : pa + tb + tc = D ∨ pb + tb + td = D ∨ pc + tc + td = D)
    (hD1 : pd = 0 ∨ pb + tb + td = D) : False := by
  have hb : D < pb + tb + td := by linarith
  have hc : D < pc + tc + td := by linarith
  have hpd : pd = 0 := by rcases hD1 with h | h <;> linarith
  rcases hSp with h | h | h <;> linarith

private lemma stage2_h1zero (tb tc td pab pac pad pbc pbd pcd D : ℝ)
    (htb : 0 < tb) (htc : 0 < tc) (htd : 0 < td)
    (hpab : 0 ≤ pab) (hpac : 0 ≤ pac) (hpad : 0 ≤ pad)
    (h4 : D ≤ pbc + td) (h5 : D ≤ pbd + tc) (h6 : D ≤ pcd + tb)
    (hS : pbc = 0 ∨ pbd = 0 ∨ pcd = 0)
    (hSp : pab + tc + td = D ∨ pac + tb + td = D ∨ pad + tb + tc = D)
    (hDac : pbd = 0 ∨ pac + tb + td = D)
    (hDad : pbc = 0 ∨ pad + tb + tc = D) : False := by
  rcases hS with rfl | rfl | rfl
  · exact stage2_h1zero_case tb tc td htb htc hpad hpac hpab (by linarith) h5
      (by
        rcases hSp with h | h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h) hDac
  · exact stage2_h1zero_case tb td tc htb htd hpac hpad hpab (by linarith) h4
      (by
        rcases hSp with h | h | h
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)) hDad
  · exact stage2_h1zero_case tc td tb htc htd hpab hpad hpac (by linarith) h4
      (by
        rcases hSp with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inr (Or.inl (by linarith)))
      (by
        rcases hDad with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith))

private lemma stage2_h2zero (tc td pab pac pad pbc pbd pcd D : ℝ)
    (hDpos : 0 < D) (htc : 0 < tc) (hpab : 0 ≤ pab)
    (h1 : D ≤ pcd) (h2 : D ≤ pac + td) (h3 : D ≤ pbc + td)
    (h4 : D ≤ pad + tc) (h5 : D ≤ pbd + tc)
    (hPc : pac = 0 ∨ pbc = 0 ∨ pcd = 0)
    (hPd : pad = 0 ∨ pbd = 0 ∨ pcd = 0)
    (hDab : pcd = 0 ∨ pab + tc + td = D) : False := by
  have htdD : D ≤ td := by rcases hPc with h | h | h <;> linarith
  have htcD : D ≤ tc := by rcases hPd with h | h | h <;> linarith
  rcases hDab with h | h <;> linarith

private lemma stage2_mzero {a b : ℝ} (h : min a b = 0) : a = 0 ∨ b = 0 := by
  rcases le_total a b with hab | hba
  · left
    rwa [min_eq_left hab] at h
  · right
    rwa [min_eq_right hba] at h

private lemma stage2_zP {q t a b c : ℝ} (hq : q < 0) (ht : 0 < t)
    (h : min (-q) (min t (min a (min b c))) = 0) : a = 0 ∨ b = 0 ∨ c = 0 := by
  rcases stage2_mzero h with h | h
  · exact absurd h (neg_pos.mpr hq).ne'
  · rcases stage2_mzero h with h | h
    · exact absurd h ht.ne'
    · rcases stage2_mzero h with h | h
      · exact Or.inl h
      · exact Or.inr (stage2_mzero h)

private lemma stage2_zS {q t1 t2 t3 a b c : ℝ} (hq : q < 0)
    (h : min (-q / 2) (min (min t1 (min t2 t3)) (min a (min b c))) = 0)
    (h1 : 0 < t1) (h2 : 0 < t2) (h3 : 0 < t3) : a = 0 ∨ b = 0 ∨ c = 0 := by
  rcases stage2_mzero h with h | h
  · exact absurd h (half_pos (neg_pos.mpr hq)).ne'
  · rcases stage2_mzero h with h | h
    · rcases stage2_mzero h with h | h
      · exact absurd h h1.ne'
      · rcases stage2_mzero h with h | h
        · exact absurd h h2.ne'
        · exact absurd h h3.ne'
    · rcases stage2_mzero h with h | h
      · exact Or.inl h
      · exact Or.inr (stage2_mzero h)

private lemma stage2_zD' {q p p' t1 t2 : ℝ} (hq : q < 0)
    (h : min (-q) (min p (min t1 (min t2 (p' + t1 + t2 + q)))) = 0)
    (h1 : 0 < t1) (h2 : 0 < t2) : p = 0 ∨ p' + t1 + t2 = -q := by
  rcases stage2_mzero h with h | h
  · exact absurd h (neg_pos.mpr hq).ne'
  · rcases stage2_mzero h with h | h
    · exact Or.inl h
    · rcases stage2_mzero h with h | h
      · exact absurd h h1.ne'
      · rcases stage2_mzero h with h | h
        · exact absurd h h2.ne'
        · exact Or.inr (eq_neg_of_add_eq_zero_left h)

private lemma stage2_zSp' {q t1 t2 t3 i1 i2 i3 : ℝ} (hq : q < 0)
    (h : min (-q) (min (min t1 (min t2 t3)) (min (i1 + q) (min (i2 + q) (i3 + q)))) = 0)
    (h1 : 0 < t1) (h2 : 0 < t2) (h3 : 0 < t3) : i1 = -q ∨ i2 = -q ∨ i3 = -q := by
  rcases stage2_mzero h with h | h
  · exact absurd h (neg_pos.mpr hq).ne'
  · rcases stage2_mzero h with h | h
    · rcases stage2_mzero h with h | h
      · exact absurd h h1.ne'
      · rcases stage2_mzero h with h | h
        · exact absurd h h2.ne'
        · exact absurd h h3.ne'
    · rcases stage2_mzero h with h | h
      · exact Or.inl (eq_neg_of_add_eq_zero_left h)
      · rcases stage2_mzero h with h | h
        · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))

private lemma neg_le_of_i3 {p ta tb q : ℝ} (hta : ta = 0) (h : 0 ≤ p + ta + tb + q) :
    -q ≤ p + tb := by
  rw [hta, add_zero] at h
  exact neg_le_iff_add_nonneg.mpr h

private lemma neg_le_of_i3' {p ta tb q : ℝ} (htb : tb = 0) (h : 0 ≤ p + ta + tb + q) :
    -q ≤ p + ta := by
  rw [htb, add_zero] at h
  exact neg_le_iff_add_nonneg.mpr h

private lemma neg_le_of_i2 {p ta tb q : ℝ} (hta : ta = 0) (htb : tb = 0)
    (h : 0 ≤ p + ta + tb + q) : -q ≤ p := by
  rw [hta, htb, add_zero, add_zero] at h
  exact neg_le_iff_add_nonneg.mpr h

private lemma swap3_zero {a b c : ℝ} (h : a = 0 ∨ b = 0 ∨ c = 0) : a = 0 ∨ c = 0 ∨ b = 0 := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private lemma rot3_zero {a b c : ℝ} (h : a = 0 ∨ b = 0 ∨ c = 0) : b = 0 ∨ c = 0 ∨ a = 0 := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

private lemma stage2_zU24 {m : IMeas4} (hD : m.q < 0) (hz : Stage2ZeroBounds m) :
    m.t0 = 0 ∨ m.t1 = 0 ∨ m.t2 = 0 ∨ m.t3 = 0 := by
  rcases stage2_mzero hz.u24 with h | h
  · exact absurd h (half_pos (neg_pos.mpr hD)).ne'
  · rcases stage2_mzero h with h | h <;> rcases stage2_mzero h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

private lemma min6_eq_zero {a b c d e f : ℝ}
    (h : min (min a (min b c)) (min d (min e f)) = 0) :
    a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 ∨ e = 0 ∨ f = 0 := by
  rcases stage2_mzero h with h | h <;> rcases stage2_mzero h with h | h
  · exact Or.inl h
  · rcases stage2_mzero h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases stage2_mzero h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

private lemma stage2_zQ5 {m : IMeas4} (hD : m.q < 0) (hz : Stage2ZeroBounds m) :
    m.p01 = 0 ∨ m.p02 = 0 ∨ m.p03 = 0 ∨ m.p12 = 0 ∨ m.p13 = 0 ∨ m.p23 = 0 := by
  rcases stage2_mzero hz.q5 with h | h
  · exact absurd h (neg_pos.mpr hD).ne'
  · exact min6_eq_zero h

private lemma stage2_fail2 {q p ta tb : ℝ} (hD : q < 0) (hp : p = 0) (hta : ta = 0) (htb : tb = 0)
    (hi : 0 ≤ p + ta + tb + q) : False :=
  (neg_pos.mpr hD).not_ge (hp ▸ neg_le_of_i2 hta htb hi)

private lemma stage2_contra_t0_zero {m : IMeas4} (hv : Stage2Valid m) (hD : m.q < 0)
    (hz : Stage2ZeroBounds m) (e0 : m.t0 = 0) : False := by
  have hDpos : 0 < -m.q := neg_pos.mpr hD
  rcases eq_or_lt_of_le hv.t1 with e1 | g1 <;>
    rcases eq_or_lt_of_le hv.t2 with e2 | g2 <;>
    rcases eq_or_lt_of_le hv.t3 with e3 | g3
  · rcases stage2_zQ5 hD hz with h | h | h | h | h | h
    · exact stage2_fail2 hD h e2.symm e3.symm hv.i01
    · exact stage2_fail2 hD h e1.symm e3.symm hv.i02
    · exact stage2_fail2 hD h e1.symm e2.symm hv.i03
    · exact stage2_fail2 hD h e0 e3.symm hv.i12
    · exact stage2_fail2 hD h e0 e2.symm hv.i13
    · exact stage2_fail2 hD h e0 e1.symm hv.i23
  · rcases stage2_zP hD g3 hz.p3 with h | h | h
    · exact stage2_fail2 hD h e1.symm e2.symm hv.i03
    · exact stage2_fail2 hD h e0 e2.symm hv.i13
    · exact stage2_fail2 hD h e0 e1.symm hv.i23
  · rcases stage2_zP hD g2 hz.p2 with h | h | h
    · exact stage2_fail2 hD h e1.symm e3.symm hv.i02
    · exact stage2_fail2 hD h e0 e3.symm hv.i12
    · exact stage2_fail2 hD h e0 e1.symm hv.i23
  · exact stage2_h2zero m.t2 m.t3 m.p01 m.p02 m.p03 m.p12 m.p13 m.p23 (-m.q) hDpos g2 hv.p01
      (neg_le_of_i2 e0 e1.symm hv.i23) (neg_le_of_i3 e1.symm hv.i02) (neg_le_of_i3 e0 hv.i12)
      (neg_le_of_i3 e1.symm hv.i03) (neg_le_of_i3 e0 hv.i13) (stage2_zP hD g2 hz.p2)
      (stage2_zP hD g3 hz.p3) (stage2_zD' hD hz.d01 g2 g3)
  · rcases stage2_zP hD g1 hz.p1 with h | h | h
    · exact stage2_fail2 hD h e2.symm e3.symm hv.i01
    · exact stage2_fail2 hD h e0 e3.symm hv.i12
    · exact stage2_fail2 hD h e0 e2.symm hv.i13
  · exact stage2_h2zero m.t1 m.t3 m.p02 m.p01 m.p03 m.p12 m.p23 m.p13 (-m.q) hDpos g1 hv.p02
      (neg_le_of_i2 e0 e2.symm hv.i13) (neg_le_of_i3 e2.symm hv.i01) (neg_le_of_i3 e0 hv.i12)
      (neg_le_of_i3' e2.symm hv.i03) (neg_le_of_i3 e0 hv.i23) (stage2_zP hD g1 hz.p1)
      (swap3_zero (stage2_zP hD g3 hz.p3)) (stage2_zD' hD hz.d02 g1 g3)
  · exact stage2_h2zero m.t1 m.t2 m.p03 m.p01 m.p02 m.p13 m.p23 m.p12 (-m.q) hDpos g1 hv.p03
      (neg_le_of_i2 e0 e3.symm hv.i12) (neg_le_of_i3' e3.symm hv.i01) (neg_le_of_i3 e0 hv.i13)
      (neg_le_of_i3' e3.symm hv.i02) (neg_le_of_i3 e0 hv.i23) (swap3_zero (stage2_zP hD g1 hz.p1))
      (swap3_zero (stage2_zP hD g2 hz.p2)) (stage2_zD' hD hz.d03 g1 g2)
  · exact stage2_h1zero m.t1 m.t2 m.t3 m.p01 m.p02 m.p03 m.p12 m.p13 m.p23 (-m.q) g1 g2 g3
      hv.p01 hv.p02 hv.p03 (neg_le_of_i3 e0 hv.i12) (neg_le_of_i3 e0 hv.i13)
      (neg_le_of_i3 e0 hv.i23) (stage2_zS hD hz.s0 g1 g2 g3) (stage2_zSp' hD hz.sp0 g1 g2 g3)
      (stage2_zD' hD hz.d02 g1 g3) (stage2_zD' hD hz.d03 g1 g2)

private lemma stage2_contra_t0_pos {m : IMeas4} (hv : Stage2Valid m) (hD : m.q < 0)
    (hz : Stage2ZeroBounds m) (g0 : 0 < m.t0) : False := by
  have hDpos : 0 < -m.q := neg_pos.mpr hD
  rcases eq_or_lt_of_le hv.t1 with e1 | g1 <;>
    rcases eq_or_lt_of_le hv.t2 with e2 | g2 <;>
    rcases eq_or_lt_of_le hv.t3 with e3 | g3
  · rcases stage2_zP hD g0 hz.p0 with h | h | h
    · exact stage2_fail2 hD h e2.symm e3.symm hv.i01
    · exact stage2_fail2 hD h e1.symm e3.symm hv.i02
    · exact stage2_fail2 hD h e1.symm e2.symm hv.i03
  · exact stage2_h2zero m.t0 m.t3 m.p12 m.p01 m.p13 m.p02 m.p23 m.p03 (-m.q) hDpos g0 hv.p12
      (neg_le_of_i2 e1.symm e2.symm hv.i03) (neg_le_of_i3 e2.symm hv.i01)
      (neg_le_of_i3 e1.symm hv.i02) (neg_le_of_i3' e2.symm hv.i13)
      (neg_le_of_i3' e1.symm hv.i23) (stage2_zP hD g0 hz.p0)
      (rot3_zero (stage2_zP hD g3 hz.p3)) (stage2_zD' hD hz.d12 g0 g3)
  · exact stage2_h2zero m.t0 m.t2 m.p13 m.p01 m.p12 m.p03 m.p23 m.p02 (-m.q) hDpos g0 hv.p13
      (neg_le_of_i2 e1.symm e3.symm hv.i02) (neg_le_of_i3' e3.symm hv.i01)
      (neg_le_of_i3 e1.symm hv.i03) (neg_le_of_i3' e3.symm hv.i12)
      (neg_le_of_i3' e1.symm hv.i23) (swap3_zero (stage2_zP hD g0 hz.p0))
      (rot3_zero (stage2_zP hD g2 hz.p2)) (stage2_zD' hD hz.d13 g0 g2)
  · exact stage2_h1zero m.t0 m.t2 m.t3 m.p01 m.p12 m.p13 m.p02 m.p03 m.p23 (-m.q) g0 g2 g3
      hv.p01 hv.p12 hv.p13 (neg_le_of_i3 e1.symm hv.i02) (neg_le_of_i3 e1.symm hv.i03)
      (neg_le_of_i3' e1.symm hv.i23) (stage2_zS hD hz.s1 g0 g2 g3) (stage2_zSp' hD hz.sp1 g0 g2 g3)
      (stage2_zD' hD hz.d12 g0 g3) (stage2_zD' hD hz.d13 g0 g2)
  · exact stage2_h2zero m.t0 m.t1 m.p23 m.p02 m.p12 m.p03 m.p13 m.p01 (-m.q) hDpos g0 hv.p23
      (neg_le_of_i2 e2.symm e3.symm hv.i01) (neg_le_of_i3' e3.symm hv.i02)
      (neg_le_of_i3' e2.symm hv.i03) (neg_le_of_i3' e3.symm hv.i12)
      (neg_le_of_i3' e2.symm hv.i13) (rot3_zero (stage2_zP hD g0 hz.p0))
      (rot3_zero (stage2_zP hD g1 hz.p1)) (stage2_zD' hD hz.d23 g0 g1)
  · exact stage2_h1zero m.t0 m.t1 m.t3 m.p02 m.p12 m.p23 m.p01 m.p03 m.p13 (-m.q) g0 g1 g3
      hv.p02 hv.p12 hv.p23 (neg_le_of_i3 e2.symm hv.i01) (neg_le_of_i3' e2.symm hv.i03)
      (neg_le_of_i3' e2.symm hv.i13) (stage2_zS hD hz.s2 g0 g1 g3) (stage2_zSp' hD hz.sp2 g0 g1 g3)
      (stage2_zD' hD hz.d12 g0 g3) (stage2_zD' hD hz.d23 g0 g1)
  · exact stage2_h1zero m.t0 m.t1 m.t2 m.p03 m.p13 m.p23 m.p01 m.p02 m.p12 (-m.q) g0 g1 g2
      hv.p03 hv.p13 hv.p23 (neg_le_of_i3' e3.symm hv.i01) (neg_le_of_i3' e3.symm hv.i02)
      (neg_le_of_i3' e3.symm hv.i12) (stage2_zS hD hz.s3 g0 g1 g2) (stage2_zSp' hD hz.sp3 g0 g1 g2)
      (stage2_zD' hD hz.d13 g0 g2) (stage2_zD' hD hz.d23 g0 g1)
  · rcases stage2_zU24 hD hz with h | h | h | h
    · exact absurd h g0.ne'
    · exact absurd h g1.ne'
    · exact absurd h g2.ne'
    · exact absurd h g3.ne'

private lemma stage2_contradiction_of_all_zero {m : IMeas4} (hv : Stage2Valid m) (hD : m.q < 0)
    (hz : Stage2ZeroBounds m) : False := by
  rcases eq_or_lt_of_le hv.t0 with e0 | g0
  · exact stage2_contra_t0_zero hv hD hz e0.symm
  · exact stage2_contra_t0_pos hv hD hz g0

private structure Stage2Le (m' m : IMeas4) : Prop where
  q : -m'.q ≤ -m.q
  p01 : m'.p01 ≤ m.p01
  p02 : m'.p02 ≤ m.p02
  p03 : m'.p03 ≤ m.p03
  p12 : m'.p12 ≤ m.p12
  p13 : m'.p13 ≤ m.p13
  p23 : m'.p23 ≤ m.p23
  t0 : m'.t0 ≤ m.t0
  t1 : m'.t1 ≤ m.t1
  t2 : m'.t2 ≤ m.t2
  t3 : m'.t3 ≤ m.t3
  i01 : m'.p01 + m'.t2 + m'.t3 + m'.q ≤ m.p01 + m.t2 + m.t3 + m.q
  i02 : m'.p02 + m'.t1 + m'.t3 + m'.q ≤ m.p02 + m.t1 + m.t3 + m.q
  i03 : m'.p03 + m'.t1 + m'.t2 + m'.q ≤ m.p03 + m.t1 + m.t2 + m.q
  i12 : m'.p12 + m'.t0 + m'.t3 + m'.q ≤ m.p12 + m.t0 + m.t3 + m.q
  i13 : m'.p13 + m'.t0 + m'.t2 + m'.q ≤ m.p13 + m.t0 + m.t2 + m.q
  i23 : m'.p23 + m'.t0 + m'.t1 + m'.q ≤ m.p23 + m.t0 + m.t1 + m.q

private lemma Stage2Le.trans {a b c : IMeas4} (h1 : Stage2Le a b) (h2 : Stage2Le b c) :
    Stage2Le a c where
  q := h1.q.trans h2.q
  p01 := h1.p01.trans h2.p01
  p02 := h1.p02.trans h2.p02
  p03 := h1.p03.trans h2.p03
  p12 := h1.p12.trans h2.p12
  p13 := h1.p13.trans h2.p13
  p23 := h1.p23.trans h2.p23
  t0 := h1.t0.trans h2.t0
  t1 := h1.t1.trans h2.t1
  t2 := h1.t2.trans h2.t2
  t3 := h1.t3.trans h2.t3
  i01 := h1.i01.trans h2.i01
  i02 := h1.i02.trans h2.i02
  i03 := h1.i03.trans h2.i03
  i12 := h1.i12.trans h2.i12
  i13 := h1.i13.trans h2.i13
  i23 := h1.i23.trans h2.i23

private lemma sub_add4_mul (x1 x2 x3 x4 y1 y2 y3 y4 c : ℝ) :
    (x1 - c * y1) + (x2 - c * y2) + (x3 - c * y3) + (x4 - c * y4) =
      (x1 + x2 + x3 + x4) - c * (y1 + y2 + y3 + y4) := by ring

private def IMeas4Int.isRaySpec (a : IMeas4Int) : Bool :=
  a.s0 == 0 && a.s1 == 0 && a.s2 == 0 && a.s3 == 0 &&
  (0 ≤ a.p01 && a.p01 ≤ 1) && (0 ≤ a.p02 && a.p02 ≤ 1) && (0 ≤ a.p03 && a.p03 ≤ 1) &&
  (0 ≤ a.p12 && a.p12 ≤ 1) && (0 ≤ a.p13 && a.p13 ≤ 1) && (0 ≤ a.p23 && a.p23 ≤ 1) &&
  (0 ≤ a.t0 && a.t0 ≤ 1) && (0 ≤ a.t1 && a.t1 ≤ 1) && (0 ≤ a.t2 && a.t2 ≤ 1) &&
  (0 ≤ a.t3 && a.t3 ≤ 1) && a.q ≤ 0 &&
  (0 ≤ a.p01 + a.t2 + a.t3 + a.q && a.p01 + a.t2 + a.t3 + a.q ≤ 1) &&
  (0 ≤ a.p02 + a.t1 + a.t3 + a.q && a.p02 + a.t1 + a.t3 + a.q ≤ 1) &&
  (0 ≤ a.p03 + a.t1 + a.t2 + a.q && a.p03 + a.t1 + a.t2 + a.q ≤ 1) &&
  (0 ≤ a.p12 + a.t0 + a.t3 + a.q && a.p12 + a.t0 + a.t3 + a.q ≤ 1) &&
  (0 ≤ a.p13 + a.t0 + a.t2 + a.q && a.p13 + a.t0 + a.t2 + a.q ≤ 1) &&
  (0 ≤ a.p23 + a.t0 + a.t1 + a.q && a.p23 + a.t0 + a.t1 + a.q ≤ 1)

private structure Stage2RayBound (x : IMeas4) (a : IMeas4Int) (c : ℝ) : Prop where
  q : c * (-(a.q : ℝ)) ≤ -x.q
  p01 : (if a.p01 ≤ 0 then True else c ≤ x.p01) := by trivial
  p02 : (if a.p02 ≤ 0 then True else c ≤ x.p02) := by trivial
  p03 : (if a.p03 ≤ 0 then True else c ≤ x.p03) := by trivial
  p12 : (if a.p12 ≤ 0 then True else c ≤ x.p12) := by trivial
  p13 : (if a.p13 ≤ 0 then True else c ≤ x.p13) := by trivial
  p23 : (if a.p23 ≤ 0 then True else c ≤ x.p23) := by trivial
  t0 : (if a.t0 ≤ 0 then True else c ≤ x.t0) := by trivial
  t1 : (if a.t1 ≤ 0 then True else c ≤ x.t1) := by trivial
  t2 : (if a.t2 ≤ 0 then True else c ≤ x.t2) := by trivial
  t3 : (if a.t3 ≤ 0 then True else c ≤ x.t3) := by trivial
  i01 : (if a.p01 + a.t2 + a.t3 + a.q ≤ 0 then True else c ≤ x.p01 + x.t2 + x.t3 + x.q) := by
    trivial
  i02 : (if a.p02 + a.t1 + a.t3 + a.q ≤ 0 then True else c ≤ x.p02 + x.t1 + x.t3 + x.q) := by
    trivial
  i03 : (if a.p03 + a.t1 + a.t2 + a.q ≤ 0 then True else c ≤ x.p03 + x.t1 + x.t2 + x.q) := by
    trivial
  i12 : (if a.p12 + a.t0 + a.t3 + a.q ≤ 0 then True else c ≤ x.p12 + x.t0 + x.t3 + x.q) := by
    trivial
  i13 : (if a.p13 + a.t0 + a.t2 + a.q ≤ 0 then True else c ≤ x.p13 + x.t0 + x.t2 + x.q) := by
    trivial
  i23 : (if a.p23 + a.t0 + a.t1 + a.q ≤ 0 then True else c ≤ x.p23 + x.t0 + x.t1 + x.q) := by
    trivial

private lemma bnd_need {k : ℤ} {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hk1 : k ≤ 1) (h : if k ≤ 0 then True else c ≤ x) : c * (k : ℝ) ≤ x := by
  by_cases h0 : k ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hc (Int.cast_nonpos.mpr h0)).trans hx
  · simp only [h0, ↓reduceIte] at h
    exact (mul_le_of_le_one_right hc (by exact_mod_cast hk1)).trans h

private lemma q1_bnd {a : IMeas4Int} {c x : ℝ} (ha : a.q = -1) (h : c ≤ x) :
    c * (-(a.q : ℝ)) ≤ x := by
  rw [ha, Int.cast_neg, Int.cast_one, neg_neg, mul_one]
  exact h

private lemma q2_bnd {a : IMeas4Int} {c x : ℝ} (ha : a.q = -2) (h : c ≤ x / 2) :
    c * (-(a.q : ℝ)) ≤ x := by
  rw [ha, Int.cast_neg, Int.cast_ofNat, neg_neg]
  exact (le_div_iff₀ zero_lt_two).mp h

private lemma q1b {a : IMeas4Int} {x y : ℝ} (ha : a.q = -1 := by rfl) :
    min x y * (-(a.q : ℝ)) ≤ x := q1_bnd ha (min_le_left _ _)

private lemma q2b {a : IMeas4Int} {x y : ℝ} (ha : a.q = -2 := by rfl) :
    min (x / 2) y * (-(a.q : ℝ)) ≤ x := q2_bnd ha (min_le_left _ _)

private lemma div2_le {a b : ℝ} (h : a ≤ b) : a / 2 ≤ b / 2 :=
  div_le_div_of_nonneg_right h zero_le_two

private lemma stage2_step_valid {x : IMeas4} (hx : Stage2Valid x) {a : IMeas4Int} {c : ℝ}
    (hc : 0 ≤ c) (hb : Stage2RayBound x a c) (hspec : a.isRaySpec = true) :
    Stage2Valid (peelStep x a.toR c) := by
  simp only [IMeas4Int.isRaySpec, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hspec
  rcases hspec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hp01⟩, hp02⟩, hp03⟩, hp12⟩,
    hp13⟩, hp23⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩, _⟩, hi01⟩, hi02⟩, hi03⟩, hi12⟩, hi13⟩, hi23⟩
  have hq' : -(x.q - c * a.toR.q) = -x.q - c * (-a.toR.q) := by ring
  exact
    { s0 := by simp [peelStep, IMeas4Int.toR, hs0, hx.s0]
      s1 := by simp [peelStep, IMeas4Int.toR, hs1, hx.s1]
      s2 := by simp [peelStep, IMeas4Int.toR, hs2, hx.s2]
      s3 := by simp [peelStep, IMeas4Int.toR, hs3, hx.s3]
      p01 := sub_nonneg.mpr (bnd_need hc hx.p01 hp01.2 hb.p01)
      p02 := sub_nonneg.mpr (bnd_need hc hx.p02 hp02.2 hb.p02)
      p03 := sub_nonneg.mpr (bnd_need hc hx.p03 hp03.2 hb.p03)
      p12 := sub_nonneg.mpr (bnd_need hc hx.p12 hp12.2 hb.p12)
      p13 := sub_nonneg.mpr (bnd_need hc hx.p13 hp13.2 hb.p13)
      p23 := sub_nonneg.mpr (bnd_need hc hx.p23 hp23.2 hb.p23)
      t0 := sub_nonneg.mpr (bnd_need hc hx.t0 ht0.2 hb.t0)
      t1 := sub_nonneg.mpr (bnd_need hc hx.t1 ht1.2 hb.t1)
      t2 := sub_nonneg.mpr (bnd_need hc hx.t2 ht2.2 hb.t2)
      t3 := sub_nonneg.mpr (bnd_need hc hx.t3 ht3.2 hb.t3)
      q := neg_nonneg.mp (hq' ▸ sub_nonneg.mpr hb.q)
      i01 := by
        dsimp [peelStep, IMeas4Int.toR]
        rw [sub_add4_mul]
        exact sub_nonneg.mpr (by exact_mod_cast bnd_need hc hx.i01 hi01.2 hb.i01)
      i02 := by
        dsimp [peelStep, IMeas4Int.toR]
        rw [sub_add4_mul]
        exact sub_nonneg.mpr (by exact_mod_cast bnd_need hc hx.i02 hi02.2 hb.i02)
      i03 := by
        dsimp [peelStep, IMeas4Int.toR]
        rw [sub_add4_mul]
        exact sub_nonneg.mpr (by exact_mod_cast bnd_need hc hx.i03 hi03.2 hb.i03)
      i12 := by
        dsimp [peelStep, IMeas4Int.toR]
        rw [sub_add4_mul]
        exact sub_nonneg.mpr (by exact_mod_cast bnd_need hc hx.i12 hi12.2 hb.i12)
      i13 := by
        dsimp [peelStep, IMeas4Int.toR]
        rw [sub_add4_mul]
        exact sub_nonneg.mpr (by exact_mod_cast bnd_need hc hx.i13 hi13.2 hb.i13)
      i23 := by
        dsimp [peelStep, IMeas4Int.toR]
        rw [sub_add4_mul]
        exact sub_nonneg.mpr (by exact_mod_cast bnd_need hc hx.i23 hi23.2 hb.i23) }

private lemma stage2_step_le {x : IMeas4} {a : IMeas4Int} {c : ℝ}
    (hc : 0 ≤ c) (hspec : a.isRaySpec = true) :
    Stage2Le (peelStep x a.toR c) x := by
  simp only [IMeas4Int.isRaySpec, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hspec
  rcases hspec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hp01⟩, hp02⟩, hp03⟩, hp12⟩,
    hp13⟩, hp23⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩, hq⟩, hi01⟩, hi02⟩, hi03⟩, hi12⟩, hi13⟩, hi23⟩
  have hcast : ∀ n : ℤ, 0 ≤ n → (0 : ℝ) ≤ (n : ℝ) := fun _ hn => by exact_mod_cast hn
  have hmq : 0 ≤ c * (-a.toR.q) := mul_nonneg hc (neg_nonneg.mpr (Int.cast_nonpos.mpr hq))
  have hq' : -(x.q - c * a.toR.q) = -x.q - c * (-a.toR.q) := by ring
  exact
    { q := by
        dsimp [peelStep]
        rw [hq']
        exact sub_le_self _ hmq
      p01 := sub_le_self _ (mul_nonneg hc (hcast _ hp01.1))
      p02 := sub_le_self _ (mul_nonneg hc (hcast _ hp02.1))
      p03 := sub_le_self _ (mul_nonneg hc (hcast _ hp03.1))
      p12 := sub_le_self _ (mul_nonneg hc (hcast _ hp12.1))
      p13 := sub_le_self _ (mul_nonneg hc (hcast _ hp13.1))
      p23 := sub_le_self _ (mul_nonneg hc (hcast _ hp23.1))
      t0 := sub_le_self _ (mul_nonneg hc (hcast _ ht0.1))
      t1 := sub_le_self _ (mul_nonneg hc (hcast _ ht1.1))
      t2 := sub_le_self _ (mul_nonneg hc (hcast _ ht2.1))
      t3 := sub_le_self _ (mul_nonneg hc (hcast _ ht3.1))
      i01 := by
        dsimp [peelStep, IMeas4Int.toR]
        rw [sub_add4_mul]
        exact sub_le_self _ (mul_nonneg hc (by exact_mod_cast hi01.1))
      i02 := by
        dsimp [peelStep, IMeas4Int.toR]
        rw [sub_add4_mul]
        exact sub_le_self _ (mul_nonneg hc (by exact_mod_cast hi02.1))
      i03 := by
        dsimp [peelStep, IMeas4Int.toR]
        rw [sub_add4_mul]
        exact sub_le_self _ (mul_nonneg hc (by exact_mod_cast hi03.1))
      i12 := by
        dsimp [peelStep, IMeas4Int.toR]
        rw [sub_add4_mul]
        exact sub_le_self _ (mul_nonneg hc (by exact_mod_cast hi12.1))
      i13 := by
        dsimp [peelStep, IMeas4Int.toR]
        rw [sub_add4_mul]
        exact sub_le_self _ (mul_nonneg hc (by exact_mod_cast hi13.1))
      i23 := by
        dsimp [peelStep, IMeas4Int.toR]
        rw [sub_add4_mul]
        exact sub_le_self _ (mul_nonneg hc (by exact_mod_cast hi23.1)) }

private lemma stage2_step {x : IMeas4} (hx : Stage2Valid x) {a : IMeas4Int} {c : ℝ}
    (hc : 0 ≤ c) (hr : a.toR.toVec ∈ SubspaceRankCone 4) (hb : Stage2RayBound x a c)
    (hspec : a.isRaySpec = true := by decide) :
    ∃ m' : IMeas4, m' = peelStep x a.toR c ∧ Stage2Valid m' ∧ Stage2Le m' x ∧
      (m'.toVec ∈ SubspaceRankCone 4 → x.toVec ∈ SubspaceRankCone 4) :=
  ⟨peelStep x a.toR c, rfl, stage2_step_valid hx hc hb hspec, stage2_step_le hc hspec,
    peelStep_mem hc hr⟩

private lemma min_sub_const (a b c : ℝ) : min (a - c) (b - c) = min a b - c := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (sub_le_sub_right h c)]
  · rw [min_eq_right h, min_eq_right (sub_le_sub_right h c)]

private lemma min_u24_self (q t0 t1 t2 t3 : ℝ) :
    let c := min (-q / 2) (min (min t0 t1) (min t2 t3))
    min (-(q - c * ((-2 : ℤ) : ℝ)) / 2)
      (min (min (t0 - c * ((1 : ℤ) : ℝ)) (t1 - c * ((1 : ℤ) : ℝ)))
      (min (t2 - c * ((1 : ℤ) : ℝ)) (t3 - c * ((1 : ℤ) : ℝ)))) = 0 := by
  intro c
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, mul_one]
  rw [show -(q - c * -2) / 2 = -q / 2 - c by ring]
  simp only [min_sub_const]
  exact sub_self c

private lemma min_star_self (q t1 t2 t3 p1 p2 p3 : ℝ) :
    let c := min (-q / 2) (min (min t1 (min t2 t3)) (min p1 (min p2 p3)))
    min (-(q - c * ((-2 : ℤ) : ℝ)) / 2)
      (min (min (t1 - c * ((1 : ℤ) : ℝ)) (min (t2 - c * ((1 : ℤ) : ℝ)) (t3 - c * ((1 : ℤ) : ℝ))))
      (min (p1 - c * ((1 : ℤ) : ℝ))
        (min (p2 - c * ((1 : ℤ) : ℝ)) (p3 - c * ((1 : ℤ) : ℝ))))) = 0 := by
  intro c
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, mul_one]
  rw [show -(q - c * -2) / 2 = -q / 2 - c by ring]
  simp only [min_sub_const]
  exact sub_self c

private lemma min_plane_self (q t p1 p2 p3 : ℝ) :
    let c := min (-q) (min t (min p1 (min p2 p3)))
    min (-(q - c * ((-1 : ℤ) : ℝ))) (min (t - c * ((1 : ℤ) : ℝ))
      (min (p1 - c * ((1 : ℤ) : ℝ))
        (min (p2 - c * ((1 : ℤ) : ℝ)) (p3 - c * ((1 : ℤ) : ℝ))))) = 0 := by
  intro c
  simp only [Int.cast_neg, Int.cast_one, mul_one]
  rw [show -(q - c * -1) = -q - c by ring]
  simp only [min_sub_const]
  exact sub_self c

private lemma min_quad5_self (q p01 p02 p03 p12 p13 p23 : ℝ) :
    let c := min (-q) (min (min p01 (min p02 p03)) (min p12 (min p13 p23)))
    min (-(q - c * ((-1 : ℤ) : ℝ)))
      (min (min (p01 - c * ((1 : ℤ) : ℝ))
          (min (p02 - c * ((1 : ℤ) : ℝ)) (p03 - c * ((1 : ℤ) : ℝ))))
      (min (p12 - c * ((1 : ℤ) : ℝ))
        (min (p13 - c * ((1 : ℤ) : ℝ)) (p23 - c * ((1 : ℤ) : ℝ))))) = 0 := by
  intro c
  simp only [Int.cast_neg, Int.cast_one, mul_one]
  rw [show -(q - c * -1) = -q - c by ring]
  simp only [min_sub_const]
  exact sub_self c

private lemma min_dup_self (q p p' t1 t2 : ℝ) :
    let c := min (-q) (min p (min t1 (min t2 (p' + t1 + t2 + q))))
    min (-(q - c * ((-1 : ℤ) : ℝ)))
      (min (p - c * ((1 : ℤ) : ℝ)) (min (t1 - c * ((1 : ℤ) : ℝ)) (min (t2 - c * ((1 : ℤ) : ℝ))
      ((p' - c * ((0 : ℤ) : ℝ)) + (t1 - c * ((1 : ℤ) : ℝ)) +
        (t2 - c * ((1 : ℤ) : ℝ)) + (q - c * ((-1 : ℤ) : ℝ)))))) = 0 := by
  intro c
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_one, mul_zero, sub_zero]
  rw [show -(q - c * -1) = -q - c by ring,
    show p' + (t1 - c) + (t2 - c) + (q - c * -1) = (p' + t1 + t2 + q) - c by ring]
  simp only [min_sub_const]
  exact sub_self c

private lemma min_span_self (q t1 t2 t3 p1 p2 p3 : ℝ) :
    let c := min (-q) (min (min t1 (min t2 t3))
      (min (p1 + t2 + t3 + q) (min (p2 + t1 + t3 + q) (p3 + t1 + t2 + q))))
    min (-(q - c * ((-1 : ℤ) : ℝ)))
      (min (min (t1 - c * ((1 : ℤ) : ℝ)) (min (t2 - c * ((1 : ℤ) : ℝ)) (t3 - c * ((1 : ℤ) : ℝ))))
      (min ((p1 - c * ((0 : ℤ) : ℝ)) + (t2 - c * ((1 : ℤ) : ℝ)) +
          (t3 - c * ((1 : ℤ) : ℝ)) + (q - c * ((-1 : ℤ) : ℝ)))
        (min ((p2 - c * ((0 : ℤ) : ℝ)) + (t1 - c * ((1 : ℤ) : ℝ)) +
            (t3 - c * ((1 : ℤ) : ℝ)) + (q - c * ((-1 : ℤ) : ℝ)))
          ((p3 - c * ((0 : ℤ) : ℝ)) + (t1 - c * ((1 : ℤ) : ℝ)) +
            (t2 - c * ((1 : ℤ) : ℝ)) + (q - c * ((-1 : ℤ) : ℝ)))))) = 0 := by
  intro c
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_one, mul_zero, sub_zero]
  rw [show -(q - c * -1) = -q - c by ring,
    show p1 + (t2 - c) + (t3 - c) + (q - c * -1) = (p1 + t2 + t3 + q) - c by ring,
    show p2 + (t1 - c) + (t3 - c) + (q - c * -1) = (p2 + t1 + t3 + q) - c by ring,
    show p3 + (t1 - c) + (t2 - c) + (q - c * -1) = (p3 + t1 + t2 + q) - c by ring]
  simp only [min_sub_const]
  exact sub_self c

private lemma imeas_toVec_mem_of_nonneg (m : IMeas4)
    (hs0 : 0 ≤ m.s0) (hs1 : 0 ≤ m.s1) (hs2 : 0 ≤ m.s2) (hs3 : 0 ≤ m.s3)
    (hp01 : 0 ≤ m.p01) (hp02 : 0 ≤ m.p02) (hp03 : 0 ≤ m.p03)
    (hp12 : 0 ≤ m.p12) (hp13 : 0 ≤ m.p13) (hp23 : 0 ≤ m.p23)
    (ht0 : 0 ≤ m.t0) (ht1 : 0 ≤ m.t1) (ht2 : 0 ≤ m.t2) (ht3 : 0 ≤ m.t3)
    (hq : 0 ≤ m.q) : m.toVec ∈ SubspaceRankCone 4 := by
  refine muToVec_mem_of_nonneg fun A => ?_
  unfold IMeas4.toAtom
  split <;> first | assumption | exact le_rfl

private lemma mz2 {a₁ a₂ b₁ b₂ : ℝ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (l1 : a₁ ≤ b₁) (l2 : a₂ ≤ b₂)
    (hz : min b₁ b₂ = 0) : min a₁ a₂ = 0 :=
  le_antisymm (hz ▸ min_le_min l1 l2) (le_min h1 h2)

private lemma mz5 {a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : ℝ}
    (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃) (h4 : 0 ≤ a₄) (h5 : 0 ≤ a₅)
    (l1 : a₁ ≤ b₁) (l2 : a₂ ≤ b₂) (l3 : a₃ ≤ b₃) (l4 : a₄ ≤ b₄) (l5 : a₅ ≤ b₅)
    (hz : min b₁ (min b₂ (min b₃ (min b₄ b₅))) = 0) :
    min a₁ (min a₂ (min a₃ (min a₄ a₅))) = 0 :=
  mz2 h1 (le_min h2 (le_min h3 (le_min h4 h5))) l1
    (min_le_min l2 (min_le_min l3 (min_le_min l4 l5))) hz

private lemma mz7 {a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ}
    (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃) (h4 : 0 ≤ a₄) (h5 : 0 ≤ a₅) (h6 : 0 ≤ a₆)
    (h7 : 0 ≤ a₇) (l1 : a₁ ≤ b₁) (l2 : a₂ ≤ b₂) (l3 : a₃ ≤ b₃) (l4 : a₄ ≤ b₄) (l5 : a₅ ≤ b₅)
    (l6 : a₆ ≤ b₆) (l7 : a₇ ≤ b₇)
    (hz : min b₁ (min (min b₂ (min b₃ b₄)) (min b₅ (min b₆ b₇))) = 0) :
    min a₁ (min (min a₂ (min a₃ a₄)) (min a₅ (min a₆ a₇))) = 0 :=
  mz2 h1 (le_min (le_min h2 (le_min h3 h4)) (le_min h5 (le_min h6 h7))) l1
    (min_le_min (min_le_min l2 (min_le_min l3 l4)) (min_le_min l5 (min_le_min l6 l7))) hz

private lemma half_neg_nonneg {q : ℝ} (hq : q ≤ 0) : 0 ≤ -q / 2 :=
  div_nonneg (neg_nonneg.mpr hq) zero_le_two

private lemma nn5 {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) : 0 ≤ min a (min b (min c (min d e))) :=
  le_min ha (le_min hb (le_min hc (le_min hd he)))

private lemma nn7 {a b c d e f g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ min a (min (min b (min c d)) (min e (min f g))) :=
  le_min ha (le_min (le_min hb (le_min hc hd)) (le_min he (le_min hf hg)))

private lemma u24_b1 {a b c d e : ℝ} : min a (min (min b c) (min d e)) ≤ b :=
  le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
private lemma u24_b2 {a b c d e : ℝ} : min a (min (min b c) (min d e)) ≤ c :=
  le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
private lemma u24_b3 {a b c d e : ℝ} : min a (min (min b c) (min d e)) ≤ d :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
private lemma u24_b4 {a b c d e : ℝ} : min a (min (min b c) (min d e)) ≤ e :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

private lemma m5_2 {a b c d e : ℝ} : min a (min b (min c (min d e))) ≤ b :=
  le_trans (min_le_right _ _) (min_le_left _ _)
private lemma m5_3 {a b c d e : ℝ} : min a (min b (min c (min d e))) ≤ c :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
private lemma m5_4 {a b c d e : ℝ} : min a (min b (min c (min d e))) ≤ d :=
  le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
private lemma m5_5 {a b c d e : ℝ} : min a (min b (min c (min d e))) ≤ e :=
  le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))

private lemma m7_2 {a b c d e f g : ℝ} :
    min a (min (min b (min c d)) (min e (min f g))) ≤ b :=
  le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
private lemma m7_3 {a b c d e f g : ℝ} :
    min a (min (min b (min c d)) (min e (min f g))) ≤ c :=
  le_trans (min_le_right _ _)
    (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
private lemma m7_4 {a b c d e f g : ℝ} :
    min a (min (min b (min c d)) (min e (min f g))) ≤ d :=
  le_trans (min_le_right _ _)
    (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
private lemma m7_5 {a b c d e f g : ℝ} :
    min a (min (min b (min c d)) (min e (min f g))) ≤ e :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
private lemma m7_6 {a b c d e f g : ℝ} :
    min a (min (min b (min c d)) (min e (min f g))) ≤ f :=
  le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
private lemma m7_7 {a b c d e f g : ℝ} :
    min a (min (min b (min c d)) (min e (min f g))) ≤ g :=
  le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))

private lemma stage2_peel_first5 {m : IMeas4} (hv : Stage2Valid m) :
    ∃ m5 : IMeas4, Stage2Valid m5 ∧
      min (-m5.q / 2) (min (min m5.t0 m5.t1) (min m5.t2 m5.t3)) = 0 ∧
      min (-m5.q / 2) (min (min m5.t1 (min m5.t2 m5.t3)) (min m5.p12 (min m5.p13 m5.p23))) = 0 ∧
      min (-m5.q / 2) (min (min m5.t0 (min m5.t2 m5.t3)) (min m5.p02 (min m5.p03 m5.p23))) = 0 ∧
      min (-m5.q / 2) (min (min m5.t0 (min m5.t1 m5.t3)) (min m5.p01 (min m5.p03 m5.p13))) = 0 ∧
      min (-m5.q / 2) (min (min m5.t0 (min m5.t1 m5.t2)) (min m5.p01 (min m5.p02 m5.p12))) = 0 ∧
      (m5.toVec ∈ SubspaceRankCone 4 → m.toVec ∈ SubspaceRankCone 4) := by
  have hm := imRays_mem
  obtain ⟨m1, hm1, hv1, _, hw1⟩ := stage2_step hv
    (le_min (half_neg_nonneg hv.q) (le_min (le_min hv.t0 hv.t1) (le_min hv.t2 hv.t3))) hm.u24
    { q := q2b, t0 := u24_b1, t1 := u24_b2, t2 := u24_b3, t3 := u24_b4 }
  obtain ⟨m2, hm2, hv2, hl2, hw2⟩ := stage2_step hv1
    (nn7 (half_neg_nonneg hv1.q) hv1.t1 hv1.t2 hv1.t3 hv1.p12 hv1.p13 hv1.p23) hm.star0
    { q := q2b, t1 := m7_2, t2 := m7_3, t3 := m7_4, p12 := m7_5, p13 := m7_6, p23 := m7_7 }
  obtain ⟨m3, hm3, hv3, hl3, hw3⟩ := stage2_step hv2
    (nn7 (half_neg_nonneg hv2.q) hv2.t0 hv2.t2 hv2.t3 hv2.p02 hv2.p03 hv2.p23) hm.star1
    { q := q2b, t0 := m7_2, t2 := m7_3, t3 := m7_4, p02 := m7_5, p03 := m7_6, p23 := m7_7 }
  obtain ⟨m4, hm4, hv4, hl4, hw4⟩ := stage2_step hv3
    (nn7 (half_neg_nonneg hv3.q) hv3.t0 hv3.t1 hv3.t3 hv3.p01 hv3.p03 hv3.p13) hm.star2
    { q := q2b, t0 := m7_2, t1 := m7_3, t3 := m7_4, p01 := m7_5, p03 := m7_6, p13 := m7_7 }
  obtain ⟨m5, hm5, hv5, hl5, hw5⟩ := stage2_step hv4
    (nn7 (half_neg_nonneg hv4.q) hv4.t0 hv4.t1 hv4.t2 hv4.p01 hv4.p02 hv4.p12) hm.star3
    { q := q2b, t0 := m7_2, t1 := m7_3, t2 := m7_4, p01 := m7_5, p02 := m7_6, p12 := m7_7 }
  have l4 := hl5
  have l3 := l4.trans hl4
  have l2 := l3.trans hl3
  have l1 := l2.trans hl2
  have hq2 : 0 ≤ -m5.q / 2 := half_neg_nonneg hv5.q
  refine ⟨m5, hv5,
    mz2 hq2 (le_min (le_min hv5.t0 hv5.t1) (le_min hv5.t2 hv5.t3))
      (div2_le l1.q) (min_le_min (min_le_min l1.t0 l1.t1) (min_le_min l1.t2 l1.t3))
      (by rw [hm1]; exact min_u24_self m.q m.t0 m.t1 m.t2 m.t3),
    mz7 hq2 hv5.t1 hv5.t2 hv5.t3 hv5.p12 hv5.p13 hv5.p23
      (div2_le l2.q) l2.t1 l2.t2 l2.t3 l2.p12 l2.p13 l2.p23
      (by rw [hm2]; exact min_star_self m1.q m1.t1 m1.t2 m1.t3 m1.p12 m1.p13 m1.p23),
    mz7 hq2 hv5.t0 hv5.t2 hv5.t3 hv5.p02 hv5.p03 hv5.p23
      (div2_le l3.q) l3.t0 l3.t2 l3.t3 l3.p02 l3.p03 l3.p23
      (by rw [hm3]; exact min_star_self m2.q m2.t0 m2.t2 m2.t3 m2.p02 m2.p03 m2.p23),
    mz7 hq2 hv5.t0 hv5.t1 hv5.t3 hv5.p01 hv5.p03 hv5.p13
      (div2_le l4.q) l4.t0 l4.t1 l4.t3 l4.p01 l4.p03 l4.p13
      (by rw [hm4]; exact min_star_self m3.q m3.t0 m3.t1 m3.t3 m3.p01 m3.p03 m3.p13),
    by rw [hm5]; exact min_star_self m4.q m4.t0 m4.t1 m4.t2 m4.p01 m4.p02 m4.p12,
    fun hm5 => hw1 (hw2 (hw3 (hw4 (hw5 hm5))))⟩

private lemma stage2_peel_next5 {m5 : IMeas4} (hv5 : Stage2Valid m5) :
    ∃ m10 : IMeas4, Stage2Valid m10 ∧ Stage2Le m10 m5 ∧
      min (-m10.q) (min m10.t0 (min m10.p01 (min m10.p02 m10.p03))) = 0 ∧
      min (-m10.q) (min m10.t1 (min m10.p01 (min m10.p12 m10.p13))) = 0 ∧
      min (-m10.q) (min m10.t2 (min m10.p02 (min m10.p12 m10.p23))) = 0 ∧
      min (-m10.q) (min m10.t3 (min m10.p03 (min m10.p13 m10.p23))) = 0 ∧
      min (-m10.q) (min (min m10.p01 (min m10.p02 m10.p03))
        (min m10.p12 (min m10.p13 m10.p23))) = 0 ∧
      (m10.toVec ∈ SubspaceRankCone 4 → m5.toVec ∈ SubspaceRankCone 4) := by
  have hm := imRays_mem
  obtain ⟨m6, hm6, hv6, hl6, hw6⟩ := stage2_step hv5
    (nn5 (neg_nonneg.mpr hv5.q) hv5.t0 hv5.p01 hv5.p02 hv5.p03) hm.plane0
    { q := q1b, t0 := m5_2, p01 := m5_3, p02 := m5_4, p03 := m5_5 }
  obtain ⟨m7, hm7, hv7, hl7, hw7⟩ := stage2_step hv6
    (nn5 (neg_nonneg.mpr hv6.q) hv6.t1 hv6.p01 hv6.p12 hv6.p13) hm.plane1
    { q := q1b, t1 := m5_2, p01 := m5_3, p12 := m5_4, p13 := m5_5 }
  obtain ⟨m8, hm8, hv8, hl8, hw8⟩ := stage2_step hv7
    (nn5 (neg_nonneg.mpr hv7.q) hv7.t2 hv7.p02 hv7.p12 hv7.p23) hm.plane2
    { q := q1b, t2 := m5_2, p02 := m5_3, p12 := m5_4, p23 := m5_5 }
  obtain ⟨m9, hm9, hv9, hl9, hw9⟩ := stage2_step hv8
    (nn5 (neg_nonneg.mpr hv8.q) hv8.t3 hv8.p03 hv8.p13 hv8.p23) hm.plane3
    { q := q1b, t3 := m5_2, p03 := m5_3, p13 := m5_4, p23 := m5_5 }
  obtain ⟨m10, hm10, hv10, hl10, hw10⟩ := stage2_step hv9
    (nn7 (neg_nonneg.mpr hv9.q) hv9.p01 hv9.p02 hv9.p03 hv9.p12 hv9.p13 hv9.p23) hm.quad5
    { q := q1b, p01 := m7_2, p02 := m7_3, p03 := m7_4, p12 := m7_5, p13 := m7_6, p23 := m7_7 }
  have l9 := hl10
  have l8 := l9.trans hl9
  have l7 := l8.trans hl8
  have l6 := l7.trans hl7
  have l5 := l6.trans hl6
  have hq1 : 0 ≤ -m10.q := neg_nonneg.mpr hv10.q
  refine ⟨m10, hv10, l5,
    mz5 hq1 hv10.t0 hv10.p01 hv10.p02 hv10.p03 l6.q l6.t0 l6.p01 l6.p02 l6.p03
      (by rw [hm6]; exact min_plane_self m5.q m5.t0 m5.p01 m5.p02 m5.p03),
    mz5 hq1 hv10.t1 hv10.p01 hv10.p12 hv10.p13 l7.q l7.t1 l7.p01 l7.p12 l7.p13
      (by rw [hm7]; exact min_plane_self m6.q m6.t1 m6.p01 m6.p12 m6.p13),
    mz5 hq1 hv10.t2 hv10.p02 hv10.p12 hv10.p23 l8.q l8.t2 l8.p02 l8.p12 l8.p23
      (by rw [hm8]; exact min_plane_self m7.q m7.t2 m7.p02 m7.p12 m7.p23),
    mz5 hq1 hv10.t3 hv10.p03 hv10.p13 hv10.p23 l9.q l9.t3 l9.p03 l9.p13 l9.p23
      (by rw [hm9]; exact min_plane_self m8.q m8.t3 m8.p03 m8.p13 m8.p23),
    by rw [hm10]; exact min_quad5_self m9.q m9.p01 m9.p02 m9.p03 m9.p12 m9.p13 m9.p23,
    fun hm10 => hw6 (hw7 (hw8 (hw9 (hw10 hm10))))⟩

private lemma stage2_peel_dup6 {m10 : IMeas4} (hv10 : Stage2Valid m10) :
    ∃ m16 : IMeas4, Stage2Valid m16 ∧ Stage2Le m16 m10 ∧
      min (-m16.q) (min m16.p23 (min m16.t2 (min m16.t3 (m16.p01 + m16.t2 + m16.t3 + m16.q)))) =
        0 ∧
      min (-m16.q) (min m16.p13 (min m16.t1 (min m16.t3 (m16.p02 + m16.t1 + m16.t3 + m16.q)))) =
        0 ∧
      min (-m16.q) (min m16.p12 (min m16.t1 (min m16.t2 (m16.p03 + m16.t1 + m16.t2 + m16.q)))) =
        0 ∧
      min (-m16.q) (min m16.p03 (min m16.t0 (min m16.t3 (m16.p12 + m16.t0 + m16.t3 + m16.q)))) =
        0 ∧
      min (-m16.q) (min m16.p02 (min m16.t0 (min m16.t2 (m16.p13 + m16.t0 + m16.t2 + m16.q)))) =
        0 ∧
      min (-m16.q) (min m16.p01 (min m16.t0 (min m16.t1 (m16.p23 + m16.t0 + m16.t1 + m16.q)))) =
        0 ∧
      (m16.toVec ∈ SubspaceRankCone 4 → m10.toVec ∈ SubspaceRankCone 4) := by
  have hm := imRays_mem
  obtain ⟨m11, hm11, hv11, hl11, hw11⟩ := stage2_step hv10
    (nn5 (neg_nonneg.mpr hv10.q) hv10.p23 hv10.t2 hv10.t3 hv10.i01) hm.dup01
    { q := q1b, p23 := m5_2, t2 := m5_3, t3 := m5_4, i01 := m5_5 }
  obtain ⟨m12, hm12, hv12, hl12, hw12⟩ := stage2_step hv11
    (nn5 (neg_nonneg.mpr hv11.q) hv11.p13 hv11.t1 hv11.t3 hv11.i02) hm.dup02
    { q := q1b, p13 := m5_2, t1 := m5_3, t3 := m5_4, i02 := m5_5 }
  obtain ⟨m13, hm13, hv13, hl13, hw13⟩ := stage2_step hv12
    (nn5 (neg_nonneg.mpr hv12.q) hv12.p12 hv12.t1 hv12.t2 hv12.i03) hm.dup03
    { q := q1b, p12 := m5_2, t1 := m5_3, t2 := m5_4, i03 := m5_5 }
  obtain ⟨m14, hm14, hv14, hl14, hw14⟩ := stage2_step hv13
    (nn5 (neg_nonneg.mpr hv13.q) hv13.p03 hv13.t0 hv13.t3 hv13.i12) hm.dup12
    { q := q1b, p03 := m5_2, t0 := m5_3, t3 := m5_4, i12 := m5_5 }
  obtain ⟨m15, hm15, hv15, hl15, hw15⟩ := stage2_step hv14
    (nn5 (neg_nonneg.mpr hv14.q) hv14.p02 hv14.t0 hv14.t2 hv14.i13) hm.dup13
    { q := q1b, p02 := m5_2, t0 := m5_3, t2 := m5_4, i13 := m5_5 }
  obtain ⟨m16, hm16, hv16, hl16, hw16⟩ := stage2_step hv15
    (nn5 (neg_nonneg.mpr hv15.q) hv15.p01 hv15.t0 hv15.t1 hv15.i23) hm.dup23
    { q := q1b, p01 := m5_2, t0 := m5_3, t1 := m5_4, i23 := m5_5 }
  have l15 := hl16
  have l14 := l15.trans hl15
  have l13 := l14.trans hl14
  have l12 := l13.trans hl13
  have l11 := l12.trans hl12
  have l10 := l11.trans hl11
  have hq1 : 0 ≤ -m16.q := neg_nonneg.mpr hv16.q
  refine ⟨m16, hv16, l10,
    mz5 hq1 hv16.p23 hv16.t2 hv16.t3 hv16.i01 l11.q l11.p23 l11.t2 l11.t3 l11.i01
      (by rw [hm11]; exact min_dup_self m10.q m10.p23 m10.p01 m10.t2 m10.t3),
    mz5 hq1 hv16.p13 hv16.t1 hv16.t3 hv16.i02 l12.q l12.p13 l12.t1 l12.t3 l12.i02
      (by rw [hm12]; exact min_dup_self m11.q m11.p13 m11.p02 m11.t1 m11.t3),
    mz5 hq1 hv16.p12 hv16.t1 hv16.t2 hv16.i03 l13.q l13.p12 l13.t1 l13.t2 l13.i03
      (by rw [hm13]; exact min_dup_self m12.q m12.p12 m12.p03 m12.t1 m12.t2),
    mz5 hq1 hv16.p03 hv16.t0 hv16.t3 hv16.i12 l14.q l14.p03 l14.t0 l14.t3 l14.i12
      (by rw [hm14]; exact min_dup_self m13.q m13.p03 m13.p12 m13.t0 m13.t3),
    mz5 hq1 hv16.p02 hv16.t0 hv16.t2 hv16.i13 l15.q l15.p02 l15.t0 l15.t2 l15.i13
      (by rw [hm15]; exact min_dup_self m14.q m14.p02 m14.p13 m14.t0 m14.t2),
    by rw [hm16]; exact min_dup_self m15.q m15.p01 m15.p23 m15.t0 m15.t1,
    fun hm16 => hw11 (hw12 (hw13 (hw14 (hw15 (hw16 hm16)))))⟩

private lemma stage2_peel_span4 {m16 : IMeas4} (hv16 : Stage2Valid m16) :
    ∃ m20 : IMeas4, Stage2Valid m20 ∧ Stage2Le m20 m16 ∧
      min (-m20.q) (min (min m20.t1 (min m20.t2 m20.t3))
        (min (m20.p01 + m20.t2 + m20.t3 + m20.q) (min (m20.p02 + m20.t1 + m20.t3 + m20.q)
          (m20.p03 + m20.t1 + m20.t2 + m20.q)))) = 0 ∧
      min (-m20.q) (min (min m20.t0 (min m20.t2 m20.t3))
        (min (m20.p01 + m20.t2 + m20.t3 + m20.q) (min (m20.p12 + m20.t0 + m20.t3 + m20.q)
          (m20.p13 + m20.t0 + m20.t2 + m20.q)))) = 0 ∧
      min (-m20.q) (min (min m20.t0 (min m20.t1 m20.t3))
        (min (m20.p02 + m20.t1 + m20.t3 + m20.q) (min (m20.p12 + m20.t0 + m20.t3 + m20.q)
          (m20.p23 + m20.t0 + m20.t1 + m20.q)))) = 0 ∧
      min (-m20.q) (min (min m20.t0 (min m20.t1 m20.t2))
        (min (m20.p03 + m20.t1 + m20.t2 + m20.q) (min (m20.p13 + m20.t0 + m20.t2 + m20.q)
          (m20.p23 + m20.t0 + m20.t1 + m20.q)))) = 0 ∧
      (m20.toVec ∈ SubspaceRankCone 4 → m16.toVec ∈ SubspaceRankCone 4) := by
  have hm := imRays_mem
  obtain ⟨m17, hm17, hv17, hl17, hw17⟩ := stage2_step hv16
    (nn7 (neg_nonneg.mpr hv16.q) hv16.t1 hv16.t2 hv16.t3 hv16.i01 hv16.i02 hv16.i03) hm.span0
    { q := q1b, t1 := m7_2, t2 := m7_3, t3 := m7_4, i01 := m7_5, i02 := m7_6, i03 := m7_7 }
  obtain ⟨m18, hm18, hv18, hl18, hw18⟩ := stage2_step hv17
    (nn7 (neg_nonneg.mpr hv17.q) hv17.t0 hv17.t2 hv17.t3 hv17.i01 hv17.i12 hv17.i13) hm.span1
    { q := q1b, t0 := m7_2, t2 := m7_3, t3 := m7_4, i01 := m7_5, i12 := m7_6, i13 := m7_7 }
  obtain ⟨m19, hm19, hv19, hl19, hw19⟩ := stage2_step hv18
    (nn7 (neg_nonneg.mpr hv18.q) hv18.t0 hv18.t1 hv18.t3 hv18.i02 hv18.i12 hv18.i23) hm.span2
    { q := q1b, t0 := m7_2, t1 := m7_3, t3 := m7_4, i02 := m7_5, i12 := m7_6, i23 := m7_7 }
  obtain ⟨m20, hm20, hv20, hl20, hw20⟩ := stage2_step hv19
    (nn7 (neg_nonneg.mpr hv19.q) hv19.t0 hv19.t1 hv19.t2 hv19.i03 hv19.i13 hv19.i23) hm.span3
    { q := q1b, t0 := m7_2, t1 := m7_3, t2 := m7_4, i03 := m7_5, i13 := m7_6, i23 := m7_7 }
  have l19 := hl20
  have l18 := l19.trans hl19
  have l17 := l18.trans hl18
  have l16 := l17.trans hl17
  have hq1 : 0 ≤ -m20.q := neg_nonneg.mpr hv20.q
  refine ⟨m20, hv20, l16,
    mz7 hq1 hv20.t1 hv20.t2 hv20.t3 hv20.i01 hv20.i02 hv20.i03
      l17.q l17.t1 l17.t2 l17.t3 l17.i01 l17.i02 l17.i03
      (by rw [hm17]; exact min_span_self m16.q m16.t1 m16.t2 m16.t3 m16.p01 m16.p02 m16.p03),
    mz7 hq1 hv20.t0 hv20.t2 hv20.t3 hv20.i01 hv20.i12 hv20.i13
      l18.q l18.t0 l18.t2 l18.t3 l18.i01 l18.i12 l18.i13
      (by rw [hm18]; exact min_span_self m17.q m17.t0 m17.t2 m17.t3 m17.p01 m17.p12 m17.p13),
    mz7 hq1 hv20.t0 hv20.t1 hv20.t3 hv20.i02 hv20.i12 hv20.i23
      l19.q l19.t0 l19.t1 l19.t3 l19.i02 l19.i12 l19.i23
      (by rw [hm19]; exact min_span_self m18.q m18.t0 m18.t1 m18.t3 m18.p02 m18.p12 m18.p23),
    by rw [hm20]; exact min_span_self m19.q m19.t0 m19.t1 m19.t2 m19.p03 m19.p13 m19.p23,
    fun hm20 => hw17 (hw18 (hw19 (hw20 hm20)))⟩

private lemma stage2_peel_complete {m : IMeas4} (hv : Stage2Valid m) :
    m.toVec ∈ SubspaceRankCone 4 := by
  obtain ⟨m5, hv5, hzU24, hzS0, hzS1, hzS2, hzS3, hw5⟩ := stage2_peel_first5 hv
  obtain ⟨m10, hv10, l5_10, hzP0, hzP1, hzP2, hzP3, hzQ5, hw10⟩ := stage2_peel_next5 hv5
  obtain ⟨m16, hv16, l10_16, hzD01, hzD02, hzD03, hzD12, hzD13, hzD23, hw16⟩ :=
    stage2_peel_dup6 hv10
  obtain ⟨m20, hv20, l16_20, hzSp0, hzSp1, hzSp2, hzSp3, hw20⟩ := stage2_peel_span4 hv16
  have l10 := l16_20.trans l10_16
  have l5 := l10.trans l5_10
  have hq20 : m20.q = 0 := by
    by_contra hne
    have hq2 : 0 ≤ -m20.q / 2 := half_neg_nonneg hv20.q
    have hq1 : 0 ≤ -m20.q := neg_nonneg.mpr hv20.q
    exact stage2_contradiction_of_all_zero hv20 (lt_of_le_of_ne hv20.q hne)
      { u24 := mz2 hq2 (le_min (le_min hv20.t0 hv20.t1) (le_min hv20.t2 hv20.t3))
          (div2_le l5.q) (min_le_min (min_le_min l5.t0 l5.t1) (min_le_min l5.t2 l5.t3)) hzU24
        s0 := mz7 hq2 hv20.t1 hv20.t2 hv20.t3 hv20.p12 hv20.p13 hv20.p23
          (div2_le l5.q) l5.t1 l5.t2 l5.t3 l5.p12 l5.p13 l5.p23 hzS0
        s1 := mz7 hq2 hv20.t0 hv20.t2 hv20.t3 hv20.p02 hv20.p03 hv20.p23
          (div2_le l5.q) l5.t0 l5.t2 l5.t3 l5.p02 l5.p03 l5.p23 hzS1
        s2 := mz7 hq2 hv20.t0 hv20.t1 hv20.t3 hv20.p01 hv20.p03 hv20.p13
          (div2_le l5.q) l5.t0 l5.t1 l5.t3 l5.p01 l5.p03 l5.p13 hzS2
        s3 := mz7 hq2 hv20.t0 hv20.t1 hv20.t2 hv20.p01 hv20.p02 hv20.p12
          (div2_le l5.q) l5.t0 l5.t1 l5.t2 l5.p01 l5.p02 l5.p12 hzS3
        p0 := mz5 hq1 hv20.t0 hv20.p01 hv20.p02 hv20.p03 l10.q l10.t0 l10.p01 l10.p02 l10.p03 hzP0
        p1 := mz5 hq1 hv20.t1 hv20.p01 hv20.p12 hv20.p13 l10.q l10.t1 l10.p01 l10.p12 l10.p13 hzP1
        p2 := mz5 hq1 hv20.t2 hv20.p02 hv20.p12 hv20.p23 l10.q l10.t2 l10.p02 l10.p12 l10.p23 hzP2
        p3 := mz5 hq1 hv20.t3 hv20.p03 hv20.p13 hv20.p23 l10.q l10.t3 l10.p03 l10.p13 l10.p23 hzP3
        q5 := mz7 hq1 hv20.p01 hv20.p02 hv20.p03 hv20.p12 hv20.p13 hv20.p23
          l10.q l10.p01 l10.p02 l10.p03 l10.p12 l10.p13 l10.p23 hzQ5
        d01 := mz5 hq1 hv20.p23 hv20.t2 hv20.t3 hv20.i01
          l16_20.q l16_20.p23 l16_20.t2 l16_20.t3 l16_20.i01 hzD01
        d02 := mz5 hq1 hv20.p13 hv20.t1 hv20.t3 hv20.i02
          l16_20.q l16_20.p13 l16_20.t1 l16_20.t3 l16_20.i02 hzD02
        d03 := mz5 hq1 hv20.p12 hv20.t1 hv20.t2 hv20.i03
          l16_20.q l16_20.p12 l16_20.t1 l16_20.t2 l16_20.i03 hzD03
        d12 := mz5 hq1 hv20.p03 hv20.t0 hv20.t3 hv20.i12
          l16_20.q l16_20.p03 l16_20.t0 l16_20.t3 l16_20.i12 hzD12
        d13 := mz5 hq1 hv20.p02 hv20.t0 hv20.t2 hv20.i13
          l16_20.q l16_20.p02 l16_20.t0 l16_20.t2 l16_20.i13 hzD13
        d23 := mz5 hq1 hv20.p01 hv20.t0 hv20.t1 hv20.i23
          l16_20.q l16_20.p01 l16_20.t0 l16_20.t1 l16_20.i23 hzD23
        sp0 := hzSp0
        sp1 := hzSp1
        sp2 := hzSp2
        sp3 := hzSp3 }
  have hm20 : m20.toVec ∈ SubspaceRankCone 4 :=
    imeas_toVec_mem_of_nonneg m20 hv20.s0 hv20.s1 hv20.s2 hv20.s3
      hv20.p01 hv20.p02 hv20.p03 hv20.p12 hv20.p13 hv20.p23
      hv20.t0 hv20.t1 hv20.t2 hv20.t3 hq20.ge
  exact hw5 (hw10 (hw16 (hw20 hm20)))

end Stage2

/-! ### Section 4: Stage 1 Peeling and the Four-Variable Ingleton Characterization -/

section Stage1AndMain

private lemma stage1_finish_t_nonneg (x : IMeas4) (hx : x.IsIng4)
    (ht0 : 0 ≤ x.t0) (ht1 : 0 ≤ x.t1) (ht2 : 0 ≤ x.t2) (ht3 : 0 ≤ x.t3) :
    x.toVec ∈ SubspaceRankCone 4 := by
  rcases le_or_gt 0 x.q with hq | hq
  · exact imeas_toVec_mem_of_nonneg x hx.s0 hx.s1 hx.s2 hx.s3
      hx.p01 hx.p02 hx.p03 hx.p12 hx.p13 hx.p23 ht0 ht1 ht2 ht3 hq
  · exact stage2_peel_complete
      { s0 := hx.s0, s1 := hx.s1, s2 := hx.s2, s3 := hx.s3
        p01 := hx.p01, p02 := hx.p02, p03 := hx.p03, p12 := hx.p12, p13 := hx.p13, p23 := hx.p23
        t0 := ht0, t1 := ht1, t2 := ht2, t3 := ht3, q := hq.le
        i01 := hx.i01, i02 := hx.i02, i03 := hx.i03, i12 := hx.i12, i13 := hx.i13, i23 := hx.i23 }

private lemma max_zero_neg_add_le {a b c : ℝ} (hc : 0 ≤ c)
    (ha : 0 ≤ c + a) (hb : 0 ≤ c + b) (hab : 0 ≤ a + b + c) :
    max 0 (-a) + max 0 (-b) ≤ c := by
  rcases le_total 0 (-a) with h0 | h0 <;> rcases le_total 0 (-b) with h1 | h1
  · rw [max_eq_right h0, max_eq_right h1]
    linarith
  · rw [max_eq_right h0, max_eq_left h1]
    linarith
  · rw [max_eq_left h0, max_eq_right h1]
    linarith
  · rw [max_eq_left h0, max_eq_left h1, add_zero]
    exact hc

private lemma b_sub {a c : ℝ} (h : c ≤ a) : 0 ≤ a - c := sub_nonneg.mpr h
private lemma b_sub2 {a c d : ℝ} (h : c + d ≤ a) : 0 ≤ a - c - d := by
  rw [sub_sub]
  exact sub_nonneg.mpr h
private lemma b_add {a c : ℝ} (h : -a ≤ c) : 0 ≤ a + c := neg_le_iff_add_nonneg'.mp h
private lemma b_neg_le {a b : ℝ} (h : 0 ≤ a + b) : -b ≤ a :=
  neg_le_iff_add_nonneg.mpr (add_comm a b ▸ h)
private lemma b_smax {a b : ℝ} (ha : 0 ≤ a) (hab : 0 ≤ a + b) : 0 ≤ a - max 0 (-b) :=
  b_sub (max_le ha (b_neg_le hab))
private lemma b_sa {a b c : ℝ} (h : 0 ≤ a + b) : 0 ≤ (a - c) + (b + c) := by
  rwa [sub_add_add_cancel]
private lemma b_i1 {p t1 t2 q c : ℝ} (h : 0 ≤ p + t1 + t2 + q) :
    0 ≤ (p - c) + (t1 + c) + t2 + q := by
  have : (p - c) + (t1 + c) + t2 + q = p + t1 + t2 + q := by ring
  rwa [this]
private lemma b_i1' {p t1 t2 q c : ℝ} (h : 0 ≤ p + t1 + t2 + q) :
    0 ≤ (p - c) + t1 + (t2 + c) + q := by
  have : (p - c) + t1 + (t2 + c) + q = p + t1 + t2 + q := by ring
  rwa [this]
private lemma b_i2 {p t1 t2 q c1 c2 : ℝ} (h : 0 ≤ p + t1 + t2 + q) :
    0 ≤ (p - c1 - c2) + (t1 + c1) + (t2 + c2) + q := by
  have : (p - c1 - c2) + (t1 + c1) + (t2 + c2) + q = p + t1 + t2 + q := by ring
  rwa [this]
private lemma b_iu34 {p t1 t2 q c : ℝ} (h : 0 ≤ p + t1 + t2 + q) :
    0 ≤ (p - c) + (t1 + c) + (t2 + c) + (q - c) := by
  have : (p - c) + (t1 + c) + (t2 + c) + (q - c) = p + t1 + t2 + q := by ring
  rwa [this]
private lemma b_gu34 {p1 p2 t1 t2 c : ℝ} (h : 0 ≤ p1 + p2 + t1 + t2) :
    0 ≤ (p1 - c) + (p2 - c) + (t1 + c) + (t2 + c) := by
  have : (p1 - c) + (p2 - c) + (t1 + c) + (t2 + c) = p1 + p2 + t1 + t2 := by ring
  rwa [this]

private lemma stage1_finish_after_peel (y : IMeas4)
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
  · exact stage2_peel_complete
      { s0 := hs0, s1 := hs1, s2 := hs2, s3 := hs3
        p01 := hp01, p02 := hp02, p03 := hp03, p12 := hp12, p13 := hp13, p23 := hp23
        t0 := ht0, t1 := ht1, t2 := ht2, t3 := ht3, q := hq.le
        i01 := hi01, i02 := hi02, i03 := hi03, i12 := hi12, i13 := hi13, i23 := hi23 }

private lemma peel_u23_pair {x : IMeas4} {r₁ r₂ : IMeas4Int} (a b : ℝ)
    (hr₁ : r₁.toR.toVec ∈ SubspaceRankCone 4) (hr₂ : r₂.toR.toVec ∈ SubspaceRankCone 4)
    (hrem : (peelStep (peelStep x r₁.toR (max 0 (-a))) r₂.toR (max 0 (-b))).toVec ∈
      SubspaceRankCone 4) : x.toVec ∈ SubspaceRankCone 4 :=
  peelStep_mem (le_max_left 0 (-a)) hr₁ (peelStep_mem (le_max_left 0 (-b)) hr₂ hrem)

private lemma stage1_peel_p01 (x : IMeas4) (hx : x.IsIng4)
    (hp : x.p01 = 0) (ht2 : 0 ≤ x.t2) (ht3 : 0 ≤ x.t3) : x.toVec ∈ SubspaceRankCone 4 := by
  refine peel_u23_pair x.t0 x.t1 imRays_mem.u23_0 imRays_mem.u23_1 ?_
  have hc01 : max 0 (-x.t0) + max 0 (-x.t1) ≤ x.p23 :=
    max_zero_neg_add_le hx.p23 hx.a23_0 hx.a23_1 (by linarith [hx.g01])
  dsimp [peelStep, IMeas4Int.toR, iuU23_0, iuU23_1]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero,
    sub_neg_eq_add]
  exact stage1_finish_after_peel _ hx.s0 hx.s1 hx.s2 hx.s3
    hx.p01 (b_smax hx.p02 hx.a02_1) (b_smax hx.p03 hx.a03_1)
    (b_smax hx.p12 hx.a12_0) (b_smax hx.p13 hx.a13_0) (b_sub2 hc01)
    (b_add (le_max_right _ _)) (b_add (le_max_right _ _)) ht2 ht3
    hx.i01 (b_i1 hx.i02) (b_i1 hx.i03) (b_i1 hx.i12) (b_i1 hx.i13) (b_i2 hx.i23)

private lemma stage1_peel_p02 (x : IMeas4) (hx : x.IsIng4)
    (hp : x.p02 = 0) (ht1 : 0 ≤ x.t1) (ht3 : 0 ≤ x.t3) : x.toVec ∈ SubspaceRankCone 4 := by
  refine peel_u23_pair x.t0 x.t2 imRays_mem.u23_0 imRays_mem.u23_2 ?_
  have hc02 : max 0 (-x.t0) + max 0 (-x.t2) ≤ x.p13 :=
    max_zero_neg_add_le hx.p13 hx.a13_0 hx.a13_2 (by linarith [hx.g02])
  dsimp [peelStep, IMeas4Int.toR, iuU23_0, iuU23_2]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero,
    sub_neg_eq_add]
  exact stage1_finish_after_peel _ hx.s0 hx.s1 hx.s2 hx.s3
    (b_smax hx.p01 hx.a01_2) hx.p02 (b_smax hx.p03 hx.a03_2)
    (b_smax hx.p12 hx.a12_0) (b_sub2 hc02) (b_smax hx.p23 hx.a23_0)
    (b_add (le_max_right _ _)) ht1 (b_add (le_max_right _ _)) ht3
    (b_i1 hx.i01) hx.i02 (b_i1' hx.i03) (b_i1 hx.i12) (b_i2 hx.i13) (b_i1 hx.i23)

private lemma stage1_peel_p03 (x : IMeas4) (hx : x.IsIng4)
    (hp : x.p03 = 0) (ht1 : 0 ≤ x.t1) (ht2 : 0 ≤ x.t2) : x.toVec ∈ SubspaceRankCone 4 := by
  refine peel_u23_pair x.t0 x.t3 imRays_mem.u23_0 imRays_mem.u23_3 ?_
  have hc03 : max 0 (-x.t0) + max 0 (-x.t3) ≤ x.p12 :=
    max_zero_neg_add_le hx.p12 hx.a12_0 hx.a12_3 (by linarith [hx.g03])
  dsimp [peelStep, IMeas4Int.toR, iuU23_0, iuU23_3]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero,
    sub_neg_eq_add]
  exact stage1_finish_after_peel _ hx.s0 hx.s1 hx.s2 hx.s3
    (b_smax hx.p01 hx.a01_3) (b_smax hx.p02 hx.a02_3)
    hx.p03 (b_sub2 hc03) (b_smax hx.p13 hx.a13_0) (b_smax hx.p23 hx.a23_0)
    (b_add (le_max_right _ _)) ht1 ht2 (b_add (le_max_right _ _))
    (b_i1' hx.i01) (b_i1' hx.i02) hx.i03 (b_i2 hx.i12) (b_i1 hx.i13) (b_i1 hx.i23)

private lemma stage1_peel_p12 (x : IMeas4) (hx : x.IsIng4)
    (hp : x.p12 = 0) (ht0 : 0 ≤ x.t0) (ht3 : 0 ≤ x.t3) : x.toVec ∈ SubspaceRankCone 4 := by
  refine peel_u23_pair x.t1 x.t2 imRays_mem.u23_1 imRays_mem.u23_2 ?_
  have hc12 : max 0 (-x.t1) + max 0 (-x.t2) ≤ x.p03 :=
    max_zero_neg_add_le hx.p03 hx.a03_1 hx.a03_2 (by linarith [hx.g03b])
  dsimp [peelStep, IMeas4Int.toR, iuU23_1, iuU23_2]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero,
    sub_neg_eq_add]
  exact stage1_finish_after_peel _ hx.s0 hx.s1 hx.s2 hx.s3
    (b_smax hx.p01 hx.a01_2) (b_smax hx.p02 hx.a02_1)
    (b_sub2 hc12) hx.p12 (b_smax hx.p13 hx.a13_2) (b_smax hx.p23 hx.a23_1)
    ht0 (b_add (le_max_right _ _)) (b_add (le_max_right _ _)) ht3
    (b_i1 hx.i01) (b_i1 hx.i02) (b_i2 hx.i03) hx.i12 (b_i1' hx.i13) (b_i1' hx.i23)

private lemma stage1_peel_p13 (x : IMeas4) (hx : x.IsIng4)
    (hp : x.p13 = 0) (ht0 : 0 ≤ x.t0) (ht2 : 0 ≤ x.t2) : x.toVec ∈ SubspaceRankCone 4 := by
  refine peel_u23_pair x.t1 x.t3 imRays_mem.u23_1 imRays_mem.u23_3 ?_
  have hc13 : max 0 (-x.t1) + max 0 (-x.t3) ≤ x.p02 :=
    max_zero_neg_add_le hx.p02 hx.a02_1 hx.a02_3 (by linarith [hx.g02b])
  dsimp [peelStep, IMeas4Int.toR, iuU23_1, iuU23_3]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero,
    sub_neg_eq_add]
  exact stage1_finish_after_peel _ hx.s0 hx.s1 hx.s2 hx.s3
    (b_smax hx.p01 hx.a01_3) (b_sub2 hc13) (b_smax hx.p03 hx.a03_1)
    (b_smax hx.p12 hx.a12_3) hx.p13 (b_smax hx.p23 hx.a23_1)
    ht0 (b_add (le_max_right _ _)) ht2 (b_add (le_max_right _ _))
    (b_i1' hx.i01) (b_i2 hx.i02) (b_i1 hx.i03) (b_i1' hx.i12) hx.i13 (b_i1' hx.i23)

private lemma stage1_peel_p23 (x : IMeas4) (hx : x.IsIng4)
    (hp : x.p23 = 0) (ht0 : 0 ≤ x.t0) (ht1 : 0 ≤ x.t1) : x.toVec ∈ SubspaceRankCone 4 := by
  refine peel_u23_pair x.t2 x.t3 imRays_mem.u23_2 imRays_mem.u23_3 ?_
  have hc23 : max 0 (-x.t2) + max 0 (-x.t3) ≤ x.p01 :=
    max_zero_neg_add_le hx.p01 hx.a01_2 hx.a01_3 (by linarith [hx.g01b])
  dsimp [peelStep, IMeas4Int.toR, iuU23_2, iuU23_3]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero,
    sub_neg_eq_add]
  exact stage1_finish_after_peel _ hx.s0 hx.s1 hx.s2 hx.s3 (b_sub2 hc23)
    (b_smax hx.p02 hx.a02_3) (b_smax hx.p03 hx.a03_2)
    (b_smax hx.p12 hx.a12_3) (b_smax hx.p13 hx.a13_2) hx.p23
    ht0 ht1 (b_add (le_max_right _ _)) (b_add (le_max_right _ _))
    (b_i2 hx.i01) (b_i1' hx.i02) (b_i1' hx.i03) (b_i1' hx.i12) (b_i1' hx.i13) hx.i23

private lemma stage1_u34_valid {m : IMeas4} (hi : m.IsIng4) {cU : ℝ}
    (hcU_leP : cU ≤ min (min m.p01 (min m.p02 m.p03)) (min m.p12 (min m.p13 m.p23))) :
    (peelStep m iuU34.toR cU).IsIng4 := by
  have hcU_L := le_trans hcU_leP (min_le_left _ _)
  have hcU_R := le_trans hcU_leP (min_le_right _ _)
  have h01 : cU ≤ m.p01 := le_trans hcU_L (min_le_left _ _)
  have h02 : cU ≤ m.p02 := le_trans hcU_L (le_trans (min_le_right _ _) (min_le_left _ _))
  have h03 : cU ≤ m.p03 := le_trans hcU_L (le_trans (min_le_right _ _) (min_le_right _ _))
  have h12 : cU ≤ m.p12 := le_trans hcU_R (min_le_left _ _)
  have h13 : cU ≤ m.p13 := le_trans hcU_R (le_trans (min_le_right _ _) (min_le_left _ _))
  have h23 : cU ≤ m.p23 := le_trans hcU_R (le_trans (min_le_right _ _) (min_le_right _ _))
  dsimp [peelStep, IMeas4Int.toR, iuU34]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, mul_one, mul_neg, sub_zero,
    sub_neg_eq_add]
  exact
    { s0 := hi.s0, s1 := hi.s1, s2 := hi.s2, s3 := hi.s3
      p01 := b_sub h01, p02 := b_sub h02, p03 := b_sub h03
      p12 := b_sub h12, p13 := b_sub h13, p23 := b_sub h23
      a01_2 := b_sa hi.a01_2, a01_3 := b_sa hi.a01_3
      a02_1 := b_sa hi.a02_1, a02_3 := b_sa hi.a02_3
      a03_1 := b_sa hi.a03_1, a03_2 := b_sa hi.a03_2
      a12_0 := b_sa hi.a12_0, a12_3 := b_sa hi.a12_3
      a13_0 := b_sa hi.a13_0, a13_2 := b_sa hi.a13_2
      a23_0 := b_sa hi.a23_0, a23_1 := b_sa hi.a23_1
      i01 := b_iu34 hi.i01, i02 := b_iu34 hi.i02, i03 := b_iu34 hi.i03
      i12 := b_iu34 hi.i12, i13 := b_iu34 hi.i13, i23 := b_iu34 hi.i23
      g01 := b_gu34 hi.g01, g01b := b_gu34 hi.g01b, g02 := b_gu34 hi.g02
      g02b := b_gu34 hi.g02b, g03 := b_gu34 hi.g03, g03b := b_gu34 hi.g03b }

private lemma stage1_u34_dichotomy (m : IMeas4) :
    let minT := min (min m.t0 m.t1) (min m.t2 m.t3)
    let minP := min (min m.p01 (min m.p02 m.p03)) (min m.p12 (min m.p13 m.p23))
    let m1 := peelStep m iuU34.toR (min (max 0 (-minT)) minP)
    (0 ≤ m1.t0 ∧ 0 ≤ m1.t1 ∧ 0 ≤ m1.t2 ∧ 0 ≤ m1.t3) ∨
      m1.p01 = 0 ∨ m1.p02 = 0 ∨ m1.p03 = 0 ∨ m1.p12 = 0 ∨ m1.p13 = 0 ∨ m1.p23 = 0 := by
  intro minT minP m1
  let cU := min (max 0 (-minT)) minP
  rcases le_total (max 0 (-minT)) minP with hle | hge
  · left
    have hc : cU = max 0 (-minT) := min_eq_left hle
    have hge0 : -minT ≤ cU := hc ▸ le_max_right _ _
    have ht0 : -m.t0 ≤ cU :=
      le_trans (neg_le_neg (le_trans (min_le_left _ _) (min_le_left _ _))) hge0
    have ht1 : -m.t1 ≤ cU :=
      le_trans (neg_le_neg (le_trans (min_le_left _ _) (min_le_right _ _))) hge0
    have ht2 : -m.t2 ≤ cU :=
      le_trans (neg_le_neg (le_trans (min_le_right _ _) (min_le_left _ _))) hge0
    have ht3 : -m.t3 ≤ cU :=
      le_trans (neg_le_neg (le_trans (min_le_right _ _) (min_le_right _ _))) hge0
    dsimp [m1, peelStep, IMeas4Int.toR, iuU34]
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, sub_neg_eq_add]
    exact ⟨b_add ht0, b_add ht1, b_add ht2, b_add ht3⟩
  · right
    have hsub : min (min m1.p01 (min m1.p02 m1.p03)) (min m1.p12 (min m1.p13 m1.p23)) = 0 := by
      dsimp [m1, peelStep, IMeas4Int.toR, iuU34]
      simp only [Int.cast_one, mul_one, min_sub_const]
      rw [min_eq_right hge]
      exact sub_self minP
    exact min6_eq_zero hsub

private lemma stage1_to_stage2 {m : IMeas4} (hi : m.IsIng4) : m.toVec ∈ SubspaceRankCone 4 := by
  have hm := imRays_mem
  let minT := min (min m.t0 m.t1) (min m.t2 m.t3)
  let minP := min (min m.p01 (min m.p02 m.p03)) (min m.p12 (min m.p13 m.p23))
  let cU := min (max 0 (-minT)) minP
  let m1 := peelStep m iuU34.toR cU
  have hcU_nn : 0 ≤ cU := le_min (le_max_left _ _)
    (le_min (le_min hi.p01 (le_min hi.p02 hi.p03)) (le_min hi.p12 (le_min hi.p13 hi.p23)))
  have hi1 : m1.IsIng4 := stage1_u34_valid hi (min_le_right _ _)
  refine peelStep_mem hcU_nn hm.u34 ?_
  have zadd : ∀ {p t : ℝ}, p = 0 → 0 ≤ p + t → 0 ≤ t := fun hp h => by rwa [hp, zero_add] at h
  rcases stage1_u34_dichotomy m with ⟨ht0, ht1, ht2, ht3⟩ | h | h | h | h | h | h
  · exact stage1_finish_t_nonneg m1 hi1 ht0 ht1 ht2 ht3
  · exact stage1_peel_p01 m1 hi1 h (zadd h hi1.a01_2) (zadd h hi1.a01_3)
  · exact stage1_peel_p02 m1 hi1 h (zadd h hi1.a02_1) (zadd h hi1.a02_3)
  · exact stage1_peel_p03 m1 hi1 h (zadd h hi1.a03_1) (zadd h hi1.a03_2)
  · exact stage1_peel_p12 m1 hi1 h (zadd h hi1.a12_0) (zadd h hi1.a12_3)
  · exact stage1_peel_p13 m1 hi1 h (zadd h hi1.a13_0) (zadd h hi1.a13_2)
  · exact stage1_peel_p23 m1 hi1 h (zadd h hi1.a23_0) (zadd h hi1.a23_1)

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
    rw [← IMeas4.ofVec_toVec h hpm.empty_eq]
    exact stage1_to_stage2 (ofVec_isIng4 hpm hing)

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
