/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTransposeCrossing.Triality
public import CslibFrontier.Init
import CslibFrontier.Foundations.LinearAlgebra.Matrix.StrictUpperTriangular
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Tactic.Ring

/-!
# Exact All-Field Rank-One Crossing Lower Bound and Tightness

This module establishes the sharp `RA ≤ 1` crossing-rank law for the `d × d` matrix transpose map:

* **All-ring tightness (`hasTransposeSplit_one_choose_two`)**: over every commutative ring `R` and
  every dimension `d`, `HasTransposeSplit R d d 1 (d.choose 2)` holds via the elementary
  skew-symmetric basis `E_{p,q} - E_{q,p}` for `p < q`.
* **All-field lower bound (`choose_two_le_finrank_range_transposeResidual_one`,
  `choose_two_le_of_hasTransposeSplit_le_one`,
  `choose_two_le_of_hasPartialTransposeSplit_le_one`)**: over every field `K` of arbitrary
  characteristic, any elementary residual map `M ↦ Mᵀ - U * M * V` has rank at least `d.choose 2`,
  so `RA ≤ 1` forces `d.choose 2 ≤ RB`.

## Main definitions

* `Cslib.Matrix.PartialTransposeCrossing.skewPairMat`: elementary skew-symmetric matrix
  `E_{p,q} - E_{q,p}`.

## Main results

* `Cslib.Matrix.PartialTransposeCrossing.hasTransposeSplit_one_choose_two`:
  all-ring tightness witness `HasTransposeSplit R d d 1 (d.choose 2)`.
* `Cslib.Matrix.PartialTransposeCrossing.choose_two_le_finrank_range_transposeResidual_one`:
  residual-rank lower bound `d.choose 2 ≤ finrank K (range (M ↦ Mᵀ - U * M * V))`.
* `Cslib.Matrix.PartialTransposeCrossing.choose_two_le_of_hasTransposeSplit_le_one`,
  `Cslib.Matrix.PartialTransposeCrossing.choose_two_le_of_hasPartialTransposeSplit_le_one`:
  exact all-field `RA ≤ 1 → d.choose 2 ≤ RB` lower bounds in transpose-split and partial-transpose
  form.
* `Cslib.Matrix.PartialTransposeCrossing.exact_min_RB_of_RA_one`:
  combined lower bound and attainment showing `d.choose 2` is the exact minimum `RB` at `RA = 1`.

## Implementation notes

The lower bound reduces `U` to a diagonal matrix `P * U * Q = diagonal δ` over an arbitrary field
by combining bases of complementary subspaces (`Win ⊕ ker U` and `range U ⊕ Wout`), then pairs the
conjugated kernel with the `d.choose 2`-dimensional subspace of strictly upper-triangular matrices
(`Matrix.IsStrictUpperTriangular` from
`CslibFrontier/Foundations/LinearAlgebra/Matrix/StrictUpperTriangular.lean`), whose intersection
with `ker (M ↦ Mᵀ - diagonal δ * M * W)` is trivial by inspecting the last nonzero row.
-/

public section

namespace Cslib.Matrix.PartialTransposeCrossing

open Finset
open scoped BigOperators _root_.Matrix

section RankOneLowerBound

/-- Elementary skew-symmetric matrix `E_{p,q} - E_{q,p}`. -/
@[expose] def skewPairMat (R : Type*) [CommRing R] {d : ℕ} (p q : Fin d) :
    Matrix (Fin d) (Fin d) R :=
  Matrix.single p q 1 - Matrix.single q p 1

/-- Number of strictly ordered pairs `(p, q)` in `Fin d × Fin d` is `d.choose 2`. -/
private theorem card_strictPairs_fin (d : ℕ) :
    Fintype.card {pq : Fin d × Fin d // pq.1 < pq.2} = d.choose 2 := by
  let e : {pq : Fin d × Fin d // pq.1 < pq.2} ≃ Σ q : Fin d, Fin q.val :=
    { toFun := fun ⟨⟨p, q⟩, h⟩ => ⟨q, ⟨p.val, h⟩⟩
      invFun := fun ⟨q, p⟩ => ⟨(⟨p.val, lt_trans p.isLt q.isLt⟩, q), p.isLt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id,
    Nat.choose_two_right]

/-- **All-ring tightness witness for `RA = 1`**: for every commutative ring `R` and every `d`,
`HasTransposeSplit R d d 1 (d.choose 2)` holds via `Mᵀ = M - ∑_{p < q} tr(S_{pq}ᵀ M) S_{pq}`. -/
theorem hasTransposeSplit_one_choose_two (R : Type*) [CommRing R] (d : ℕ) :
    HasTransposeSplit R d d 1 (d.choose 2) := by
  classical
  let e : Fin (d.choose 2) ≃ {pq : Fin d × Fin d // pq.1 < pq.2} :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_strictPairs_fin])).symm
  let U : Fin 1 → Matrix (Fin d) (Fin d) R := fun _ => 1
  let V : Fin 1 → Matrix (Fin d) (Fin d) R := fun _ => 1
  let P : Fin (d.choose 2) → Matrix (Fin d) (Fin d) R :=
    fun β => skewPairMat R (e β).val.1 (e β).val.2
  let Q : Fin (d.choose 2) → Matrix (Fin d) (Fin d) R :=
    fun β => -skewPairMat R (e β).val.1 (e β).val.2
  refine ⟨⟨U, V, P, Q, ?_⟩⟩
  rw [transpose_eq_iff_entry]
  intro i i' j j'
  -- Reindex the `Fin (d.choose 2)` sum to strictly ordered pairs `p < q`.
  have hsum : (∑ β : Fin (d.choose 2), P β i j' * Q β j i') =
      ∑ x : {pq : Fin d × Fin d // pq.1 < pq.2},
        skewPairMat R x.val.1 x.val.2 i j' * (-skewPairMat R x.val.1 x.val.2 j i') :=
    Equiv.sum_comp e fun x =>
        skewPairMat R x.val.1 x.val.2 i j' * (-skewPairMat R x.val.1 x.val.2 j i')
  rw [hsum]
  simp only [Finset.univ_unique, Finset.sum_singleton, U, V, Matrix.one_apply]
  have hterm_eq : ∀ (hne : i ≠ j'),
      ((if i = j then (1 : R) else 0) * (if i' = j' then 1 else 0)) +
        ((if j = j' ∧ i' = i then 1 else 0) - (if j = i ∧ i' = j' then 1 else 0)) =
      if i = i' ∧ j = j' then 1 else 0 := by
    intro hne
    by_cases h1 : i = j <;> by_cases h2 : i' = j'
    · subst h1
      subst h2
      have hne1 : ¬ (i = i' ∧ i' = i) := fun h => hne h.1
      have hne2 : ¬ (i = i' ∧ i = i') := fun h => hne h.1
      simp only [↓reduceIte, mul_one, hne1, hne2, and_self]
      ring
    · subst h1
      have h3 : ¬ (i = j' ∧ i' = i) := fun h => hne h.1
      have h4 : ¬ (i = i' ∧ i = j') := fun h => hne h.2
      simp [h2, h3, h4]
    · subst h2
      simp [h1, Ne.symm h1, hne, hne.symm]
    · have hba : ¬ (j = i ∧ i' = j') := fun h => h1 h.1.symm
      simp only [h1, ↓reduceIte, zero_mul, hba, sub_zero, zero_add]
      by_cases h3 : i = i' <;> by_cases h4 : j = j' <;> simp [h3, h4, eq_comm]
  have hite_swap : ∀ (a b c e : Fin d),
      (if a = b ∧ c = e then (1 : R) else 0) = if b = a ∧ e = c then 1 else 0 := by
    intro a b c e
    congr 1
    exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  -- For any off-diagonal `(i, j')`, only the unique unordered pair `{i, j'}` contributes.
  have honly_pair : ∀ (a b : Fin d) (hab : a < b),
      (i = a ∧ j' = b) ∨ (i = b ∧ j' = a) →
      (∑ x : {pq : Fin d × Fin d // pq.1 < pq.2},
        skewPairMat R x.val.1 x.val.2 i j' * (-skewPairMat R x.val.1 x.val.2 j i')) =
        skewPairMat R a b i j' * (-skewPairMat R a b j i') := by
    intro a b hab hor
    refine Finset.sum_eq_single (⟨(a, b), hab⟩ : {pq : Fin d × Fin d // pq.1 < pq.2})
      ?_ (fun h => (h (Finset.mem_univ _)).elim)
    intro ⟨⟨p, q⟩, hpq⟩ _ hne
    have h0 : skewPairMat R p q i j' = 0 := by
      simp only [skewPairMat, Matrix.sub_apply, Matrix.single_apply]
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 : ¬ (p = i ∧ q = j') := fun ⟨h1, h2⟩ => hne (Subtype.ext (Prod.ext h1 h2))
        have h2 : ¬ (q = i ∧ p = j') := fun ⟨h1, h2⟩ => lt_asymm hab (h1 ▸ h2 ▸ hpq)
        simp [h1, h2]
      · have h1 : ¬ (p = i ∧ q = j') := fun ⟨h1, h2⟩ => lt_asymm hab (h1 ▸ h2 ▸ hpq)
        have h2 : ¬ (q = i ∧ p = j') := fun ⟨h1, h2⟩ => hne (Subtype.ext (Prod.ext h2 h1))
        simp [h1, h2]
    rw [h0, zero_mul]
  -- Split by trichotomy on `(i, j')`: upper, diagonal, or lower entry.
  rcases lt_trichotomy i j' with hij | rfl | hji
  · rw [honly_pair i j' hij (Or.inl ⟨rfl, rfl⟩)]
    have hne : i ≠ j' := ne_of_lt hij
    have hs1 : skewPairMat R i j' i j' = 1 := by
      simp only [skewPairMat, Matrix.sub_apply, Matrix.single_apply, and_self, ↓reduceIte,
        hne.symm, false_and, sub_zero]
    have hs2 : -skewPairMat R i j' j i' =
        (if j = j' ∧ i' = i then (1 : R) else 0) - (if j = i ∧ i' = j' then 1 else 0) := by
      simp only [skewPairMat, Matrix.sub_apply, Matrix.single_apply, neg_sub]
      rw [hite_swap j' j i i', hite_swap i j j' i']
    rw [hs1, one_mul, hs2]
    exact hterm_eq hne
  · have hzero : (∑ x : {pq : Fin d × Fin d // pq.1 < pq.2},
        skewPairMat R x.val.1 x.val.2 i i * (-skewPairMat R x.val.1 x.val.2 j i')) = 0 := by
      refine Finset.sum_eq_zero fun ⟨⟨p, q⟩, hpq⟩ _ => ?_
      have h0 : skewPairMat R p q i i = 0 := by
        simp only [skewPairMat, Matrix.sub_apply, Matrix.single_apply]
        have h1 : ¬ (p = i ∧ q = i) := fun ⟨h1, h2⟩ => (ne_of_lt hpq) (h1.trans h2.symm)
        have h2 : ¬ (q = i ∧ p = i) := fun ⟨h1, h2⟩ => (ne_of_lt hpq) (h2.trans h1.symm)
        simp [h1, h2]
      rw [h0, zero_mul]
    rw [hzero, add_zero]
    by_cases h1 : i = j <;> by_cases h2 : i' = i <;> simp [h1, h2, eq_comm]
  · rw [honly_pair j' i hji (Or.inr ⟨rfl, rfl⟩)]
    have hne : j' ≠ i := ne_of_lt hji
    have hs1 : skewPairMat R j' i i j' = -1 := by
      simp only [skewPairMat, Matrix.sub_apply, Matrix.single_apply, and_self, ↓reduceIte,
        hne, false_and, zero_sub]
    have hs2 : (-1 : R) * (-skewPairMat R j' i j i') =
        (if j = j' ∧ i' = i then (1 : R) else 0) - (if j = i ∧ i' = j' then 1 else 0) := by
      simp only [skewPairMat, Matrix.sub_apply, Matrix.single_apply, neg_mul, one_mul, neg_neg]
      rw [hite_swap j' j i i', hite_swap i j j' i']
    rw [hs1, hs2]
    exact hterm_eq hne.symm

/-- Submodule of strictly upper-triangular `d × d` matrices over `K`. -/
private def strictUpperSubmodule (K : Type*) [Field K] (d : ℕ) :
    Submodule K (Matrix (Fin d) (Fin d) K) where
  carrier := {M | M.IsStrictUpperTriangular}
  add_mem' hA hB := hA.add hB
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ hA _ _ hij := by
    simp only [Matrix.smul_apply, hA hij, smul_zero]

/-- The strictly upper-triangular subspace has dimension `d.choose 2`. -/
private theorem finrank_strictUpperSubmodule (K : Type*) [Field K] (d : ℕ) :
    Module.finrank K (strictUpperSubmodule K d) = d.choose 2 := by
  classical
  let e : {pq : Fin d × Fin d // pq.1 < pq.2} → strictUpperSubmodule K d :=
    fun x => ⟨Matrix.single x.val.1 x.val.2 1, fun i j hij => by
      simp only [Matrix.single_apply]
      split_ifs with h
      · exact (hij (h.1.symm ▸ h.2.symm ▸ x.property)).elim
      · rfl⟩
  -- The matrix units `E_{p, q}` (`p < q`) are linearly independent.
  have hli : LinearIndependent K e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    have h0 := congrArg (fun M : Matrix (Fin d) (Fin d) K => M x.val.1 x.val.2)
      (congrArg Subtype.val hc)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] at h0
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, e,
      Matrix.single_apply] at h0
    have hsingle : (∑ y : {pq : Fin d × Fin d // pq.1 < pq.2},
        c y * if y.val.1 = x.val.1 ∧ y.val.2 = x.val.2 then (1 : K) else 0) = c x := by
      rw [Finset.sum_eq_single x]
      · simp only [and_self, ↓reduceIte, mul_one]
      · intro y _ hy
        have hne : ¬ (y.val.1 = x.val.1 ∧ y.val.2 = x.val.2) :=
          fun ⟨h1, h2⟩ => hy (Subtype.ext (Prod.ext h1 h2))
        simp only [hne, ↓reduceIte, mul_zero]
      · exact fun hx => (hx (Finset.mem_univ _)).elim
    exact hsingle.symm.trans h0
  -- Every strictly upper-triangular matrix expands in the basis `E_{p, q}`.
  have hspan : ⊤ ≤ Submodule.span K (Set.range e) := by
    intro ⟨M, hM⟩ _
    have hEq : (⟨M, hM⟩ : strictUpperSubmodule K d) =
        ∑ x : {pq : Fin d × Fin d // pq.1 < pq.2}, M x.val.1 x.val.2 • e x := by
      apply Subtype.ext
      ext i j
      simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, e, Matrix.single_apply]
      by_cases hij : i < j
      · symm
        rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
        · simp only [and_self, ↓reduceIte, mul_one]
        · intro y _ hy
          have hne : ¬ (y.val.1 = i ∧ y.val.2 = j) :=
            fun ⟨h1, h2⟩ => hy (Subtype.ext (Prod.ext h1 h2))
          simp only [hne, ↓reduceIte, mul_zero]
        · exact fun h => (h (Finset.mem_univ _)).elim
      · rw [hM hij]
        symm
        refine Finset.sum_eq_zero fun y _ => ?_
        have hne : ¬ (y.val.1 = i ∧ y.val.2 = j) := by
          rintro ⟨rfl, rfl⟩
          exact hij y.property
        simp only [hne, ↓reduceIte, mul_zero]
    rw [hEq]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  let b := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis b, card_strictPairs_fin]

/-- For any diagonal `D` and matrix `W`, `{M | Mᵀ = D * M * W}` has trivial intersection with
the strictly upper-triangular matrices. -/
private theorem inf_strictUpperSubmodule_eq_bot {K : Type*} [Field K] {d : ℕ}
    (δ : Fin d → K) (W : Matrix (Fin d) (Fin d) K) :
    LinearMap.ker (transposeResidual (fun _ : Fin 1 => Matrix.diagonal δ) (fun _ : Fin 1 => W)) ⊓
      strictUpperSubmodule K d = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  rintro M ⟨hker, htri⟩
  by_contra hne
  have hS : Mᵀ = Matrix.diagonal δ * M * W := by
    have hker' : M ∈ LinearMap.ker
        (transposeResidual (fun _ : Fin 1 => Matrix.diagonal δ) (fun _ : Fin 1 => W)) := hker
    rw [LinearMap.mem_ker, transposeResidual_apply, Finset.univ_unique, Finset.sum_singleton,
      sub_eq_zero] at hker'
    exact hker'
  -- Pick the largest row index `p₀` with a nonzero entry `M p₀ q₀ ≠ 0`.
  let rows : Finset (Fin d) := Finset.univ.filter fun i => ∃ j : Fin d, M i j ≠ 0
  have hrows : rows.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hne (Matrix.ext fun i j => ?_)
    by_contra hij
    have hi : i ∈ rows := Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hij⟩
    rw [hemp] at hi
    exact Finset.notMem_empty i hi
  let p₀ := rows.max' hrows
  obtain ⟨q₀, hq₀⟩ := (Finset.mem_filter.mp (Finset.max'_mem rows hrows)).2
  have hpq : p₀ < q₀ := by_contra fun hnot => hq₀ (htri hnot)
  -- Since `p₀ < q₀` and `p₀` is maximal in `rows`, row `q₀` of `M` is identically zero.
  have hrow0 : ∀ k : Fin d, M q₀ k = 0 := by
    intro k
    by_contra hk
    have hqmem : q₀ ∈ rows := Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, k, hk⟩
    exact not_le_of_gt hpq (Finset.le_max' rows q₀ hqmem)
  -- Evaluating `Mᵀ = diagonal δ * M * W` at `(q₀, p₀)` forces `M p₀ q₀ = 0`, contradiction.
  have hentry := congrArg (fun N : Matrix (Fin d) (Fin d) K => N q₀ p₀) hS
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply] at hentry
  have hrhs : ∑ x : Fin d, (∑ l : Fin d, (if q₀ = l then δ q₀ else 0) * M l x) * W x p₀ = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hinner : ∑ l : Fin d, (if q₀ = l then δ q₀ else 0) * M l x = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : q₀ = l
      · subst hl
        simp only [↓reduceIte, hrow0 x, mul_zero]
      · simp only [hl, ↓reduceIte, zero_mul]
    rw [hinner, zero_mul]
  rw [hrhs] at hentry
  exact hq₀ hentry

/-- Combining linearly independent families inside disjoint submodules produces a linearly
independent family on the disjoint union of their index sets. -/
private theorem linearIndependent_sum_elim_of_disjoint {K V ι₁ ι₂ : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Finite ι₁] [Finite ι₂]
    {S₁ S₂ : Submodule K V} (hdisj : S₁ ⊓ S₂ = ⊥)
    {v₁ : ι₁ → V} {v₂ : ι₂ → V}
    (hmem₁ : ∀ i, v₁ i ∈ S₁) (hmem₂ : ∀ j, v₂ j ∈ S₂)
    (hli₁ : LinearIndependent K v₁) (hli₂ : LinearIndependent K v₂) :
    LinearIndependent K (Sum.elim v₁ v₂) := by
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr] at hc
  have h1 : (∑ i : ι₁, c (Sum.inl i) • v₁ i) ∈ S₁ :=
    Submodule.sum_mem _ fun i _ => S₁.smul_mem _ (hmem₁ i)
  have h2 : (∑ j : ι₂, c (Sum.inr j) • v₂ j) ∈ S₂ :=
    Submodule.sum_mem _ fun j _ => S₂.smul_mem _ (hmem₂ j)
  have h1_zero : (∑ i : ι₁, c (Sum.inl i) • v₁ i) = 0 := by
    have hneg := eq_neg_of_add_eq_zero_left hc
    have hmem : (∑ i : ι₁, c (Sum.inl i) • v₁ i) ∈ S₁ ⊓ S₂ := ⟨h1, hneg ▸ S₂.neg_mem h2⟩
    rwa [hdisj, Submodule.mem_bot] at hmem
  have h2_zero : (∑ j : ι₂, c (Sum.inr j) • v₂ j) = 0 := by
    rwa [h1_zero, zero_add] at hc
  rintro (i | j)
  · exact (Fintype.linearIndependent_iff.mp hli₁) (fun i => c (Sum.inl i)) h1_zero i
  · exact (Fintype.linearIndependent_iff.mp hli₂) (fun j => c (Sum.inr j)) h2_zero j

/-- Every square matrix `U` over a field is equivalent via invertible `P, Q` (`IsUnit det`) to a
diagonal matrix `diagonal δ`: `P * U * Q = diagonal δ`. -/
private theorem exists_isUnit_mul_mul_eq_diagonal {K : Type*} [Field K] {d : ℕ}
    (U : Matrix (Fin d) (Fin d) K) :
    ∃ (P Q : Matrix (Fin d) (Fin d) K) (δ : Fin d → K),
      IsUnit P.det ∧ IsUnit Q.det ∧ P * U * Q = Matrix.diagonal δ := by
  classical
  -- Choose complements `Win` to `ker U` and `Wout` to `range U`.
  obtain ⟨Win, hWin⟩ := Submodule.exists_isCompl (LinearMap.ker U.mulVecLin)
  obtain ⟨Wout, hWout⟩ := Submodule.exists_isCompl (LinearMap.range U.mulVecLin)
  have hfin_in : Module.finrank K Win + Module.finrank K (LinearMap.ker U.mulVecLin) = d := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Win (LinearMap.ker U.mulVecLin)
    rw [hWin.symm.sup_eq_top, hWin.symm.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at h
    exact h.symm
  have hfin_rng : Module.finrank K (LinearMap.range U.mulVecLin) = Module.finrank K Win := by
    have h := LinearMap.finrank_range_add_finrank_ker U.mulVecLin
    rw [Module.finrank_fin_fun] at h
    omega
  have hfin_out : Module.finrank K Win + Module.finrank K Wout = d := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range U.mulVecLin) Wout
    rw [hWout.sup_eq_top, hWout.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun, hfin_rng] at h
    exact h.symm
  -- Assemble adapted domain and codomain bases `Bin` and `Bout` sending `bWin i` to `U (bWin i)`.
  set r := Module.finrank K Win
  set k := Module.finrank K (LinearMap.ker U.mulVecLin)
  set w := Module.finrank K Wout
  set bWin := Module.finBasis K Win
  set bKer := Module.finBasis K (LinearMap.ker U.mulVecLin)
  set bWout := Module.finBasis K Wout
  have hker_restrict : LinearMap.ker (U.mulVecLin.comp Win.subtype) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ hfx
    have hmem : x ∈ Win ⊓ LinearMap.ker U.mulVecLin := ⟨hx, hfx⟩
    rw [hWin.symm.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  set vIn : Fin r ⊕ Fin k → (Fin d → K) :=
    Sum.elim (fun i => (bWin i : Fin d → K)) (fun j => (bKer j : Fin d → K))
  set vOut : Fin r ⊕ Fin w → (Fin d → K) :=
    Sum.elim (fun i => U.mulVecLin (bWin i : Fin d → K)) (fun j => (bWout j : Fin d → K))
  have hli_in : LinearIndependent K vIn :=
    linearIndependent_sum_elim_of_disjoint hWin.symm.inf_eq_bot
      (fun i => (bWin i).property) (fun j => (bKer j).property)
      (bWin.linearIndependent.map' Win.subtype Win.ker_subtype)
      (bKer.linearIndependent.map' (LinearMap.ker U.mulVecLin).subtype
        (LinearMap.ker U.mulVecLin).ker_subtype)
  have hli_out : LinearIndependent K vOut :=
    linearIndependent_sum_elim_of_disjoint hWout.inf_eq_bot
      (fun i => LinearMap.mem_range_self U.mulVecLin _) (fun j => (bWout j).property)
      (bWin.linearIndependent.map' (U.mulVecLin.comp Win.subtype) hker_restrict)
      (bWout.linearIndependent.map' Wout.subtype Wout.ker_subtype)
  have hspan_of_sum : ∀ {m : ℕ} {v : Fin r ⊕ Fin m → (Fin d → K)},
      LinearIndependent K v → r + m = d → ⊤ ≤ Submodule.span K (Set.range v) := by
    intro m v hli hrm
    have hcard : Module.finrank K (Submodule.span K (Set.range v)) =
        Module.finrank K (Fin d → K) := by
      rw [finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        Module.finrank_fin_fun, hrm]
    exact (Submodule.eq_top_of_finrank_eq hcard).ge
  set eIn : Fin r ⊕ Fin k ≃ Fin d := finSumFinEquiv.trans (finCongr hfin_in)
  set eOut : Fin r ⊕ Fin w ≃ Fin d := finSumFinEquiv.trans (finCongr hfin_out)
  set Bin : Module.Basis (Fin d) K (Fin d → K) :=
    (Module.Basis.mk hli_in (hspan_of_sum hli_in hfin_in)).reindex eIn
  set Bout : Module.Basis (Fin d) K (Fin d → K) :=
    (Module.Basis.mk hli_out (hspan_of_sum hli_out hfin_out)).reindex eOut
  -- Read change-of-basis matrices `Q` and `P = Pinv⁻¹` and check `U * Q = Pinv * diagonal δ`.
  set Q : Matrix (Fin d) (Fin d) K := (Pi.basisFun K (Fin d)).toMatrix Bin
  set Pinv : Matrix (Fin d) (Fin d) K := (Pi.basisFun K (Fin d)).toMatrix Bout
  have hQ_unit : IsUnit Q.det :=
    Matrix.isUnit_det_of_left_inverse (B := Bin.toMatrix (Pi.basisFun K (Fin d)))
      (Module.Basis.toMatrix_mul_toMatrix_flip Bin (Pi.basisFun K (Fin d)))
  have hPinv_unit : IsUnit Pinv.det :=
    Matrix.isUnit_det_of_left_inverse (B := Bout.toMatrix (Pi.basisFun K (Fin d)))
      (Module.Basis.toMatrix_mul_toMatrix_flip Bout (Pi.basisFun K (Fin d)))
  have hP_unit : IsUnit Pinv⁻¹.det := Matrix.det_nonsing_inv Pinv ▸ hPinv_unit.ringInverse
  set δ : Fin d → K := fun j => if (j : ℕ) < r then 1 else 0
  refine ⟨Pinv⁻¹, Q, δ, hP_unit, hQ_unit, ?_⟩
  have hUQ : U * Q = Pinv * Matrix.diagonal δ := by
    ext i j
    have hcolQ : (U * Q) i j = (U.mulVecLin (Bin j)) i := by
      simp [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply]
    have hcolP : (Pinv * Matrix.diagonal δ) i j = δ j * (Bout j) i := by
      simp [Pinv, Matrix.mul_diagonal, Module.Basis.toMatrix_apply, mul_comm]
    rw [hcolQ, hcolP]
    by_cases hj : (j : ℕ) < r
    · have hje1 : eIn.symm j = Sum.inl ⟨j.val, hj⟩ :=
        eIn.symm_apply_eq.mpr (by
          simp only [eIn, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply]
          exact Fin.ext rfl)
      have hje2 : eOut.symm j = Sum.inl ⟨j.val, hj⟩ :=
        eOut.symm_apply_eq.mpr (by
          simp only [eOut, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply]
          exact Fin.ext rfl)
      simp only [Bin, Bout, Module.Basis.reindex_apply, hje1, hje2, Module.Basis.coe_mk]
      simp only [vIn, vOut, Sum.elim_inl, δ, hj, ↓reduceIte, one_mul]
    · have hjk : j.val - r < k := by omega
      have hje1 : eIn.symm j = Sum.inr ⟨j.val - r, hjk⟩ :=
        eIn.symm_apply_eq.mpr (by
          simp only [eIn, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply]
          exact Fin.ext (Nat.add_sub_of_le (le_of_not_gt hj)).symm)
      have hf0 : U.mulVecLin (Bin j) = 0 := by
        simp only [Bin, Module.Basis.reindex_apply, hje1, Module.Basis.coe_mk, vIn, Sum.elim_inr]
        exact LinearMap.mem_ker.mp (bKer ⟨j.val - r, hjk⟩).property
      simp only [hf0, Pi.zero_apply, δ, hj, ↓reduceIte, zero_mul]
  rw [Matrix.mul_assoc, hUQ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPinv_unit,
    Matrix.one_mul]

section FieldLowerBounds

variable {K : Type*} [Field K] {d RA RB : ℕ}

/-- **All-field `RA = 1` residual rank lower bound**: for every field `K`, every `d : ℕ`, and
every `U, V : Matrix (Fin d) (Fin d) K`, the linear map `M ↦ Mᵀ - U * M * V` has rank at
least `d.choose 2`. -/
theorem choose_two_le_finrank_range_transposeResidual_one
    (U V : Matrix (Fin d) (Fin d) K) :
    d.choose 2 ≤ Module.finrank K
      (LinearMap.range (transposeResidual (fun _ : Fin 1 => U) (fun _ : Fin 1 => V))) := by
  classical
  -- Reduce `U` to a diagonal matrix `P * U * Q = diagonal δ`.
  obtain ⟨P, Q, δ, hP, hQ, hPUQ⟩ := exists_isUnit_mul_mul_eq_diagonal U
  have hPinv : IsUnit P⁻¹.det := Matrix.det_nonsing_inv P ▸ hP.ringInverse
  have hQt : IsUnit Qᵀ.det := (Matrix.det_transpose Q).symm ▸ hQ
  have hPinvt : IsUnit P⁻¹ᵀ.det := (Matrix.det_transpose P⁻¹).symm ▸ hPinv
  set W : Matrix (Fin d) (Fin d) K := P⁻¹ᵀ * V * (Qᵀ)⁻¹
  -- Conjugate the domain by `M' ↦ Q * M' * P⁻¹ᵀ` to transfer `ker L` to the diagonalized `ker L'`.
  let Φ : Matrix (Fin d) (Fin d) K ≃ₗ[K] Matrix (Fin d) (Fin d) K :=
    { toFun := fun M' => Q * M' * P⁻¹ᵀ
      invFun := fun M => Q⁻¹ * M * (P⁻¹ᵀ)⁻¹
      map_add' := fun A B => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
      left_inv := fun M' => by
        calc Q⁻¹ * (Q * M' * P⁻¹ᵀ) * (P⁻¹ᵀ)⁻¹
            = (Q⁻¹ * Q) * M' * (P⁻¹ᵀ * (P⁻¹ᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
          _ = M' := by
              rw [Matrix.nonsing_inv_mul _ hQ, Matrix.mul_nonsing_inv _ hPinvt,
                Matrix.one_mul, Matrix.mul_one]
      right_inv := fun M => by
        calc Q * (Q⁻¹ * M * (P⁻¹ᵀ)⁻¹) * P⁻¹ᵀ
            = (Q * Q⁻¹) * M * ((P⁻¹ᵀ)⁻¹ * P⁻¹ᵀ) := by simp only [Matrix.mul_assoc]
          _ = M := by
              rw [Matrix.mul_nonsing_inv _ hQ, Matrix.nonsing_inv_mul _ hPinvt,
                Matrix.one_mul, Matrix.mul_one] }
  set L := transposeResidual (fun _ : Fin 1 => U) (fun _ : Fin 1 => V)
  set L' := transposeResidual (fun _ : Fin 1 => Matrix.diagonal δ) (fun _ : Fin 1 => W)
  have hker_eq : ∀ M' : Matrix (Fin d) (Fin d) K,
      Φ M' ∈ LinearMap.ker L ↔ M' ∈ LinearMap.ker L' := by
    intro M'
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    simp only [L, L', transposeResidual_apply, Finset.univ_unique, Finset.sum_singleton,
      sub_eq_zero]
    dsimp only [Φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hUQ : U * Q = P⁻¹ * Matrix.diagonal δ := by
      calc U * Q = P⁻¹ * (P * U * Q) := by
            simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
        _ = P⁻¹ * Matrix.diagonal δ := by rw [hPUQ]
    constructor
    · intro h
      have h1 : P⁻¹ * M'ᵀ * Qᵀ = P⁻¹ * (Matrix.diagonal δ * M' * P⁻¹ᵀ * V) := by
        calc P⁻¹ * M'ᵀ * Qᵀ = (Q * M' * P⁻¹ᵀ)ᵀ := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          _ = U * (Q * M' * P⁻¹ᵀ) * V := h
          _ = (U * Q) * M' * P⁻¹ᵀ * V := by simp only [Matrix.mul_assoc]
          _ = P⁻¹ * (Matrix.diagonal δ * M' * P⁻¹ᵀ * V) := by
              rw [hUQ]
              simp only [Matrix.mul_assoc]
      have h2 := congrArg (fun X => P * X * (Qᵀ)⁻¹) h1
      have hl : P * (P⁻¹ * M'ᵀ * Qᵀ) * (Qᵀ)⁻¹ = M'ᵀ := by
        calc P * (P⁻¹ * M'ᵀ * Qᵀ) * (Qᵀ)⁻¹
            = (P * P⁻¹) * M'ᵀ * (Qᵀ * (Qᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
          _ = M'ᵀ := by
              rw [Matrix.mul_nonsing_inv _ hP, Matrix.mul_nonsing_inv _ hQt,
                Matrix.one_mul, Matrix.mul_one]
      have hr : P * (P⁻¹ * (Matrix.diagonal δ * M' * P⁻¹ᵀ * V)) * (Qᵀ)⁻¹ =
          Matrix.diagonal δ * M' * W := by
        calc P * (P⁻¹ * (Matrix.diagonal δ * M' * P⁻¹ᵀ * V)) * (Qᵀ)⁻¹
            = (P * P⁻¹) * (Matrix.diagonal δ * M' * (P⁻¹ᵀ * V * (Qᵀ)⁻¹)) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal δ * M' * W := by
                rw [Matrix.mul_nonsing_inv _ hP, Matrix.one_mul]
      exact hl.symm.trans (h2.trans hr)
    · intro h
      calc (Q * M' * P⁻¹ᵀ)ᵀ
          = P⁻¹ * M'ᵀ * Qᵀ := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = P⁻¹ * (Matrix.diagonal δ * M' * W) * Qᵀ := by rw [h]
        _ = (P⁻¹ * Matrix.diagonal δ) * M' * P⁻¹ᵀ * V * ((Qᵀ)⁻¹ * Qᵀ) := by
              simp only [W, Matrix.mul_assoc]
        _ = (U * Q) * M' * P⁻¹ᵀ * V := by
              rw [hUQ, Matrix.nonsing_inv_mul _ hQt, Matrix.mul_one]
        _ = U * (Q * M' * P⁻¹ᵀ) * V := by simp only [Matrix.mul_assoc]
  -- Deduce `finrank (ker L) = finrank (ker L')` and apply rank-nullity against `strictUpper`.
  have hker_dim : Module.finrank K (LinearMap.ker L) = Module.finrank K (LinearMap.ker L') := by
    let eKer : LinearMap.ker L' ≃ₗ[K] LinearMap.ker L :=
      { toFun := fun x => ⟨Φ x.val, (hker_eq x.val).mpr x.property⟩
        invFun := fun y => ⟨Φ.symm y.val, (hker_eq (Φ.symm y.val)).mp (by
          rw [Φ.apply_symm_apply]
          exact y.property)⟩
        map_add' := fun a b => Subtype.ext (Φ.map_add a.val b.val)
        map_smul' := fun c a => Subtype.ext (Φ.map_smul c a.val)
        left_inv := fun x => Subtype.ext (Φ.symm_apply_apply x.val)
        right_inv := fun y => Subtype.ext (Φ.apply_symm_apply y.val) }
    exact eKer.finrank_eq.symm
  have hsum_inf := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker L')
    (strictUpperSubmodule K d)
  rw [inf_strictUpperSubmodule_eq_bot δ W, finrank_bot, add_zero,
    finrank_strictUpperSubmodule] at hsum_inf
  have hle_total : Module.finrank K (LinearMap.ker L') + d.choose 2 ≤
      Module.finrank K (Matrix (Fin d) (Fin d) K) :=
    hsum_inf ▸ Submodule.finrank_le _
  have hrn : Module.finrank K (LinearMap.range L) + Module.finrank K (LinearMap.ker L') =
      Module.finrank K (Matrix (Fin d) (Fin d) K) := by
    rw [← hker_dim]
    exact LinearMap.finrank_range_add_finrank_ker L
  change d.choose 2 ≤ Module.finrank K (LinearMap.range L)
  omega

/-- **Exact all-field `RA ≤ 1` lower bound** (transpose-split form): over every field `K`,
if `HasTransposeSplit K d d RA RB` holds with `RA ≤ 1`, then `d.choose 2 ≤ RB`. -/
theorem choose_two_le_of_hasTransposeSplit_le_one
    (hRA : RA ≤ 1) (h : HasTransposeSplit K d d RA RB) : d.choose 2 ≤ RB := by
  rw [hasTransposeSplit_iff_exists_residual_finrank_le] at h
  obtain ⟨U, V, hRB⟩ := h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hRA with rfl | rfl
  · have htr : transposeResidual U V =
        transposeResidual (fun _ : Fin 1 => (0 : Matrix (Fin d) (Fin d) K))
          (fun _ : Fin 1 => 0) := by
      ext M i j
      simp [transposeResidual_apply]
    rw [htr] at hRB
    exact (choose_two_le_finrank_range_transposeResidual_one 0 0).trans hRB
  · have hUV : transposeResidual U V =
        transposeResidual (fun _ : Fin 1 => U 0) (fun _ : Fin 1 => V 0) := by
      ext M i j
      simp [transposeResidual_apply, Fin.default_eq_zero]
    rw [hUV] at hRB
    exact (choose_two_le_finrank_range_transposeResidual_one (U 0) (V 0)).trans hRB

/-- **Exact all-field `RA ≤ 1` lower bound** (partial-transpose form): over every field `K`,
if `X + partialTransposeRight Y = 1` with `X.rank ≤ 1` and `Y.rank ≤ RB`, then
`d.choose 2 ≤ RB`. -/
theorem choose_two_le_of_hasPartialTransposeSplit_le_one
    (hRA : RA ≤ 1) (h : HasPartialTransposeSplit K d d RA RB) : d.choose 2 ≤ RB :=
  choose_two_le_of_hasTransposeSplit_le_one hRA
    (hasPartialTransposeSplit_iff_hasTransposeSplit.mp h)

end FieldLowerBounds

/-- At `RA = 1`, `d.choose 2` is the exact minimum value of `RB` over every field `K`. -/
theorem exact_min_RB_of_RA_one (K : Type*) [Field K] (d : ℕ) :
    (∀ RB, HasTransposeSplit K d d 1 RB → d.choose 2 ≤ RB) ∧
      HasTransposeSplit K d d 1 (d.choose 2) :=
  ⟨fun _ h => choose_two_le_of_hasTransposeSplit_le_one le_rfl h,
    hasTransposeSplit_one_choose_two K d⟩

end RankOneLowerBound

end Cslib.Matrix.PartialTransposeCrossing
