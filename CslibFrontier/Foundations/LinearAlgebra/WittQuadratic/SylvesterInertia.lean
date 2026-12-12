/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.WittQuadratic.Basic
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Lattice.Nat

import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# J. J. Sylvester's (1852) Law of Inertia Over All Linearly Ordered Fields

Bridges Mathlib's `Mathlib.LinearAlgebra.QuadraticForm.Signature` (`sigPos`, `sigNeg`) to concrete
matrix congruence `posInertia A + negInertia A = A.rank` over arbitrary linearly ordered fields
(including non-Archimedean ordered fields, with zero `Real`/`Complex` imports), establishes the
Euclidean-field congruence classification (`IsMatCongruent A B ↔ posInertia A = posInertia B ∧
negInertia A = negInertia B`), and proves rational non-congruence (`diag(1) ≄ diag(2)`) and
universal infinitesimal hyperbolic signature `!![ε, 1; 1, 0]`.

## Main definitions

* `Cslib.LinearAlgebra.WittAndCartanDieudonne.IsPosDefSubspace`: strictly positive-definite
  subspace predicate (`0 < symmQuad A x` for nonzero `x ∈ W`).
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.IsNegDefSubspace`: strictly negative-definite
  subspace predicate (`symmQuad A x < 0` for nonzero `x ∈ W`).
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.posInertia`: maximal dimension of a strictly
  positive-definite subspace.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.negInertia`: maximal dimension of a strictly
  negative-definite subspace.

## Main results

* `Cslib.LinearAlgebra.WittAndCartanDieudonne.sylvester_law_of_inertia`: positive and negative
  diagonal counts equal `posInertia A` and `negInertia A`, both are attained by subspaces, and
  `posInertia A + negInertia A = A.rank`.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.isMatCongruent_iff_inertia_of_pos_isSquare`:
  complete congruence classification over every Euclidean linearly ordered field.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.rat_noncongruent_witness_and_infinitesimal_inertia`:
  rational witness `diag(1) ≄ diag(2)` with equal inertia `(1, 0)` and universal infinitesimal
  hyperbolic signature `!![ε, 1; 1, 0]` (`(1, 1)` for every `0 < ε`).

## Implementation notes

* `isMatCongruent_iff_inertia_of_pos_isSquare` is factored into two standalone steps:
  `exists_unit_diag_of_pos_isSquare` (scaling diagonal entries into `{1, -1, 0}`) and
  `perm_of_same_sign_counts` (matching the three sign fibers via a permutation).
* All ordered-field proofs avoid `Real` and `Complex` completely (`assert_not_exists Real`,
  `assert_not_exists Complex`).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.LinearAlgebra.WittAndCartanDieudonne

universe u

section InertiaDefs

variable {K : Type u} [Field K] [LinearOrder K] {n : ℕ}

/-- A subspace `W` is strictly positive-definite for `A` when `0 < symmQuad A x` for every
nonzero `x ∈ W`. -/
@[expose] def IsPosDefSubspace (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K (Fin n → K)) : Prop :=
  ∀ x ∈ W, x ≠ 0 → 0 < symmQuad A x

/-- A subspace `W` is strictly negative-definite for `A` when `symmQuad A x < 0` for every
nonzero `x ∈ W`. -/
@[expose] def IsNegDefSubspace (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K (Fin n → K)) : Prop :=
  ∀ x ∈ W, x ≠ 0 → symmQuad A x < 0

/-- Positive index of inertia of `A`: maximum dimension of a strictly positive-definite
subspace. -/
@[expose] noncomputable def posInertia (A : Matrix (Fin n) (Fin n) K) : ℕ :=
  sSup {d : ℕ | ∃ W : Submodule K (Fin n → K), IsPosDefSubspace A W ∧ Module.finrank K W = d}

/-- Negative index of inertia of `A`: maximum dimension of a strictly negative-definite
subspace. -/
@[expose] noncomputable def negInertia (A : Matrix (Fin n) (Fin n) K) : ℕ :=
  sSup {d : ℕ | ∃ W : Submodule K (Fin n → K), IsNegDefSubspace A W ∧ Module.finrank K W = d}

private theorem posDef_restrict_iff (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K (Fin n → K)) :
    (((Matrix.toBilin' A).toQuadraticMap).restrict W).PosDef ↔ IsPosDefSubspace A W := by
  constructor
  · intro h x hx hne
    have hpos := h ⟨x, hx⟩ (by simpa [Submodule.mk_eq_zero] using hne)
    simpa [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toBilin'_apply', symmQuad, symmPair] using hpos
  · intro h ⟨x, hx⟩ hne
    have hne' : x ≠ 0 := fun h0 => hne (Subtype.ext h0)
    simpa [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toBilin'_apply', symmQuad, symmPair] using h x hx hne'

private theorem negDef_restrict_iff [IsStrictOrderedRing K] (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K (Fin n → K)) :
    ((-((Matrix.toBilin' A).toQuadraticMap)).restrict W).PosDef ↔ IsNegDefSubspace A W := by
  constructor
  · intro h x hx hne
    have h0 := h ⟨x, hx⟩ (by simpa [Submodule.mk_eq_zero] using hne)
    simp only [QuadraticMap.restrict_apply, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toBilin'_apply'] at h0
    exact neg_pos.mp h0
  · intro h ⟨x, hx⟩ hne
    have hne' : x ≠ 0 := fun h0 => hne (Subtype.ext h0)
    simp only [QuadraticMap.restrict_apply, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toBilin'_apply']
    exact neg_pos.mpr (h x hx hne')

private theorem posInertia_eq_sigPos (A : Matrix (Fin n) (Fin n) K) :
    posInertia A = sigPos ((Matrix.toBilin' A).toQuadraticMap) := by
  unfold posInertia
  have hset : {d : ℕ | ∃ W : Submodule K (Fin n → K),
      IsPosDefSubspace A W ∧ Module.finrank K W = d} =
      {r : ℕ | ∃ W : Submodule K (Fin n → K),
        Module.finrank K W = r ∧ (((Matrix.toBilin' A).toQuadraticMap).restrict W).PosDef} := by
    ext d
    simp only [Set.mem_ofPred_eq, posDef_restrict_iff, and_comm]
  rw [hset]
  exact (sigPos_isGreatest ((Matrix.toBilin' A).toQuadraticMap)).csSup_eq

private theorem negInertia_eq_sigNeg [IsStrictOrderedRing K] (A : Matrix (Fin n) (Fin n) K) :
    negInertia A = sigNeg ((Matrix.toBilin' A).toQuadraticMap) := by
  unfold negInertia
  have hset : {d : ℕ | ∃ W : Submodule K (Fin n → K),
      IsNegDefSubspace A W ∧ Module.finrank K W = d} =
      {r : ℕ | ∃ W : Submodule K (Fin n → K),
        Module.finrank K W = r ∧ ((-((Matrix.toBilin' A).toQuadraticMap)).restrict W).PosDef} := by
    ext d
    simp only [Set.mem_ofPred_eq, negDef_restrict_iff, and_comm]
  rw [hset]
  exact (sigNeg_isGreatest ((Matrix.toBilin' A).toQuadraticMap)).csSup_eq

end InertiaDefs

section SylvesterTheorems

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **J. J. Sylvester's (1852) Law of Inertia** over every linearly ordered field: positive and
negative diagonal entry counts equal `posInertia A` and `negInertia A`, both are attained by
subspaces, and they sum to `A.rank`. -/
theorem sylvester_law_of_inertia {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    {d : Fin n → K} (hd : IsMatCongruent A (Matrix.diagonal d)) :
    (Finset.univ.filter fun i : Fin n => 0 < d i).card = posInertia A ∧
    (Finset.univ.filter fun i : Fin n => d i < 0).card = negInertia A ∧
    posInertia A + negInertia A = A.rank ∧
    (∃ W : Submodule K (Fin n → K), IsPosDefSubspace A W ∧ Module.finrank K W = posInertia A) ∧
    (∃ W : Submodule K (Fin n → K), IsNegDefSubspace A W ∧ Module.finrank K W = negInertia A) := by
  rcases hd with ⟨P, hPdet, hPeq⟩
  let Q : QuadraticForm K (Fin n → K) := (Matrix.toBilin' A).toQuadraticMap
  let L : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    Matrix.toLin'OfInv (Matrix.nonsing_inv_mul P hPdet) (Matrix.mul_nonsing_inv P hPdet)
  let iso : QuadraticMap.IsometryEquiv (QuadraticMap.weightedSumSquares K d) Q :=
    { toLinearEquiv := L
      map_app' := fun x => by
        change Q (L x) = QuadraticMap.weightedSumSquares K d x
        have hQx : Q (L x) = symmQuad A (P.mulVec x) := by
          have hLx : L x = P.mulVec x := rfl
          simp [Q, hLx, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply',
            symmQuad, symmPair]
        rw [hQx, ← symmQuad_conj, hPeq, QuadraticMap.weightedSumSquares_apply]
        simp only [symmQuad, symmPair, dotProduct, Matrix.mulVec_diagonal, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hequiv : Q.Equivalent (QuadraticMap.weightedSumSquares K d) := ⟨iso.symm⟩
  have hpos : (Finset.univ.filter fun i : Fin n => 0 < d i).card = posInertia A := by
    rw [posInertia_eq_sigPos, QuadraticForm.sigPos_of_equiv_weightedSumSquares hequiv]
    have hset : ({i : Fin n | 0 < d i} : Set (Fin n)) =
        ↑(Finset.univ.filter fun i : Fin n => 0 < d i) := by
      ext i
      simp
    rw [hset, Set.ncard_coe_finset]
  have hneg : (Finset.univ.filter fun i : Fin n => d i < 0).card = negInertia A := by
    rw [negInertia_eq_sigNeg, QuadraticForm.sigNeg_of_equiv_weightedSumSquares hequiv]
    have hset : ({i : Fin n | d i < 0} : Set (Fin n)) =
        ↑(Finset.univ.filter fun i : Fin n => d i < 0) := by
      ext i
      simp
    rw [hset, Set.ncard_coe_finset]
  have hrank : posInertia A + negInertia A = A.rank := by
    rw [← hpos, ← hneg]
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => 0 < d i)
        (Finset.univ.filter fun i : Fin n => d i < 0) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      linarith
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ.filter fun i : Fin n => 0 < d i) ∪
        (Finset.univ.filter fun i : Fin n => d i < 0) =
        Finset.univ.filter fun i : Fin n => d i ≠ 0 := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_iff_lt_or_gt,
        or_comm]
    rw [hunion, ← Fintype.card_subtype, ← Matrix.rank_diagonal, ← hPeq,
      Matrix.rank_mul_eq_left_of_isUnit_det P (P.transpose * A) hPdet,
      Matrix.rank_mul_eq_right_of_isUnit_det P.transpose A (by rwa [Matrix.det_transpose])]
  have hattPos : ∃ W : Submodule K (Fin n → K),
      IsPosDefSubspace A W ∧ Module.finrank K W = posInertia A := by
    obtain ⟨W, hdim, hdef⟩ := exists_finrank_eq_sigPos_and_posDef Q
    exact ⟨W, (posDef_restrict_iff A W).mp hdef, hdim.trans (posInertia_eq_sigPos A).symm⟩
  have hattNeg : ∃ W : Submodule K (Fin n → K),
      IsNegDefSubspace A W ∧ Module.finrank K W = negInertia A := by
    obtain ⟨W, hdim, hdef⟩ := exists_finrank_eq_sigNeg_and_negDef Q
    exact ⟨W, (negDef_restrict_iff A W).mp hdef, hdim.trans (negInertia_eq_sigNeg A).symm⟩
  exact ⟨hpos, hneg, hrank, hattPos, hattNeg⟩

/-- Over a Euclidean ordered field, every symmetric matrix is congruent to a `{1, -1, 0}` diagonal
matrix whose `1` and `-1` counts equal `posInertia X` and `negInertia X`. -/
private theorem exists_unit_diag_of_pos_isSquare (hsq : ∀ x : K, 0 < x → IsSquare x) {n : ℕ}
    {X : Matrix (Fin n) (Fin n) K} (hX : X.IsSymm) :
    ∃ s : Fin n → K, IsMatCongruent X (Matrix.diagonal s) ∧
      (∀ i, s i = 1 ∨ s i = -1 ∨ s i = 0) ∧
      (Finset.univ.filter fun i : Fin n => s i = 1).card = posInertia X ∧
      (Finset.univ.filter fun i : Fin n => s i = -1).card = negInertia X := by
  have h2 : (2 : K) ≠ 0 := (by linarith : (0 : K) < 2).ne'
  obtain ⟨d, hdX⟩ := exists_isMatCongruent_diagonal h2 hX
  have hscale : ∀ i : Fin n, ∃ c : K, c ≠ 0 ∧
      (c * c * d i = 1 ∨ c * c * d i = -1 ∨ c * c * d i = 0) := by
    intro i
    rcases lt_trichotomy (d i) 0 with hlt | heq | hgt
    · obtain ⟨r, hr⟩ := hsq (-d i) (neg_pos.mpr hlt)
      have hr_ne : r ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hr
        linarith
      refine ⟨r⁻¹, inv_ne_zero hr_ne, Or.inr (Or.inl ?_)⟩
      have hdi : d i = -(r * r) := by linarith
      rw [hdi]
      field_simp [hr_ne]
    · refine ⟨1, one_ne_zero, Or.inr (Or.inr ?_)⟩
      rw [heq, mul_zero]
    · obtain ⟨r, hr⟩ := hsq (d i) hgt
      have hr_ne : r ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hr
        linarith
      refine ⟨r⁻¹, inv_ne_zero hr_ne, Or.inl ?_⟩
      rw [hr]
      field_simp [hr_ne]
  choose c hc_ne hc_val using hscale
  let s : Fin n → K := fun i => c i * c i * d i
  have hds : IsMatCongruent (Matrix.diagonal d) (Matrix.diagonal s) := by
    refine ⟨Matrix.diagonal c, ?_, ?_⟩
    · rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hc_ne i
    · ext i j
      simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, s]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        ring
      · simp [hij]
  have hsX : IsMatCongruent X (Matrix.diagonal s) := hdX.trans hds
  obtain ⟨hpos, hneg, _, _, _⟩ := sylvester_law_of_inertia hsX
  have hfilt_pos : (Finset.univ.filter fun i : Fin n => s i = 1) =
      Finset.univ.filter fun i : Fin n => 0 < s i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [s]
    rcases hc_val i with h1 | h1 | h1 <;> rw [h1] <;> constructor <;> intro h <;> linarith
  have hfilt_neg : (Finset.univ.filter fun i : Fin n => s i = -1) =
      Finset.univ.filter fun i : Fin n => s i < 0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [s]
    rcases hc_val i with h1 | h1 | h1 <;> rw [h1] <;> constructor <;> intro h <;> linarith
  exact ⟨s, hsX, hc_val, hfilt_pos ▸ hpos, hfilt_neg ▸ hneg⟩

/-- Any two `{1, -1, 0}` vectors on `Fin n` with identical counts of `1` and `-1` differ by a
coordinate permutation. -/
private theorem perm_of_same_sign_counts {n : ℕ} {sA sB : Fin n → K}
    (hsA : ∀ i, sA i = 1 ∨ sA i = -1 ∨ sA i = 0)
    (hsB : ∀ i, sB i = 1 ∨ sB i = -1 ∨ sB i = 0)
    (hcard1 : (Finset.univ.filter fun i : Fin n => sA i = 1).card =
      (Finset.univ.filter fun i : Fin n => sB i = 1).card)
    (hcardm : (Finset.univ.filter fun i : Fin n => sA i = -1).card =
      (Finset.univ.filter fun i : Fin n => sB i = -1).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, sA (σ i) = sB i := by
  let A1 := Finset.univ.filter fun i : Fin n => sA i = 1
  let Am := Finset.univ.filter fun i : Fin n => sA i = -1
  let A0 := Finset.univ.filter fun i : Fin n => sA i = 0
  let B1 := Finset.univ.filter fun i : Fin n => sB i = 1
  let Bm := Finset.univ.filter fun i : Fin n => sB i = -1
  let B0 := Finset.univ.filter fun i : Fin n => sB i = 0
  have hpart : ∀ (s : Fin n → K), (∀ i, s i = 1 ∨ s i = -1 ∨ s i = 0) →
      (Finset.univ.filter fun i : Fin n => s i = 1).card +
      (Finset.univ.filter fun i : Fin n => s i = -1).card +
      (Finset.univ.filter fun i : Fin n => s i = 0).card = n := by
    intro s hs
    have h12 : Disjoint (Finset.univ.filter fun i : Fin n => s i = 1)
        (Finset.univ.filter fun i : Fin n => s i = -1) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2'
      linarith
    have h120 : Disjoint ((Finset.univ.filter fun i : Fin n => s i = 1) ∪
        (Finset.univ.filter fun i : Fin n => s i = -1))
        (Finset.univ.filter fun i : Fin n => s i = 0) := by
      rw [Finset.disjoint_left]
      intro i hi h0
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi h0
      rcases hi with h1 | h1 <;> linarith
    rw [← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint h120]
    have huniv : ((Finset.univ.filter fun i : Fin n => s i = 1) ∪
        (Finset.univ.filter fun i : Fin n => s i = -1)) ∪
        (Finset.univ.filter fun i : Fin n => s i = 0) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hs i with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hcard1' : A1.card = B1.card := hcard1
  have hcardm' : Am.card = Bm.card := hcardm
  have hcard0 : A0.card = B0.card := by
    have hA_tot : A1.card + Am.card + A0.card = n := hpart sA hsA
    have hB_tot : B1.card + Bm.card + B0.card = n := hpart sB hsB
    omega
  let e1 : {i : Fin n // i ∈ B1} ≃ {i : Fin n // i ∈ A1} :=
    Fintype.equivOfCardEq (by simp [hcard1'])
  let em : {i : Fin n // i ∈ Bm} ≃ {i : Fin n // i ∈ Am} :=
    Fintype.equivOfCardEq (by simp [hcardm'])
  let e0 : {i : Fin n // i ∈ B0} ≃ {i : Fin n // i ∈ A0} :=
    Fintype.equivOfCardEq (by simp [hcard0])
  let hsplit : ∀ (s : Fin n → K), (∀ i, s i = 1 ∨ s i = -1 ∨ s i = 0) →
      Fin n ≃ ({i : Fin n // i ∈ Finset.univ.filter fun j => s j = 1} ⊕
        ({i : Fin n // i ∈ Finset.univ.filter fun j => s j = -1} ⊕
         {i : Fin n // i ∈ Finset.univ.filter fun j => s j = 0})) := fun s hs =>
    { toFun := fun i =>
        if h1 : s i = 1 then Sum.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
        else if hm : s i = -1 then
          Sum.inr (Sum.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩)
        else
          Sum.inr (Sum.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rcases hs i with h | h | h
            · exact absurd h h1
            · exact absurd h hm
            · exact h⟩⟩)
      invFun := fun x => match x with
        | Sum.inl ⟨i, _⟩ => i
        | Sum.inr (Sum.inl ⟨i, _⟩) => i
        | Sum.inr (Sum.inr ⟨i, _⟩) => i
      left_inv := fun i => by
        by_cases h1 : s i = 1
        · dsimp only
          rw [dite_eq_left h1]
        · by_cases hm : s i = -1
          · dsimp only
            rw [dite_eq_right h1, dite_eq_left hm]
          · dsimp only
            rw [dite_eq_right h1, dite_eq_right hm]
      right_inv := fun x => by
        rcases x with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
        · have h1 : s i = 1 := (Finset.mem_filter.mp hi).right
          dsimp only
          rw [dite_eq_left h1]
        · have hm : s i = -1 := (Finset.mem_filter.mp hi).right
          have h1 : s i ≠ 1 := by linarith
          dsimp only
          rw [dite_eq_right h1, dite_eq_left hm]
        · have h0 : s i = 0 := (Finset.mem_filter.mp hi).right
          have h1 : s i ≠ 1 := by linarith
          have hm : s i ≠ -1 := by linarith
          dsimp only
          rw [dite_eq_right h1, dite_eq_right hm] }
  let σ : Equiv.Perm (Fin n) :=
    ((hsplit sB hsB).trans (e1.sumCongr (em.sumCongr e0))).trans (hsplit sA hsA).symm
  refine ⟨σ, fun i => ?_⟩
  by_cases h1 : sB i = 1
  · let y := e1 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    have hσ : σ i = y.val := by
      dsimp only [σ, Equiv.trans_apply, Equiv.sumCongr_apply, hsplit, Equiv.coe_fn_mk,
        Equiv.coe_fn_symm_mk, y]
      rw [dite_eq_left h1]
      rfl
    rw [hσ, (Finset.mem_filter.mp y.property).right, h1]
  · by_cases hm : sB i = -1
    · let y := em ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
      have hσ : σ i = y.val := by
        dsimp only [σ, Equiv.trans_apply, Equiv.sumCongr_apply, hsplit, Equiv.coe_fn_mk,
          Equiv.coe_fn_symm_mk, y]
        rw [dite_eq_right h1, dite_eq_left hm]
        rfl
      rw [hσ, (Finset.mem_filter.mp y.property).right, hm]
    · have h0 : sB i = 0 := by
        rcases hsB i with h | h | h
        · exact absurd h h1
        · exact absurd h hm
        · exact h
      let y := e0 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
      have hσ : σ i = y.val := by
        dsimp only [σ, Equiv.trans_apply, Equiv.sumCongr_apply, hsplit, Equiv.coe_fn_mk,
          Equiv.coe_fn_symm_mk, y]
        rw [dite_eq_right h1, dite_eq_right hm]
        rfl
      rw [hσ, (Finset.mem_filter.mp y.property).right, h0]

/-- Complete congruence classification (`iff`) over Euclidean linearly ordered fields (where every
strictly positive element is a square): `A ≅ B` iff `posInertia` and `negInertia` coincide. -/
theorem isMatCongruent_iff_inertia_of_pos_isSquare (hsq : ∀ x : K, 0 < x → IsSquare x) {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hB : B.IsSymm) :
    IsMatCongruent A B ↔ posInertia A = posInertia B ∧ negInertia A = negInertia B := by
  have h2 : (2 : K) ≠ 0 := (by linarith : (0 : K) < 2).ne'
  constructor
  · intro hAB
    obtain ⟨d, hdA⟩ := exists_isMatCongruent_diagonal h2 hA
    have hdB : IsMatCongruent B (Matrix.diagonal d) := hAB.symm.trans hdA
    obtain ⟨hpA, hnA, _, _, _⟩ := sylvester_law_of_inertia hdA
    obtain ⟨hpB, hnB, _, _, _⟩ := sylvester_law_of_inertia hdB
    exact ⟨hpA.symm.trans hpB, hnA.symm.trans hnB⟩
  · rintro ⟨hpos, hneg⟩
    obtain ⟨sA, hsA_cong, hsA_val, hsA_pos, hsA_neg⟩ := exists_unit_diag_of_pos_isSquare hsq hA
    obtain ⟨sB, hsB_cong, hsB_val, hsB_pos, hsB_neg⟩ := exists_unit_diag_of_pos_isSquare hsq hB
    obtain ⟨σ, hs_perm⟩ := perm_of_same_sign_counts hsA_val hsB_val
      (hsA_pos.trans (hpos.trans hsB_pos.symm)) (hsA_neg.trans (hneg.trans hsB_neg.symm))
    have hdiag_eq : (Matrix.diagonal sA).submatrix σ σ = Matrix.diagonal sB := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp [hs_perm]
      · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
        simp [hij, hne]
    have hperm_cong : IsMatCongruent (Matrix.diagonal sA) (Matrix.diagonal sB) := by
      rw [← hdiag_eq]
      exact isMatCongruent_of_perm (Matrix.diagonal sA) σ
    exact hsA_cong.trans (hperm_cong.trans hsB_cong.symm)

end SylvesterTheorems

section ConcreteWitnesses

/-- `diag(1)` and `diag(2)` are not congruent over `ℚ` since `2` is not a rational square. -/
private theorem not_isMatCongruent_diag_one_two_rat :
    ¬ IsMatCongruent (Matrix.diagonal ![(1 : ℚ)]) (Matrix.diagonal ![(2 : ℚ)]) := by
  rintro ⟨P, _, hPeq⟩
  have h00 := congrFun (congrFun hPeq 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_one,
    ↓reduceIte, Matrix.cons_val_zero, mul_one] at h00
  set q : ℚ := P 0 0
  have hq2 : q * q = 2 := h00
  have hnum_eq : q.num * q.num = 2 * (q.den : ℤ) * (q.den : ℤ) := by
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hcast : ((q.num * q.num : ℤ) : ℚ) = ((2 * (q.den : ℤ) * (q.den : ℤ) : ℤ) : ℚ) := by
      push_cast
      have hq : (q.num : ℚ) = q * (q.den : ℚ) := by
        conv_rhs =>
          lhs
          rw [← Rat.num_div_den q]
        rw [div_mul_cancel₀ _ hd]
      rw [hq]
      linear_combination (q.den : ℚ) ^ 2 * hq2
    exact Int.cast_injective hcast
  have hnat : q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den) := by
    have h1 : ((q.num.natAbs * q.num.natAbs : ℕ) : ℤ) = ((2 * (q.den * q.den) : ℕ) : ℤ) := by
      push_cast
      rw [abs_mul_abs_self]
      linear_combination hnum_eq
    exact Int.ofNat.inj h1
  have h2num : 2 ∣ q.num.natAbs :=
    (Nat.prime_two.dvd_mul.mp ⟨q.den * q.den, hnat⟩).elim id id
  rcases h2num with ⟨k, hk⟩
  have hden_eq : q.den * q.den = 2 * (k * k) := by
    have hmul : 2 * (q.den * q.den) = 2 * (2 * (k * k)) := by
      rw [← hnat, hk]
      ring
    omega
  have h2den : 2 ∣ q.den := (Nat.prime_two.dvd_mul.mp ⟨k * k, hden_eq⟩).elim id id
  have hgcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ h2den
  rw [q.reduced] at hgcd
  omega

/-- Rational sharpness witness (`diag(1) ≄ diag(2)` with equal inertia `(1, 0)`) and universal
infinitesimal hyperbolic signature `!![ε, 1; 1, 0]` (`(1, 1)` for every `0 < ε` in any linearly
ordered field). -/
theorem rat_noncongruent_witness_and_infinitesimal_inertia :
    posInertia (Matrix.diagonal ![(1 : ℚ)]) = 1 ∧
    negInertia (Matrix.diagonal ![(1 : ℚ)]) = 0 ∧
    posInertia (Matrix.diagonal ![(2 : ℚ)]) = 1 ∧
    negInertia (Matrix.diagonal ![(2 : ℚ)]) = 0 ∧
    ¬ IsMatCongruent (Matrix.diagonal ![(1 : ℚ)]) (Matrix.diagonal ![(2 : ℚ)]) ∧
    ∀ {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (ε : K), 0 < ε →
      posInertia !![ε, (1 : K); 1, 0] = 1 ∧ negInertia !![ε, (1 : K); 1, 0] = 1 := by
  obtain ⟨hp1', hn1', _, _, _⟩ :=
    sylvester_law_of_inertia (IsMatCongruent.refl (Matrix.diagonal ![(1 : ℚ)]))
  obtain ⟨hp2', hn2', _, _, _⟩ :=
    sylvester_law_of_inertia (IsMatCongruent.refl (Matrix.diagonal ![(2 : ℚ)]))
  have hp1 : posInertia (Matrix.diagonal ![(1 : ℚ)]) = 1 := by
    rw [← hp1']
    decide
  have hn1 : negInertia (Matrix.diagonal ![(1 : ℚ)]) = 0 := by
    rw [← hn1']
    decide
  have hp2 : posInertia (Matrix.diagonal ![(2 : ℚ)]) = 1 := by
    rw [← hp2']
    decide
  have hn2 : negInertia (Matrix.diagonal ![(2 : ℚ)]) = 0 := by
    rw [← hn2']
    decide
  refine ⟨hp1, hn1, hp2, hn2, not_isMatCongruent_diag_one_two_rat, ?_⟩
  intro K _ _ _ ε hε
  let A : Matrix (Fin 2) (Fin 2) K := !![ε, (1 : K); 1, 0]
  let P : Matrix (Fin 2) (Fin 2) K := !![(1 : K), -ε⁻¹; 0, 1]
  have hPdet : IsUnit P.det := by
    rw [Matrix.det_fin_two_of]
    simp
  have hPeq : P.transpose * A * P = Matrix.diagonal ![ε, -ε⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [P, A, Matrix.mul_apply, Fin.sum_univ_two]
    · change (P.transpose * A * P) 0 1 = Matrix.diagonal ![ε, -ε⁻¹] 0 1
      have h01 : (P.transpose * A * P) 0 1 = ε * (-ε⁻¹) + 1 := by
        simp [P, A, Matrix.mul_apply, Fin.sum_univ_two]
      have hr : Matrix.diagonal ![ε, -ε⁻¹] 0 1 = 0 := by simp
      rw [h01, hr]
      field_simp [hε.ne']
      ring
    · change (P.transpose * A * P) 1 0 = Matrix.diagonal ![ε, -ε⁻¹] 1 0
      have h10 : (P.transpose * A * P) 1 0 = -ε⁻¹ * ε + 1 := by
        simp [P, A, Matrix.mul_apply, Fin.sum_univ_two]
      have hr : Matrix.diagonal ![ε, -ε⁻¹] 1 0 = 0 := by simp
      rw [h10, hr]
      field_simp [hε.ne']
      ring
    · change (P.transpose * A * P) 1 1 = Matrix.diagonal ![ε, -ε⁻¹] 1 1
      have h11 : (P.transpose * A * P) 1 1 = (-ε⁻¹ * ε + 1) * -ε⁻¹ - ε⁻¹ := by
        simp [P, A, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      have hr : Matrix.diagonal ![ε, -ε⁻¹] 1 1 = -ε⁻¹ := by simp
      rw [h11, hr]
      field_simp [hε.ne']
      ring
  obtain ⟨hSp, hSn, _, _, _⟩ := sylvester_law_of_inertia ⟨P, hPdet, hPeq⟩
  have hneg_inv : -ε⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hε)
  have hfilt_p : (Finset.univ.filter fun i : Fin 2 => 0 < (![ε, -ε⁻¹] : Fin 2 → K) i) = {0} := by
    ext i
    fin_cases i <;> simp [hε, not_lt_of_gt hneg_inv]
  have hfilt_n : (Finset.univ.filter fun i : Fin 2 => (![ε, -ε⁻¹] : Fin 2 → K) i < 0) = {1} := by
    ext i
    fin_cases i <;> simp [not_lt_of_gt hε, hneg_inv]
  exact ⟨by rw [← hSp, hfilt_p, Finset.card_singleton],
    by rw [← hSn, hfilt_n, Finset.card_singleton]⟩

end ConcreteWitnesses

end Cslib.LinearAlgebra.WittAndCartanDieudonne
