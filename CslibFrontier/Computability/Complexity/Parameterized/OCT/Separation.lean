/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Separating subsets with two transfer matrices

Both tests extend by zero to the full port universes.
The forward test uses finite avoidance over the constant field. The reverse
test uses the valuation at a maximal coordinate, allowing poles in the input.

## Main results

* `Cslib.Complexity.OCT.Separation.separate` produces two linear tests whose product
  has value one exactly on the prescribed subset and strictly smaller value elsewhere.

## References

Adapted from SiliconRaven's [OCT/Separation.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Separation.lean
-/

public section

namespace Cslib.Complexity.OCT.Separation

open Matrix

variable {F K Γ U S T : Type*} [Field F] [Field K]

/-- Row independence on the active ports permits arbitrary values on the targets. -/
private theorem interpolate [Fintype S] (X : Finset U) (a : Matrix U S F)
    (h : LinearIndepOn F a.row X) (t : U → F) :
    ∃ p, ∀ i ∈ X, a i ⬝ᵥ p = t i := by
  let M : Matrix X S F := a.submatrix (↑) id
  have hi : LinearIndependent F M.row := h
  obtain ⟨p, hp⟩ := hi.mulVec_surjective
    (fun i : X => t i)
  exact ⟨p, fun i hi => congrFun hp ⟨i, hi⟩⟩

/-- Each copy can be detected separately while annihilating the originals.
A finite family of proper subspaces cannot cover the whole annihilator. -/
private theorem forward [Infinite F] [Fintype S]
    (X R : Finset U) (a : Matrix (U ⊕ U) S F)
    (hextra : ∀ i ∈ X, LinearIndepOn F a.row (X.disjSum {i}))
    (hreject : ∀ i ∉ X, i ∉ R →
      ¬ LinearIndepOn F a.row (X.disjSum {i})) :
    ∃ p, (∀ i ∈ X, a (.inl i) ⬝ᵥ p = 0) ∧
      (∀ i ∈ X, a (.inr i) ⬝ᵥ p ≠ 0) ∧
      (∀ i ∉ X, i ∉ R → a (.inr i) ⬝ᵥ p = 0) := by
  classical
  let M : Matrix X S F := fun i => a (.inl i.val)
  let c : X → Module.Dual F (S → F) := fun i => dotProductBilin F F (a (.inr i.val))
  have hf (i : X) : ∃ p ∈ M.mulVecLin.ker, c i p ≠ 0 := by
    obtain ⟨p, hp⟩ := interpolate (X.disjSum {i.val}) a
      (hextra i.val i.property) (Sum.elim (fun _ => 0) (fun _ => 1))
    refine ⟨p, ?_, ?_⟩
    · change M *ᵥ p = 0
      funext j
      exact hp (.inl j.val) (by simp)
    · change a (.inr i.val) ⬝ᵥ p ≠ 0
      rw [hp (.inr i.val) (by simp)]
      exact one_ne_zero
  obtain ⟨p, hp, hc⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists _ c hf
  have ho : ∀ i ∈ X, a (.inl i) ⬝ᵥ p = 0 := fun i hi => congrFun hp ⟨i, hi⟩
  refine ⟨p, ho, fun i hi => hc ⟨i, hi⟩, ?_⟩
  intro i hi hr
  have hset : (↑(X.disjSum {i}) : Set (U ⊕ U)) =
      insert (.inr i) (↑(X.disjSum (∅ : Finset U)) : Set (U ⊕ U)) := by
    ext (j | j) <;> simp
  have horig : LinearIndepOn F a.row (X.disjSum (∅ : Finset U)) := by
    rcases X.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    · apply (hextra x hx).mono
      rintro (u | u) hu
      · simpa using hu
      · simp at hu
  have hs : a (.inr i) ∈ Submodule.span F (a.row '' (↑(X.disjSum (∅ : Finset U)) : Set (U ⊕ U))) :=
    horig.mem_span_iff.mpr (fun h => (hreject i hi hr (hset.symm ▸ h)).elim)
  have hker : Submodule.span F (a.row '' (↑(X.disjSum (∅ : Finset U)) : Set (U ⊕ U))) ≤
      ((dotProductBilin F F).flip p).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    cases j with
    | inl k => exact ho k (by simpa using hj)
    | inr k => simp at hj
  exact hker hs

variable [LinearOrderedCommGroupWithZero Γ] [Fintype U]

/-- No pole or unit can occur on R. A maximal such value would be
strictly decreased by the transfer equation. -/
private theorem decay (v : Valuation K Γ) (X R : Finset U) (d : U → K)
    (z : K) (A : Matrix U U K) (y : U → K)
    (hz : v z < 1) (hd : ∀ i ∈ R, v (d i) = 1)
    (hA : ∀ i ∈ R, ∀ j, v (A i j) ≤ 1)
    (harc : ∀ i ∈ R, ∀ j ∉ R, j ∉ X → A i j = 0)
    (heq : ∀ i ∈ R, d i * y i = z * (A *ᵥ y) i)
    (hy : ∀ i ∈ X, v (y i) ≤ 1) :
    ∀ i ∈ R, v (y i) < 1 := by
  intro i hi
  obtain ⟨k, hk, hmax⟩ := R.exists_max_image (fun j => v (y j)) ⟨i, hi⟩
  apply lt_of_le_of_lt (hmax i hi)
  by_contra! h
  have hsum : v ((A *ᵥ y) k) ≤ v (y k) := by
    apply v.map_sum_le
    intro j _
    by_cases hr : j ∈ R
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (hA k hk j)).trans (hmax j hr)
    by_cases hx : j ∈ X
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (hA k hk j)).trans ((hy j hx).trans h)
    · simp [harc k hk j hr hx]
  have hh := congrArg v (heq k hk)
  rw [map_mul, hd k hk, one_mul, map_mul] at hh
  exact lt_irrefl _ (calc
    v (y k) = v z * v ((A *ᵥ y) k) := hh
    _ ≤ v z * v (y k) := mul_le_mul_of_nonneg_left hsum zero_le
    _ < v (y k) := mul_lt_of_lt_one_left (lt_of_lt_of_le zero_lt_one h) hz)

variable [Fintype S] [Fintype T] [DecidableEq U]

/-- Independently prescribe the indicator of Y on X and force decay on R.
Only incoming arcs from R and X are permitted in the reverse system on R. -/
private theorem reverse (v : Valuation K Γ) (X R Y : Finset U) (Q : Finset T)
    (d : U → K) (z : K) (A : Matrix U U K) (B b : Matrix U T K)
    (hind : LinearIndependent K (b.submatrix (↑) (↑) : Matrix X Q K).row)
    (hz : v z < 1) (hd : ∀ i ∈ R, v (d i) = 1)
    (hA : ∀ i ∈ R, ∀ j, v (A i j) ≤ 1)
    (harc : ∀ i ∈ R, ∀ j ∉ R, j ∉ X → A i j = 0)
    (hport : ∀ i ∈ R, ∀ t ∈ Q, B i t = 0)
    (heq : (diagonal d - z • A) * b = B) :
    ∃ q, (∀ i ∈ X, b i ⬝ᵥ q = if i ∈ Y then 1 else 0) ∧
      (∀ i ∈ R, v (b i ⬝ᵥ q) < 1) := by
  classical
  obtain ⟨q, hq⟩ := interpolate X (b.submatrix id (↑) : Matrix U Q K) hind
    (fun i => if i ∈ Y then 1 else 0)
  let q' := Function.extend (Subtype.val : ↥Q → T) q 0
  have hy (i) (hi : i ∈ X) : (b *ᵥ q') i = if i ∈ Y then 1 else 0 :=
    (dotProduct_extend_zero Subtype.val_injective (b i) q).trans (hq i hi)
  refine ⟨q', hy, decay v X R d z A (b *ᵥ q') hz hd hA harc ?_ ?_⟩
  · intro i hi
    have hb : (B *ᵥ q') i = 0 := by
      change B i ⬝ᵥ Function.extend (Subtype.val : ↥Q → T) q 0 = 0
      rw [dotProduct_extend_zero Subtype.val_injective]
      exact Finset.sum_eq_zero (fun j _ => by simp [hport i hi j.val j.property])
    rw [← heq, ← mulVec_mulVec, sub_mulVec, smul_mulVec,
      Pi.sub_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at hb
    exact hb
  · intro i hi
    rw [hy i hi]
    split <;> simp

variable [Infinite F] [Algebra F K]

/-- The separation lemma for the full forward and reverse transfers.
The copy rows use the right summand. The active ports occur only in the
hypotheses. No bound on the valuations of the reverse inputs is needed. -/
theorem separate (v : Valuation K Γ) [hv : v.IsTrivialOn F]
    (X R : Finset U) (P : Finset S) (Q : Finset T)
    (a : Matrix (U ⊕ U) S F) (b : Matrix U T K)
    (hextra : ∀ i ∈ X, LinearIndepOn F (a.submatrix id (↑) : Matrix _ P F).row
      (X.disjSum {i}))
    (hreject : ∀ i ∉ X, i ∉ R →
      ¬ LinearIndepOn F (a.submatrix id (↑) : Matrix _ P F).row
        (X.disjSum {i}))
    (hind : LinearIndependent K (b.submatrix (↑) (↑) : Matrix X Q K).row)
    (d : U → K) (z : K) (A : Matrix U U K) (B : Matrix U T K)
    (hz : v z < 1) (hd : ∀ i ∈ R, v (d i) = 1)
    (hA : ∀ i ∈ R, ∀ j, v (A i j) ≤ 1)
    (harc : ∀ i ∈ R, ∀ j ∉ R, j ∉ X → A i j = 0)
    (hport : ∀ i ∈ R, ∀ t ∈ Q, B i t = 0)
    (heq : (diagonal d - z • A) * b = B) :
    ∀ Y ⊆ X, ∃ (p : S → F) (q : T → K),
      (∀ i ∈ Y, v (algebraMap F K (a (.inr i) ⬝ᵥ p) * (b i ⬝ᵥ q)) = 1) ∧
      (∀ i ∉ Y, v (algebraMap F K (a (.inr i) ⬝ᵥ p) * (b i ⬝ᵥ q)) < 1) := by
  classical
  obtain ⟨p, _, hp, hp0⟩ := forward X R (a.submatrix id (↑) : Matrix _ P F)
    hextra hreject
  intro Y hY
  obtain ⟨q, hq, hr⟩ := reverse v X R Y Q d z A B b hind hz hd hA harc hport heq
  refine ⟨Function.extend (Subtype.val : ↥P → S) p 0, q, ?_, ?_⟩
  · intro i hi
    rw [dotProduct_extend_zero Subtype.val_injective, hq i (hY hi), ite_eq_left hi, mul_one]
    exact hv.eq_one _ (hp i (hY hi))
  · intro i hi
    by_cases hx : i ∈ X
    · simp [hq i hx, hi]
    by_cases hri : i ∈ R
    · by_cases hzero : a (.inr i) ⬝ᵥ Function.extend (Subtype.val : ↥P → S) p 0 = 0
      · simp [hzero]
      · rw [map_mul, hv.eq_one _ hzero, one_mul]
        exact hr i hri
    · have hzero : a (.inr i) ⬝ᵥ Function.extend (Subtype.val : ↥P → S) p 0 = 0 :=
        (dotProduct_extend_zero Subtype.val_injective _ p).trans (hp0 i hx hri)
      simp [hzero]

end Cslib.Complexity.OCT.Separation
