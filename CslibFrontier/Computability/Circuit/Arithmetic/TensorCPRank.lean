/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic

/-!
# Order-`d` Tensor CP-Rank Predicate

Minimal zero-`Real` leaf module defining the universe-polymorphic order-`d` tensor CP-rank
predicate `HasTensorCPRankLe` over arbitrary commutative semirings `[CommSemiring K]`, used in algebraic tensor-rank formalizations.

## Main definitions

* `HasTensorCPRankLe`: order-`d` uniform tensor CP-rank at most `r` over any `[CommSemiring K]`.

## Main results

* `HasTensorCPRankLe.mono`: monotonicity of `HasTensorCPRankLe` in the rank bound `r`.
-/

assert_not_exists Real Complex

public section

namespace Cslib.Circuits.Arithmetic

universe u

/-- Order-`d` tensor CP-rank at most `r` over any `[CommSemiring K]`. -/
@[expose] def HasTensorCPRankLe {K : Type u} [CommSemiring K] {d n : ℕ}
    (T : (Fin d → Fin n) → K) (r : ℕ) : Prop :=
  ∃ (a : Fin r → K) (f : Fin r → Fin d → Fin n → K),
    ∀ α : Fin d → Fin n, T α = ∑ t : Fin r, a t * ∏ j : Fin d, f t j (α j)

/-- Order-`d` tensor CP-rank is monotone in the rank bound `r`. -/
theorem HasTensorCPRankLe.mono {K : Type u} [CommSemiring K] {d n r₁ r₂ : ℕ}
    {T : (Fin d → Fin n) → K} (h : HasTensorCPRankLe T r₁) (hle : r₁ ≤ r₂) :
    HasTensorCPRankLe T r₂ := by
  obtain ⟨a, f, hT⟩ := h
  refine ⟨fun t => if ht : t.val < r₁ then a ⟨t.val, ht⟩ else 0,
    fun t => if ht : t.val < r₁ then f ⟨t.val, ht⟩ else fun _ _ => 0, fun α => ?_⟩
  rw [hT α]
  symm
  have hsub : (∑ t : Fin r₂,
      (if ht : t.val < r₁ then a ⟨t.val, ht⟩ else 0) *
      ∏ j : Fin d, (if ht : t.val < r₁ then f ⟨t.val, ht⟩ else fun _ _ => 0) j (α j)) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin r₂ => t.val < r₁),
        (if ht : t.val < r₁ then a ⟨t.val, ht⟩ else 0) *
        ∏ j : Fin d, (if ht : t.val < r₁ then f ⟨t.val, ht⟩ else fun _ _ => 0) j (α j) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => ?_
    have hnot : ¬ (t.val < r₁) := by simpa using ht
    simp [hnot]
  rw [hsub]
  refine Finset.sum_bij (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).right⟩ : Fin r₁))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ hab => Fin.ext (congrArg (Fin.val : Fin r₁ → ℕ) hab))
    (fun s _ => ⟨⟨s.val, by have := s.isLt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, Fin.ext rfl⟩)
    (fun t ht => by
      have hlt : t.val < r₁ := (Finset.mem_filter.mp ht).right
      simp only [hlt, ↓reduceDIte])

end Cslib.Circuits.Arithmetic
