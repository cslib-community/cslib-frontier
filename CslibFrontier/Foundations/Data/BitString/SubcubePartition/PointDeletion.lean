/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Cover
public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Models
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Removing the full clauses of a minimally unsatisfiable family

The uncovered inputs after deleting the singleton cells are exactly their private
points. The number of these inputs and the deficiency therefore determine the
normalized count independently of the number of variables.

## Main results

* `IsMinimalCover.card_models_nonpoints` identifies the count after deletion.
* `IsMinimalCover.normalized_nonpoints` and `IsMinimalCover.normalized_nonpoints_le` express
  and bound it in terms of deficiency.
* `IsMinimalCover.pointCount_lt` turns normalized count bounds into point count bounds.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset PartialAssignment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset (PartialAssignment ι)}

/-- Delete exactly the cells of dimension zero. -/
@[expose] def nonpoints (P : Finset (PartialAssignment ι)) : Finset (PartialAssignment ι) :=
  P.filter fun ρ => ρ.free ≠ ∅

/-- The two kinds of rows partition the family. -/
theorem pointCount_add_card_nonpoints (P : Finset (PartialAssignment ι)) :
    pointCount P + (nonpoints P).card = P.card :=
  card_filter_add_card_filter_not (s := P) (fun ρ => ρ.free = ∅)

omit [DecidableEq ι] in
private theorem unique_input {ρ : PartialAssignment ι} {x y : ι → Bool}
    (he : ρ.free = ∅) (hx : ρ.Agrees x) (hy : ρ.Agrees y) : x = y := by
  funext i
  have hn : ρ i ≠ none := by simpa using (show i ∉ ρ.free by simp [he])
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hn
  exact (hx i b hb).trans (hy i b hb).symm

/-- A singleton's only point is private. Conversely every uncovered input was
covered by a singleton. -/
theorem IsMinimalCover.card_models_nonpoints (h : IsMinimalCover P) :
    (models (nonpoints P)).card = pointCount P := by
  symm
  let f (ρ : PartialAssignment ι) := ρ.fill fun _ => false
  have hf (ρ : PartialAssignment ι) : ρ.Agrees (f ρ) := ρ.agrees_fill _
  have key (ρ : PartialAssignment ι) (hr : ρ ∈ P) (he : ρ.free = ∅) :
      ∀ σ ∈ P, σ.Agrees (f ρ) → σ = ρ := by
    obtain ⟨x, _, hx, hu⟩ := h.witness ρ hr
    rwa [unique_input he (hf ρ) hx]
  unfold pointCount
  apply card_bij (fun ρ _ => f ρ)
  · intro ρ hr
    obtain ⟨hr, he⟩ := mem_filter.mp hr
    rw [mem_models]
    intro σ hs ha
    obtain ⟨hs, hn⟩ := mem_filter.mp hs
    exact hn (key ρ hr he σ hs ha ▸ he)
  · intro ρ hr σ hs heq
    obtain ⟨hs, he⟩ := mem_filter.mp hs
    exact key σ hs he ρ (mem_filter.mp hr).1 (heq ▸ hf ρ)
  · intro x hx
    obtain ⟨ρ, hr, ha⟩ := h.covers x (agrees_empty _)
    have he : ρ.free = ∅ := by
      by_contra hn
      exact mem_models.mp hx ρ (mem_filter.mpr ⟨hr, hn⟩) ha
    exact ⟨ρ, mem_filter.mpr ⟨hr, he⟩, unique_input he (hf ρ) ha⟩

/-- For deficiency `k` and `f` full clauses the residual normalized count is
`f * 2^k / 2^f`. Both powers use nonnegative exponents. -/
theorem IsMinimalCover.normalized_nonpoints (h : IsMinimalCover P) {k : ℕ}
    (hk : P.card = Fintype.card ι + k) :
    normalizedCount (nonpoints P) = (pointCount P : ℚ) * 2 ^ k / 2 ^ pointCount P := by
  have he := pointCount_add_card_nonpoints P
  rw [normalizedCount, h.card_models_nonpoints, div_eq_div_iff (by positivity) (by positivity),
    mul_assoc, mul_assoc, ← pow_add, ← pow_add, show (nonpoints P).card + pointCount P =
      k + Fintype.card ι by omega]

/-- For deficiency at most `k` and `f` full clauses the residual normalized count is
at most `f * 2^k / 2^f`. -/
theorem IsMinimalCover.normalized_nonpoints_le (h : IsMinimalCover P) {k : ℕ}
    (hk : P.card ≤ Fintype.card ι + k) :
    normalizedCount (nonpoints P) ≤ (pointCount P : ℚ) * 2 ^ k / 2 ^ pointCount P := by
  have he := pointCount_add_card_nonpoints P
  rw [normalizedCount, h.card_models_nonpoints, div_le_div_iff₀ (by positivity) (by positivity),
    mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) (by positivity)

private theorem pow_ratio {f g k : ℕ} (hf : 0 < f) (hg : f ≤ g) :
    (g : ℚ) * 2 ^ k / 2 ^ g ≤ (f : ℚ) * 2 ^ k / 2 ^ f := by
  induction g, hg using Nat.le_induction with
  | base => exact le_rfl
  | succ g hg ih =>
    apply le_trans _ ih
    have hs : (g.succ : ℚ) ≤ g * 2 := by exact_mod_cast (show g.succ ≤ g * 2 by omega)
    rw [pow_succ, ← div_div, div_le_iff₀ (by norm_num)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity))
      (by positivity)).trans_eq (by ring)

/-- A positive test count `t` with `t * 2^k / 2^t < 1` is a strict upper bound
for the number of point cells of any minimal cover with at most `|ι| + k` cells. -/
theorem IsMinimalCover.pointCount_lt (h : IsMinimalCover P) {k t : ℕ}
    (hk : P.card ≤ Fintype.card ι + k) (ht : 0 < t)
    (hl : (t : ℚ) * 2 ^ k / 2 ^ t < 1) : pointCount P < t := by
  by_contra! hle
  have hm : (models (nonpoints P)).Nonempty := by
    rw [← card_pos, h.card_models_nonpoints]
    exact ht.trans_le hle
  have hb := (one_le_normalizedCount hm).trans (h.normalized_nonpoints_le hk)
  exact (not_lt.mpr (hb.trans (pow_ratio ht hle))) hl

end Cslib.BitString.SubcubePartition
