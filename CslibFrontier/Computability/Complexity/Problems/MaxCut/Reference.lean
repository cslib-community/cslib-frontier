/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.MaxCut

/-!
# Dominant edges in weighted Max-Cut

An edge too heavy for the other edges at one endpoint to offset must cross if flipping
that endpoint cannot improve the cut.

## Main results

* `Cslib.Complexity.MaxCut.side_ne_of_heavy_edge`: a dominant edge crosses.
-/

public section

namespace Cslib.Complexity.MaxCut

private theorem cutWeight_singleton (e : WeightedEdge) (side : ℕ → Bool) :
    cutWeight [e] side = if crosses side e then e.weight else 0 := by
  cases h : crosses side e <;> simp [cutWeight, h]

private theorem cutWeight_le_flip_add_incident (E : List WeightedEdge) (side : ℕ → Bool)
    (a : ℕ) :
    cutWeight E side ≤ cutWeight E (Function.update side a (!side a)) + cutWeight E (· == a) := by
  induction E with
  | nil => exact Nat.zero_le _
  | cons e E ih =>
    change cutWeight ([e] ++ E) side ≤
      cutWeight ([e] ++ E) (Function.update side a (!side a)) + cutWeight ([e] ++ E) (· == a)
    simp only [cutWeight_append, cutWeight_singleton]
    cases h : crosses (· == a) e with
    | true =>
      simp only [↓reduceIte]
      split <;> omega
    | false =>
      have hsame : crosses side e = crosses (Function.update side a (!side a)) e := by
        by_cases hu : e.u = a <;> by_cases hv : e.v = a <;>
          simp_all [crosses, beq_false_of_ne]
      simp only [hsame, Bool.false_eq_true, ↓reduceIte, zero_add]
      omega

/-- A nonloop edge heavier than the remaining nonloop edges at its first endpoint
crosses if flipping that endpoint does not improve the cut. The cut separating `a`
from all other vertices counts each remaining nonloop edge at `a` separately. -/
theorem side_ne_of_heavy_edge {E : List WeightedEdge} {a b w : ℕ} {side : ℕ → Bool}
    (hne : a ≠ b) (hweight : cutWeight E (· == a) < w)
    (hflip : cutWeight (⟨a, b, w⟩ :: E) (Function.update side a (!side a)) ≤
      cutWeight (⟨a, b, w⟩ :: E) side) : side a ≠ side b := by
  intro hab
  let flipped := Function.update side a (!side a)
  have hbefore : crosses side ⟨a, b, w⟩ = false := by simp [crosses, hab]
  have hafter : crosses flipped ⟨a, b, w⟩ = true := by
    simp only [crosses, flipped, Function.update_self, Function.update_of_ne hne.symm, ← hab]
    cases side a <;> rfl
  change cutWeight ([⟨a, b, w⟩] ++ E) flipped ≤ cutWeight ([⟨a, b, w⟩] ++ E) side at hflip
  simp only [cutWeight_append, cutWeight_singleton, hbefore, hafter, Bool.false_eq_true,
    ↓reduceIte, zero_add] at hflip
  have hres : cutWeight E side ≤ cutWeight E flipped + cutWeight E (· == a) :=
    cutWeight_le_flip_add_incident E side a
  omega

-- At equality, flipping the first endpoint of this noncrossing edge ties the cut weight.
private example :
    let E : List WeightedEdge := [⟨0, 2, 1⟩, ⟨1, 2, 1⟩]
    let F : List WeightedEdge := ⟨0, 1, 1⟩ :: E
    let side (v : ℕ) := v == 2
    cutWeight E (· == 0) = 1 ∧ side 0 = side 1 ∧
      cutWeight F (Function.update side 0 (!side 0)) = cutWeight F side := by
  decide

-- Parallel edges count regardless of orientation; a heavier loop does not affect the bound.
private example :
    let E : List WeightedEdge := [⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨0, 0, 100⟩]
    let side (v : ℕ) := v == 1
    cutWeight E (· == 0) = 2 ∧ side 0 ≠ side 1 := by
  exact ⟨by decide, side_ne_of_heavy_edge
    (E := [⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨0, 0, 100⟩]) (w := 3) (by decide) (by decide) (by decide)⟩

end Cslib.Complexity.MaxCut
