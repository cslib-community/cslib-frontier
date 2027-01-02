/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Gate

/-!
# Top selector for two weighted-cut circuits

Figure 3 of Elsässer and Tscheuschner (arXiv:1004.5329v3, p. 7) uses a unit
five-cycle. Opposite weak biases at the two inner vertices make their colors
opposite, so the two selectors cannot both be true.
-/

public section

namespace Cslib.Complexity.MaxCut

/-- The selector cycle has two selectors, two biased inner vertices, and a
shared true reference. -/
inductive SelectorVertex
  | left | right | leftInner | rightInner | one
  deriving DecidableEq

/-- The five unit edges of the top selector. -/
def selectorEdges (label : SelectorVertex → ℕ) : List WeightedEdge :=
  let e (u v : SelectorVertex) : WeightedEdge := ⟨label u, label v, 1⟩
  [e .left .one, e .right .one, e .left .leftInner, e .leftInner .rightInner,
    e .rightInner .right]

/-- Every endpoint of the selector cycle is one of its supplied ports. -/
theorem exists_label_of_mem_selectorEndpoints {label : SelectorVertex → ℕ} {v : ℕ}
    (hv : v ∈ endpoints (selectorEdges label)) : ∃ a, label a = v := by
  change v ∈ ([.left, .one, .right, .one, .left, .leftInner, .leftInner, .rightInner,
    .rightInner, .right] : List SelectorVertex).map label at hv
  obtain ⟨a, _, he⟩ := List.mem_map.mp hv
  exact ⟨a, he⟩

private theorem selectorEdgeGains (label : SelectorVertex ↪ ℕ) (side : ℕ → Bool)
    (v : SelectorVertex) :
    vertexGain (selectorEdges label) side (label v) =
      let c (u : SelectorVertex) := side (label u)
      match v with
      | .left => vote (c v) (c .one) 1 + vote (c v) (c .leftInner) 1
      | .right => vote (c v) (c .one) 1 + vote (c v) (c .rightInner) 1
      | .leftInner => vote (c v) (c .left) 1 + vote (c v) (c .rightInner) 1
      | .rightInner => vote (c v) (c .leftInner) 1 + vote (c v) (c .right) 1
      | .one => vote (c v) (c .left) 1 + vote (c v) (c .right) 1 := by
  unfold vertexGain
  rw [cutWeight_flip_sub_eq_edgeVotes]
  cases v <;> simp [selectorEdges, edgeVote, label.injective.eq_iff]

private theorem selector_inner_ne {left right u v pref : Bool}
    (hu : StableWithBias (vote u left 1 + vote u v 1) u pref)
    (hv : StableWithBias (vote v u 1 + vote v right 1) v (!pref)) :
    u ≠ v := by
  cases left <;> cases right <;> cases u <;> cases v <;> cases pref <;>
    simp_all [StableWithBias, vote]

private theorem selector_false_of_inner_true {d u : Bool}
    (h : vote d true 1 + vote d u 1 ≤ 0) (hu : u = true) :
    d = false := by
  cases d <;> simp_all [vote]

/-- Opposite inner biases force opposite inner colors, making the selector
next to the true inner vertex false. The other selector ties in the cycle.
If it is false, its inner neighbor also ties and must match its bias. -/
theorem selectorEdges_spec (label : SelectorVertex ↪ ℕ) (side : ℕ → Bool) (pref : Bool)
    (hone : side (label .one) = true)
    (hstable :
      let c (v : SelectorVertex) := side (label v)
      let gain (v : SelectorVertex) := vertexGain (selectorEdges label) side (label v)
      gain .left ≤ 0 ∧ gain .right ≤ 0 ∧
      StableWithBias (gain .leftInner) (c .leftInner) pref ∧
      StableWithBias (gain .rightInner) (c .rightInner) (!pref)) :
    let c (v : SelectorVertex) := side (label v)
    let gain (v : SelectorVertex) := vertexGain (selectorEdges label) side (label v)
    c .leftInner ≠ c .rightInner ∧
    (c .leftInner = true → c .left = false) ∧ (c .rightInner = true → c .right = false) ∧
    (c .leftInner = false → gain .left = 0) ∧ (c .rightInner = false → gain .right = 0) ∧
    (c .leftInner = false → c .left = false → pref = false) ∧
    (c .rightInner = false → c .right = false → (!pref) = false) := by
  dsimp only at hstable ⊢
  simp only [selectorEdgeGains, hone] at hstable ⊢
  obtain ⟨hl, hr, hu, hv⟩ := hstable
  have hop := selector_inner_ne hu hv
  refine ⟨hop, selector_false_of_inner_true hl, selector_false_of_inner_true hr, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [h]
    cases side (label .left) <;> decide
  · intro h
    rw [h]
    cases side (label .right) <;> decide
  · intro hi hd
    have hn : side (label .rightInner) = true := by
      cases h : side (label .rightInner) <;> simp_all
    rw [hi, hd, hn] at hu
    exact (hu.resolve_left (by decide)).2.symm
  · intro hi hd
    have hn : side (label .leftInner) = true := by
      cases h : side (label .leftInner) <;> simp_all
    rw [hi, hd, hn] at hv
    exact (hv.resolve_left (by decide)).2.symm

end Cslib.Complexity.MaxCut
