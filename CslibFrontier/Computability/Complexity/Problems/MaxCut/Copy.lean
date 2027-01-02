/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Gain

/-!
# Flip inequalities for the conditional copy gadget

The thirteen type-7 core edges in Figure 7 of Elsässer and Tscheuschner
(arXiv:1004.5329v3, p. 10) copy a bit when the control is false and both sources
agree. When the control is true, each source has zero gain from these edges.
Other edges in the figure are not part of the core: in particular, the type-6
edge supplies the opposite color at `d̂`, which is a hypothesis here.
-/

public section

namespace Cslib.Complexity.MaxCut

private theorem copy_path {η relay μ x : Bool}
    (hrelay : vote relay η 3 + vote relay μ 2 ≤ 0)
    (hμ : vote μ relay 2 + vote μ x 1 ≤ 0) :
    η = μ ∧ relay = !η := by
  cases η <;> cases relay <;> cases μ <;> cases x <;> simp_all [vote]

private theorem copy_left {d w η θ : Bool} {p : ℤ} (hp : 4 ≤ p)
    (h : vote θ d p + vote θ false p + vote θ w 2 + vote θ η 4 ≤ 0) :
    θ = if d then !η else true := by
  cases d <;> cases w <;> cases η <;> cases θ <;> simp_all [vote] <;> omega

private theorem copy_right {d w η θ : Bool}
    (h : vote θ (!d) 4 + vote θ true 4 + vote θ w 2 + vote θ η 4 ≤ 0) :
    θ = if d then !η else false := by
  cases d <;> cases w <;> cases η <;> cases θ <;> simp_all [vote]

private theorem copy_agree {w η relay : Bool}
    (h : vote η true 4 + vote η false 4 + vote η w 2 + vote η w 2 + vote η relay 3 ≤ 0) :
    η = !w := by
  cases w <;> cases η <;> cases relay <;> simp_all [vote]

private theorem vote_not_add (a b : Bool) (w : ℤ) :
    vote a (!b) w + vote a b w = 0 := by
  cases a <;> cases b <;> simp [vote]

private theorem conditional_copy {d w₁ w₂ x η relay μ θ₁ θ₂ : Bool} {p : ℤ} (hp : 4 ≤ p)
    (h₁ : vote θ₁ d p + vote θ₁ false p + vote θ₁ w₁ 2 + vote θ₁ η 4 ≤ 0)
    (h₂ : vote θ₂ (!d) 4 + vote θ₂ true 4 + vote θ₂ w₂ 2 + vote θ₂ η 4 ≤ 0)
    (hη : vote η θ₁ 4 + vote η θ₂ 4 + vote η w₁ 2 + vote η w₂ 2 + vote η relay 3 ≤ 0)
    (hrelay : vote relay η 3 + vote relay μ 2 ≤ 0)
    (hμ : vote μ relay 2 + vote μ x 1 ≤ 0) :
    η = μ ∧
    (d = true → vote w₁ θ₁ 2 + vote w₁ η 2 = 0 ∧
      vote w₂ θ₂ 2 + vote w₂ η 2 = 0) ∧
    (d = false → w₁ = w₂ → relay = w₁) := by
  obtain ⟨hημ, hrelayη⟩ := copy_path hrelay hμ
  have hleft := copy_left hp h₁
  have hright := copy_right h₂
  refine ⟨hημ, ?_, ?_⟩
  · intro hd
    rw [ite_eq_left hd] at hleft hright
    rw [hleft, hright, vote_not_add, vote_not_add]
    exact ⟨rfl, rfl⟩
  · intro hd hw
    rw [ite_eq_right (hd.trans_ne Bool.false_ne_true)] at hleft hright
    have hn : η = !w₁ := by
      rw [hleft, hright, ← hw] at hη
      exact copy_agree hη
    rw [hrelayη, hn, Bool.not_not]

/-- Vertices of a conditional copy gadget. Its opposed control and two references
are protected externally; its five internal vertices are checked for stability. -/
inductive CopyVertex
  | control | opposedControl | zero | one | leftSource | rightSource | target
  | leftSwitch | rightSwitch | junction | relay | driver
  deriving DecidableEq

/-- The thirteen type-7 core edges of Figure 7, excluding its other edges. -/
def copyEdges (label : CopyVertex → ℕ) (p : ℕ) : List WeightedEdge :=
  let e (u v : CopyVertex) (w : ℕ) : WeightedEdge := ⟨label u, label v, w⟩
  [e .leftSwitch .control p, e .leftSwitch .zero p, e .leftSwitch .leftSource 2,
   e .leftSwitch .junction 4, e .rightSwitch .opposedControl 4, e .rightSwitch .one 4,
   e .rightSwitch .rightSource 2, e .rightSwitch .junction 4, e .junction .leftSource 2,
   e .junction .rightSource 2, e .junction .relay 3, e .relay .driver 2, e .driver .target 1]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The copy path can be emitted from its binary labels and control weight. -/
theorem copyEdges_polyTime {α : Type} {enc : α ↪ List Bool}
    {label : α → CopyVertex → ℕ} {weight : α → ℕ}
    (hl : ∀ v, ComputableInPolyTime (fun x => label x v) enc encNat)
    (hw : ComputableInPolyTime weight enc encNat) :
    ComputableInPolyTime (fun x => copyEdges (label x) (weight x))
      enc (encList encWeightedEdge) := by
  dsimp only [copyEdges]
  repeat' first
    | apply cons'
    | exact encWeightedEdge_mk_polyTime (hl _) (hl _) hw
    | exact encWeightedEdge_mk_polyTime (hl _) (hl _) (const _)
    | exact const []

/-- Every endpoint of a copy path is one of its supplied ports. -/
theorem exists_label_of_mem_copyEndpoints {label : CopyVertex → ℕ} {p v : ℕ}
    (hv : v ∈ endpoints (copyEdges label p)) : ∃ a, label a = v := by
  change v ∈ ([.leftSwitch, .control, .leftSwitch, .zero, .leftSwitch, .leftSource,
    .leftSwitch, .junction, .rightSwitch, .opposedControl, .rightSwitch, .one,
    .rightSwitch, .rightSource, .rightSwitch, .junction, .junction, .leftSource,
    .junction, .rightSource, .junction, .relay, .relay, .driver, .driver, .target] :
      List CopyVertex).map label at hv
  obtain ⟨a, _, he⟩ := List.mem_map.mp hv
  exact ⟨a, he⟩

private theorem copyEdges_gain (label : CopyVertex ↪ ℕ) (p : ℕ) (side : ℕ → Bool)
    (v : CopyVertex) :
    vertexGain (copyEdges label p) side (label v) =
      let c (i : CopyVertex) := side (label i)
      match v with
      | .leftSwitch => vote (c v) (c .control) p + vote (c v) (c .zero) p +
          vote (c v) (c .leftSource) 2 + vote (c v) (c .junction) 4
      | .rightSwitch => vote (c v) (c .opposedControl) 4 + vote (c v) (c .one) 4 +
          vote (c v) (c .rightSource) 2 + vote (c v) (c .junction) 4
      | .junction => vote (c v) (c .leftSwitch) 4 + vote (c v) (c .rightSwitch) 4 +
          vote (c v) (c .leftSource) 2 + vote (c v) (c .rightSource) 2 + vote (c v) (c .relay) 3
      | .relay => vote (c v) (c .junction) 3 + vote (c v) (c .driver) 2
      | .driver => vote (c v) (c .relay) 2 + vote (c v) (c .target) 1
      | .leftSource => vote (c v) (c .leftSwitch) 2 + vote (c v) (c .junction) 2
      | .rightSource => vote (c v) (c .rightSwitch) 2 + vote (c v) (c .junction) 2
      | .target => vote (c v) (c .driver) 1
      | .control => vote (c v) (c .leftSwitch) p
      | .opposedControl => vote (c v) (c .rightSwitch) 4
      | .zero => vote (c v) (c .leftSwitch) p
      | .one => vote (c v) (c .rightSwitch) 4 := by
  unfold vertexGain
  rw [cutWeight_flip_sub_eq_edgeVotes]
  cases v <;> simp [copyEdges, edgeVote, label.injective.eq_iff, add_assoc]

/-- The target prefers the relay bit regardless of the source bits and control
mode. The driver's weight-two edge to the relay dominates its weight-one edge to the target. -/
theorem copyEdges_targetGain_eq_relay (label : CopyVertex ↪ ℕ) (p : ℕ) (side : ℕ → Bool)
    (hd : vertexGain (copyEdges label p) side (label .driver) ≤ 0) :
    vertexGain (copyEdges label p) side (label .target) =
      if side (label .target) = side (label .relay) then -1 else 1 := by
  simp only [copyEdges_gain] at hd ⊢
  have hun : side (label .driver) = !(side (label .relay)) := by
    cases hdriver : side (label .driver) <;> cases hrelay : side (label .relay) <;>
      cases htarget : side (label .target) <;> simp_all [vote]
  rw [hun]
  exact (show ∀ x r : Bool, vote x (!r) 1 = if x = r then -1 else 1 by decide) _ _

/-- The driver reads the junction color in either mode. Stability gives zero inactive
gain on both sources, and a strict active preference for the agreed source color. -/
theorem copyEdges_spec (label : CopyVertex ↪ ℕ) (p : ℕ) (side : ℕ → Bool) (hp : 4 ≤ p)
    (hzero : side (label .zero) = false) (hone : side (label .one) = true)
    (hcontrol : side (label .opposedControl) = !(side (label .control)))
    (hstable : ∀ v ∈ ([.leftSwitch, .rightSwitch, .junction, .relay, .driver] : List CopyVertex),
      vertexGain (copyEdges label p) side (label v) ≤ 0) :
    let gain (v : CopyVertex) := vertexGain (copyEdges label p) side (label v)
    let c (v : CopyVertex) := side (label v)
    c .junction = c .driver ∧
    (c .control = true → gain .leftSource = 0 ∧ gain .rightSource = 0) ∧
    (c .control = false → c .leftSource = c .rightSource → c .relay = c .leftSource ∧
      gain .target = if c .target = c .leftSource then -1 else 1) := by
  dsimp only
  have hs (v : CopyVertex)
      (hv : v ∈ ([.leftSwitch, .rightSwitch, .junction, .relay, .driver] : List CopyVertex)) :=
    hstable v hv
  have hleft := hs .leftSwitch (by decide)
  have hright := hs .rightSwitch (by decide)
  have hjunction := hs .junction (by decide)
  have hrelay := hs .relay (by decide)
  have hdriver := hs .driver (by decide)
  have htarget := copyEdges_targetGain_eq_relay label p side hdriver
  simp only [copyEdges_gain, hzero, hone, hcontrol] at hleft hright hjunction hrelay hdriver
  obtain ⟨hpath, hinactive, hactive⟩ :=
    conditional_copy (by omega : (4 : ℤ) ≤ p) hleft hright hjunction hrelay hdriver
  refine ⟨hpath, by simpa only [copyEdges_gain] using hinactive, fun hc hw => ?_⟩
  have hr := hactive hc hw
  exact ⟨hr, by simpa only [hr] using htarget⟩

/-- Stable internal vertices of the enlarged graph satisfy the core conditions
when external edges cannot offset one unit of scaled gain. -/
theorem copyEdges_spec_of_scaled_append (label : CopyVertex ↪ ℕ) (p k : ℕ)
    (F : List WeightedEdge) (side : ℕ → Bool) (hp : 4 ≤ p)
    (hzero : side (label .zero) = false) (hone : side (label .one) = true)
    (hcontrol : side (label .opposedControl) = !(side (label .control)))
    (hstable : ∀ v ∈ ([.leftSwitch, .rightSwitch, .junction, .relay, .driver] : List CopyVertex),
      -(k : ℤ) < vertexGain F side (label v) ∧
        vertexGain (scaleWeights k (copyEdges label p) ++ F) side (label v) ≤ 0) :
    let gain (v : CopyVertex) := vertexGain (scaleWeights k (copyEdges label p)) side (label v)
    let c (v : CopyVertex) := side (label v)
    c .junction = c .driver ∧
    (c .control = true → gain .leftSource = 0 ∧ gain .rightSource = 0) ∧
    (c .control = false → c .leftSource = c .rightSource → c .relay = c .leftSource ∧
      gain .target = if c .target = c .leftSource then -(k : ℤ) else k) := by
  have h := copyEdges_spec label p side hp hzero hone hcontrol fun v hv =>
    vertexGain_nonpos_of_scaled_append (hstable v hv).1 (hstable v hv).2
  dsimp only at h
  obtain ⟨hpath, hinactive, hactive⟩ := h
  simp only [vertexGain_scaleWeights]
  refine ⟨hpath, ?_, ?_⟩
  · intro hd
    obtain ⟨hl, hr⟩ := hinactive hd
    simp [hl, hr]
  · intro hd hw
    obtain ⟨hr, ht⟩ := hactive hd hw
    refine ⟨hr, ?_⟩
    rw [ht]
    split <;> simp_all

private def exampleLabel : CopyVertex ↪ ℕ where
  toFun
    | .control => 0
    | .opposedControl => 1
    | .zero => 2
    | .one => 3
    | .leftSource => 4
    | .rightSource => 5
    | .target => 6
    | .leftSwitch => 7
    | .rightSwitch => 8
    | .junction => 9
    | .relay => 10
    | .driver => 11
  inj' := by
    intro u v
    cases u <;> cases v <;> decide

private example :
    let side (v : ℕ) := [1, 3, 4, 5, 7, 10].contains v
    let E := copyEdges exampleLabel 4
    ([.leftSwitch, .rightSwitch, .junction, .relay, .driver] : List CopyVertex).all
        (fun v => decide (vertexGain E side (exampleLabel v) ≤ 0)) = true ∧
      side (exampleLabel .junction) = side (exampleLabel .driver) ∧
      vertexGain E side (exampleLabel .target) = 1 := by
  decide

private example :
    let side (v : ℕ) := [0, 3, 4, 7, 8, 10].contains v
    let E := copyEdges exampleLabel 4
    ([.leftSwitch, .rightSwitch, .junction, .relay, .driver] : List CopyVertex).all
        (fun v => decide (vertexGain E side (exampleLabel v) ≤ 0)) = true ∧
      side (exampleLabel .junction) = side (exampleLabel .driver) ∧
      vertexGain E side (exampleLabel .leftSource) = 0 ∧
      vertexGain E side (exampleLabel .rightSource) = 0 := by
  decide

end Cslib.Complexity.MaxCut
