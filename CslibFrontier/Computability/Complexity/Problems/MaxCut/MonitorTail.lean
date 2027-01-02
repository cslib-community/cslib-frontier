/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Monitor

/-!
# Bottom monitor pair for two weighted-cut circuits

The two bottom monitors in Figure 5 of Elsässer and Tscheuschner
(arXiv:1004.5329v3, p. 9) have extra edges to the selectors. Unlike an
interior block, their reset condition depends on which selector is active.
-/

public section

namespace Cslib.Complexity.MaxCut

/-- The bottom monitors, their predecessor, and their reference and selector ports. -/
inductive MonitorTailVertex
  | previous | y | z | ownSelector | otherSelector | zero | one
  deriving DecidableEq

/-- The edge slice incident to `y₀` or `z₀`, without the two balancing
reference edges at the selectors. The edge to `z₁` is shared with the chain. -/
@[expose] def monitorTailEdges (label : MonitorTailVertex → ℕ) : List WeightedEdge :=
  let e (u v : MonitorTailVertex) (w : ℕ) : WeightedEdge := ⟨label u, label v, w⟩
  [e .previous .y 16, e .y .z 4, e .y .one 4, e .y .ownSelector 8,
    e .z .zero 1, e .z .zero 1, e .z .otherSelector 2]

private theorem monitorTail_y_gain (label : MonitorTailVertex ↪ ℕ) (side : ℕ → Bool) :
    let c (v : MonitorTailVertex) := side (label v)
    vertexGain (monitorTailEdges label) side (label .y) =
      vote (c .y) (c .previous) 16 + vote (c .y) (c .z) 4 +
        vote (c .y) (c .one) 4 + vote (c .y) (c .ownSelector) 8 := by
  unfold vertexGain
  rw [cutWeight_flip_sub_eq_edgeVotes]
  simp [monitorTailEdges, edgeVote, label.injective.eq_iff, add_assoc]

private theorem monitorTail_z_gain (label : MonitorTailVertex ↪ ℕ) (side : ℕ → Bool) :
    let c (v : MonitorTailVertex) := side (label v)
    vertexGain (monitorTailEdges label) side (label .z) =
      vote (c .z) (c .y) 4 + vote (c .z) (c .zero) 1 +
        vote (c .z) (c .zero) 1 + vote (c .z) (c .otherSelector) 2 := by
  unfold vertexGain
  rw [cutWeight_flip_sub_eq_edgeVotes]
  simp [monitorTailEdges, edgeVote, label.injective.eq_iff, add_assoc]

private theorem monitorTail_y_conditions {prev y z own pref : Bool}
    (h : StableWithBias (vote y prev 16 + vote y z 4 + vote y true 4 + vote y own 8) y pref) :
    (prev = true → y = false) ∧ (pref = true → prev = false → y = true) ∧
    (pref = false → own = true → z = true → y = false) := by
  cases prev <;> cases y <;> cases z <;> cases own <;> cases pref <;>
    simp_all [StableWithBias, vote]

private theorem monitorTail_z_conditions {y z other pref : Bool}
    (h : StableWithBias (vote z y 4 + vote z false 1 + vote z false 1 + vote z other 2)
      z (!pref)) :
    (y = false → z = true) ∧ (pref = true → y = true → z = false) ∧
    (pref = false → other = false → z = true) := by
  cases y <;> cases z <;> cases other <;> cases pref <;> simp_all [StableWithBias, vote]

/-- An unnatural predecessor forces an unnatural bottom pair. A natural
predecessor and natural bias give a natural pair. An unnatural bias with the
indicated selector colors forces the pair to reset from the bottom. -/
private theorem monitorTailEdges_spec (label : MonitorTailVertex ↪ ℕ) (side : ℕ → Bool)
    (pref : Bool)
    (hzero : side (label .zero) = false) (hone : side (label .one) = true)
    (hstable :
      let c (v : MonitorTailVertex) := side (label v)
      StableWithBias (vertexGain (monitorTailEdges label) side (label .y)) (c .y) pref ∧
      StableWithBias (vertexGain (monitorTailEdges label) side (label .z)) (c .z) (!pref)) :
    let c (v : MonitorTailVertex) := side (label v)
    (c .previous = true → c .y = false ∧ c .z = true) ∧
    (pref = true → c .previous = false → c .y = true ∧ c .z = false) ∧
    (pref = false → c .ownSelector = true → c .otherSelector = false →
      c .y = false ∧ c .z = true) := by
  dsimp only at hstable ⊢
  simp only [monitorTail_y_gain, monitorTail_z_gain, hzero, hone] at hstable
  obtain ⟨hy₁, hy₂, hy₃⟩ := monitorTail_y_conditions hstable.1
  obtain ⟨hz₁, hz₂, hz₃⟩ := monitorTail_z_conditions hstable.2
  refine ⟨fun hp => ⟨hy₁ hp, hz₁ (hy₁ hp)⟩, ?_, ?_⟩
  · intro hn hp
    have hy := hy₂ hn hp
    exact ⟨hy, hz₂ hn hy⟩
  · intro ha hd ho
    have hz := hz₃ ha ho
    exact ⟨hy₃ ha hd hz, hz⟩

/-- The bottom `y` agrees with the report. The bottom `z` is unnatural if
the report is unnatural, and natural if both the report and bias are natural.
For an unnatural bias, the two selector colors can force an unnatural report
by forcing the bottom pair to reset. -/
theorem monitorTail_report (label : MonitorTailVertex ↪ ℕ) (side : ℕ → Bool)
    {previous report pref : Bool} {wy wz : ℤ}
    (hwy : 0 ≤ wy) (hwz : 0 < wz)
    (hzero : side (label .zero) = false) (hone : side (label .one) = true)
    (hstable :
      StableWithBias (vertexGain (monitorTailEdges label) side (label .y))
        (side (label .y)) pref ∧
      StableWithBias (vertexGain (monitorTailEdges label) side (label .z))
        (side (label .z)) (!pref))
    (hy : StableWithBias (monitorGain previous report (!side (label .previous)) false wy 0)
      report pref)
    (hz : StableWithBias
      (monitorGain report (!side (label .previous)) (side (label .y)) false wz 0)
      (!side (label .previous)) pref) :
    side (label .y) = report ∧
    (report = false → side (label .z) = true) ∧
    (pref = true → report = true → side (label .z) = false) ∧
    (pref = false → side (label .ownSelector) = true → side (label .otherSelector) = false →
      report = false) := by
  obtain ⟨hreset, hnatural, hselect⟩ := monitorTailEdges_spec label side pref hzero hone hstable
  have hfalse (hr : report = false) : side (label .y) = false ∧ side (label .z) = true := by
    rw [hr] at hz
    have hn := monitor_unnatural_of_prev hwz (by omega) hz
    exact hreset (by simpa using hn)
  have htrue (hp : pref = true) (hr : report = true) :
      side (label .y) = true ∧ side (label .z) = false := by
    rw [hp, hr] at hz
    have hn := monitor_natural_of_pref hwz.le hz
    exact hnatural hp (by simpa using hn)
  have hreport : side (label .y) = report := by
    cases hr : report with
    | false => exact (hfalse hr).1
    | true =>
      cases hp : pref with
      | true => exact (htrue hp hr).1
      | false =>
        by_contra hf
        have hf' : side (label .y) = false := Bool.eq_false_of_not_eq_true hf
        have hlink : (!side (label .previous)) = true := by
          by_contra hl
          have hl' : (!side (label .previous)) = false := Bool.eq_false_of_not_eq_true hl
          rw [hr, hl'] at hy
          have hh := monitor_pref_natural_of_next hwy (by omega) hy
          exact Bool.noConfusion (hp.symm.trans hh)
        rw [hlink, hf'] at hz
        have hh := monitor_pref_natural_of_next hwz.le (by omega) hz
        exact Bool.noConfusion (hp.symm.trans hh)
  exact ⟨hreport, fun hr => (hfalse hr).2, fun hp hr => (htrue hp hr).2,
    fun hp hd ho => hreport.symm.trans (hselect hp hd ho).1⟩

end Cslib.Complexity.MaxCut
