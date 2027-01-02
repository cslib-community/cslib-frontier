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
# Natural states in the gate-monitor chain

In Figure 5 of Elsässer and Tscheuschner (arXiv:1004.5329v3, p. 9), successive
vertices have opposite natural colors. Expressing each color by whether it is
natural makes the same gain calculation apply at both kinds of interior vertex.
-/

public section

namespace Cslib.Complexity.MaxCut

/-- The signed core gain at an interior monitor in natural-state coordinates.
The previous and next edges have weights `2 * w` and `w`. The reference has
weight `A + w`, where `A` is the detector-edge weight. `fault` means the
detector and the reference have the same color; otherwise their `A` votes cancel. -/
def monitorGain (prev state next fault : Bool) (w A : ℤ) : ℤ :=
  vote state (!prev) (2 * w) + vote state (!next) w + vote state true w +
    if fault then vote state true (2 * A) else 0

/-- The ports in the incident edge slice of an interior monitor. -/
inductive MonitorVertex
  | prev | center | next | reference | detector
  deriving DecidableEq

/-- The four edges at an interior monitor in Figure 5. The detector edge in this
slice is the same edge as the gamma-to-monitor edge in Figure 4. -/
def monitorEdges (label : MonitorVertex ↪ ℕ) (w A : ℕ) : List WeightedEdge :=
  let e (v : MonitorVertex) (weight : ℕ) : WeightedEdge := ⟨label .center, label v, weight⟩
  [e .prev (2 * w), e .next w, e .reference (A + w), e .detector A]

/-- The four incident votes expressed in natural-state coordinates. -/
theorem monitorVotes_eq_gain (prev center next ref detector : Bool) (w A : ℤ) :
    vote center prev (2 * w) + vote center next w + vote center ref (A + w) +
      vote center detector A =
      monitorGain (prev != ref) (center == ref) (next != ref) (detector == ref) w A := by
  cases center <;> cases prev <;> cases next <;> cases ref <;> cases detector <;>
    simp [monitorGain, vote] <;> omega

/-- Reading the center relative to its reference and its chain neighbors
relative to the opposite color gives exactly `monitorGain`. -/
theorem vertexGain_monitorEdges (label : MonitorVertex ↪ ℕ) (side : ℕ → Bool) (w A : ℕ) :
    let c (v : MonitorVertex) := side (label v)
    vertexGain (monitorEdges label w A) side (label .center) =
      monitorGain (c .prev != c .reference) (c .center == c .reference)
        (c .next != c .reference) (c .detector == c .reference) w A := by
  dsimp only
  have h : vertexGain (monitorEdges label w A) side (label .center) =
      vote (side (label .center)) (side (label .prev)) (2 * (w : ℤ)) +
      vote (side (label .center)) (side (label .next)) w +
      vote (side (label .center)) (side (label .reference)) ((A : ℤ) + w) +
      vote (side (label .center)) (side (label .detector)) A := by
    unfold vertexGain
    rw [cutWeight_flip_sub_eq_edgeVotes]
    simp [monitorEdges, edgeVote, label.injective.eq_iff, add_assoc]
  rw [h]
  exact monitorVotes_eq_gain _ _ _ _ _ _ _

/-- An unnatural previous state propagates along the chain even if the bias
prefers the natural state. -/
theorem monitor_unnatural_of_prev {state next fault pref : Bool} {w A : ℤ}
    (hw : 0 < w) (hA : 0 ≤ A)
    (h : StableWithBias (monitorGain false state next fault w A) state pref) :
    state = false := by
  cases state <;> cases next <;> cases fault <;>
    simp_all [monitorGain, StableWithBias, vote] <;> omega

/-- If the detector and reference agree, their common weight forces the
unnatural state as soon as one detector edge outweighs the forward link. -/
theorem monitor_unnatural_of_fault {prev state next pref : Bool} {w A : ℤ}
    (hw : 0 ≤ w) (hA : w < A)
    (h : StableWithBias (monitorGain prev state next true w A) state pref) :
    state = false := by
  cases state <;> cases prev <;> cases next <;>
    simp_all [monitorGain, StableWithBias, vote] <;> omega

private example :
    StableWithBias (monitorGain true true true true 8 8) true true ∧
      0 < monitorGain true true true true 8 9 := by decide

/-- A natural monitor followed by an unnatural one can only be stable if
its bias prefers the natural state. -/
theorem monitor_pref_natural_of_next {prev fault pref : Bool} {w A : ℤ}
    (hw : 0 ≤ w) (hA : 0 ≤ A)
    (h : StableWithBias (monitorGain prev true false fault w A) true pref) :
    pref = true := by
  cases pref <;> cases prev <;> cases fault <;>
    simp_all [monitorGain, StableWithBias, vote] <;> omega

/-- Without a detector fault, a natural bias following a natural predecessor
forces a natural state, regardless of the following vertex. -/
theorem monitor_natural_of_pref {state next : Bool} {w A : ℤ}
    (hw : 0 ≤ w) (h : StableWithBias (monitorGain true state next false w A) state true) :
    state = true := by
  cases state <;> cases next <;> simp_all [monitorGain, StableWithBias, vote] <;> omega

/-- A natural monitor must have a natural predecessor. -/
theorem monitor_prev_natural {prev state next fault pref : Bool} {w A : ℤ}
    (hw : 0 < w) (hA : 0 ≤ A)
    (h : StableWithBias (monitorGain prev state next fault w A) state pref)
    (hn : state = true) :
    prev = true := by
  cases prev with
  | false => exact Bool.noConfusion (hn.symm.trans (monitor_unnatural_of_prev hw hA h))
  | true => rfl

/-- At a transition from a natural predecessor to an unnatural successor,
the detector-free core is tied and the bias decides the state. -/
theorem monitor_eq_pref_of_transition {state pref : Bool} {w A : ℤ}
    (h : StableWithBias (monitorGain true state false false w A) state pref) :
    state = pref := by
  have hz : monitorGain true state false false w A = 0 := by
    cases state <;> simp [monitorGain, vote] <;> omega
  rw [hz] at h
  simpa [StableWithBias] using h

/-- When all three detectors cancel, a monitor block between a natural and an
unnatural state follows its common bias. -/
theorem monitor_block_eq_pref {zHigh y zLow pref : Bool} {wHigh wMid wLow : ℤ}
    (hHigh : 0 ≤ wHigh) (hMid : 0 ≤ wMid) (hLow : 0 ≤ wLow)
    (high : StableWithBias (monitorGain true zHigh y false wHigh 0) zHigh pref)
    (mid : StableWithBias (monitorGain zHigh y zLow false wMid 0) y pref)
    (low : StableWithBias (monitorGain y zLow false false wLow 0) zLow pref) :
    zHigh = pref ∧ y = pref ∧ zLow = pref := by
  cases pref with
  | false =>
    have undo {prev state : Bool} {w : ℤ} (hw : 0 ≤ w)
        (h : StableWithBias (monitorGain prev state false false w 0) state false) :
        state = false := by
      cases state with
      | false => rfl
      | true => exact Bool.noConfusion (monitor_pref_natural_of_next hw (by omega) h)
    have hz := undo hLow low
    rw [hz] at mid
    have hy := undo hMid mid
    rw [hy] at high
    exact ⟨undo hHigh high, hy, hz⟩
  | true =>
    have hz := monitor_natural_of_pref hHigh high
    rw [hz] at mid
    have hy := monitor_natural_of_pref hMid mid
    rw [hy] at low
    exact ⟨hz, hy, monitor_natural_of_pref hLow low⟩

/-- The chain head and the two report vertices have no detector edges.
Their incoming, outgoing, and reference ports are the same as for a detector
slice; at the head the incoming port is the opposite-color reference. -/
inductive PlainMonitorVertex
  | prev | center | next | reference
  deriving DecidableEq

/-- The three edges at a detector-free Figure 5 monitor.
For the head, the incoming port is pinned to its natural color. -/
def plainMonitorEdges (label : PlainMonitorVertex ↪ ℕ) (w : ℕ) : List WeightedEdge :=
  let e (v : PlainMonitorVertex) (weight : ℕ) := WeightedEdge.mk (label .center) (label v) weight
  [e .prev (2 * w), e .next w, e .reference w]

/-- The three votes of a detector-free monitor in natural-state coordinates. -/
theorem plainMonitorVotes_eq_gain (prev center next ref : Bool) (w : ℤ) :
    vote center prev (2 * w) + vote center next w + vote center ref w =
      monitorGain (prev != ref) (center == ref) (next != ref) false w 0 := by
  simpa [monitorGain, vote] using monitorVotes_eq_gain prev center next ref ref w 0

/-- The chain head and reports satisfy the same gain formula as a monitor
whose detector and extra reference weight cancel. -/
theorem vertexGain_plainMonitorEdges (label : PlainMonitorVertex ↪ ℕ)
    (side : ℕ → Bool) (w : ℕ) :
    let c (v : PlainMonitorVertex) := side (label v)
    vertexGain (plainMonitorEdges label w) side (label .center) =
      monitorGain (c .prev != c .reference) (c .center == c .reference)
        (c .next != c .reference) false w 0 := by
  dsimp only
  have h : vertexGain (plainMonitorEdges label w) side (label .center) =
      vote (side (label .center)) (side (label .prev)) (2 * (w : ℤ)) +
      vote (side (label .center)) (side (label .next)) w +
      vote (side (label .center)) (side (label .reference)) w := by
    unfold vertexGain
    rw [cutWeight_flip_sub_eq_edgeVotes]
    simp [plainMonitorEdges, edgeVote, label.injective.eq_iff, add_assoc]
  rw [h]
  exact plainMonitorVotes_eq_gain _ _ _ _ _

end Cslib.Complexity.MaxCut
