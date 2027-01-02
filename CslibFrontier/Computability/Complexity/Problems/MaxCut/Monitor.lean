/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Gain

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

/-- The four incident votes expressed in natural-state coordinates. -/
theorem monitorVotes_eq_gain (prev center next ref detector : Bool) (w A : ℤ) :
    vote center prev (2 * w) + vote center next w + vote center ref (A + w) +
      vote center detector A =
      monitorGain (prev != ref) (center == ref) (next != ref) (detector == ref) w A := by
  cases center <;> cases prev <;> cases next <;> cases ref <;> cases detector <;>
    simp [monitorGain, vote] <;> omega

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

/-- The three votes of a detector-free monitor in natural-state coordinates. -/
theorem plainMonitorVotes_eq_gain (prev center next ref : Bool) (w : ℤ) :
    vote center prev (2 * w) + vote center next w + vote center ref w =
      monitorGain (prev != ref) (center == ref) (next != ref) false w 0 := by
  simpa [monitorGain, vote] using monitorVotes_eq_gain prev center next ref ref w 0

end Cslib.Complexity.MaxCut
