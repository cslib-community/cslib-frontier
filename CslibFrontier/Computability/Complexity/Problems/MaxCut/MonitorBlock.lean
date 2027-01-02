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
# Gate-sized blocks of the monitor chain

A gate in Figure 5 of Elsässer and Tscheuschner (arXiv:1004.5329v3,
p. 9) has three successive detectors and a final detector-free report.
This file connects those four local gain conditions.
-/

public section

namespace Cslib.Complexity.MaxCut

/-- Natural-state coordinates for a gate's three detector monitors, its
report, and the boundary on each side. -/
structure MonitorBlockState where
  /-- The preceding gate's report (or the chain head). -/
  before : Bool
  /-- The monitor for the first input arm. -/
  first : Bool
  /-- The monitor for the lower arm. -/
  middle : Bool
  /-- The monitor for the second input arm. -/
  last : Bool
  /-- The detector-free report following the three detector monitors. -/
  report : Bool
  /-- The monitor immediately after the report. -/
  after : Bool

/-- A block's detector edge, with its weight and a flag for whether
its extra vote fails to cancel. -/
structure MonitorDetector where
  /-- The detector and its reference contribute the same vote. -/
  fault : Bool
  /-- The weight of the detector edge before the common scale. -/
  weight : ℤ

/-- A block following an unnatural report is unnatural. Conversely, a natural
report certifies a natural predecessor and that all three detectors cancel.
A block with a natural bias and predecessor cannot report unnatural unless
at least one detector fails to cancel. -/
theorem monitorBlock_spec (s : MonitorBlockState) (first middle last : MonitorDetector)
    {pref : Bool} {w : ℤ} (hw : 0 < w)
    (hf : 8 * w < first.weight) (hm : 4 * w < middle.weight) (hl : 2 * w < last.weight)
    (hfirst : StableWithBias
      (monitorGain s.before s.first s.middle first.fault (8 * w) first.weight) s.first pref)
    (hmiddle : StableWithBias
      (monitorGain s.first s.middle s.last middle.fault (4 * w) middle.weight) s.middle pref)
    (hlast : StableWithBias
      (monitorGain s.middle s.last s.report last.fault (2 * w) last.weight) s.last pref)
    (hreport : StableWithBias (monitorGain s.last s.report s.after false w 0) s.report pref) :
    (s.before = false → s.report = false) ∧
    (s.report = true →
      s.before = true ∧ first.fault = false ∧ middle.fault = false ∧ last.fault = false) ∧
    (s.before = true → pref = true → first.fault = false → middle.fault = false →
      last.fault = false → s.report = true) := by
  have backwards (hr : s.report = true) :
      s.before = true ∧ s.first = true ∧ s.middle = true ∧ s.last = true := by
    have hn₃ := monitor_prev_natural hw (by omega) hreport hr
    have hn₂ := monitor_prev_natural (by omega) (by omega) hlast hn₃
    have hn₁ := monitor_prev_natural (by omega) (by omega) hmiddle hn₂
    exact ⟨monitor_prev_natural (by omega) (by omega) hfirst hn₁, hn₁, hn₂, hn₃⟩
  have faultFree {prev state next : Bool} (a : MonitorDetector) {q : ℤ} (hq : 0 ≤ q)
      (ha : q < a.weight)
      (hs : StableWithBias (monitorGain prev state next a.fault q a.weight) state pref)
      (hn : state = true) : a.fault = false := by
    cases he : a.fault with
    | false => rfl
    | true =>
      rw [he] at hs
      exact Bool.noConfusion (hn.symm.trans (monitor_unnatural_of_fault hq ha hs))
  refine ⟨?_, ?_, ?_⟩
  · intro hprev
    by_contra h
    exact Bool.noConfusion (hprev.symm.trans (backwards (Bool.eq_true_of_not_eq_false h)).1)
  · intro hr
    obtain ⟨hp, h₁, h₂, h₃⟩ := backwards hr
    exact ⟨hp, faultFree first (by omega) hf hfirst h₁,
      faultFree middle (by omega) hm hmiddle h₂, faultFree last (by omega) hl hlast h₃⟩
  · intro hp hpref he₁ he₂ he₃
    rw [hp, hpref, he₁] at hfirst
    have h₁ := monitor_natural_of_pref (by omega) hfirst
    rw [h₁, hpref, he₂] at hmiddle
    have h₂ := monitor_natural_of_pref (by omega) hmiddle
    rw [h₂, hpref, he₃] at hlast
    have h₃ := monitor_natural_of_pref (by omega) hlast
    rw [h₃, hpref] at hreport
    exact monitor_natural_of_pref hw.le hreport

end Cslib.Complexity.MaxCut
