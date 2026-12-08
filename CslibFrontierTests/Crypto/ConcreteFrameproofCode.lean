/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.FrameproofCode.Concrete
import CslibFrontierTests.Crypto.FrameproofCode
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete instantiation checks for frameproof codes

Worked finite instantiations exercising the general `Cslib.Crypto.Primitives.FrameproofCode`
game API directly:
- `1`-frameproof security vs `2`-colluder breaking for the 3-word binary code `{00, 11, 01}` via
  `succWithin_framingGame_of_isFrameproof` and `not_succWithin_framingGame_of_forager`;
- zero error at coalition size `2` and a probability-one framing attempt at size `3` for the
  existing Reed–Solomon fixture (`k = 2`, `ℓ = 3` over `ZMod 3`);
- the empty-coordinate (`Fin 0`) zero-budget branch distinguishing `∅` (`0`-error) from
  `{Fin.elim0}` (broken with probability `1` at `c = 0` via `inFeasibleSet_empty_iff`).
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteFrameproofCode

open Cslib.Crypto
open Cslib.Crypto.Primitives.FrameproofCode
open CslibFrontierTests.Crypto.FrameproofCode (rsCode3 rs3_frameproof_not_ipp_and_tight)
open scoped NNReal

private def twoWayMergeCode : Finset (Fin 2 → Bool) :=
  {![false, false], ![true, true], ![false, true]}

private def twoWayMergeAttempt : FramingAttempt (Fin 2) Bool where
  coalition := {![false, false], ![true, true]}
  word := ![false, true]

private theorem twoWayMergeCode_isFrameproof_one : IsFrameproof 1 twoWayMergeCode := by
  intro C _ hCcard w _ hw
  by_cases hzero : C = ∅
  · subst hzero
    exact absurd (inFeasibleSet_empty_iff.mp hw) (not_isEmpty_of_nonempty (Fin 2))
  · obtain ⟨u, huC⟩ := Finset.ne_empty_iff_nonempty.mp hzero
    have hsing : C = {u} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨huC, fun v hv => Finset.card_le_one.mp hCcard v hv u huC⟩
    subst hsing
    rw [inFeasibleSet_singleton_iff.mp hw]
    exact Finset.mem_singleton_self _

private theorem twoWayMerge_valid : twoWayMergeAttempt.IsValid 2 twoWayMergeCode := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [twoWayMergeAttempt, twoWayMergeCode, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  · simp only [twoWayMergeAttempt]
    exact Finset.card_le_two
  · simp only [twoWayMergeCode, twoWayMergeAttempt, Finset.mem_insert, Finset.mem_singleton,
      or_true]
  · intro hmem
    simp only [twoWayMergeAttempt, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact Bool.false_ne_true (congrFun h 1).symm
    · exact Bool.false_ne_true (congrFun h 0)
  · intro j
    fin_cases j
    · exact ⟨![false, false], by simp [twoWayMergeAttempt], rfl⟩
    · exact ⟨![true, true], by simp [twoWayMergeAttempt], rfl⟩

/-- `twoWayMergeCode` satisfies `0`-error `Game.SuccWithin` at `c = 1` via the general
`succWithin_framingGame_of_isFrameproof` theorem. -/
theorem frameproof_twoWayMerge_concrete_one :
    Game.SuccWithin
      (framingGame (fun _ => 1)
        (fun _ => ({![false, false], ![true, true], ![false, true]} : Finset (Fin 2 → Bool))))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  succWithin_framingGame_of_isFrameproof fun _ => twoWayMergeCode_isFrameproof_one

/-- `twoWayMergeAttempt` breaks `twoWayMergeCode` at `c = 2` via
`not_succWithin_framingGame_of_forager`. -/
theorem frameproof_twoWayMerge_refutes_two :
    ¬ Game.SuccWithin
        (framingGame (fun _ => 2)
          (fun _ => ({![false, false], ![true, true], ![false, true]} : Finset (Fin 2 → Bool))))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_framingGame_of_forager (n := 1) (r := ())
    (attempt := ⟨{![false, false], ![true, true]}, ![false, true]⟩)
    twoWayMerge_valid trivial (by norm_num)

example :
    Game.SuccWithin (framingGame (fun _ => 2) (fun _ => rsCode3))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  succWithin_framingGame_of_isFrameproof fun _ => rs3_frameproof_not_ipp_and_tight.1

example :
    ∃ attempt : FramingAttempt (Fin 3) (ZMod 3),
      Game.succProbability (framingGame (fun _ => 3) (fun _ => rsCode3)
        (framingForager attempt) 0) = 1 := by
  obtain ⟨_, _, _, notFrameproofThree, _⟩ := rs3_frameproof_not_ipp_and_tight
  exact exists_framingForager_of_not_isFrameproof notFrameproofThree

private def emptyCoordAttempt : FramingAttempt (Fin 0) Bool where
  coalition := ∅
  word := Fin.elim0

private theorem emptyCoordAttempt_valid :
    emptyCoordAttempt.IsValid 0 ({Fin.elim0} : Finset (Fin 0 → Bool)) := by
  refine ⟨Finset.empty_subset _, by simp [emptyCoordAttempt], Finset.mem_singleton_self _,
    Finset.notMem_empty _, inFeasibleSet_empty_iff.mpr inferInstance⟩

/-- Empty-coordinate (`Fin 0`) zero-budget boundary: `∅` has `0`-error security at `c = 0`, whereas
`{Fin.elim0}` is broken with probability `1` by the empty coalition `emptyCoordAttempt`. -/
theorem emptyCoord_zeroBudget_boundary :
    Game.SuccWithin (framingGame (fun _ => 0) (fun _ => (∅ : Finset (Fin 0 → Bool))))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.succProbability (framingGame (fun _ => 0) (fun _ => ({Fin.elim0} : Finset (Fin 0 → Bool)))
      (framingForager ⟨∅, Fin.elim0⟩) 0) = 1 ∧
    ¬ Game.SuccWithin (framingGame (fun _ => 0) (fun _ => ({Fin.elim0} : Finset (Fin 0 → Bool))))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨succWithin_framingGame_of_isFrameproof fun _ _ _ _ w hw =>
      absurd hw (Finset.notMem_empty w),
    succProbability_framingGame_forager_eq_one emptyCoordAttempt_valid,
    not_succWithin_framingGame_of_forager (n := 0) (r := ())
      emptyCoordAttempt_valid trivial (by norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteFrameproofCode
