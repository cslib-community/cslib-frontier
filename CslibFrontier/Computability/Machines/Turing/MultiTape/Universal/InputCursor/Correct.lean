/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Transition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InPlace
import Mathlib.Tactic.Linarith

/-! # The live input observation and persistent cache along every simulated run prefix -/

@[expose] public section

namespace Turing.MultiTapeTM.Universal.InputCursor

/-- The actual tagged sample deposited by the two physical cursor routines. -/
def observation (x : List ℕ) (p cap : ℕ) : Observation :=
  let token := ((0 :: x)[p]?).map (min cap)
  if p = 0 then .inr token else .inl token

theorem eObservation_observation (x : List ℕ) (p cap : ℕ) :
    eObservation (observation x p cap) =
      [decide (p = 0)] ++ eSym (((0 :: x)[p]?).map (min cap)) := by
  by_cases h : p = 0 <;> simp [observation, h, eObservation]

/-- The pending movement for one exact simulated transition, using only the local head marker. -/
def motion (d : Desc) (x : List ℕ) (c : SCfg) : SignType :=
  markerMove c.withInputMarker.inputPos
    (stepWith d c.withInputMarker (inputSymbol x c.inputPos)).1.inputPos

/-- The movement stored at a checkpoint, initially stationary. -/
def pendingMove (d : Desc) (x : List ℕ) : ℕ → SignType
  | 0 => 0
  | j + 1 => motion d x (run d x j)

/-- The persistent cache at a simulated checkpoint. The absolute input position lives only on
the physical tape: its cache field is the constant zero. -/
def snapshot (d : Desc) (x : List ℕ) (j : ℕ) : Cache :=
  ⟨d, resetHead (run d x j), pendingMove d x j⟩

/-- The transition request at a checkpoint, with the first unmatchable symbol as a cutoff. -/
def request (d : Desc) (x : List ℕ) (j : ℕ) : Request :=
  (snapshot d x j, observation x (run d x j).inputPos (descLen d + 1))

private theorem ctx_request (d : Desc) (x : List ℕ) (j : ℕ) :
    requestCtx (request d x j) =
    ((d, (run d x j).withInputMarker),
      (inputSymbol x (run d x j).inputPos).map (min (descLen d + 1))) := by
  generalize h : run d x j = c
  dsimp only [request, snapshot, requestCtx, resetHead]
  rw [h]
  obtain ⟨q, p, ts⟩ := c
  cases p <;> simp [observation, SCfg.withInputMarker, inputSymbol, List.head?_drop]

private theorem step_request (d : Desc) (x : List ℕ) (j : ℕ) :
    let ctx := requestCtx (request d x j)
    stepWith ctx.desc ctx.cfg ctx.sym =
      stepWith d (run d x j).withInputMarker (inputSymbol x (run d x j).inputPos) := by
  rw [ctx_request]; exact stepWith_clip d _ _ _ (by omega)

/-- One native transition callback computes the next checkpoint's cache and movement. -/
theorem update_request (d : Desc) (x : List ℕ) (j : ℕ) :
    update (request d x j) = snapshot d x (j + 1) := by
  have hfull := stepWith_withInputMarker d (run d x j) (inputSymbol x (run d x j).inputPos)
  dsimp only [update]
  rw [step_request, ctx_request]
  simp [snapshot, resetHead, pendingMove, motion, run_succ, step_eq_stepWith, hfull]

/-- The output callback emits exactly the source transition's optional symbol, in the framing
of `encList encUnary`. -/
theorem emit_request (d : Desc) (x : List ℕ) (j : ℕ) :
    emit (request d x j) =
      (step d x (run d x j)).2.elim [] (fun n => delimit (encUnary n)) := by
  dsimp only [emit]
  rw [step_request, step_eq_stepWith]
  exact congrArg (fun z => z.2.elim [] (fun n => delimit (encUnary n)))
    (stepWith_withInputMarker d (run d x j) (inputSymbol x (run d x j).inputPos)).symm

/-- The native packet is formed by appending the physical sample to the persistent cache. -/
theorem encode_request (d : Desc) (x : List ℕ) (j : ℕ) :
    eRequest (request d x j) = eStored (snapshot d x j) ++
      [decide ((run d x j).inputPos = 0)] ++
      eSym (((0 :: x)[(run d x j).inputPos]?).map (min (descLen d + 1))) := by
  simp [request, eRequest, eStored, eObservation_observation, encProd_apply]

/-- The complete live request, including the description, cache and bounded sample, fits
linearly in the description length times the number of visited simulated work cells. -/
theorem length_request_le (d : Desc) (x : List ℕ) (j : ℕ) :
    (eRequest (request d x j)).length ≤
      256 * ((descLen d + 1) * (simSpace d x j + 1)) := by
  have hc := length_eCfg_set_inputPos_le_space d x j 0 0 (by omega)
  change (eCfg (resetHead (run d x j))).length ≤ _ at hc
  have hm : (encSign (pendingMove d x j)).length ≤ 1 := by cases pendingMove d x j <;> decide
  have ho : (eSym (((0 :: x)[(run d x j).inputPos]?).map (min (descLen d + 1)))).length ≤
      descLen d + 2 := by
    cases (0 :: x)[(run d x j).inputPos]? <;> simp
  simp only [request, eRequest, length_encProd, eCache_apply, snapshot,
    eObservation_observation, List.length_append, List.length_singleton]
  simp only [cfgSpaceBound, show (encNat (0 + 1)).length = 1 from rfl] at hc
  nlinarith [tapes_le d, show (eDesc d).length = descLen d from rfl]

/-- The persistent cache is a prefix of the native packet. -/
theorem length_stored_le_request (d : Desc) (x : List ℕ) (j : ℕ) :
    (eStored (snapshot d x j)).length ≤ (eRequest (request d x j)).length := by
  rw [encode_request]
  simp

end Turing.MultiTapeTM.Universal.InputCursor
