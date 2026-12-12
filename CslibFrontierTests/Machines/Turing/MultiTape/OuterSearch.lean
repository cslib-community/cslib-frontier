/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.BalancedParameters
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.DriverCorrect
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.InitializedEvaluatorCorrect
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.NormalizePoint
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleReadPort

/-!
# Block-computation schedule reading, schedule search, outer search, and encoding-layout regressions
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OuterSearch

open Turing MultiTapeTM MultiTapePTM.BlockComputation

/-! ## Balanced parameters and increasing-guess outer search -/

example : BalancedParameters.blockWidth 0 = 1 := by decide
example : BalancedParameters.horizon 0 = 0 := by decide
example : BalancedParameters.blockWidth 1 = 2 := by decide
example : BalancedParameters.horizon 1 = 1 := by decide
example : BalancedParameters.blockWidth 16 = 16 := by decide
example : BalancedParameters.horizon 16 = 1 := by decide
example : BalancedParameters.blockWidth 17 = 16 := by decide
example : BalancedParameters.horizon 17 = 2 := by decide
example : BalancedParameters.blockWidth 1024 = 128 := by decide
example : BalancedParameters.horizon 1024 = 8 := by decide

/-- A source that halts on its first step without accepting. -/
private def stop : MultiTapeTM 0 Bool (Fin 1) := MultiTapeTM.ofTr 0 fun _ _ _ =>
  { inputTape := .zero, workTapes := Fin.elim0, output := none, state := none }

private noncomputable abbrev evaluator : ScheduleSearch.Evaluator :=
  InitializedEvaluator.scheduleEvaluator stop (Equiv.refl _)

private abbrev params : OuterSearch.Parameters := BalancedParameters.parameters

-- Named records retain the former binary field order and all framing bit-for-bit.
example (c : OuterSearch.CallerState) : OuterSearch.encCaller c =
    encProd encNat (encProd encNat (encSilentOption encBool))
      (c.inputLength, c.guess, c.result) := rfl

example : OuterSearch.initial evaluator 0 = .inl ⟨0, 1, none⟩ := rfl
example : OuterSearch.resume evaluator ⟨3, 4, none⟩
    (.inl ⟨⟨3, 4, 1⟩, 0, some false⟩) = ⟨3, 4, some false⟩ := rfl
example : OuterSearch.resume evaluator ⟨3, 4, none⟩
    (.inl ⟨⟨3, 4, 1⟩, 0, some true⟩) = ⟨3, 4, some true⟩ := rfl
example : OuterSearch.resume evaluator ⟨3, 4, none⟩
    (.inl ⟨⟨3, 4, 1⟩, 0, none⟩) = ⟨3, 5, none⟩ := rfl
example : OuterSearch.caller.halted ⟨3, 4, some false⟩ = true := rfl
example : OuterSearch.caller.halted ⟨3, 4, none⟩ = false := rfl
example : OuterSearch.caller.finish ⟨3, 4, some false⟩ = [false] := rfl
example : OuterSearch.caller.finish ⟨3, 4, some true⟩ = [true] := rfl

example : (Driver.machine evaluator 0 params).run [] 1 = .inl ⟨0, true⟩ := rfl
example : (Driver.machine evaluator 0 params).run [] 2 =
    .inr (OuterSearch.initial evaluator 0) := rfl
example : (Driver.machine evaluator 0 params).run [true, false] 2 =
    .inl ⟨2, false⟩ := rfl
example : (Driver.machine evaluator 0 params).run [true, false] 4 =
    .inr (OuterSearch.initial evaluator 2) := rfl

/-- The complete driver correctness theorem has a concrete rejecting source instance. -/
example : ∃ T, (Driver.machine evaluator 0 params).halted
    ((Driver.machine evaluator 0 params).run [] T) = true ∧
    (Driver.machine evaluator 0 params).output [] T = [false] := by
  have hsource : (stop.runFrom (Cfg.init stop.q₀ []) 1).Halted := by
    rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state (q := 0) rfl]
    simp [stop, Action.apply]
  have houtput : (stop.runFrom (Cfg.init stop.q₀ []) 1).output = [] := by
    rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state (q := 0) rfl]
    simp [stop, Action.apply]
  obtain ⟨T, _, hhalt, hout, _⟩ := Driver.exists_first_decision params
    (InitializedEvaluator.scheduleEvaluator_correct stop (Equiv.refl _)) [] 1 hsource
  rw [houtput] at hout
  exact ⟨T, hhalt, hout⟩

end CslibFrontierTests.OuterSearch

namespace CslibFrontierTests.ScheduleRead

open Turing.MultiTapeTM Turing.MultiTapePTM.BlockComputation.ScheduleRead

-- `encState`, `encWindowArgs`, `encSearchArgs`, and `encSearchState` preserve exact former tuple
-- encodings.
example (s : State) :
    encState s = encProd encNat encNat (s.suffix, s.count) :=
  rfl

example (a : WindowArgs) :
    encWindowArgs a =
      encProd encNat (encProd encNat (encProd encNat encNat))
        (a.schedule, a.target, a.port, a.candidate) :=
  rfl

example (a : SearchArgs) :
    encSearchArgs a = encProd encNat (encProd encNat encNat) (a.schedule, a.target, a.port) :=
  rfl

example (s : SearchState) :
    encSearchState s =
      encProd encSearchArgs (encProd encNat (encSilentOption encNat))
        (s.args, s.cursor, s.latest) :=
  rfl

example : read 1 0 2 (380, 3) = 1 := by decide
example : read 1 0 0 (380, 3) = 1 := by decide
example : read 1 1 2 (380, 3) = 1 := by decide
example : read 1 1 1 (380, 3) = 1 := by decide
example : read 1 0 0 (380, 5) = 3 := by decide
example : read 1 0 2 (380, 0) = 0 := rfl
example : read 0 0 0 (0, 100) = 100 := by decide
example : read 0 0 2 (0, 100) = 0 := by decide
example : inWindow 0 0 ⟨0, 3, 0, 2⟩ = false := by decide
example : inWindow 0 0 ⟨0, 3, 1, 2⟩ = true := by decide
example : inWindow 0 0 ⟨0, 3, 2, 0⟩ = false := by decide

example : search 0 0 ⟨0, 0, 1⟩ = none := rfl
example : search 0 0 ⟨0, 3, 0⟩ = none := by decide
example : search 0 0 ⟨0, 3, 1⟩ = some 2 := by decide
example : search 0 0 ⟨0, 3, 2⟩ = some 2 := by decide
example : search 1 0 ⟨380, 3, 0⟩ = some 2 := by decide
example : search 0 0 ⟨20, 3, 2⟩ = some 1 := by decide
example : origin 0 0 (0, 100) = (0, 100) := by decide
example : providerPort 0 0 ⟨0, 3, 0⟩ = none := by decide
example : providerPort 0 0 ⟨20, 3, 2⟩ = some 2 := by decide
example : providerMap 1 (380, 3) 0 2 = some 2 := by decide
example : providerMap 1 (0, 3) 0 0 = none := by decide

end CslibFrontierTests.ScheduleRead

namespace CslibFrontierTests.ScheduleSearch

open Turing MultiTapeTM MultiTapePTM.BlockComputation

-- Named records retain the former binary field order and all framing bit-for-bit.
example (a : ScheduleSearch.Args) : ScheduleSearch.encArgs a =
    encProd encNat (encProd encNat encNat) (a.inputLength, a.blockWidth, a.horizon) := rfl

example (a : ScheduleSearch.StartArgs) : ScheduleSearch.encStartArgs a =
    encProd encNat (encProd encNat (encProd encNat encNat))
      (a.inputLength, a.blockWidth, a.schedule, a.horizon) := rfl

example (c : ScheduleSearch.CallerState) : ScheduleSearch.encCaller c =
    encProd ScheduleSearch.encArgs (encProd encNat (encSilentOption encBool))
      (c.args, c.cursor, c.result) := rfl

private abbrev code : Fin 1 ≃ Fin 1 := Equiv.refl _

-- `RootDecision.encArgs` preserves the exact encoded words of `Encoding.NativeDecode.encArgs`.
example (a : RootDecision.Args) :
    RootDecision.encArgs a = Encoding.NativeDecode.encArgs (a.blockWidth, a.word) :=
  rfl

example : RootDecision.classify 0 code ⟨1, [true, false, false, false, true, false]⟩ =
    some true := by decide
example : RootDecision.classify 0 code ⟨1, [true, false, false, false, false, false]⟩ =
    some false := by decide
example : RootDecision.classify 0 code ⟨1, [true, false, false, false, true, true]⟩ =
    some false := by decide
example : RootDecision.classify 0 code ⟨1, [true, true, false, false, true, false]⟩ =
    none := by decide
example : RootDecision.classify 0 code ⟨1, [false, false, false, false, true, false]⟩ =
    none := by decide
example : RootDecision.classify 0 code ⟨1, [true, true, true, false, true, false]⟩ =
    some true := by decide
example : RootDecision.classify 0 code ⟨1, []⟩ = none := by decide
example : RootDecision.classify 0 code ⟨0, [true]⟩ = none := by decide

example : ScheduleCounter.valid 0 (8, 2) = true := by decide
example : ScheduleCounter.valid 0 (9, 2) = false := by decide
example : ScheduleCounter.remaining 0 (9, 2) = 1 := by decide
example : ScheduleCounter.valid 0 (0, 0) = true := by decide
example : ScheduleCounter.valid 0 (1, 0) = false := by decide

private def returned (first second : ℕ) : InitializedEvaluator.State 0 (Fin 1) :=
  .inr (.inl ⟨⟨1, 1, 0, 1, 3, 8, 64⟩, ⟨17, 1, 2⟩, ⟨[first, second, 17, 17], [], none⟩⟩)

example : InitializedEvaluator.outcome code (⟨1, 1, 1⟩, returned 18 17) = some false := by
  decide
example : InitializedEvaluator.outcome code (⟨1, 1, 1⟩, returned 18 19) = some true := by
  decide
example : InitializedEvaluator.outcome code (⟨1, 1, 1⟩, returned 20 17) = none := by decide

private def stop : MultiTapeTM 0 Bool (Fin 1) := MultiTapeTM.ofTr 0 fun _ _ _ =>
  { inputTape := .zero, workTapes := Fin.elim0, output := none, state := none }

private noncomputable abbrev evaluator : ScheduleSearch.Evaluator :=
  InitializedEvaluator.scheduleEvaluator stop code

example : ScheduleSearch.resume evaluator ⟨⟨1, 1, 1⟩, 1, none⟩ (returned 18 17) =
    ⟨⟨1, 1, 1⟩, 1, some false⟩ := by decide
example : ScheduleSearch.resume evaluator ⟨⟨1, 1, 1⟩, 1, none⟩ (returned 18 19) =
    ⟨⟨1, 1, 1⟩, 1, some true⟩ := by decide
example : ScheduleSearch.resume evaluator ⟨⟨1, 1, 1⟩, 1, none⟩ (returned 20 17) =
    ⟨⟨1, 1, 1⟩, 2, none⟩ := by decide
example : (ScheduleSearch.caller 0).halted ⟨⟨1, 1, 1⟩, 1, some false⟩ = true := by decide
example : (ScheduleSearch.caller 0).halted ⟨⟨1, 1, 1⟩, 3, none⟩ = true := by decide
example : (ScheduleSearch.caller 0).halted ⟨⟨1, 1, 1⟩, 2, none⟩ = false := by decide

end CslibFrontierTests.ScheduleSearch

namespace CslibFrontierTests.NormalizePointArgs

open Turing.MultiTapeTM Turing.MultiTapePTM.BlockComputation.NormalizePoint

example (a : Args) :
    encArgs a = encProd encNat (encList encNat) (a.modulus, a.point) :=
  rfl

end CslibFrontierTests.NormalizePointArgs
