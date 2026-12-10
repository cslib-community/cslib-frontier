/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.SpecializeInterpreter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.DescriptionRealization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.ResourceBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedBound

/-!
# Universal-machine execution, composition, windowed simulation, and specialization tests

Concrete executable witnesses covering universal execution, multi-pass composition, windowed
simulation (including `enc_structure` encoding-preservation checks), finite native realization,
universal poly-time coding, resource bounds, and description specialization/interpretation.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.UniversalExecution

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-! ### Execution and composition at halting and emission boundaries -/

private def emitsAcrossSilence : Desc where
  tapes := 0
  q₀ := 0
  table :=
    [(⟨0, none, []⟩, ⟨.zero, [], some 0, some 1⟩),
      (⟨1, none, []⟩, ⟨.zero, [], none, some 2⟩),
      (⟨2, none, []⟩, ⟨.zero, [], some 1, none⟩)]

private def missingTransition : Desc where
  tapes := 0
  q₀ := 0
  table := [(⟨0, some 0, []⟩, ⟨.pos, [], some 7, some 1⟩)]

private def halted : SCfg := ⟨none, 1, []⟩

private def zeroTape : Tape := ⟨0, [], [some 0]⟩

example :
    simulate emitsAcrossSilence [] 0 = ([], false) ∧
      simulate emitsAcrossSilence [] 1 = ([0], false) ∧
      simulate emitsAcrossSilence [] 2 = ([0], false) ∧
      simulate emitsAcrossSilence [] 3 = ([0, 1], true) ∧
      simulate emitsAcrossSilence [] 8 = ([0, 1], true) ∧
      simulate missingTransition [0, 1] 1 = ([7], false) ∧
      simulate missingTransition [0, 1] 2 = ([7], true) ∧
      simulate missingTransition [0, 1] 6 = ([7], true) ∧
      simulate missingTransition [] 0 = ([], false) ∧
      simulate missingTransition [] 1 = ([], true) ∧
      (let c := (stepOut missingTransition [0, 1])^[2] (init missingTransition, []);
        (c.1.inputPos, c.1.state, c.2) = (2, none, [7])) ∧
      stepWith emitsAcrossSilence halted none = (halted, none) ∧
      stepOut emitsAcrossSilence [] (halted, [7, 0]) = (halted, [7, 0]) ∧
      [0, 1, 2, 3].map (inputSymbol [0, 1]) = [none, some 0, some 1, none] ∧
      [0, 1, 2].map (inputSymbol []) = [none, none, none] ∧
      [0, 1, 2, 3].map (fun p => moveInput p (inputSymbol [0, 1] p) .pos) = [1, 2, 3, 3] ∧
      [0, 1, 2, 3].map (fun p => moveInput p (inputSymbol [0, 1] p) .neg) = [0, 0, 1, 2] ∧
      [0, 1].map (fun p => moveInput p (inputSymbol [] p) .pos) = [1, 1] ∧
      (let t := (zeroTape.apply (none, .pos)).move .neg;
        (t.head, t.read) = (0, some 0)) ∧
      (let t := (zeroTape.apply (some none, .pos)).move .neg;
        (t.head, t.read) = (0, none)) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    by decide, rfl, rfl, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

private def copyBits : Desc where
  tapes := 0
  q₀ := 10
  table :=
    [(⟨10, some 0, []⟩, ⟨.pos, [], some 0, some 10⟩),
     (⟨10, some 1, []⟩, ⟨.pos, [], some 1, some 10⟩)]

private def firstBit : Desc where
  tapes := 0
  q₀ := 20
  table :=
    [(⟨20, some 0, []⟩, ⟨.zero, [], some 0, none⟩),
     (⟨20, some 1, []⟩, ⟨.zero, [], some 1, none⟩)]

private def emptyOutput : Desc where
  tapes := 0
  q₀ := 30
  table := []

private def controlAt (outer inner : Desc) (input : List ℕ) (ticks : ℕ) : Ctl :=
  (fun c : Ctl => cstep c (inputSymbol input c.1.2.2.inputPos))^[ticks] (ctl₀ outer inner)

private def composedOutput (outer inner : Desc) (input : List ℕ) (ticks : ℕ) : List Bool :=
  ((List.range ticks).map fun i => gEmit (controlAt outer inner input i)).flatten

example :
    simulate copyBits [0, 1] 3 = ([0, 1], true) ∧
      composedOutput copyBits emitsAcrossSilence [] 3 = [] ∧
      composedOutput copyBits emitsAcrossSilence [] 4 = [false] ∧
      composedOutput copyBits emitsAcrossSilence [] 8 = [false, true] ∧
      (controlAt copyBits emitsAcrossSilence [] 11).1.1.2.state.isNone = false ∧
      (controlAt copyBits emitsAcrossSilence [] 12).1.1.2.state.isNone = true ∧
      composedOutput copyBits emitsAcrossSilence [] 20 = [false, true] ∧
      composedOutput firstBit emitsAcrossSilence [] 3 = [] ∧
      composedOutput firstBit emitsAcrossSilence [] 4 = [false] ∧
      (controlAt firstBit emitsAcrossSilence [] 4).1.1.2.state.isNone = true ∧
      composedOutput firstBit emitsAcrossSilence [] 20 = [false] ∧
      (controlAt copyBits emptyOutput [] 1).1.1.2.state.isNone = false ∧
      (controlAt copyBits emptyOutput [] 2).1.1.2.state.isNone = true ∧
      composedOutput copyBits emptyOutput [] 8 = [] := by decide

private def innerSymbolAt (position : ℕ) : Option ℕ :=
  let outer : SCfg := ⟨some copyBits.q₀, position, []⟩
  let c : Ctl :=
    (((copyBits, outer), (emitsAcrossSilence, init emitsAcrossSilence)), (position, 0))
  gSym ((fun c : Ctl => cstep c none)^[3] c)

private def scannedSymbolAt (position : ℕ) : Option ℕ :=
  let inner : SCfg := ⟨some copyBits.q₀, position, []⟩
  let c : Ctl := (((copyBits, init copyBits), (copyBits, inner)), (1, 0))
  xSym (streamState (c, (position, 0)) cNext [false, true] 2)

private def passOutput (outer inner : Desc) (input : List Bool) (passes : ℕ) : List Bool :=
  ((List.range passes).map fun i =>
    gEmit (streamState (passState (cInit outer inner) cNext cEnd input i)
      cNext input input.length).1).flatten

example :
    [0, 1, 2, 3].map innerSymbolAt = [none, some 0, some 1, none] ∧
      [0, 1, 2, 3].map scannedSymbolAt = [none, some 0, some 1, none] ∧
      passOutput copyBits copyBits [false, true] 3 = [] ∧
      passOutput copyBits copyBits [false, true] 4 = [false] ∧
      passOutput copyBits copyBits [false, true] 8 = [false, true] ∧
      passOutput copyBits copyBits [false, true] 20 = [false, true] ∧
      passOutput firstBit copyBits [true, false] 20 = [true] ∧
      passOutput copyBits emptyOutput [] 8 = [] := by decide

/-! ### Windowed simulation and `enc_structure` encoding-preservation guards -/

section Windowed

open Turing.MultiTapeTM.Universal.Windowed

-- Named windowed simulation records retain their former right-nested tuple encodings bit-for-bit.
example (a : Prob) :
    eProb a = encProd eDesc (encProd encUnary eWin) (a.desc, a.steps, a.win) := rfl

example (s : Saved) :
    eSaved s = encProd encUnary (encProd eWin (encList encUnary)) (s.steps, s.win, s.out) := rfl

private def readZero : Desc where
  tapes := 1
  q₀ := 0
  table := [(⟨0, some 0, [none]⟩, ⟨.pos, [(some (some 3), .pos)], some 7, some 1⟩)]

example :
    (wstep readZero (initWin readZero [0, 1])).1.1 = some 1 ∧
      (wstep readZero (initWin readZero [0, 1])).2 = some 7 ∧
      ((wstep readZero (initWin readZero [0, 1])).1.2.map Tape.read) = [some 2, none] ∧
      ((wstep readZero (initWin readZero [0, 1])).1.2.map Tape.left) =
        [[some 1, some 0], [some 3]] := by
  decide

example : (sim readZero 3 (extract 3 (initWin readZero [0, 1]))).2 = [7] ∧
    (sim readZero 3 (extract 3 (initWin readZero [0, 1]))).1.1 = none := by
  have h := universal_eq_sim readZero [0, 1] 3
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only at h₁ h₂
  refine ⟨h₁ ▸ by decide, Option.isNone_iff_eq_none.1 (h₂ ▸ by decide)⟩

end Windowed

/-! ### Finite native machine realization of a concrete description -/

private def exampleDesc : Desc :=
  ⟨2, 3,
    [(⟨3, some 7, [none, none]⟩, ⟨1, [(some (some 11), -1)], some 13, some 4⟩),
     (⟨3, some 7, [none, none]⟩, ⟨0, [], some 99, none⟩),
     (⟨4, some 9, [none, none]⟩,
      ⟨1, [(some none, 1), (some (some 17), 1), (some (some 101), 1)], some 19, some 5⟩),
     (⟨5, none, [some 11, none]⟩, ⟨0, [], some 23, none⟩)]⟩

private def exampleInput : List ℕ := [7, 9, 1000000]

private def firstTape : Fin exampleDesc.tapes := ⟨0, by decide⟩

example :
    simulate exampleDesc exampleInput 1 = ([13], false) ∧
      (run exampleDesc exampleInput 1).workTapes.map Tape.head = [-1, 0] ∧
      simulate exampleDesc exampleInput 2 = ([13, 19], false) ∧
      (run exampleDesc exampleInput 2).inputPos = 3 ∧
      (run exampleDesc exampleInput 2).workTapes.map Tape.head = [0, 1] ∧
      simulate exampleDesc exampleInput 3 = ([13, 19], true) ∧
      (run exampleDesc exampleInput 3).inputPos = 3 ∧
      (run exampleDesc exampleInput 3).workTapes.map Tape.head = [0, 1] := by
  decide

example :
    let c := exampleDesc.nativeMachine.runFrom
      (exampleDesc.nativeMachine.initCfg (exampleDesc.nativeInput exampleInput)) 3
    (c.output.map Fin.val, c.state.isNone) = ([13, 19], true) ∧
      (c.workTapes firstTape 0).map Fin.val = some 11 := by
  refine ⟨?_, ?_⟩
  · rw [exampleDesc.native_simulate]
    decide
  · have h := congrArg (fun cfg => cfg.workTapes firstTape 0)
      (exampleDesc.native_run exampleInput 3)
    exact h.trans (by decide)

example :
    let m := hennieStearns exampleDesc.nativeMachine
    ∃ T ≤ (80 * exampleDesc.tapes + 2) * 4 * (Nat.log 2 4 + 1),
      let c := m.runFrom (m.initCfg ((exampleDesc.nativeInput exampleInput).map Sum.inl)) T
      c.Halted ∧ c.output = [Sum.inl (exampleDesc.nativeSymbol 13),
        Sum.inl (exampleDesc.nativeSymbol 19)] := by
  have h := exampleDesc.hennieStearns_halted_prefix exampleInput 3 (by decide)
  rw [show simulate exampleDesc exampleInput 3 = ([13, 19], true) by decide] at h
  exact h

/-! ### Universal poly-time coding and resource bounds -/

example :
    ComputableInPolyTime (fun x : List Bool => (decodeDesc x, x.map eBit)) encBits
      (encProd eDesc (encList encUnary)) ∧
    ComputableInPolyTime (fun b : Bool => eBit b) encBool encUnary ∧
    symbolsT.run false (encTrueDoubled []) = [] ∧
    symbolsT.run false (encTrueDoubled [true, false, true]) =
      [true, true, false, false, true, true, false] :=
  ⟨by fun_prop, by fun_prop, rfl, rfl⟩

private def emptyDescription : Desc := ⟨0, 0, []⟩

attribute [local irreducible] eDesc in
example : ∃ (c k : ℕ) (State : Type) (_ : Finite State)
    (tm : Turing.MultiTapeTM k Bool State),
    tm.ComputesInTimeAndSpace (eIn (emptyDescription, [], 0)) (eOut ([], false))
      (c * 2402) (c * 50) ∧
    tm.ComputesInTimeAndSpace (eIn (emptyDescription, [], 1)) (eOut ([], true))
      (c * 16385) (c * 129) := by
  obtain ⟨c, ⟨k, State, hfinite, tm, htm⟩, _⟩ := computableInO_universal
  have budgets (t₀ s₀ t₁ s₁ c : ℕ) :
      c * t₀ ≤ (c * (t₀ + s₀ + t₁ + s₁)) * 2402 ∧
      c * s₀ ≤ (c * (t₀ + s₀ + t₁ + s₁)) * 50 ∧
      c * t₁ ≤ (c * (t₀ + s₀ + t₁ + s₁)) * 16385 ∧
      c * s₁ ≤ (c * (t₀ + s₀ + t₁ + s₁)) * 129 := by
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  have ho0 : universal (emptyDescription, [], 0) = ([], false) := by decide +kernel
  have ho1 : universal (emptyDescription, [], 1) = ([], true) := by decide +kernel
  have h0 := htm (emptyDescription, [], 0)
  have h1 := htm (emptyDescription, [], 1)
  change tm.ComputesInTimeAndSpace _ _
    (c * (universalImplementationTime (emptyDescription, [], 0) + 1))
    (c * (universalImplementationSpace (emptyDescription, [], 0) + 1)) at h0
  change tm.ComputesInTimeAndSpace _ _
    (c * (universalImplementationTime (emptyDescription, [], 1) + 1))
    (c * (universalImplementationSpace (emptyDescription, [], 1) + 1)) at h1
  obtain ⟨ht0, hs0, ht1, hs1⟩ := budgets
    (universalImplementationTime (emptyDescription, [], 0) + 1)
    (universalImplementationSpace (emptyDescription, [], 0) + 1)
    (universalImplementationTime (emptyDescription, [], 1) + 1)
    (universalImplementationSpace (emptyDescription, [], 1) + 1) c
  rw [ho0] at h0
  rw [ho1] at h1
  exact ⟨_, k, State, hfinite, tm,
    ⟨h0.1, h0.2.1.mono ht0, h0.2.2.mono hs0⟩,
    ⟨h1.1, h1.2.1.mono ht1, h1.2.2.mono hs1⟩⟩

/-! ### Description specialization and encoded universal interpreter -/

private def readFirstProgramBit : Desc :=
  ⟨0, 0,
    [(⟨0, some 1, []⟩, ⟨.pos, [], none, some 1⟩),
     (⟨1, some 0, []⟩, ⟨.zero, [], some 0, none⟩),
     (⟨1, some 1, []⟩, ⟨.zero, [], some 1, none⟩)]⟩

private def zeroTapeProgram : Desc := ⟨0, 0, []⟩

private def oneTapeProgram : Desc := ⟨1, 0, []⟩

example :
    universal (specialize readFirstProgramBit zeroTapeProgram, [],
      specializePrepareSteps zeroTapeProgram [] + 2) = ([0], true) ∧
    universal (specialize readFirstProgramBit oneTapeProgram, [],
      specializePrepareSteps oneTapeProgram [] + 2) = ([1], true) := by
  constructor
  · calc
      _ = universal (readFirstProgramBit,
          (delimit (eDesc zeroTapeProgram) ++ []).map eBit, 2) := by
        simpa using universal_specialize readFirstProgramBit zeroTapeProgram ([] : List Bool) 2
      _ = ([0], true) := by decide
  · calc
      _ = universal (readFirstProgramBit,
          (delimit (eDesc oneTapeProgram) ++ []).map eBit, 2) := by
        simpa using universal_specialize readFirstProgramBit oneTapeProgram ([] : List Bool) 2
      _ = ([1], true) := by decide

example :
    let zero := specializeInterpreterResources readFirstProgramBit zeroTapeProgram [] 0
    let one := specializeInterpreterResources readFirstProgramBit oneTapeProgram [] 0
    descLen (specialize readFirstProgramBit zeroTapeProgram) <
        descLen (specialize readFirstProgramBit oneTapeProgram) ∧
      zero.programBits < one.programBits ∧ zero.requestBits < one.requestBits ∧
      zero.onlineSteps < one.onlineSteps := by
  have hlen : descLen zeroTapeProgram < descLen oneTapeProgram := by decide
  have hzero : descLen (specialize readFirstProgramBit zeroTapeProgram) = 4072 := by
    simp only [descLen, eDesc_apply, eKey_apply, eAct_apply, length_encProd,
      Cslib.Encoding.length_encList, encUnary_apply, List.length_replicate]
    decide
  have hone : descLen (specialize readFirstProgramBit oneTapeProgram) = 7540 := by
    simp only [descLen, eDesc_apply, eKey_apply, eAct_apply, length_encProd,
      Cslib.Encoding.length_encList, encUnary_apply, List.length_replicate]
    decide
  have hprogram :
      specializeSize readFirstProgramBit zeroTapeProgram <
        specializeSize readFirstProgramBit oneTapeProgram := by
    unfold specializeSize
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by omega) (by norm_num)) (by norm_num)
  have hprepare :
      specializePrepareSteps zeroTapeProgram [] < specializePrepareSteps oneTapeProgram [] := by
    unfold specializePrepareSteps
    omega
  have hrequest :
      specializeInterpreterInputBound readFirstProgramBit zeroTapeProgram [] 0 <
        specializeInterpreterInputBound readFirstProgramBit oneTapeProgram [] 0 := by
    unfold specializeInterpreterInputBound
    omega
  have hpower :
      100025 *
          (specializeInterpreterInputBound readFirstProgramBit zeroTapeProgram [] 0 + 1) ^ 6 + 1 <
        100025 *
          (specializeInterpreterInputBound readFirstProgramBit oneTapeProgram [] 0 + 1) ^ 6 + 1 :=
    by
      generalize specializeInterpreterInputBound readFirstProgramBit zeroTapeProgram [] 0 =
        zeroRequest at hrequest ⊢
      generalize specializeInterpreterInputBound readFirstProgramBit oneTapeProgram [] 0 =
        oneRequest at hrequest ⊢
      have hpow := Nat.pow_lt_pow_left (Nat.add_lt_add_right hrequest 1)
        (by norm_num : 6 ≠ 0)
      exact Nat.add_lt_add_right
        (Nat.mul_lt_mul_of_pos_left hpow (by norm_num : 0 < 100025)) 1
  simp only [specializeInterpreterResources]
  exact ⟨by omega, hprogram, hrequest,
    Nat.mul_lt_mul_of_pos_left hpower encodedUniversalInterpreterFactor_pos⟩

example :
    universal (encodedUniversalInterpreter,
        (eIn (specializeInterpreterRequest readFirstProgramBit oneTapeProgram [] 0)).map eBit,
        (specializeInterpreterResources readFirstProgramBit oneTapeProgram [] 0).onlineSteps) =
      ([0, 0], true) := by
  calc
    _ = ((eOut (universal
        (readFirstProgramBit, (delimit (eDesc oneTapeProgram)).map eBit, 0))).map eBit, true) := by
      simpa using universal_encodedUniversalInterpreter_specialize
        readFirstProgramBit oneTapeProgram [] 0
    _ = ([0, 0], true) := by decide

end CslibFrontierTests.UniversalExecution
