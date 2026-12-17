/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPOPRF.Protocol
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# Function-Table Execution Model for `3HashTDH` UC POPRF

This module lifts the real execution `poprfReal`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCPOPRF/Protocol.lean`) onto the
`RandomOracle.answer` function-table oracle by interpreting `poprfHybridHandle` directly against
the corrupt-aware function-table party oracle `fnPartyRO` (`realFnHandler`) on state
`POPRFProtoState F × (POPRFROQuery F → Option POPRFROValue)` for every static corruption set
`C : Finset (Fin 2)` (`eval_exec_poprfReal_eq_realFn`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.POPRF.POPRFExecSpec`: environment execution spec for dummy-adversary
  executions of `poprfReal` and `poprfSim`.
* `Cslib.Crypto.Protocols.UC.POPRF.stepROFn`, `Cslib.Crypto.Protocols.UC.POPRF.fnPartyRO`,
  `Cslib.Crypto.Protocols.UC.POPRF.realFnHandler`: function-table real execution model for all
  `C : Finset (Fin 2)`.

## Main results

* `Cslib.Crypto.Protocols.UC.POPRF.eval_exec_poprfReal_eq_realFn`: universal function-table
  presentation of the real `poprfReal` execution for every `C : Finset (Fin 2)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid execution and dummy
  adversary.
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Execution oracle specification and function-table real handler -/

/-- Environment oracle signature for dummy-adversary executions of `poprfReal` and `poprfSim`. -/
abbrev POPRFExecSpec (F : DecodablePrimeOrderGroupFamily) :
    (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F) → Type :=
  execSpec 2 POPRFInput (POPRFOutput F.Desc)
    (RoutedNetQ 2 POPRFInput (POPRFRealNetQ F))
    (RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))

open Classical in
/-- Single `poprfRO` query step on a total random-oracle table. -/
@[expose] noncomputable def stepROFn (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (roQ : POPRFROQuery F) (ro : POPRFROQuery F → Option POPRFROValue) :
    PMF (POPRFROValue × (POPRFROQuery F → Option POPRFROValue)) :=
  RandomOracle.answer (fun q => (poprfROSample F outBits κ q).eval) roQ ro

open Classical in
/-- Corrupt-aware function-table party oracle for `poprfHybridHandle`, matching `corruptRouter C`
around `poprfRO`: honest parties (`i ∉ C`) query `stepROFn`, while corrupted parties (`i ∈ C`)
receive `none`. -/
@[expose] noncomputable def fnPartyRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (q : Fin 2 × POPRFROQuery F) →
      StateT (POPRFROQuery F → Option POPRFROValue) PMF (Option POPRFROValue)
  | (i, roQ), ro =>
    if i ∈ C then PMF.pure (none, ro)
    else (stepROFn F outBits κ roQ ro).map fun (v, ro') => (some v, ro')

open Classical in
/-- Function-table execution handler of `poprfReal` for every `C`, interpreting `poprfHybridHandle`
against `fnPartyRO` on state `POPRFProtoState F × (POPRFROQuery F → Option POPRFROValue)`. -/
@[expose] noncomputable def realFnHandler (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) →
      StateT (POPRFProtoState F × (POPRFROQuery F → Option POPRFROValue)) PMF (POPRFExecSpec F q)
  | .inl (i, x), (p, ro) =>
    if i ∈ C then PMF.pure (none, (p, ro))
    else (ProbOracleComp.runWith (fnPartyRO F outBits κ C)
        (poprfHybridHandle F C (.inl (i, x)) p) ro).map (Equiv.prodAssoc _ _ _)
  | .inr (.inl _), st => PMF.pure (.inl none, st)
  | .inr (.inr (.inl netQ)), (p, ro) =>
    (ProbOracleComp.runWith (fnPartyRO F outBits κ C)
        (poprfHybridHandle F C (.inr netQ) p) ro).map
      fun ((out, p'), ro') => (.inr (.inl out), (p', ro'))
  | .inr (.inr (.inr (.inl (i, roQ)))), (p, ro) =>
    if i ∈ C then
      (stepROFn F outBits κ roQ ro).map fun (v, ro') => (.inr (.inr (.inl (some v))), (p, ro'))
    else PMF.pure (.inr (.inr (.inl none)), (p, ro))
  | .inr (.inr (.inr (.inr roQ))), (p, ro) =>
    (stepROFn F outBits κ roQ ro).map fun (v, ro') => (.inr (.inr (.inr v)), (p, ro'))

/-! ### Lifting `poprfReal` to `realFnHandler` -/

private noncomputable def poprfRealHandler (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) →
      StateT (POPRFProtoState F × RandomOracleState (POPRFROQuery F) POPRFROValue) PMF
        (POPRFExecSpec F q) :=
  fun q s => Machine.closeEval (((corruptRouter C (poprfReal F gen outBits κ C)).handle q).run s)

private noncomputable def runRO {α : Type} (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (partySpec 2 (POPRFROQuery F) POPRFROValue) α)
    (ro : RandomOracleState (POPRFROQuery F) POPRFROValue) :
    PMF (α × RandomOracleState (POPRFROQuery F) POPRFROValue) :=
  Machine.closeEval ((corruptRouter C ((poprfRO F outBits).toProtocol κ C)).runFrom
    (liftParty prog) ro)

private noncomputable def partyROHandler (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (C : Finset (Fin 2)) :
    (q : Fin 2 × POPRFROQuery F) →
      StateT (RandomOracleState (POPRFROQuery F) POPRFROValue) PMF (Option POPRFROValue)
  | (i, roQ), ro =>
    if i ∈ C then PMF.pure (none, ro)
    else ((evalRandomOracle (poprfROSample F outBits) roQ).run ro).eval.map fun r => (some r.1, r.2)

open Classical in
private theorem evalRO_map_ofList (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (roQ : POPRFROQuery F) (ro : RandomOracleState (POPRFROQuery F) POPRFROValue)
    (hsec : ro.secParam = κ) :
    ((evalRandomOracle (poprfROSample F outBits) roQ).run ro).eval.map
        (fun r => (r.1, RandomOracle.ofList r.2.cache)) =
      stepROFn F outBits κ roQ (RandomOracle.ofList ro.cache) := by
  rw [eval_evalRandomOracle, hsec, PMF.map_comp]
  exact RandomOracle.memoize_map_ofList _ roQ ro.cache

private theorem runRO_eq_runWith {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (partySpec 2 (POPRFROQuery F) POPRFROValue) α)
    (ro : RandomOracleState (POPRFROQuery F) POPRFROValue) :
    runRO F outBits κ C prog ro =
      ProbOracleComp.runWith (partyROHandler F outBits C) prog ro := by
  rw [runRO]
  erw [closeEval_runFrom_liftParty]
  have horacle :
      (fun (q : Fin 2 × POPRFROQuery F) t => Machine.closeEval
        (((corruptRouter C ((poprfRO F outBits).toProtocol κ C)).handle (.inl q)).run t)) =
        partyROHandler F outBits C := by
    funext ⟨i, roQ⟩ s
    by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi]
      erw [StateT.run_pure, Machine.closeEval_pure]
      simp only [partyROHandler, hi, ↓reduceIte]; rfl
    · rw [corruptRouter_handle_inl_of_notMem C _ hi]
      change Machine.closeEval (ProbOracleComp.sample
        ((evalRandomOracle (poprfROSample F outBits) roQ).run s >>= fun r =>
          pure (some r.1, r.2))) = _
      rw [Machine.closeEval_sample, ProbComp.eval_bind]
      simp only [partyROHandler, hi, ↓reduceIte]; rfl
  erw [horacle]; rfl

private theorem partyROHandler_secParam (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (C : Finset (Fin 2)) (q : Fin 2 × POPRFROQuery F)
    (ro : RandomOracleState (POPRFROQuery F) POPRFROValue)
    {a : Option POPRFROValue} {ro' : RandomOracleState (POPRFROQuery F) POPRFROValue}
    (h : (a, ro') ∈ (partyROHandler F outBits C q ro).support) :
    ro'.secParam = ro.secParam := by
  rcases q with ⟨i, roQ⟩
  supp_cases h [partyROHandler] with ⟨-, -, rfl⟩ | ⟨-, ⟨_, _⟩, h1, -, rfl⟩
  · rfl
  · exact evalRandomOracle_secParam_eq _ _ _ h1

private theorem runRO_secParam_eq {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (partySpec 2 (POPRFROQuery F) POPRFROValue) α)
    (ro : RandomOracleState (POPRFROQuery F) POPRFROValue) (r : α × _)
    (hr : r ∈ (runRO F outBits κ C prog ro).support) : r.2.secParam = ro.secParam := by
  rw [runRO_eq_runWith] at hr
  exact ProbOracleComp.runWith_invariant (partyROHandler F outBits C)
    (fun s => s.secParam = ro.secParam)
    (fun q s hs a s' h => (partyROHandler_secParam F outBits C q s h).trans hs)
    prog ro rfl r.1 r.2 hr

open Classical in
private theorem runRO_map_ofList {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (partySpec 2 (POPRFROQuery F) POPRFROValue) α)
    (ro : RandomOracleState (POPRFROQuery F) POPRFROValue) (hsec : ro.secParam = κ) :
    (runRO F outBits κ C prog ro).map (fun (a, ro') => (a, RandomOracle.ofList ro'.cache)) =
      ProbOracleComp.runWith (fnPartyRO F outBits κ C) prog (RandomOracle.ofList ro.cache) := by
  rw [runRO_eq_runWith]
  refine ProbOracleComp.runWith_map_state_of_invariant (partyROHandler F outBits C)
    (fnPartyRO F outBits κ C) (fun ro => RandomOracle.ofList ro.cache)
    (fun ro => ro.secParam = κ) (fun q ro hro a ro' h => ?_) (fun q ro hro => ?_) prog ro hsec
  · exact (partyROHandler_secParam F outBits C q ro h).trans hro
  · rcases q with ⟨i, roQ⟩
    by_cases hi : i ∈ C
    · simp only [partyROHandler, fnPartyRO, hi, ↓reduceIte, PMF.pure_map]
    · simp only [partyROHandler, fnPartyRO, hi, ↓reduceIte, PMF.map_comp]
      rw [← evalRO_map_ofList F outBits κ roQ ro hro, PMF.map_comp]; rfl

private theorem real_handle_ro_step (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (roNetQ : RoutedNetQ 2 (POPRFROQuery F) (POPRFROQuery F)) (p : POPRFProtoState F)
    (ro : RandomOracleState (POPRFROQuery F) POPRFROValue) :
    poprfRealHandler F gen outBits κ C (.inr (.inr (.inr roNetQ))) (p, ro) =
      (Machine.closeEval (((corruptRouter C ((poprfRO F outBits).toProtocol κ C)).handle
        (.inr roNetQ)).run ro)).map
          fun (r, ro') => (.inr (.inr r), (p, ro')) :=
  closeEval_corruptHybrid_inr_inr_inr C (M := poprfHybrid F gen κ C)
    (P := corruptRouter C ((poprfRO F outBits).toProtocol κ C)) roNetQ

private theorem real_handle_ro_corrupt (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (roQ : POPRFROQuery F) (p : POPRFProtoState F)
    (ro : RandomOracleState (POPRFROQuery F) POPRFROValue) :
    poprfRealHandler F gen outBits κ C (.inr (.inr (.inr (.inl (i, roQ))))) (p, ro) =
      if i ∈ C then
        ((evalRandomOracle (poprfROSample F outBits) roQ).run ro).eval.map
          fun r => (.inr (.inr (.inl (some r.1))), (p, r.2))
      else PMF.pure (.inr (.inr (.inl none)), (p, ro)) := by
  rw [real_handle_ro_step]
  by_cases hi : i ∈ C
  · erw [corruptRouter_handle_inr_inl_of_mem C _ hi]
    uc_norm [hi, ↓reduceIte]
    dsimp only [poprfRO, fro, IdealFunctionality.toProtocol]
    uc_norm
    dsimp only [StateT.run]
    uc_norm
  · erw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
    uc_norm [hi, ↓reduceIte]

private theorem real_handle_ro_backdoor (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (roQ : POPRFROQuery F) (p : POPRFProtoState F)
    (ro : RandomOracleState (POPRFROQuery F) POPRFROValue) :
    poprfRealHandler F gen outBits κ C (.inr (.inr (.inr (.inr roQ)))) (p, ro) =
      ((evalRandomOracle (poprfROSample F outBits) roQ).run ro).eval.map
        fun r => (.inr (.inr (.inr r.1)), (p, r.2)) := by
  rw [real_handle_ro_step]
  erw [corruptRouter_handle_inr_inr]
  uc_norm
  dsimp only [poprfRO, fro, IdealFunctionality.toProtocol, StateT.run]
  uc_norm

private theorem real_handle_inl (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : POPRFInput)
    (p : POPRFProtoState F) (ro : RandomOracleState (POPRFROQuery F) POPRFROValue) :
    poprfRealHandler F gen outBits κ C (.inl (i, x)) (p, ro) =
      if i ∈ C then PMF.pure (none, (p, ro))
      else (runRO F outBits κ C (poprfHybridHandle F C (.inl (i, x)) p) ro).map
        (Equiv.prodAssoc _ _ _) := by
  by_cases hi : i ∈ C
  · have hch := corruptRouter_handle_inl_of_mem C (poprfReal F gen outBits κ C) hi x
    change Machine.closeEval (((corruptRouter C (poprfReal F gen outBits κ C)).handle
      (.inl (i, x))).run (p, ro)) = _
    erw [hch, StateT.run_pure]; rw [Machine.closeEval_pure]; simp only [hi, ↓reduceIte]; rfl
  · have hch := corruptRouter_handle_inl_of_notMem C (poprfReal F gen outBits κ C) hi x
    change Machine.closeEval (((corruptRouter C (poprfReal F gen outBits κ C)).handle
      (.inl (i, x))).run (p, ro)) = _
    erw [hch]
    change Machine.closeEval ((((hybridWrap (poprfHybrid F gen κ C)).comp
      (corruptRouter C ((poprfRO F outBits).toProtocol κ C))).handle (.inl (i, x))).run
        (p, ro)) = _
    erw [Machine.closeEval_comp_handle, hybridWrap_handle_inl]
    simp only [poprfHybrid, hi, ↓reduceIte]; rfl

private theorem real_handle_inr_inl (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : POPRFInput) (p : POPRFProtoState F)
    (ro : RandomOracleState (POPRFROQuery F) POPRFROValue) :
    poprfRealHandler F gen outBits κ C (.inr (.inl (i, x))) (p, ro) =
      PMF.pure (.inl none, (p, ro)) := by
  by_cases hi : i ∈ C
  · have hch := corruptRouter_handle_inr_inl_of_mem C (poprfReal F gen outBits κ C) hi x
    change Machine.closeEval (((corruptRouter C (poprfReal F gen outBits κ C)).handle
      (.inr (.inl (i, x)))).run (p, ro)) = _
    erw [hch, StateT.run_map]; rw [Machine.closeEval_map]
    change (Machine.closeEval ((((hybridWrap (poprfHybrid F gen κ C)).comp
      (corruptRouter C ((poprfRO F outBits).toProtocol κ C))).handle
        (.inl (i, x))).run (p, ro))).map _ = _
    erw [Machine.closeEval_comp_handle, hybridWrap_handle_inl, PMF.map_comp]
    change (runRO F outBits κ C (poprfHybridHandle F C (.inl (i, x)) p) ro).map _ = _
    by_cases h0 : i = 0
    · subst h0
      simp only [poprfHybridHandle, hi, ↓reduceIte, runRO_eq_runWith, ProbOracleComp.runWith_pure]
      erw [PMF.pure_map]; rfl
    · have h1 : i = 1 := by omega
      subst h1
      simp only [poprfHybridHandle, h0, hi, ↓reduceIte, runRO_eq_runWith,
        ProbOracleComp.runWith_pure]
      erw [PMF.pure_map]; rfl
  · have hch := corruptRouter_handle_inr_inl_of_notMem C (poprfReal F gen outBits κ C) hi x
    change Machine.closeEval (((corruptRouter C (poprfReal F gen outBits κ C)).handle
      (.inr (.inl (i, x)))).run (p, ro)) = _
    erw [hch, StateT.run_pure]; exact Machine.closeEval_pure _

private theorem real_handle_net (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (netQ : POPRFNetQ)
    (p : POPRFProtoState F) (ro : RandomOracleState (POPRFROQuery F) POPRFROValue) :
    poprfRealHandler F gen outBits κ C (.inr (.inr (.inl netQ))) (p, ro) =
      (runRO F outBits κ C (poprfHybridHandle F C (.inr netQ) p) ro).map
        fun ((out, p'), ro') => (.inr (.inl out), (p', ro')) := by
  have hch := corruptRouter_handle_inr_inr C (poprfReal F gen outBits κ C) (.inl netQ)
  change Machine.closeEval (((corruptRouter C (poprfReal F gen outBits κ C)).handle
    (.inr (.inr (.inl netQ)))).run (p, ro)) = _
  erw [hch, StateT.run_map, Machine.closeEval_map, Machine.closeEval_comp_handle,
    hybridWrap_handle_inr_inl]
  uc_norm

private theorem real_handle_secParam (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F))
    (st : POPRFProtoState F × RandomOracleState (POPRFROQuery F) POPRFROValue)
    (hsec : st.2.secParam = κ) {a : POPRFExecSpec F q}
    {st' : POPRFProtoState F × RandomOracleState (POPRFROQuery F) POPRFROValue}
    (hy : (a, st') ∈ (poprfRealHandler F gen outBits κ C q st).support) :
    st'.2.secParam = κ := by
  rcases st with ⟨p, ro⟩; rcases st' with ⟨p', ro'⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · supp_cases hy [real_handle_inl] with ⟨-, -, -, rfl⟩ | ⟨-, r, hr, hEq⟩
    · exact hsec
    · rw [← congrArg (fun x => x.2.2) hEq]
      exact (runRO_secParam_eq F outBits κ C _ ro r hr).trans hsec
  · supp_cases hy [real_handle_inr_inl]
    exact hsec
  · supp_cases hy [real_handle_net] with ⟨r, hr, -, -, rfl⟩
    exact (runRO_secParam_eq F outBits κ C _ ro r hr).trans hsec
  · supp_cases hy [real_handle_ro_corrupt] with ⟨-, r, hr, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · exact (evalRandomOracle_secParam_eq _ _ _ hr).trans hsec
    · exact hsec
  · supp_cases hy [real_handle_ro_backdoor] with ⟨r, hr, -, -, rfl⟩
    exact (evalRandomOracle_secParam_eq _ _ _ hr).trans hsec

open Classical in
private theorem real_handle_step (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F))
    (st : POPRFProtoState F × RandomOracleState (POPRFROQuery F) POPRFROValue)
    (hsec : st.2.secParam = κ) :
    (poprfRealHandler F gen outBits κ C q st).map
        (fun (a, (p', ro')) => (a, (p', RandomOracle.ofList ro'.cache))) =
      realFnHandler F outBits κ C q (st.1, RandomOracle.ofList st.2.cache) := by
  rcases st with ⟨p, ro⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · rw [real_handle_inl]; by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, PMF.pure_map, realFnHandler]
    · simp only [hi, ↓reduceIte, PMF.map_comp, realFnHandler]
      rw [← runRO_map_ofList F outBits κ C _ ro hsec, PMF.map_comp]; rfl
  · rw [real_handle_inr_inl, PMF.pure_map]; rfl
  · rw [real_handle_net, PMF.map_comp, realFnHandler]
    rw [← runRO_map_ofList F outBits κ C _ ro hsec, PMF.map_comp]; rfl
  · rw [real_handle_ro_corrupt, realFnHandler]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, PMF.map_comp]
      rw [← evalRO_map_ofList F outBits κ roQ ro hsec, PMF.map_comp]; rfl
    · simp only [hi, ↓reduceIte, PMF.pure_map]
  · rw [real_handle_ro_backdoor, PMF.map_comp, realFnHandler]
    rw [← evalRO_map_ofList F outBits κ roQ ro hsec, PMF.map_comp]; rfl

/-- **Universal function-table real execution equation:** for every corruption set `C`, adversary
`A`, environment `Z`, and `(κ, z)`, the real `poprfReal` execution equals sampling `d ← gen κ` and
uniform `k : ZMod (F.order d)` and running `realFnHandler`. -/
theorem eval_exec_poprfReal_eq_realFn (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 POPRFInput (POPRFOutput F.Desc) (POPRFRealNetQ F) (POPRFRealNetR F)
      AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 POPRFInput (POPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (poprfReal F gen outBits) A C Z κ z).eval =
      (gen κ).eval.bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
          (ProbOracleComp.runWith (realFnHandler F outBits κ C)
            (absorbAdversary C A Z κ z)
            ({ desc := d, key := k.val,
               serverPK := if (0 : Fin 2) ∈ C then none
                           else some (F.encode d (k • F.generator d)) },
             fun _ => none)).map Prod.fst := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary, SSP.eval_run_eq_runWith]
  change (((do
    let d ← gen κ; let k ← ProbComp.uniform (ZMod (F.order d))
    let pk := if (0 : Fin 2) ∈ C then none else some (F.encode d (k • F.generator d))
    return ({ desc := d, key := k.val, serverPK := pk } : POPRFProtoState F)) >>= fun p =>
      (pure ({ secParam := κ } : RandomOracleState (POPRFROQuery F) POPRFROValue)) >>= fun ro =>
        pure (p, ro)).eval).bind
    (fun s : POPRFProtoState F × RandomOracleState (POPRFROQuery F) POPRFROValue =>
      (ProbOracleComp.runWith (poprfRealHandler F gen outBits κ C)
        (absorbAdversary C A Z κ z) s).map Prod.fst) = _
  uc_norm [ProbComp.eval_uniform]
  congr 1; funext d; congr 1; funext k
  exact ProbOracleComp.runWith_map_fst_of_invariant (poprfRealHandler F gen outBits κ C)
    (realFnHandler F outBits κ C)
    (fun (p, ro) => (p, RandomOracle.ofList ro.cache)) (fun (_, ro) => ro.secParam = κ)
    (fun q st hsec a st' hy => real_handle_secParam F gen outBits κ C q st hsec hy)
    (real_handle_step F gen outBits κ C) (absorbAdversary C A Z κ z)
    ({ desc := d, key := k.val,
       serverPK := if (0 : Fin 2) ∈ C then none else some (F.encode d (k • F.generator d)) },
     { secParam := κ }) rfl

end Cslib.Crypto.Protocols.UC.POPRF
