/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Protocol
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Function-Table Execution Model for Hashed-DH (`2HashDH`) UC OPRF

This module lifts the real execution `oprfReal` onto the `RandomOracle.answer` function-table
oracle by interpreting `oprfHybridHandle` directly against the corrupt-aware function-table party
oracle `fnPartyRO` (`realFnHandler`) on state
`OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue)` for every static corruption set
`C : Finset (Fin 2)` (`eval_exec_oprfReal_eq_realFn`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.OPRFExecSpec`: environment execution spec for dummy-adversary
  executions of `oprfReal` and `oprfSim`.
* `Cslib.Crypto.Protocols.UC.OPRF.stepROFn`, `Cslib.Crypto.Protocols.UC.OPRF.fnPartyRO`,
  `Cslib.Crypto.Protocols.UC.OPRF.realFnHandler`: function-table real execution model for all
  `C : Finset (Fin 2)`.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.eval_exec_oprfReal_eq_realFn`: universal function-table
  presentation of the real `oprfReal` execution for every `C : Finset (Fin 2)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid execution and dummy
  adversary.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Execution oracle specification and function-table real handler -/

/-- Environment oracle signature for dummy-adversary executions of `oprfReal` and `oprfSim`. -/
abbrev OPRFExecSpec (F : DecodablePrimeOrderGroupFamily) :
    (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) → Type :=
  execSpec 2 OPRFInput (OPRFOutput F.Desc)
    (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))

open Classical in
/-- Single `oprfRO` query step on a total random-oracle table. -/
@[expose] noncomputable def stepROFn (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (roQ : OPRFROQuery F) (ro : OPRFROQuery F → Option OPRFROValue) :
    PMF (OPRFROValue × (OPRFROQuery F → Option OPRFROValue)) :=
  RandomOracle.answer (fun q => (oprfROSample F outBits κ q).eval) roQ ro

open Classical in
/-- Corrupt-aware function-table party oracle for `oprfHybridHandle`, matching `corruptRouter C`
around `oprfRO`: honest parties (`i ∉ C`) query `stepROFn`, while corrupted parties (`i ∈ C`)
receive `none`. -/
@[expose] noncomputable def fnPartyRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (q : Fin 2 × OPRFROQuery F) →
      StateT (OPRFROQuery F → Option OPRFROValue) PMF (Option OPRFROValue)
  | (i, roQ), ro =>
    if i ∈ C then PMF.pure (none, ro)
    else (stepROFn F outBits κ roQ ro).map fun (v, ro') => (some v, ro')

open Classical in
/-- Function-table execution handler of `oprfReal` for every `C`, interpreting `oprfHybridHandle`
against `fnPartyRO` on state `OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue)`. -/
@[expose] noncomputable def realFnHandler (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue)) PMF (OPRFExecSpec F q)
  | .inl (i, x), (p, ro) =>
    if i ∈ C then PMF.pure (none, (p, ro))
    else (ProbOracleComp.runWith (fnPartyRO F outBits κ C)
        (oprfHybridHandle F C (.inl (i, x)) p) ro).map (Equiv.prodAssoc _ _ _)
  | .inr (.inl _), st => PMF.pure (.inl none, st)
  | .inr (.inr (.inl netQ)), (p, ro) =>
    (ProbOracleComp.runWith (fnPartyRO F outBits κ C)
        (oprfHybridHandle F C (.inr netQ) p) ro).map
      fun ((out, p'), ro') => (.inr (.inl out), (p', ro'))
  | .inr (.inr (.inr (.inl (i, roQ)))), (p, ro) =>
    if i ∈ C then
      (stepROFn F outBits κ roQ ro).map fun (v, ro') => (.inr (.inr (.inl (some v))), (p, ro'))
    else PMF.pure (.inr (.inr (.inl none)), (p, ro))
  | .inr (.inr (.inr (.inr roQ))), (p, ro) =>
    (stepROFn F outBits κ roQ ro).map fun (v, ro') => (.inr (.inr (.inr v)), (p, ro'))

/-! ### Lifting `oprfReal` to `realFnHandler` -/

private noncomputable def oprfRealHandler (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (OPRFProtoState F × RandomOracleState (OPRFROQuery F) OPRFROValue) PMF
        (OPRFExecSpec F q) :=
  fun q s => Machine.closeEval (((corruptRouter C (oprfReal F gen outBits κ C)).handle q).run s)

private noncomputable def runRO {α : Type} (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue) α)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    PMF (α × RandomOracleState (OPRFROQuery F) OPRFROValue) :=
  Machine.closeEval ((corruptRouter C ((oprfRO F outBits).toProtocol κ C)).runFrom
    (liftParty prog) ro)

private noncomputable def partyROHandler (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (C : Finset (Fin 2)) :
    (q : Fin 2 × OPRFROQuery F) →
      StateT (RandomOracleState (OPRFROQuery F) OPRFROValue) PMF (Option OPRFROValue)
  | (i, roQ), ro =>
    if i ∈ C then PMF.pure (none, ro)
    else ((evalRandomOracle (oprfROSample F outBits) roQ).run ro).eval.map fun r => (some r.1, r.2)

private theorem runRO_pure {α : Type} (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (a : α)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    runRO F outBits κ C (pure a) ro = PMF.pure (a, ro) := by
  unfold runRO; rw [liftParty_pure]; erw [Machine.runFrom_pure]; exact Machine.closeEval_pure _

private theorem runRO_bind {α β : Type} (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (p : ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue) α)
    (next : α → ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue) β)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    runRO F outBits κ C (p >>= next) ro =
      (runRO F outBits κ C p ro).bind fun r => runRO F outBits κ C (next r.1) r.2 := by
  unfold runRO; rw [liftParty_bind]; erw [Machine.runFrom_bind]; exact Machine.closeEval_bind _ _

private theorem runRO_sample {α : Type} (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (p : ProbComp α)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    runRO F outBits κ C (ProbOracleComp.sample p) ro = p.eval.map (·, ro) := by
  unfold runRO; rw [liftParty_sample]; erw [Machine.runFrom_sample, Machine.closeEval_map]
  rw [Machine.closeEval_sample]; rfl

private theorem runRO_callRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∉ C) (roQ : OPRFROQuery F)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    runRO F outBits κ C (callRO i roQ) ro =
      ((evalRandomOracle (oprfROSample F outBits) roQ).run ro).eval.map
        fun r => (some r.1, r.2) := by
  unfold runRO callRO
  rw [liftParty_query]
  erw [Machine.runFrom_query]
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  change Machine.closeEval (ProbOracleComp.sample
    ((evalRandomOracle (oprfROSample F outBits) roQ).run ro >>= fun r =>
      pure (some r.1, r.2))) = _
  rw [Machine.closeEval_sample, ProbComp.eval_bind]; rfl

open Classical in
private theorem evalRO_map_ofList (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (roQ : OPRFROQuery F) (ro : RandomOracleState (OPRFROQuery F) OPRFROValue)
    (hsec : ro.secParam = κ) :
    ((evalRandomOracle (oprfROSample F outBits) roQ).run ro).eval.map
        (fun r => (r.1, RandomOracle.ofList r.2.cache)) =
      stepROFn F outBits κ roQ (RandomOracle.ofList ro.cache) := by
  rw [eval_evalRandomOracle, hsec, PMF.map_comp]
  exact RandomOracle.memoize_map_ofList _ roQ ro.cache

private theorem runRO_eq_runWith {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue) α)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    runRO F outBits κ C prog ro =
      ProbOracleComp.runWith (partyROHandler F outBits C) prog ro := by
  induction prog using ProbOracleComp.induction generalizing ro with
  | pure a => rw [runRO_pure, ProbOracleComp.runWith_pure]
  | sample_bind n cont ih =>
    rw [runRO_bind, runRO_sample, ProbOracleComp.runWith_sample_bind, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun i => ih i ro)
  | query_bind q cont ih =>
    rcases q with ⟨i, roQ⟩
    rw [runRO_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    have hq : runRO F outBits κ C (ProbOracleComp.query ⟨i, roQ⟩) ro =
        partyROHandler F outBits C ⟨i, roQ⟩ ro := by
      by_cases hi : i ∈ C
      · unfold runRO; rw [liftParty_query]; erw [Machine.runFrom_query]
        rw [corruptRouter_handle_inl_of_mem C _ hi]
        erw [StateT.run_pure, Machine.closeEval_pure]
        simp only [partyROHandler, hi, ↓reduceIte]; rfl
      · change runRO F outBits κ C (callRO i roQ) ro = _
        rw [runRO_callRO F outBits κ C hi]
        simp only [partyROHandler, hi, ↓reduceIte]
    rw [hq]
    exact congrArg (PMF.bind _) (funext fun r => ih r.1 r.2)

private theorem partyROHandler_secParam (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (C : Finset (Fin 2)) (q : Fin 2 × OPRFROQuery F)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue)
    {a : Option OPRFROValue} {ro' : RandomOracleState (OPRFROQuery F) OPRFROValue}
    (h : (a, ro') ∈ (partyROHandler F outBits C q ro).support) :
    ro'.secParam = ro.secParam := by
  rcases q with ⟨i, roQ⟩
  by_cases hi : i ∈ C
  · simp only [partyROHandler, hi, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    rw [h.2]
  · simp only [partyROHandler, hi, ↓reduceIte, PMF.mem_support_map_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨_, _⟩, h1, _, hEq⟩; cases hEq
    exact evalRandomOracle_secParam_eq _ _ _ h1

private theorem runRO_secParam_eq {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue) α)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) (r : α × _)
    (hr : r ∈ (runRO F outBits κ C prog ro).support) : r.2.secParam = ro.secParam := by
  rw [runRO_eq_runWith] at hr
  induction prog using ProbOracleComp.induction generalizing ro with
  | pure a =>
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hr
    rw [hr]
  | sample_bind n cont ih =>
    rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hr
    rcases hr with ⟨i, -, hr⟩
    exact ih i ro hr
  | query_bind q cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hr
    rcases hr with ⟨⟨a, ro₁⟩, hq, hr⟩
    exact (ih a ro₁ hr).trans (partyROHandler_secParam F outBits C q ro hq)

open Classical in
private theorem runRO_map_ofList {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue) α)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) (hsec : ro.secParam = κ) :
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

private theorem real_handle_ro_corrupt (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (roQ : OPRFROQuery F) (p : OPRFProtoState F)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    oprfRealHandler F gen outBits κ C (.inr (.inr (.inr (.inl (i, roQ))))) (p, ro) =
      if i ∈ C then
        ((evalRandomOracle (oprfROSample F outBits) roQ).run ro).eval.map
          fun r => (.inr (.inr (.inl (some r.1))), (p, r.2))
      else PMF.pure (.inr (.inr (.inl none)), (p, ro)) := by
  have hch := corruptRouter_handle_inr_inr C (oprfReal F gen outBits κ C) (.inr (.inl (i, roQ)))
  change Machine.closeEval (((corruptRouter C (oprfReal F gen outBits κ C)).handle
    (.inr (.inr (.inr (.inl (i, roQ)))))).run (p, ro)) = _
  erw [hch, StateT.run_map]; rw [Machine.closeEval_map]
  change (Machine.closeEval ((((hybridWrap (oprfHybrid F gen κ C)).comp
    (corruptRouter C ((oprfRO F outBits).toProtocol κ C))).handle
      (.inr (.inr (.inl (i, roQ))))).run (p, ro))).map _ = _
  erw [Machine.closeEval_comp_handle, hybridWrap_handle_inr_inr, Machine.runFrom_map,
    Machine.runFrom_query, Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
  by_cases hi : i ∈ C
  · erw [corruptRouter_handle_inr_inl_of_mem C _ hi, StateT.run_map]
    rw [Machine.closeEval_map]; erw [PMF.map_comp]
    change (Machine.closeEval (ProbOracleComp.sample
      ((evalRandomOracle (oprfROSample F outBits) roQ).run ro >>= fun r =>
        pure (some r.1, r.2)))).map _ = _
    rw [Machine.closeEval_sample, ProbComp.eval_bind]; erw [PMF.map_bind]
    simp only [ProbComp.eval_pure, hi, ↓reduceIte]
    rw [← PMF.bind_pure_comp]; congr 1; funext a; erw [PMF.pure_map]; rfl
  · erw [corruptRouter_handle_inr_inl_of_notMem C _ hi, StateT.run_pure]
    rw [Machine.closeEval_pure, PMF.pure_map]
    simp only [hi, ↓reduceIte]; rfl

private theorem real_handle_ro_backdoor (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (roQ : OPRFROQuery F) (p : OPRFProtoState F)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    oprfRealHandler F gen outBits κ C (.inr (.inr (.inr (.inr roQ)))) (p, ro) =
      ((evalRandomOracle (oprfROSample F outBits) roQ).run ro).eval.map
        fun r => (.inr (.inr (.inr r.1)), (p, r.2)) := by
  have hch := corruptRouter_handle_inr_inr C (oprfReal F gen outBits κ C) (.inr (.inr roQ))
  change Machine.closeEval (((corruptRouter C (oprfReal F gen outBits κ C)).handle
    (.inr (.inr (.inr (.inr roQ))))).run (p, ro)) = _
  erw [hch, StateT.run_map]; rw [Machine.closeEval_map]
  change (Machine.closeEval ((((hybridWrap (oprfHybrid F gen κ C)).comp
    (corruptRouter C ((oprfRO F outBits).toProtocol κ C))).handle
      (.inr (.inr (.inr roQ)))).run (p, ro))).map _ = _
  erw [Machine.closeEval_comp_handle, hybridWrap_handle_inr_inr, Machine.runFrom_map,
    Machine.runFrom_query, Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
  erw [corruptRouter_handle_inr_inr, StateT.run_map, Machine.closeEval_map, PMF.map_comp]
  change (Machine.closeEval (ProbOracleComp.sample
    ((evalRandomOracle (oprfROSample F outBits) roQ).run ro))).map _ = _
  rw [Machine.closeEval_sample]; rfl

private theorem real_handle_inl (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : OPRFInput)
    (p : OPRFProtoState F) (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    oprfRealHandler F gen outBits κ C (.inl (i, x)) (p, ro) =
      if i ∈ C then PMF.pure (none, (p, ro))
      else (runRO F outBits κ C (oprfHybridHandle F C (.inl (i, x)) p) ro).map
        (Equiv.prodAssoc _ _ _) := by
  by_cases hi : i ∈ C
  · have hch := corruptRouter_handle_inl_of_mem C (oprfReal F gen outBits κ C) hi x
    change Machine.closeEval (((corruptRouter C (oprfReal F gen outBits κ C)).handle
      (.inl (i, x))).run (p, ro)) = _
    erw [hch, StateT.run_pure]; rw [Machine.closeEval_pure]; simp only [hi, ↓reduceIte]; rfl
  · have hch := corruptRouter_handle_inl_of_notMem C (oprfReal F gen outBits κ C) hi x
    change Machine.closeEval (((corruptRouter C (oprfReal F gen outBits κ C)).handle
      (.inl (i, x))).run (p, ro)) = _
    erw [hch]
    change Machine.closeEval ((((hybridWrap (oprfHybrid F gen κ C)).comp
      (corruptRouter C ((oprfRO F outBits).toProtocol κ C))).handle (.inl (i, x))).run
        (p, ro)) = _
    erw [Machine.closeEval_comp_handle, hybridWrap_handle_inl]
    simp only [oprfHybrid, hi, ↓reduceIte]; rfl

private theorem real_handle_inr_inl (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : OPRFInput) (p : OPRFProtoState F)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    oprfRealHandler F gen outBits κ C (.inr (.inl (i, x))) (p, ro) =
      PMF.pure (.inl none, (p, ro)) := by
  by_cases hi : i ∈ C
  · have hch := corruptRouter_handle_inr_inl_of_mem C (oprfReal F gen outBits κ C) hi x
    change Machine.closeEval (((corruptRouter C (oprfReal F gen outBits κ C)).handle
      (.inr (.inl (i, x)))).run (p, ro)) = _
    erw [hch, StateT.run_map]; rw [Machine.closeEval_map]
    change (Machine.closeEval ((((hybridWrap (oprfHybrid F gen κ C)).comp
      (corruptRouter C ((oprfRO F outBits).toProtocol κ C))).handle
        (.inl (i, x))).run (p, ro))).map _ = _
    erw [Machine.closeEval_comp_handle, hybridWrap_handle_inl, PMF.map_comp]
    change (runRO F outBits κ C (oprfHybridHandle F C (.inl (i, x)) p) ro).map _ = _
    by_cases h0 : i = 0
    · subst h0; simp only [oprfHybridHandle, hi, ↓reduceIte, runRO_pure]; erw [PMF.pure_map]; rfl
    · have h1 : i = 1 := by omega
      subst h1; simp only [oprfHybridHandle, h0, hi, ↓reduceIte, runRO_pure]
      erw [PMF.pure_map]; rfl
  · have hch := corruptRouter_handle_inr_inl_of_notMem C (oprfReal F gen outBits κ C) hi x
    change Machine.closeEval (((corruptRouter C (oprfReal F gen outBits κ C)).handle
      (.inr (.inl (i, x)))).run (p, ro)) = _
    erw [hch, StateT.run_pure]; exact Machine.closeEval_pure _

private theorem real_handle_net (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (netQ : OPRFNetQ)
    (p : OPRFProtoState F) (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    oprfRealHandler F gen outBits κ C (.inr (.inr (.inl netQ))) (p, ro) =
      (runRO F outBits κ C (oprfHybridHandle F C (.inr netQ) p) ro).map
        fun ((out, p'), ro') => (.inr (.inl out), (p', ro')) := by
  have hch := corruptRouter_handle_inr_inr C (oprfReal F gen outBits κ C) (.inl netQ)
  change Machine.closeEval (((corruptRouter C (oprfReal F gen outBits κ C)).handle
    (.inr (.inr (.inl netQ)))).run (p, ro)) = _
  erw [hch, StateT.run_map]; rw [Machine.closeEval_map]
  change (Machine.closeEval ((((hybridWrap (oprfHybrid F gen κ C)).comp
    (corruptRouter C ((oprfRO F outBits).toProtocol κ C))).handle
      (.inr (.inl netQ))).run (p, ro))).map _ = _
  erw [Machine.closeEval_comp_handle, hybridWrap_handle_inr_inl, Machine.runFrom_map,
    Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
  rfl

private theorem real_handle_secParam (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (st : OPRFProtoState F × RandomOracleState (OPRFROQuery F) OPRFROValue)
    (hsec : st.2.secParam = κ) {a : OPRFExecSpec F q}
    {st' : OPRFProtoState F × RandomOracleState (OPRFROQuery F) OPRFROValue}
    (hy : (a, st') ∈ (oprfRealHandler F gen outBits κ C q st).support) :
    st'.2.secParam = κ := by
  rcases st with ⟨p, ro⟩; rcases st' with ⟨p', ro'⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · rw [real_handle_inl] at hy
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
      rw [hy.2.2]; exact hsec
    · simp only [hi, ↓reduceIte, PMF.mem_support_map_iff] at hy
      rcases hy with ⟨r, hr, hEq⟩
      rw [← congrArg (fun x => x.2.2) hEq]
      exact (runRO_secParam_eq F outBits κ C _ ro r hr).trans hsec
  · rw [real_handle_inr_inl, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
    rw [hy.2]; exact hsec
  · rw [real_handle_net, PMF.mem_support_map_iff] at hy
    rcases hy with ⟨r, hr, hEq⟩
    rw [← congrArg (fun x => x.2.2) hEq]
    exact (runRO_secParam_eq F outBits κ C _ ro r hr).trans hsec
  · rw [real_handle_ro_corrupt] at hy
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, PMF.mem_support_map_iff] at hy
      rcases hy with ⟨r, hr, hEq⟩
      rw [← congrArg (fun x => x.2.2) hEq]
      exact (evalRandomOracle_secParam_eq _ _ _ hr).trans hsec
    · simp only [hi, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
      rw [hy.2.2]; exact hsec
  · rw [real_handle_ro_backdoor, PMF.mem_support_map_iff] at hy
    rcases hy with ⟨r, hr, hEq⟩
    rw [← congrArg (fun x => x.2.2) hEq]
    exact (evalRandomOracle_secParam_eq _ _ _ hr).trans hsec

open Classical in
private theorem real_handle_step (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (st : OPRFProtoState F × RandomOracleState (OPRFROQuery F) OPRFROValue)
    (hsec : st.2.secParam = κ) :
    (oprfRealHandler F gen outBits κ C q st).map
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
`A`, environment `Z`, and `(κ, z)`, the real `oprfReal` execution equals sampling `d ← gen κ` and
uniform `k : ZMod (F.order d)` and running `realFnHandler`. -/
theorem eval_exec_oprfReal_eq_realFn (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (oprfReal F gen outBits) A C Z κ z).eval =
      (gen κ).eval.bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
          (ProbOracleComp.runWith (realFnHandler F outBits κ C)
            (absorbAdversary C A Z κ z)
            ({ desc := d, key := k.val }, fun _ => none)).map Prod.fst := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary, SSP.eval_run_eq_runWith]
  change (((do
    let d ← gen κ; let k ← ProbComp.uniform (ZMod (F.order d))
    return ({ desc := d, key := k.val } : OPRFProtoState F)) >>= fun p =>
      (pure ({ secParam := κ } : RandomOracleState (OPRFROQuery F) OPRFROValue)) >>= fun ro =>
        pure (p, ro)).eval).bind
    (fun s : OPRFProtoState F × RandomOracleState (OPRFROQuery F) OPRFROValue =>
      (ProbOracleComp.runWith (oprfRealHandler F gen outBits κ C)
        (absorbAdversary C A Z κ z) s).map Prod.fst) = _
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_bind, PMF.pure_bind]
  congr 1; funext d; congr 1; funext k
  exact ProbOracleComp.runWith_map_fst_of_invariant (oprfRealHandler F gen outBits κ C)
    (realFnHandler F outBits κ C)
    (fun (p, ro) => (p, RandomOracle.ofList ro.cache)) (fun (_, ro) => ro.secParam = κ)
    (fun q st hsec a st' hy => real_handle_secParam F gen outBits κ C q st hsec hy)
    (real_handle_step F gen outBits κ C) (absorbAdversary C A Z κ z)
    ({ desc := d, key := k.val }, { secParam := κ }) rfl

end Cslib.Crypto.Protocols.UC.OPRF
