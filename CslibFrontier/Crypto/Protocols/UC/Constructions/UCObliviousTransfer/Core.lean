/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.DualMode
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Protocol
public import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Probability.PMF.Bind

/-!
# Shifted-Key Dual-Mode DDH 1-out-of-2 OT Core: Fixed-CRS Execution Plumbing

Publicly re-exports `DualMode` and `Protocol` for the shifted-key variant of the dual-mode DDH
cryptosystem of [PeikertVaikuntanathanWaters2008] (Sections 3–5), and supplies the shared closed
step evaluators (`evalFotSimProg`, `pvwIdealFromInit`, `pvwFixedStep`, `pvwIdealStep`) together
with the fixed-CRS reduction `eval_exec_pvwOTProtocol_eq_fixedCRS` in the single-session local
$\mathcal{F}_{\mathrm{crs}}$-hybrid UC port model (#8377 / #5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.evalFotSimProg`: closed evaluator for simulator programs against
  `corruptRouter C (fot Bool)`.
* `Cslib.Crypto.Protocols.UC.pvwIdealFromInit`: ideal machine initialized at a fixed simulator
  state.
* `Cslib.Crypto.Protocols.UC.pvwFixedStep`, `Cslib.Crypto.Protocols.UC.pvwIdealStep`: typed
  closed single-step transition PMFs.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_pvwIdeal_eq_bind_init`: factors simulator initialization out
  of the ideal execution.
* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOTProtocol_eq_fixedCRS`: equates running `pvwOTProtocol`
  with `dummyAdversary` to sampling `crs` from `pvwRealCRS` and running `pvwFixedCRSMachine`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (dual-mode cryptosystems, generic UC
  OT protocol, and DDH instantiation).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local CRS
  functionality $\mathcal{F}_{\mathrm{crs}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH) and Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability

/-! ### Shared closed-step helpers for `fot` and fixed-CRS reduction -/

/-- Closed PMF evaluator running a simulator program against `corruptRouter C (fot Bool)`.
The security parameter is fixed at `0`, which is exact because the handlers of
`(fot Bool).toProtocol` do not depend on `κ` (definitionally equal across all `κ`). -/
@[expose] noncomputable def evalFotSimProg {α : Type} (C : Finset (Fin 2))
    (p : ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (RoutedNetR (OTOutput Bool) OTBackdoorReply)) α)
    (fSt : OTState Bool) : PMF (α × OTState Bool) :=
  Machine.closeEval ((corruptRouter C ((fot Bool).toProtocol 0 C)).runFrom
    (Machine.liftRightProgram _ p) (fSt : (corruptRouter C ((fot Bool).toProtocol 0 C)).State))

@[simp] theorem evalFotSimProg_pure {α : Type} (C : Finset (Fin 2)) (a : α)
    (fSt : OTState Bool) : evalFotSimProg C (pure a) fSt = PMF.pure (a, fSt) := rfl

theorem evalFotSimProg_bind {α β : Type} (C : Finset (Fin 2))
    (p : ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (RoutedNetR (OTOutput Bool) OTBackdoorReply)) α)
    (k : α → ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (RoutedNetR (OTOutput Bool) OTBackdoorReply)) β)
    (fSt : OTState Bool) :
    evalFotSimProg C (p >>= k) fSt =
      (evalFotSimProg C p fSt).bind fun x => evalFotSimProg C (k x.1) x.2 := by
  let M := corruptRouter C ((fot Bool).toProtocol 0 C)
  let s : M.State := fSt
  exact (congrArg (fun prog => Machine.closeEval (M.runFrom prog s))
    (Machine.liftRightProgram_bind _ p k)).trans
    ((congrArg Machine.closeEval (Machine.runFrom_bind M _ _ s)).trans
      (Machine.closeEval_bind _ _))

theorem evalFotSimProg_sample {α : Type} (C : Finset (Fin 2)) (sp : ProbComp α)
    (fSt : OTState Bool) :
    evalFotSimProg C (ProbOracleComp.sample sp) fSt = sp.eval.map (·, fSt) := by
  let M := corruptRouter C ((fot Bool).toProtocol 0 C)
  let s : M.State := fSt
  exact (congrArg (fun prog => Machine.closeEval (M.runFrom prog s))
    (Machine.liftRightProgram_sample _ sp)).trans
    ((congrArg Machine.closeEval (Machine.runFrom_sample M sp s)).trans
      ((Machine.closeEval_map _ _).trans (congrArg (PMF.map _) (Machine.closeEval_sample sp))))

theorem evalFotSimProg_query_inr (C : Finset (Fin 2)) (bd : OTBackdoor) (fSt : OTState Bool) :
    evalFotSimProg C (queryNet (.inr bd)) fSt =
      (((fot Bool).onBackdoor bd).run fSt).eval.map fun p => (.inr p.1, p.2) :=
  closeEval_ideal_queryNet_inr (fot Bool) 0 C bd fSt

theorem evalFotSimProg_query_inl_of_mem {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C)
    (inp : OTInput Bool) (fSt : OTState Bool) :
    evalFotSimProg C (queryNet (.inl (i, inp))) fSt =
      (((fot Bool).onInput i inp).run fSt).eval.map fun p => (.inl p.1, p.2) := by
  have h := closeEval_ideal_queryNet_inl (fot Bool) 0 C i inp fSt
  simp only [hi, ↓reduceIte] at h; exact h

/-- Ideal `fot Bool` + `pvwOTSim` machine initialized at a fixed simulator state `s₀`. -/
@[expose] def pvwIdealFromInit (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (s₀ : PVWSimState) : Machine OracleSpec.empty PVWExecSpec where
  State := PVWSimState × OTState Bool
  init := pure (s₀, {})
  handle q st := ((execMachine (fot Bool).toProtocol (pvwOTSim F d) κ C).handle q).run st

/-- Typed closed step of `pvwFixedCRSMachine` (with concrete state type `PVWState`). -/
@[expose] noncomputable def pvwFixedStep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (C : Finset (Fin 2)) (q) (st : PVWState) :
    PMF (PVWExecSpec q × PVWState) :=
  Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle q).run st)

/-- Typed closed step of `pvwIdealFromInit` (with concrete state `PVWSimState × OTState Bool`). -/
@[expose] noncomputable def pvwIdealStep (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (q) (s : PVWSimState × OTState Bool) :
    PMF (PVWExecSpec q × (PVWSimState × OTState Bool)) :=
  Machine.closeEval (((execMachine (fot Bool).toProtocol (pvwOTSim F d) κ C).handle q).run s)

/-- Ideal step on a network/adversary query unfolds through `evalFotSimProg`. -/
theorem pvwIdealStep_inr (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (q : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (stS : PVWSimState) (fSt : OTState Bool) :
    pvwIdealStep F d κ C (.inr q) (stS, fSt) =
      (evalFotSimProg C (((pvwOTSimAt F (d κ) C).handle q).run stS) fSt).map
        fun ((reply, simState), idealState) => (reply, (simState, idealState)) :=
  Machine.closeEval_comp_handle (liftAdversary (pvwOTSim F d κ C))
    (corruptRouter C ((fot Bool).toProtocol κ C)) (.inr q) stS fSt

/-- Ideal step on a corrupted party's environment port is a no-op returning `none`. -/
theorem pvwIdealStep_inl_of_mem (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C) (x : OTInput Bool)
    (stS : PVWSimState) (fSt : OTState Bool) :
    pvwIdealStep F d κ C (.inl (i, x)) (stS, fSt) = PMF.pure (none, (stS, fSt)) := by
  dsimp only [pvwIdealStep]
  rw [execMachine_handle_inl_of_mem (fot Bool).toProtocol (pvwOTSim F d) κ C hi x]
  exact Machine.closeEval_pure (none, (stS, fSt))

/-- Ideal step on an honest party's environment port delegates to `(fot Bool).onInput`. -/
theorem pvwIdealStep_inl_of_notMem (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (x : OTInput Bool)
    (stS : PVWSimState) (fSt : OTState Bool) :
    pvwIdealStep F d κ C (.inl (i, x)) (stS, fSt) =
      ((fot Bool).onInput i x fSt).eval.map fun p => (p.1, (stS, p.2)) := by
  refine (congrArg Machine.closeEval
    (execMachine_handle_inl_of_notMem (fot Bool).toProtocol (pvwOTSim F d) κ C hi x
      (stS, fSt))).trans ?_
  rw [Machine.closeEval_map]
  exact congrArg (PMF.map _) (Machine.closeEval_sample (((fot Bool).onInput i x).run fSt))

/-- Pull simulator initialization out of the ideal execution. -/
theorem eval_exec_pvwIdeal_eq_bind_init (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec Bool) :
    ((execMachine (fot Bool).toProtocol (pvwOTSim F d) κ C).run prog).eval =
      (pvwOTSimAt F (d κ) C).init.eval.bind fun s₀ =>
        ((pvwIdealFromInit F d κ C s₀).run prog).eval := by
  change Machine.closeEval ((execMachine (fot Bool).toProtocol (pvwOTSim F d) κ C).link prog) = _
  simp only [Machine.link, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
    corruptRouter, IdealFunctionality.toProtocol, fot, pvwOTSim, Machine.closeEval_bind,
    Machine.closeEval_sample, Machine.closeEval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun s₀ => ?_)
  let M := pvwIdealFromInit F d κ C s₀
  change (Machine.closeEval (M.runFrom prog ((s₀, {}) : M.State))).map Prod.fst = _
  rw [← Machine.closeEval_map]; rfl

private abbrev fcrsMach (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) :=
  corruptRouter C ((fcrs 2 (pvwRealCRS F.toPrimeOrderGroupFamily d)).toProtocol κ C)

private noncomputable def evalPVWFcrs {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2))
    (p : ProbOracleComp (partySpec 2 Unit PVWCRS) α) (crs : PVWCRS) : PMF (α × PVWCRS) :=
  Machine.closeEval ((fcrsMach F d κ C).runFrom (liftParty p) (crs : (fcrsMach F d κ C).State))

private theorem evalPVWFcrs_pure {α : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (a : α) (crs : PVWCRS) :
    evalPVWFcrs F d κ C (pure a) crs = PMF.pure (a, crs) := rfl

private theorem evalPVWFcrs_bind {α β : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (p : ProbOracleComp (partySpec 2 Unit PVWCRS) α)
    (k : α → ProbOracleComp (partySpec 2 Unit PVWCRS) β) (crs : PVWCRS) :
    evalPVWFcrs F d κ C (p >>= k) crs =
      (evalPVWFcrs F d κ C p crs).bind fun x => evalPVWFcrs F d κ C (k x.1) x.2 := by
  let M := fcrsMach F d κ C
  let s : M.State := crs
  exact (congrArg (fun prog => Machine.closeEval (M.runFrom prog s))
    (liftParty_bind p k)).trans
    ((congrArg Machine.closeEval (Machine.runFrom_bind M _ _ s)).trans
      (Machine.closeEval_bind _ _))

private theorem evalPVWFcrs_sample {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (sp : ProbComp α) (crs : PVWCRS) :
    evalPVWFcrs F d κ C (ProbOracleComp.sample sp) crs = sp.eval.map (·, crs) := by
  let M := fcrsMach F d κ C
  let s : M.State := crs
  exact (congrArg (fun prog => Machine.closeEval (M.runFrom prog s))
    (liftParty_sample sp)).trans
    ((congrArg Machine.closeEval (Machine.runFrom_sample M sp s)).trans
      ((Machine.closeEval_map _ _).trans (congrArg (PMF.map _) (Machine.closeEval_sample sp))))

private theorem evalPVWFcrs_query_of_notMem (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (crs : PVWCRS) :
    evalPVWFcrs F d κ C (ProbOracleComp.query (spec := partySpec 2 Unit PVWCRS) (i, ())) crs =
      PMF.pure (some crs, crs) := by
  let M := fcrsMach F d κ C
  let s : M.State := crs
  have h1 : M.runFrom (liftParty (ProbOracleComp.query (i, ()))) s =
      (M.handle (.inl (i, ()))).run s := by
    rw [liftParty_query, queryParty]; exact Machine.runFrom_query M (.inl (i, ())) s
  have h2 : M.handle (.inl (i, ())) =
      ((fcrs 2 (pvwRealCRS F.toPrimeOrderGroupFamily d)).toProtocol κ C).handle (.inl (i, ())) :=
    corruptRouter_handle_inl_of_notMem C _ hi ()
  exact (congrArg Machine.closeEval (h1.trans (congrArg (StateT.run · s) h2))).trans
    ((Machine.closeEval_sample (pure (some crs, crs))).trans (ProbComp.eval_pure _))

private def fixedCRSWithSample (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) : Machine OracleSpec.empty PVWExecSpec where
  State := PVWState × PVWCRS
  init := (fun crs => ({}, crs)) <$> pvwRealCRS F.toPrimeOrderGroupFamily d κ
  handle q p := (fun x => (x.1, (x.2, p.2))) <$>
    ((pvwFixedCRSMachine F (d κ) p.2 C).handle q).run p.1

private theorem fixedCRS_step_inl (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : OTInput Bool) (st : PVWState) (crs : PVWCRS) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle (.inl (i, x))).run
        (st, crs)) =
      Machine.closeEval (((fixedCRSWithSample F d κ C).handle (.inl (i, x))).run (st, crs)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inl_of_mem _ _ hi]
    simp only [fixedCRSWithSample, pvwFixedCRSMachine, hi, ↓reduceIte, StateT.run, map_pure,
      Machine.closeEval_pure]; rfl
  · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
    change Machine.closeEval ((((hybridWrap (pvwOTHybridAt F (d κ) C)).comp
      (fcrsMach F d κ C)).handle (.inl (i, x))).run (st, crs)) = _
    rw [Machine.closeEval_comp_handle (hybridWrap (pvwOTHybridAt F (d κ) C)) (fcrsMach F d κ C)
      (.inl (i, x)) st crs]
    change (evalPVWFcrs F d κ C (((pvwOTHybridAt F (d κ) C).handle (.inl (i, x))).run st) crs).map
      (fun ((r, st'), crs') => (r, (st', crs'))) = _
    dsimp only [pvwOTHybridAt, fixedCRSWithSample, pvwFixedCRSMachine, StateT.run]
    simp only [hi, ↓reduceIte]
    by_cases hi0 : i = 0
    · subst hi0; cases x <;> cases st.senderMsgs <;>
        simp only [↓reduceIte, evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
    · simp only [hi0, ↓reduceIte]
      have hi1 : i = 1 := by fin_cases i <;> [exact (hi0 rfl).elim; rfl]
      subst hi1; cases x with
      | choose b => cases st.recvChoice with
        | none =>
          simp only [evalPVWFcrs_bind, evalPVWFcrs_query_of_notMem F d κ hi, PMF.pure_bind,
            evalPVWFcrs_sample, evalPVWFcrs_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map,
            Machine.closeEval_map, Machine.closeEval_bind, Machine.closeEval_sample,
            Machine.closeEval_pure, Function.comp_def]
        | some _ => simp only [evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
      | query | send _ =>
        simp only [evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]

private theorem closeEval_stateT_map {S α β : Type} (f : α → β)
    (m : StateT S (ProbOracleComp OracleSpec.empty) α) (s : S) :
    Machine.closeEval ((f <$> m).run s) =
      (Machine.closeEval (m.run s)).map fun p => (f p.1, p.2) := by
  rw [StateT.run_map, Machine.closeEval_map]

private theorem fixedCRS_step_net (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : PVWNetQ) (st : PVWState) (crs : PVWCRS) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle
        (.inr (.inr (.inl nq)))).run (st, crs)) =
      Machine.closeEval (((fixedCRSWithSample F d κ C).handle
        (.inr (.inr (.inl nq)))).run (st, crs)) := by
  let M := fcrsMach F d κ C; let s : M.State := crs
  have hL : Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle
      (.inr (.inr (.inl nq)))).run (st, crs)) =
      (evalPVWFcrs F d κ C (((pvwOTHybridAt F (d κ) C).handle (.inr nq)).run st) crs).map
        (fun ((r, st'), crs') => (.inr (.inl r), (st', crs'))) := by
    let P := pvwOTProtocol F d κ C
    let ps : P.State := (st, crs)
    change Machine.closeEval ((Sum.inr <$> P.handle (.inr (.inl nq))).run ps) = _
    rw [closeEval_stateT_map]
    have h2 : Machine.closeEval ((P.handle (.inr (.inl nq))).run ps) =
        (evalPVWFcrs F d κ C (((pvwOTHybridAt F (d κ) C).handle (.inr nq)).run st) crs).map
          (fun ((r, st'), crs') => (.inl r, ((st', crs') : P.State))) := by
      let H := pvwOTHybridAt F (d κ) C; let hst : H.State := st
      change Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
        M.runFrom (liftParty ((Sum.inl <$> H.handle (.inr nq)).run hst)) s) = _
      rw [StateT.run_map, liftParty_map, Machine.runFrom_map, Machine.closeEval_map,
        Machine.closeEval_map, PMF.map_comp]; rfl
    rw [h2, PMF.map_comp]; rfl
  refine hL.trans ?_
  let rhs := Machine.closeEval (((fixedCRSWithSample F d κ C).handle
    (.inr (.inr (.inl nq)))).run (st, crs))
  change (evalPVWFcrs F d κ C (((pvwOTHybridAt F (d κ) C).handle (.inr nq)).run st) crs).map
    (fun ((r, st'), crs') => (.inr (.inl r), ((st', crs') : PVWState × PVWCRS))) = rhs
  cases nq with
  | readPK | readCT =>
    simp only [rhs, pvwOTHybridAt, fixedCRSWithSample, pvwFixedCRSMachine, StateT.run,
      evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
  | deliverPK pk =>
    dsimp only [rhs, pvwOTHybridAt, fixedCRSWithSample, pvwFixedCRSMachine, StateT.run]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte, evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
    · simp only [h0, ↓reduceIte]
      cases st.senderMsgs <;> cases st.senderCT <;>
        simp only [evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
      split_ifs <;>
        simp only [evalPVWFcrs_bind, evalPVWFcrs_query_of_notMem F d κ h0, PMF.pure_bind,
          evalPVWFcrs_sample, evalPVWFcrs_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map,
          Machine.closeEval_map, Machine.closeEval_bind, Machine.closeEval_sample,
          Machine.closeEval_pure, map_pure, Function.comp_def]
  | deliverCT ct =>
    dsimp only [rhs, pvwOTHybridAt, fixedCRSWithSample, pvwFixedCRSMachine, StateT.run]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte, evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
    · simp only [h1, ↓reduceIte]; cases st.recvOut <;> cases st.recvChoice <;>
        (split_ifs <;>
          simp only [evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure])
  | abort =>
    dsimp only [rhs, pvwOTHybridAt, fixedCRSWithSample, pvwFixedCRSMachine, StateT.run]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte, evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
    · simp only [h1, ↓reduceIte]; cases st.recvOut <;>
        simp only [evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]

private theorem fixedCRS_step_fcrs (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (q : RoutedNetQ 2 Unit Unit) (st : PVWState) (crs : PVWCRS) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle
        (.inr (.inr (.inr q)))).run (st, crs)) =
      Machine.closeEval (((fixedCRSWithSample F d κ C).handle
        (.inr (.inr (.inr q)))).run (st, crs)) := by
  let M := fcrsMach F d κ C; let s : M.State := crs
  let P := pvwOTProtocol F d κ C; let ps : P.State := (st, crs)
  let stH : (hybridWrap (NQ := RoutedNetQ 2 Unit Unit) (NR := RoutedNetR PVWCRS PVWCRS)
      (pvwOTHybrid F d κ C)).State := st
  change Machine.closeEval ((Sum.inr <$> P.handle (.inr (.inr q))).run ps) = _
  rw [closeEval_stateT_map]
  have h2 : Machine.closeEval ((P.handle (.inr (.inr q))).run ps) =
      (Machine.closeEval ((M.handle (.inr q)).run s)).map
        fun p => (.inr p.1, ((stH, p.2) : P.State)) := by
    change Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
      M.runFrom ((fun r => (Sum.inr r, stH)) <$> ProbOracleComp.query (.inr q)) s) = _
    rw [Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map, Machine.closeEval_map,
      PMF.map_comp]; rfl
  let F0 := (fcrs 2 (pvwRealCRS F.toPrimeOrderGroupFamily d)).toProtocol κ C
  let s0 : F0.State := crs
  rw [h2]
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟩
  · by_cases hi : i ∈ C
    · have hm : Machine.closeEval ((M.handle (.inr (.inl (i, ())))).run s) =
          PMF.pure (.inl (some crs), s) := by
        have h := congrArg (StateT.run · s) (corruptRouter_handle_inr_inl_of_mem C F0 hi ())
        refine (congrArg Machine.closeEval h).trans ?_
        change Machine.closeEval ((Sum.inl <$> F0.handle (.inl (i, ()))).run s0) = _
        rw [closeEval_stateT_map]
        have hs : Machine.closeEval ((F0.handle (.inl (i, ()))).run s0) =
            PMF.pure (some crs, s0) :=
          (Machine.closeEval_sample (pure (some crs, crs))).trans (ProbComp.eval_pure _)
        rw [hs, PMF.pure_map]; rfl
      rw [hm, PMF.pure_map]
      exact (PMF.pure_map _ _).trans (by
        simp only [fixedCRSWithSample, pvwFixedCRSMachine, hi, ↓reduceIte, StateT.run, map_pure,
          Machine.closeEval_pure]; rfl)
    · have hm : Machine.closeEval ((M.handle (.inr (.inl (i, ())))).run s) =
          PMF.pure (.inl none, s) := by
        have h := congrArg (StateT.run · s) (corruptRouter_handle_inr_inl_of_notMem C F0 hi ())
        exact (congrArg Machine.closeEval h).trans (Machine.closeEval_pure _)
      rw [hm, PMF.pure_map]
      exact (PMF.pure_map _ _).trans (by
        simp only [fixedCRSWithSample, pvwFixedCRSMachine, hi, ↓reduceIte, StateT.run, map_pure,
          Machine.closeEval_pure]; rfl)
  · have hm : Machine.closeEval ((M.handle (.inr (.inr ()))).run s) = PMF.pure (.inr crs, s) := by
      have h := congrArg (StateT.run · s) (corruptRouter_handle_inr_inr C F0 ())
      refine (congrArg Machine.closeEval h).trans ?_
      change Machine.closeEval ((Sum.inr <$> F0.handle (.inr ())).run s0) = _
      rw [closeEval_stateT_map]
      have hs : Machine.closeEval ((F0.handle (.inr ())).run s0) = PMF.pure (crs, s0) :=
        (Machine.closeEval_sample (pure (crs, crs))).trans (ProbComp.eval_pure _)
      rw [hs, PMF.pure_map]; rfl
    rw [hm, PMF.pure_map]
    exact (PMF.pure_map _ _).trans (by
      simp only [fixedCRSWithSample, pvwFixedCRSMachine, StateT.run, map_pure,
        Machine.closeEval_pure]; rfl)

/-- Running `pvwOTProtocol` with `dummyAdversary` is identically distributed to sampling `crs` from
`pvwRealCRS` and running `pvwFixedCRSMachine` on that fixed `crs`. -/
theorem eval_exec_pvwOTProtocol_eq_fixedCRS (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec Bool) :
    ((corruptRouter C (pvwOTProtocol F d κ C)).run prog).eval =
      (pvwRealCRS F.toPrimeOrderGroupFamily d κ).eval.bind fun crs =>
        ((pvwFixedCRSMachine F (d κ) crs C).run prog).eval := by
  let M₁ := corruptRouter C (pvwOTProtocol F d κ C)
  let M₂ := fixedCRSWithSample F d κ C
  let castS : M₂.State → M₁.State := fun s => s
  have hstep : ∀ q (s : M₂.State),
      Machine.closeEval ((M₁.handle q).run (castS s)) =
        Machine.closeEval ((M₂.handle q).run s) := by
    intro q ⟨st, crs⟩
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq | fq
    · exact fixedCRS_step_inl F d κ C i x st crs
    · by_cases hi : i ∈ C
      · let P := pvwOTProtocol F d κ C; let ps : P.State := (st, crs)
        have hr := congrArg (StateT.run · (castS (st, crs)))
          (corruptRouter_handle_inr_inl_of_mem C P hi x)
        refine (congrArg Machine.closeEval hr).trans ?_
        change Machine.closeEval ((Sum.inl <$> P.handle (.inl (i, x))).run ps) = _
        rw [closeEval_stateT_map]
        have hp : (P.handle (.inl (i, x))).run ps = pure (none, ps) := by
          simp only [P, ps, pvwOTProtocol, compose, Machine.comp, hybridWrap, pvwOTHybrid,
            pvwOTHybridAt, hi, ↓reduceIte, StateT.run, liftParty_pure]
          rfl
        rw [hp, Machine.closeEval_pure, PMF.pure_map]; rfl
      · have hr := congrArg (StateT.run · (castS (st, crs)))
          (corruptRouter_handle_inr_inl_of_notMem C (pvwOTProtocol F d κ C) hi x)
        refine (congrArg Machine.closeEval hr).trans ?_
        exact (Machine.closeEval_pure _).trans rfl
    · exact fixedCRS_step_net F d κ C nq st crs
    · exact fixedCRS_step_fcrs F d κ C fq st crs
  have heq : (M₁.run prog).eval = (M₂.run prog).eval :=
    Machine.eval_run_eq_of_kernel M₁ M₂ (fun _ => True) (fun s => PMF.pure (castS s))
      (fun q s _ => by
        rw [PMF.pure_bind, hstep q s]
        simp only [PMF.pure_map]; exact (PMF.bind_pure _).symm)
      (fun _ _ _ _ _ => trivial)
      (by simp [M₁, M₂, castS, corruptRouter, pvwOTProtocol, compose, Machine.comp, hybridWrap,
        pvwOTHybrid, pvwOTHybridAt, fcrs, IdealFunctionality.toProtocol, fixedCRSWithSample,
        PMF.map, Function.comp_def])
      (fun _ _ => trivial) prog
  rw [heq]
  change Machine.closeEval (M₂.link prog) = _
  simp only [Machine.link, M₂, fixedCRSWithSample, Machine.closeEval_bind,
    Machine.closeEval_sample, ProbComp.eval_map, PMF.bind_map, Machine.closeEval_map]
  refine congrArg _ (funext fun crs => ?_)
  let Mf := pvwFixedCRSMachine F (d κ) crs C
  have hmap := Machine.runFrom_map_state (fixedCRSWithSample F d κ C) Mf
    (fun st => (st, crs)) (fun _ _ => rfl) prog ({} : Mf.State)
  change PMF.map Prod.fst (Machine.closeEval ((fixedCRSWithSample F d κ C).runFrom prog
    (({}, crs)))) = _
  rw [hmap, Machine.closeEval_map, PMF.map_comp]
  change (Machine.closeEval (Mf.runFrom prog ({} : Mf.State))).map Prod.fst = _
  rw [← Machine.closeEval_map]; rfl

end Cslib.Crypto.Protocols.UC
