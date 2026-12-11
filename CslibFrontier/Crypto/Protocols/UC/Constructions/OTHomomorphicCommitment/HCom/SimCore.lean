/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.ComposeStep
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Protocol
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
public import CslibFrontier.Languages.Probabilistic.QueryCount.Uniform
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Eager Real Machine and Universal Straight-Line Simulator for `hComProtocol0`

This module reduces the lazy dynamic-SID real execution `corruptRouter C (hComProtocol0 cap κ C)`
to an eager deterministic dynamic router `hComRealEager`, defines the universal straight-line
dummy-adversary simulator `hComSim0 cap` (handling all four static corruption sets `C : Finset
(Fin 2)` with capacity-independent call budget `4 * X + 3`), proves single-step `realStep` /
`idealStep` equations, and discharges the trivial both-corrupt (`C = {0, 1}`) case with exact `0`
error.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComCompNetQ`, `HComCompNetR`, `HComSim`: composed network ports and
  dummy-adversary simulator type for `hComProtocol0`.
* `Cslib.Crypto.Protocols.UC.HCom.eagerFixedLenRouter`, `hComRealEager`: eager dynamic-SID router
  for `fotFixedLen`.
* `Cslib.Crypto.Protocols.UC.HCom.OpenEq`, `DelQEntry`, `HComSimState`: structured simulator state.
* `Cslib.Crypto.Protocols.UC.hComSim0`: universal straight-line simulator
  (`PolyBounded (4 * X + 3)`).

## Main results

* `Cslib.Crypto.Protocols.UC.hComSim0_polyBounded`: capacity-independent call budget `4 * X + 3`.
* `Cslib.Crypto.Protocols.UC.HCom.eval_exec_hCom_of_kernel`,
  `Cslib.Crypto.Protocols.UC.HCom.closeTo_exec_hCom_of_kernel`: kernel-lifting theorems from
  `hComRealEager` to `corruptRouter C (hComProtocol0 cap κ C)`.
* `Cslib.Crypto.Protocols.UC.HCom.eval_exec_bothCorrupt`: exact `0`-error simulation for
  `0 ∈ C ∧ 1 ∈ C`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Cslib.BitString Cslib.Probability
open Cslib.Crypto.Protocols.UC.HCom

/-- Composed network query type of `hComProtocol0 cap`. -/
abbrev HComCompNetQ : Type :=
  DynNetQ ℕ HComNetQ (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)

/-- Composed network reply type of `hComProtocol0 cap`. -/
abbrev HComCompNetR : Type :=
  HComNetR ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply

/-- Type of a dummy-adversary simulator for `hComProtocol0 cap` against `fHCom 0 cap`. -/
abbrev HComSim : Type 1 :=
  ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
    (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR)

namespace HCom

/-- Execution query type of `hComProtocol0` under `dummyAdversary`. -/
abbrev HComExecQ : Type :=
  (Fin 2 × HComInput) ⊕ RoutedNetQ 2 HComInput HComCompNetQ

/-- Execution oracle specification of `hComProtocol0` under `dummyAdversary`. -/
abbrev HComExecSpec :=
  execSpec 2 HComInput HComOutput
    (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR)

/-- Routed network oracle specification of `fHCom 0 cap`. -/
abbrev HComIdealNetSpec :=
  netSpec (RoutedNetQ 2 HComInput HComBackdoor) (RoutedNetR HComOutput (Option HComOutput))

/-- Issue a query to the routed network port of `fHCom 0 cap`. -/
@[expose] def qIdeal (q : RoutedNetQ 2 HComInput HComBackdoor) :
    ProbOracleComp HComIdealNetSpec (RoutedNetR HComOutput (Option HComOutput)) :=
  queryNet q

/-! ### Eager deterministic dynamic-session router for `fotFixedLen` -/

/-- Eager deterministic dynamic-session router for `fotFixedLen` of width `L`. -/
@[expose] def eagerFixedLenRouter (L : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty
      (SSP.dynSessionSpec ℕ (protocolSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply))) where
  State := ℕ → FixedLenOTState
  init := pure fun _ => { msgLen := L }
  handle
    | (sid, .inl (i, x)) => fun sub =>
      if i ∈ C then pure (none, sub)
      else
        let p := fotFixedLenInput i x (sub sid)
        pure (p.1, Function.update sub sid p.2)
    | (sid, .inr q) => fun sub =>
      let p := routedPure C fotFixedLenInput fotFixedLenBackdoor q (sub sid)
      pure (p.1, Function.update sub sid p.2)

/-- Eager-subroutine real machine equivalent to `corruptRouter C (hComProtocol0 cap κ C)`. -/
abbrev hComRealEager (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :=
  corruptRouter C
    ((dynHybridWrap (hComHybrid0 cap κ C)).comp (eagerFixedLenRouter (hComOTLen cap κ) C))

private theorem corruptRouter_fotFixedLen_handle_eq (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : Fin 2 × OTInput (List Bool) ⊕ RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (st : FixedLenOTState) :
    ((corruptRouter C ((fotFixedLen len).toProtocol κ C)).handle q).run st =
      match q with
      | .inl (i, x) => pure (if i ∈ C then (none, st) else fotFixedLenInput i x st)
      | .inr rq => pure (routedPure C fotFixedLenInput fotFixedLenBackdoor rq st) := by
  rcases q with ⟨i, x⟩ | rq
  · exact IdealFunctionality.corruptRouter_handle_inl_run_pure (fotFixedLen len) κ C
      (fun _ _ _ => rfl) i x st
  · erw [IdealFunctionality.routedStep_eq_corruptRouter (fotFixedLen len) κ C rq st,
      IdealFunctionality.routedStep_run_pure (fotFixedLen len) C (fun _ _ _ => rfl)
        (fun _ _ => rfl),
      ProbOracleComp.sample_pure]
    rfl

private theorem dynSessionRouter_fixedLen_handle_eq (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sid : ℕ) (q : Fin 2 × OTInput (List Bool) ⊕ RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (f : ℕ → Option FixedLenOTState) :
    ((dynSessionRouter C ((fotFixedLen len).toProtocol κ C)).handle (sid, q)).run f =
      match q with
      | .inl (i, x) =>
        let st := (f sid).getD { msgLen := len κ }
        let p := if i ∈ C then (none, st) else fotFixedLenInput i x st
        pure (p.1, Function.update f sid (some p.2))
      | .inr rq =>
        let st := (f sid).getD { msgLen := len κ }
        let p := routedPure C fotFixedLenInput fotFixedLenBackdoor rq st
        pure (p.1, Function.update f sid (some p.2)) := by
  dsimp only [dynSessionRouter, SSP.parFinLazy, StateT.run]
  cases hf : f sid with
  | none =>
    dsimp only
    erw [ProbOracleComp.sample_pure, pure_bind]
    change (((corruptRouter C ((fotFixedLen len).toProtocol κ C)).handle q).run { msgLen := len κ }
      >>= _) = _
    rw [corruptRouter_fotFixedLen_handle_eq]
    cases q <;> rfl
  | some st =>
    dsimp only
    erw [pure_bind]
    change (((corruptRouter C ((fotFixedLen len).toProtocol κ C)).handle q).run st >>= _) = _
    rw [corruptRouter_fotFixedLen_handle_eq]
    cases q <;> rfl

private theorem runFrom_dynSessionRouter_fixedLen_proj (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {α β : Type}
    (prog : ProbOracleComp (SSP.dynSessionSpec ℕ (protocolSpec 2 (OTInput (List Bool))
      (OTOutput (List Bool)) (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply))) α)
    (f : ℕ → Option FixedLenOTState) (g : ℕ → FixedLenOTState)
    (hfg : ∀ sid, (f sid).getD { msgLen := len κ } = g sid)
    (k₁ : α × (ℕ → Option FixedLenOTState) → ProbOracleComp OracleSpec.empty β)
    (k₂ : α × (ℕ → FixedLenOTState) → ProbOracleComp OracleSpec.empty β)
    (hk : ∀ a f' g', (∀ sid, (f' sid).getD { msgLen := len κ } = g' sid) →
      k₁ (a, f') = k₂ (a, g')) :
    ((dynSessionRouter C ((fotFixedLen len).toProtocol κ C)).runFrom prog f >>= k₁) =
      ((eagerFixedLenRouter (len κ) C).runFrom prog g >>= k₂) := by
  refine Machine.runFrom_intertwine (dynSessionRouter C ((fotFixedLen len).toProtocol κ C))
    (eagerFixedLenRouter (len κ) C) (fun _ => True)
    (fun f' g' => ∀ sid, (f' sid).getD { msgLen := len κ } = g' sid)
    prog (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) prog)
    f g hfg k₁ k₂ hk fun ⟨sid, q⟩ (f' : ℕ → Option FixedLenOTState)
      (g' : ℕ → FixedLenOTState) _ _ _ (hR : ∀ j, (f' j).getD { msgLen := len κ } = g' j)
      hcont => ?_
  have hupd (v : FixedLenOTState) (j : ℕ) :
      (Function.update f' sid (some v) j).getD { msgLen := len κ } =
        Function.update g' sid v j := by
    by_cases hj : j = sid
    · simp [hj]
    · simp [Function.update_of_ne hj, hR j]
  erw [dynSessionRouter_fixedLen_handle_eq len κ C sid q f']
  dsimp only [eagerFixedLenRouter]
  rcases q with ⟨i, x⟩ | rq
  · by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      erw [pure_bind, pure_bind, hR sid]
      exact hcont none _ g' fun j =>
        (hupd (g' sid) j).trans (congrFun (Function.update_eq_self sid g') j)
    · simp only [hi, ↓reduceIte]
      erw [pure_bind, pure_bind, hR sid]
      exact hcont _ _ _ (hupd _)
  · erw [pure_bind, pure_bind, hR sid]
    exact hcont _ _ _ (hupd _)

private theorem step_corruptRouter_hComProtocol0_proj (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {β : Type} (q : HComExecQ)
    (s₁ : HComHybridState × (ℕ → Option FixedLenOTState))
    (s₂ : HComHybridState × (ℕ → FixedLenOTState))
    (hR : s₁.1 = s₂.1 ∧ ∀ sid, (s₁.2 sid).getD { msgLen := hComOTLen cap κ } = s₂.2 sid)
    (k₁ : HComExecSpec q × (HComHybridState × (ℕ → Option FixedLenOTState)) →
      ProbOracleComp OracleSpec.empty β)
    (k₂ : HComExecSpec q × (HComHybridState × (ℕ → FixedLenOTState)) →
      ProbOracleComp OracleSpec.empty β)
    (hk : ∀ r s₁' s₂',
      (s₁'.1 = s₂'.1 ∧ ∀ sid, (s₁'.2 sid).getD { msgLen := hComOTLen cap κ } = s₂'.2 sid) →
        k₁ (r, s₁') = k₂ (r, s₂')) :
    (((corruptRouter C (hComProtocol0 cap κ C)).handle q).run s₁ >>= k₁) =
      (((hComRealEager cap κ C).handle q).run s₂ >>= k₂) := by
  rcases s₁ with ⟨sH, f⟩
  rcases s₂ with ⟨_, g⟩
  obtain ⟨rfl, hfg⟩ := hR
  have hcomp (q0 : Fin 2 × HComInput ⊕ HComCompNetQ)
      (m₁ : _ → ProbOracleComp OracleSpec.empty β) (m₂ : _ → ProbOracleComp OracleSpec.empty β)
      (hm : ∀ r s₁' s₂',
        (s₁'.1 = s₂'.1 ∧ ∀ sid, (s₁'.2 sid).getD { msgLen := hComOTLen cap κ } = s₂'.2 sid) →
          m₁ (r, s₁') = m₂ (r, s₂')) :
      (((hComProtocol0 cap κ C).handle q0).run (sH, f) >>= m₁) =
        ((((dynHybridWrap (hComHybrid0 cap κ C)).comp
            (eagerFixedLenRouter (hComOTLen cap κ) C)).handle q0).run (sH, g) >>= m₂) := by
    dsimp only [hComProtocol0, composeDyn, Machine.comp, StateT.run]
    erw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
    exact runFrom_dynSessionRouter_fixedLen_proj (hComOTLen cap) κ C _ f g hfg _ _
      fun ⟨r, sH'⟩ f' g' hfg' => hm r (sH', f') (sH', g') ⟨rfl, hfg'⟩
  have hmap (q0 : Fin 2 × HComInput ⊕ HComCompNetQ) (fmap : _ → HComExecSpec q)
      (hL : ((corruptRouter C (hComProtocol0 cap κ C)).handle q).run (sH, f) =
        StateT.run (fmap <$> (hComProtocol0 cap κ C).handle q0) (sH, f))
      (hR' : ((hComRealEager cap κ C).handle q).run (sH, g) =
        StateT.run (fmap <$> ((dynHybridWrap (hComHybrid0 cap κ C)).comp
          (eagerFixedLenRouter (hComOTLen cap κ) C)).handle q0) (sH, g)) :
      (((corruptRouter C (hComProtocol0 cap κ C)).handle q).run (sH, f) >>= k₁) =
        (((hComRealEager cap κ C).handle q).run (sH, g) >>= k₂) := by
    rw [hL, hR']
    erw [StateT.run_map, StateT.run_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc,
      bind_assoc]
    exact hcomp q0 _ _ fun r s₁' s₂' hr => hk (fmap r) s₁' s₂' hr
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq
  · by_cases hi : i ∈ C
    · erw [corruptRouter_handle_inl_of_mem _ _ hi, corruptRouter_handle_inl_of_mem _ _ hi]
      exact hk none (sH, f) (sH, g) ⟨rfl, hfg⟩
    · erw [corruptRouter_handle_inl_of_notMem _ _ hi, corruptRouter_handle_inl_of_notMem _ _ hi]
      exact hcomp (.inl (i, x)) k₁ k₂ hk
  · by_cases hi : i ∈ C
    · exact hmap (.inl (i, x)) Sum.inl (by erw [corruptRouter_handle_inr_inl_of_mem _ _ hi]; rfl)
        (by erw [corruptRouter_handle_inr_inl_of_mem _ _ hi]; rfl)
    · erw [corruptRouter_handle_inr_inl_of_notMem _ _ hi,
        corruptRouter_handle_inr_inl_of_notMem _ _ hi]
      exact hk (.inl none) (sH, f) (sH, g) ⟨rfl, hfg⟩
  · exact hmap (.inr nq) Sum.inr (by erw [corruptRouter_handle_inr_inr]; rfl)
      (by erw [corruptRouter_handle_inr_inr]; rfl)

private theorem eval_run_corruptRouter_hComProtocol0_eq_eager (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (prog : ProbOracleComp HComExecSpec Bool) :
    ((corruptRouter C (hComProtocol0 cap κ C)).run prog).eval =
      ((hComRealEager cap κ C).run prog).eval := by
  let L := hComOTLen cap κ
  have hinit1 : (corruptRouter C (hComProtocol0 cap κ C)).init =
      (pure ({}, fun _ => none) : ProbComp (HComHybridState × (ℕ → Option FixedLenOTState))) := by
    simp [corruptRouter, hComProtocol0, composeDyn, Machine.comp, dynHybridWrap, hybridWrapWith,
      hComHybrid0, dynSessionRouter, SSP.parFinLazy]
    rfl
  have hinit2 : (hComRealEager cap κ C).init =
      (pure ({}, fun _ => { msgLen := L }) :
        ProbComp (HComHybridState × (ℕ → FixedLenOTState))) := by
    simp [hComRealEager, corruptRouter, Machine.comp, dynHybridWrap, hybridWrapWith,
      hComHybrid0, eagerFixedLenRouter, L]
  refine congrArg (ProbComp.eval ∘ Machine.closeProgram) ?_
  dsimp only [Machine.link]
  rw [hinit1, hinit2]
  erw [ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, pure_bind, pure_bind,
    map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact Machine.runFrom_intertwine (corruptRouter C (hComProtocol0 cap κ C))
    (hComRealEager cap κ C) (fun _ => True)
    (fun s₁ s₂ => s₁.1 = s₂.1 ∧ ∀ sid, (s₁.2 sid).getD { msgLen := L } = s₂.2 sid)
    prog (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) prog)
    ({}, fun _ => none) ({}, fun _ => { msgLen := L }) ⟨rfl, fun _ => rfl⟩
    (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl)
    fun q s₁ s₂ k₁ k₂ _ hR hk => step_corruptRouter_hComProtocol0_proj cap κ C q s₁ s₂ hR k₁ k₂ hk

/-! ### Pure subroutine loop evaluations on `eagerFixedLenRouter` -/

/-- Pure effect of `sendStringOTLoop L r m0s k` on eager `ℕ → FixedLenOTState`. -/
@[expose] def sendFixedLenSubState (L : ℕ) (r : List Bool) (m0s : List (List Bool)) (k : ℕ)
    (sub : ℕ → FixedLenOTState) : ℕ → FixedLenOTState := fun sid =>
  if sid < k then
    if (sub sid).ot.senderMsgs.isNone then
      let m0 := m0s.getD sid []
      { sub sid with
        ot := { (sub sid).ot with
          senderMsgs := some (fitOTMessages (sub sid).msgLen ⟨m0, listXor L [m0, r]⟩) } }
    else sub sid
  else sub sid

/-- Pure effect of `chooseStringOTLoop delta k` on eager `ℕ → FixedLenOTState`. -/
@[expose] def chooseFixedLenSubState (delta : List Bool) (k : ℕ)
    (sub : ℕ → FixedLenOTState) : ℕ → FixedLenOTState := fun sid =>
  if sid < k then
    if (sub sid).ot.receiverChoice.isNone then
      { sub sid with ot := { (sub sid).ot with receiverChoice := some (delta.getD sid false) } }
    else sub sid
  else sub sid

/-- Pure result of `pollStringOTLoop k` on eager `ℕ → FixedLenOTState`. -/
@[expose] def pollFixedLenSubState (sub : ℕ → FixedLenOTState) : ℕ → StringOTPollResult
  | 0 => .ready []
  | k + 1 =>
    match pollFixedLenSubState sub k, (sub k).ot.receiverOutput with
    | .aborted, _ => .aborted
    | _, some .aborted => .aborted
    | .ready qs, some (.delivered q) => .ready (qs ++ [q])
    | _, _ => .pending

theorem liftDynParty_fixed_pure {α : Type} (a : α) :
    liftDynParty (NQ := RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
      (NR := RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)
      (pure a : ProbOracleComp StringOTDynSpec α) = pure a := rfl

theorem liftDynParty_fixed_bind {α β : Type} (p : ProbOracleComp StringOTDynSpec α)
    (k : α → ProbOracleComp StringOTDynSpec β) :
    liftDynParty (NQ := RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
      (NR := RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) (p >>= k) =
      liftDynParty p >>= fun a => liftDynParty (k a) :=
  OracleComp.interpret_bind _ p k

private theorem liftDynParty_fixed_query (c : DynSessionCall ℕ 2 (OTInput (List Bool))) :
    liftDynParty (NQ := RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
      (NR := RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)
      (ProbOracleComp.query (spec := StringOTDynSpec) c) =
      ProbOracleComp.query (c.sid, Sum.inl (c.party, c.input)) := by
  dsimp only [liftDynParty, ProbOracleComp.query]
  erw [OracleComp.interpret_query]

private theorem liftDynParty_fixed_sample {α : Type} (p : ProbComp α) :
    liftDynParty (NQ := RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
      (NR := RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)
      (ProbOracleComp.sample (spec := StringOTDynSpec) p) = ProbOracleComp.sample p := by
  induction p with
  | pure a => rfl
  | liftBind q cont ih =>
    change OracleComp.interpret _ (PFunctor.FreeM.bind (OracleComp.query (Sum.inl q)) fun r =>
        ProbOracleComp.sample (spec := StringOTDynSpec) (cont r)) =
      PFunctor.FreeM.bind (OracleComp.query (Sum.inl q)) fun r => ProbOracleComp.sample (cont r)
    rw [PFunctor.FreeM.bind_eq_bind, PFunctor.FreeM.bind_eq_bind]
    erw [OracleComp.interpret_bind, OracleComp.interpret_query]
    exact congrArg (OracleComp.query (Sum.inl q) >>= ·) (funext ih)

private theorem runFrom_eagerFixed_inl (L : ℕ) (C : Finset (Fin 2)) (sid : ℕ) (i : Fin 2)
    (x : OTInput (List Bool)) (sub : ℕ → FixedLenOTState) :
    (eagerFixedLenRouter L C).runFrom (ProbOracleComp.query (sid, Sum.inl (i, x))) sub =
      if i ∈ C then pure (none, sub)
      else
        let p := fotFixedLenInput i x (sub sid)
        pure (p.1, Function.update sub sid p.2) := by
  erw [Machine.runFrom_query]
  simp [eagerFixedLenRouter, StateT.run]

theorem runFrom_eagerFixed_sendLoop {L : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (r : List Bool) (m0s : List (List Bool)) :
    ∀ (k : ℕ) (sub : ℕ → FixedLenOTState),
      (eagerFixedLenRouter L C).runFrom (liftDynParty (sendStringOTLoop L r m0s k)) sub =
        pure ((), sendFixedLenSubState L r m0s k sub)
  | 0, sub => by
    have hsub : sendFixedLenSubState L r m0s 0 sub = sub := funext fun _ => by
      simp [sendFixedLenSubState]
    rw [sendStringOTLoop, liftDynParty_fixed_pure, hsub]
    erw [Machine.runFrom_pure]
    rfl
  | k + 1, sub => by
    have hbody : sendStringOTLoop L r m0s (k + 1) =
        sendStringOTLoop L r m0s k >>= fun _ =>
          ProbOracleComp.query (spec := StringOTDynSpec)
            ⟨k, 0, .send ⟨m0s.getD k [], listXor L [m0s.getD k [], r]⟩⟩ >>= fun _ => pure () := rfl
    rw [hbody, liftDynParty_fixed_bind]
    erw [Machine.runFrom_bind]
    rw [runFrom_eagerFixed_sendLoop h0 r m0s k sub]
    erw [pure_bind]
    rw [liftDynParty_fixed_bind]
    erw [Machine.runFrom_bind]
    rw [liftDynParty_fixed_query]
    erw [runFrom_eagerFixed_inl]
    simp only [h0, ↓reduceIte, fotFixedLenInput, liftDynParty_fixed_pure]
    erw [pure_bind, Machine.runFrom_pure]
    congr 2
    refine _root_.funext fun sid => ?_
    by_cases hk : sid = k
    · subst hk
      simp only [Function.update_self, sendFixedLenSubState, lt_self_iff_false, ↓reduceIte,
        Nat.lt_add_one]
      split_ifs <;> rfl
    · simp only [Function.update_of_ne hk, sendFixedLenSubState]
      by_cases hlt : sid < k
      · simp [hlt, show sid < k + 1 by omega]
      · simp [hlt, show ¬ (sid < k + 1) by omega]

theorem runFrom_eagerFixed_chooseLoop {L : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    (delta : List Bool) :
    ∀ (k : ℕ) (sub : ℕ → FixedLenOTState),
      (eagerFixedLenRouter L C).runFrom (liftDynParty (chooseStringOTLoop delta k)) sub =
        pure ((), chooseFixedLenSubState delta k sub)
  | 0, sub => by
    have hsub : chooseFixedLenSubState delta 0 sub = sub := funext fun _ => by
      simp [chooseFixedLenSubState]
    rw [chooseStringOTLoop, liftDynParty_fixed_pure, hsub]
    erw [Machine.runFrom_pure]
    rfl
  | k + 1, sub => by
    have hbody : chooseStringOTLoop delta (k + 1) =
        chooseStringOTLoop delta k >>= fun _ =>
          ProbOracleComp.query (spec := StringOTDynSpec)
            ⟨k, 1, .choose (delta.getD k false)⟩ >>= fun _ => pure () := rfl
    rw [hbody, liftDynParty_fixed_bind]
    erw [Machine.runFrom_bind]
    rw [runFrom_eagerFixed_chooseLoop h1 delta k sub]
    erw [pure_bind]
    rw [liftDynParty_fixed_bind]
    erw [Machine.runFrom_bind]
    rw [liftDynParty_fixed_query]
    erw [runFrom_eagerFixed_inl]
    simp only [h1, ↓reduceIte, fotFixedLenInput, show (1 : Fin 2) ≠ 0 by decide,
      liftDynParty_fixed_pure]
    erw [pure_bind, Machine.runFrom_pure]
    congr 2
    refine _root_.funext fun sid => ?_
    by_cases hk : sid = k
    · subst hk
      simp only [Function.update_self, chooseFixedLenSubState, lt_self_iff_false, ↓reduceIte,
        Nat.lt_add_one]
      split_ifs <;> rfl
    · simp only [Function.update_of_ne hk, chooseFixedLenSubState]
      by_cases hlt : sid < k
      · simp [hlt, show sid < k + 1 by omega]
      · simp [hlt, show ¬ (sid < k + 1) by omega]

theorem runFrom_eagerFixed_pollLoop {L : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C) :
    ∀ (k : ℕ) (sub : ℕ → FixedLenOTState),
      (eagerFixedLenRouter L C).runFrom (liftDynParty (pollStringOTLoop k)) sub =
        pure (pollFixedLenSubState sub k, sub)
  | 0, sub => by
    rw [pollStringOTLoop, liftDynParty_fixed_pure, pollFixedLenSubState]
    erw [Machine.runFrom_pure]
    rfl
  | k + 1, sub => by
    have hbody : pollStringOTLoop (k + 1) =
        pollStringOTLoop k >>= fun acc =>
          ProbOracleComp.query (spec := StringOTDynSpec) ⟨k, 1, .query⟩ >>= fun o =>
            pure (match acc, o with
              | .aborted, _ => .aborted
              | _, some .aborted => .aborted
              | .ready qs, some (.delivered q) => .ready (qs ++ [q])
              | _, _ => .pending) := rfl
    rw [hbody, liftDynParty_fixed_bind]
    erw [Machine.runFrom_bind]
    rw [runFrom_eagerFixed_pollLoop h1 k sub]
    erw [pure_bind]
    rw [liftDynParty_fixed_bind]
    erw [Machine.runFrom_bind]
    rw [liftDynParty_fixed_query]
    erw [runFrom_eagerFixed_inl]
    simp only [h1, ↓reduceIte, fotFixedLenInput, show (1 : Fin 2) ≠ 0 by decide,
      Function.update_eq_self, liftDynParty_fixed_pure, pollFixedLenSubState]
    erw [pure_bind, Machine.runFrom_pure]
    dsimp only
    cases pollFixedLenSubState sub k <;> cases (sub k).ot.receiverOutput with
    | none => rfl
    | some o => cases o <;> rfl

theorem pollFixedLenSubState_eq_aborted {sub : ℕ → FixedLenOTState} {k : ℕ}
    (h : ∃ i < k, (sub i).ot.aborted = true) : pollFixedLenSubState sub k = .aborted := by
  induction k with
  | zero =>
    obtain ⟨_, hi, _⟩ := h
    omega
  | succ k ih =>
    obtain ⟨i, hi, hab⟩ := h
    by_cases hik : i < k
    · simp [pollFixedLenSubState, ih ⟨i, hik, hab⟩]
    · have heq : i = k := by omega
      subst heq
      have hout : (sub i).ot.receiverOutput = some .aborted := by simp [OTState.receiverOutput, hab]
      simp only [pollFixedLenSubState, hout]
      cases pollFixedLenSubState sub i <;> rfl

theorem pollFixedLenSubState_eq_ready {sub : ℕ → FixedLenOTState} {k : ℕ} {qs : ℕ → List Bool}
    (h : ∀ i < k, (sub i).ot.receiverOutput = some (.delivered (qs i))) :
    pollFixedLenSubState sub k = .ready (List.ofFn fun i : Fin k => qs i.val) := by
  induction k with
  | zero => simp [pollFixedLenSubState]
  | succ k ih =>
    rw [pollFixedLenSubState, ih fun i hi => h i (by omega), h k (Nat.lt_succ_self k),
      List.ofFn_succ', List.concat_eq_append]
    rfl

private theorem receiverOutput_ne_aborted {M : Type} {st : OTState M} (hab : st.aborted = false) :
    st.receiverOutput ≠ some .aborted := by
  dsimp only [OTState.receiverOutput]
  rw [hab]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · cases st.senderMsgs <;> cases st.receiverChoice <;> simp
  · simp

theorem pollFixedLenSubState_eq_pending {sub : ℕ → FixedLenOTState} {k : ℕ}
    (hno : ∀ i < k, (sub i).ot.aborted = false)
    (hp : ∃ i < k, (sub i).ot.receiverOutput = none) :
    pollFixedLenSubState sub k = .pending := by
  induction k with
  | zero =>
    obtain ⟨_, hi, _⟩ := hp
    omega
  | succ k ih =>
    obtain ⟨i, hi, hnone⟩ := hp
    have hnotAbk := receiverOutput_ne_aborted (hno k (Nat.lt_succ_self k))
    by_cases hik : i < k
    · rw [pollFixedLenSubState, ih (fun j hj => hno j (by omega)) ⟨i, hik, hnone⟩]
      cases ho : (sub k).ot.receiverOutput with
      | none => rfl
      | some o => cases o with
        | delivered _ => rfl
        | aborted => exact (hnotAbk ho).elim
    · have heq : i = k := by omega
      subst heq
      have hnotAbPre : ∀ m ≤ i, pollFixedLenSubState sub m ≠ .aborted := by
        intro m hm
        induction m with
        | zero => simp [pollFixedLenSubState]
        | succ m ihm =>
          rw [pollFixedLenSubState]
          have h1 := ihm (by omega)
          have h2 := receiverOutput_ne_aborted (hno m (by omega))
          cases hpm : pollFixedLenSubState sub m with
          | aborted => exact (h1 hpm).elim
          | pending | ready _ =>
            cases ho : (sub m).ot.receiverOutput with
            | none => simp
            | some o => cases o with
              | delivered _ => simp
              | aborted => exact (h2 ho).elim
      rw [pollFixedLenSubState, hnone]
      cases hpi : pollFixedLenSubState sub i with
      | aborted => exact (hnotAbPre i le_rfl hpi).elim
      | pending | ready _ => rfl

/-- Transfer `pollFixedLenSubState` outcomes between two session tables agreeing on `aborted` and
`delivered` flags on `{0, …, k - 1}`. -/
theorem pollFixedLenSubState_rel {sub₁ sub₂ : ℕ → FixedLenOTState} {k : ℕ}
    {qsR : List (List Bool)}
    (hab : ∀ i < k, (sub₂ i).ot.aborted = (sub₁ i).ot.aborted)
    (hdel : ∀ i < k, (sub₂ i).ot.delivered = (sub₁ i).ot.delivered)
    (hready₁ : (∀ i < k, (sub₁ i).ot.aborted = false ∧ (sub₁ i).ot.delivered = true) →
      ∃ qs₁, pollFixedLenSubState sub₁ k = .ready qs₁)
    (hready₂ : (∀ i < k, (sub₁ i).ot.aborted = false ∧ (sub₁ i).ot.delivered = true) →
      pollFixedLenSubState sub₂ k = .ready qsR) :
    (pollFixedLenSubState sub₁ k = .aborted → pollFixedLenSubState sub₂ k = .aborted) ∧
    (pollFixedLenSubState sub₁ k = .pending → pollFixedLenSubState sub₂ k = .pending) ∧
    (∀ qs, pollFixedLenSubState sub₁ k = .ready qs →
      pollFixedLenSubState sub₂ k = .ready qsR ∧
      ∀ i < k, (sub₁ i).ot.delivered = true ∧ (sub₁ i).ot.aborted = false) := by
  by_cases hA : ∃ i < k, (sub₁ i).ot.aborted = true
  · have h1 := pollFixedLenSubState_eq_aborted hA
    have h2 := pollFixedLenSubState_eq_aborted
      (let ⟨i, hi, ha⟩ := hA; ⟨i, hi, (hab i hi).trans ha⟩)
    exact ⟨fun _ => h2, fun h => (by rw [h1] at h; cases h), fun _ h => (by rw [h1] at h; cases h)⟩
  · have hno : ∀ i < k, (sub₁ i).ot.aborted = false := fun i hi =>
      Bool.eq_false_iff.mpr fun ha => hA ⟨i, hi, ha⟩
    have hno2 : ∀ i < k, (sub₂ i).ot.aborted = false := fun i hi => (hab i hi).trans (hno i hi)
    by_cases hD : ∃ i < k, (sub₁ i).ot.delivered = false
    · obtain ⟨i, hi, hd⟩ := hD
      have h1 := pollFixedLenSubState_eq_pending hno
        ⟨i, hi, by simp [OTState.receiverOutput, hno i hi, hd]⟩
      have h2 := pollFixedLenSubState_eq_pending hno2
        ⟨i, hi, by simp [OTState.receiverOutput, hno2 i hi, (hdel i hi).trans hd]⟩
      exact ⟨fun h => (by rw [h1] at h; cases h), fun _ => h2,
        fun _ h => (by rw [h1] at h; cases h)⟩
    · have hall : ∀ i < k, (sub₁ i).ot.aborted = false ∧ (sub₁ i).ot.delivered = true :=
        fun i hi => ⟨hno i hi, Bool.eq_true_of_not_eq_false fun hd => hD ⟨i, hi, hd⟩⟩
      obtain ⟨qs₁, hqs₁⟩ := hready₁ hall
      exact ⟨fun h => (by rw [hqs₁] at h; cases h), fun h => (by rw [hqs₁] at h; cases h),
        fun _ _ => ⟨hready₂ hall, fun i hi => ⟨(hall i hi).2, (hall i hi).1⟩⟩⟩

/-- Field-preservation and choice-bit independence laws for a single `routedPure` step of
`fotFixedLen` under any corruption set `C`. -/
theorem routedPure_fixedLen_fields {C : Finset (Fin 2)}
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (st : FixedLenOTState) :
    let p := routedPure C fotFixedLenInput fotFixedLenBackdoor rq st
    p.2.msgLen = st.msgLen ∧
    (¬(st.ot.delivered = true ∧ st.ot.aborted = true) →
      ¬(p.2.ot.delivered = true ∧ p.2.ot.aborted = true)) ∧
    (p.2.ot.delivered = true → st.ot.delivered = true ∨
      (st.ot.senderMsgs.isSome = true ∧ st.ot.receiverChoice.isSome = true)) ∧
    ((0 : Fin 2) ∉ C → p.2.ot.senderMsgs = st.ot.senderMsgs) ∧
    ((1 : Fin 2) ∉ C → p.2.ot.receiverChoice = st.ot.receiverChoice) ∧
    (st.ot.senderMsgs.isSome = true → p.2.ot.senderMsgs = st.ot.senderMsgs) ∧
    (st.ot.delivered = true → st.ot.aborted = false →
      p.2.ot.delivered = true ∧ p.2.ot.aborted = false) ∧
    (rq ≠ .inr .deliver → p.2.ot.delivered = st.ot.delivered ∧
      (st.ot.receiverChoice.isSome = true → p.2.ot.receiverChoice = st.ot.receiverChoice)) ∧
    ((1 : Fin 2) ∉ C → st.ot.delivered = true → st.ot.aborted = false →
      st.ot.senderMsgs.isSome = true → p.2 = st) ∧
    ((1 : Fin 2) ∉ C → ∀ rc, st.ot.receiverChoice.isSome = rc.isSome →
      let st' : FixedLenOTState := { st with ot := { st.ot with receiverChoice := rc } }
      let p' := routedPure C fotFixedLenInput fotFixedLenBackdoor rq st'
      p'.1 = p.1 ∧ p'.2 = { p.2 with ot := { p.2.ot with receiverChoice := rc } }) := by
  rcases rq with ⟨i, x⟩ | bq
  · simp only [routedPure_inl]
    by_cases hi : i ∈ C
    · fin_cases i
      · dsimp only at hi
        simp only [hi, ↓reduceIte, fotFixedLenInput]
        cases x with
        | send msgs =>
          cases hsm : st.ot.senderMsgs <;> simp [hsm] <;> tauto
        | choose _ | query => simp; tauto
      · dsimp only at hi
        simp only [hi, ↓reduceIte, fotFixedLenInput]
        cases x with
        | choose _ =>
          cases hrc : st.ot.receiverChoice <;> simp [hrc] <;> tauto
        | send _ | query => simp; tauto
    · simp [hi]; tauto
  · simp only [routedPure_inr]
    cases bq with
    | query =>
      refine ⟨rfl, id, Or.inl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun hd ha => ⟨hd, ha⟩, fun _ => ⟨rfl, fun _ => rfl⟩, fun _ _ _ _ => rfl, fun _ rc hrc => ?_⟩
      simp [fotFixedLenBackdoor, OTState.status, hrc]
    | abort =>
      cases hd : st.ot.delivered <;> simp [fotFixedLenBackdoor, hd]
    | deliver =>
      simp only [fotFixedLenBackdoor]
      by_cases hc :
          (st.ot.senderMsgs.isSome && st.ot.receiverChoice.isSome && !st.ot.aborted) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        rcases hc with ⟨⟨hsm, hrc⟩, hab⟩
        refine ⟨by simp [hsm, hrc, hab], by simp [hsm, hrc, hab],
          fun _ => Or.inr ⟨hsm, hrc⟩, fun _ => by simp [hsm, hrc, hab],
          fun _ => by simp [hsm, hrc, hab], fun _ => by simp [hsm, hrc, hab],
          fun _ _ => by simp [hsm, hrc, hab], fun h => (h rfl).elim, ?_,
          fun _ rc hrc' => by simp [hsm, hrc, ← hrc', hab]⟩
        intro _ hd _ _
        rcases st with ⟨ml, ⟨sm, rc', del, ab⟩⟩
        simp_all
      · have hcf := Bool.eq_false_iff.mpr hc
        refine ⟨by simp [hcf], fun hnb => by simp [hcf, hnb],
          fun hd => Or.inl (by simpa [hcf] using hd), fun _ => by simp [hcf],
          fun _ => by simp [hcf], fun _ => by simp [hcf],
          fun hd ha => by rw [hcf]; simp [hd, ha], fun h => (h rfl).elim,
          fun _ _ _ _ => by simp [hcf], fun _ rc hrc' => by simp [← hrc', hcf]⟩

/-! ### Universal straight-line simulator `hComSim0` -/

/-- One pre-delivery linear-opening constraint recorded by the simulator for an undelivered
`fotFixedLen` session when `0 ∉ C ∧ 1 ∈ C`. -/
structure OpenEq (c : ℕ) : Type where
  /-- GF(2) indicator vector of the opened slot list `ids`. -/
  vec : BitString c
  /-- Ideal XOR value returned by `fHCom 0 cap`. -/
  idealVal : Bool
  /-- Tag bit published on wire for this session. -/
  tagBit : Bool
  deriving DecidableEq

/-- Per-session delivered OT output recorded for corrupt verifier `1 ∈ C` (`0 ∉ C`). -/
structure DelQEntry (c κ : ℕ) : Type where
  /-- Receiver choice bit `Δ_j`. -/
  choice : Bool
  /-- First `c` bits of delivered OT output `Q_j`. -/
  main : BitString c
  /-- Last `κ` mask bits of delivered OT output `Q_j`. -/
  mask : BitString κ
  deriving DecidableEq

/-- Combined state of the universal straight-line simulator `hComSim0 cap`. -/
structure HComSimState (c κ : ℕ) : Type where
  /-- Simulated dynamic `fotFixedLen` sessions. -/
  sub : ℕ → FixedLenOTState := fun _ => { msgLen := c + κ }
  /-- Whether honest committer `0` setup has started (`0 ∉ C`). -/
  committerSetup : Bool := false
  /-- Challenges and response published on `sendSetupResponse` (`0 ∉ C`). -/
  setupResp : Option (List (List Bool) × SetupResp) := none
  /-- Masked commit bits published on `sendCommit` (`0 ∉ C`). -/
  sentD : ℕ → Option Bool := fun _ => none
  /-- Opening payloads published on `sendOpen` (`0 ∉ C`). -/
  sentOpen : List ℕ → Option (Bool × List Bool) := fun _ => none
  /-- Pre-delivery opening constraints per session `j < 4 * κ` (`0 ∉ C ∧ 1 ∈ C`). -/
  openEqs : Fin (4 * κ) → List (OpenEq c) := fun _ => []
  /-- Delivered OT outputs per session `j < 4 * κ` (`0 ∉ C ∧ 1 ∈ C`). -/
  delQ : Fin (4 * κ) → Option (DelQEntry c κ) := fun _ => none
  /-- Whether honest verifier `1` setup has started (`1 ∉ C`). -/
  verifierSetup : Bool := false
  /-- Challenge vectors published on `sendSetupChallenge` (`1 ∉ C`). -/
  chalEs : Option (List (List Bool)) := none
  /-- Whether `verifySetup` passed (`1 ∉ C`). -/
  setupPassed : Bool := false
  /-- Masked commit bits accepted on `recvCommit` (`1 ∉ C`). -/
  recvD : ℕ → Option Bool := fun _ => none
  /-- Linear openings accepted on `recvOpen` (`1 ∉ C`). -/
  recvOpen : List ℕ → Option Bool := fun _ => none
  /-- Sticky abort flag (`1 ∉ C`). -/
  aborted : Bool := false
  /-- Coordinates of `Δ` already sampled (`0 ∈ C ∧ 1 ∉ C`). -/
  deltaKnown : Finset (Fin (4 * κ)) := ∅
  /-- Sampled `Δ` values on `deltaKnown` (`0 ∈ C ∧ 1 ∉ C`). -/
  deltaVals : BitString (4 * κ) := 0
  /-- Strict-majority difference vector extracted at `sendSetupChallenge` (`0 ∈ C ∧ 1 ∉ C`). -/
  extractedU : Option (BitString c) := none

/-- Main-coordinate difference vectors `P_j = M_{j,0}|_{< c} ⊕ M_{j,1}|_{< c}` extracted from
`sub` (`j < 4 * κ`). -/
@[expose] def simMainDiffs {c κ : ℕ} (sub : ℕ → FixedLenOTState) : Fin (4 * κ) → BitString c :=
  fun j => match (sub j.val).ot.senderMsgs with
    | some msgs => ofList c msgs.m₀ + ofList c msgs.m₁
    | none => 0

/-- Full `(c + κ)`-bit difference string `M_{j,0} ⊕ M_{j,1}` from `sub j`. -/
@[expose] def simFullDiff (c : ℕ) {κ : ℕ} (sub : ℕ → FixedLenOTState) (j : Fin (4 * κ)) :
    List Bool :=
  match (sub j.val).ot.senderMsgs with
  | some msgs => listXor (c + κ) [msgs.m₀, msgs.m₁]
  | none => List.replicate (c + κ) false

/-- Select `M_{j, δ}` from `sub j` (defaulting to `[]` if unset). -/
@[expose] def simSelectOT {κ : ℕ} (sub : ℕ → FixedLenOTState) (j : Fin (4 * κ)) (δ : Bool) :
    List Bool :=
  match (sub j.val).ot.senderMsgs with
  | some msgs => msgs.select δ
  | none => []

/-- Coordinates of `Δ` that `verifySetup` must fix in `C = {0}`: in Case A (`extractedU = some u`),
all coordinates outside the untouched majority set `G \ S`; in Case B (`none`), all `4 * κ`. -/
@[expose] def simSetupSampleSet {c κ : ℕ} (s : HComSimState c κ) (es : List (List Bool))
    (resp : SetupResp) : Finset (Fin (4 * κ)) :=
  match s.extractedU with
  | some uStar =>
    let G := Finset.univ.filter fun j : Fin (4 * κ) => simMainDiffs (c := c) s.sub j = uStar
    let S := G.filter fun j =>
      ∃ t : Fin κ,
        resp.ys.getD t.val false ≠ checkVal c t.val (es.getD t.val []) (simFullDiff c s.sub j)
    Finset.univ \ (G \ S)
  | none => Finset.univ

/-- Sample per-session setup tag columns for `j = 0, …, k - 1` (`0 ∉ C`). -/
@[expose] def simSetupTagsLoop {c κ : ℕ} (es : List (List Bool)) (ys : List Bool)
    (delQ : Fin (4 * κ) → Option (DelQEntry c κ)) :
    (k : ℕ) → k ≤ 4 * κ → ProbComp (Fin (4 * κ) → BitString κ)
  | 0, _ => pure fun _ => 0
  | k + 1, hk => do
    let acc ← simSetupTagsLoop es ys delQ k (by omega)
    let j : Fin (4 * κ) := ⟨k, hk⟩
    match delQ j with
    | some entry =>
      let col : BitString κ := fun t =>
        entry.mask t ^^ (ofList c (es.getD t.val []) ⬝ᵥ entry.main) ^^
          (entry.choice && ys.getD t.val false)
      return Function.update acc j col
    | none =>
      let colList ← uniformBits κ
      return Function.update acc j (ofList κ colList)

private theorem simSetupTagsLoop_isQueryBounded {c κ : ℕ} (es : List (List Bool)) (ys : List Bool)
    (delQ : Fin (4 * κ) → Option (DelQEntry c κ)) :
    ∀ (k : ℕ) (hk : k ≤ 4 * κ), (simSetupTagsLoop es ys delQ k hk).IsQueryBounded k
  | 0, _ => OracleComp.IsCostBounded.pure _ 0
  | k + 1, hk => by
    dsimp only [simSetupTagsLoop]
    refine (simSetupTagsLoop_isQueryBounded es ys delQ k (by omega)).bind fun _ => ?_
    cases delQ ⟨k, hk⟩ with
    | some _ => exact OracleComp.IsCostBounded.pure _ 1
    | none => exact (uniformBits_isQueryBounded κ).bind_pure

/-- Sample or determine per-session opening tag bits and updated linear constraints for
`j = 0, …, k - 1` (`0 ∉ C`). -/
@[expose] noncomputable def simOpenTagLoop {c κ : ℕ} (ids : List ℕ) (v : Bool)
    (sentD : ℕ → Option Bool) (delQ : Fin (4 * κ) → Option (DelQEntry c κ))
    (openEqs : Fin (4 * κ) → List (OpenEq c)) :
    (k : ℕ) → k ≤ 4 * κ → ProbComp (BitString (4 * κ) × (Fin (4 * κ) → List (OpenEq c)))
  | 0, _ => pure (0, openEqs)
  | k + 1, hk => do
    let res ← simOpenTagLoop ids v sentD delQ openEqs k (by omega)
    let j : Fin (4 * κ) := ⟨k, hk⟩
    let a : BitString c := linVec c ids
    match delQ j with
    | some entry =>
      let bit := (a ⬝ᵥ entry.main) ^^ (entry.choice && (v ^^ xorBits sentD ids))
      return (Function.update res.1 j bit, res.2)
    | none =>
      let eqs0 := (res.2 j).map fun e => (e.vec, e.tagBit)
      let h0 := (linSol c ((a, false) :: eqs0)).Nonempty
      let h1 := (linSol c ((a, true) :: eqs0)).Nonempty
      let bit ← if h0 ∧ h1 then unifBool else pure (if h0 then false else true)
      return (Function.update res.1 j bit,
        Function.update res.2 j ({ vec := a, idealVal := v, tagBit := bit } :: res.2 j))

private theorem qb_if {ι : Type*} {spec : OracleSpec ι} {α : Type*} {n : ℕ}
    {c : Prop} [Decidable c] {a b : OracleComp spec α}
    (ha : OracleComp.IsQueryBounded a n) (hb : OracleComp.IsQueryBounded b n) :
    OracleComp.IsQueryBounded (if c then a else b) n := by
  by_cases h : c
  · simpa only [h, ↓reduceIte] using ha
  · simpa only [h, ↓reduceIte] using hb

private theorem qb_dif {ι : Type*} {spec : OracleSpec ι} {α : Type*} {n : ℕ}
    {c : Prop} [Decidable c] {a : c → OracleComp spec α} {b : ¬c → OracleComp spec α}
    (ha : ∀ h, OracleComp.IsQueryBounded (a h) n) (hb : ∀ h, OracleComp.IsQueryBounded (b h) n) :
    OracleComp.IsQueryBounded (if h : c then a h else b h) n := by
  by_cases h : c
  · simpa only [h, ↓reduceDIte] using ha h
  · simpa only [h, ↓reduceDIte] using hb h

private theorem simOpenTagLoop_isQueryBounded {c κ : ℕ} (ids : List ℕ) (v : Bool)
    (sentD : ℕ → Option Bool) (delQ : Fin (4 * κ) → Option (DelQEntry c κ))
    (openEqs : Fin (4 * κ) → List (OpenEq c)) :
    ∀ (k : ℕ) (hk : k ≤ 4 * κ), (simOpenTagLoop ids v sentD delQ openEqs k hk).IsQueryBounded k
  | 0, _ => OracleComp.IsCostBounded.pure _ 0
  | k + 1, hk => by
    dsimp only [simOpenTagLoop]
    refine (simOpenTagLoop_isQueryBounded ids v sentD delQ openEqs k (by omega)).bind fun _ => ?_
    cases delQ ⟨k, hk⟩ with
    | some _ => exact OracleComp.IsCostBounded.pure _ 1
    | none => exact qb_if unifBool_isQueryBounded.bind_pure (OracleComp.IsCostBounded.pure _ 1)

/-- Corrupt-verifier `fotFixedLen` session `sid` handler (`0 ∉ C ∧ 1 ∈ C`). -/
@[expose] noncomputable def simSubCorruptVerifier {c κ : ℕ} (sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (s : HComSimState c κ) :
    ProbComp (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × HComSimState c κ) :=
  match rq with
  | .inl (i, x) =>
    if i = 1 then
      let p := fotFixedLenInput 1 x (s.sub sid)
      pure (.inl p.1, { s with sub := Function.update s.sub sid p.2 })
    else pure (.inl none, s)
  | .inr .query => pure (.inr (.status (s.sub sid).ot.status), s)
  | .inr .abort =>
    let p := fotFixedLenBackdoor .abort (s.sub sid)
    pure (.inr p.1, { s with sub := Function.update s.sub sid p.2 })
  | .inr .deliver =>
    if hsid : sid < 4 * κ then
      let st := s.sub sid
      if s.committerSetup && !st.ot.delivered && !st.ot.aborted then
        match st.ot.receiverChoice with
        | some δ => do
          let j : Fin (4 * κ) := ⟨sid, hsid⟩
          let dVec : BitString c := fun i => (s.sentD i.val).getD false
          let qEqs : List (BitString c × Bool) := (s.openEqs j).map fun e =>
            (e.vec, e.tagBit ^^ (δ && ((e.vec ⬝ᵥ dVec) ^^ e.idealVal)))
          let qMain ← if hne : (linSol c qEqs).Nonempty then
            ProbComp.sampleFinset (linSol c qEqs) hne else pure 0
          let qMask ← match s.setupResp with
            | some (es, resp) =>
              pure fun t : Fin κ =>
                (resp.tags.getD t.val []).getD j.val false ^^
                  (ofList c (es.getD t.val []) ⬝ᵥ qMain) ^^ (δ && resp.ys.getD t.val false)
            | none => ofList κ <$> uniformBits κ
          let qWord : List Bool := List.ofFn qMain ++ List.ofFn qMask
          let st' : FixedLenOTState :=
            { st with ot := { st.ot with senderMsgs := some ⟨qWord, qWord⟩, delivered := true } }
          let entry : DelQEntry c κ := { choice := δ, main := qMain, mask := qMask }
          return (.inr .ack,
            { s with
              sub := Function.update s.sub sid st'
              delQ := Function.update s.delQ j (some entry) })
        | none => pure (.inr .ack, s)
      else pure (.inr .ack, s)
    else pure (.inr .ack, s)

/-- Outer network handler of `hComSim0 cap` on `HComNetQ`. -/
@[expose] noncomputable def simOuter {c κ : ℕ} (C : Finset (Fin 2)) (nq : HComNetQ)
    (s : HComSimState c κ) :
    ProbOracleComp HComIdealNetSpec (HComNetR × HComSimState c κ) :=
  let L := c + κ
  let m := 4 * κ
  match nq with
  | .startCommitterSetup =>
    if (0 : Fin 2) ∈ C || s.committerSetup then pure (.ack, s)
    else
      let dummy := List.replicate L false
      let sub' := fun sid =>
        if sid < m && (s.sub sid).ot.senderMsgs.isNone then
          { s.sub sid with ot := { (s.sub sid).ot with senderMsgs := some ⟨dummy, dummy⟩ } }
        else s.sub sid
      pure (.ack, { s with committerSetup := true, sub := sub' })
  | .startVerifierSetup =>
    if (1 : Fin 2) ∈ C || s.verifierSetup then pure (.ack, s)
    else
      let sub' := fun sid =>
        if sid < m && (s.sub sid).ot.receiverChoice.isNone then
          { s.sub sid with ot := { (s.sub sid).ot with receiverChoice := some false } }
        else s.sub sid
      pure (.ack, { s with verifierSetup := true, sub := sub' })
  | .sendSetupChallenge =>
    if (1 : Fin 2) ∈ C then pure (.challenge none, s)
    else match s.chalEs with
      | some es => pure (.challenge (some es), s)
      | none =>
        if s.aborted || !s.verifierSetup then pure (.challenge none, s)
        else match pollFixedLenSubState s.sub m with
          | .aborted => do
            let _ ← qIdeal (.inr .abort)
            return (.challenge none, { s with aborted := true })
          | .pending => pure (.challenge none, s)
          | .ready _ => do
            let es ← ProbOracleComp.sample (sampleBitList κ c)
            let extU :=
              if (0 : Fin 2) ∈ C then strictMajorityVec (simMainDiffs (c := c) (κ := κ) s.sub)
              else none
            return (.challenge (some es), { s with chalEs := some es, extractedU := extU })
  | .sendSetupResponse es =>
    if (0 : Fin 2) ∈ C then pure (.setupResp none, s)
    else match s.setupResp with
      | some (_, resp) => pure (.setupResp (some resp), s)
      | none =>
        let authOk := if (1 : Fin 2) ∈ C then true else s.chalEs == some es
        if s.committerSetup && authOk && es.length == κ then do
          let ys ← ProbOracleComp.sample (uniformBits κ)
          let cols ← ProbOracleComp.sample (simSetupTagsLoop es ys s.delQ m le_rfl)
          let resp : SetupResp :=
            { ys := ys
              tags := List.ofFn fun t : Fin κ => List.ofFn fun j : Fin m => cols j t }
          return (.setupResp (some resp), { s with setupResp := some (es, resp) })
        else pure (.setupResp none, s)
  | .verifySetup resp =>
    if (1 : Fin 2) ∈ C || s.aborted || s.setupPassed || !s.verifierSetup then pure (.ack, s)
    else match s.chalEs with
      | none => pure (.ack, s)
      | some es =>
        if (0 : Fin 2) ∈ C then do
          let sampleSet := simSetupSampleSet s es resp
          let w ← ProbOracleComp.sample (uniformBits m)
          let deltaNew : BitString m := fun j =>
            if j ∈ sampleSet then w.getD j.val false else false
          let qsNew : List (List Bool) :=
            List.ofFn fun j : Fin m => simSelectOT s.sub j (deltaNew j)
          if checkSetupResp c κ (List.ofFn deltaNew) qsNew es resp then
            return (.ack,
              { s with setupPassed := true, deltaKnown := sampleSet, deltaVals := deltaNew })
          else do
            let _ ← qIdeal (.inr .abort)
            return (.ack,
              { s with aborted := true, deltaKnown := sampleSet, deltaVals := deltaNew })
        else
          if s.setupResp.map Prod.snd == some resp then
            pure (.ack, { s with setupPassed := true })
          else pure (.ack, s)
  | .sendCommit id =>
    if (0 : Fin 2) ∈ C then pure (.commitBit none, s)
    else match s.sentD id with
      | some d => pure (.commitBit (some d), s)
      | none =>
        if !s.committerSetup then pure (.commitBit none, s)
        else do
          match ← qIdeal (.inr (.queryCommit id)) with
          | .inr (some (.committed _)) =>
            let d ← ProbOracleComp.sample unifBool
            return (.commitBit (some d), { s with sentD := Function.update s.sentD id (some d) })
          | _ => return (.commitBit none, s)
  | .recvCommit id d =>
    if (1 : Fin 2) ∈ C || s.aborted || !s.setupPassed || !(id < c) ||
        (s.recvD id).isSome then pure (.ack, s)
    else if (0 : Fin 2) ∈ C then
      if hid : id < c then do
        let u := s.extractedU.getD 0
        let b := d ^^ u ⟨id, hid⟩
        let _ ← qIdeal (.inl (0, .commit id b))
        let _ ← qIdeal (.inr (.deliverCommit id))
        return (.ack, { s with recvD := Function.update s.recvD id (some d) })
      else pure (.ack, s)
    else if s.sentD id == some d then do
      let _ ← qIdeal (.inr (.deliverCommit id))
      return (.ack, { s with recvD := Function.update s.recvD id (some d) })
    else pure (.ack, s)
  | .sendOpen ids =>
    if (0 : Fin 2) ∈ C then pure (.openMsg none, s)
    else match s.sentOpen ids with
      | some msg => pure (.openMsg (some msg), s)
      | none =>
        if !s.committerSetup || !ids.all (fun id => (s.sentD id).isSome) then
          pure (.openMsg none, s)
        else do
          match ← qIdeal (.inr (.queryOpen ids)) with
          | .inr (some (.openedLin _ v)) =>
            let res ← ProbOracleComp.sample (simOpenTagLoop ids v s.sentD s.delQ s.openEqs m le_rfl)
            let tag := List.ofFn res.1
            return (.openMsg (some (v, tag)),
              { s with
                sentOpen := Function.update s.sentOpen ids (some (v, tag))
                openEqs := res.2 })
          | _ => return (.openMsg none, s)
  | .recvOpen ids y tag =>
    if (1 : Fin 2) ∈ C || s.aborted || !s.setupPassed || (s.recvOpen ids).isSome ||
        !ids.all (fun id => (s.recvD id).isSome) then pure (.ack, s)
    else if (0 : Fin 2) ∈ C then
      let u := s.extractedU.getD 0
      let expectedY := xorBits s.recvD ids ^^ (linVec c ids ⬝ᵥ u)
      if y == expectedY then
        let qsCur : List (List Bool) :=
          List.ofFn fun j : Fin m => simSelectOT s.sub j (s.deltaVals j)
        if checkOpenMsg κ (List.ofFn s.deltaVals) qsCur s.recvD ids y tag then do
          let _ ← qIdeal (.inl (0, .openLin ids))
          let _ ← qIdeal (.inr (.deliverOpen ids))
          return (.ack, { s with recvOpen := Function.update s.recvOpen ids (some y) })
        else do
          let _ ← qIdeal (.inr .abort)
          return (.ack, { s with aborted := true })
      else do
        let w ← ProbOracleComp.sample (uniformBits m)
        let deltaAll : BitString m := fun j =>
          if j ∈ s.deltaKnown then s.deltaVals j else w.getD j.val false
        let qsAll : List (List Bool) :=
          List.ofFn fun j : Fin m => simSelectOT s.sub j (deltaAll j)
        if checkOpenMsg κ (List.ofFn deltaAll) qsAll s.recvD ids y tag then do
          let _ ← qIdeal (.inl (0, .openLin ids))
          let _ ← qIdeal (.inr (.deliverOpen ids))
          return (.ack,
            { s with
              recvOpen := Function.update s.recvOpen ids (some y)
              deltaKnown := Finset.univ
              deltaVals := deltaAll })
        else do
          let _ ← qIdeal (.inr .abort)
          return (.ack,
            { s with aborted := true, deltaKnown := Finset.univ, deltaVals := deltaAll })
    else if s.sentOpen ids == some (y, tag) then do
      let _ ← qIdeal (.inr (.deliverOpen ids))
      return (.ack, { s with recvOpen := Function.update s.recvOpen ids (some y) })
    else pure (.ack, s)
  | .abort =>
    if (1 : Fin 2) ∈ C then pure (.ack, s)
    else do
      let _ ← qIdeal (.inr .abort)
      return (.ack, { s with aborted := true })

end HCom

/-- Universal straight-line dummy-adversary simulator for `hComProtocol0 cap` realizing
`fHCom 0 cap` across all static corruption sets `C : Finset (Fin 2)`. -/
@[expose] noncomputable def hComSim0 (cap : ℕ → ℕ) : HComSim := fun κ C =>
  let c := cap κ
  { State := HComSimState c κ
    init := pure {}
    handle q s := match q with
      | .inl _ => pure (.inl none, s)
      | .inr (.outer nq) => (fun p => (.inr (.inl p.1), p.2)) <$> simOuter C nq s
      | .inr (.sub sid rq) =>
        if (0 : Fin 2) ∉ C && (1 : Fin 2) ∈ C then
          (fun p => (.inr (.inr p.1), p.2)) <$>
            ProbOracleComp.sample (simSubCorruptVerifier sid rq s)
        else
          let p := routedPure C fotFixedLenInput fotFixedLenBackdoor rq (s.sub sid)
          pure (.inr (.inr p.1), { s with sub := Function.update s.sub sid p.2 }) }

/-! ### Simulator call-budget bound (`4 * X + 2`) -/

private theorem simSubCorruptVerifier_isQueryBounded {c κ : ℕ} (sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (s : HComSimState c κ) :
    (simSubCorruptVerifier sid rq s).IsQueryBounded 2 := by
  dsimp only [simSubCorruptVerifier]
  rcases rq with ⟨i, x⟩ | bq
  · dsimp only
    exact qb_if (OracleComp.IsCostBounded.pure _ _) (OracleComp.IsCostBounded.pure _ _)
  · cases bq with
    | query | abort => exact OracleComp.IsCostBounded.pure _ _
    | deliver =>
      dsimp only
      refine qb_dif (fun hsid => qb_if ?_ (OracleComp.IsCostBounded.pure _ _))
        (fun _ => OracleComp.IsCostBounded.pure _ _)
      cases (s.sub sid).ot.receiverChoice with
      | none => exact OracleComp.IsCostBounded.pure _ _
      | some δ =>
        refine qb_dif
          (fun hne => (ProbComp.sampleFinset_isQueryBounded _ hne).bind (m := 1) fun _ => ?_)
          (fun _ => (OracleComp.IsCostBounded.pure _ 1).bind (m := 1) fun _ => ?_)
        all_goals
          cases s.setupResp with
          | some _ => exact OracleComp.IsCostBounded.pure _ 1
          | none =>
            exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
              (uniformBits_isQueryBounded κ)).bind_pure

private theorem simOuter_isQueryBounded {c κ : ℕ} (C : Finset (Fin 2)) (nq : HComNetQ)
    (s : HComSimState c κ) :
    OracleComp.IsQueryBounded (simOuter C nq s) (4 * κ + 3) := by
  have hp : ∀ {α : Type} (x : α),
      OracleComp.IsQueryBounded (pure x : ProbOracleComp HComIdealNetSpec α) (4 * κ + 3) :=
    fun x => OracleComp.IsCostBounded.pure x _
  have hq : ∀ (q : RoutedNetQ 2 HComInput HComBackdoor),
      OracleComp.IsQueryBounded (qIdeal q) 1 := fun _ => OracleComp.IsCostBounded.query _
  dsimp only [simOuter]
  cases nq with
  | startCommitterSetup | startVerifierSetup => exact qb_if (hp _) (hp _)
  | sendSetupChallenge =>
    refine qb_if (hp _) ?_
    cases s.chalEs with
    | some _ => exact hp _
    | none =>
      refine qb_if (hp _) ?_
      cases pollFixedLenSubState s.sub (4 * κ) with
      | aborted => exact ((hq _).bind_pure).mono (by omega)
      | pending => exact hp _
      | ready _ =>
        exact ((Machine.isQueryBounded_sample (sampleBitList_isQueryBounded κ c)).bind_pure).mono
          (by omega)
  | sendSetupResponse es =>
    refine qb_if (hp _) ?_
    cases s.setupResp with
    | some _ => exact hp _
    | none =>
      exact qb_if (((Machine.isQueryBounded_sample (uniformBits_isQueryBounded κ)).bind fun _ =>
        (Machine.isQueryBounded_sample
          (simSetupTagsLoop_isQueryBounded es _ s.delQ (4 * κ) le_rfl)).bind_pure).mono (by omega))
        (hp _)
  | verifySetup resp =>
    refine qb_if (hp _) ?_
    cases s.chalEs with
    | none => exact hp _
    | some _ =>
      exact qb_if (((Machine.isQueryBounded_sample (uniformBits_isQueryBounded (4 * κ))).bind
        (m := 1) fun _ => qb_if (OracleComp.IsCostBounded.pure _ 1) (hq _).bind_pure).mono
        (by omega)) (qb_if (hp _) (hp _))
  | sendCommit id =>
    refine qb_if (hp _) ?_
    cases s.sentD id with
    | some _ => exact hp _
    | none =>
      refine qb_if (hp _) (((hq _).bind (m := 1) fun _ => ?_).mono (by omega))
      split
      · exact (Machine.isQueryBounded_sample unifBool_isQueryBounded).bind_pure
      · exact OracleComp.IsCostBounded.pure _ 1
  | recvCommit id d =>
    exact qb_if (hp _) (qb_if
      (qb_dif (fun _ => ((hq _).bind fun _ => (hq _).bind_pure).mono (by omega)) (fun _ => hp _))
      (qb_if ((hq _).bind_pure.mono (by omega)) (hp _)))
  | sendOpen ids =>
    refine qb_if (hp _) ?_
    cases s.sentOpen ids with
    | some _ => exact hp _
    | none =>
      refine qb_if (hp _) (((hq _).bind (m := 4 * κ) fun _ => ?_).mono (by omega))
      split
      · exact (Machine.isQueryBounded_sample
          (simOpenTagLoop_isQueryBounded ids _ s.sentD s.delQ s.openEqs (4 * κ) le_rfl)).bind_pure
      · exact OracleComp.IsCostBounded.pure _ _
  | recvOpen ids y tag =>
    exact qb_if (hp _) (qb_if
      (qb_if (qb_if (((hq _).bind fun _ => (hq _).bind_pure).mono (by omega))
        ((hq _).bind_pure.mono (by omega)))
        (((Machine.isQueryBounded_sample (uniformBits_isQueryBounded (4 * κ))).bind (m := 2)
          fun _ => qb_if ((hq _).bind fun _ => (hq _).bind_pure)
            ((hq _).bind_pure.mono (by omega))).mono (by omega)))
      (qb_if ((hq _).bind_pure.mono (by omega)) (hp _)))
  | abort => exact qb_if (hp _) ((hq _).bind_pure.mono (by omega))

/-- Every activation of `hComSim0 cap` makes at most `4 * κ + 3` calls (independent of `cap`). -/
theorem hComSim0_polyBounded (cap : ℕ → ℕ) :
    (hComSim0 cap).PolyBounded (4 * Polynomial.X + 3) := fun κ C => by
  have hev : (4 * Polynomial.X + 3 : Polynomial ℕ).eval κ = 4 * κ + 3 := by
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  rw [hev]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with p | (nq | ⟨sid, rq⟩)
  · exact OracleComp.IsCostBounded.pure _ _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (simOuter_isQueryBounded C nq s)
  · dsimp only [hComSim0, StateT.run]
    exact qb_if
      (((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (Machine.isQueryBounded_sample (simSubCorruptVerifier_isQueryBounded sid rq s))).mono
        (by omega))
      (OracleComp.IsCostBounded.pure _ _)

namespace HCom

/-! ### Ideal-oracle evaluation, single-step helpers, and both-corrupt exact simulation -/

/-- Typed wrapper for `idealNetOracle (fHCom 0 cap) C` avoiding `.State` projections. -/
@[expose] noncomputable def hComIdealOracle (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComInput HComBackdoor) (s : HComState) :
    PMF (HComIdealNetSpec q × HComState) :=
  idealNetOracle (fHCom 0 cap) C q s

theorem runWith_qIdeal_backdoor (cap : ℕ → ℕ) (C : Finset (Fin 2)) (bq : HComBackdoor)
    (sF : HComState) :
    ProbOracleComp.runWith (hComIdealOracle cap C) (qIdeal (.inr bq)) sF =
      PMF.pure (.inr (sF.stepBackdoor bq).1, (sF.stepBackdoor bq).2) := by
  rw [qIdeal, queryNet, ProbOracleComp.runWith_query, hComIdealOracle]
  erw [idealNetOracle_inr]
  simp [fHCom, StateT.run, ProbComp.eval_pure]

theorem runWith_qIdeal_corruptInput (cap : ℕ → ℕ) {C : Finset (Fin 2)} {i : Fin 2}
    (hi : i ∈ C) (x : HComInput) (sF : HComState) :
    ProbOracleComp.runWith (hComIdealOracle cap C) (qIdeal (.inl (i, x))) sF =
      PMF.pure (.inl (sF.stepInput 0 i x).1, (sF.stepInput 0 i x).2) := by
  rw [qIdeal, queryNet, ProbOracleComp.runWith_query, hComIdealOracle]
  erw [idealNetOracle_inl]
  simp [hi, fHCom, StateT.run, ProbComp.eval_pure]

theorem closeEval_runFrom_liftDynParty_fixed_sample_bind {α β : Type} (L : ℕ) (C : Finset (Fin 2))
    (p : ProbComp α) (k : α → ProbOracleComp StringOTDynSpec β) (sub : ℕ → FixedLenOTState) :
    Machine.closeEval
        ((eagerFixedLenRouter L C).runFrom (liftDynParty (ProbOracleComp.sample p >>= k)) sub) =
      p.eval.bind fun a =>
        Machine.closeEval ((eagerFixedLenRouter L C).runFrom (liftDynParty (k a)) sub) := by
  rw [liftDynParty_fixed_bind, liftDynParty_fixed_sample]
  erw [Machine.runFrom_bind, Machine.closeEval_bind, Machine.runFrom_sample,
    Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map]
  rfl

private theorem runFrom_eagerFixed_inr (L : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (sub : ℕ → FixedLenOTState) :
    (eagerFixedLenRouter L C).runFrom (ProbOracleComp.query (sid, Sum.inr rq)) sub =
      let p := routedPure C fotFixedLenInput fotFixedLenBackdoor rq (sub sid)
      pure (p.1, Function.update sub sid p.2) := by
  erw [Machine.runFrom_query]
  rfl

/-- Closed single-step distribution of `hComRealEager`. -/
@[expose] noncomputable def realStep (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : HComExecQ)
    (s : HComHybridState × (ℕ → FixedLenOTState)) :
    PMF (HComExecSpec q × (HComHybridState × (ℕ → FixedLenOTState))) :=
  Machine.closeEval (((hComRealEager cap κ C).handle q).run s)

/-- Closed single-step distribution of `execMachine (fHCom 0 cap).toProtocol (hComSim0 cap)`. -/
@[expose] noncomputable def idealStep (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : HComExecQ)
    (s : HComSimState (cap κ) κ × HComState) :
    PMF (HComExecSpec q × (HComSimState (cap κ) κ × HComState)) :=
  Machine.closeEval (((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ C).handle q).run s)

private theorem eval_init_hComRealEager (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hComRealEager cap κ C).init.eval = PMF.pure ({}, fun _ => { msgLen := hComOTLen cap κ }) := by
  have hinit : (hComRealEager cap κ C).init =
      (pure ({}, fun _ => { msgLen := hComOTLen cap κ }) :
        ProbComp (HComHybridState × (ℕ → FixedLenOTState))) := by
    simp [hComRealEager, corruptRouter, Machine.comp, dynHybridWrap, hybridWrapWith, hComHybrid0,
      eagerFixedLenRouter]
  exact (congrArg ProbComp.eval hinit).trans (ProbComp.eval_pure _)

theorem eval_init_hComIdeal (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ C).init.eval =
      PMF.pure ({}, { cap := cap κ }) := by
  have hinit : (execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ C).init =
      (pure ({}, { cap := cap κ }) : ProbComp (HComSimState (cap κ) κ × HComState)) := by
    simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, hComSim0,
      IdealFunctionality.toProtocol, fHCom]
  exact (congrArg ProbComp.eval hinit).trans (ProbComp.eval_pure _)

theorem realStep_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComInput)
    (s : HComHybridState × (ℕ → FixedLenOTState)) :
    realStep cap κ C (.inl (i, x)) s =
      if i ∈ C then PMF.pure (none, s)
      else (Machine.closeEval ((eagerFixedLenRouter (hComOTLen cap κ) C).runFrom
        (liftDynParty (((hComHybrid0 cap κ C).handle (.inl (i, x))).run s.1)) s.2)).map
        fun ((r, sH'), sub') => (r, (sH', sub')) := by
  rcases s with ⟨sH, sub⟩
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, realStep]
    erw [corruptRouter_handle_inl_of_mem _ _ hi, Machine.closeEval_pure]
    rfl
  · simp only [hi, ↓reduceIte, realStep]
    erw [corruptRouter_handle_inl_of_notMem _ _ hi, Machine.closeEval_comp_handle]
    rfl

theorem realStep_inr_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComInput)
    (s : HComHybridState × (ℕ → FixedLenOTState)) :
    realStep cap κ C (.inr (.inl (i, x))) s = PMF.pure (.inl none, s) := by
  rcases s with ⟨sH, sub⟩
  by_cases hi : i ∈ C
  · have h0 : ((hComHybrid0 cap κ C).handle (.inl (i, x))).run sH = pure (none, sH) := by
      fin_cases i <;> simp_all [hComHybrid0, StateT.run]
    dsimp only [realStep]
    erw [closeEval_corruptRouter_inr_inl_mem _ _ hi, Machine.closeEval_comp_handle]
    change PMF.map _ (PMF.map _ (Machine.closeEval
      ((eagerFixedLenRouter (hComOTLen cap κ) C).runFrom
        (liftDynParty (((hComHybrid0 cap κ C).handle (.inl (i, x))).run sH)) sub))) = _
    rw [h0]
    erw [liftDynParty_fixed_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map,
      PMF.pure_map]
    rfl
  · exact closeEval_corruptRouter_inr_inl_notMem _ _ hi _ _

theorem realStep_outer (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (nq : HComNetQ)
    (s : HComHybridState × (ℕ → FixedLenOTState)) :
    realStep cap κ C (.inr (.inr (.outer nq))) s =
      (Machine.closeEval ((eagerFixedLenRouter (hComOTLen cap κ) C).runFrom
        (liftDynParty (((hComHybrid0 cap κ C).handle (.inr nq)).run s.1)) s.2)).map
        fun ((r, sH'), sub') => (.inr (.inl r), (sH', sub')) := by
  rcases s with ⟨sH, sub⟩
  have hhandle :
      ((dynHybridWrap (NQ := RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
          (NR := RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)
          (hComHybrid0 cap κ C)).handle (.inr (.outer nq))).run sH =
        (fun p => (Sum.inl p.1, p.2)) <$>
          liftDynParty (NQ := RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
            (NR := RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)
            (((hComHybrid0 cap κ C).handle (.inr nq)).run sH) :=
    (congrArg
      (liftDynParty (NQ := RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
        (NR := RoutedNetR (OTOutput (List Bool)) OTBackdoorReply))
      (StateT.run_map _ _ (sH : (hComHybrid0 cap κ C).State))).trans
      (OracleComp.interpret_map _ _ _)
  dsimp only [realStep]
  erw [closeEval_corruptRouter_inr_inr, Machine.closeEval_comp_handle, hhandle,
    Machine.runFrom_map, Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
  rfl

theorem realStep_sub (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (s : HComHybridState × (ℕ → FixedLenOTState)) :
    realStep cap κ C (.inr (.inr (.sub sid rq))) s =
      let p := routedPure C fotFixedLenInput fotFixedLenBackdoor rq (s.2 sid)
      PMF.pure (.inr (.inr p.1), (s.1, Function.update s.2 sid p.2)) := by
  rcases s with ⟨sH, sub⟩
  dsimp only [realStep]
  erw [closeEval_corruptRouter_inr_inr, Machine.closeEval_comp_handle]
  change PMF.map _ (PMF.map _ (Machine.closeEval ((eagerFixedLenRouter (hComOTLen cap κ) C).runFrom
    (ProbOracleComp.query (sid, Sum.inr rq) >>= fun r => pure (Sum.inr r, sH)) sub))) = _
  erw [Machine.runFrom_bind, runFrom_eagerFixed_inr, pure_bind, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
  rfl

theorem idealStep_inl_of_mem (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C)
    (x : HComInput) (sS : HComSimState (cap κ) κ) (sF : HComState) :
    idealStep cap κ C (.inl (i, x)) (sS, sF) = PMF.pure (none, (sS, sF)) :=
  closeEval_execMachine_ideal_inl_of_mem (fHCom 0 cap) (hComSim0 cap) κ hi x (sS, sF)

theorem idealStep_inl_of_notMem (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2}
    (hi : i ∉ C) (x : HComInput) (sS : HComSimState (cap κ) κ) (sF : HComState) :
    idealStep cap κ C (.inl (i, x)) (sS, sF) =
      let p := sF.stepInput 0 i x
      PMF.pure (p.1, (sS, p.2)) := by
  refine (closeEval_execMachine_ideal_inl_of_notMem (fHCom 0 cap)
    (hComSim0 cap) κ hi x (sS, sF)).trans ?_
  simp only [fHCom, StateT.run, ProbComp.eval_pure, PMF.pure_map]
  rfl

theorem idealStep_inr (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComInput HComCompNetQ)
    (sS : HComSimState (cap κ) κ) (sF : HComState) :
    idealStep cap κ C (.inr q) (sS, sF) =
      (ProbOracleComp.runWith (hComIdealOracle cap C)
        ((hComSim0 cap κ C).handle q sS) sF).map
        fun ((r, sS'), sF') => (r, (sS', sF')) :=
  closeEval_execMachine_ideal_inr (fHCom 0 cap) (hComSim0 cap) κ C q sS sF

theorem idealStep_inr_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComInput)
    (sS : HComSimState (cap κ) κ) (sF : HComState) :
    idealStep cap κ C (.inr (.inl (i, x))) (sS, sF) = PMF.pure (.inl none, (sS, sF)) := by
  rw [idealStep_inr]
  simp [hComSim0, ProbOracleComp.runWith_pure]

theorem idealStep_outer (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (nq : HComNetQ)
    (sS : HComSimState (cap κ) κ) (sF : HComState) :
    idealStep cap κ C (.inr (.inr (.outer nq))) (sS, sF) =
      (ProbOracleComp.runWith (hComIdealOracle cap C) (simOuter C nq sS) sF).map
        fun ((r, sS'), sF') => (.inr (.inl r), (sS', sF')) := by
  rw [idealStep_inr]
  dsimp only [hComSim0, StateT.run]
  rw [ProbOracleComp.runWith_map, PMF.map_comp]
  rfl

private theorem eq_init_of_mem_support_hComIdeal {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {s : (execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ C).State}
    (hs : s ∈ (execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ C).init.eval.support) :
    (s : HComSimState (cap κ) κ × HComState) = ({}, { cap := cap κ }) := by
  let s' : HComSimState (cap κ) κ × HComState := s
  have h' : s' ∈ (PMF.pure (({} : HComSimState (cap κ) κ),
      ({ cap := cap κ } : HComState))).support :=
    (congrArg (fun p : PMF (HComSimState (cap κ) κ × HComState) => s' ∈ p.support)
      (eval_init_hComIdeal cap κ C)).mp hs
  exact (PMF.mem_support_pure_iff _ _).mp h'

/-- Exact kernel lifting for `hComProtocol0` against `hComSim0` (avoids `.State` projections). -/
theorem eval_exec_hCom_of_kernel (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (Inv : HComSimState (cap κ) κ × HComState → Prop)
    (μ : HComSimState (cap κ) κ × HComState → PMF (HComHybridState × (ℕ → FixedLenOTState)))
    (hstep : ∀ q (sS : HComSimState (cap κ) κ) (sF : HComState), Inv (sS, sF) →
      (μ (sS, sF)).bind (fun t => realStep cap κ C q t) =
      (idealStep cap κ C q (sS, sF)).bind fun y => (μ y.2).map fun t => (y.1, t))
    (hkeep : ∀ q (sS : HComSimState (cap κ) κ) (sF : HComState), Inv (sS, sF) →
      ∀ y ∈ (idealStep cap κ C q (sS, sF)).support, Inv y.2)
    (hinit : PMF.pure (({} : HComHybridState), fun _ : ℕ => { msgLen := hComOTLen cap κ }) =
      μ ({}, { cap := cap κ }))
    (hinitInv : Inv ({}, { cap := cap κ }))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (z : List Bool) :
    (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHCom 0 cap).toProtocol (hComSim0 cap) C Z κ z).eval := by
  rw [exec_dummyAdversary]
  dsimp only [exec]
  rw [eval_run_corruptRouter_hComProtocol0_eq_eager]
  refine Machine.eval_run_eq_of_kernel (hComRealEager cap κ C)
    (execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ C) Inv μ
    (fun q s hs => hstep q s.1 s.2 hs)
    (fun q s hs y hy => hkeep q s.1 s.2 hs y hy) ?_ ?_ (Z κ z)
  · erw [eval_init_hComRealEager, eval_init_hComIdeal, PMF.pure_bind]
    exact hinit
  · intro s hs
    exact eq_init_of_mem_support_hComIdeal hs ▸ hinitInv

/-- Budgeted kernel closeness lifting for `hComProtocol0` against `hComSim0`. -/
theorem closeTo_exec_hCom_of_kernel (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (Inv : HComSimState (cap κ) κ × HComState → Prop)
    (μ : HComSimState (cap κ) κ × HComState → PMF (HComHybridState × (ℕ → FixedLenOTState)))
    (budget : HComSimState (cap κ) κ × HComState → ENNReal) (δ : ENNReal)
    (hinit : PMF.pure (({} : HComHybridState), fun _ : ℕ => { msgLen := hComOTLen cap κ }) =
      μ ({}, { cap := cap κ }))
    (hinitInv : Inv ({}, { cap := cap κ }) ∧ budget ({}, { cap := cap κ }) ≤ δ)
    (hstep : ∀ (q : HComExecQ) (sS : HComSimState (cap κ) κ) (sF : HComState)
      (k₁ : HComExecSpec q × (HComHybridState × (ℕ → FixedLenOTState)) → PMF Bool)
      (k₂ : HComExecSpec q × (HComSimState (cap κ) κ × HComState) → PMF Bool),
      Inv (sS, sF) →
      (∀ r s'', Inv s'' →
        CloseTo ((μ s'').bind fun t => k₁ (r, t)) (k₂ (r, s'')) (budget s'')) →
      CloseTo ((μ (sS, sF)).bind fun t => (realStep cap κ C q t).bind k₁)
        ((idealStep cap κ C q (sS, sF)).bind k₂) (budget (sS, sF)))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (z : List Bool) :
    CloseTo (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (fHCom 0 cap).toProtocol (hComSim0 cap) C Z κ z).eval δ := by
  rw [exec_dummyAdversary]
  dsimp only [exec]
  rw [eval_run_corruptRouter_hComProtocol0_eq_eager]
  refine Machine.closeTo_eval_run_of_kernel (hComRealEager cap κ C)
    (execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ C) Inv μ budget δ (Z κ z) ?_ ?_ ?_
  · erw [eval_init_hComRealEager, eval_init_hComIdeal, PMF.pure_bind]
    exact hinit
  · intro s hs
    exact eq_init_of_mem_support_hComIdeal hs ▸ hinitInv
  · intro q s k₁ k₂ hs hk
    exact hstep q s.1 s.2 k₁ k₂ hs hk

/-- Exact `0`-error simulation when both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`). -/
theorem eval_exec_bothCorrupt (cap : ℕ → ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHCom 0 cap).toProtocol (hComSim0 cap) C Z κ z).eval := by
  have hall : ∀ i : Fin 2, i ∈ C := fun i => by fin_cases i <;> assumption
  let μ : HComSimState (cap κ) κ × HComState → PMF (HComHybridState × (ℕ → FixedLenOTState)) :=
    fun st => PMF.pure ({}, st.1.sub)
  refine eval_exec_hCom_of_kernel cap κ C (fun _ => True) μ ?_ (fun _ _ _ _ _ _ => trivial)
    rfl trivial Z z
  intro q sS sF _
  dsimp only [μ]
  rw [PMF.pure_bind]
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨sid, rq⟩))
  · rw [realStep_inl, idealStep_inl_of_mem cap κ (hall i)]
    simp [hall i]
  · rw [realStep_inr_inl, idealStep_inr_inl]
    simp
  · rw [realStep_outer, idealStep_outer]
    dsimp only [hComHybrid0, simOuter, StateT.run]
    cases nq <;>
      simp only [h0, h1, decide_true, Bool.true_or, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.pure_map, PMF.pure_bind, liftDynParty_fixed_pure]
    all_goals
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  · rw [realStep_sub, idealStep_inr]
    simp [hComSim0, h0, ProbOracleComp.runWith_pure]

end HCom

end Cslib.Crypto.Protocols.UC
