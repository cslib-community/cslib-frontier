/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
-- Internal CommittedOT proof modules: reads unexposed definitions and private proof lemmas.
import all CslibFrontier.Crypto.Protocols.UC.Functionality.CommittedOT
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MajorityCircuit
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Layout
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop2
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.UpdateSimp

/-!
# Honest-Run Completeness of `comOTProtocol`

Defines the honest single-OT scheduling environment `comOTHonestEnv` and proves
`eval_exec_comOTHonestEnv`: on honest parties (`C = ∅`), `comOTProtocol cap otCap` completes any
valid bidirectional committed 1-out-of-2 OT on `(sender, otId, slot0, slot1, slotC, slotOut)` with
probability `1`, outputting `otSenderDone otId slotC slotOut` to `sender`,
`otRecvDone sender otId slot0 slot1 slotOut (if c then b1 else b0)` to `1 - sender`, and opening
`[slotOut]` to `if c then b1 else b0` via `fHComAnd.openLin`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Honest-run environment `comOTHonestEnv` -/

private abbrev ComOTExecSpec :=
  execSpec 2 ComOTInput ComOTOutput
    (RoutedNetQ 2 ComOTInput ComOTFullNetQ) (RoutedNetR ComOTOutput ComOTFullNetR)

private def decOuterR : RoutedNetR ComOTOutput ComOTFullNetR → ComOTNetR
  | Sum.inr (Sum.inl out) => out
  | _ => .ack

private def decHComR : RoutedNetR ComOTOutput ComOTFullNetR → Option HComAndOutput
  | Sum.inr (Sum.inr ⟨0, Sum.inr out⟩) => out
  | _ => none

private def envOuter (nq : ComOTNetQ) : ProbOracleComp ComOTExecSpec ComOTNetR := do
  let r ← ProbOracleComp.query (spec := ComOTExecSpec) (Sum.inr (Sum.inr (.outer nq)))
  return decOuterR r

private def envHCom (bq : HComAndBackdoor) :
    ProbOracleComp ComOTExecSpec (Option HComAndOutput) := do
  let r ← ProbOracleComp.query (spec := ComOTExecSpec) (Sum.inr (Sum.inr (.sub 0 (Sum.inr bq))))
  return decHComR r

private def envFotDeliver (sender : Fin 2) (sid : ComOTSid) : ProbOracleComp ComOTExecSpec Unit :=
  if sender = 0 then
    ProbOracleComp.query (spec := ComOTExecSpec)
      (Sum.inr (Sum.inr (.sub 1 (Sum.inr (.sub sid (Sum.inr .deliver)))))) >>= fun _ => pure ()
  else
    ProbOracleComp.query (spec := ComOTExecSpec)
      (Sum.inr (Sum.inr (.sub 2 (Sum.inr (.sub sid (Sum.inr .deliver)))))) >>= fun _ => pure ()

private def envReadOpen (p : Fin 2) (ids : List ℕ) : ProbOracleComp ComOTExecSpec Bool := do
  let o ← envHCom (.hcom ⟨p, .queryOpen ids⟩)
  return match o with | some (.openedLin _ v) => v | _ => false

private def envLoop {α : Type} (n : ℕ) (init : α)
    (step : ℕ → α → ProbOracleComp ComOTExecSpec α) : ProbOracleComp ComOTExecSpec α :=
  match n with
  | 0 => pure init
  | k + 1 => do
    let acc ← envLoop k init step
    step k acc

private def envSetup (sender : Fin 2) (otId slot0 slot1 slotC slotOut : ℕ) (b0 b1 c : Bool) :
    ProbOracleComp ComOTExecSpec Unit := do
  let r := 1 - sender
  let _ ← queryParty sender (.commit slot0 b0)
  let _ ← queryParty sender (.commit slot1 b1)
  let _ ← queryParty r (.commit slotC c)
  let _ ← envHCom (.hcom ⟨sender, .deliverCommit slot0⟩)
  let _ ← envHCom (.hcom ⟨sender, .deliverCommit slot1⟩)
  let _ ← envHCom (.hcom ⟨r, .deliverCommit slotC⟩)
  let _ ← queryParty sender (.comOTSend otId slot0 slot1 slotOut)
  let _ ← queryParty r (.comOTRecv otId slotC slotOut)
  return ()

private def envRotChoose (cCap κ : ℕ) (sender : Fin 2) (otId : ℕ) :
    ProbOracleComp ComOTExecSpec Unit :=
  envLoop (numRots κ) () fun idx _ => do
    let rc := decodeRot κ idx
    let _ ← envOuter (.senderStep sender otId)
    let _ ← envOuter (.recvStep sender otId)
    let _ ← envHCom (.hcom ⟨sender, .deliverCommit (a0Slot cCap κ otId rc.block rc.idx rc.side)⟩)
    let _ ← envHCom (.hcom ⟨sender, .deliverCommit (a1Slot cCap κ otId rc.block rc.idx rc.side)⟩)
    let _ ← envHCom (.hcom ⟨1 - sender, .deliverCommit (bSlot cCap κ otId rc.block rc.idx rc.side)⟩)
    let _ ← envFotDeliver sender ⟨otId, rc.block, rc.idx, rc.side⟩
    return ()

private def envRotRecv (cCap κ : ℕ) (sender : Fin 2) (otId : ℕ) :
    ProbOracleComp ComOTExecSpec Unit :=
  envLoop (numRots κ) () fun idx _ => do
    let rc := decodeRot κ idx
    let _ ← envOuter (.recvStep sender otId)
    let _ ← envHCom (.hcom ⟨1 - sender, .deliverCommit (ySlot cCap κ otId rc.block rc.idx rc.side)⟩)
    let _ ← envOuter (.senderStep sender otId)
    return ()

private def envCoinCommit (cCap κ : ℕ) (sender : Fin 2) (otId : ℕ) :
    ProbOracleComp ComOTExecSpec Unit :=
  envLoop (numPairs κ) () fun idx _ => do
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let _ ← envOuter (.senderStep sender otId)
    let _ ← envHCom (.hcom ⟨sender, .deliverCommit (cSSlot cCap κ otId j k)⟩)
    let _ ← envOuter (.recvStep sender otId)
    return ()

private def envCoinSend (κ : ℕ) (sender : Fin 2) (otId : ℕ) :
    ProbOracleComp ComOTExecSpec (ℕ → Bool) :=
  envLoop (numPairs κ) (fun (_ : ℕ) => false) fun idx acc => do
    let out ← envOuter (.recvStep sender otId)
    let cR := match out with | .coinR (some v) => v | _ => false
    let _ ← envOuter (.deliverCoinR sender otId cR)
    return Function.update acc idx cR

private def envCoinOpen (cCap κ : ℕ) (sender : Fin 2) (otId : ℕ) (cRBits : ℕ → Bool) :
    ProbOracleComp ComOTExecSpec (ℕ → Bool) :=
  envLoop (numPairs κ) (fun (_ : ℕ) => false) fun idx acc => do
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let _ ← envOuter (.senderStep sender otId)
    let cS ← envReadOpen sender [cSSlot cCap κ otId j k]
    let cBit := cS ^^ cRBits idx
    let _ ← envHCom (.hcom ⟨sender, .deliverOpen [cSSlot cCap κ otId j k]⟩)
    let _ ← envHCom (.hcom ⟨sender, .deliverOpen [a0Slot cCap κ otId j k cBit]⟩)
    let _ ← envHCom (.hcom ⟨sender, .deliverOpen [a1Slot cCap κ otId j k cBit]⟩)
    let _ ← envOuter (.recvStep sender otId)
    let _ ← envHCom (.hcom ⟨1 - sender, .deliverOpen [bSlot cCap κ otId j k cBit]⟩)
    let _ ← envHCom (.hcom ⟨1 - sender, .deliverOpen [ySlot cCap κ otId j k cBit]⟩)
    return Function.update acc idx cS

private def envAuditVerify (κ : ℕ) (sender : Fin 2) (otId : ℕ) :
    ProbOracleComp ComOTExecSpec Unit :=
  envLoop (numPairs κ) () fun _ _ => do
    let _ ← envOuter (.senderStep sender otId)
    return ()

private def envStage1 (cCap κ : ℕ) (sender : Fin 2) (otId : ℕ) (cRBits cSBits : ℕ → Bool) :
    ProbOracleComp ComOTExecSpec (ℕ → Bool) := do
  let _ ← envOuter (.recvStep sender otId)
  let _ ← envHCom (.hcom ⟨1 - sender, .deliverCommit (uSlot cCap κ otId)⟩)
  envLoop (numPairs κ) (fun (_ : ℕ) => false) fun idx acc => do
    let j := (decodePair κ idx).1
    let k := (decodePair κ idx).2
    let sSide := !(cSBits idx ^^ cRBits idx)
    let ld := [bSlot cCap κ otId j k sSide, uSlot cCap κ otId]
    let _ ← envOuter (.recvStep sender otId)
    let deltaVal ← envReadOpen (1 - sender) ld
    let _ ← envHCom (.hcom ⟨1 - sender, .deliverOpen ld⟩)
    let _ ← envOuter (.senderStep sender otId)
    return Function.update acc idx deltaVal

private def envOpenAlign (cCap κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (surv delta : ℕ → ℕ → Bool) : ProbOracleComp ComOTExecSpec Unit :=
  envLoop (majWidth κ - 1) () fun t _ => do
    let j := t + 1
    let _ ← envOuter (.senderStep sender otId)
    let _ ← envHCom (.hcom ⟨sender, .deliverOpen (alignList cCap κ otId surv delta false j)⟩)
    let _ ← envHCom (.hcom ⟨sender, .deliverOpen (alignList cCap κ otId surv delta true j)⟩)
    return ()

private def envStage2Z (cCap κ : ℕ) (sender : Fin 2) (otId : ℕ)
    (surv delta : ℕ → ℕ → Bool) : ProbOracleComp ComOTExecSpec Unit :=
  envLoop (majWidth κ) () fun j _ => do
    let (d0, d1) ← if j = 0 then pure (false, false) else do
      let v0 ← envReadOpen sender (alignList cCap κ otId surv delta false j)
      let v1 ← envReadOpen sender (alignList cCap κ otId surv delta true j)
      pure (v0, v1)
    let _ ← envOuter (.recvStep sender otId)
    let _ ← envHCom (.hcom ⟨1 - sender, .deliverCommit (zSlot cCap κ otId j)⟩)
    let _ ← envHCom (.hcom ⟨1 - sender, .deliverOpen (zCheckList cCap κ otId (surv j) j d0 d1)⟩)
    let _ ← envOuter (.senderStep sender otId)
    return ()

private def envStage2Circ (cCap κ : ℕ) (sender : Fin 2) (otId : ℕ) :
    ProbOracleComp ComOTExecSpec Unit :=
  envLoop (majCircuit κ).gates.length () fun g _ => do
    let _ ← envOuter (.recvStep sender otId)
    match (majCircuit κ).gates[g]? with
    | none => return ()
    | some gate =>
      let dstSlot := majWireSlot cCap κ otId gate.dst
      let _ ← envHCom (.hcom ⟨1 - sender, .deliverCommit dstSlot⟩)
      let _ ← match gate with
        | .xor dst srcs _ =>
          envHCom (.hcom ⟨1 - sender, .deliverOpen (circXorList cCap κ otId dst srcs)⟩)
        | .and _ _ _ => envHCom (.deliverAnd (1 - sender) dstSlot)
      let _ ← envOuter (.senderStep sender otId)
      return ()

private def envStage6OpenDE (cCap κ : ℕ) (sender : Fin 2) (otId slot0 slot1 slotC : ℕ)
    (surv0 delta0 : ℕ → Bool) : ProbOracleComp ComOTExecSpec (Bool × Bool × Bool) := do
  let _ ← envOuter (.recvStep sender otId)
  let dBit ← envReadOpen (1 - sender) (dOpenList cCap κ otId slotC)
  let _ ← envHCom (.hcom ⟨1 - sender, .deliverOpen (dOpenList cCap κ otId slotC)⟩)
  let _ ← envOuter (.deliverD sender otId slotC)
  let le0 := eOpenList cCap κ otId surv0 delta0 dBit slot0
  let le1 := eOpenList cCap κ otId surv0 delta0 (!dBit) slot1
  let e0 ← envReadOpen sender le0
  let e1 ← envReadOpen sender le1
  let _ ← envHCom (.hcom ⟨sender, .deliverOpen le0⟩)
  let _ ← envHCom (.hcom ⟨sender, .deliverOpen le1⟩)
  return (dBit, e0, e1)

private def envStage6Finish (cCap κ : ℕ) (sender : Fin 2) (otId slot0 slot1 slotC slotOut : ℕ)
    (b0 b1 c e0 e1 : Bool) : ProbOracleComp ComOTExecSpec Bool := do
  let r := 1 - sender
  let _ ← envOuter (.recvFinish sender otId slot0 slot1)
  let _ ← envHCom (.hcom ⟨r, .deliverCommit slotOut⟩)
  let _ ← envHCom (.hcom ⟨r, .deliverOpen (finalCheckList cCap κ otId slotOut slotC e0 e1)⟩)
  let _ ← envOuter (.senderStep sender otId)
  let os ← queryParty sender (.queryOT sender otId)
  let or ← queryParty r (.queryOT sender otId)
  let _ ← queryParty r (.openLin [slotOut])
  let _ ← envHCom (.hcom ⟨r, .deliverOpen [slotOut]⟩)
  let oo ← queryParty sender (.queryOpen [slotOut])
  let z := if c then b1 else b0
  return (os == some (.otSenderDone otId slotC slotOut) &&
    or == some (.otRecvDone sender otId slot0 slot1 slotOut z) &&
    oo == some (.openedLin [slotOut] z))

/-- Honest scheduling environment driving one bidirectional committed 1-out-of-2 OT on
`(sender, otId)` with sender inputs `(b0, b1)` at `(slot0, slot1)`, receiver choice `c` at `slotC`,
and fresh output slot `slotOut`, verifying `otSenderDone`, `otRecvDone`, and a subsequent
`openLin [slotOut]`. -/
def comOTHonestEnv (cap : ℕ → ℕ) (sender : Fin 2) (otId slot0 slot1 slotC slotOut : ℕ)
    (b0 b1 c : Bool) :
    Environment 2 ComOTInput ComOTOutput
      (RoutedNetQ 2 ComOTInput ComOTFullNetQ) (RoutedNetR ComOTOutput ComOTFullNetR) :=
  fun κ _ =>
    let cCap := cap κ
    do
      let _ ← envSetup sender otId slot0 slot1 slotC slotOut b0 b1 c
      let _ ← envRotChoose cCap κ sender otId
      let _ ← envRotRecv cCap κ sender otId
      let _ ← envCoinCommit cCap κ sender otId
      let cRBits ← envCoinSend κ sender otId
      let cSBits ← envCoinOpen cCap κ sender otId cRBits
      let _ ← envAuditVerify κ sender otId
      let deltaBits ← envStage1 cCap κ sender otId cRBits cSBits
      let surv := survSide κ cSBits cRBits
      let delta := fun j' k' => deltaBits (pairIdx κ j' k')
      let _ ← envOpenAlign cCap κ sender otId surv delta
      let _ ← envStage2Z cCap κ sender otId surv delta
      let _ ← envStage2Circ cCap κ sender otId
      let (_, e0, e1) ← envStage6OpenDE cCap κ sender otId slot0 slot1 slotC (surv 0) (delta 0)
      envStage6Finish cCap κ sender otId slot0 slot1 slotC slotOut b0 b1 c e0 e1

/-! ### Exact `C = ∅` equivalence between real and ideal executions -/

/-- When no party is corrupted (`C = ∅`), `comOTProtocol` with the dummy adversary has the exact
same output distribution as the ideal execution `fComOT ∘ comOTSim` (zero statistical error). -/
theorem eval_exec_real_eq_ideal_empty (cap otCap : ℕ → ℕ)
    (Z : Environment 2 ComOTInput ComOTOutput
      (RoutedNetQ 2 ComOTInput ComOTFullNetQ) (RoutedNetR ComOTOutput ComOTFullNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (comOTProtocol cap otCap) (dummyAdversary 2 _ _) ∅ Z κ z).eval =
      (exec (fComOT cap otCap).toProtocol (comOTSim cap otCap) ∅ Z κ z).eval := by
  rw [exec_dummyAdversary, eval_exec_real_eq_mid]
  have h0 : CloseTo ((midMachine cap otCap κ ∅).run (Z κ z)).eval
      ((execMachine (fComOT cap otCap).toProtocol (comOTSim cap otCap) κ ∅).run (Z κ z)).eval
      0 := by
    simpa only [midBudget_init_empty] using closeTo_mid_ideal_budget cap otCap κ ∅ (Z κ z)
  change ((midMachine cap otCap κ ∅).run (Z κ z)).eval =
    ((execMachine (fComOT cap otCap).toProtocol (comOTSim cap otCap) κ ∅).run (Z κ z)).eval
  exact PMF.ext fun a =>
    le_antisymm (by simpa using h0 {a}) (by simpa using h0.symm {a})

/-! ### Support-Hoare and continuation-passing (`ExecPost`) rules -/

private def SupportHoare {ι : Type} {E : ι → Type} {α : Type} (M : Machine OracleSpec.empty E)
    (P : M.State → Prop) (prog : ProbOracleComp E α) (Q : α → M.State → Prop) : Prop :=
  ∀ st, P st → ∀ x ∈ (Machine.closeEval (M.runFrom prog st)).support, Q x.1 x.2

private abbrev IdealExec (cap otCap : ℕ → ℕ) (κ : ℕ) :=
  execMachine (fComOT cap otCap).toProtocol (comOTSim cap otCap) κ ∅

private abbrev comOTSimInit (c oc κ : ℕ) : ComOTSimState :=
  { simHCom := HComAndState.init (c + oc * comOTStride κ) }

private abbrev ExecPost (cap otCap : ℕ → ℕ) (κ : ℕ)
    (sS : ComOTSimState) (sF : ComOTState) {α : Type}
    (prog : ProbOracleComp ComOTExecSpec α)
    (R : α → ComOTSimState × ComOTState → Prop) : Prop :=
  SupportHoare (IdealExec cap otCap κ) (fun st => st = (sS, sF)) prog R

private theorem SupportHoare.of_execPost {cap otCap : ℕ → ℕ} {κ : ℕ} {α : Type}
    {P : ComOTSimState × ComOTState → Prop} {prog : ProbOracleComp ComOTExecSpec α}
    {R : α → ComOTSimState × ComOTState → Prop}
    (h : ∀ sS sF, P (sS, sF) → ExecPost cap otCap κ sS sF prog R) :
    SupportHoare (IdealExec cap otCap κ) P prog R :=
  fun ⟨sS, sF⟩ hP => h sS sF hP (sS, sF) rfl

private theorem SupportHoare.pure {ι : Type} {E : ι → Type} {α : Type}
    {M : Machine OracleSpec.empty E} {P : M.State → Prop} {Q : α → M.State → Prop} {a : α}
    (h : ∀ st, P st → Q a st) : SupportHoare M P (Pure.pure a) Q := fun st hP x hx => by
  rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hx
  rcases hx with rfl
  exact h st hP

private theorem SupportHoare.bind {ι : Type} {E : ι → Type} {α β : Type}
    {M : Machine OracleSpec.empty E} {P : M.State → Prop} {R : α → M.State → Prop}
    {Q : β → M.State → Prop} {p : ProbOracleComp E α} {k : α → ProbOracleComp E β}
    (hp : SupportHoare M P p R) (hk : ∀ a, SupportHoare M (R a) (k a) Q) :
    SupportHoare M P (p >>= k) Q := fun st hP x hx => by
  rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hx
  rcases hx with ⟨⟨a, st1⟩, ha, hx⟩
  exact hk a st1 (hp st hP (a, st1) ha) x hx

private theorem SupportHoare.query {ι : Type} {E : ι → Type}
    {M : Machine OracleSpec.empty E} {P : M.State → Prop} {q : ι} {Q : E q → M.State → Prop}
    (h : ∀ st, P st → ∀ x ∈ (Machine.closeEval ((M.handle q).run st)).support, Q x.1 x.2) :
    SupportHoare M P (ProbOracleComp.query q) Q := fun st hP x hx => by
  erw [Machine.runFrom_query] at hx
  exact h st hP x hx

private theorem SupportHoare.envLoop {α : Type} {cap otCap : ℕ → ℕ} {κ : ℕ}
    {n : ℕ} {init : α} {step : ℕ → α → ProbOracleComp ComOTExecSpec α}
    (Inv : ℕ → α → ComOTSimState × ComOTState → Prop)
    (hStep : ∀ k < n, ∀ acc,
      SupportHoare (IdealExec cap otCap κ) (Inv k acc) (step k acc) (Inv (k + 1))) :
    SupportHoare (IdealExec cap otCap κ) (Inv 0 init) (envLoop n init step) (Inv n) := by
  induction n with
  | zero => exact SupportHoare.pure fun _ h => h
  | succ m ih =>
    exact (ih fun k hk => hStep k (Nat.lt_succ_of_lt hk)).bind fun acc =>
      hStep m (Nat.lt_succ_self m) acc

private theorem eval_run_eq_pure_of_hoare {ι : Type} {E : ι → Type} {α : Type}
    (M : Machine OracleSpec.empty E) {s0 : M.State} (hInit : M.init.eval = PMF.pure s0)
    {prog : ProbOracleComp E α} {a : α}
    (hH : SupportHoare M (fun st => st = s0) prog (fun out _ => out = a)) :
    (M.run prog).eval = PMF.pure a := by
  rw [Machine.eval_run_eq_bind_closeEval, hInit, PMF.pure_bind]
  exact Probability.PMF.map_eq_pure_iff.mpr fun x hx => hH s0 rfl x hx

private theorem ExecPost.ret {cap otCap : ℕ → ℕ} {κ : ℕ} {α : Type}
    {sS : ComOTSimState} {sF : ComOTState} {a : α}
    {R : α → ComOTSimState × ComOTState → Prop}
    (h : R a (sS, sF)) : ExecPost cap otCap κ sS sF (Pure.pure a) R :=
  SupportHoare.pure fun _ hEq => by subst hEq; exact h

private theorem ExecPost.bind_hoare {cap otCap : ℕ → ℕ} {κ : ℕ} {α β : Type}
    {sS : ComOTSimState} {sF : ComOTState}
    {P : ComOTSimState × ComOTState → Prop} {Q : α → ComOTSimState × ComOTState → Prop}
    {R : β → ComOTSimState × ComOTState → Prop}
    {p : ProbOracleComp ComOTExecSpec α} {k : α → ProbOracleComp ComOTExecSpec β}
    (hp : SupportHoare (IdealExec cap otCap κ) P p Q) (hP : P (sS, sF))
    (hk : ∀ a sS' sF', Q a (sS', sF') → ExecPost cap otCap κ sS' sF' (k a) R) :
    ExecPost cap otCap κ sS sF (p >>= k) R :=
  SupportHoare.bind
    (fun _ hEq => by subst hEq; exact hp (sS, sF) hP)
    fun a (st : ComOTSimState × ComOTState) hQ => hk a st.1 st.2 hQ st rfl

private theorem mem_support_runWith_bind {ι : Type} {E : ι → Type} {α β S : Type}
    {oracle : (i : ι) → S → PMF (E i × S)} {p : ProbOracleComp E α}
    {k : α → ProbOracleComp E β} {s : S} {y : β × S}
    (hy : y ∈ (ProbOracleComp.runWith oracle (p >>= k) s).support) :
    ∃ x ∈ (ProbOracleComp.runWith oracle p s).support,
      y ∈ (ProbOracleComp.runWith oracle (k x.1) x.2).support := by
  rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hy
  exact hy

private theorem mem_support_runWith_sample_bind {ι : Type} {E : ι → Type} {α β S : Type}
    {oracle : (i : ι) → S → PMF (E i × S)} {p : ProbComp α}
    {k : α → ProbOracleComp E β} {s : S} {y : β × S}
    (hy : y ∈ (ProbOracleComp.runWith oracle (ProbOracleComp.sample p >>= k) s).support) :
    ∃ a ∈ p.eval.support, y ∈ (ProbOracleComp.runWith oracle (k a) s).support := by
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
    PMF.mem_support_bind_iff] at hy
  exact hy

private theorem runWith_simSyncOT_of_eq {oc : ℕ} {sender : Fin 2} {otId : ℕ}
    {sS : ComOTSimState} {sF : ComOTState} {sSub : ComOTSenderSub} {rSub : ComOTRecvSub}
    (hS : sS.simSenderAnn sender otId = some sSub)
    (hR : sS.simRecvAnn sender otId = some rSub) :
    ProbOracleComp.runWith (idealPureOracle ∅) (simSyncOT ∅ oc sender otId sS) sF =
      PMF.pure (sS, sF) := by
  simp [simSyncOT, hS, hR, ProbOracleComp.runWith_pure]

private theorem mem_support_simSyncOT_bind {oc : ℕ} {sender : Fin 2} {otId : ℕ}
    {sS : ComOTSimState} {sF : ComOTState} {α : Type}
    {k : ComOTSimState → ProbOracleComp FComOTRoutedSpec α} {y : α × ComOTState}
    {sSub : ComOTSenderSub} {rSub : ComOTRecvSub}
    (hy : y ∈ (ProbOracleComp.runWith (idealPureOracle ∅)
        (simSyncOT ∅ oc sender otId sS >>= k) sF).support)
    (hAS : sS.simSenderAnn sender otId = some sSub)
    (hAR : sS.simRecvAnn sender otId = some rSub) :
    y ∈ (ProbOracleComp.runWith (idealPureOracle ∅) (k sS) sF).support := by
  rw [ProbOracleComp.runWith_bind, runWith_simSyncOT_of_eq hAS hAR, PMF.pure_bind] at hy
  exact hy

private theorem ExecPost.bind_party {cap otCap : ℕ → ℕ} {κ : ℕ} {i : Fin 2} {x : ComOTInput}
    {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {k : Option ComOTOutput → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (h : ExecPost cap otCap κ sS (sF.stepInput i x).2 (k (sF.stepInput i x).1) R) :
    ExecPost cap otCap κ sS sF (queryParty i x >>= k) R := by
  refine SupportHoare.bind
    (R := fun o st => o = (sF.stepInput i x).1 ∧ st = (sS, (sF.stepInput i x).2))
    (SupportHoare.query (M := IdealExec cap otCap κ) (q := Sum.inl (i, x)) fun st hEq y hy => by
      subst hEq
      erw [closeEval_execMachine_ideal_inl] at hy
      simp only [Finset.notMem_empty, ↓reduceIte, fComOT, StateT.run, ProbComp.eval_pure,
        PMF.pure_map] at hy
      erw [PMF.mem_support_pure_iff] at hy
      rcases hy with rfl
      exact ⟨rfl, rfl⟩)
    fun _ st ⟨ho, hst⟩ y hy => by
      subst ho
      exact h st hst y hy

private theorem ExecPost.bind_outer {cap otCap : ℕ → ℕ} {κ : ℕ} {nq : ComOTNetQ}
    {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {k : ComOTNetR → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (h : ∀ r sS' sF', ((r, sS'), sF') ∈ (ProbOracleComp.runWith (idealPureOracle ∅)
        (((comOTSim cap otCap κ ∅).handle (.inr (.outer nq))).run sS) sF).support →
      ExecPost cap otCap κ sS' sF' (k (decOuterR r)) R) :
    ExecPost cap otCap κ sS sF (envOuter nq >>= k) R := by
  unfold envOuter
  rw [bind_assoc]
  refine SupportHoare.bind
    (R := fun r (st : ComOTSimState × ComOTState) =>
      ((r, st.1), st.2) ∈ (ProbOracleComp.runWith (idealPureOracle ∅)
        (((comOTSim cap otCap κ ∅).handle (.inr (.outer nq))).run sS) sF).support)
    (SupportHoare.query (M := IdealExec cap otCap κ) (q := Sum.inr (Sum.inr (.outer nq)))
      fun st hEq y hy => by
        subst hEq
        erw [closeEval_execMachine_ideal_inr] at hy
        erw [idealNetOracle_fComOT cap otCap ∅, PMF.mem_support_map_iff] at hy
        rcases hy with ⟨⟨⟨r, sS'⟩, sF'⟩, hz, rfl⟩
        exact hz)
    fun r ⟨sS', sF'⟩ hz y hy => by
      rw [pure_bind] at hy
      exact h r sS' sF' hz (sS', sF') rfl y hy

private theorem ExecPost.bind_outer_handler {cap otCap : ℕ → ℕ} {κ : ℕ} {nq : ComOTNetQ}
    {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {handler : ProbOracleComp FComOTRoutedSpec (ComOTNetR × ComOTSimState)}
    {k : ComOTNetR → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (hMap : (((comOTSim cap otCap κ ∅).handle (.inr (.outer nq))).run sS) =
      (fun p : ComOTNetR × ComOTSimState => (Sum.inr (Sum.inl p.1), p.2)) <$> handler)
    (h : ∀ out sS' sF', ((out, sS'), sF') ∈ (ProbOracleComp.runWith (idealPureOracle ∅)
        handler sF).support →
      ExecPost cap otCap κ sS' sF' (k out) R) :
    ExecPost cap otCap κ sS sF (envOuter nq >>= k) R :=
  ExecPost.bind_outer fun r sS' sF' hy => by
    erw [hMap, ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hy
    rcases hy with ⟨⟨⟨out, s1⟩, sf1⟩, hw, hEq⟩
    obtain ⟨h1, rfl⟩ := Prod.mk.inj hEq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact h out s1 sf1 hw

private theorem ExecPost.bind_senderStep {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2} {otId : ℕ}
    {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {k : ComOTNetR → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (h : ∀ out sS' sF', ((out, sS'), sF') ∈ (ProbOracleComp.runWith (idealPureOracle ∅)
        (simHandleSenderStep ∅ (cap κ) (otCap κ) κ sender otId sS) sF).support →
      ExecPost cap otCap κ sS' sF' (k out) R) :
    ExecPost cap otCap κ sS sF (envOuter (.senderStep sender otId) >>= k) R :=
  ExecPost.bind_outer_handler (by
    change (fun p : ComOTNetR × ComOTSimState => (Sum.inr (Sum.inl p.1), p.2)) <$>
      (if sender ∈ (∅ : Finset (Fin 2)) then Pure.pure (ComOTNetR.ack, sS) else _) = _
    simp) h

private theorem ExecPost.bind_recvStep {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2} {otId : ℕ}
    {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {k : ComOTNetR → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (h : ∀ out sS' sF', ((out, sS'), sF') ∈ (ProbOracleComp.runWith (idealPureOracle ∅)
        (simHandleRecvStep ∅ (cap κ) (otCap κ) κ sender otId sS) sF).support →
      ExecPost cap otCap κ sS' sF' (k out) R) :
    ExecPost cap otCap κ sS sF (envOuter (.recvStep sender otId) >>= k) R :=
  ExecPost.bind_outer_handler (by
    change (fun p : ComOTNetR × ComOTSimState => (Sum.inr (Sum.inl p.1), p.2)) <$>
      (if (1 - sender) ∈ (∅ : Finset (Fin 2)) then Pure.pure (ComOTNetR.ack, sS) else _) = _
    simp) h

private theorem ExecPost.bind_deliverCoinR {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId : ℕ} {bit : Bool} {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {k : ComOTNetR → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (h : ∀ out sS' sF', ((out, sS'), sF') ∈ (ProbOracleComp.runWith (idealPureOracle ∅)
        (simHandleDeliverCoinR ∅ (otCap κ) κ sender otId bit sS) sF).support →
      ExecPost cap otCap κ sS' sF' (k out) R) :
    ExecPost cap otCap κ sS sF (envOuter (.deliverCoinR sender otId bit) >>= k) R :=
  ExecPost.bind_outer_handler (by
    change (fun p : ComOTNetR × ComOTSimState => (Sum.inr (Sum.inl p.1), p.2)) <$>
      (if sender ∈ (∅ : Finset (Fin 2)) then Pure.pure (ComOTNetR.ack, sS) else _) = _
    simp) h

private theorem ExecPost.bind_deliverD {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slotC : ℕ} {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {k : ComOTNetR → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (h : ∀ out sS' sF', ((out, sS'), sF') ∈ (ProbOracleComp.runWith (idealPureOracle ∅)
        (simHandleDeliverD ∅ (cap κ) (otCap κ) κ sender otId slotC sS) sF).support →
      ExecPost cap otCap κ sS' sF' (k out) R) :
    ExecPost cap otCap κ sS sF (envOuter (.deliverD sender otId slotC) >>= k) R :=
  ExecPost.bind_outer_handler (by
    change (fun p : ComOTNetR × ComOTSimState => (Sum.inr (Sum.inl p.1), p.2)) <$>
      (if sender ∈ (∅ : Finset (Fin 2)) then Pure.pure (ComOTNetR.ack, sS) else _) = _
    simp) h

private theorem ExecPost.bind_recvFinish {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 : ℕ} {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {k : ComOTNetR → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (h : ∀ out sS' sF', ((out, sS'), sF') ∈ (ProbOracleComp.runWith (idealPureOracle ∅)
        (simHandleRecvFinish ∅ (cap κ) (otCap κ) κ sender otId slot0 slot1 sS) sF).support →
      ExecPost cap otCap κ sS' sF' (k out) R) :
    ExecPost cap otCap κ sS sF (envOuter (.recvFinish sender otId slot0 slot1) >>= k) R :=
  ExecPost.bind_outer_handler (by
    change (fun p : ComOTNetR × ComOTSimState => (Sum.inr (Sum.inl p.1), p.2)) <$>
      (if (1 - sender) ∈ (∅ : Finset (Fin 2)) then Pure.pure (ComOTNetR.ack, sS) else _) = _
    simp) h

private theorem ExecPost.bind_hcom {cap otCap : ℕ → ℕ} {κ : ℕ} {bq : HComAndBackdoor}
    {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {k : Option HComAndOutput → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (h : ∀ r sS' sF', ((r, sS'), sF') ∈ (ProbOracleComp.runWith (idealPureOracle ∅)
        (simHandleHComSub ∅ (cap κ) (.inr bq) sS) sF).support →
      ExecPost cap otCap κ sS' sF' (k (match r with | .inr o => o | _ => none)) R) :
    ExecPost cap otCap κ sS sF (envHCom bq >>= k) R := by
  unfold envHCom
  rw [bind_assoc]
  refine SupportHoare.bind
    (R := fun r (st : ComOTSimState × ComOTState) =>
      ∃ w, ((w, st.1), st.2) ∈ (ProbOracleComp.runWith (idealPureOracle ∅)
        (simHandleHComSub ∅ (cap κ) (.inr bq) sS) sF).support ∧
        r = Sum.inr (Sum.inr ⟨0, w⟩))
    (SupportHoare.query (M := IdealExec cap otCap κ) (q := Sum.inr (Sum.inr (.sub 0 (.inr bq))))
      fun st hEq y hy => by
        subst hEq
        erw [closeEval_execMachine_ideal_inr] at hy
        erw [idealNetOracle_fComOT cap otCap ∅, PMF.mem_support_map_iff] at hy
        rcases hy with ⟨z, hz, rfl⟩
        have hMap : (((comOTSim cap otCap κ ∅).handle (.inr (.sub 0 (.inr bq)))).run sS) =
            (fun p => (Sum.inr (Sum.inr ⟨0, p.1⟩), p.2)) <$>
              simHandleHComSub ∅ (cap κ) (.inr bq) sS := rfl
        erw [hMap, ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hz
        rcases hz with ⟨⟨⟨w, sS'⟩, sF'⟩, hw, rfl⟩
        exact ⟨w, hw, rfl⟩)
    fun r ⟨sS', sF'⟩ ⟨w, hw, hr⟩ y hy => by
      subst hr
      rw [pure_bind] at hy
      cases w with
      | inl u => exact h (.inl u) sS' sF' hw (sS', sF') rfl y hy
      | inr o => exact h (.inr o) sS' sF' hw (sS', sF') rfl y hy

private theorem ExecPost.bind_hcom_scratch_raw {cap otCap : ℕ → ℕ} {κ : ℕ}
    {q : HComAndBackdoor} {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {k : Option HComAndOutput → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (hRun : ProbOracleComp.runWith (idealPureOracle ∅)
        (simHandleHComSub ∅ (cap κ) (.inr q) sS) sF =
        let res := sS.simHCom.stepBackdoor q
        PMF.pure ((.inr res.1, { sS with simHCom := res.2 }), sF))
    (h : ExecPost cap otCap κ { sS with simHCom := (sS.simHCom.stepBackdoor q).2 } sF
      (k (sS.simHCom.stepBackdoor q).1) R) :
    ExecPost cap otCap κ sS sF (envHCom q >>= k) R :=
  ExecPost.bind_hcom fun _ _ _ hy => by
    rw [hRun, PMF.mem_support_pure_iff, Prod.mk.injEq, Prod.mk.injEq] at hy
    rcases hy with ⟨⟨rfl, rfl⟩, rfl⟩
    exact h

private theorem ExecPost.bind_deliverCommit_scratch {cap otCap : ℕ → ℕ} {κ : ℕ}
    {p : Fin 2} {id : ℕ} {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {k : Option HComAndOutput → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (hGe : ¬(id < cap κ))
    (hAb : (sS.simHCom.hcom.bank p).aborted = false)
    (hBit : ((sS.simHCom.hcom.bank p).bits id).isSome = true)
    (h : ∀ o, ExecPost cap otCap κ
      (sS.setBank p { sS.simHCom.hcom.bank p with
        comDelivered := Function.update (sS.simHCom.hcom.bank p).comDelivered id true })
      sF (k o) R) :
    ExecPost cap otCap κ sS sF (envHCom (.hcom ⟨p, .deliverCommit id⟩) >>= k) R :=
  ExecPost.bind_hcom_scratch_raw
    (by simp [simHandleHComSub, simSyncCommit, hGe, ProbOracleComp.runWith_pure])
    (by
      have hEq : ({ sS with
            simHCom := (sS.simHCom.stepBackdoor (.hcom ⟨p, .deliverCommit id⟩)).2 } :
          ComOTSimState) = sS.setBank p { sS.simHCom.hcom.bank p with
            comDelivered := Function.update (sS.simHCom.hcom.bank p).comDelivered id true } := by
        simp [ComOTSimState.setBank, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
          HComState.stepBackdoor, hAb, hBit]
      rw [hEq]; exact h _)

private theorem ExecPost.bind_deliverOpen_scratch {cap otCap : ℕ → ℕ} {κ : ℕ}
    {p : Fin 2} {ids : List ℕ} {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {k : Option HComAndOutput → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (hNU : ids.all (· < cap κ) = false)
    (hAb : (sS.simHCom.hcom.bank p).aborted = false)
    (hOp : ((sS.simHCom.hcom.bank p).opened ids).isSome = true)
    (h : ∀ o, ExecPost cap otCap κ
      (sS.setBank p { sS.simHCom.hcom.bank p with
        openDelivered := Function.update (sS.simHCom.hcom.bank p).openDelivered ids true })
      sF (k o) R) :
    ExecPost cap otCap κ sS sF (envHCom (.hcom ⟨p, .deliverOpen ids⟩) >>= k) R :=
  ExecPost.bind_hcom_scratch_raw
    (by simp [simHandleHComSub, simSyncOpen, hNU, ProbOracleComp.runWith_pure])
    (by
      have hEq : ({ sS with simHCom := (sS.simHCom.stepBackdoor (.hcom ⟨p, .deliverOpen ids⟩)).2 } :
          ComOTSimState) = sS.setBank p { sS.simHCom.hcom.bank p with
            openDelivered := Function.update (sS.simHCom.hcom.bank p).openDelivered ids true } := by
        simp [ComOTSimState.setBank, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
          HComState.stepBackdoor, hAb, hOp]
      rw [hEq]; exact h _)

private theorem ExecPost.bind_deliverAnd_scratch {cap otCap : ℕ → ℕ} {κ : ℕ}
    {p : Fin 2} {idD : ℕ} {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {k : Option HComAndOutput → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (hGe : ¬(idD < cap κ))
    (h : ∀ o, ExecPost cap otCap κ
      { sS with simHCom := (sS.simHCom.stepBackdoor (.deliverAnd p idD)).2 } sF (k o) R) :
    ExecPost cap otCap κ sS sF (envHCom (.deliverAnd p idD) >>= k) R :=
  ExecPost.bind_hcom_scratch_raw
    (by simp [simHandleHComSub, simSyncAnd, hGe, ProbOracleComp.runWith_pure])
    (h _)

private theorem ExecPost.bind_readOpen_scratch {cap otCap : ℕ → ℕ} {κ : ℕ}
    {p : Fin 2} {ids : List ℕ} (v : Bool) {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {k : Bool → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (hNU : ids.all (· < cap κ) = false)
    (hOp : (sS.simHCom.hcom.bank p).opened ids = some v)
    (h : ExecPost cap otCap κ sS sF (k v) R) :
    ExecPost cap otCap κ sS sF (envReadOpen p ids >>= k) R := by
  unfold envReadOpen
  rw [bind_assoc]
  refine ExecPost.bind_hcom_scratch_raw
    (by simp [simHandleHComSub, simSyncOpen, hNU, ProbOracleComp.runWith_pure]) ?_
  have hS : ({ sS with simHCom := (sS.simHCom.stepBackdoor (.hcom ⟨p, .queryOpen ids⟩)).2 } :
      ComOTSimState) = sS := by
    simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
  have hO : (sS.simHCom.stepBackdoor (.hcom ⟨p, .queryOpen ids⟩)).1 = some (.openedLin ids v) := by
    simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor, hOp,
      HComOutput.toAnd]
  rw [hS, hO, pure_bind]
  exact h

private theorem ExecPost.bind_fotDeliver {cap otCap : ℕ → ℕ} {κ : ℕ}
    {sender : Fin 2} {sid : ComOTSid} {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {k : Unit → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (hSM : ((sS.simFOT sender sid).getD {}).senderMsgs.isSome = true)
    (hRC : ((sS.simFOT sender sid).getD {}).receiverChoice.isSome = true)
    (hAb : ((sS.simFOT sender sid).getD {}).aborted = false)
    (h : ExecPost cap otCap κ
      (sS.setFOT sender sid { (sS.simFOT sender sid).getD {} with delivered := true })
      sF (k ()) R) :
    ExecPost cap otCap κ sS sF (envFotDeliver sender sid >>= k) R := by
  unfold envFotDeliver
  fin_cases sender
  · dsimp only at hSM hRC hAb
    simp only [Fin.zero_eta] at hSM hRC hAb
    simp only [Fin.zero_eta, ↓reduceIte, bind_assoc]
    refine SupportHoare.bind
      (R := fun _ st =>
        st = (sS.setFOT 0 sid { (sS.simFOT 0 sid).getD {} with delivered := true }, sF))
      (SupportHoare.query (M := IdealExec cap otCap κ)
        (q := Sum.inr (Sum.inr (.sub 1 (.inr (.sub sid (.inr .deliver))))))
        fun st hEq y hy => by
          subst hEq
          erw [closeEval_execMachine_ideal_inr] at hy
          erw [idealNetOracle_fComOT cap otCap ∅, PMF.mem_support_map_iff] at hy
          rcases hy with ⟨z, hz, rfl⟩
          have hMap : (((comOTSim cap otCap κ ∅).handle
              (.inr (.sub 1 (.inr (.sub sid (.inr .deliver)))))).run sS) =
              (fun p => (.inr (.inr ⟨1, p.1⟩), p.2)) <$>
                simHandleFotSub ∅ (otCap κ) κ 0 (.inr (.sub sid (.inr .deliver))) sS := rfl
          erw [hMap, ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hz
          rcases hz with ⟨w, hw, rfl⟩
          simp only [simHandleFotSub, Finset.notMem_empty, decide_false, Bool.and_false,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, hSM, hRC, hAb,
            Bool.not_false, Bool.and_self] at hw
          erw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hw
          rcases hw with rfl
          dsimp only [Prod.map, id]
          rw [hAb]
          rfl)
      fun _ st hst y hy => h st hst y hy
  · dsimp only at hSM hRC hAb
    simp only [Fin.mk_one] at hSM hRC hAb
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.mk_one, h10, ↓reduceIte, bind_assoc]
    refine SupportHoare.bind
      (R := fun _ st =>
        st = (sS.setFOT 1 sid { (sS.simFOT 1 sid).getD {} with delivered := true }, sF))
      (SupportHoare.query (M := IdealExec cap otCap κ)
        (q := Sum.inr (Sum.inr (.sub 2 (.inr (.sub sid (.inr .deliver))))))
        fun st hEq y hy => by
          subst hEq
          erw [closeEval_execMachine_ideal_inr] at hy
          erw [idealNetOracle_fComOT cap otCap ∅, PMF.mem_support_map_iff] at hy
          rcases hy with ⟨z, hz, rfl⟩
          have hMap : (((comOTSim cap otCap κ ∅).handle
              (.inr (.sub 2 (.inr (.sub sid (.inr .deliver)))))).run sS) =
              (fun p => (.inr (.inr ⟨2, p.1⟩), p.2)) <$>
                simHandleFotSub ∅ (otCap κ) κ 1 (.inr (.sub sid (.inr .deliver))) sS := rfl
          erw [hMap, ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hz
          rcases hz with ⟨w, hw, rfl⟩
          simp only [simHandleFotSub, Finset.notMem_empty, decide_false, Bool.and_false,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, hSM, hRC, hAb,
            Bool.not_false, Bool.and_self] at hw
          erw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hw
          rcases hw with rfl
          dsimp only [Prod.map, id]
          rw [hAb]
          rfl)
      fun _ st hst y hy => h st hst y hy

private theorem ExecPost.bind_deliverCommit_user {cap otCap : ℕ → ℕ} {κ : ℕ}
    {p : Fin 2} {id : ℕ} {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {k : Option HComAndOutput → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (hid : id < cap κ)
    (hBitF : ((sF.hcomAnd.hcom.bank p).bits id).isSome = true)
    (hBitS : (sS.simHCom.hcom.bank p).bits id = none)
    (hAbS : (sS.simHCom.hcom.bank p).aborted = false)
    (hAbF : (sF.hcomAnd.hcom.bank p).aborted = false)
    (h : ∀ o,
      let sS1 := sS.commitSlot p id false
      let bk := sS1.simHCom.hcom.bank p
      let sS2 := sS1.setBank p { bk with comDelivered := Function.update bk.comDelivered id true }
      let fb := sF.hcomAnd.hcom.bank p
      let fb' : HComState := { fb with comDelivered := Function.update fb.comDelivered id true }
      let sF2 : ComOTState :=
        { sF with
          hcomAnd :=
            { sF.hcomAnd with hcom := { bank := Function.update sF.hcomAnd.hcom.bank p fb' } } }
      ExecPost cap otCap κ sS2 sF2 (k o) R) :
    ExecPost cap otCap κ sS sF (envHCom (.hcom ⟨p, .deliverCommit id⟩) >>= k) R :=
  ExecPost.bind_hcom fun r sS' sF' hy => by
    have hSync : ProbOracleComp.runWith (idealPureOracle ∅)
        (simSyncCommit ∅ (cap κ) p id sS) sF = PMF.pure (sS.commitSlot p id false, sF) := by
      simp only [simSyncCommit, Finset.notMem_empty, hid, decide_true, Bool.not_true,
        hBitS, Option.isSome_none, Bool.or_false]
      erw [ProbOracleComp.runWith_bind]
      erw [ProbOracleComp.runWith_query]
      simp [idealPureOracle, routedPure_inr, ComOTState.stepBackdoor, HComAndState.stepBackdoor,
        HCom2State.stepBackdoor, HComState.stepBackdoor, hBitF, HComOutput.toAnd,
        ProbOracleComp.runWith_pure]
    simp only [simHandleHComSub, ProbOracleComp.runWith_bind, hSync, PMF.pure_bind, hid,
      ↓reduceIte] at hy
    erw [ProbOracleComp.runWith_query] at hy
    simp only [idealPureOracle, routedPure_inr, ComOTState.stepBackdoor, HComAndState.stepBackdoor,
      HCom2State.stepBackdoor, HComState.stepBackdoor, hBitF, hAbF, Bool.not_false,
      Bool.true_and, ↓reduceIte, PMF.pure_bind, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
    rcases hy with ⟨⟨rfl, rfl⟩, rfl⟩
    simp only [ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_self, hAbS,
      Bool.not_false, Option.isSome_some, Bool.and_self, ↓reduceIte]
    simpa [ComOTSimState.commitSlot, ComOTSimState.setBank, hAbS, hAbF] using h _

private theorem ExecPost.bind_deliverCommit_user_synced {cap otCap : ℕ → ℕ} {κ : ℕ}
    {p : Fin 2} {id : ℕ} {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {k : Option HComAndOutput → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (hid : id < cap κ)
    (hBitS : ((sS.simHCom.hcom.bank p).bits id).isSome = true)
    (hBitF : ((sF.hcomAnd.hcom.bank p).bits id).isSome = true)
    (hAbS : (sS.simHCom.hcom.bank p).aborted = false)
    (hAbF : (sF.hcomAnd.hcom.bank p).aborted = false)
    (h : ∀ o,
      let bk := sS.simHCom.hcom.bank p
      let sS2 := sS.setBank p { bk with comDelivered := Function.update bk.comDelivered id true }
      let fb := sF.hcomAnd.hcom.bank p
      let fb' : HComState := { fb with comDelivered := Function.update fb.comDelivered id true }
      let sF2 : ComOTState :=
        { sF with
          hcomAnd :=
            { sF.hcomAnd with hcom := { bank := Function.update sF.hcomAnd.hcom.bank p fb' } } }
      ExecPost cap otCap κ sS2 sF2 (k o) R) :
    ExecPost cap otCap κ sS sF (envHCom (.hcom ⟨p, .deliverCommit id⟩) >>= k) R :=
  ExecPost.bind_hcom fun r sS' sF' hy => by
    have hSync : ProbOracleComp.runWith (idealPureOracle ∅)
        (simSyncCommit ∅ (cap κ) p id sS) sF = PMF.pure (sS, sF) := by
      simp [simSyncCommit, hBitS, ProbOracleComp.runWith_pure]
    simp only [simHandleHComSub, ProbOracleComp.runWith_bind, hSync, PMF.pure_bind, hid,
      ↓reduceIte] at hy
    erw [ProbOracleComp.runWith_query] at hy
    simp only [idealPureOracle, routedPure_inr, ComOTState.stepBackdoor, HComAndState.stepBackdoor,
      HCom2State.stepBackdoor, HComState.stepBackdoor, hBitF, hAbF, Bool.not_false,
      Bool.true_and, ↓reduceIte, PMF.pure_bind, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
    rcases hy with ⟨⟨rfl, rfl⟩, rfl⟩
    simp only [hAbS, hBitS, Bool.not_false, Bool.and_self, ↓reduceIte]
    simpa [ComOTSimState.setBank, hAbS, hAbF] using h _

private theorem ExecPost.bind_deliverOpen_user {cap otCap : ℕ → ℕ} {κ : ℕ}
    {p : Fin 2} {ids : List ℕ} {v : Bool} {sS : ComOTSimState} {sF : ComOTState} {β : Type}
    {k : Option HComAndOutput → ProbOracleComp ComOTExecSpec β}
    {R : β → ComOTSimState × ComOTState → Prop}
    (hAll : ids.all (· < cap κ) = true)
    (hAbF : (sF.hcomAnd.hcom.bank p).aborted = false)
    (hOpF : (sF.hcomAnd.hcom.bank p).opened ids = some v)
    (h : ∀ sS' o,
      let fb := sF.hcomAnd.hcom.bank p
      let fb' : HComState :=
        { fb with openDelivered := Function.update fb.openDelivered ids true }
      let sF2 : ComOTState :=
        { sF with
          hcomAnd :=
            { sF.hcomAnd with hcom := { bank := Function.update sF.hcomAnd.hcom.bank p fb' } } }
      ExecPost cap otCap κ sS' sF2 (k o) R) :
    ExecPost cap otCap κ sS sF (envHCom (.hcom ⟨p, .deliverOpen ids⟩) >>= k) R :=
  ExecPost.bind_hcom fun r sS' sF' hy => by
    have hSync : ∃ s1, ProbOracleComp.runWith (idealPureOracle ∅)
        (simSyncOpen ∅ (cap κ) p ids sS) sF = PMF.pure (s1, sF) := by
      by_cases hOpS : ((sS.simHCom.hcom.bank p).opened ids).isSome = true
      · exact ⟨sS, by simp [simSyncOpen, hOpS, ProbOracleComp.runWith_pure]⟩
      · have hOpSF := Bool.eq_false_iff.mpr hOpS
        refine ⟨sS.openSlot p ids v, ?_⟩
        simp only [simSyncOpen, Finset.notMem_empty, hAll, hOpSF, Bool.not_true,
          Bool.or_false]
        erw [ProbOracleComp.runWith_bind]
        erw [ProbOracleComp.runWith_query]
        simp [idealPureOracle, routedPure_inr, ComOTState.stepBackdoor, HComAndState.stepBackdoor,
          HCom2State.stepBackdoor, HComState.stepBackdoor, hOpF, HComOutput.toAnd,
          ProbOracleComp.runWith_pure]
    obtain ⟨s1, hRun1⟩ := hSync
    simp only [simHandleHComSub, ProbOracleComp.runWith_bind, hRun1, PMF.pure_bind, hAll,
      ↓reduceIte] at hy
    erw [ProbOracleComp.runWith_query] at hy
    simp only [idealPureOracle, routedPure_inr, ComOTState.stepBackdoor, HComAndState.stepBackdoor,
      HCom2State.stepBackdoor, HComState.stepBackdoor, hAbF, hOpF, Bool.not_false,
      Option.isSome_some, Bool.and_self, ↓reduceIte, PMF.pure_bind, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
    rcases hy with ⟨⟨rfl, rfl⟩, rfl⟩
    simpa [hAbF] using h _ _

/-! ### Reusable `C = ∅` ideal and simulator state invariants -/

private structure HonestIdeal (cap otCap : ℕ → ℕ) (κ : ℕ) (sender : Fin 2)
    (otId slot0 slot1 slotC slotOut : ℕ) (b0 b1 c : Bool) (sF : ComOTState) : Prop where
  otCapEq : sF.otCap = otCap κ
  fCapS : (sF.hcomAnd.hcom.bank sender).cap = cap κ
  fCapR : (sF.hcomAnd.hcom.bank (1 - sender)).cap = cap κ
  fNotAbS : (sF.hcomAnd.hcom.bank sender).aborted = false
  fNotAbR : (sF.hcomAnd.hcom.bank (1 - sender)).aborted = false
  bit0 : (sF.hcomAnd.hcom.bank sender).bits slot0 = some b0
  bit1 : (sF.hcomAnd.hcom.bank sender).bits slot1 = some b1
  bitC : (sF.hcomAnd.hcom.bank (1 - sender)).bits slotC = some c
  bitOutNone : (sF.hcomAnd.hcom.bank (1 - sender)).bits slotOut = none
  sSub : (sF.otSlots sender otId).senderSub = some ⟨slot0, slot1, slotOut⟩
  rSub : (sF.otSlots sender otId).recvSub = some ⟨slotC, slotOut⟩
  rAbF : (sF.otSlots sender otId).recvAborted = false
  rDelF : (sF.otSlots sender otId).recvDelivered = false
  sAbF : (sF.otSlots sender otId).senderAborted = false
  sDelF : (sF.otSlots sender otId).senderDelivered = false

private structure HonestSim (cap otCap : ℕ → ℕ) (κ : ℕ) (sender : Fin 2)
    (otId slot0 slot1 slotC slotOut : ℕ) (sS : ComOTSimState) : Prop where
  sNotAbS : (sS.simHCom.hcom.bank sender).aborted = false
  sNotAbR : (sS.simHCom.hcom.bank (1 - sender)).aborted = false
  cd0 : (sS.simHCom.hcom.bank sender).comDelivered slot0 = true
  cd1 : (sS.simHCom.hcom.bank sender).comDelivered slot1 = true
  cdC : (sS.simHCom.hcom.bank (1 - sender)).comDelivered slotC = true
  simOutNone : (sS.simHCom.hcom.bank (1 - sender)).bits slotOut = none
  annS : sS.simSenderAnn sender otId = some ⟨slot0, slot1, slotOut⟩
  annR : sS.simRecvAnn sender otId = some ⟨slotC, slotOut⟩
  andIdle : ∀ id, cap κ ≤ id → sS.simHCom.andSlots (1 - sender) id = .idle

private theorem HonestSim.notAb {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sS : ComOTSimState}
    (hS : HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut sS) (p : Fin 2) :
    (sS.simHCom.hcom.bank p).aborted = false := by
  by_cases hp : p = sender
  · subst hp; exact hS.sNotAbS
  · have : p = 1 - sender := by fin_cases sender <;> fin_cases p <;> simp_all
    subst this; exact hS.sNotAbR

private theorem HonestSim.congr {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {s1 s2 : ComOTSimState}
    (hS : HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut s1)
    (hH : s2.simHCom = s1.simHCom)
    (hAS : s2.simSenderAnn sender otId = s1.simSenderAnn sender otId)
    (hAR : s2.simRecvAnn sender otId = s1.simRecvAnn sender otId) :
    HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut s2 :=
  ⟨by rw [hH]; exact hS.sNotAbS, by rw [hH]; exact hS.sNotAbR,
   by rw [hH]; exact hS.cd0, by rw [hH]; exact hS.cd1, by rw [hH]; exact hS.cdC,
   by rw [hH]; exact hS.simOutNone, by rw [hAS]; exact hS.annS,
   by rw [hAR]; exact hS.annR, by rw [hH]; exact hS.andIdle⟩

private theorem HonestSim.of_setSender {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sS : ComOTSimState}
    (hS : HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut sS)
    {s' : Fin 2} {id' : ℕ} {ph : SimSenderPhase} :
    HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut (sS.setSender s' id' ph) :=
  hS.congr rfl rfl rfl

private theorem HonestSim.of_setRecv {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sS : ComOTSimState}
    (hS : HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut sS)
    {s' : Fin 2} {id' : ℕ} {ph : SimRecvPhase} :
    HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut (sS.setRecv s' id' ph) :=
  hS.congr rfl rfl rfl

private theorem HonestSim.of_setFOT {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sS : ComOTSimState}
    (hS : HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut sS)
    {s' : Fin 2} {sid : ComOTSid} {st : OTState Bool} :
    HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut (sS.setFOT s' sid st) :=
  hS.congr rfl rfl rfl

private theorem HonestSim.of_setCoinR {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sS : ComOTSimState}
    (hS : HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut sS)
    {s' : Fin 2} {id' idx : ℕ} {b : Bool} :
    HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut (sS.setCoinR s' id' idx b) :=
  hS.congr rfl rfl rfl

private theorem HonestSim.of_setBank {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sS : ComOTSimState}
    (hS : HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut sS)
    {p : Fin 2} {bk : HComState}
    (hAb : bk.aborted = false)
    (hCD0 : p = sender → bk.comDelivered slot0 = true)
    (hCD1 : p = sender → bk.comDelivered slot1 = true)
    (hCDC : p = 1 - sender → bk.comDelivered slotC = true)
    (hOut : p = 1 - sender → bk.bits slotOut = none) :
    HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut (sS.setBank p bk) := by
  refine { hS with
    sNotAbS := by
      by_cases hp : p = sender
      · subst hp; simp [ComOTSimState.setBank, hAb]
      · simp [ComOTSimState.setBank, Function.update_of_ne (Ne.symm hp), hS.sNotAbS]
    sNotAbR := by
      by_cases hp : p = 1 - sender
      · subst hp; simp [ComOTSimState.setBank, hAb]
      · simp [ComOTSimState.setBank, Function.update_of_ne (Ne.symm hp), hS.sNotAbR]
    cd0 := by
      by_cases hp : p = sender
      · subst hp; simp [ComOTSimState.setBank, hCD0]
      · simp [ComOTSimState.setBank, Function.update_of_ne (Ne.symm hp), hS.cd0]
    cd1 := by
      by_cases hp : p = sender
      · subst hp; simp [ComOTSimState.setBank, hCD1]
      · simp [ComOTSimState.setBank, Function.update_of_ne (Ne.symm hp), hS.cd1]
    cdC := by
      by_cases hp : p = 1 - sender
      · subst hp; simp [ComOTSimState.setBank, hCDC]
      · simp [ComOTSimState.setBank, Function.update_of_ne (Ne.symm hp), hS.cdC]
    simOutNone := by
      by_cases hp : p = 1 - sender
      · subst hp; simp [ComOTSimState.setBank, hOut]
      · simp [ComOTSimState.setBank, Function.update_of_ne (Ne.symm hp), hS.simOutNone] }

private theorem HonestSim.of_commitScratch {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sS : ComOTSimState}
    (hS : HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut sS)
    (p : Fin 2) (id : ℕ) (hNe : id ≠ slotOut) (v : Bool) :
    HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut (sS.commitSlot p id v) :=
  hS.of_setBank (hS.notAb p)
    (fun hp => by subst hp; exact hS.cd0) (fun hp => by subst hp; exact hS.cd1)
    (fun hp => by subst hp; exact hS.cdC)
    (fun hp => by subst hp; simp [Function.update_of_ne hNe.symm, hS.simOutNone])

private theorem HonestSim.of_openSlot {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sS : ComOTSimState}
    (hS : HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut sS)
    (p : Fin 2) (ids : List ℕ) (v : Bool) :
    HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut (sS.openSlot p ids v) :=
  hS.of_setBank (hS.notAb p)
    (fun hp => by subst hp; exact hS.cd0) (fun hp => by subst hp; exact hS.cd1)
    (fun hp => by subst hp; exact hS.cdC) (fun hp => by subst hp; exact hS.simOutNone)

private theorem HonestSim.of_deliverCommit {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sS : ComOTSimState}
    (hS : HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut sS)
    (p : Fin 2) (id : ℕ) :
    HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut
      (sS.setBank p { sS.simHCom.hcom.bank p with
        comDelivered := Function.update (sS.simHCom.hcom.bank p).comDelivered id true }) :=
  hS.of_setBank (hS.notAb p)
    (fun hp => by subst hp; by_cases hEq : slot0 = id <;> simp [hEq, hS.cd0])
    (fun hp => by subst hp; by_cases hEq : slot1 = id <;> simp [hEq, hS.cd1])
    (fun hp => by subst hp; by_cases hEq : slotC = id <;> simp [hEq, hS.cdC])
    (fun hp => by subst hp; exact hS.simOutNone)

private theorem HonestSim.of_deliverOpen {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sS : ComOTSimState}
    (hS : HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut sS)
    (p : Fin 2) (ids : List ℕ) :
    HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut
      (sS.setBank p { sS.simHCom.hcom.bank p with
        openDelivered := Function.update (sS.simHCom.hcom.bank p).openDelivered ids true }) :=
  hS.of_setBank (hS.notAb p)
    (fun hp => by subst hp; exact hS.cd0) (fun hp => by subst hp; exact hS.cd1)
    (fun hp => by subst hp; exact hS.cdC) (fun hp => by subst hp; exact hS.simOutNone)

/-! ### Phase 0: Honest setup (`envSetup`) -/

private theorem honest_setup {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {b0 b1 c : Bool}
    (hot : otId < otCap κ) (h0 : slot0 < cap κ) (h1 : slot1 < cap κ)
    (hC : slotC < cap κ) (hOut : slotOut < cap κ)
    (h01 : slot0 ≠ slot1) (hCO : slotC ≠ slotOut) :
    SupportHoare (IdealExec cap otCap κ)
      (fun st => st = (comOTSimInit (cap κ) (otCap κ) κ, ComOTState.init (cap κ) (otCap κ)))
      (envSetup sender otId slot0 slot1 slotC slotOut b0 b1 c)
      (fun _ st =>
        HonestIdeal cap otCap κ sender otId slot0 slot1 slotC slotOut b0 b1 c st.2 ∧
        (st.1.simHCom.hcom.bank sender).aborted = false ∧
        (st.1.simHCom.hcom.bank (1 - sender)).aborted = false ∧
        (st.1.simHCom.hcom.bank sender).comDelivered slot0 = true ∧
        (st.1.simHCom.hcom.bank sender).comDelivered slot1 = true ∧
        (st.1.simHCom.hcom.bank (1 - sender)).comDelivered slotC = true ∧
        (st.1.simHCom.hcom.bank (1 - sender)).bits slotOut = none ∧
        st.1.simSenderAnn sender otId = none ∧ st.1.simRecvAnn sender otId = none ∧
        st.1.simSender sender otId = .idle ∧ st.1.simRecv sender otId = .idle ∧
        (∀ id, cap κ ≤ id → st.1.simHCom.andSlots (1 - sender) id = .idle) ∧
        (∀ sid, st.1.simFOT sender sid = none)) := by
  refine SupportHoare.of_execPost fun sS sF hEq => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  have hNeP : sender ≠ 1 - sender := by omega
  have hS3 : let sF3 :=
      ((((ComOTState.init (cap κ) (otCap κ)).stepInput sender
          (.commit slot0 b0)).2.stepInput sender
          (.commit slot1 b1)).2.stepInput (1 - sender)
          (.commit slotC c)).2
      ((sF3.hcomAnd.hcom.bank sender).bits slot0).isSome = true ∧
      ((sF3.hcomAnd.hcom.bank sender).bits slot1).isSome = true ∧
      ((sF3.hcomAnd.hcom.bank (1 - sender)).bits slotC).isSome = true ∧
      (sF3.hcomAnd.hcom.bank sender).aborted = false ∧
      (sF3.hcomAnd.hcom.bank (1 - sender)).aborted = false := by
    simp [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepSender, ComOTState.init, HComAndState.init,
      HCom2State.init, h0, h1, hC, Function.update_of_ne h01, Function.update_of_ne h01.symm,
      Function.update_of_ne hNeP, Function.update_of_ne hNeP.symm]
  unfold envSetup
  refine ExecPost.bind_party ?_
  refine ExecPost.bind_party ?_
  refine ExecPost.bind_party ?_
  refine ExecPost.bind_deliverCommit_user h0 hS3.1
    (by simp [HComAndState.init, HCom2State.init])
    (by simp [HComAndState.init, HCom2State.init]) hS3.2.2.2.1 fun _ => ?_
  refine ExecPost.bind_deliverCommit_user h1
    (by simp only [Function.update_self]; exact hS3.2.1)
    (by simp only [ComOTSimState.commitSlot, ComOTSimState.setBank, HComAndState.init,
      HCom2State.init, Function.update_self]; update_simp)
    (by simp [ComOTSimState.commitSlot, ComOTSimState.setBank, HComAndState.init, HCom2State.init])
    (by simp only [Function.update_self]; exact hS3.2.2.2.1) fun _ => ?_
  refine ExecPost.bind_deliverCommit_user hC
    (by dsimp only; update_simp using hS3.2.2.1)
    (by simp only [ComOTSimState.commitSlot, ComOTSimState.setBank, HComAndState.init,
      HCom2State.init]; update_simp)
    (by simp only [ComOTSimState.commitSlot, ComOTSimState.setBank, HComAndState.init,
      HCom2State.init]; update_simp)
    (by dsimp only; update_simp using hS3.2.2.2.2) fun _ => ?_
  refine ExecPost.bind_party ?_
  refine ExecPost.bind_party ?_
  refine ExecPost.ret ?_
  have hStepF : ∀ (s1 : ComOTState),
      s1.otCap = otCap κ → (s1.hcomAnd.hcom.bank sender).cap = cap κ →
      (s1.hcomAnd.hcom.bank (1 - sender)).cap = cap κ →
      (s1.hcomAnd.hcom.bank sender).aborted = false →
      (s1.hcomAnd.hcom.bank (1 - sender)).aborted = false →
      (s1.hcomAnd.hcom.bank sender).bits slot0 = some b0 →
      (s1.hcomAnd.hcom.bank sender).bits slot1 = some b1 →
      (s1.hcomAnd.hcom.bank (1 - sender)).bits slotC = some c →
      (s1.hcomAnd.hcom.bank (1 - sender)).bits slotOut = none →
      s1.otSlots = (fun _ _ => {}) →
      HonestIdeal cap otCap κ sender otId slot0 slot1 slotC slotOut b0 b1 c
        (((s1.stepInput sender (.comOTSend otId slot0 slot1 slotOut)).2.stepInput
          (1 - sender) (.comOTRecv otId slotC slotOut)).2) := by
    intro s1 hOC hCS hCR hAS hAR hb0 hb1 hbC hbO hOT
    have h1s : (s1.stepInput sender (.comOTSend otId slot0 slot1 slotOut)).2 =
        s1.setOT sender otId { senderSub := some ⟨slot0, slot1, slotOut⟩ } := by
      simp [ComOTState.stepInput, hOC, hCS, hot, h0, h1, hOut, hOT, hb0, hb1]
    rw [h1s]
    have h2s : ((s1.setOT sender otId { senderSub := some ⟨slot0, slot1, slotOut⟩ }).stepInput
        (1 - sender) (.comOTRecv otId slotC slotOut)).2 =
        s1.setOT sender otId
          { senderSub := some ⟨slot0, slot1, slotOut⟩, recvSub := some ⟨slotC, slotOut⟩ } := by
      simp [ComOTState.stepInput, ComOTState.setOT, hOC, hCR, hot, hC, hOut, hbC]
    rw [h2s]
    exact ⟨hOC, hCS, hCR, hAS, hAR, hb0, hb1, hbC, hbO, by simp [ComOTState.setOT],
      by simp [ComOTState.setOT], by simp [ComOTState.setOT], by simp [ComOTState.setOT],
      by simp [ComOTState.setOT], by simp [ComOTState.setOT]⟩
  refine ⟨hStepF _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl,
    fun _ _ => rfl, fun _ => rfl⟩ <;>
    simp [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepSender, ComOTState.init, HComAndState.init,
      HCom2State.init, ComOTSimState.commitSlot, ComOTSimState.setBank,
      h0, h1, hC, Function.update_of_ne h01, Function.update_of_ne h01.symm,
      Function.update_of_ne hCO.symm, Function.update_of_ne hNeP, Function.update_of_ne hNeP.symm]

/-! ### Phase 1: Candidate ROT generation (`envRotChoose`) -/

private theorem rotSid_ne {κ otId idx' idx : ℕ} (hne : idx' ≠ idx) :
    (⟨otId, (decodeRot κ idx').block, (decodeRot κ idx').idx, (decodeRot κ idx').side⟩ : ComOTSid) ≠
      ⟨otId, (decodeRot κ idx).block, (decodeRot κ idx).idx, (decodeRot κ idx).side⟩ := fun h => by
  have h1 := congrArg (fun s : ComOTSid => rotIdx κ s.block s.idx s.side) h
  dsimp only at h1
  rw [rotIdx_decodeRot κ idx', rotIdx_decodeRot κ idx] at h1
  exact hne h1

private theorem honest_rotChoose_loop {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {b0 b1 c : Bool} {sF0 : ComOTState}
    (hot : otId < otCap κ) (hOut : slotOut < cap κ)
    (hId : HonestIdeal cap otCap κ sender otId slot0 slot1 slotC slotOut b0 b1 c sF0) :
    let dS : SimSenderData := { slot0, slot1, slotOut }
    let dR : SimRecvData := { slotC, slotOut }
    let RotDone (sS : ComOTSimState) (idx' : ℕ) : Prop :=
      let rc := decodeRot κ idx'
      (sS.simHCom.hcom.bank sender).comDelivered
        (a0Slot (cap κ) κ otId rc.block rc.idx rc.side) = true ∧
      (sS.simHCom.hcom.bank sender).comDelivered
        (a1Slot (cap κ) κ otId rc.block rc.idx rc.side) = true ∧
      (sS.simHCom.hcom.bank (1 - sender)).comDelivered
        (bSlot (cap κ) κ otId rc.block rc.idx rc.side) = true ∧
      ((sS.simFOT sender ⟨otId, rc.block, rc.idx, rc.side⟩).getD {}).delivered = true ∧
      ((sS.simFOT sender ⟨otId, rc.block, rc.idx, rc.side⟩).getD {}).aborted = false ∧
      ((sS.simFOT sender ⟨otId, rc.block, rc.idx, rc.side⟩).getD {}).senderMsgs.isSome = true ∧
      ((sS.simFOT sender ⟨otId, rc.block, rc.idx, rc.side⟩).getD {}).receiverChoice.isSome = true
    let Inv (n : ℕ) (_ : Unit) (st : ComOTSimState × ComOTState) : Prop :=
      st.2 = sF0 ∧
      (st.1.simHCom.hcom.bank sender).aborted = false ∧
      (st.1.simHCom.hcom.bank (1 - sender)).aborted = false ∧
      (st.1.simHCom.hcom.bank sender).comDelivered slot0 = true ∧
      (st.1.simHCom.hcom.bank sender).comDelivered slot1 = true ∧
      (st.1.simHCom.hcom.bank (1 - sender)).comDelivered slotC = true ∧
      (st.1.simHCom.hcom.bank (1 - sender)).bits slotOut = none ∧
      (∀ id, cap κ ≤ id → st.1.simHCom.andSlots (1 - sender) id = .idle) ∧
      (if n = 0 then
        st.1.simSenderAnn sender otId = none ∧ st.1.simRecvAnn sender otId = none ∧
        st.1.simSender sender otId = .idle ∧ st.1.simRecv sender otId = .idle
       else
        st.1.simSenderAnn sender otId = some ⟨slot0, slot1, slotOut⟩ ∧
        st.1.simRecvAnn sender otId = some ⟨slotC, slotOut⟩ ∧
        st.1.simSender sender otId =
          (if n < numRots κ then .rotSend dS n else .waitRecvRot dS 0) ∧
        st.1.simRecv sender otId =
          (if n < numRots κ then .rotChoose dR n else .rotRecv dR 0)) ∧
      (∀ idx' < n, RotDone st.1 idx') ∧
      (∀ idx', idx' < numRots κ → n ≤ idx' →
        let rc := decodeRot κ idx'
        ((st.1.simFOT sender ⟨otId, rc.block, rc.idx, rc.side⟩).getD {}).aborted = false)
    SupportHoare (IdealExec cap otCap κ) (Inv 0 ()) (envRotChoose (cap κ) κ sender otId)
      (Inv (numRots κ)) := by
  intro dS dR RotDone Inv
  unfold envRotChoose
  refine SupportHoare.envLoop Inv fun idx hidx _ => SupportHoare.of_execPost fun sS sF h => ?_
  rcases h with ⟨hF, hAbS, hAbR, hCD0, hCD1, hCDC, hOutN, hAndI, hPh, hPrev, hFut⟩
  dsimp only at hF hAbS hAbR hCD0 hCD1 hCDC hOutN hAndI hPh hPrev hFut
  subst hF
  let rc := decodeRot κ idx
  let j := rc.block; let k := rc.idx; let side := rc.side
  let sid : ComOTSid := ⟨otId, j, k, side⟩
  have ha0Ge : ¬(a0Slot (cap κ) κ otId j k side < cap κ) := by unfold a0Slot otBase; omega
  have ha1Ge : ¬(a1Slot (cap κ) κ otId j k side < cap κ) := by unfold a1Slot otBase; omega
  have hbGe : ¬(bSlot (cap κ) κ otId j k side < cap κ) := by unfold bSlot otBase; omega
  have hNeA : a0Slot (cap κ) κ otId j k side ≠ a1Slot (cap κ) κ otId j k side := by
    unfold a0Slot a1Slot; omega
  have hNeP : sender ≠ 1 - sender := by omega
  have hSync : ∃ s1, ProbOracleComp.runWith (idealPureOracle ∅)
      (simSyncOT ∅ (otCap κ) sender otId sS) sF = PMF.pure (s1, sF) ∧
      HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut s1 ∧
      s1.simSender sender otId = .rotSend dS idx ∧ s1.simRecv sender otId = .rotChoose dR idx ∧
      s1.simHCom = sS.simHCom ∧ s1.simFOT = sS.simFOT := by
    by_cases h0 : idx = 0
    · subst h0
      simp only [↓reduceIte] at hPh
      rcases hPh with ⟨hAS, hAR, hPS, hPR⟩
      let fS := Function.update sS.simSenderAnn sender
        (Function.update (sS.simSenderAnn sender) otId (some ⟨slot0, slot1, slotOut⟩))
      let sA : ComOTSimState := { sS with simSenderAnn := fS }
      let sB : ComOTSimState := sA.setSender sender otId (.rotSend dS 0)
      let fR := Function.update sB.simRecvAnn sender
        (Function.update (sB.simRecvAnn sender) otId (some ⟨slotC, slotOut⟩))
      let sC : ComOTSimState := { sB with simRecvAnn := fR }
      let sD : ComOTSimState := sC.setRecv sender otId (.rotChoose dR 0)
      have hRun : ProbOracleComp.runWith (idealPureOracle ∅)
          (simSyncOT ∅ (otCap κ) sender otId sS) sF = PMF.pure (sD, sF) := by
        simp only [simSyncOT, Finset.notMem_empty, not_false_eq_true, hAS, hAR, Option.isNone_none,
          Bool.and_self, hot, decide_true, Bool.not_true, Bool.false_or, ↓reduceIte]
        erw [ProbOracleComp.runWith_bind]
        erw [ProbOracleComp.runWith_query]
        simp [idealPureOracle, routedPure_inr, ComOTState.stepBackdoor,
          ComOTSlotState.status, hId.sSub, hId.rSub, hPS, hPR, ProbOracleComp.runWith_pure,
          ComOTSimState.setSender, ComOTSimState.setRecv, sD, sC, sB, sA, fS, fR, dS, dR]
      refine ⟨sD, hRun, ⟨hAbS, hAbR, hCD0, hCD1, hCDC, hOutN,
        by simp [sD, sC, sB, sA, fS, ComOTSimState.setSender, ComOTSimState.setRecv],
        by simp [sD, sC, sB, sA, fR, ComOTSimState.setSender, ComOTSimState.setRecv], hAndI⟩,
        by simp [sD, sC, sB, sA, ComOTSimState.setSender, ComOTSimState.setRecv, dS],
        by simp [sD, sC, sB, sA, ComOTSimState.setSender, ComOTSimState.setRecv, dR], rfl, rfl⟩
    · simp only [h0, ↓reduceIte, hidx] at hPh
      rcases hPh with ⟨hAS, hAR, hPS, hPR⟩
      exact ⟨sS, runWith_simSyncOT_of_eq hAS hAR,
        ⟨hAbS, hAbR, hCD0, hCD1, hCDC, hOutN, hAS, hAR, hAndI⟩, hPS, hPR, rfl, rfl⟩
  obtain ⟨s1, hRun1, hS1, hPS1, hPR1, hH1, hF1⟩ := hSync
  refine ExecPost.bind_senderStep fun _ s2 sF2 hy0 => ?_
  unfold simHandleSenderStep at hy0
  rw [ProbOracleComp.runWith_bind, hRun1, PMF.pure_bind] at hy0
  simp only [hPS1, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy0
  rcases hy0 with ⟨⟨_, rfl⟩, rfl⟩
  have hS1b := (hS1.of_commitScratch sender (a0Slot (cap κ) κ otId j k side) (by omega)
    false).of_commitScratch sender (a1Slot (cap κ) κ otId j k side) (by omega) false
  refine ExecPost.bind_recvStep fun _ s3 sF3 hy1 => ?_
  unfold simHandleRecvStep at hy1
  have hy1 := mem_support_simSyncOT_bind hy1 hS1b.of_setFOT.of_setSender.annS
    hS1b.of_setFOT.of_setSender.annR
  have hPR2 : ∀ (a b : ℕ) (sid' : ComOTSid) (st' : OTState Bool) (ph' : SimSenderPhase),
      ((((s1.commitSlot sender a false).commitSlot sender b false).setFOT sender sid' st').setSender
        sender otId ph').simRecv sender otId = .rotChoose dR idx := fun _ _ _ _ _ => hPR1
  rw [hPR2] at hy1
  simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy1
  rcases hy1 with ⟨⟨_, rfl⟩, rfl⟩
  have hAbCur : ((s1.simFOT sender sid).getD {}).aborted = false := by
    rw [hF1]; exact hFut idx hidx le_rfl
  dsimp only [rc, j, k, side, sid, decodeRot] at hNeA hAbCur
  have hSM2 : ∀ st : OTState Bool,
      (let st1 := if st.senderMsgs.isNone then { st with senderMsgs := some ⟨false, false⟩ } else st
       if st1.receiverChoice.isNone then { st1 with receiverChoice := some false }
         else st1).senderMsgs.isSome = true := by
    intro st; dsimp only; cases h : st.senderMsgs <;> simp [h] <;> split_ifs <;> simp [h]
  have hRC : ∀ st : OTState Bool,
      (if st.receiverChoice.isNone then { st with receiverChoice := some false }
        else st).receiverChoice.isSome = true :=
    fun st => by cases h : st.receiverChoice <;> simp [h]
  have hAb1 : ∀ st : OTState Bool, st.aborted = false →
      (if st.senderMsgs.isNone then { st with senderMsgs := some ⟨false, false⟩ }
        else st).aborted = false :=
    fun st h => by split_ifs <;> exact h
  have hAb2 : ∀ st : OTState Bool, st.aborted = false →
      (if st.receiverChoice.isNone then { st with receiverChoice := some false }
        else st).aborted = false :=
    fun st h => by split_ifs <;> exact h
  refine ExecPost.bind_deliverCommit_scratch ha0Ge
    (((hS1b.of_setFOT.of_setSender.of_commitScratch (1 - sender)
      (bSlot (cap κ) κ otId j k side) (by omega) false).of_setFOT).of_setRecv).sNotAbS
    (by simp [ComOTSimState.setSender, ComOTSimState.setRecv, ComOTSimState.setFOT,
      ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_of_ne hNeP]) fun _ => ?_
  refine ExecPost.bind_deliverCommit_scratch ha1Ge
    ((((hS1b.of_setFOT.of_setSender.of_commitScratch (1 - sender)
      (bSlot (cap κ) κ otId j k side) (by omega) false).of_setFOT).of_setRecv).of_deliverCommit
      sender (a0Slot (cap κ) κ otId j k side)).sNotAbS
    (by simp [ComOTSimState.setSender, ComOTSimState.setRecv, ComOTSimState.setFOT,
      ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_of_ne hNeP]) fun _ => ?_
  refine ExecPost.bind_deliverCommit_scratch hbGe
    (((((hS1b.of_setFOT.of_setSender.of_commitScratch (1 - sender)
      (bSlot (cap κ) κ otId j k side) (by omega) false).of_setFOT).of_setRecv).of_deliverCommit
      sender (a0Slot (cap κ) κ otId j k side)).of_deliverCommit sender
      (a1Slot (cap κ) κ otId j k side)).sNotAbR
    (by simp [ComOTSimState.setSender, ComOTSimState.setRecv, ComOTSimState.setFOT,
      ComOTSimState.commitSlot, ComOTSimState.setBank, Function.update_of_ne hNeP.symm]) fun _ => ?_
  refine ExecPost.bind_fotDeliver
    (by simp only [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.setSender,
        ComOTSimState.setFOT, ComOTSimState.commitSlot, Function.update_self, Option.getD_some]
        exact hSM2 _)
    (by simp only [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.setSender,
        ComOTSimState.setFOT, ComOTSimState.commitSlot, Function.update_self, Option.getD_some]
        exact hRC _)
    (by simp only [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.setSender,
        ComOTSimState.setFOT, ComOTSimState.commitSlot, Function.update_self, Option.getD_some]
        exact hAb2 _ (hAb1 _ hAbCur)) ?_
  have hS3 := (((hS1b.of_commitScratch (1 - sender)
      (bSlot (cap κ) κ otId j k side) (by omega) false).of_deliverCommit
      sender (a0Slot (cap κ) κ otId j k side)).of_deliverCommit sender
      (a1Slot (cap κ) κ otId j k side)).of_deliverCommit (1 - sender)
      (bSlot (cap κ) κ otId j k side)
  refine ExecPost.ret ⟨rfl,
    by simpa [ComOTSimState.setFOT, ComOTSimState.setSender, ComOTSimState.setRecv,
      ComOTSimState.setBank, ComOTSimState.commitSlot, rc, j, k, side] using hS3.sNotAbS,
    by simpa [ComOTSimState.setFOT, ComOTSimState.setSender, ComOTSimState.setRecv,
      ComOTSimState.setBank, ComOTSimState.commitSlot, rc, j, k, side] using hS3.sNotAbR,
    by simpa [ComOTSimState.setFOT, ComOTSimState.setSender, ComOTSimState.setRecv,
      ComOTSimState.setBank, ComOTSimState.commitSlot, rc, j, k, side] using hS3.cd0,
    by simpa [ComOTSimState.setFOT, ComOTSimState.setSender, ComOTSimState.setRecv,
      ComOTSimState.setBank, ComOTSimState.commitSlot, rc, j, k, side] using hS3.cd1,
    by simpa [ComOTSimState.setFOT, ComOTSimState.setSender, ComOTSimState.setRecv,
      ComOTSimState.setBank, ComOTSimState.commitSlot, rc, j, k, side] using hS3.cdC,
    by simpa [ComOTSimState.setFOT, ComOTSimState.setSender, ComOTSimState.setRecv,
      ComOTSimState.setBank, ComOTSimState.commitSlot, rc, j, k, side] using hS3.simOutNone,
    by simpa [ComOTSimState.setFOT, ComOTSimState.setSender, ComOTSimState.setRecv,
      ComOTSimState.setBank, ComOTSimState.commitSlot, rc, j, k, side] using hS3.andIdle,
    by simp [hS1.annS, hS1.annR, ComOTSimState.setSender, ComOTSimState.setRecv,
      ComOTSimState.setBank, ComOTSimState.setFOT, ComOTSimState.commitSlot],
    fun idx' hlt' => ?_, fun idx' hlt' hge' => ?_⟩
  · by_cases hEq : idx' = idx
    · subst hEq
      have hNeA' : a0Slot (cap κ) κ otId (decodeRot κ idx').block (decodeRot κ idx').idx
          (decodeRot κ idx').side ≠ a1Slot (cap κ) κ otId (decodeRot κ idx').block
          (decodeRot κ idx').idx (decodeRot κ idx').side := hNeA
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [ComOTSimState.setFOT, ComOTSimState.setBank, ComOTSimState.setRecv,
          ComOTSimState.setSender, ComOTSimState.commitSlot, Function.update_self,
          Option.getD_some]; try (update_simp; dsimp only; update_simp))
      · exact hAb2 _ (hAb1 _ hAbCur)
      · exact hSM2 _
      · exact hRC _
    · have hP := hPrev idx' (by omega)
      have hNe := rotSid_ne (otId := otId) (κ := κ) hEq
      dsimp only [decodeRot] at hNe
      have hUpdTrue : ∀ (f : ℕ → Bool) (a b x : ℕ), f x = true →
          Function.update (Function.update f a true) b true x = true := fun f a b x hx => by
        by_cases h1 : x = b
        · simp [h1]
        · by_cases h2 : x = a
          · rw [Function.update_of_ne h1, h2, Function.update_self]
          · simp [Function.update_of_ne h1, Function.update_of_ne h2, hx]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ComOTSimState.setFOT, ComOTSimState.setBank, ComOTSimState.setRecv,
          ComOTSimState.setSender, ComOTSimState.commitSlot,
          Function.update_of_ne hNeP, Function.update_self, hH1]
        exact hUpdTrue _ _ _ _ (by simpa [decodeRot] using hP.1)
      · simp only [ComOTSimState.setFOT, ComOTSimState.setBank, ComOTSimState.setRecv,
          ComOTSimState.setSender, ComOTSimState.commitSlot,
          Function.update_of_ne hNeP, Function.update_self, hH1]
        exact hUpdTrue _ _ _ _ (by simpa [decodeRot] using hP.2.1)
      · simp only [ComOTSimState.setFOT, ComOTSimState.setBank, ComOTSimState.setRecv,
          ComOTSimState.setSender, ComOTSimState.commitSlot,
          Function.update_of_ne hNeP.symm, Function.update_self, hH1]
        by_cases h1 : bSlot (cap κ) κ otId (idx' / 2 / privRep κ) (idx' / 2 % privRep κ)
            (decide (idx' % 2 = 1)) = bSlot (cap κ) κ otId (idx / 2 / privRep κ)
            (idx / 2 % privRep κ) (decide (idx % 2 = 1))
        · simp [h1]
        · simpa [Function.update_of_ne h1, decodeRot] using hP.2.2.1
      · simpa [ComOTSimState.setFOT, ComOTSimState.setBank, ComOTSimState.setRecv,
          ComOTSimState.setSender, ComOTSimState.commitSlot, hF1,
          Function.update_of_ne hNe, rc, j, k, side, sid, decodeRot] using hP.2.2.2.1
      · simpa [ComOTSimState.setFOT, ComOTSimState.setBank, ComOTSimState.setRecv,
          ComOTSimState.setSender, ComOTSimState.commitSlot, hF1,
          Function.update_of_ne hNe, rc, j, k, side, sid, decodeRot] using hP.2.2.2.2.1
      · simpa [ComOTSimState.setFOT, ComOTSimState.setBank, ComOTSimState.setRecv,
          ComOTSimState.setSender, ComOTSimState.commitSlot, hF1,
          Function.update_of_ne hNe, rc, j, k, side, sid, decodeRot] using hP.2.2.2.2.2.1
      · simpa [ComOTSimState.setFOT, ComOTSimState.setBank, ComOTSimState.setRecv,
          ComOTSimState.setSender, ComOTSimState.commitSlot, hF1,
          Function.update_of_ne hNe, rc, j, k, side, sid, decodeRot] using hP.2.2.2.2.2.2
  · have hNe := rotSid_ne (otId := otId) (κ := κ) (show idx' ≠ idx by omega)
    dsimp only [decodeRot] at hNe
    simpa [ComOTSimState.setFOT, ComOTSimState.setBank, ComOTSimState.setRecv,
      ComOTSimState.setSender, ComOTSimState.commitSlot, hF1,
      Function.update_of_ne hNe, rc, j, k, side, sid, decodeRot] using hFut idx' hlt' (by omega)

/-! ### Phase 2: Candidate ROT receipts (`envRotRecv`) & Blum coin commit/send -/

private theorem honest_rotRecv_loop {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sF0 : ComOTState} (hOut : slotOut < cap κ) :
    let dS : SimSenderData := { slot0, slot1, slotOut }
    let dR : SimRecvData := { slotC, slotOut }
    let Inv (n : ℕ) (_ : Unit) (st : ComOTSimState × ComOTState) : Prop :=
      st.2 = sF0 ∧ HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut st.1 ∧
      st.1.simSender sender otId =
        (if n < numRots κ then .waitRecvRot dS n else .coinCommit dS 0) ∧
      st.1.simRecv sender otId =
        (if n < numRots κ then .rotRecv dR n else .waitCoinS dR 0) ∧
      (∀ idx' < numRots κ,
        let rc := decodeRot κ idx'
        (st.1.simHCom.hcom.bank sender).comDelivered
          (a0Slot (cap κ) κ otId rc.block rc.idx rc.side) = true ∧
        (st.1.simHCom.hcom.bank sender).comDelivered
          (a1Slot (cap κ) κ otId rc.block rc.idx rc.side) = true ∧
        (st.1.simHCom.hcom.bank (1 - sender)).comDelivered
          (bSlot (cap κ) κ otId rc.block rc.idx rc.side) = true ∧
        ((st.1.simFOT sender ⟨otId, rc.block, rc.idx, rc.side⟩).getD {}).delivered = true ∧
        ((st.1.simFOT sender ⟨otId, rc.block, rc.idx, rc.side⟩).getD {}).aborted = false ∧
        ((st.1.simFOT sender ⟨otId, rc.block, rc.idx, rc.side⟩).getD {}).senderMsgs.isSome = true ∧
        ((st.1.simFOT sender ⟨otId, rc.block, rc.idx, rc.side⟩).getD {}).receiverChoice.isSome =
          true)
    SupportHoare (IdealExec cap otCap κ) (Inv 0 ()) (envRotRecv (cap κ) κ sender otId)
      (Inv (numRots κ)) := by
  intro dS dR Inv
  unfold envRotRecv
  refine SupportHoare.envLoop Inv fun idx hidx _ =>
    SupportHoare.of_execPost fun sS sF ⟨hF, hS, hPhS, hPhR, hAll⟩ => ?_
  dsimp only at hF hS hPhS hPhR hAll
  simp only [hidx, ↓reduceIte] at hPhS hPhR
  let rc := decodeRot κ idx
  let j := rc.block; let k := rc.idx; let side := rc.side
  have hyGe : ¬(ySlot (cap κ) κ otId j k side < cap κ) := by unfold ySlot otBase; omega
  have hR := hAll idx hidx
  dsimp only [rc, j, k, side] at hR ⊢
  refine ExecPost.bind_recvStep fun _ s1 sF1 hy0 => ?_
  unfold simHandleRecvStep at hy0
  have hy0 := mem_support_simSyncOT_bind hy0 hS.annS hS.annR
  simp only [hPhR, hS.sNotAbS, Bool.and_false, Bool.false_or, hR.1, hR.2.1, hR.2.2.2.1,
    hR.2.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
    ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy0
  rcases hy0 with ⟨⟨_, rfl⟩, rfl⟩
  have hS1 := hS.of_commitScratch (1 - sender) (ySlot (cap κ) κ otId j k side) (by omega) false
  refine ExecPost.bind_deliverCommit_scratch hyGe hS1.of_setRecv.sNotAbR
    (by simp [ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank])
    fun _ => ?_
  refine ExecPost.bind_senderStep fun _ s3 sF3 hy1 => ?_
  unfold simHandleSenderStep at hy1
  have hy1 := mem_support_simSyncOT_bind hy1
    (hS1.of_setRecv.of_deliverCommit (1 - sender) (ySlot (cap κ) κ otId j k side)).annS
    (hS1.of_setRecv.of_deliverCommit (1 - sender) (ySlot (cap κ) κ otId j k side)).annR
  have hNeBY : bSlot (cap κ) κ otId j k side ≠ ySlot (cap κ) κ otId j k side := by
    unfold bSlot ySlot; omega
  dsimp only [rc, j, k, side, decodeRot] at hNeBY
  simp only [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.commitSlot, hPhS,
    hS.sNotAbR, Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Function.update_self,
    Function.update_of_ne hNeBY, hR.2.2.1, Bool.and_self, ProbOracleComp.runWith_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hy1
  rcases hy1 with ⟨⟨_, rfl⟩, rfl⟩
  refine ExecPost.ret ⟨hF,
    (hS1.of_deliverCommit (1 - sender) (ySlot (cap κ) κ otId j k side)).congr
      (by simp [ComOTSimState.setSender, ComOTSimState.setBank,
        ComOTSimState.commitSlot, rc, j, k, side, hS.sNotAbR])
      (by simp [ComOTSimState.setSender, ComOTSimState.setBank,
        ComOTSimState.commitSlot])
      (by simp [ComOTSimState.setSender, ComOTSimState.setBank,
        ComOTSimState.commitSlot]),
    by simp [ComOTSimState.setSender], by simp [ComOTSimState.setSender], fun idx' hlt' => ?_⟩
  have hP := hAll idx' hlt'
  have hNeP : sender ≠ 1 - sender := by omega
  refine ⟨by simp [ComOTSimState.setSender, Function.update_of_ne hNeP, hP.1],
    by simp [ComOTSimState.setSender, Function.update_of_ne hNeP, hP.2.1],
    ?_, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2⟩
  simp only [ComOTSimState.setSender, Function.update_self]
  by_cases hEq : bSlot (cap κ) κ otId (decodeRot κ idx').block (decodeRot κ idx').idx
      (decodeRot κ idx').side = ySlot (cap κ) κ otId j k side
  · dsimp only [rc, j, k, side, decodeRot] at hEq; simp [hEq]
  · dsimp only [rc, j, k, side, decodeRot] at hEq; simpa [hEq] using hP.2.2.1

private theorem honest_coinCommit_loop {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sF0 : ComOTState} (hOut : slotOut < cap κ) :
    let dS : SimSenderData := { slot0, slot1, slotOut }
    let dR : SimRecvData := { slotC, slotOut }
    let Inv (n : ℕ) (_ : Unit) (st : ComOTSimState × ComOTState) : Prop :=
      st.2 = sF0 ∧ HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut st.1 ∧
      st.1.simSender sender otId =
        (if n < numPairs κ then .coinCommit dS n else .waitCoinR dS 0) ∧
      st.1.simRecv sender otId =
        (if n < numPairs κ then .waitCoinS dR n else .coinSend dR 0)
    SupportHoare (IdealExec cap otCap κ) (Inv 0 ()) (envCoinCommit (cap κ) κ sender otId)
      (Inv (numPairs κ)) := by
  intro dS dR Inv
  unfold envCoinCommit
  refine SupportHoare.envLoop Inv fun idx hidx _ =>
    SupportHoare.of_execPost fun sS sF ⟨hF, hS, hPhS, hPhR⟩ => ?_
  dsimp only at hF hS hPhS hPhR
  simp only [hidx, ↓reduceIte] at hPhS hPhR
  let j := (decodePair κ idx).1; let k := (decodePair κ idx).2
  have hcsGe : ¬(cSSlot (cap κ) κ otId j k < cap κ) := by unfold cSSlot otBase; omega
  refine ExecPost.bind_senderStep fun _ s1 sF1 hy0 => ?_
  unfold simHandleSenderStep at hy0
  have hy0 := mem_support_simSyncOT_bind hy0 hS.annS hS.annR
  simp only [hPhS, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy0
  rcases hy0 with ⟨⟨_, rfl⟩, rfl⟩
  have hS1 := hS.of_commitScratch sender (cSSlot (cap κ) κ otId j k) (by omega) false
  refine ExecPost.bind_deliverCommit_scratch hcsGe hS1.of_setSender.sNotAbS
    (by simp [ComOTSimState.setSender, ComOTSimState.commitSlot, ComOTSimState.setBank])
    fun _ => ?_
  refine ExecPost.bind_recvStep fun _ s3 sF3 hy1 => ?_
  unfold simHandleRecvStep at hy1
  have hy1 := mem_support_simSyncOT_bind hy1
    (hS1.of_setSender.of_deliverCommit sender (cSSlot (cap κ) κ otId j k)).annS
    (hS1.of_setSender.of_deliverCommit sender (cSSlot (cap κ) κ otId j k)).annR
  simp only [ComOTSimState.setBank, ComOTSimState.setSender, ComOTSimState.commitSlot,
    Function.update_self, hPhR, hS.sNotAbS, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy1
  rcases hy1 with ⟨⟨_, rfl⟩, rfl⟩
  exact ExecPost.ret ⟨hF,
    (hS1.of_deliverCommit sender (cSSlot (cap κ) κ otId j k)).congr
      (by simp [ComOTSimState.setRecv, ComOTSimState.setBank,
        ComOTSimState.commitSlot, j, k, hS.sNotAbS])
      (by simp [ComOTSimState.setRecv, ComOTSimState.setBank,
        ComOTSimState.commitSlot])
      (by simp [ComOTSimState.setRecv, ComOTSimState.setBank,
        ComOTSimState.commitSlot]),
    by simp [ComOTSimState.setRecv],
    by simp [ComOTSimState.setRecv]⟩

private theorem honest_coinSend_loop {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sF0 : ComOTState} :
    let Inv (n : ℕ) (cRBits : ℕ → Bool) (st : ComOTSimState × ComOTState) : Prop :=
      st.2 = sF0 ∧ HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut st.1 ∧
      let dS : SimSenderData := { slot0, slot1, slotOut, cRBits }
      let dR : SimRecvData := { slotC, slotOut, cRBits }
      st.1.simSender sender otId = (if n < numPairs κ then .waitCoinR dS n else .coinOpen dS 0) ∧
      st.1.simRecv sender otId = (if n < numPairs κ then .coinSend dR n else .auditStep dR 0)
    SupportHoare (IdealExec cap otCap κ) (Inv 0 (fun (_ : ℕ) => false))
      (envCoinSend κ sender otId) (Inv (numPairs κ)) := by
  intro Inv
  unfold envCoinSend
  refine SupportHoare.envLoop Inv fun idx hidx acc =>
    SupportHoare.of_execPost fun sS sF ⟨hF, hS, hPhS, hPhR⟩ => ?_
  dsimp only at hF hS hPhS hPhR
  simp only [hidx, ↓reduceIte] at hPhS hPhR
  refine ExecPost.bind_recvStep fun out s1 sF1 hy0 => ?_
  unfold simHandleRecvStep at hy0
  have hy0 := mem_support_simSyncOT_bind hy0 hS.annS hS.annR
  simp only [hPhR, Finset.notMem_empty, ↓reduceIte] at hy0
  obtain ⟨cR, _, hy1⟩ := mem_support_runWith_sample_bind hy0
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hy1
  rcases hy1 with ⟨⟨rfl, rfl⟩, rfl⟩
  refine ExecPost.bind_deliverCoinR fun _ s2 sF2 hw0 => ?_
  unfold simHandleDeliverCoinR at hw0
  have hw0 := mem_support_simSyncOT_bind hw0 hS.of_setCoinR.of_setRecv.annS
    hS.of_setCoinR.of_setRecv.annR
  simp only [ComOTSimState.setRecv, ComOTSimState.setCoinR, Function.update_self, hPhS,
    Finset.notMem_empty, ↓reduceIte, beq_self_eq_true, ProbOracleComp.runWith_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hw0
  rcases hw0 with ⟨⟨_, rfl⟩, rfl⟩
  have hD : ({
      slotC := slotC
      slotOut := slotOut
      cRBits := Function.update acc idx cR
      audBBits := Function.update (fun (_ : ℕ) => false) idx false } : SimRecvData) =
      { slotC := slotC, slotOut := slotOut, cRBits := Function.update acc idx cR } := by
    congr 1; funext x; by_cases h : x = idx <;> simp [h]
  exact ExecPost.ret ⟨hF, hS.of_setCoinR.of_setRecv.of_setSender, by simp [ComOTSimState.setSender],
    by simp [ComOTSimState.setSender]⟩

/-! ### Phase 3: Blum coin opening & cut-and-choose audit (`envCoinOpen` + `envAuditVerify`) -/

private theorem ensureABit_support {sender : Fin 2} {otId rIdx : ℕ} {which : Bool}
    {sS : ComOTSimState} {sF : ComOTState} {x : (Bool × ComOTSimState) × ComOTState}
    (hx : x ∈ (ProbOracleComp.runWith (idealPureOracle ∅)
        (ensureABit sender otId rIdx which sS) sF).support) :
    x.2 = sF ∧ x.1.2.simHCom = sS.simHCom ∧ x.1.2.simSender = sS.simSender ∧
    x.1.2.simRecv = sS.simRecv ∧ x.1.2.simSenderAnn = sS.simSenderAnn ∧
    x.1.2.simRecvAnn = sS.simRecvAnn ∧
    x.1.2.simABits sender otId rIdx which = some x.1.1 ∧
    (∀ r' w', (r' ≠ rIdx ∨ w' ≠ which) →
      x.1.2.simABits sender otId r' w' = sS.simABits sender otId r' w') := by
  unfold ensureABit at hx
  cases h : sS.simABits sender otId rIdx which with
  | some v =>
    simp only [h, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hx
    rcases hx with rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, h, fun _ _ _ => rfl⟩
  | none =>
    simp only [h] at hx
    obtain ⟨v, _, hx1⟩ := mem_support_runWith_sample_bind hx
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hx1
    rcases hx1 with rfl
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [ComOTSimState.setABit], fun r' w' hne => ?_⟩
    simp only [ComOTSimState.setABit, Function.update_self]
    exact update₂_of_ne _ rIdx r' which w' _ hne

private theorem honest_coinOpen_loop {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sF0 : ComOTState} (cRBits : ℕ → Bool) :
    let Inv (n : ℕ) (cSBits : ℕ → Bool) (st : ComOTSimState × ComOTState) : Prop :=
      st.2 = sF0 ∧ HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut st.1 ∧
      let dS : SimSenderData := { slot0, slot1, slotOut, cRBits, cSBits }
      let dR : SimRecvData := { slotC, slotOut, cRBits, cSBits }
      st.1.simSender sender otId = (if n < numPairs κ then .coinOpen dS n else .auditVerify dS 0) ∧
      st.1.simRecv sender otId = (if n < numPairs κ then .auditStep dR n else .stage1Init dR) ∧
      (∀ idx' < n,
        let j' := (decodePair κ idx').1
        let k' := (decodePair κ idx').2
        let cBit' := cSBits idx' ^^ cRBits idx'
        let rIdx' := rotIdx κ j' k' cBit'
        (st.1.simHCom.hcom.bank (1 - sender)).openDelivered
          [bSlot (cap κ) κ otId j' k' cBit'] = true ∧
        (st.1.simHCom.hcom.bank (1 - sender)).openDelivered
          [ySlot (cap κ) κ otId j' k' cBit'] = true ∧
        ∃ bAud,
          (st.1.simHCom.hcom.bank (1 - sender)).opened
            [bSlot (cap κ) κ otId j' k' cBit'] = some bAud ∧
          (st.1.simHCom.hcom.bank (1 - sender)).opened
            [ySlot (cap κ) κ otId j' k' cBit'] =
              some ((st.1.simABits sender otId rIdx' bAud).getD false))
    SupportHoare (IdealExec cap otCap κ) (Inv 0 (fun (_ : ℕ) => false))
      (envCoinOpen (cap κ) κ sender otId cRBits) (Inv (numPairs κ)) := by
  intro Inv
  unfold envCoinOpen
  refine SupportHoare.envLoop Inv fun idx hidx acc =>
    SupportHoare.of_execPost fun sS sF ⟨hF, hS, hPhS, hPhR, hPrev⟩ => ?_
  dsimp only at hF hS hPhS hPhR hPrev
  simp only [hidx, ↓reduceIte] at hPhS hPhR
  let j := (decodePair κ idx).1; let k := (decodePair κ idx).2
  have hcsNU : [cSSlot (cap κ) κ otId j k].all (· < cap κ) = false := by
    simp [cSSlot, otBase]; omega
  have hNeRot : ∀ idx' < idx, ∀ b1 b2,
      rotIdx κ (decodePair κ idx').1 (decodePair κ idx').2 b1 ≠ rotIdx κ j k b2 := by
    intro idx' hlt b1 b2 hEq
    have h1 : pairIdx κ (decodePair κ idx').1 (decodePair κ idx').2 = pairIdx κ j k := by
      unfold rotIdx at hEq
      cases b1 <;> cases b2 <;> simp at hEq <;> omega
    rw [pairIdx_decodePair κ idx', pairIdx_decodePair κ idx] at h1; omega
  refine ExecPost.bind_senderStep fun _ sOut sFOut hy0 => ?_
  unfold simHandleSenderStep at hy0
  have hy1 := mem_support_simSyncOT_bind hy0 hS.annS hS.annR
  simp only [hPhS] at hy1
  obtain ⟨cS, _, hy2⟩ := mem_support_runWith_sample_bind hy1
  obtain ⟨⟨⟨a0, s1⟩, sf1⟩, hE0, hy3⟩ := mem_support_runWith_bind hy2
  obtain ⟨rfl, hH1, hPS1, hPR1, hAS1, hAR1, hAB0, hAB0Ne⟩ := ensureABit_support hE0
  obtain ⟨⟨⟨a1, s2⟩, sf2⟩, hE1, hy4⟩ := mem_support_runWith_bind hy3
  obtain ⟨rfl, hH2, hPS2, hPR2, hAS2, hAR2, hAB1, hAB1Ne⟩ := ensureABit_support hE1
  dsimp only at hH1 hPS1 hPR1 hAS1 hAR1 hAB0 hAB0Ne hH2 hPS2 hPR2 hAS2 hAR2 hAB1 hAB1Ne
  simp only [Finset.notMem_empty, ↓reduceIte, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy4
  rcases hy4 with ⟨⟨_, rfl⟩, rfl⟩
  let cBit := cS ^^ cRBits idx
  have hRotLt := rotIdx_lt (decodePair_lt hidx).1 (decodePair_lt hidx).2 cBit
  have hNe1 : [cSSlot (cap κ) κ otId j k] ≠ [a0Slot (cap κ) κ otId j k cBit] := fun h => by
    have := (List.cons.inj h).1; unfold cSSlot a0Slot at this; unfold numRots at hRotLt
    have hEqR : rotIdx κ j k cBit = rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2 cBit := rfl
    rw [hEqR] at this; omega
  have hNe2 : [cSSlot (cap κ) κ otId j k] ≠ [a1Slot (cap κ) κ otId j k cBit] := fun h => by
    have := (List.cons.inj h).1; unfold cSSlot a1Slot at this; unfold numRots at hRotLt
    have hEqR : rotIdx κ j k cBit = rotIdx κ (decodePair κ idx).1 (decodePair κ idx).2 cBit := rfl
    rw [hEqR] at this; omega
  have hNe3 : [a0Slot (cap κ) κ otId j k cBit] ≠ [a1Slot (cap κ) κ otId j k cBit] := fun h => by
    have := (List.cons.inj h).1; unfold a0Slot a1Slot at this; omega
  have hNeBY : [bSlot (cap κ) κ otId j k cBit] ≠ [ySlot (cap κ) κ otId j k cBit] := fun h => by
    have := (List.cons.inj h).1; unfold bSlot ySlot at this; omega
  have ha0NU : [a0Slot (cap κ) κ otId j k cBit].all (· < cap κ) = false := by
    simp [a0Slot, otBase]; omega
  have ha1NU : [a1Slot (cap κ) κ otId j k cBit].all (· < cap κ) = false := by
    simp [a1Slot, otBase]; omega
  have hbNU : [bSlot (cap κ) κ otId j k cBit].all (· < cap κ) = false := by
    simp [bSlot, otBase]; omega
  have hyNU : [ySlot (cap κ) κ otId j k cBit].all (· < cap κ) = false := by
    simp [ySlot, otBase]; omega
  have hS2 : HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut s2 :=
    ⟨by rw [hH2, hH1]; exact hS.sNotAbS, by rw [hH2, hH1]; exact hS.sNotAbR,
     by rw [hH2, hH1]; exact hS.cd0, by rw [hH2, hH1]; exact hS.cd1,
     by rw [hH2, hH1]; exact hS.cdC, by rw [hH2, hH1]; exact hS.simOutNone,
     by rw [hAS2, hAS1]; exact hS.annS, by rw [hAR2, hAR1]; exact hS.annR,
     by rw [hH2, hH1]; exact hS.andIdle⟩
  have hS3 := ((hS2.of_openSlot sender [cSSlot (cap κ) κ otId j k] cS).of_openSlot sender
    [a0Slot (cap κ) κ otId j k cBit] a0).of_openSlot sender [a1Slot (cap κ) κ otId j k cBit] a1
  have hNeP : 1 - sender ≠ sender := by omega
  dsimp only [j, k, cBit] at hNe1 hNe2
  refine ExecPost.bind_readOpen_scratch cS hcsNU
    (by simp only [ComOTSimState.setSender, ComOTSimState.openSlot, ComOTSimState.setBank,
      Function.update_self]; update_simp) ?_
  refine ExecPost.bind_deliverOpen_scratch hcsNU hS3.of_setSender.sNotAbS
    (by simp only [ComOTSimState.setSender, ComOTSimState.openSlot, ComOTSimState.setBank,
      Function.update_self]; update_simp) fun _ => ?_
  refine ExecPost.bind_deliverOpen_scratch ha0NU
    (hS3.of_setSender.of_deliverOpen sender [cSSlot (cap κ) κ otId j k]).sNotAbS
    (by simp [ComOTSimState.setBank, ComOTSimState.setSender, ComOTSimState.openSlot]) fun _ => ?_
  refine ExecPost.bind_deliverOpen_scratch ha1NU
    ((hS3.of_setSender.of_deliverOpen sender [cSSlot (cap κ) κ otId j k]).of_deliverOpen sender
      [a0Slot (cap κ) κ otId j k cBit]).sNotAbS
    (by simp [ComOTSimState.setBank, ComOTSimState.setSender, ComOTSimState.openSlot])
    fun _ => ?_
  refine ExecPost.bind_recvStep fun _ s4 sF4 hr0 => ?_
  unfold simHandleRecvStep at hr0
  have hr1 := mem_support_simSyncOT_bind hr0
    (((hS3.of_setSender.of_deliverOpen sender [cSSlot (cap κ) κ otId j k]).of_deliverOpen sender
      [a0Slot (cap κ) κ otId j k cBit]).of_deliverOpen sender [a1Slot (cap κ) κ otId j k cBit]).annS
    (((hS3.of_setSender.of_deliverOpen sender [cSSlot (cap κ) κ otId j k]).of_deliverOpen sender
      [a0Slot (cap κ) κ otId j k cBit]).of_deliverOpen sender [a1Slot (cap κ) κ otId j k cBit]).annR
  simp only [ComOTSimState.setBank, ComOTSimState.setSender, ComOTSimState.openSlot,
    Function.update_self, hPR2, hPR1, hPhR, hS2.sNotAbS, Bool.and_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hNe1, Function.update_of_ne hNe2,
    Function.update_of_ne hNe3, Bool.and_self, Finset.notMem_empty, j, k, cBit,
    bind_assoc, pure_bind] at hr1
  obtain ⟨bAud, _, hr2⟩ := mem_support_runWith_sample_bind hr1
  simp only [ProbOracleComp.runWith_pure, beq_self_eq_true, ↓reduceIte,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hr2
  rcases hr2 with ⟨⟨_, rfl⟩, rfl⟩
  have hS3d := ((((hS3.of_deliverOpen sender [cSSlot (cap κ) κ otId j k]).of_deliverOpen
    sender [a0Slot (cap κ) κ otId j k cBit]).of_deliverOpen sender
    [a1Slot (cap κ) κ otId j k cBit]).of_openSlot (1 - sender) [bSlot (cap κ) κ otId j k cBit]
    bAud |>.of_openSlot (1 - sender) [ySlot (cap κ) κ otId j k cBit] (if bAud then a1 else a0)
    |>.of_deliverOpen (1 - sender) [bSlot (cap κ) κ otId j k cBit]).of_deliverOpen (1 - sender)
    [ySlot (cap κ) κ otId j k cBit]
  refine ExecPost.bind_deliverOpen_scratch hbNU
    (by simp [ComOTSimState.setRecv, Function.update_of_ne hNeP, hS2.sNotAbR])
    (by simp [ComOTSimState.setRecv]) fun _ => ?_
  refine ExecPost.bind_deliverOpen_scratch hyNU
    (by simp [ComOTSimState.setBank, ComOTSimState.setRecv,
      Function.update_of_ne hNeP, hS2.sNotAbR])
    (by simp [ComOTSimState.setBank, ComOTSimState.setRecv])
    fun _ => ?_
  refine ExecPost.ret ⟨hF,
    hS3d.congr
      (by simp [ComOTSimState.setRecv, ComOTSimState.setBank,
        ComOTSimState.openSlot, j, k, cBit, hS2.sNotAbS])
      (by simp [ComOTSimState.setRecv, ComOTSimState.setBank,
        ComOTSimState.openSlot])
      (by simp [ComOTSimState.setRecv, ComOTSimState.setBank,
        ComOTSimState.openSlot]),
    by simp [ComOTSimState.setBank, ComOTSimState.setRecv],
    by simp [ComOTSimState.setBank, ComOTSimState.setRecv], fun idx' hlt' => ?_⟩
  by_cases hEq : idx' = idx
  · subst hEq
    refine ⟨by simp [ComOTSimState.setBank, ComOTSimState.setRecv],
      by simp [ComOTSimState.setBank, ComOTSimState.setRecv], bAud,
      by simp [ComOTSimState.setBank, ComOTSimState.setRecv], ?_⟩
    cases bAud <;>
      simp [ComOTSimState.setBank, ComOTSimState.setRecv,
        hAB1Ne _ false (Or.inr Bool.false_ne_true), hAB0, hAB1]
  · obtain ⟨hODB', hODY', bAud', hOB', hOY'⟩ := hPrev idx' (by omega)
    have hNR := hNeRot idx' (by omega) (acc idx' ^^ cRBits idx') cBit
    have hNb1 : [bSlot (cap κ) κ otId (decodePair κ idx').1 (decodePair κ idx').2
        (acc idx' ^^ cRBits idx')] ≠ [bSlot (cap κ) κ otId j k cBit] := fun h => by
      have := (List.cons.inj h).1; unfold bSlot at this; omega
    have hNb2 : [bSlot (cap κ) κ otId (decodePair κ idx').1 (decodePair κ idx').2
        (acc idx' ^^ cRBits idx')] ≠ [ySlot (cap κ) κ otId j k cBit] := fun h => by
      have := (List.cons.inj h).1; unfold bSlot ySlot at this; omega
    have hNy1 : [ySlot (cap κ) κ otId (decodePair κ idx').1 (decodePair κ idx').2
        (acc idx' ^^ cRBits idx')] ≠ [bSlot (cap κ) κ otId j k cBit] := fun h => by
      have := (List.cons.inj h).1; unfold ySlot bSlot at this; omega
    have hNy2 : [ySlot (cap κ) κ otId (decodePair κ idx').1 (decodePair κ idx').2
        (acc idx' ^^ cRBits idx')] ≠ [ySlot (cap κ) κ otId j k cBit] := fun h => by
      have := (List.cons.inj h).1; unfold ySlot at this; omega
    refine ⟨
      by simpa [Function.update_of_ne hEq, ComOTSimState.setBank, ComOTSimState.setRecv,
        ComOTSimState.setSender, ComOTSimState.openSlot, hH2, hH1,
        Function.update_of_ne hNeP, Function.update_of_ne hNeP.symm,
        Function.update_of_ne hNb1, Function.update_of_ne hNb2, j, k, decodePair, cBit] using hODB',
      by simpa [Function.update_of_ne hEq, ComOTSimState.setBank, ComOTSimState.setRecv,
        ComOTSimState.setSender, ComOTSimState.openSlot, hH2, hH1,
        Function.update_of_ne hNeP, Function.update_of_ne hNeP.symm,
        Function.update_of_ne hNy1, Function.update_of_ne hNy2, j, k, decodePair, cBit] using hODY',
      bAud',
      by simpa [Function.update_of_ne hEq, ComOTSimState.setBank, ComOTSimState.setRecv,
        ComOTSimState.setSender, ComOTSimState.openSlot, hH2, hH1,
        Function.update_of_ne hNeP, Function.update_of_ne hNeP.symm,
        Function.update_of_ne hNb1, Function.update_of_ne hNb2, j, k, decodePair, cBit] using hOB',
      by simpa [Function.update_of_ne hEq, ComOTSimState.setBank, ComOTSimState.setRecv,
        ComOTSimState.setSender, ComOTSimState.openSlot, hH2, hH1,
        Function.update_of_ne hNeP, Function.update_of_ne hNeP.symm,
        Function.update_of_ne hNy1, Function.update_of_ne hNy2,
        hAB1Ne _ _ (Or.inl hNR), hAB0Ne _ _ (Or.inl hNR), j, k, decodePair, cBit] using hOY'⟩

private theorem honest_auditVerify_loop {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sF0 : ComOTState} (cRBits cSBits : ℕ → Bool) :
    let dS : SimSenderData := { slot0, slot1, slotOut, cRBits, cSBits }
    let dR : SimRecvData := { slotC, slotOut, cRBits, cSBits }
    let Inv (n : ℕ) (_ : Unit) (st : ComOTSimState × ComOTState) : Prop :=
      st.2 = sF0 ∧ HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut st.1 ∧
      st.1.simSender sender otId =
        (if n < numPairs κ then .auditVerify dS n else .waitDelta dS 0) ∧
      st.1.simRecv sender otId = .stage1Init dR ∧
      (∀ idx' < numPairs κ,
        let j' := (decodePair κ idx').1
        let k' := (decodePair κ idx').2
        let cBit' := cSBits idx' ^^ cRBits idx'
        let rIdx' := rotIdx κ j' k' cBit'
        (st.1.simHCom.hcom.bank (1 - sender)).openDelivered
          [bSlot (cap κ) κ otId j' k' cBit'] = true ∧
        (st.1.simHCom.hcom.bank (1 - sender)).openDelivered
          [ySlot (cap κ) κ otId j' k' cBit'] = true ∧
        ∃ bAud,
          (st.1.simHCom.hcom.bank (1 - sender)).opened
            [bSlot (cap κ) κ otId j' k' cBit'] = some bAud ∧
          (st.1.simHCom.hcom.bank (1 - sender)).opened
            [ySlot (cap κ) κ otId j' k' cBit'] =
              some ((st.1.simABits sender otId rIdx' bAud).getD false))
    SupportHoare (IdealExec cap otCap κ) (Inv 0 ()) (envAuditVerify κ sender otId)
      (Inv (numPairs κ)) := by
  intro dS dR Inv
  unfold envAuditVerify
  refine SupportHoare.envLoop Inv fun idx hidx _ =>
    SupportHoare.of_execPost fun sS sF ⟨hF, hS, hPhS, hPhR, hAll⟩ => ?_
  dsimp only at hF hS hPhS hPhR hAll
  simp only [hidx, ↓reduceIte] at hPhS
  obtain ⟨hODB, hODY, bAud, hOB, hOY⟩ := hAll idx hidx
  refine ExecPost.bind_senderStep fun _ s1 sF1 hy0 => ?_
  unfold simHandleSenderStep at hy0
  have hy1 := mem_support_simSyncOT_bind hy0 hS.annS hS.annR
  simp only [hPhS, hS.sNotAbR, Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    dS, hODB, hODY, Bool.and_self, hOB, hOY, beq_self_eq_true, ProbOracleComp.runWith_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hy1
  rcases hy1 with ⟨⟨_, rfl⟩, rfl⟩
  exact ExecPost.ret ⟨hF, hS.of_setSender, by simp [ComOTSimState.setSender, dS],
    hPhR, hAll⟩

/-! ### Phase 4: Stage-1 offset openings (`envStage1`) & Stage-2 alignment (`envOpenAlign`) -/

private theorem honest_stage1 {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sF0 : ComOTState}
    (hOut : slotOut < cap κ) (hNumPairsPos : 0 < numPairs κ) (cRBits cSBits : ℕ → Bool) :
    let dS0 : SimSenderData := { slot0, slot1, slotOut, cRBits, cSBits }
    let dR0 : SimRecvData := { slotC, slotOut, cRBits, cSBits }
    let Inv (n : ℕ) (deltaBits : ℕ → Bool) (st : ComOTSimState × ComOTState) : Prop :=
      st.2 = sF0 ∧ HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut st.1 ∧
      let dS : SimSenderData := { slot0, slot1, slotOut, cRBits, cSBits, deltaBits }
      let dR : SimRecvData := { slotC, slotOut, cRBits, cSBits, deltaBits }
      st.1.simSender sender otId =
        (if n < numPairs κ then .waitDelta dS n
         else if 1 < majWidth κ then .openAlign dS 1 else .verifyZ dS 0) ∧
      st.1.simRecv sender otId = (if n < numPairs κ then .stage1Delta dR n else .stage2Z dR 0)
    SupportHoare (IdealExec cap otCap κ)
      (fun st => st.2 = sF0 ∧ HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut st.1 ∧
        st.1.simSender sender otId = .waitDelta dS0 0 ∧
        st.1.simRecv sender otId = .stage1Init dR0)
      (envStage1 (cap κ) κ sender otId cRBits cSBits) (Inv (numPairs κ)) := by
  intro dS0 dR0 Inv
  have huGe : ¬(uSlot (cap κ) κ otId < cap κ) := by unfold uSlot otBase; omega
  have hLoop : SupportHoare (IdealExec cap otCap κ) (Inv 0 (fun (_ : ℕ) => false))
      (envLoop (numPairs κ) (fun (_ : ℕ) => false) fun idx acc => do
        let j := (decodePair κ idx).1
        let k := (decodePair κ idx).2
        let sSide := !(cSBits idx ^^ cRBits idx)
        let ld := [bSlot (cap κ) κ otId j k sSide, uSlot (cap κ) κ otId]
        let _ ← envOuter (.recvStep sender otId)
        let deltaVal ← envReadOpen (1 - sender) ld
        let _ ← envHCom (.hcom ⟨1 - sender, .deliverOpen ld⟩)
        let _ ← envOuter (.senderStep sender otId)
        return Function.update acc idx deltaVal)
      (Inv (numPairs κ)) := by
    refine SupportHoare.envLoop Inv fun idx hidx acc =>
      SupportHoare.of_execPost fun sS sF ⟨hF, hS, hPhS, hPhR⟩ => ?_
    dsimp only at hF hS hPhS hPhR
    simp only [hidx, ↓reduceIte] at hPhS hPhR
    let j := (decodePair κ idx).1; let k := (decodePair κ idx).2
    let sSide := !(cSBits idx ^^ cRBits idx)
    let ld := [bSlot (cap κ) κ otId j k sSide, uSlot (cap κ) κ otId]
    have hldNU : ld.all (· < cap κ) = false := by simp [ld, bSlot, otBase]; omega
    refine ExecPost.bind_recvStep fun _ s1 sF1 hy0 => ?_
    unfold simHandleRecvStep at hy0
    have hy1 := mem_support_simSyncOT_bind hy0 hS.annS hS.annR
    simp only [hPhR] at hy1
    obtain ⟨dv, _, hy2⟩ := mem_support_runWith_sample_bind hy1
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy2
    rcases hy2 with ⟨⟨_, rfl⟩, rfl⟩
    have hS1 := hS.of_openSlot (1 - sender) ld dv
    refine ExecPost.bind_readOpen_scratch dv hldNU
      (by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank])
      ?_
    refine ExecPost.bind_deliverOpen_scratch hldNU hS1.of_setRecv.sNotAbR
      (by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank])
      fun _ => ?_
    refine ExecPost.bind_senderStep fun _ s3 sF3 hs0 => ?_
    unfold simHandleSenderStep at hs0
    have hs1 := mem_support_simSyncOT_bind hs0
      (hS1.of_setRecv.of_deliverOpen (1 - sender) ld).annS
      (hS1.of_setRecv.of_deliverOpen (1 - sender) ld).annR
    simp only [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.openSlot,
      Function.update_self, hPhS, hS.sNotAbR, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hs1
    rcases hs1 with ⟨⟨_, rfl⟩, rfl⟩
    exact ExecPost.ret ⟨hF,
      (hS1.of_deliverOpen (1 - sender) ld).congr
        (by simp [ComOTSimState.setSender, ComOTSimState.setBank,
          ComOTSimState.openSlot, ld, sSide, j, k, hS.sNotAbR])
        (by simp [ComOTSimState.setSender, ComOTSimState.setBank,
          ComOTSimState.openSlot])
        (by simp [ComOTSimState.setSender, ComOTSimState.setBank,
          ComOTSimState.openSlot]),
      by simp [ComOTSimState.setSender],
      by simp [ComOTSimState.setSender]⟩
  refine SupportHoare.of_execPost fun sS sF ⟨hF, hS, hPhS, hPhR⟩ => ?_
  dsimp only at hF hS hPhS hPhR
  unfold envStage1
  refine ExecPost.bind_recvStep fun _ s1 sF1 hy0 => ?_
  unfold simHandleRecvStep at hy0
  have hy1 := mem_support_simSyncOT_bind hy0 hS.annS hS.annR
  simp only [hPhR, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy1
  rcases hy1 with ⟨⟨_, rfl⟩, rfl⟩
  have hS1 := hS.of_commitScratch (1 - sender) (uSlot (cap κ) κ otId) (by omega) false
  refine ExecPost.bind_deliverCommit_scratch huGe hS1.of_setRecv.sNotAbR
    (by simp [ComOTSimState.setRecv, ComOTSimState.commitSlot, ComOTSimState.setBank]) fun _ => ?_
  intro st hEq x hx
  subst hEq
  exact hLoop _ ⟨hF, hS1.of_setRecv.of_deliverCommit (1 - sender) (uSlot (cap κ) κ otId),
    by simp [hNumPairsPos, ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.commitSlot,
      hPhS, dS0],
    by simp [hNumPairsPos, ComOTSimState.setBank, ComOTSimState.setRecv, dR0]⟩ x hx

private theorem alignList_ne_branch (c κ otId : ℕ) (surv delta : ℕ → ℕ → Bool) (j : ℕ) :
    alignList c κ otId surv delta false j ≠ alignList c κ otId surv delta true j := by
  intro h
  have hhd := congrArg List.head? h
  have hrange : List.range (privRep κ) = 0 :: (List.range (privRep κ - 1)).map Nat.succ := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (privRep_pos κ))
    rw [hn, List.range_succ_eq_map]; simp
  simp only [alignList, blockASlots, hrange, List.map_cons, List.cons_append, List.head?_cons,
    Option.some.injEq] at hhd
  unfold aSlot a0Slot a1Slot at hhd
  cases hd : delta j 0 <;> simp [hd] at hhd

private theorem alignList_ne_block (c κ otId : ℕ) (surv delta : ℕ → ℕ → Bool)
    {b1 b2 : Bool} {j1 j2 : ℕ} (hne : j1 ≠ j2) :
    alignList c κ otId surv delta b1 j1 ≠ alignList c κ otId surv delta b2 j2 := by
  intro h
  have hlen : 0 < privRep κ := privRep_pos κ
  have hhd := congrArg List.head? h
  have hrange : List.range (privRep κ) = 0 :: (List.range (privRep κ - 1)).map Nat.succ := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen)
    rw [hn, List.range_succ_eq_map]; simp
  simp only [alignList, blockASlots, hrange, List.map_cons, List.cons_append, List.head?_cons,
    Option.some.injEq] at hhd
  have hEqR : rotIdx κ j1 0 (surv j1 0) = rotIdx κ j2 0 (surv j2 0) := by
    unfold aSlot a0Slot a1Slot at hhd; split_ifs at hhd <;> omega
  have hP : pairIdx κ j1 0 = pairIdx κ j2 0 := by
    unfold rotIdx at hEqR
    cases h1 : surv j1 0 <;> cases h2 : surv j2 0 <;>
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at hEqR <;> omega
  unfold pairIdx at hP
  exact hne (Nat.eq_of_mul_eq_mul_right hlen (by omega))

private theorem honest_openAlign_loop {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sF0 : ComOTState}
    (cRBits cSBits deltaBits : ℕ → Bool) :
    let surv := survSide κ cSBits cRBits
    let delta := fun j' k' => deltaBits (pairIdx κ j' k')
    let Inv (t : ℕ) (_ : Unit) (st : ComOTSimState × ComOTState) : Prop :=
      st.2 = sF0 ∧ HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut st.1 ∧
      ∃ align0 align1,
        align0 0 = false ∧ align1 0 = false ∧
        let dS : SimSenderData :=
          { slot0, slot1, slotOut, cRBits, cSBits, deltaBits, align0, align1 }
        let dR : SimRecvData := { slotC, slotOut, cRBits, cSBits, deltaBits }
        st.1.simSender sender otId =
          (if t + 1 < majWidth κ then .openAlign dS (t + 1) else .verifyZ dS 0) ∧
        st.1.simRecv sender otId = .stage2Z dR 0 ∧
        (∀ j', 1 ≤ j' → j' < t + 1 →
          (st.1.simHCom.hcom.bank sender).openDelivered
            (alignList (cap κ) κ otId surv delta false j') = true ∧
          (st.1.simHCom.hcom.bank sender).openDelivered
            (alignList (cap κ) κ otId surv delta true j') = true ∧
          (st.1.simHCom.hcom.bank sender).opened
            (alignList (cap κ) κ otId surv delta false j') = some (align0 j') ∧
          (st.1.simHCom.hcom.bank sender).opened
            (alignList (cap κ) κ otId surv delta true j') = some (align1 j'))
    SupportHoare (IdealExec cap otCap κ) (Inv 0 ())
      (envOpenAlign (cap κ) κ sender otId surv delta) (Inv (majWidth κ - 1)) := by
  intro surv delta Inv
  unfold envOpenAlign
  refine SupportHoare.envLoop Inv fun t ht _ =>
    SupportHoare.of_execPost fun sS sF ⟨hF, hS, a0, a1, ha00, ha10, hPhS, hPhR, hPrev⟩ => ?_
  dsimp only at hF hS hPhS hPhR hPrev
  have hjLt : t + 1 < majWidth κ := by omega
  simp only [hjLt, ↓reduceIte] at hPhS
  let j := t + 1
  have hNeBr := alignList_ne_branch (cap κ) κ otId surv delta j
  have hNU0 := alignList_not_user (cap κ) κ otId surv delta false j
  have hNU1 := alignList_not_user (cap κ) κ otId surv delta true j
  refine ExecPost.bind_senderStep fun _ s1 sF1 hy0 => ?_
  unfold simHandleSenderStep at hy0
  have hy1 := mem_support_simSyncOT_bind hy0 hS.annS hS.annR
  simp only [hPhS, Finset.notMem_empty, ↓reduceIte, bind_assoc, pure_bind] at hy1
  obtain ⟨d0, _, hy2⟩ := mem_support_runWith_sample_bind hy1
  obtain ⟨d1, _, hy3⟩ := mem_support_runWith_sample_bind hy2
  simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy3
  rcases hy3 with ⟨⟨_, rfl⟩, rfl⟩
  have hS1 := (hS.of_openSlot sender (alignList (cap κ) κ otId surv delta false j) d0).of_openSlot
    sender (alignList (cap κ) κ otId surv delta true j) d1
  refine ExecPost.bind_deliverOpen_scratch hNU0 hS1.of_setSender.sNotAbS
    (by simp [ComOTSimState.setSender, ComOTSimState.openSlot, ComOTSimState.setBank,
      Function.update_of_ne hNeBr, surv, delta, j]) fun _ => ?_
  refine ExecPost.bind_deliverOpen_scratch hNU1
    (hS1.of_setSender.of_deliverOpen sender (alignList (cap κ) κ otId surv delta false j)).sNotAbS
    (by simp [ComOTSimState.setBank, ComOTSimState.setSender, ComOTSimState.openSlot,
      surv, delta]) fun _ => ?_
  refine ExecPost.ret ⟨hF,
    (hS1.of_setSender.of_deliverOpen sender
      (alignList (cap κ) κ otId surv delta false j)).of_deliverOpen sender
      (alignList (cap κ) κ otId surv delta true j),
    Function.update a0 j d0, Function.update a1 j d1,
    by simp [j, ha00], by simp [j, ha10],
    by simp [ComOTSimState.setBank, ComOTSimState.setSender, j], hPhR, fun j' h1 hlt' => ?_⟩
  by_cases hEq : j' = j
  · subst hEq
    simp [ComOTSimState.setBank, ComOTSimState.setSender, ComOTSimState.openSlot,
      Function.update_of_ne hNeBr, surv, delta, j]
  · have hP := hPrev j' h1 (by omega)
    simpa [ComOTSimState.setBank, ComOTSimState.setSender, ComOTSimState.openSlot,
      Function.update_of_ne hEq,
      Function.update_of_ne (alignList_ne_block (cap κ) κ otId surv delta hEq),
      surv, delta, j] using hP

/-! ### Phase 5: Stage-2 majority inputs & circuit evaluation (`envStage2Z` + `envStage2Circ`) -/

private theorem honest_stage2Z_loop {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sF0 : ComOTState} (hOut : slotOut < cap κ)
    (cRBits cSBits deltaBits align0 align1 : ℕ → Bool)
    (ha00 : align0 0 = false) (ha10 : align1 0 = false) :
    let surv := survSide κ cSBits cRBits
    let delta := fun j' k' => deltaBits (pairIdx κ j' k')
    let dS : SimSenderData :=
      { slot0, slot1, slotOut, cRBits, cSBits, deltaBits, align0, align1 }
    let dR : SimRecvData := { slotC, slotOut, cRBits, cSBits, deltaBits }
    let Inv (n : ℕ) (_ : Unit) (st : ComOTSimState × ComOTState) : Prop :=
      st.2 = sF0 ∧ HonestSim cap otCap κ sender otId slot0 slot1 slotC slotOut st.1 ∧
      st.1.simSender sender otId = (if n < majWidth κ then .verifyZ dS n else .verifyCirc dS 0) ∧
      st.1.simRecv sender otId = (if n < majWidth κ then .stage2Z dR n else .stage2Circ dR 0) ∧
      (∀ j', 1 ≤ j' → j' < majWidth κ →
        (st.1.simHCom.hcom.bank sender).openDelivered
          (alignList (cap κ) κ otId surv delta false j') = true ∧
        (st.1.simHCom.hcom.bank sender).openDelivered
          (alignList (cap κ) κ otId surv delta true j') = true ∧
        (st.1.simHCom.hcom.bank sender).opened
          (alignList (cap κ) κ otId surv delta false j') = some (align0 j') ∧
        (st.1.simHCom.hcom.bank sender).opened
          (alignList (cap κ) κ otId surv delta true j') = some (align1 j'))
    SupportHoare (IdealExec cap otCap κ) (Inv 0 ())
      (envStage2Z (cap κ) κ sender otId surv delta) (Inv (majWidth κ)) := by
  intro surv delta dS dR Inv
  unfold envStage2Z
  refine SupportHoare.envLoop Inv fun j hj _ =>
    SupportHoare.of_execPost fun sS sF ⟨hF, hS, hPhS, hPhR, hAl⟩ => ?_
  dsimp only at hF hS hPhS hPhR hAl
  simp only [hj, ↓reduceIte] at hPhS hPhR
  have hzGe : ¬(zSlot (cap κ) κ otId j < cap κ) := by unfold zSlot otBase; omega
  have hStep : ∀ (d0 d1 : Bool) (hd0 : d0 = align0 j) (hd1 : d1 = align1 j),
      ExecPost cap otCap κ sS sF (do
        let _ ← envOuter (.recvStep sender otId)
        let _ ← envHCom (.hcom ⟨1 - sender, .deliverCommit (zSlot (cap κ) κ otId j)⟩)
        let _ ← envHCom
          (.hcom ⟨1 - sender, .deliverOpen (zCheckList (cap κ) κ otId (surv j) j d0 d1)⟩)
        let _ ← envOuter (.senderStep sender otId)
        return ()) (Inv (j + 1)) := by
    intro d0 d1 hd0 hd1
    subst hd0 hd1
    refine ExecPost.bind_recvStep fun out s1 sF1 hy0 => ?_
    unfold simHandleRecvStep at hy0
    have hy1 := mem_support_simSyncOT_bind hy0 hS.annS hS.annR
    have hRStep : s1 = ((sS.commitSlot (1 - sender) (zSlot (cap κ) κ otId j) false).openSlot
        (1 - sender) (zCheckList (cap κ) κ otId (surv j) j (align0 j) (align1 j))
        (align0 j)).setRecv
        sender otId (if j + 1 < majWidth κ then .stage2Z dR (j + 1) else .stage2Circ dR 0) ∧
        sF1 = sF := by
      by_cases hj0 : j = 0
      · subst hj0
        simp only [hPhR, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hy1
        simpa only [ha00, ha10, surv, dR] using ⟨hy1.1.2, hy1.2⟩
      · have hA := hAl j (by omega) hj
        simp only [hPhR, hj0, hS.sNotAbS, Bool.and_false, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte, dR, surv, delta, hA.1, hA.2.1, Bool.and_self, hA.2.2.1, hA.2.2.2,
          ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy1
        exact ⟨hy1.1.2, hy1.2⟩
    rcases hRStep with ⟨rfl, rfl⟩
    have hS1 := (hS.of_commitScratch (1 - sender) (zSlot (cap κ) κ otId j) (by omega)
      false).of_openSlot (1 - sender) (zCheckList (cap κ) κ otId (surv j) j (align0 j) (align1 j))
      (align0 j)
    refine ExecPost.bind_deliverCommit_scratch hzGe hS1.of_setRecv.sNotAbR
      (by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
        ComOTSimState.setBank]) fun _ => ?_
    refine ExecPost.bind_deliverOpen_scratch (zCheckList_not_user (cap κ) κ otId (surv j) j _ _)
      (hS1.of_setRecv.of_deliverCommit (1 - sender) (zSlot (cap κ) κ otId j)).sNotAbR
      (by simp [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot]) fun _ => ?_
    refine ExecPost.bind_senderStep fun _ s3 sF3 hs0 => ?_
    unfold simHandleSenderStep at hs0
    have hs1 := mem_support_simSyncOT_bind hs0
      ((hS1.of_setRecv.of_deliverCommit (1 - sender) (zSlot (cap κ) κ otId j)).of_deliverOpen
        (1 - sender) (zCheckList (cap κ) κ otId (surv j) j (align0 j) (align1 j))).annS
      ((hS1.of_setRecv.of_deliverCommit (1 - sender) (zSlot (cap κ) κ otId j)).of_deliverOpen
        (1 - sender) (zCheckList (cap κ) κ otId (surv j) j (align0 j) (align1 j))).annR
    simp only [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.openSlot,
      ComOTSimState.commitSlot, Function.update_self, hPhS, hS.sNotAbR, Bool.and_false,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.and_self, dS, surv, beq_self_eq_true,
      ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hs1
    rcases hs1 with ⟨⟨_, rfl⟩, rfl⟩
    exact ExecPost.ret ⟨hF,
      ((hS1.of_deliverCommit (1 - sender) (zSlot (cap κ) κ otId j)).of_deliverOpen
        (1 - sender) (zCheckList (cap κ) κ otId (surv j) j (align0 j) (align1 j))).congr
        (by simp [ComOTSimState.setSender, ComOTSimState.setBank,
          ComOTSimState.openSlot, ComOTSimState.commitSlot, hS.sNotAbR, surv])
        (by simp [ComOTSimState.setSender, ComOTSimState.setBank,
          ComOTSimState.openSlot, ComOTSimState.commitSlot])
        (by simp [ComOTSimState.setSender, ComOTSimState.setBank,
          ComOTSimState.openSlot, ComOTSimState.commitSlot]),
      by simp [ComOTSimState.setSender, dS],
      by simp [ComOTSimState.setSender],
      fun j' h1 hlt' => by
        simpa [ComOTSimState.setSender, ComOTSimState.setBank, ComOTSimState.setRecv,
          ComOTSimState.openSlot, ComOTSimState.commitSlot,
          Function.update_of_ne (show sender ≠ 1 - sender by omega)] using hAl j' h1 hlt'⟩
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte, pure_bind]
    exact hStep false false ha00.symm ha10.symm
  · simp only [hj0, ↓reduceIte, pure_bind]
    have hA := hAl j (by omega) hj
    refine ExecPost.bind_readOpen_scratch (align0 j)
      (alignList_not_user (cap κ) κ otId surv delta false j) hA.2.2.1 ?_
    refine ExecPost.bind_readOpen_scratch (align1 j)
      (alignList_not_user (cap κ) κ otId surv delta true j) hA.2.2.2 ?_
    exact hStep (align0 j) (align1 j) rfl rfl

private theorem honest_stage2Circ_loop {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sF0 : ComOTState} (hOut : slotOut < cap κ)
    (dS : SimSenderData) (dR : SimRecvData) :
    let Inv (n : ℕ) (_ : Unit) (st : ComOTSimState × ComOTState) : Prop :=
      st.2 = sF0 ∧
      (st.1.simHCom.hcom.bank sender).aborted = false ∧
      (st.1.simHCom.hcom.bank (1 - sender)).aborted = false ∧
      (st.1.simHCom.hcom.bank sender).comDelivered slot0 = true ∧
      (st.1.simHCom.hcom.bank sender).comDelivered slot1 = true ∧
      (st.1.simHCom.hcom.bank (1 - sender)).comDelivered slotC = true ∧
      (st.1.simHCom.hcom.bank (1 - sender)).bits slotOut = none ∧
      st.1.simSenderAnn sender otId = some ⟨slot0, slot1, slotOut⟩ ∧
      st.1.simRecvAnn sender otId = some ⟨slotC, slotOut⟩ ∧
      (∀ g', n ≤ g' → g' < (majCircuit κ).gates.length →
        st.1.simHCom.andSlots (1 - sender) (majWireSlot (cap κ) κ otId (majWidth κ + g')) = .idle) ∧
      st.1.simSender sender otId =
        (if n < (majCircuit κ).gates.length then .verifyCirc dS n else .waitD dS) ∧
      st.1.simRecv sender otId =
        (if n < (majCircuit κ).gates.length then .stage2Circ dR n else .stage6OpenD dR)
    SupportHoare (IdealExec cap otCap κ) (Inv 0 ()) (envStage2Circ (cap κ) κ sender otId)
      (Inv (majCircuit κ).gates.length) := by
  intro Inv
  unfold envStage2Circ
  refine SupportHoare.envLoop Inv fun g hg _ =>
    SupportHoare.of_execPost fun sS sF
      ⟨hF, hAbS, hAbR, hCD0, hCD1, hCDC, hOutN, hAS, hAR, hAndI, hPhS, hPhR⟩ => ?_
  dsimp only at hF hAbS hAbR hCD0 hCD1 hCDC hOutN hAS hAR hAndI hPhS hPhR
  simp only [hg, ↓reduceIte] at hPhS hPhR
  have hGet : (majCircuit κ).gates[g]? = some ((majCircuit κ).gates[g]'hg) :=
    List.getElem?_eq_getElem hg
  have hDstEq : ((majCircuit κ).gates[g]'hg).dst = majWidth κ + g :=
    ((majCircuit_wf κ).2.1 g hg).1
  cases hG : (majCircuit κ).gates[g]'hg with
  | xor dst srcs const =>
    have hDstGe : ¬(majWireSlot (cap κ) κ otId dst < cap κ) :=
      not_lt.mpr (majWireSlot_ge_cap (cap κ) κ otId dst)
    have hDstNeOut : majWireSlot (cap κ) κ otId dst ≠ slotOut := by
      have := majWireSlot_ge_cap (cap κ) κ otId dst; omega
    refine ExecPost.bind_recvStep fun _ s1 sF1 hy0 => ?_
    unfold simHandleRecvStep at hy0
    have hy1 := mem_support_simSyncOT_bind hy0 hAS hAR
    simp only [hPhR, hGet, hG, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hy1
    rcases hy1 with ⟨⟨_, rfl⟩, rfl⟩
    simp only [hGet, hG, MajGate.dst]
    refine ExecPost.bind_deliverCommit_scratch hDstGe
      (by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
        ComOTSimState.setBank, hAbR])
      (by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
        ComOTSimState.setBank]) fun _ => ?_
    refine ExecPost.bind_deliverOpen_scratch (circXorList_not_user (cap κ) κ otId dst srcs)
      (by simp [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot, hAbR])
      (by simp [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot]) fun _ => ?_
    refine ExecPost.bind_senderStep fun _ s3 sF3 hs0 => ?_
    unfold simHandleSenderStep at hs0
    have hs1 := mem_support_simSyncOT_bind hs0
      (sSub := ⟨slot0, slot1, slotOut⟩) (rSub := ⟨slotC, slotOut⟩)
      (by simp [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot, hAS])
      (by simp [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.openSlot,
        ComOTSimState.commitSlot, hAR])
    simp only [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.openSlot,
      ComOTSimState.commitSlot, Function.update_self, hPhS, hGet, hG, MajGate.dst, hAbR,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.and_self, beq_self_eq_true,
      ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hs1
    rcases hs1 with ⟨⟨_, rfl⟩, rfl⟩
    have hNeP : sender ≠ 1 - sender := by omega
    refine ExecPost.ret ⟨hF,
      by simp only [ComOTSimState.setSender]; update_simp using hAbS,
      by simp [ComOTSimState.setSender],
      by simp only [ComOTSimState.setSender]; update_simp using hCD0,
      by simp only [ComOTSimState.setSender]; update_simp using hCD1,
      by simp only [ComOTSimState.setSender, Function.update_self]
         by_cases hEq : slotC = majWireSlot (cap κ) κ otId dst <;> simp [hEq, hCDC],
      by simp only [ComOTSimState.setSender, Function.update_self]; update_simp using hOutN,
      by simp [ComOTSimState.setSender, hAS],
      by simp [ComOTSimState.setSender, hAR],
      fun g' hge hlt => hAndI g' (by omega) hlt,
      by simp [ComOTSimState.setSender],
      by simp [ComOTSimState.setSender]⟩
  | and dst a b =>
    have hDstA : dst = majWidth κ + g := by simpa [hG, MajGate.dst] using hDstEq
    have hDstGe : ¬(majWireSlot (cap κ) κ otId dst < cap κ) :=
      not_lt.mpr (majWireSlot_ge_cap (cap κ) κ otId dst)
    have hDstNeOut : majWireSlot (cap κ) κ otId dst ≠ slotOut := by
      have := majWireSlot_ge_cap (cap κ) κ otId dst; omega
    have hIdleG : sS.simHCom.andSlots (1 - sender) (majWireSlot (cap κ) κ otId dst) = .idle := by
      rw [hDstA]; exact hAndI g le_rfl hg
    have hGateNe : ∀ g', g + 1 ≤ g' →
        majWireSlot (cap κ) κ otId (majWidth κ + g') ≠ majWireSlot (cap κ) κ otId dst := by
      intro g' hge hEq; have := majWireSlot_inj hEq; omega
    refine ExecPost.bind_recvStep fun _ s1 sF1 hy0 => ?_
    unfold simHandleRecvStep at hy0
    have hy1 := mem_support_simSyncOT_bind hy0 hAS hAR
    simp only [hPhR, hGet, hG, MajGate.dst, ComOTSimState.commitSlot, ComOTSimState.setBank,
      hIdleG, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hy1
    rcases hy1 with ⟨⟨_, rfl⟩, rfl⟩
    simp only [hGet, hG, MajGate.dst]
    refine ExecPost.bind_deliverCommit_scratch hDstGe
      (by simp [ComOTSimState.setRecv, HComAndState.setAnd, hAbR])
      (by simp [ComOTSimState.setRecv, HComAndState.setAnd]) fun _ => ?_
    refine ExecPost.bind_deliverAnd_scratch hDstGe fun _ => ?_
    refine ExecPost.bind_senderStep fun _ s3 sF3 hs0 => ?_
    unfold simHandleSenderStep at hs0
    have hs1 := mem_support_simSyncOT_bind hs0
      (sSub := ⟨slot0, slot1, slotOut⟩) (rSub := ⟨slotC, slotOut⟩)
      (by simp [ComOTSimState.setBank, ComOTSimState.setRecv, HComAndState.setAnd, hAS])
      (by simp [ComOTSimState.setBank, ComOTSimState.setRecv, HComAndState.setAnd, hAR])
    simp only [HComAndState.stepBackdoor, HComAndState.setAnd, ComOTSimState.setBank,
      ComOTSimState.setRecv, Function.update_self, hPhS, hGet, hG, MajGate.dst, hAbR,
      Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decide_true, Bool.and_self,
      ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hs1
    rcases hs1 with ⟨⟨_, rfl⟩, rfl⟩
    have hNeP : sender ≠ 1 - sender := by omega
    refine ExecPost.ret ⟨hF,
      by simp only [ComOTSimState.setSender]; update_simp using hAbS,
      by simp [ComOTSimState.setSender],
      by simp only [ComOTSimState.setSender]; update_simp using hCD0,
      by simp only [ComOTSimState.setSender]; update_simp using hCD1,
      by simp only [ComOTSimState.setSender, Function.update_self]
         by_cases hEq : slotC = majWireSlot (cap κ) κ otId dst <;> simp [hEq, hCDC],
      by simp only [ComOTSimState.setSender, Function.update_self]; update_simp using hOutN,
      by simp [ComOTSimState.setSender, hAS],
      by simp [ComOTSimState.setSender, hAR],
      fun g' hge hlt => by
        simpa [ComOTSimState.setSender, HComAndState.stepBackdoor, HComAndState.setAnd,
          ComOTSimState.setBank, ComOTSimState.setRecv, hAbR,
          Function.update_of_ne (hGateNe g' hge)] using hAndI g' (by omega) hlt,
      by simp [ComOTSimState.setSender],
      by simp [ComOTSimState.setSender]⟩

/-! ### Phase 6: Stage-6 Beaver derandomization, final checks, and output opening -/

private theorem eOpenList_ne_branch (c κ otId slot0 slot1 : ℕ) (surv0 delta0 : ℕ → Bool)
    (dBit : Bool) :
    eOpenList c κ otId surv0 delta0 dBit slot0 ≠ eOpenList c κ otId surv0 delta0 (!dBit) slot1 := by
  intro h
  have hhd := congrArg List.head? h
  have hrange : List.range (privRep κ) = 0 :: (List.range (privRep κ - 1)).map Nat.succ := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (privRep_pos κ))
    rw [hn, List.range_succ_eq_map]; simp
  simp only [eOpenList, blockASlots, hrange, List.map_cons, List.cons_append, List.head?_cons,
    Option.some.injEq] at hhd
  unfold aSlot a0Slot a1Slot at hhd
  cases hd : delta0 0 <;> cases hb : dBit <;> simp [hd, hb] at hhd

private theorem honest_stage6_openDE {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {sF0 : ComOTState}
    (hC : slotC < cap κ) (cRBits cSBits deltaBits align0 align1 : ℕ → Bool) :
    let surv := survSide κ cSBits cRBits
    let delta := fun j' k' => deltaBits (pairIdx κ j' k')
    let dS : SimSenderData :=
      { slot0, slot1, slotOut, cRBits, cSBits, deltaBits, align0, align1 }
    let dR : SimRecvData := { slotC, slotOut, cRBits, cSBits, deltaBits }
    SupportHoare (IdealExec cap otCap κ)
      (fun st =>
        st.2 = sF0 ∧
        (st.1.simHCom.hcom.bank sender).aborted = false ∧
        (st.1.simHCom.hcom.bank (1 - sender)).aborted = false ∧
        (st.1.simHCom.hcom.bank sender).comDelivered slot0 = true ∧
        (st.1.simHCom.hcom.bank sender).comDelivered slot1 = true ∧
        (st.1.simHCom.hcom.bank (1 - sender)).comDelivered slotC = true ∧
        (st.1.simHCom.hcom.bank (1 - sender)).bits slotOut = none ∧
        st.1.simSenderAnn sender otId = some ⟨slot0, slot1, slotOut⟩ ∧
        st.1.simRecvAnn sender otId = some ⟨slotC, slotOut⟩ ∧
        st.1.simSender sender otId = .waitD dS ∧
        st.1.simRecv sender otId = .stage6OpenD dR)
      (envStage6OpenDE (cap κ) κ sender otId slot0 slot1 slotC (surv 0) (delta 0))
      (fun p st =>
        let le0 := eOpenList (cap κ) κ otId (surv 0) (delta 0) p.1 slot0
        let le1 := eOpenList (cap κ) κ otId (surv 0) (delta 0) (!p.1) slot1
        st.2 = sF0 ∧
        (st.1.simHCom.hcom.bank sender).aborted = false ∧
        (st.1.simHCom.hcom.bank (1 - sender)).aborted = false ∧
        (st.1.simHCom.hcom.bank sender).comDelivered slot0 = true ∧
        (st.1.simHCom.hcom.bank sender).comDelivered slot1 = true ∧
        (st.1.simHCom.hcom.bank (1 - sender)).bits slotOut = none ∧
        st.1.simSenderAnn sender otId = some ⟨slot0, slot1, slotOut⟩ ∧
        st.1.simRecvAnn sender otId = some ⟨slotC, slotOut⟩ ∧
        st.1.simSender sender otId = .waitFinal dS slotC p.2.1 p.2.2 ∧
        st.1.simRecv sender otId = .stage6Finish { dR with dBit := p.1 } ∧
        (st.1.simHCom.hcom.bank sender).opened le0 = some p.2.1 ∧
        (st.1.simHCom.hcom.bank sender).opened le1 = some p.2.2 ∧
        (st.1.simHCom.hcom.bank sender).openDelivered le0 = true ∧
        (st.1.simHCom.hcom.bank sender).openDelivered le1 = true) := by
  intro surv delta dS dR
  have hdNU := dOpenList_not_user (cap κ) κ otId slotC
  have hNeP : sender ≠ 1 - sender := by omega
  refine SupportHoare.of_execPost fun sS sF
      ⟨hF, hAbS, hAbR, hCD0, hCD1, hCDC, hOutN, hAS, hAR, hPhS, hPhR⟩ => ?_
  dsimp only at hF hAbS hAbR hCD0 hCD1 hCDC hOutN hAS hAR hPhS hPhR
  unfold envStage6OpenDE
  refine ExecPost.bind_recvStep fun _ s1 sF1 hy0 => ?_
  unfold simHandleRecvStep at hy0
  have hy1 := mem_support_simSyncOT_bind hy0 hAS hAR
  simp only [hPhR] at hy1
  obtain ⟨dBit, _, hy2⟩ := mem_support_runWith_sample_bind hy1
  simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy2
  rcases hy2 with ⟨⟨_, rfl⟩, rfl⟩
  refine ExecPost.bind_readOpen_scratch dBit hdNU
    (by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank, dR]) ?_
  refine ExecPost.bind_deliverOpen_scratch hdNU
    (by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank, hAbR])
    (by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.setBank, dR]) fun _ => ?_
  refine ExecPost.bind_deliverD fun _ s2 sF2 hw0 => ?_
  unfold simHandleDeliverD at hw0
  have hw1 := mem_support_simSyncOT_bind hw0
    (sSub := ⟨slot0, slot1, slotOut⟩) (rSub := ⟨slotC, slotOut⟩)
    (by simp [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.openSlot, hAS])
    (by simp [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.openSlot, hAR])
  simp only [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.openSlot,
    Function.update_self, hPhS, Finset.notMem_empty, ↓reduceIte, hAR, beq_self_eq_true, hC,
    decide_true, Bool.and_self, hAbR, Bool.and_false, Bool.or_self, Bool.false_eq_true, hCDC,
    dS, dR, bind_assoc, pure_bind] at hw1
  obtain ⟨e0, _, hw2⟩ := mem_support_runWith_sample_bind hw1
  obtain ⟨e1, _, hw3⟩ := mem_support_runWith_sample_bind hw2
  simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hw3
  rcases hw3 with ⟨⟨_, rfl⟩, rfl⟩
  dsimp only
  have hNeE := eOpenList_ne_branch (cap κ) κ otId slot0 slot1 (surv 0) (delta 0) dBit
  refine ExecPost.bind_readOpen_scratch e0
    (eOpenList_not_user (cap κ) κ otId (surv 0) (delta 0) dBit slot0)
    (by simp [ComOTSimState.setSender, Function.update_of_ne hNeE, surv, delta]) ?_
  refine ExecPost.bind_readOpen_scratch e1
    (eOpenList_not_user (cap κ) κ otId (surv 0) (delta 0) (!dBit) slot1)
    (by simp [ComOTSimState.setSender, surv, delta]) ?_
  refine ExecPost.bind_deliverOpen_scratch
    (eOpenList_not_user (cap κ) κ otId (surv 0) (delta 0) dBit slot0)
    (by simp [ComOTSimState.setSender, Function.update_of_ne hNeP, hAbS])
    (by simp [ComOTSimState.setSender, Function.update_of_ne hNeE, surv, delta]) fun _ => ?_
  refine ExecPost.bind_deliverOpen_scratch
    (eOpenList_not_user (cap κ) κ otId (surv 0) (delta 0) (!dBit) slot1)
    (by simp [ComOTSimState.setBank, ComOTSimState.setSender, Function.update_of_ne hNeP, hAbS])
    (by simp [ComOTSimState.setBank, ComOTSimState.setSender, surv, delta]) fun _ => ?_
  exact ExecPost.ret ⟨hF,
    by simp only [ComOTSimState.setBank, ComOTSimState.setSender, Function.update_self]
       update_simp using hAbS,
    by simp only [ComOTSimState.setBank, ComOTSimState.setSender]; update_simp,
    by simp only [ComOTSimState.setBank, ComOTSimState.setSender, Function.update_self]
       update_simp using hCD0,
    by simp only [ComOTSimState.setBank, ComOTSimState.setSender, Function.update_self]
       update_simp using hCD1,
    by simp only [ComOTSimState.setBank, ComOTSimState.setSender]; update_simp; simp [hOutN],
    by simp [ComOTSimState.setBank, ComOTSimState.setSender, hAS],
    by simp [ComOTSimState.setBank, ComOTSimState.setSender, hAR],
    by simp [ComOTSimState.setBank, ComOTSimState.setSender, dS],
    by simp [ComOTSimState.setBank, ComOTSimState.setSender, dR],
    by simp [ComOTSimState.setBank, ComOTSimState.setSender, Function.update_of_ne hNeE,
      surv, delta],
    by simp [ComOTSimState.setBank, ComOTSimState.setSender, surv, delta],
    by simp [ComOTSimState.setBank, ComOTSimState.setSender, Function.update_of_ne hNeE,
      surv, delta],
    by simp [ComOTSimState.setBank, ComOTSimState.setSender, surv, delta]⟩

private theorem honest_stage6_finish {cap otCap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2}
    {otId slot0 slot1 slotC slotOut : ℕ} {b0 b1 c dBit e0 e1 : Bool} {sF0 : ComOTState}
    (hot : otId < otCap κ) (h0 : slot0 < cap κ) (h1 : slot1 < cap κ)
    (hOut : slotOut < cap κ) (_hCO : slotC ≠ slotOut)
    (hId : HonestIdeal cap otCap κ sender otId slot0 slot1 slotC slotOut b0 b1 c sF0)
    (cRBits cSBits deltaBits align0 align1 : ℕ → Bool) :
    let surv := survSide κ cSBits cRBits
    let delta := fun j' k' => deltaBits (pairIdx κ j' k')
    let dS : SimSenderData :=
      { slot0, slot1, slotOut, cRBits, cSBits, deltaBits, align0, align1 }
    let dR : SimRecvData := { slotC, slotOut, cRBits, cSBits, deltaBits, dBit }
    let le0 := eOpenList (cap κ) κ otId (surv 0) (delta 0) dBit slot0
    let le1 := eOpenList (cap κ) κ otId (surv 0) (delta 0) (!dBit) slot1
    SupportHoare (IdealExec cap otCap κ)
      (fun st =>
        st.2 = sF0 ∧
        (st.1.simHCom.hcom.bank sender).aborted = false ∧
        (st.1.simHCom.hcom.bank (1 - sender)).aborted = false ∧
        (st.1.simHCom.hcom.bank sender).comDelivered slot0 = true ∧
        (st.1.simHCom.hcom.bank sender).comDelivered slot1 = true ∧
        (st.1.simHCom.hcom.bank (1 - sender)).bits slotOut = none ∧
        st.1.simSenderAnn sender otId = some ⟨slot0, slot1, slotOut⟩ ∧
        st.1.simRecvAnn sender otId = some ⟨slotC, slotOut⟩ ∧
        st.1.simSender sender otId = .waitFinal dS slotC e0 e1 ∧
        st.1.simRecv sender otId = .stage6Finish dR ∧
        (st.1.simHCom.hcom.bank sender).opened le0 = some e0 ∧
        (st.1.simHCom.hcom.bank sender).opened le1 = some e1 ∧
        (st.1.simHCom.hcom.bank sender).openDelivered le0 = true ∧
        (st.1.simHCom.hcom.bank sender).openDelivered le1 = true)
      (envStage6Finish (cap κ) κ sender otId slot0 slot1 slotC slotOut b0 b1 c e0 e1)
      (fun out _ => out = true) := by
  intro surv delta dS dR le0 le1
  have hNeP : sender ≠ 1 - sender := by omega
  let z := if c then b1 else b0
  refine SupportHoare.of_execPost fun sS sF
      ⟨hF, hAbS, hAbR, hCD0, hCD1, hOutN, hAS, hAR, hPhS, hPhR, hOE0, hOE1, hODE0, hODE1⟩ => ?_
  dsimp only at hF hAbS hAbR hCD0 hCD1 hOutN hAS hAR hPhS hPhR hOE0 hOE1 hODE0 hODE1
  subst hF
  unfold envStage6Finish
  refine ExecPost.bind_recvFinish fun _ s1 sF1 hw0 => ?_
  unfold simHandleRecvFinish at hw0
  have hw1 := mem_support_simSyncOT_bind hw0 hAS hAR
  simp only [hPhR, Finset.notMem_empty, ↓reduceIte, hAS, beq_self_eq_true, h0, h1, decide_true,
    Bool.and_self, hAbS, Bool.and_false, Bool.or_self, Bool.false_eq_true, hCD0, hCD1,
    dR, le0, le1, surv, delta, hODE0, hODE1, hOE0, hOE1, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, PMF.pure_bind] at hw1
  erw [ProbOracleComp.runWith_query] at hw1
  simp only [idealPureOracle, routedPure_inr, ComOTState.stepBackdoor, hId.otCapEq, hot,
    hId.rAbF, hId.rDelF, ComOTState.evalOT?, hId.sSub, hId.rSub, hId.bit0, hId.bit1, hId.bitC,
    decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, PMF.pure_bind] at hw1
  erw [ProbOracleComp.runWith_query] at hw1
  simp only [idealPureOracle, routedPure_inr, ComOTState.stepBackdoor, ComOTState.setOT,
    Function.update_self, hId.otCapEq, hot, hId.fCapR, hOut, decide_true, Bool.and_true,
    hId.bitOutNone, ↓reduceIte, PMF.pure_bind,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hw1
  rcases hw1 with ⟨⟨_, rfl⟩, rfl⟩
  refine ExecPost.bind_deliverCommit_user_synced hOut
    (by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
      ComOTSimState.setBank, hOutN])
    (by simp)
    (by simp [ComOTSimState.setRecv, ComOTSimState.openSlot, ComOTSimState.commitSlot,
      ComOTSimState.setBank, hOutN, hAbR])
    (by simp [hId.fNotAbR]) fun _ => ?_
  refine ExecPost.bind_deliverOpen_scratch
    (finalCheckList_not_user (cap κ) κ otId slotOut slotC e0 e1)
    (by simp [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.openSlot,
      ComOTSimState.commitSlot, hOutN, hAbR])
    (by simp [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.openSlot,
      ComOTSimState.commitSlot, hOutN]) fun _ => ?_
  refine ExecPost.bind_senderStep fun _ s3 sF3 hs0 => ?_
  unfold simHandleSenderStep at hs0
  have hs1 := mem_support_simSyncOT_bind hs0
    (sSub := ⟨slot0, slot1, slotOut⟩) (rSub := ⟨slotC, slotOut⟩)
    (by simp [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.openSlot,
      ComOTSimState.commitSlot, hOutN, hAS])
    (by simp [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.openSlot,
      ComOTSimState.commitSlot, hOutN, hAR])
  simp only [ComOTSimState.setBank, ComOTSimState.setRecv, ComOTSimState.openSlot,
    ComOTSimState.commitSlot, Function.update_self, hOutN, Option.isNone_none, hAbR,
    Bool.and_self, ↓reduceIte, hPhS, dS, Bool.and_false,
    Bool.or_self, Bool.false_eq_true, beq_self_eq_true] at hs1
  erw [ProbOracleComp.runWith_bind] at hs1
  erw [ProbOracleComp.runWith_query] at hs1
  simp only [idealPureOracle, routedPure_inr, ComOTState.stepBackdoor, ComOTState.setOT,
    Function.update_self, hot, hId.sAbF, hId.sDelF, decide_true, Bool.not_false,
    Bool.and_self, ↓reduceIte, PMF.pure_bind, ProbOracleComp.runWith_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hs1
  rcases hs1 with ⟨⟨_, rfl⟩, rfl⟩
  refine ExecPost.bind_party ?_
  refine ExecPost.bind_party ?_
  refine ExecPost.bind_party ?_
  refine ExecPost.bind_deliverOpen_user (v := z) (by simp [hOut])
    (by simp [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepSender, HComState.allCommitted,
      hId.fNotAbR, hNeP.symm])
    (by simp [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepSender, HComState.allCommitted,
      hId.fNotAbR, hNeP.symm, xorBits, z]) fun _ _ => ?_
  refine ExecPost.bind_party ?_
  refine ExecPost.ret ?_
  simp [ComOTState.stepInput, ComOTState.stepHComAnd, HComAndState.stepInput, HCom2State.stepInput,
    HComState.stepSender, HComState.stepReceiver, HComState.allCommitted,
    HComOutput.toAnd, HComAndOutput.toComOT, hId.fNotAbR,
    hNeP.symm, xorBits]

/-! ### Top-level honest-run completeness theorem -/

/-- Honest-run completeness of `comOTProtocol`: when `C = ∅`, for every `κ : ℕ`, direction
`sender : Fin 2`, in-range `otId < otCap κ`, distinct sender slots `slot0 ≠ slot1 < cap κ`,
distinct receiver slots `slotC ≠ slotOut < cap κ`, and input bits `b0, b1, c : Bool`, the honest
scheduling environment `comOTHonestEnv` succeeds with probability `1` (delivering `otSenderDone`,
`otRecvDone` with `z = if c then b1 else b0`, and a subsequent `openLin [slotOut]` opening to `z`).
-/
theorem eval_exec_comOTHonestEnv (cap otCap : ℕ → ℕ) (κ : ℕ) (sender : Fin 2)
    (otId slot0 slot1 slotC slotOut : ℕ) (b0 b1 c : Bool)
    (hot : otId < otCap κ) (h0 : slot0 < cap κ) (h1 : slot1 < cap κ)
    (hC : slotC < cap κ) (hOut : slotOut < cap κ)
    (h01 : slot0 ≠ slot1) (hCO : slotC ≠ slotOut) (zAux : List Bool) :
    (exec (comOTProtocol cap otCap) (dummyAdversary 2 _ _) ∅
      (comOTHonestEnv cap sender otId slot0 slot1 slotC slotOut b0 b1 c) κ zAux).eval =
      PMF.pure true := by
  rw [eval_exec_real_eq_ideal_empty]
  refine eval_run_eq_pure_of_hoare (IdealExec cap otCap κ)
    (s0 := (comOTSimInit (cap κ) (otCap κ) κ, ComOTState.init (cap κ) (otCap κ)))
    (by
      simp [IdealExec, execMachine, Machine.comp, liftAdversary, Machine.liftRight, comOTSim,
        corruptRouter, fComOT, IdealFunctionality.toProtocol, comOTSimInit, comOTExtCap,
        ProbComp.eval_pure]) ?_
  have hNumPairsPos : 0 < numPairs κ :=
    Nat.mul_pos (by unfold majWidth; omega) (privRep_pos κ)
  have hNumRotsPos : 0 < numRots κ := Nat.mul_pos (by norm_num) hNumPairsPos
  have hMajPos : 0 < majWidth κ := by unfold majWidth; omega
  have hGatesPos : 0 < (majCircuit κ).gates.length := by
    have h1 := List.countP_le_length (p := MajGate.isAnd) (l := (majCircuit κ).gates)
    rw [majCircuit_andCount] at h1
    have hBw : 0 < majBitWidth κ := by unfold majBitWidth; omega
    have hMul : 0 < majWidth κ * majBitWidth κ := Nat.mul_pos hMajPos hBw
    omega
  refine SupportHoare.of_execPost fun sS0 sF0 hInit => ?_
  unfold comOTHonestEnv
  refine ExecPost.bind_hoare (honest_setup hot h0 h1 hC hOut h01 hCO) hInit
    fun _ sS1 sF1 ⟨hId, hAbS, hAbR, hCD0, hCD1, hCDC, hOutN, hAS, hAR, hPS, hPR, hAndI, hFOT⟩ => ?_
  dsimp only at hId hAbS hAbR hCD0 hCD1 hCDC hOutN hAS hAR hPS hPR hAndI hFOT
  refine ExecPost.bind_hoare (honest_rotChoose_loop hot hOut hId)
    ⟨rfl, hAbS, hAbR, hCD0, hCD1, hCDC, hOutN, hAndI, by simp [hAS, hAR, hPS, hPR],
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => by simp [hFOT]⟩
    fun _ sS2 sF2 ⟨hF2, hAbS2, hAbR2, hCD02, hCD12, hCDC2, hOutN2, hAndI2, hPh2, hPrev2, _⟩ => ?_
  dsimp only at hF2 hAbS2 hAbR2 hCD02 hCD12 hCDC2 hOutN2 hAndI2 hPh2 hPrev2
  simp only [Nat.ne_of_gt hNumRotsPos, lt_irrefl, ↓reduceIte] at hPh2
  refine ExecPost.bind_hoare (honest_rotRecv_loop (sF0 := sF1) hOut)
    ⟨hF2, ⟨hAbS2, hAbR2, hCD02, hCD12, hCDC2, hOutN2, hPh2.1, hPh2.2.1, hAndI2⟩,
      by simp [hNumRotsPos, hPh2.2.2.1], by simp [hNumRotsPos, hPh2.2.2.2], hPrev2⟩
    fun _ sS3 sF3 ⟨hF3, hS3, hPhS3, hPhR3, _⟩ => ?_
  dsimp only at hF3 hS3 hPhS3 hPhR3
  simp only [lt_irrefl, ↓reduceIte] at hPhS3 hPhR3
  refine ExecPost.bind_hoare (honest_coinCommit_loop (sF0 := sF1) hOut)
    ⟨hF3, hS3, by simp [hNumPairsPos, hPhS3], by simp [hNumPairsPos, hPhR3]⟩
    fun _ sS4 sF4 ⟨hF4, hS4, hPhS4, hPhR4⟩ => ?_
  dsimp only at hF4 hS4 hPhS4 hPhR4
  simp only [lt_irrefl, ↓reduceIte] at hPhS4 hPhR4
  refine ExecPost.bind_hoare (honest_coinSend_loop (sF0 := sF1))
    ⟨hF4, hS4, by simp [hNumPairsPos, hPhS4], by simp [hNumPairsPos, hPhR4]⟩
    fun cRBits sS5 sF5 ⟨hF5, hS5, hPhS5, hPhR5⟩ => ?_
  dsimp only at hF5 hS5 hPhS5 hPhR5
  simp only [lt_irrefl, ↓reduceIte] at hPhS5 hPhR5
  refine ExecPost.bind_hoare (honest_coinOpen_loop (sF0 := sF1) cRBits)
    ⟨hF5, hS5, by simp [hNumPairsPos, hPhS5], by simp [hNumPairsPos, hPhR5],
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
    fun cSBits sS6 sF6 ⟨hF6, hS6, hPhS6, hPhR6, hAll6⟩ => ?_
  dsimp only at hF6 hS6 hPhS6 hPhR6 hAll6
  simp only [lt_irrefl, ↓reduceIte] at hPhS6 hPhR6
  refine ExecPost.bind_hoare (honest_auditVerify_loop (sF0 := sF1) cRBits cSBits)
    ⟨hF6, hS6, by simp [hNumPairsPos, hPhS6], hPhR6, hAll6⟩
    fun _ sS7 sF7 ⟨hF7, hS7, hPhS7, hPhR7, _⟩ => ?_
  dsimp only at hF7 hS7 hPhS7 hPhR7
  simp only [lt_irrefl, ↓reduceIte] at hPhS7
  refine ExecPost.bind_hoare (honest_stage1 (sF0 := sF1) hOut hNumPairsPos cRBits cSBits)
    ⟨hF7, hS7, hPhS7, hPhR7⟩
    fun deltaBits sS8 sF8 ⟨hF8, hS8, hPhS8, hPhR8⟩ => ?_
  dsimp only at hF8 hS8 hPhS8 hPhR8
  simp only [lt_irrefl, ↓reduceIte] at hPhS8 hPhR8
  refine ExecPost.bind_hoare (honest_openAlign_loop (sF0 := sF1) cRBits cSBits deltaBits)
    ⟨hF8, hS8, fun _ => false, fun _ => false, rfl, rfl,
      hPhS8, hPhR8, fun _ h1 h2 => by omega⟩
    fun _ sS9 sF9 ⟨hF9, hS9, a0, a1, ha00, ha10, hPhS9, hPhR9, hAl9⟩ => ?_
  dsimp only at hF9 hS9 hPhS9 hPhR9 hAl9
  have hEqM : majWidth κ - 1 + 1 = majWidth κ := Nat.sub_add_cancel hMajPos
  rw [hEqM] at hPhS9 hAl9
  simp only [lt_irrefl, ↓reduceIte] at hPhS9
  refine ExecPost.bind_hoare
    (honest_stage2Z_loop (sF0 := sF1) hOut cRBits cSBits deltaBits a0 a1 ha00 ha10)
    ⟨hF9, hS9, by simp [hMajPos, hPhS9], by simp [hMajPos, hPhR9], hAl9⟩
    fun _ sS10 sF10 ⟨hF10, hS10, hPhS10, hPhR10, _⟩ => ?_
  dsimp only at hF10 hS10 hPhS10 hPhR10
  simp only [lt_irrefl, ↓reduceIte] at hPhS10 hPhR10
  refine ExecPost.bind_hoare
    (honest_stage2Circ_loop (sF0 := sF1) hOut
      { slot0, slot1, slotOut, cRBits, cSBits, deltaBits, align0 := a0, align1 := a1 }
      { slotC, slotOut, cRBits, cSBits, deltaBits })
    ⟨hF10, hS10.sNotAbS, hS10.sNotAbR, hS10.cd0, hS10.cd1, hS10.cdC, hS10.simOutNone,
      hS10.annS, hS10.annR, fun g' _ _ => hS10.andIdle _ (majWireSlot_ge_cap ..),
      by simp [hGatesPos, hPhS10], by simp [hGatesPos, hPhR10]⟩
    fun _ sS11 sF11 ⟨hF11, hAbS11, hAbR11, hCD011, hCD111, hCDC11, hOutN11, hAS11, hAR11, _,
      hPhS11, hPhR11⟩ => ?_
  dsimp only at hF11 hAbS11 hAbR11 hCD011 hCD111 hCDC11 hOutN11 hAS11 hAR11 hPhS11 hPhR11
  simp only [lt_irrefl, ↓reduceIte] at hPhS11 hPhR11
  refine ExecPost.bind_hoare (honest_stage6_openDE (sF0 := sF1) hC cRBits cSBits deltaBits a0 a1)
    ⟨hF11, hAbS11, hAbR11, hCD011, hCD111, hCDC11, hOutN11, hAS11, hAR11, hPhS11, hPhR11⟩
    fun ⟨dBit, e0, e1⟩ sS12 sF12 h12 => ?_
  intro st hEq x hx
  subst hEq
  exact honest_stage6_finish hot h0 h1 hOut hCO hId cRBits cSBits deltaBits a0 a1 _ h12 x hx

end Cslib.Crypto.Protocols.UC
