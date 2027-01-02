/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Unforgeability.Hybrids
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Ring

/-!
# VOLE-IHAT Unforgeability: Flat Game `G_2` and Extraction Hop (`G_2` to `G_3`)

Defines the unified 4-channel flat program (`def2FlatStep`, `def2ExtractProg`, `def2BranchGame`),
proves its pathwise invariants and query budgets (`def2FlatProg_inv`, `def2ExtractProg_costs`),
and reduces `romDef2StrongGame` to the three branch games (`def2Strong_le_of_branches`).
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleIHAT.Internal

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.AnonymousToken.VoleVitH
open Cslib.ProbOracleComp (OutputSatisfies outputSatisfies_bind outputSatisfies_bind_of
  outputSatisfies_simulateState outputSatisfies_simulateState_cost
  isCostBounded_bind_of_outputSatisfies isCostBounded_add_scale isCostBounded_simulate)
open scoped ENNReal NNReal

section AllBranches

variable {PK SK Target Preimage Key Prefix ComDigest Salt Context Challenge Nullifier Proof
  HQ HOut SimState : Type}

local notation "VParams" =>
  VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ HOut
local notation "VInst" => RedeemInstance PK Context Challenge Nullifier
local notation "VWit" => RedeemWitness Key Preimage ComDigest Salt
local notation "VSim" => ProbPrefixSim VInst Prefix Proof HQ HOut SimState
local notation "VVer" => VInst → Proof → OracleComp (fun _ : HQ => HOut) Bool
local notation "VAdv" =>
  RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ HOut
local notation "VOracles" => VoleOracles Key ComDigest Salt Context Target Nullifier
local notation "VTup" =>
  Def2Tuple (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof)
local notation "VHonEntry" =>
  Def2HonestRedeemEntry (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge
    Nullifier Proof)
local notation "VExt" =>
  VitHExtractor SimState VInst VWit Proof Key ComDigest Salt Context Target Nullifier
local notation "VG2St" =>
  Def2G2State SimState Prefix PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof
local notation "VQuery" =>
  HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof
local notation "VReply" =>
  (fun _ : HQ => HOut) ⊕ₒ
    romDef2Reply PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
local notation "VSimExtReply" =>
  simExtReply VInst Proof HQ HOut Key ComDigest Salt Context Target Nullifier

/-! ### Unified 4-Channel Flat Program, Branch Games, and Pathwise Budgets -/

/-- Flattened Game `G_2` state omitting prefix-guess and key-decoupling bookkeeping. -/
structure Def2FlatState (SimState PK SK Preimage Key ComDigest Salt Context Challenge
    Nullifier Proof : Type) where
  /-- Current simulator state. -/
  simState : SimState
  /-- Generated issuer key pairs. -/
  keys : List (IHAT.KeyPair PK SK)
  /-- Issued commitment records `(anchorIdx, pk, ctxIss, com)`. -/
  issuedComs : List (ℕ × PK × Context × ComDigest)
  /-- Honest-issue metadata `(pk, ctxIss)`. -/
  honMeta : List (PK × Context)
  /-- Log of accepted honest redemptions. -/
  honestLog : List (Def2HonestRedeemEntry (voleIhatTypes PK SK Preimage Key ComDigest Salt Context
    Challenge Nullifier Proof))

local notation "VFlatSt" =>
  Def2FlatState SimState PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof

/-- Unified 4-channel ROM query interface for flat Game `G_2`, Branch 1, Branch 2, and Phase A. -/
inductive FlatROQuery (Key ComDigest Salt Context : Type) (maxCtr qHon : ℕ) where
  | com (k : Key)
  | tag (c : ComDigest) (salt : Salt) (ctx : Context)
  | derive (k : Key) (ctx : Context) (ctr : Fin maxCtr)
  | nfHon (h : Fin qHon) (ctx : Context) (ctr : Fin maxCtr)

/-- Reply specification for `FlatROQuery`. -/
abbrev flatROReply (Key ComDigest Salt Context Target Nullifier : Type) (maxCtr qHon : ℕ) :
    FlatROQuery Key ComDigest Salt Context maxCtr qHon → Type
  | .com _ => ComDigest
  | .tag _ _ _ => Target
  | .derive _ _ _ => Nullifier
  | .nfHon _ _ _ => Nullifier

/-- Eager `ProbComp` evaluator for `FlatROQuery` from `(tbl, nfHon)`. -/
@[expose] def evalFlatRO {maxCtr qHon : ℕ}
    (tbl : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier) :
    (q : FlatROQuery Key ComDigest Salt Context maxCtr qHon) →
      ProbComp (flatROReply Key ComDigest Salt Context Target Nullifier maxCtr qHon q)
  | .com k => pure (tbl.com k)
  | .tag c salt ctx => pure (tbl.tag (c, salt, ctx))
  | .derive k ctx ctr => pure (tbl.deriveFin (k, ctx, ctr))
  | .nfHon h ctx ctr => pure (nfHon (h, ctx, ctr))

/-- Lift an `ExtQuery` computation into `FlatROQuery` (returning `default` for `ctr ≥ maxCtr`). -/
private def extToFlat [Inhabited Nullifier] {maxCtr qHon : ℕ} {α : Type}
    (prog : ProbOracleComp (extReply Key ComDigest Salt Context Target Nullifier) α) :
    ProbOracleComp (flatROReply Key ComDigest Salt Context Target Nullifier maxCtr qHon) α :=
  let spec := flatROReply Key ComDigest Salt Context Target Nullifier maxCtr qHon
  ProbOracleComp.simulate (fun q =>
    match q with
    | .com k => ProbOracleComp.query (spec := spec) (.com k)
    | .tag c salt ctx => ProbOracleComp.query (spec := spec) (.tag c salt ctx)
    | .derive k ctx ctr =>
      if hc : ctr < maxCtr then ProbOracleComp.query (spec := spec) (.derive k ctx ⟨ctr, hc⟩)
      else pure default) prog

/-- Sequentially run `Ext.extract` over `FlatROQuery` for every output tuple. -/
private def runExtAllFlat [Inhabited Nullifier] {maxCtr qHon : ℕ} (Ext : VExt) (simSt : SimState) :
    List VTup → ProbOracleComp (flatROReply Key ComDigest Salt Context Target Nullifier maxCtr qHon)
      (List (Option VWit))
  | [] => pure []
  | t :: rest => do
    let w? ← extToFlat
      (Ext.extract simSt ⟨t.policy, t.proof.1, t.ctxIss, t.ctxRed, t.chal, t.bound⟩ t.proof.2)
    let restW ← runExtAllFlat Ext simSt rest
    return w? :: restW

/-- Sequentially run `Ext.extract` against fixed `O : VoleOracles` for every output tuple. -/
@[expose] noncomputable def runExtAll (Ext : VExt) (O : VOracles) (simSt : SimState) :
    List VTup → ProbComp (List (Option VWit))
  | [] => pure []
  | t :: rest => do
    let evalExt : (q : ExtQuery Key ComDigest Salt Context) →
        ProbComp (extReply Key ComDigest Salt Context Target Nullifier q)
      | .com k => pure (O.com k)
      | .tag c salt ctx => pure (O.tag (c, salt, ctx))
      | .derive k ctx ctr => pure (O.derive (k, ctx, ctr))
    let w? ← (Ext.extract simSt ⟨t.policy, t.proof.1, t.ctxIss, t.ctxRed, t.chal, t.bound⟩
      t.proof.2).run evalExt
    let restW ← runExtAll Ext O simSt rest
    return w? :: restW

private lemma runExtAllFlat_eval_eq [Inhabited Nullifier] {maxCtr qHon : ℕ} (Ext : VExt)
    (tbl : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier) (simSt : SimState) (outs : List VTup) :
    ProbComp.eval ((runExtAllFlat Ext simSt outs).run (evalFlatRO tbl nfHon)) =
      ProbComp.eval (runExtAll Ext tbl.toVoleOracles simSt outs) := by
  induction outs with
  | nil => simp [runExtAllFlat, runExtAll]
  | cons t rest ih =>
    simp only [runExtAllFlat, runExtAll, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, ih, extToFlat, ProbOracleComp.run_simulate]
    refine congrArg (PMF.bind · _) (congrArg ProbComp.eval (congrArg (ProbOracleComp.run _)
      (funext fun eq => ?_)))
    cases eq with
    | com _ | tag _ _ _ => rfl
    | derive k ctx ctr =>
      dsimp only [VoleOracleTables.toVoleOracles]
      split_ifs <;> simp [evalFlatRO]

private lemma runExtAllFlat_length [Inhabited Nullifier] {maxCtr qHon : ℕ} (Ext : VExt)
    (simSt : SimState) (outs : List VTup) :
    OutputSatisfies (fun ws => ws.length = outs.length)
      (runExtAllFlat (maxCtr := maxCtr) (qHon := qHon) Ext simSt outs) := by
  induction outs with
  | nil => rfl
  | cons _ _ ih =>
    exact outputSatisfies_bind _ fun _ =>
      outputSatisfies_bind_of ih fun _ hr => congrArg Nat.succ hr

/-- Policy and show-bound well-formedness check across all output tuples. -/
private def allTuplesValid [DecidableEq PK] (p : VParams) (outs : List VTup) : Bool :=
  outs.all fun t =>
    validPolicyList p.validPK p.maxAnchorsCap t.policy && voleValidBound p.maxShowsCap t.bound

/-- Branch 1 event (honest-nullifier reuse) on `def2ExtractRun`. -/
@[expose] def def2Branch1Event (O : VOracles) (maxCtr : ℕ) :
    Set (List VTup × VFlatSt × List (Option VWit)) :=
  {x | let (outs, stA, ws) := x
    ∃ (t : VTup) (w : VWit), (t, some w) ∈ outs.zip ws ∧ w.ctr < maxCtr ∧
      O.derive (w.key, t.ctxRed, w.ctr) ∈ stA.honestLog.map Def2HonestRedeemEntry.nf}

/-- Branch 2 event (`Com` collision) on `def2ExtractRun`. -/
@[expose] def def2Branch2Event (O : VOracles) : Set (List VTup × VFlatSt × List (Option VWit)) :=
  {x | let (_, _, ws) := x
    ∃ (w₁ w₂ : VWit), some w₁ ∈ ws ∧ some w₂ ∈ ws ∧ w₁.key ≠ w₂.key ∧ O.com w₁.key = O.com w₂.key}

/-- Branch 3 event (unmatched salted-UOV forgery) on `def2ExtractRun`. -/
@[expose] def def2Branch3Event [DecidableEq PK] (p : VParams) (O : VOracles) :
    Set (List VTup × VFlatSt × List (Option VWit)) :=
  {x | let (outs, stA, ws) := x
    ∃ (t : VTup) (w : VWit) (a : ℕ) (ha : a < stA.keys.length)
      (hidx : w.anchorIdx < t.policy.length),
      (t, some w) ∈ outs.zip ws ∧ stA.keys[a].pk = t.policy[w.anchorIdx] ∧
      (∀ r ∈ stA.issuedComs, let (a', _, ctxIss', com') := r
        ¬ (a' = a ∧ ctxIss' = t.ctxIss ∧ com' = w.com)) ∧
      O.tag (w.com, w.salt, t.ctxIss) = p.sys.eval stA.keys[a].pk w.preimage}

section FlatOps

variable [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier]
  (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ HOut) (maxCtr qHon : ℕ)
  (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
    SimState)
  (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
    OracleComp (fun _ : HQ => HOut) Bool)

/-- Shared `honestRedeem` simulation tail for `def2FlatStep`. -/
@[expose] noncomputable def def2FlatRedeemTail (P : List PK) (ctxIss ctxRed : Context)
    (chal : Challenge) (Bd : ℕ) (st : VFlatSt) (nf : Nullifier) :
    ProbOracleComp (flatROReply Key ComDigest Salt Context Target Nullifier maxCtr qHon)
      (Option (Nullifier × Proof) × VFlatSt) := do
  let x : VInst := ⟨P, nf, ctxIss, ctxRed, chal, Bd⟩
  let (pf?, s₁) ← ProbOracleComp.sample ((sim.simP x).run st.simState)
  match pf? with
  | none => return (none, { st with simState := s₁ })
  | some pf => do
    let (ok, s₂) ← ProbOracleComp.sample (runVerifySimH sim vithVerify x pf s₁)
    let log' := if ok then ⟨P, ctxIss, ctxRed, chal, Bd, nf⟩ :: st.honestLog else st.honestLog
    return (some (nf, pf), { st with simState := s₂, honestLog := log' })

/-- Single query step of flattened Game `G_2` over `FlatROQuery`. -/
@[expose] noncomputable def def2FlatStep (q : VQuery) :
    StateT VFlatSt (ProbOracleComp (flatROReply Key ComDigest Salt Context Target Nullifier maxCtr
      qHon)) (VReply q) := fun st =>
  let spec := flatROReply Key ComDigest Salt Context Target Nullifier maxCtr qHon
  match q with
  | .inl hq => do
    let ((y, _), s') ← ProbOracleComp.sample ((sim.simH hq).run st.simState)
    return (y, { st with simState := s' })
  | .inr (.inl (.com k)) => do
    let c ← ProbOracleComp.query (spec := spec) (.com k)
    return (c, st)
  | .inr (.inl (.tag c salt ctx)) => do
    let t ← ProbOracleComp.query (spec := spec) (.tag c salt ctx)
    return (t, st)
  | .inr (.inl (.derive k ctx ctr)) =>
    if hc : ctr < maxCtr then do
      let nf ← ProbOracleComp.query (spec := spec) (.derive k ctx ⟨ctr, hc⟩)
      return (nf, st)
    else pure (default, st)
  | .inr (.inr .keyGen) => do
    let kp ← ProbOracleComp.sample p.sys.keyGen
    return (kp.1, { st with keys := st.keys ++ [⟨kp.1, kp.2⟩] })
  | .inr (.inr (.issue i ctxIss c)) =>
    match st.keys[i]? with
    | none => pure (none, st)
    | some kp => do
      let salt ← ProbOracleComp.sample (ProbComp.uniform Salt)
      let t ← ProbOracleComp.query (spec := spec) (.tag c salt ctxIss)
      let s? ← ProbOracleComp.sample (p.sys.invert kp.sk t)
      return (s?.map (salt, ·), { st with issuedComs := st.issuedComs ++ [(i, kp.pk, ctxIss, c)] })
  | .inr (.inr (.honestIssue i ctxIss)) =>
    match st.keys[i]? with
    | none => pure ((), st)
    | some kp => pure ((), { st with honMeta := st.honMeta ++ [(kp.pk, ctxIss)] })
  | .inr (.inr (.honestRedeem h P ctxRed chal Bd ctr)) =>
    match st.honMeta[h]? with
    | some (pk, ctxIss) =>
      if validPolicyList p.validPK p.maxAnchorsCap P && decide (pk ∈ P) &&
          voleValidBound p.maxShowsCap Bd && decide (ctr < Bd) then do
        let nf ←
          if hh : h < qHon then
            if hc : ctr < maxCtr then
              ProbOracleComp.query (spec := spec) (.nfHon ⟨h, hh⟩ ctxRed ⟨ctr, hc⟩)
            else pure default
          else pure default
        def2FlatRedeemTail maxCtr qHon sim vithVerify P ctxIss ctxRed chal Bd st nf
      else pure (none, st)
    | none => pure (none, st)

/-- Flattened Game `G_2` adversary run over `FlatROQuery`. -/
@[expose] noncomputable def def2FlatProg (A : VAdv) :
    ProbOracleComp (flatROReply Key ComDigest Salt Context Target Nullifier maxCtr qHon)
      (List VTup × VFlatSt) :=
  (ProbOracleComp.simulateState (def2FlatStep p maxCtr qHon sim vithVerify) A).run
    ⟨sim.init, [], [], [], []⟩

/-- Flattened Game `G_2` query handler obtained by evaluating `def2FlatStep` against `evalFlatRO`.
-/
@[expose] noncomputable def def2FlatHandler
    (tbl : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier) (q : VQuery) (st : VFlatSt) :
    PMF (VReply q × VFlatSt) :=
  ProbComp.eval (((def2FlatStep p maxCtr qHon sim vithVerify q).run st).run (evalFlatRO tbl nfHon))

lemma def2FlatProg_eval_eq
    (tbl : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier) (A : VAdv) :
    ProbComp.eval ((def2FlatProg p maxCtr qHon sim vithVerify A).run (evalFlatRO tbl nfHon)) =
      ProbOracleComp.runWith (def2FlatHandler p maxCtr qHon sim vithVerify tbl nfHon) A
        ⟨sim.init, [], [], [], []⟩ := by
  rw [def2FlatProg, ProbOracleComp.run_simulateState, ProbOracleComp.eval_runState]
  rfl

/-- Joint flat Game `G_2` + extraction program over `FlatROQuery`. -/
noncomputable def def2ExtractProg (Ext : VExt) (A : VAdv) :
    ProbOracleComp (flatROReply Key ComDigest Salt Context Target Nullifier maxCtr qHon)
      (List VTup × VFlatSt × List (Option VWit)) := do
  let (outs, stA) ← def2FlatProg p maxCtr qHon sim vithVerify A
  let ws ← runExtAllFlat Ext stA.simState outs
  return (outs, stA, ws)

/-- Joint flat Game `G_2` execution together with extracted witnesses. -/
@[expose] noncomputable def def2ExtractRun (Ext : VExt)
    (tbl : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier) (A : VAdv) :
    PMF (List VTup × VFlatSt × List (Option VWit)) :=
  ProbComp.eval ((def2ExtractProg p maxCtr qHon sim vithVerify Ext A).run (evalFlatRO tbl nfHon))

lemma def2ExtractProg_support_elim {Q S : Type} {R : Q → Type}
    (f : (q : FlatROQuery Key ComDigest Salt Context maxCtr qHon) →
      ProbOracleComp R (flatROReply Key ComDigest Salt Context Target Nullifier maxCtr qHon q))
    (h : (q : Q) → S → PMF (R q × S)) (Ext : VExt) (A : VAdv) {s₀ sE : S}
    {outs : List VTup} {stA : VFlatSt} {ws : List (Option VWit)} {P : Prop}
    (hm : ((outs, stA, ws), sE) ∈
      (ProbOracleComp.runWith h (ProbOracleComp.simulate f
        (def2ExtractProg p maxCtr qHon sim vithVerify Ext A)) s₀).support)
    (hk : ∀ (sA : S) (pr : ProbOracleComp R (List (Option VWit))),
      ((outs, stA), sA) ∈
        (ProbOracleComp.runWith h
          (ProbOracleComp.simulate f (def2FlatProg p maxCtr qHon sim vithVerify A)) s₀).support →
      (ws, sE) ∈ (ProbOracleComp.runWith h pr sA).support → P) : P := by
  supp_cases hm [def2ExtractProg, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
      ⟨⟨⟨outs', stA'⟩, sA⟩, hA, ⟨ws', sE'⟩, hE, ⟨rfl, rfl, rfl⟩, rfl⟩
  exact hk sA _ hA hE

lemma def2ExtractRun_eq_bind (Ext : VExt)
    (tbl : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier) (A : VAdv) :
    def2ExtractRun p maxCtr qHon sim vithVerify Ext tbl nfHon A =
      (ProbOracleComp.runWith (def2FlatHandler p maxCtr qHon sim vithVerify tbl nfHon) A
        ⟨sim.init, [], [], [], []⟩).bind fun (outs, stA) =>
          (ProbComp.eval (runExtAll Ext tbl.toVoleOracles stA.simState outs)).map fun ws =>
            (outs, stA, ws) := by
  simp only [def2ExtractRun, def2ExtractProg, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, def2FlatProg_eval_eq, runExtAllFlat_eval_eq, PMF.map,
    Function.comp_def]

section BranchGames

variable [Fintype Key] [DecidableEq Key] [Fintype ComDigest] [DecidableEq ComDigest]
  [Nonempty ComDigest] [DecidableEq Salt] [Fintype Context] [DecidableEq Context]
  [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier]
  (Ext : VitHExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
    (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target Nullifier)
  (A : RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
    Proof HQ HOut)

/-- Generic averaged branch game over `(tbl, nfHon)` for an event family `ev`. -/
@[expose] noncomputable def def2BranchGame
    (ev : VOracles → Set (List VTup × VFlatSt × List (Option VWit))) : Game :=
  (ProbComp.eval (sampleVoleOracles Key ComDigest Salt Context Target Nullifier maxCtr)).bind
    fun tbl =>
      (PMF.uniformOfFintype (Fin qHon × Context × Fin maxCtr → Nullifier)).bind fun nfHon =>
        (def2ExtractRun p maxCtr qHon sim vithVerify Ext tbl nfHon A).map fun x =>
          open Classical in decide (x ∈ ev tbl.toVoleOracles)

/-- Canonical game for Branch 1 (honest-nullifier reuse). -/
@[expose] noncomputable def def2Branch1Game : Game :=
  def2BranchGame p maxCtr qHon sim vithVerify Ext A (fun O => def2Branch1Event O maxCtr)

/-- Canonical game for Branch 2 (`Com` collision). -/
@[expose] noncomputable def def2Branch2Game : Game :=
  def2BranchGame p maxCtr qHon sim vithVerify Ext A def2Branch2Event

/-- Canonical game for Branch 3 (unmatched salted-UOV forgery). -/
@[expose] noncomputable def def2Branch3Game : Game :=
  def2BranchGame p maxCtr qHon sim vithVerify Ext A (def2Branch3Event p)

end BranchGames

/-- Pathwise invariant on `def2FlatProg`: output count, key count, and `issuedComs` indices. -/
lemma def2FlatProg_inv (B : RomDef2Budgets) (A : VAdv) (hB : RomDef2AdversaryBounded A B) :
    OutputSatisfies (fun x =>
      x.1.length ≤ B.kMax ∧ x.2.keys.length ≤ B.qKeyGen ∧
      ∀ i pk ctx c, (i, pk, ctx, c) ∈ x.2.issuedComs →
        i < x.2.keys.length ∧ x.2.keys[i]?.map IHAT.KeyPair.pk = some pk)
      (def2FlatProg p maxCtr B.qHon sim vithVerify A) := by
  let Inv (st : VFlatSt) (n : ℕ) : Prop :=
    st.keys.length + n ≤ B.qKeyGen ∧
    ∀ i pk ctx c, (i, pk, ctx, c) ∈ st.issuedComs →
      i < st.keys.length ∧ st.keys[i]?.map IHAT.KeyPair.pk = some pk
  have hStep : ∀ q st n, Inv st (n + romDef2KeyGenCost q) →
      OutputSatisfies (fun x => Inv x.2 n)
        ((def2FlatStep p maxCtr B.qHon sim vithVerify q).run st) := fun q st n ⟨hlen, hiss⟩ => by
    have hBase : Inv st n := ⟨by omega, hiss⟩
    rcases q with _ | eq | dq
    · exact outputSatisfies_bind _ fun _ => hBase
    · cases eq with
      | com _ | tag _ _ _ => exact outputSatisfies_bind _ fun _ => hBase
      | derive _ _ _ =>
        dsimp only [def2FlatStep, StateT.run]
        split_ifs <;> first | exact outputSatisfies_bind _ fun _ => hBase | exact hBase
    · cases dq with
      | keyGen =>
        refine outputSatisfies_bind _ fun _ =>
          ⟨by simpa [romDef2KeyGenCost, Nat.add_assoc, Nat.add_comm 1 n] using hlen,
            fun i pk ctx c hr => ?_⟩
        obtain ⟨hlt, hpk⟩ := hiss i pk ctx c hr
        exact ⟨by simpa only [List.length_append, List.length_singleton] using
            Nat.lt_succ_of_lt hlt,
          (congrArg (Option.map IHAT.KeyPair.pk) (List.getElem?_append_left hlt)).trans hpk⟩
      | issue i ctx c =>
        dsimp only [def2FlatStep, StateT.run]
        cases hki : st.keys[i]? with
        | none => exact hBase
        | some _ =>
          refine outputSatisfies_bind _ fun _ => outputSatisfies_bind _ fun _ =>
            outputSatisfies_bind _ fun _ => ⟨hBase.1, fun i' pk' ctx' c' hr => ?_⟩
          rcases List.mem_append.mp hr with hOld | hNew
          · exact hiss i' pk' ctx' c' hOld
          · simp only [List.mem_singleton, Prod.mk.injEq] at hNew
            rcases hNew with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨(List.getElem?_eq_some_iff.mp hki).1, by simp [hki]⟩
      | honestIssue i _ =>
        dsimp only [def2FlatStep, StateT.run]
        cases st.keys[i]? <;> exact hBase
      | honestRedeem h P ctxRed chal Bd ctr =>
        dsimp only [def2FlatStep, StateT.run]
        cases st.honMeta[h]? with
        | none => exact hBase
        | some hm =>
          rcases hm with ⟨pk, ctxIss⟩
          dsimp only
          have hRest : ∀ nf, OutputSatisfies (fun x => Inv x.2 n)
              (def2FlatRedeemTail (Target := Target) maxCtr B.qHon sim vithVerify P ctxIss ctxRed
                chal Bd st nf) :=
            fun _ => outputSatisfies_bind _ fun ⟨pf?, _⟩ => by
              cases pf? <;> first | exact hBase | exact outputSatisfies_bind _ fun _ => hBase
          split_ifs <;> first | exact outputSatisfies_bind _ hRest | exact hBase
  have hMono : ∀ {Q α : Type} {R : Q → Type} {P₁ P₂ P₃ : α → Prop} {m : ProbOracleComp R α},
      OutputSatisfies P₁ m → OutputSatisfies P₂ m → (∀ a, P₁ a → P₂ a → P₃ a) →
      OutputSatisfies P₃ m := fun {Q α R P₁ P₂ P₃ m} h1 h2 himp => by
    induction m with
    | pure a => exact himp a h1 h2
    | liftBind _ _ ih => exact fun r => ih r (h1 r) (h2 r)
  exact hMono
    (outputSatisfies_simulateState (def2FlatStep p maxCtr B.qHon sim vithVerify) hB.outBound
      ⟨sim.init, [], [], [], []⟩)
    (outputSatisfies_simulateState_cost (def2FlatStep p maxCtr B.qHon sim vithVerify)
      romDef2KeyGenCost Inv (fun _ _ _ hle h => ⟨by omega, h.2⟩) hStep hB.keyGenBound
      (s := ⟨sim.init, [], [], [], []⟩) ⟨by simp, by simp⟩)
    fun _ h1 h2 => ⟨h1, by simpa using h2.1, h2.2⟩

private lemma def2FlatStep_cost_bound
    (cOut : FlatROQuery Key ComDigest Salt Context maxCtr qHon → ℕ) (cIn : VQuery → ℕ)
    (hCom : ∀ k, cOut (.com k) ≤ cIn (.inr (.inl (.com k))))
    (hTag : ∀ c s ctx, cOut (.tag c s ctx) ≤ cIn (.inr (.inl (.tag c s ctx))))
    (hDer : ∀ k ctx ctr, cOut (.derive k ctx ctr) ≤ cIn (.inr (.inl (.derive k ctx ctr.val))))
    (hIss : ∀ i ctx c s, cOut (.tag c s ctx) ≤ cIn (.inr (.inr (.issue i ctx c))))
    (hRed : ∀ h P ctxRed chal Bd ctr hh hc,
      cOut (.nfHon ⟨h, hh⟩ ctxRed ⟨ctr, hc⟩) ≤
        cIn (.inr (.inr (.honestRedeem h P ctxRed chal Bd ctr))))
    (q : VQuery) (st : VFlatSt) :
    IsCostBounded (Sum.elim (fun _ => 0) cOut)
      ((def2FlatStep p maxCtr qHon sim vithVerify q).run st) (cIn q) := by
  let spec := flatROReply Key ComDigest Salt Context Target Nullifier maxCtr qHon
  have hqB := ProbOracleComp.isCostBounded_query (spec := spec) cOut
  rcases q with _ | eq | dq
  · exact (ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono (Nat.zero_le _)
  · cases eq with
    | com k => exact (hqB _).bind_pure.mono (hCom k)
    | tag c s ctx => exact (hqB _).bind_pure.mono (hTag c s ctx)
    | derive k ctx ctr =>
      dsimp only [def2FlatStep, StateT.run]
      split_ifs with hc
      · exact (hqB _).bind_pure.mono (hDer k ctx ⟨ctr, hc⟩)
      · exact .pure _ _
  · cases dq with
    | keyGen =>
      exact (ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono (Nat.zero_le _)
    | issue i ctx c =>
      dsimp only [def2FlatStep, StateT.run]
      cases st.keys[i]? with
      | none => exact .pure _ _
      | some _ =>
        exact ProbOracleComp.isCostBounded_sample_bind fun salt =>
          ((hqB (.tag c salt ctx)).bind_zero_right fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono (hIss i ctx c salt)
    | honestIssue i _ =>
      dsimp only [def2FlatStep, StateT.run]
      cases st.keys[i]? <;> exact .pure _ _
    | honestRedeem h P ctxRed chal Bd ctr =>
      dsimp only [def2FlatStep, StateT.run]
      cases st.honMeta[h]? with
      | none => exact .pure _ _
      | some hm =>
        rcases hm with ⟨pk, ctxIss⟩
        dsimp only
        have hTail : ∀ nf, IsCostBounded (Sum.elim (fun _ => 0) cOut)
            (def2FlatRedeemTail (Target := Target) maxCtr qHon sim vithVerify P ctxIss ctxRed chal
              Bd st nf) 0 :=
          fun _ => ProbOracleComp.isCostBounded_sample_bind fun ⟨pf?, _⟩ => by
            cases pf? <;> first
              | exact .pure _ 0
              | exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
        split_ifs with _ hh hc
        · exact ((hqB (.nfHon ⟨h, hh⟩ ctxRed ⟨ctr, hc⟩)).bind_zero_right hTail).mono
            (hRed h P ctxRed chal Bd ctr hh hc)
        · exact ((IsCostBounded.pure _ 0).bind_zero_left hTail).mono (Nat.zero_le _)
        · exact ((IsCostBounded.pure _ 0).bind_zero_left hTail).mono (Nat.zero_le _)
        · exact .pure _ _

/-- Pathwise output-length invariant on `def2ExtractProg`. -/
lemma def2ExtractProg_out_inv (B : RomDef2Budgets) (Ext : VExt) (A : VAdv)
    (hB : RomDef2AdversaryBounded A B) :
    OutputSatisfies (fun ⟨outs, _, ws⟩ => outs.length ≤ B.kMax ∧ ws.length = outs.length)
      (def2ExtractProg p maxCtr B.qHon sim vithVerify Ext A) :=
  outputSatisfies_bind_of (def2FlatProg_inv p maxCtr sim vithVerify B A hB) fun ⟨outs, stA⟩ h1 =>
    outputSatisfies_bind_of (runExtAllFlat_length Ext stA.simState outs) fun _ hw => ⟨h1.1, hw⟩

/-- Unified channel query budgets for `def2ExtractProg` (`com`, `derive`, `nfHon`). -/
lemma def2ExtractProg_costs (B : RomDef2Budgets) (Ext : VExt) (A : VAdv)
    (hB : RomDef2AdversaryBounded A B) :
    let cCom : FlatROQuery Key ComDigest Salt Context maxCtr B.qHon → ℕ :=
      fun | .com _ => 1 | _ => 0
    let cDer : FlatROQuery Key ComDigest Salt Context maxCtr B.qHon → ℕ :=
      fun | .derive _ _ _ => 1 | _ => 0
    let cNf : FlatROQuery Key ComDigest Salt Context maxCtr B.qHon → ℕ :=
      fun | .nfHon _ _ _ => 1 | _ => 0
    IsCostBounded (Sum.elim (fun _ => 0) cCom)
      (def2ExtractProg p maxCtr B.qHon sim vithVerify Ext A) (B.qCom + B.kMax * Ext.qComPerCall) ∧
    IsCostBounded (Sum.elim (fun _ => 0) cDer)
      (def2ExtractProg p maxCtr B.qHon sim vithVerify Ext A)
      (B.qDerive + B.kMax * Ext.qDerivePerCall) ∧
    IsCostBounded (Sum.elim (fun _ => 0) cNf)
      (def2ExtractProg p maxCtr B.qHon sim vithVerify Ext A) B.qRedeem := by
  intro cCom cDer cNf
  let spec := flatROReply Key ComDigest Salt Context Target Nullifier maxCtr B.qHon
  have hOutA := outputSatisfies_simulateState (def2FlatStep p maxCtr B.qHon sim vithVerify)
    hB.outBound ⟨sim.init, [], [], [], []⟩
  have hChan : ∀ (cOut : FlatROQuery Key ComDigest Salt Context maxCtr B.qHon → ℕ)
      (cIn : VQuery → ℕ) (cExt : ExtQuery Key ComDigest Salt Context → ℕ) (nA per : ℕ),
      (∀ k, cOut (.com k) ≤ cIn (.inr (.inl (.com k)))) →
      (∀ c s ctx, cOut (.tag c s ctx) ≤ cIn (.inr (.inl (.tag c s ctx)))) →
      (∀ k ctx ctr, cOut (.derive k ctx ctr) ≤ cIn (.inr (.inl (.derive k ctx ctr.val)))) →
      (∀ i ctx c s, cOut (.tag c s ctx) ≤ cIn (.inr (.inr (.issue i ctx c)))) →
      (∀ h P ctxRed chal Bd ctr hh hc,
        cOut (.nfHon ⟨h, hh⟩ ctxRed ⟨ctr, hc⟩) ≤
          cIn (.inr (.inr (.honestRedeem h P ctxRed chal Bd ctr)))) →
      IsCostBounded (Sum.elim (fun _ => 0) cIn) A nA →
      (∀ k, cOut (.com k) ≤ cExt (.com k)) →
      (∀ c s ctx, cOut (.tag c s ctx) ≤ cExt (.tag c s ctx)) →
      (∀ k ctx ctr, cOut (.derive k ctx ctr) ≤ cExt (.derive k ctx ctr.val)) →
      (∀ st x pf, IsCostBounded (Sum.elim (fun _ => 0) cExt) (Ext.extract st x pf) per) →
      IsCostBounded (Sum.elim (fun _ => 0) cOut)
        (def2ExtractProg p maxCtr B.qHon sim vithVerify Ext A) (nA + B.kMax * per) :=
    fun cOut cIn cExt nA per hC hT hD hI hR hA hEC hET hED hExt =>
      isCostBounded_bind_of_outputSatisfies
        (ProbOracleComp.IsCostBounded.run_interpret
          (def2FlatStep_cost_bound p maxCtr B.qHon sim vithVerify cOut cIn hC hT hD hI hR) hA _)
        hOutA fun ⟨outs, stA⟩ hlen => by
          have hRun : ∀ l : List VTup, IsCostBounded (Sum.elim (fun _ => 0) cOut)
              (runExtAllFlat (maxCtr := maxCtr) (qHon := B.qHon) Ext stA.simState l)
              (l.length * per) := fun l => by
            induction l with
            | nil => simpa [runExtAllFlat] using IsCostBounded.pure [] 0
            | cons t rest ih =>
              have h1 : IsCostBounded (Sum.elim (fun _ => 0) cOut)
                  (extToFlat (maxCtr := maxCtr) (qHon := B.qHon)
                    (Ext.extract stA.simState
                      ⟨t.policy, t.proof.1, t.ctxIss, t.ctxRed, t.chal, t.bound⟩ t.proof.2))
                  per :=
                isCostBounded_simulate (fun q => by
                  cases q with
                  | com k =>
                    exact (ProbOracleComp.isCostBounded_query (spec := spec) cOut _).mono (hEC k)
                  | tag c s ctx =>
                    exact (ProbOracleComp.isCostBounded_query (spec := spec) cOut _).mono
                      (hET c s ctx)
                  | derive k ctx ctr =>
                    dsimp only
                    split_ifs with hc
                    · exact (ProbOracleComp.isCostBounded_query (spec := spec) cOut _).mono
                        (hED k ctx ⟨ctr, hc⟩)
                    · exact .pure _ _) (hExt stA.simState _ t.proof.2)
              exact (h1.bind fun _ => ih.bind_pure).mono (by simp [Nat.add_mul, Nat.add_comm])
          exact ((hRun outs).bind_pure).mono (Nat.mul_le_mul_right _ hlen)
  exact ⟨hChan cCom romDef2ComCost extComCost B.qCom Ext.qComPerCall
      (by simp [cCom, romDef2ComCost]) (by simp [cCom]) (by simp [cCom]) (by simp [cCom])
      (by simp [cCom]) hB.comBound (by simp [cCom, extComCost]) (by simp [cCom]) (by simp [cCom])
      Ext.comBounded,
    hChan cDer romDef2DeriveCost extDeriveCost B.qDerive Ext.qDerivePerCall
      (by simp [cDer]) (by simp [cDer]) (by simp [cDer, romDef2DeriveCost]) (by simp [cDer])
      (by simp [cDer]) hB.deriveBound (by simp [cDer]) (by simp [cDer])
      (by simp [cDer, extDeriveCost]) Ext.deriveBounded,
    (hChan cNf romDef2RedeemCost (fun _ => 0) B.qRedeem 0
      (by simp [cNf]) (by simp [cNf]) (by simp [cNf]) (by simp [cNf])
      (by simp [cNf, romDef2RedeemCost]) hB.redeemBound (by simp [cNf]) (by simp [cNf])
      (by simp [cNf])
      (fun _ _ _ => IsCostBounded.of_forall_cost_eq_zero (fun | .inl _ | .inr _ => rfl) _)).mono
      (by omega)⟩

end FlatOps

/-! ### Extraction Hop (`G_2` to `G_3`) and Simulation-Extractability Reduction -/

private def Def2G2State.toFlat (st : VG2St) : VFlatSt where
  simState := st.simState
  keys := st.keys
  issuedComs := st.issuedComs
  honMeta := st.honMeta.map fun (pk, ctx, _) => (pk, ctx)
  honestLog := st.honestLog

private def evalVerifyAllList (sim : VSim) (vithVerify : VVer) :
    List VTup → SimState → ProbComp (List Bool × SimState)
  | [], s => pure ([], s)
  | t :: rest, s => do
    let (ok, s₁) ← runVerifySimH sim vithVerify
      ⟨t.policy, t.proof.1, t.ctxIss, t.ctxRed, t.chal, t.bound⟩ t.proof.2 s
    let (oks, s₂) ← evalVerifyAllList sim vithVerify rest s₁
    return (ok :: oks, s₂)

private lemma evalVerifyAllList_length (sim : VSim) (vithVerify : VVer)
    (outs : List VTup) (s s' : SimState) (oks : List Bool)
    (hmem : (oks, s') ∈ (ProbComp.eval (evalVerifyAllList sim vithVerify outs s)).support) :
    oks.length = outs.length := by
  induction outs generalizing s s' oks with
  | nil =>
    supp_cases hmem [evalVerifyAllList]
    rfl
  | cons _ _ ih =>
    supp_cases hmem [evalVerifyAllList] with ⟨⟨_, s₁⟩, _, ⟨oks', s₂⟩, hrest, rfl, _⟩
    simp [ih s₁ s₂ oks' hrest]

private lemma runVerifySimHWithGuesses_fst_eq (sim : VSim) (vithVerify : VVer)
    (x : VInst) (pf : Proof) (s : SimState) (L : List (ℕ × Prefix)) :
    (ProbComp.eval (runVerifySimHWithGuesses sim vithVerify x pf (s, L))).map
        (fun (b, s', _) => (b, s')) =
      ProbComp.eval (runVerifySimH sim vithVerify x pf s) := by
  suffices ∀ (prog : OracleComp (fun _ : HQ => HOut) Bool) s L,
      (ProbComp.eval ((OracleComp.interpret (m := StateT (SimState × List (ℕ × Prefix)) ProbComp)
          (fun hq sg => do
            let ((y, g?), s') ← (sim.simH hq).run sg.1
            return (y, s', match g? with | none => sg.2 | some g => g :: sg.2))
          prog).run (s, L))).map (fun (b, s', _) => (b, s')) =
        ProbComp.eval ((OracleComp.interpret (m := StateT SimState ProbComp)
          (fun hq st => do
            let ((y, _), s') ← (sim.simH hq).run st
            return (y, s')) prog).run s) from this (vithVerify x pf) s L
  intro prog
  induction prog with
  | pure _ =>
    intro s L
    simp [OracleComp.interpret, PFunctor.FreeM.liftM, StateT.run_pure, pmf_norm]
  | liftBind hq cont ih =>
    intro s L
    rw [show (PFunctor.FreeM.liftBind hq cont : OracleComp (fun _ : HQ => HOut) Bool) =
      OracleComp.query hq >>= cont from rfl]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
    dsimp only [StateT.run]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨y, g?⟩, s'⟩ _ => ?_
    cases g? <;> simpa only [StateT.run] using ih y s' _

section FlatSteps

variable [DecidableEq PK]
  (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ HOut) (maxCtr qHon : ℕ)
  (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
    SimState)
  (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
    OracleComp (fun _ : HQ => HOut) Bool)
  (tbl : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
  (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier)
  (A : RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
    Proof HQ HOut)

private lemma evalVerifyOutputsSimH_eq_evalVerifyAllList
    (outs : List VTup) (s : SimState) (L : List (ℕ × Prefix)) :
    (ProbComp.eval (evalVerifyOutputsSimH p sim vithVerify outs (s, L))).map Prod.fst =
      (ProbComp.eval (evalVerifyAllList sim vithVerify outs s)).map
        fun (oks, _) => allTuplesValid p outs && oks.all id := by
  have hgo : ∀ (l : List VTup) s L,
      (ProbComp.eval (evalVerifyOutputsSimH.go sim vithVerify l (s, L))).map Prod.fst =
        (ProbComp.eval (evalVerifyAllList sim vithVerify l s)).map fun (oks, _) => oks.all id := by
    intro l
    induction l with
    | nil =>
      intro _ _
      simp [evalVerifyOutputsSimH.go, evalVerifyAllList, pmf_norm]
    | cons t rest ih =>
      intro s L
      simp only [evalVerifyOutputsSimH.go, evalVerifyAllList, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      rw [← runVerifySimHWithGuesses_fst_eq sim vithVerify _ t.proof.2 s L]
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨ok, s₁, L₁⟩ _ => ?_
      simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, List.all_cons,
        id_eq] using congrArg (PMF.map fun b => ok && b) (ih s₁ L₁)
  unfold evalVerifyOutputsSimH allTuplesValid
  by_cases hv : (outs.all fun t =>
      validPolicyList p.validPK p.maxAnchorsCap t.policy &&
        voleValidBound p.maxShowsCap t.bound) = true
  · simpa only [hv, ↓reduceIte, Bool.true_and] using hgo outs s L
  · simp [hv, ProbComp.eval_pure, PMF.map, Function.comp_def, PMF.bind_const]

private lemma def2G2_to_flat_step [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier]
    (q : VQuery) (st : VG2St) (hinv : ∀ i (hi : i < st.honMeta.length), st.honMeta[i].2.2 = i) :
    (def2G2Handler p maxCtr qHon sim vithVerify tbl.toVoleOracles nfHon q st).map
        (fun (a, s') => (a, s'.toFlat)) =
      def2FlatHandler p maxCtr qHon sim vithVerify tbl nfHon q st.toFlat := by
  rcases q with hq | eq | dq
  · simp [def2G2Handler, def2FlatHandler, def2FlatStep, StateT.run, Def2G2State.toFlat,
      PMF.map, Function.comp_def]
  · cases eq with
    | com _ | tag _ _ _ =>
      simp [def2G2Handler, def2FlatHandler, def2FlatStep, StateT.run, evalFlatRO,
        Def2G2State.toFlat, VoleOracleTables.toVoleOracles]
    | derive k ctx ctr =>
      dsimp only [def2G2Handler, def2FlatHandler, def2FlatStep, StateT.run,
        VoleOracleTables.toVoleOracles]
      split_ifs <;> simp [evalFlatRO, Def2G2State.toFlat]
  · cases dq with
    | keyGen =>
      simp [def2G2Handler, def2FlatHandler, def2FlatStep, StateT.run, Def2G2State.toFlat,
        PMF.map, Function.comp_def]
    | issue i _ _ =>
      dsimp only [def2G2Handler, def2FlatHandler, def2FlatStep, StateT.run, Def2G2State.toFlat]
      cases st.keys[i]? with
      | none => simp
      | some _ => simp [evalFlatRO, VoleOracleTables.toVoleOracles, PMF.map, Function.comp_def]
    | honestIssue i _ =>
      dsimp only [def2G2Handler, def2FlatHandler, def2FlatStep, StateT.run, Def2G2State.toFlat]
      cases st.keys[i]? <;> simp
    | honestRedeem h P ctxRed chal Bd ctr =>
      dsimp only [def2G2Handler, def2FlatHandler, def2FlatStep, def2FlatRedeemTail, StateT.run,
        Def2G2State.toFlat]
      rw [List.getElem?_map]
      cases hhm : st.honMeta[h]? with
      | none => simp
      | some hm =>
        rcases hm with ⟨pk, ctxIss, owner⟩
        have hEq : owner = h := by
          have ⟨hltH, hget⟩ := List.getElem?_eq_some_iff.mp hhm
          simpa [hget] using hinv h hltH
        subst hEq
        simp only [Option.map_some]
        by_cases hcond : (validPolicyList p.validPK p.maxAnchorsCap P && decide (pk ∈ P) &&
            voleValidBound p.maxShowsCap Bd && decide (ctr < Bd)) = true
        · simp only [hcond, ↓reduceIte]
          split_ifs <;>
          · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
              ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
              evalFlatRO, PMF.map_bind]
            refine PMF.bind_congr_on_support _ _ _ fun ⟨pf?, s₁⟩ _ => ?_
            cases pf? with
            | none => simp
            | some pf =>
              simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
                ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure]
              rw [← runVerifySimHWithGuesses_fst_eq sim vithVerify _ pf s₁ st.guesses]
              simp [PMF.map, Function.comp_def]
        · simp [hcond]

private lemma def2G2_accept_eq_flat [DecidableEq Context] [DecidableEq Nullifier]
    [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier] {qVerify : ℕ}
    (hqV : ∀ x pf, (vithVerify x pf).IsQueryBounded qVerify) :
    ((ProbOracleComp.runWith (def2G2Handler p maxCtr qHon sim vithVerify tbl.toVoleOracles nfHon) A
        ⟨sim.init, [], [], [], [], [], [], []⟩).bind fun (outs, st) =>
      (ProbComp.eval (evalVerifyOutputsSimH p sim vithVerify outs (st.simState, st.guesses))).map
        fun (allOk, _) =>
          def2AcceptStrongList (st.keys.map IHAT.KeyPair.pk)
            (st.issuedComs.map fun r : ℕ × PK × Context × ComDigest => ⟨r.2.1, r.2.2.1⟩)
            st.honestLog outs allOk) =
    (ProbOracleComp.runWith (def2FlatHandler p maxCtr qHon sim vithVerify tbl nfHon) A
        ⟨sim.init, [], [], [], []⟩).bind fun (outs, stA) =>
      (ProbComp.eval (evalVerifyAllList sim vithVerify outs stA.simState)).map fun (oks, _) =>
        def2AcceptStrongList (stA.keys.map IHAT.KeyPair.pk)
          (stA.issuedComs.map fun r : ℕ × PK × Context × ComDigest => ⟨r.2.1, r.2.2.1⟩)
          stA.honestLog outs (allTuplesValid p outs && oks.all id) := by
  have hProj := ProbOracleComp.runWith_map_state_of_invariant
    (def2G2Handler p maxCtr qHon sim vithVerify tbl.toVoleOracles nfHon)
    (def2FlatHandler p maxCtr qHon sim vithVerify tbl nfHon)
    Def2G2State.toFlat
    (fun s => (∀ i (hi : i < s.honMeta.length), s.honMeta[i].2.2 = i) ∧
      ∀ o ∈ s.provedOwners, o < s.honMeta.length)
    (fun q st hinv _ _ hs => (def2G2Handler_step_bounds p sim vithVerify maxCtr qHon hqV
      tbl.toVoleOracles nfHon q st hs).2.2.2.2 hinv)
    (fun q st hinv => def2G2_to_flat_step p maxCtr qHon sim vithVerify tbl nfHon q st hinv.1)
    A ⟨sim.init, [], [], [], [], [], [], []⟩ ⟨fun _ hi => by simp at hi, by simp⟩
  simp only [Def2G2State.toFlat, List.map_nil] at hProj
  rw [← hProj, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨outs, st⟩ _ => ?_
  simpa only [Def2G2State.toFlat, PMF.map_comp, Function.comp_def] using
    congrArg (PMF.map fun b => def2AcceptStrongList (st.keys.map IHAT.KeyPair.pk)
      (st.issuedComs.map fun r => ⟨r.2.1, r.2.2.1⟩) st.honestLog outs b)
      (evalVerifyOutputsSimH_eq_evalVerifyAllList p sim vithVerify outs st.simState st.guesses)

private lemma g3_deterministic_case_split [DecidableEq Context] [DecidableEq Nullifier]
    (O : VOracles) (pks : List PK) (issuedComs : List (ℕ × PK × Context × ComDigest))
    (honestLog : List VHonEntry) (outs : List VTup) (w : Fin outs.length → VWit)
    (hAcc : def2AcceptStrongList pks
      (issuedComs.map fun r => ⟨r.2.1, r.2.2.1⟩) honestLog outs true = true)
    (hRel : ∀ i : Fin outs.length,
      RedeemRel p.validPK p.maxShowsCap p.maxAnchorsCap p.sys.eval O
        ⟨outs[i].policy, outs[i].proof.1, outs[i].ctxIss, outs[i].ctxRed, outs[i].chal,
          outs[i].bound⟩ (w i))
    (hIssPK : ∀ r ∈ issuedComs, r.1 < pks.length ∧ pks[r.1]? = some r.2.1) :
    (∃ i : Fin outs.length, outs[i].proof.1 ∈ honestLog.map Def2HonestRedeemEntry.nf) ∨
      (∃ i₁ i₂ : Fin outs.length,
        (w i₁).key ≠ (w i₂).key ∧ O.com (w i₁).key = O.com (w i₂).key) ∨
      (∃ (i : Fin outs.length) (a : ℕ) (ha : a < pks.length),
        pks[a] = outs[i].policy[(w i).anchorIdx]'(hRel i).anchorIdx_lt ∧
        (∀ r ∈ issuedComs, ¬ (r.1 = a ∧ r.2.2.1 = outs[i].ctxIss ∧ r.2.2.2 = (w i).com)) ∧
        O.tag ((w i).com, (w i).salt, outs[i].ctxIss) = p.sys.eval (pks[a]) (w i).preimage) := by
  classical
  simp only [def2AcceptStrongList, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hAcc
  rcases hAcc with ⟨⟨⟨hInPKs, hDistinct⟩, _⟩, hReuse | hNoMatch⟩
  · rcases hReuse with ⟨nf, hmem, hlog⟩
    rcases List.mem_map.mp hmem with ⟨t, ht, rfl⟩
    rcases List.mem_iff_getElem.mp ht with ⟨idx, hidx, rfl⟩
    exact Or.inl ⟨⟨idx, hidx⟩, hlog⟩
  · by_cases hAllMatched : ∀ i : Fin outs.length, ∃ j : Fin issuedComs.length,
        issuedComs[j].2.1 = outs[i].policy[(w i).anchorIdx]'(hRel i).anchorIdx_lt ∧
        issuedComs[j].2.2.1 = outs[i].ctxIss ∧ issuedComs[j].2.2.2 = (w i).com
    · choose jOf hjPK hjCtx hjCom using hAllMatched
      let issued : List (Def2IssueRecord (voleIhatTypes PK SK Preimage Key ComDigest Salt Context
          Challenge Nullifier Proof)) := issuedComs.map fun r => ⟨r.2.1, r.2.2.1⟩
      let f : Fin outs.length → Fin issued.length × Context × ℕ := fun i =>
        (⟨(jOf i).val, by simp [issued]⟩, outs[i].ctxRed, (w i).ctr)
      have hNotInj : ¬ Function.Injective f := fun hinj => hNoMatch ⟨f, hinj, fun i =>
        ⟨by
          have hpk : issued[(f i).1].pk = outs[i].policy[(w i).anchorIdx]'(hRel i).anchorIdx_lt :=
            by simpa [issued, f] using hjPK i
          rw [hpk]
          exact List.getElem_mem _,
          by simpa [issued, f] using hjCtx i, rfl, (hRel i).ctr_lt⟩⟩
      unfold Function.Injective at hNotInj
      push Not at hNotInj
      obtain ⟨i₁, i₂, hfEq, hne⟩ := hNotInj
      have hjEq : jOf i₁ = jOf i₂ := Fin.ext (by simpa [f] using congrArg (fun x => x.1.val) hfEq)
      have hCtxRedEq : outs[i₁].ctxRed = outs[i₂].ctxRed := by
        simpa [f] using congrArg (fun x => x.2.1) hfEq
      have hCtrEq : (w i₁).ctr = (w i₂).ctr := by simpa [f] using congrArg (fun x => x.2.2) hfEq
      have hKeyNe : (w i₁).key ≠ (w i₂).key := fun hkey => hDistinct i₁ i₂ hne
        (by rw [← hjCtx i₁, hjEq, hjCtx i₂]) hCtxRedEq (by
          have hd₁ := (hRel i₁).derive_eq
          have hd₂ := (hRel i₂).derive_eq
          dsimp only at hd₁ hd₂
          rw [← hd₁, ← hd₂, hkey, hCtxRedEq, hCtrEq])
      exact Or.inr (Or.inl ⟨i₁, i₂, hKeyNe,
        by rw [(hRel i₁).com_eq, (hRel i₂).com_eq, ← hjCom i₁, hjEq, hjCom i₂]⟩)
    · push Not at hAllMatched
      obtain ⟨i, hiUnmatched⟩ := hAllMatched
      rcases List.mem_iff_getElem.mp (hInPKs i _ (List.getElem_mem _)) with ⟨a, ha, hpa⟩
      refine Or.inr (Or.inr ⟨i, a, ha, hpa, fun r hr ⟨hra, hrc, hrcom⟩ => ?_,
        hpa ▸ (hRel i).tag_eq⟩)
      rcases List.mem_iff_getElem.mp hr with ⟨j, hj, hrEq⟩
      have hpkR := (hIssPK r hr).2
      rw [hra, List.getElem?_eq_getElem ha] at hpkR
      exact hiUnmatched ⟨j, hj⟩ (by simpa [hrEq] using (Option.some.inj hpkR).symm.trans hpa)
        (by simpa [hrEq] using hrc) (by simpa [hrEq] using hrcom)

private structure Def2SimExtState (PK SK Context : Type) where
  keys : List (IHAT.KeyPair PK SK)
  honMeta : List (PK × Context)

private noncomputable def def2SimExtStep [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier]
    (q : VQuery) :
    StateT (Def2SimExtState PK SK Context) (ProbOracleComp VSimExtReply) (VReply q) := fun st =>
  match q with
  | .inl hq => do
    let y ← ProbOracleComp.query (.simH hq)
    return (y, st)
  | .inr (.inl eq) => do
    let r ← ProbOracleComp.query (.ext eq)
    return (r, st)
  | .inr (.inr .keyGen) => do
    let kp ← ProbOracleComp.sample p.sys.keyGen
    return (kp.1, { st with keys := st.keys ++ [⟨kp.1, kp.2⟩] })
  | .inr (.inr (.issue i ctxIss c)) =>
    match st.keys[i]? with
    | none => pure (none, st)
    | some kp => do
      let salt ← ProbOracleComp.sample (ProbComp.uniform Salt)
      let t ← ProbOracleComp.query (.ext (.tag c salt ctxIss))
      let s? ← ProbOracleComp.sample (p.sys.invert kp.sk t)
      return (s?.map (salt, ·), st)
  | .inr (.inr (.honestIssue i ctxIss)) =>
    match st.keys[i]? with
    | none => pure ((), st)
    | some kp => pure ((), { st with honMeta := st.honMeta ++ [(kp.pk, ctxIss)] })
  | .inr (.inr (.honestRedeem h P ctxRed chal Bd ctr)) =>
    match st.honMeta[h]? with
    | some (pk, ctxIss) =>
      if validPolicyList p.validPK p.maxAnchorsCap P && decide (pk ∈ P) &&
          voleValidBound p.maxShowsCap Bd && decide (ctr < Bd) then
        let nf :=
          if hh : h < qHon then
            if hc : ctr < maxCtr then nfHon (⟨h, hh⟩, ctxRed, ⟨ctr, hc⟩) else default
          else default
        do
          let pf? : Option Proof ← ProbOracleComp.query (spec := VSimExtReply)
            (SimExtQuery.simP ⟨P, nf, ctxIss, ctxRed, chal, Bd⟩)
          return (pf?.map (nf, ·), st)
      else pure (none, st)
    | none => pure (none, st)

private noncomputable def def2SimExtAdv [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier] :
    ProbOracleComp VSimExtReply (List (VInst × Proof)) := do
  let (outs, _) ← (ProbOracleComp.simulateState (def2SimExtStep p maxCtr qHon nfHon) A).run ⟨[], []⟩
  if allTuplesValid p outs then
    return outs.map fun t => (⟨t.policy, t.proof.1, t.ctxIss, t.ctxRed, t.chal, t.bound⟩, t.proof.2)
  else return []

private noncomputable def def2SimExtHdl (O : VOracles)
    (q : SimExtQuery VInst HQ Key ComDigest Salt Context) (st : SimExtState SimState VInst) :
    PMF (VSimExtReply q × SimExtState SimState VInst) :=
  match q with
  | .simH hq => (ProbComp.eval ((sim.simH hq).run st.simState)).map fun ((y, _), s') =>
      (y, { st with simState := s' })
  | .simP x => (ProbComp.eval ((sim.simP x).run st.simState)).bind fun (pf?, s₁) =>
      match pf? with
      | none => PMF.pure (none, { st with simState := s₁ })
      | some pf => (ProbComp.eval (runVerifySimH sim vithVerify x pf s₁)).map fun (ok, s₂) =>
          (some pf, ⟨s₂, if ok then x :: st.qSim else st.qSim⟩)
  | .ext (.com k) => PMF.pure (O.com k, st)
  | .ext (.tag c salt ctx) => PMF.pure (O.tag (c, salt, ctx), st)
  | .ext (.derive k ctx ctr) => PMF.pure (O.derive (k, ctx, ctr), st)

private lemma def2SimExtStep_cost_bound [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier]
    (cOut : SimExtQuery VInst HQ Key ComDigest Salt Context → ℕ) (cIn : VQuery → ℕ)
    (hH : ∀ hq, cOut (.simH hq) ≤ cIn (.inl hq))
    (hE : ∀ eq, cOut (.ext eq) ≤ cIn (.inr (.inl eq)))
    (hI : ∀ i ctx c salt, cOut (.ext (.tag c salt ctx)) ≤ cIn (.inr (.inr (.issue i ctx c))))
    (hR : ∀ h P ctxRed chal Bd ctr x,
      cOut (.simP x) ≤ cIn (.inr (.inr (.honestRedeem h P ctxRed chal Bd ctr))))
    (q : VQuery) (st : Def2SimExtState PK SK Context) :
    IsCostBounded (Sum.elim (fun _ => 0) cOut)
      ((def2SimExtStep p maxCtr qHon nfHon q).run st) (cIn q) := by
  have hqB := ProbOracleComp.isCostBounded_query (spec := VSimExtReply) cOut
  rcases q with hq | eq | dq
  · exact (hqB (.simH hq)).bind_pure.mono (hH hq)
  · exact (hqB (.ext eq)).bind_pure.mono (hE eq)
  · cases dq with
    | keyGen =>
      exact (ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono (Nat.zero_le _)
    | issue i ctx c =>
      dsimp only [def2SimExtStep, StateT.run]
      cases st.keys[i]? with
      | none => exact .pure _ _
      | some _ =>
        exact ProbOracleComp.isCostBounded_sample_bind fun salt =>
          ((hqB (.ext (.tag c salt ctx))).bind_zero_right fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono (hI i ctx c salt)
    | honestIssue i _ =>
      dsimp only [def2SimExtStep, StateT.run]
      cases st.keys[i]? <;> exact .pure _ _
    | honestRedeem h P ctxRed chal Bd ctr =>
      dsimp only [def2SimExtStep, StateT.run]
      cases st.honMeta[h]? with
      | none => exact .pure _ _
      | some hm =>
        dsimp only
        by_cases hcond : (validPolicyList p.validPK p.maxAnchorsCap P && decide (hm.1 ∈ P) &&
            voleValidBound p.maxShowsCap Bd && decide (ctr < Bd)) = true
        · simp only [hcond, ↓reduceIte]
          exact (hqB (.simP _)).bind_pure.mono (hR h P ctxRed chal Bd ctr _)
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact .pure _ _

private lemma def2SimExtAdv_bounded [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier]
    (B : RomDef2Budgets) (nfHon : Fin B.qHon × Context × Fin maxCtr → Nullifier)
    (hB : RomDef2AdversaryBounded A B) :
    SimExtAdversaryBounded (def2SimExtAdv p maxCtr B.qHon nfHon A)
      B.qH B.qRedeem B.qCom (B.qTag + B.qIssue) B.qDerive B.kMax := by
  have hCost : ∀ (cOut : SimExtQuery VInst HQ Key ComDigest Salt Context → ℕ) (cIn : VQuery → ℕ)
      {n}, (∀ hq, cOut (.simH hq) ≤ cIn (.inl hq)) →
      (∀ eq, cOut (.ext eq) ≤ cIn (.inr (.inl eq))) →
      (∀ i ctx c salt, cOut (.ext (.tag c salt ctx)) ≤ cIn (.inr (.inr (.issue i ctx c)))) →
      (∀ h P ctxRed chal Bd ctr x,
        cOut (.simP x) ≤ cIn (.inr (.inr (.honestRedeem h P ctxRed chal Bd ctr)))) →
      IsCostBounded (Sum.elim (fun _ => 0) cIn) A n →
      IsCostBounded (Sum.elim (fun _ => 0) cOut) (def2SimExtAdv p maxCtr B.qHon nfHon A) n :=
    fun cOut cIn _ hH hE hI hR hA =>
      (ProbOracleComp.IsCostBounded.run_interpret
        (def2SimExtStep_cost_bound p maxCtr B.qHon nfHon cOut cIn hH hE hI hR) hA
        ⟨[], []⟩).bind_zero_right fun ⟨outs, _⟩ => by
          by_cases hv : allTuplesValid p outs = true <;> simp [hv, IsCostBounded.pure]
  refine ⟨hCost simExtHCost romDef2HCost (by simp [simExtHCost, romDef2HCost])
      (fun eq => by cases eq <;> simp [simExtHCost]) (by simp [simExtHCost]) (by simp [simExtHCost])
      hB.hBound,
    hCost simExtPCost romDef2RedeemCost (by simp [simExtPCost])
      (fun eq => by cases eq <;> simp [simExtPCost]) (by simp [simExtPCost])
      (by simp [simExtPCost, romDef2RedeemCost]) hB.redeemBound,
    hCost simExtComCost romDef2ComCost (by simp [simExtComCost])
      (fun eq => by cases eq <;> simp [simExtComCost, romDef2ComCost]) (by simp [simExtComCost])
      (by simp [simExtComCost]) hB.comBound,
    hCost simExtTagCost (fun q => romDef2TagCost q + 1 * romDef2IssueCost q)
      (by simp [simExtTagCost])
      (fun eq => by cases eq <;> simp [simExtTagCost, romDef2TagCost])
      (by simp [simExtTagCost, romDef2IssueCost]) (by simp [simExtTagCost])
      (by simpa [one_mul] using isCostBounded_add_scale (k := 1) hB.tagBound hB.issueBound),
    hCost simExtDeriveCost romDef2DeriveCost (by simp [simExtDeriveCost])
      (fun eq => by cases eq <;> simp [simExtDeriveCost, romDef2DeriveCost])
      (by simp [simExtDeriveCost]) (by simp [simExtDeriveCost]) hB.deriveBound,
    outputSatisfies_bind_of
      (outputSatisfies_simulateState (def2SimExtStep p maxCtr B.qHon nfHon) hB.outBound ⟨[], []⟩)
      fun ⟨outs, _⟩ hlen => by
        by_cases hv : allTuplesValid p outs = true
        · simp only [hv, ↓reduceIte]
          exact show (outs.map _).length ≤ B.kMax by simpa using hlen
        · simp only [hv, Bool.false_eq_true, ↓reduceIte]
          exact Nat.zero_le _⟩

private lemma def2SimExt_couple_flat [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier] :
    let toInst : VHonEntry → VInst := fun e => ⟨e.policy, e.nf, e.ctxIss, e.ctxRed, e.chal, e.bound⟩
    (ProbOracleComp.runWith (def2SimExtHdl sim vithVerify tbl.toVoleOracles)
      ((ProbOracleComp.simulateState (def2SimExtStep p maxCtr qHon nfHon) A).run ⟨[], []⟩)
      ⟨sim.init, []⟩).map (fun ((outs, _), stS) => (outs, stS)) =
    (ProbOracleComp.runWith (def2FlatHandler p maxCtr qHon sim vithVerify tbl nfHon) A
      ⟨sim.init, [], [], [], []⟩).map
        fun (outs, stF) => (outs, ⟨stF.simState, stF.honestLog.map toInst⟩) := by
  intro toInst
  let simHdl := def2SimExtHdl sim vithVerify tbl.toVoleOracles
  let fused := fun q (st : Def2SimExtState PK SK Context × SimExtState SimState VInst) =>
    (ProbOracleComp.runWith simHdl ((def2SimExtStep p maxCtr qHon nfHon q).run st.1) st.2).map
      fun ((r, s'), t') => (r, s', t')
  let proj : VFlatSt → Def2SimExtState PK SK Context × SimExtState SimState VInst :=
    fun stF => (⟨stF.keys, stF.honMeta⟩, ⟨stF.simState, stF.honestLog.map toInst⟩)
  have hMap := ProbOracleComp.runWith_map_state
    (def2FlatHandler p maxCtr qHon sim vithVerify tbl nfHon) fused proj (fun q stF => by
      rcases q with hq | eq | dq
      · simp [fused, proj, def2FlatHandler, def2FlatStep, def2SimExtStep, StateT.run, simHdl,
          def2SimExtHdl, PMF.map, Function.comp_def]
      · cases eq with
        | com _ | tag _ _ _ =>
          simp [fused, proj, def2FlatHandler, def2FlatStep, def2SimExtStep, StateT.run, simHdl,
            def2SimExtHdl, evalFlatRO, VoleOracleTables.toVoleOracles]
        | derive k ctx ctr =>
          dsimp only [fused, proj, def2FlatHandler, def2FlatStep, def2SimExtStep, StateT.run,
            simHdl, def2SimExtHdl, VoleOracleTables.toVoleOracles]
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
          split_ifs with hc <;>
            simp [hc, evalFlatRO, def2SimExtHdl, ProbOracleComp.runWith_pure, PMF.pure_map]
      · cases dq with
        | keyGen =>
          simp [fused, proj, def2FlatHandler, def2FlatStep, def2SimExtStep, StateT.run,
            PMF.map, Function.comp_def]
        | issue i ctx c =>
          dsimp only [fused, proj, def2FlatHandler, def2FlatStep, def2SimExtStep, StateT.run]
          cases stF.keys[i]? with
          | none => simp [ProbOracleComp.runWith_pure]
          | some _ =>
            simp [simHdl, def2SimExtHdl, evalFlatRO, VoleOracleTables.toVoleOracles,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map, Function.comp_def]
        | honestIssue i _ =>
          dsimp only [fused, proj, def2FlatHandler, def2FlatStep, def2SimExtStep, StateT.run]
          cases stF.keys[i]? <;> simp [ProbOracleComp.runWith_pure]
        | honestRedeem h P ctxRed chal Bd ctr =>
          dsimp only [fused, proj, def2FlatHandler, def2FlatStep, def2FlatRedeemTail,
            def2SimExtStep, StateT.run]
          cases stF.honMeta[h]? with
          | none => simp [ProbOracleComp.runWith_pure]
          | some hm =>
            rcases hm with ⟨pk, ctxIss⟩
            by_cases hcond : (validPolicyList p.validPK p.maxAnchorsCap P && decide (pk ∈ P) &&
                voleValidBound p.maxShowsCap Bd && decide (ctr < Bd)) = true
            · simp only [hcond, ↓reduceIte]
              by_cases hh : h < qHon <;> by_cases hc : ctr < maxCtr <;>
              · simp only [hh, hc, ↓reduceDIte, ProbOracleComp.run_bind, ProbOracleComp.run_query,
                  ProbOracleComp.run_pure, ProbOracleComp.run_sample, ProbComp.eval_bind,
                  ProbComp.eval_pure, PMF.pure_bind, evalFlatRO, ProbOracleComp.runWith_bind,
                  ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, simHdl, def2SimExtHdl,
                  PMF.map, PMF.bind_bind, Function.comp_def]
                refine PMF.bind_congr_on_support _ _ _ fun ⟨pf?, _⟩ _ => ?_
                cases pf? with
                | none => simp
                | some _ =>
                  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
                    ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
                    PMF.pure_bind]
                  exact PMF.bind_congr_on_support _ _ _ fun ⟨ok, _⟩ _ => by
                    cases ok <;> simp [toInst]
            · simp [hcond, ProbOracleComp.runWith_pure]) A ⟨sim.init, [], [], [], []⟩
  rw [ProbOracleComp.runWith_simulateState]
  change ((ProbOracleComp.runWith fused A (proj ⟨sim.init, [], [], [], []⟩)).map _).map _ = _
  rw [← hMap, PMF.map_comp, PMF.map_comp]
  rfl

private lemma simExt_checkAll_eq_extFail [DecidableEq Context] [DecidableEq Challenge]
    [DecidableEq Nullifier] (O : VOracles) (hvVerify : ∀ O, (p.vith O).verify = vithVerify)
    (Ext : VExt) (stEnd : SimExtState SimState VInst) (l : List VTup) (s : SimState) :
    let evalExt : (q : ExtQuery Key ComDigest Salt Context) →
        ProbComp (extReply Key ComDigest Salt Context Target Nullifier q) := fun
      | .com k => pure (O.com k)
      | .tag c salt ctx => pure (O.tag (c, salt, ctx))
      | .derive k ctx ctr => pure (O.derive (k, ctx, ctr))
    let toInst : VTup → VInst :=
      fun t => ⟨t.policy, t.proof.1, t.ctxIss, t.ctxRed, t.chal, t.bound⟩
    (ProbComp.eval (simExtGame.checkAll p.vith sim
      (fun st x pf => Option.toList <$> Ext.extract st x pf) O evalExt stEnd
      (l.map fun t => (toInst t, t.proof.2)) s)) true =
    ((ProbComp.eval (runExtAll Ext O stEnd.simState l)).bind fun ws =>
      (ProbComp.eval (evalVerifyAllList sim vithVerify l s)).map
        fun (oks, _) => (ws, oks)).toOuterMeasure {z | ∃ (i : ℕ) (hi : i < l.length),
        z.2[i]? = some true ∧ toInst l[i] ∉ stEnd.qSim ∧
        match z.1[i]? with
        | some (some w) => ¬ (p.vith O).rel (toInst l[i]) w
        | _ => True} := by
  intro evalExt toInst
  induction l generalizing s with
  | nil => simp [simExtGame.checkAll, runExtAll, evalVerifyAllList, pmf_norm]
  | cons t rest ih =>
    rw [List.map_cons, simExtGame.checkAll.eq_def]
    dsimp only [runExtAll, evalVerifyAllList]
    simp only [ProbOracleComp.run_map, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      pmf_norm, hvVerify]
    rw [PMF.bind_apply, PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun w? => congrArg _ ?_
    let μE := ProbComp.eval (runExtAll Ext O stEnd.simState rest)
    let μV := ProbComp.eval (runVerifySimH sim vithVerify (toInst t) t.proof.2 s)
    let μR := fun s₁ => ProbComp.eval (evalVerifyAllList sim vithVerify rest s₁)
    rw [show (μE.bind fun restW => μV.bind fun a => (μR a.2).bind fun b =>
          PMF.pure (w? :: restW, a.1 :: b.1)) =
        μV.bind fun a => (μE.bind fun restW => (μR a.2).map fun b => (restW, b.1)).map
          fun q => (w? :: q.1, a.1 :: q.2) by
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      rw [PMF.bind_comm], PMF.bind_apply, PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun ⟨ok, s₁⟩ => congrArg _ ?_
    rw [PMF.toOuterMeasure_map_apply]
    dsimp only
    split_ifs with hbad0
    · simp only [ProbComp.eval_pure, PMF.pure_apply_self]
      rw [show (fun q : List (Option VWit) × List Bool => (w? :: q.1, ok :: q.2)) ⁻¹' _ =
          Set.univ from Set.ext fun ⟨_, _⟩ => by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad0
        refine ⟨0, Nat.zero_lt_succ _, by simp [hbad0.1.1], hbad0.1.2, ?_⟩
        cases w? with
        | none => trivial
        | some w => exact hbad0.2 w (by simp), PMF.toOuterMeasure_apply]
      simpa only [Set.indicator_univ] using (PMF.tsum_coe _).symm
    · rw [ih s₁]
      refine congrArg _ (Set.ext fun ⟨_, _⟩ => ?_)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      refine ⟨fun ⟨i, hi, hok, hq, hbad⟩ => ⟨i + 1, Nat.succ_lt_succ hi, hok, hq, hbad⟩, ?_⟩
      rintro ⟨i, hi, hok, hq, hbad⟩
      cases i with
      | zero =>
        exfalso
        apply hbad0
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hok, hq⟩, fun w hw => ?_⟩
        cases w? with
        | none => simp at hw
        | some _ => exact (Option.some.inj (Option.mem_toList.mp hw)) ▸ hbad
      | succ j => exact ⟨j, Nat.lt_of_succ_lt_succ hi, hok, hq, hbad⟩

private lemma def2SimExtGame_eq_joint [DecidableEq Context] [DecidableEq Challenge]
    [DecidableEq Nullifier] [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier]
    (hvVerify : ∀ O, (p.vith O).verify = vithVerify) (Ext : VExt) :
    let O := tbl.toVoleOracles
    let toInst : VHonEntry → VInst := fun e => ⟨e.policy, e.nf, e.ctxIss, e.ctxRed, e.chal, e.bound⟩
    let toTupleInst : VTup → VInst :=
      fun t => ⟨t.policy, t.proof.1, t.ctxIss, t.ctxRed, t.chal, t.bound⟩
    let joint :=
      (ProbOracleComp.runWith (def2FlatHandler p maxCtr qHon sim vithVerify tbl nfHon) A
        ⟨sim.init, [], [], [], []⟩).bind fun (outs, stA) =>
          (ProbComp.eval (runExtAll Ext O stA.simState outs)).bind fun ws =>
            (ProbComp.eval (evalVerifyAllList sim vithVerify outs stA.simState)).map fun (oks, _) =>
              (outs, stA, ws, oks)
    ProbComp.eval (simExtGame p.vith sim
      (fun st x pf => Option.toList <$> Ext.extract st x pf) O
      (def2SimExtAdv p maxCtr qHon nfHon A)) true =
    joint.toOuterMeasure {x | allTuplesValid p x.1 = true ∧
      ∃ (i : ℕ) (hi : i < x.1.length),
        x.2.2.2[i]? = some true ∧ toTupleInst x.1[i] ∉ x.2.1.honestLog.map toInst ∧
        match x.2.2.1[i]? with
        | some (some w) => ¬ (p.vith O).rel (toTupleInst x.1[i]) w
        | _ => True} := by
  intro O toInst toTupleInst joint
  let evalExt : (q : ExtQuery Key ComDigest Salt Context) →
      ProbComp (extReply Key ComDigest Salt Context Target Nullifier q) := fun
    | .com k => pure (O.com k)
    | .tag c salt ctx => pure (O.tag (c, salt, ctx))
    | .derive k ctx ctr => pure (O.derive (k, ctx, ctr))
  let simHdl := def2SimExtHdl sim vithVerify O
  let check := fun stS xs => ProbComp.eval (simExtGame.checkAll p.vith sim
    (fun st x pf => Option.toList <$> Ext.extract st x pf) O evalExt stS xs stS.simState)
  let runA := ProbOracleComp.runWith simHdl
    ((ProbOracleComp.simulateState (def2SimExtStep p maxCtr qHon nfHon) A).run ⟨[], []⟩)
    ⟨sim.init, []⟩
  dsimp only [simExtGame]
  rw [ProbComp.eval_bind, ProbOracleComp.eval_runState]
  refine Eq.trans (b := ((ProbOracleComp.runWith simHdl
      (def2SimExtAdv p maxCtr qHon nfHon A) ⟨sim.init, []⟩).bind fun x => check x.2 x.1) true)
      ?_ ?_
  · congr 3
    funext q st
    rcases q with hq | x | eq
    · simp [simHdl, def2SimExtHdl, PMF.map, Function.comp_def]
    · simp only [simHdl, def2SimExtHdl, ProbComp.eval_bind, hvVerify]
      exact PMF.bind_congr_on_support _ _ _ fun ⟨pf?, _⟩ _ => by
        cases pf? <;> simp [PMF.map, Function.comp_def]
    · cases eq <;> simp [simHdl, def2SimExtHdl]
  dsimp only [def2SimExtAdv]
  rw [ProbOracleComp.runWith_bind, PMF.bind_bind,
    show (runA.bind fun x => (ProbOracleComp.runWith simHdl
        (if allTuplesValid p x.1.1 then pure (x.1.1.map fun t => (toTupleInst t, t.proof.2))
          else pure []) x.2).bind fun y => check y.2 y.1) =
        (runA.map fun ((outs, _), stS) => (outs, stS)).bind fun (outs, stS) =>
          if allTuplesValid p outs = true then
            check stS (outs.map fun t => (toTupleInst t, t.proof.2))
          else PMF.pure false by
      rw [PMF.bind_map]
      exact PMF.bind_congr_on_support _ _ _ fun ⟨⟨outs, _⟩, _⟩ _ => by
        by_cases hv : allTuplesValid p outs = true <;>
          simp [hv, check, ProbOracleComp.runWith_pure, simExtGame.checkAll],
    def2SimExt_couple_flat p maxCtr qHon sim vithVerify tbl nfHon A, PMF.bind_map, PMF.bind_apply]
  simp only [joint, PMF.toOuterMeasure_bind_apply, Function.comp_def]
  refine tsum_congr fun ⟨outs, stA⟩ => congrArg _ ?_
  by_cases hv : allTuplesValid p outs = true
  · simp only [hv, ↓reduceIte, check]
    rw [simExt_checkAll_eq_extFail p sim vithVerify O hvVerify Ext
      ⟨stA.simState, stA.honestLog.map toInst⟩ outs stA.simState]
    simp only [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
    exact tsum_congr fun ws => congrArg _ (congrArg _ (Set.ext fun ⟨_, _⟩ => by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hv, true_and, toTupleInst]))
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false]
    symm
    refine tsum_eq_zero_iff.mpr fun ws => ?_
    rw [PMF.toOuterMeasure_map_apply,
      show (fun x : List Bool × SimState => (outs, stA, ws, x.1)) ⁻¹' _ = ∅ from
        Set.ext fun _ => by simp [hv]]
    simp

private lemma def2Flat_acc_cases [DecidableEq Context] [DecidableEq Nullifier] {O : VOracles}
    (hCap : p.maxShowsCap = some maxCtr) {outs : List VTup} {stA : VFlatSt}
    {ws : List (Option VWit)} {oks : List Bool}
    (hwsLen : ws.length = outs.length) (hoksLen : oks.length = outs.length)
    (hIssInv : ∀ r ∈ stA.issuedComs, r.1 < (stA.keys.map IHAT.KeyPair.pk).length ∧
      (stA.keys.map IHAT.KeyPair.pk)[r.1]? = some r.2.1)
    (hAcc : def2AcceptStrongList (stA.keys.map IHAT.KeyPair.pk)
      (stA.issuedComs.map fun r => ⟨r.2.1, r.2.2.1⟩)
      stA.honestLog outs (allTuplesValid p outs && oks.all id) = true)
    (hNotEF : ¬ (allTuplesValid p outs = true ∧
      ∃ (i : ℕ) (hi : i < outs.length),
        oks[i]? = some true ∧
        (⟨outs[i].policy, outs[i].proof.1, outs[i].ctxIss, outs[i].ctxRed, outs[i].chal,
          outs[i].bound⟩ : VInst) ∉
          stA.honestLog.map (fun e => ⟨e.policy, e.nf, e.ctxIss, e.ctxRed, e.chal, e.bound⟩) ∧
        match ws[i]? with
        | some (some w) => ¬ (p.vith O).rel
            ⟨outs[i].policy, outs[i].proof.1, outs[i].ctxIss, outs[i].ctxRed, outs[i].chal,
              outs[i].bound⟩ w
        | _ => True)) :
    (outs, stA, ws) ∈ def2Branch1Event O maxCtr ∨
      (outs, stA, ws) ∈ def2Branch2Event O ∨ (outs, stA, ws) ∈ def2Branch3Event p O := by
  classical
  have hBool : (allTuplesValid p outs && oks.all id) = true :=
    Bool.eq_true_of_not_eq_false fun hnb => by simp [def2AcceptStrongList, hnb] at hAcc
  obtain ⟨hAllVal, hAllOk⟩ := Bool.and_eq_true _ _ |>.mp hBool
  rw [hBool] at hAcc
  have hAllWit : ∀ i : Fin outs.length, ∃ w, ws[i.val]? = some (some w) ∧
      RedeemRel p.validPK p.maxShowsCap p.maxAnchorsCap p.sys.eval O
        ⟨outs[i].policy, outs[i].proof.1, outs[i].ctxIss, outs[i].ctxRed, outs[i].chal,
          outs[i].bound⟩ w := fun i => by
    have hFresh : (⟨outs[i].policy, outs[i].proof.1, outs[i].ctxIss, outs[i].ctxRed, outs[i].chal,
        outs[i].bound⟩ : VInst) ∉
        stA.honestLog.map (fun e => ⟨e.policy, e.nf, e.ctxIss, e.ctxRed, e.chal, e.bound⟩) := by
      simp only [def2AcceptStrongList, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hAcc
      rintro hmemLog
      rcases List.mem_map.mp hmemLog with ⟨⟨_, _, _, _, _, _⟩, he, heq⟩
      simp only [RedeemInstance.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact hAcc.1.2 i he
    have hNotFail := fun hbad => hNotEF ⟨hAllVal, i.val, i.isLt, by
      rw [List.getElem?_eq_getElem (by omega)]
      exact congrArg some ((List.all_eq_true.mp hAllOk) _ (List.getElem_mem (by omega))),
      hFresh, hbad⟩
    match hw : ws[i.val]? with
    | none | some none => simp [hw] at hNotFail
    | some (some w) => exact ⟨w, rfl, (p.vith_rel O _ w).mp (by simpa [hw] using hNotFail)⟩
  choose wOf hwGet hwRel using hAllWit
  have hZip : ∀ i : Fin outs.length, (outs[i], some (wOf i)) ∈ outs.zip ws := fun i => by
    have hw := hwGet i
    rw [List.getElem?_eq_getElem (by omega)] at hw
    exact List.mem_iff_getElem.mpr ⟨i.val, by simp [hwsLen, i.isLt], by simp [Option.some.inj hw]⟩
  rcases g3_deterministic_case_split p O (stA.keys.map IHAT.KeyPair.pk) stA.issuedComs
      stA.honestLog outs wOf hAcc hwRel hIssInv with
    ⟨i, hiNf⟩ | ⟨i₁, i₂, hne, hcom⟩ | ⟨i, a, ha, hpk, hUniss, hTag⟩
  · exact Or.inl ⟨outs[i], wOf i, hZip i,
      Nat.lt_of_lt_of_le (hwRel i).ctr_lt ((hwRel i).validBound.2 maxCtr hCap),
      by rwa [(hwRel i).derive_eq]⟩
  · exact Or.inr (Or.inl ⟨wOf i₁, wOf i₂, List.mem_of_getElem? (hwGet i₁),
      List.mem_of_getElem? (hwGet i₂), hne, hcom⟩)
  · exact Or.inr (Or.inr ⟨outs[i], wOf i, a, by simpa using ha, (hwRel i).anchorIdx_lt,
      hZip i, by simpa using hpk, hUniss, by simpa using hTag⟩)

private lemma def2Flat_le_simExt_add_branches [DecidableEq Context] [DecidableEq Challenge]
    [DecidableEq Nullifier] [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier]
    (B : RomDef2Budgets) (nfHon : Fin B.qHon × Context × Fin maxCtr → Nullifier)
    (hB : RomDef2AdversaryBounded A B) (hCap : p.maxShowsCap = some maxCtr)
    (hvVerify : ∀ O, (p.vith O).verify = vithVerify) (Ext : VExt) :
    let O := tbl.toVoleOracles
    ((ProbOracleComp.runWith (def2FlatHandler p maxCtr B.qHon sim vithVerify tbl nfHon) A
        ⟨sim.init, [], [], [], []⟩).bind fun (outs, stA) =>
      (ProbComp.eval (evalVerifyAllList sim vithVerify outs stA.simState)).map fun (oks, _) =>
        def2AcceptStrongList (stA.keys.map IHAT.KeyPair.pk)
          (stA.issuedComs.map fun r => ⟨r.2.1, r.2.2.1⟩)
          stA.honestLog outs (allTuplesValid p outs && oks.all id)) true ≤
      ProbComp.eval (simExtGame p.vith sim
        (fun st x pf => Option.toList <$> Ext.extract st x pf) O
        (def2SimExtAdv p maxCtr B.qHon nfHon A)) true +
      (def2ExtractRun p maxCtr B.qHon sim vithVerify Ext tbl nfHon A).toOuterMeasure
        (def2Branch1Event O maxCtr) +
      (def2ExtractRun p maxCtr B.qHon sim vithVerify Ext tbl nfHon A).toOuterMeasure
        (def2Branch2Event O) +
      (def2ExtractRun p maxCtr B.qHon sim vithVerify Ext tbl nfHon A).toOuterMeasure
        (def2Branch3Event p O) := by
  intro O
  let JointT := List VTup × VFlatSt × List (Option VWit) × List Bool
  let runF := ProbOracleComp.runWith (def2FlatHandler p maxCtr B.qHon sim vithVerify tbl nfHon) A
    ⟨sim.init, [], [], [], []⟩
  let joint : PMF JointT := runF.bind fun (outs, stA) =>
    (ProbComp.eval (runExtAll Ext O stA.simState outs)).bind fun ws =>
      (ProbComp.eval (evalVerifyAllList sim vithVerify outs stA.simState)).map fun (oks, _) =>
        (outs, stA, ws, oks)
  let extFail : Set JointT := {x | allTuplesValid p x.1 = true ∧
    ∃ (i : ℕ) (hi : i < x.1.length),
      x.2.2.2[i]? = some true ∧
      (⟨x.1[i].policy, x.1[i].proof.1, x.1[i].ctxIss, x.1[i].ctxRed, x.1[i].chal,
        x.1[i].bound⟩ : VInst) ∉
        x.2.1.honestLog.map (fun e => ⟨e.policy, e.nf, e.ctxIss, e.ctxRed, e.chal, e.bound⟩) ∧
      match x.2.2.1[i]? with
      | some (some w) => ¬ (p.vith O).rel
          ⟨x.1[i].policy, x.1[i].proof.1, x.1[i].ctxIss, x.1[i].ctxRed, x.1[i].chal,
            x.1[i].bound⟩ w
      | _ => True}
  let accSet : Set JointT := {x | def2AcceptStrongList (x.2.1.keys.map IHAT.KeyPair.pk)
    (x.2.1.issuedComs.map fun r => ⟨r.2.1, r.2.2.1⟩)
    x.2.1.honestLog x.1 (allTuplesValid p x.1 && x.2.2.2.all id) = true}
  let proj3 : JointT → List VTup × VFlatSt × List (Option VWit) := fun x => (x.1, x.2.1, x.2.2.1)
  have hProjMarg : joint.map proj3 =
      def2ExtractRun p maxCtr B.qHon sim vithVerify Ext tbl nfHon A := by
    rw [def2ExtractRun_eq_bind]
    simp only [joint, runF, proj3, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact PMF.bind_congr_on_support _ _ _ fun _ _ => by
      simp [O, PMF.map, Function.comp_def, PMF.bind_const]
  rw [def2SimExtGame_eq_joint p maxCtr B.qHon sim vithVerify tbl nfHon A hvVerify Ext,
    show (runF.bind fun (outs, stA) =>
      (ProbComp.eval (evalVerifyAllList sim vithVerify outs stA.simState)).map fun (oks, _) =>
        def2AcceptStrongList (stA.keys.map IHAT.KeyPair.pk)
          (stA.issuedComs.map fun r => ⟨r.2.1, r.2.2.1⟩)
          stA.honestLog outs (allTuplesValid p outs && oks.all id)) true =
      joint.toOuterMeasure accSet by
      rw [← PMF.toOuterMeasure_apply_singleton, show accSet = _ ⁻¹' {true} from rfl,
        ← PMF.toOuterMeasure_map_apply]
      exact congrArg (PMF.toOuterMeasure · {true}) (by
        simp [joint, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const])]
  refine ((joint.toOuterMeasure_mono
    (t := extFail ∪ (proj3 ⁻¹' def2Branch1Event O maxCtr ∪
      (proj3 ⁻¹' def2Branch2Event O ∪ proj3 ⁻¹' def2Branch3Event p O))) fun x ⟨hAcc, hmem⟩ => by
    supp_cases hmem [joint] with ⟨⟨outs, stA⟩, hA, ws, hws, ⟨oks, s'⟩, hoks, rfl⟩
    by_cases hEF : (outs, stA, ws, oks) ∈ extFail
    · exact Or.inl hEF
    · exact Or.inr (def2Flat_acc_cases p maxCtr hCap
        (OutputSatisfies.of_mem_support_eval_run (runExtAllFlat_length Ext stA.simState outs)
          (by rwa [runExtAllFlat_eval_eq]))
        (evalVerifyAllList_length sim vithVerify outs stA.simState s' oks hoks)
        (fun ⟨i, pk, ctx, c⟩ hr => by
          obtain ⟨hlt, hpk⟩ := (OutputSatisfies.of_mem_support_eval_run
            (def2FlatProg_inv p maxCtr sim vithVerify B A hB)
            (by rwa [def2FlatProg_eval_eq])).2.2 i pk ctx c hr
          exact ⟨by simpa using hlt, by simpa [List.getElem?_map] using hpk⟩)
        hAcc hEF)).trans ((MeasureTheory.measure_union_le _ _).trans
    (add_le_add le_rfl ((MeasureTheory.measure_union_le _ _).trans
      (add_le_add le_rfl (MeasureTheory.measure_union_le _ _)))))).trans_eq ?_
  simp only [← PMF.toOuterMeasure_map_apply, hProjMarg, add_assoc]
  rfl

end FlatSteps

/-- **Master `G_0` to `G_3` reduction**: bounds `romDef2StrongGame` by ZK, prefix-hit, honest
issuance failure, key decoupling, simulation extractability, and the three branch games. -/
theorem def2Strong_le_of_branches [DecidableEq PK] [DecidableEq Context] [DecidableEq Challenge]
    [DecidableEq Target] [DecidableEq Nullifier] [DecidableEq Prefix] [DecidableEq HQ]
    [Fintype HOut] [Nonempty HOut] [Fintype Prefix] [Nonempty Prefix]
    [Fintype Key] [DecidableEq Key] [Nonempty Key]
    [Fintype ComDigest] [DecidableEq ComDigest] [Nonempty ComDigest]
    [Fintype Salt] [DecidableEq Salt] [Nonempty Salt] [Fintype Context]
    [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier]
    [Inhabited Nullifier]
    (p : VParams) (prefixOfKey : Key → Prefix) (maxCtr : ℕ) (hCap : p.maxShowsCap = some maxCtr)
    (B : RomDef2Budgets) (sim : VSim) (vithVerify : VVer) {qVerify : ℕ}
    (hvVerify : ∀ O, (p.vith O).verify = vithVerify)
    (hqV : ∀ x pf, (vithVerify x pf).IsQueryBounded qVerify)
    (Ext : VExt) (A : VAdv) (hB : RomDef2AdversaryBounded A B)
    (hPreBal : ∀ wHat : Prefix,
      (Finset.univ.filter fun k : Key => prefixOfKey k = wHat).card * Fintype.card Prefix ≤
        Fintype.card Key)
    {ε_zk ε_uov ε_ext : ℝ≥0}
    (hZK : ∀ O,
      VoleVitH.SatisfiesPrefixUnpredictableZK (redeemRelBool p prefixOfKey O)
        (fun x pw s => ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype HOut)
          ((p.vith O).prove x pw.2) s)
        (memoize fun _ => PMF.uniformOfFintype HOut) []
        ⟨sim.init, fun x s => ProbComp.eval ((sim.simP x).run s),
          fun q s => ProbComp.eval ((sim.simH q).run s)⟩
        B.qRedeem (B.qH + (B.qRedeem + B.kMax) * qVerify) (ε_zk : ℝ))
    (hUOV : ∀ kp ∈ (ProbComp.eval p.sys.keyGen).support, ∀ y,
      ProbComp.eval (p.sys.invert kp.2 y) none ≤ ε_uov ∧
      ∀ s, some s ∈ (ProbComp.eval (p.sys.invert kp.2 y)).support → p.sys.eval kp.1 s = y)
    (hExt : SatisfiesSimExt p.vith sim (fun st x pf => Option.toList <$> Ext.extract st x pf)
      B.qH B.qRedeem B.qCom (B.qTag + B.qIssue) B.qDerive B.kMax ε_ext) :
    Game.succProbability (romDef2StrongGame p prefixOfKey maxCtr B.qHon vithVerify A) ≤
      ε_zk +
      ((B.qH + (B.qRedeem + B.kMax) * qVerify : ℕ) : ℝ≥0) * (Fintype.card Prefix : ℝ≥0)⁻¹ +
      2 * (B.qHon : ℝ≥0) * ε_uov +
      2 * ((B.qHon.choose 2 + B.qHon * B.qDerive : ℕ) : ℝ≥0) * (Fintype.card Key : ℝ≥0)⁻¹ +
      ε_ext +
      Game.succProbability (def2Branch1Game p maxCtr B.qHon sim vithVerify Ext A) +
      Game.succProbability (def2Branch2Game p maxCtr B.qHon sim vithVerify Ext A) +
      Game.succProbability (def2Branch3Game p maxCtr B.qHon sim vithVerify Ext A) := by
  classical
  have hG23 : Game.succProbability (def2G2Game p maxCtr B.qHon sim vithVerify A) ≤
      ε_ext +
      Game.succProbability (def2Branch1Game p maxCtr B.qHon sim vithVerify Ext A) +
      Game.succProbability (def2Branch2Game p maxCtr B.qHon sim vithVerify Ext A) +
      Game.succProbability (def2Branch3Game p maxCtr B.qHon sim vithVerify Ext A) := by
    have hTotal : def2G2Game p maxCtr B.qHon sim vithVerify A true ≤
        (ε_ext : ℝ≥0∞) + def2Branch1Game p maxCtr B.qHon sim vithVerify Ext A true +
        def2Branch2Game p maxCtr B.qHon sim vithVerify Ext A true +
        def2Branch3Game p maxCtr B.qHon sim vithVerify Ext A true := by
      have hPt : ∀ (tbl : VoleOracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
          (nfHon : Fin B.qHon × Context × Fin maxCtr → Nullifier),
          ((ProbOracleComp.runWith
              (def2G2Handler p maxCtr B.qHon sim vithVerify tbl.toVoleOracles nfHon) A
              ⟨sim.init, [], [], [], [], [], [], []⟩).bind fun (outs, st) =>
            (ProbComp.eval (evalVerifyOutputsSimH p sim vithVerify outs
              (st.simState, st.guesses))).map fun (allOk, _) =>
              def2AcceptStrongList (st.keys.map IHAT.KeyPair.pk)
                (st.issuedComs.map fun r => ⟨r.2.1, r.2.2.1⟩) st.honestLog outs allOk) true ≤
            (ε_ext : ℝ≥0∞) +
            (def2ExtractRun p maxCtr B.qHon sim vithVerify Ext tbl nfHon A).toOuterMeasure
              (def2Branch1Event tbl.toVoleOracles maxCtr) +
            (def2ExtractRun p maxCtr B.qHon sim vithVerify Ext tbl nfHon A).toOuterMeasure
              (def2Branch2Event tbl.toVoleOracles) +
            (def2ExtractRun p maxCtr B.qHon sim vithVerify Ext tbl nfHon A).toOuterMeasure
              (def2Branch3Event p tbl.toVoleOracles) := fun tbl nfHon => by
        have hEB : ProbComp.eval (simExtGame p.vith sim
            (fun st x pf => Option.toList <$> Ext.extract st x pf) tbl.toVoleOracles
            (def2SimExtAdv p maxCtr B.qHon nfHon A)) true ≤ (ε_ext : ℝ≥0∞) := by
          rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
          exact ENNReal.coe_le_coe.mpr (hExt tbl.toVoleOracles _
            (def2SimExtAdv_bounded p maxCtr A B nfHon hB))
        rw [congrArg (fun μ : PMF Bool => μ true)
          (def2G2_accept_eq_flat p maxCtr B.qHon sim vithVerify tbl nfHon A hqV)]
        exact (def2Flat_le_simExt_add_branches p maxCtr sim vithVerify tbl A B nfHon hB hCap
          hvVerify Ext).trans (add_le_add (add_le_add (add_le_add hEB le_rfl) le_rfl) le_rfl)
      simp only [def2G2Game, def2Branch1Game, def2Branch2Game, def2Branch3Game, def2BranchGame,
        PMF.bind_apply, Cslib.Probability.PMF.map_decide_apply_true, Set.ofPred_mem_eq]
      refine (tsum_le_tsum fun tbl => mul_le_mul_of_nonneg_left
        (tsum_le_tsum fun nfHon => mul_le_mul_of_nonneg_left (hPt tbl nfHon) zero_le)
        zero_le).trans_eq ?_
      simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    ennreal_to_nnreal [Game.succProbability] using hTotal
  refine ((def2G0_to_g2_le p sim vithVerify prefixOfKey maxCtr B hqV A hB hCap hPreBal hZK
    hUOV).trans (add_le_add (add_le_add (add_le_add (add_le_add hG23 le_rfl) le_rfl) le_rfl)
    le_rfl)).trans_eq ?_
  ring

end AllBranches

end Cslib.Crypto.AnonymousToken.VoleIHAT.Internal
