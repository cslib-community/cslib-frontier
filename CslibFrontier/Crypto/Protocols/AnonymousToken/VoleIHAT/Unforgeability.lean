/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Unforgeability.Interface
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Unforgeability.WordDefs
public import CslibFrontier.Crypto.Protocols.UOV.VinegarRetry
import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Unforgeability.Branch3
import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Unforgeability.WordReduction
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle.Birthday
import CslibFrontier.Languages.Probabilistic.RandomOracle.CrossCollision
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# VOLE-IHAT Strong Multi-Show Unforgeability

Public entry point and headline security theorems for strong multi-show unforgeability of
VOLE-IHAT in the classical random-oracle model, attributed to Jonathan Katz's December 2026 MOLE
working draft (*Security Definitions and Proofs for MOLE*, IETF MOLE work with comments from Chris
Patton; `[Katz2026MOLE]`) and Flamini et al. (`eprint.iacr.org/2026/870`, `[FlaminiEtAl2026]`).

Only the specification and word-interface definitions (`Interface`, `WordDefs`) and
`UOV.VinegarRetry` are publicly re-exported; all reduction hybrids, branch bounds, and word
realization proofs are private implementation modules.

## Main results

* `Cslib.Crypto.AnonymousToken.VoleIHAT.satisfiesSimExt_toExtractor_of_candidates`
* `Cslib.Crypto.AnonymousToken.VoleIHAT.def2SaltedForger_callBounded`
* `Cslib.Crypto.AnonymousToken.VoleIHAT.def2SaltedForgerSharp_callBounded`
* `Cslib.Crypto.AnonymousToken.VoleIHAT.isOraclePPTOn_def2SaltedForgerWord`
* `Cslib.Crypto.AnonymousToken.VoleIHAT.isOraclePPTOn_def2SaltedForgerSharpWord`
* `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhat_strongUnforgeability_le` (Theorem 1A)
* `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhat_strongUnforgeability_sharp_le` (Theorem 1B)
* `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhat_strongUnforgeability_retryTrapdoorSystem_le`
  (Corollary 1C)
-/

namespace Cslib.Crypto.AnonymousToken.VoleIHAT

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.VoleVitH
open scoped ENNReal NNReal

section Branch1

open Internal
open Cslib.ProbOracleComp (OutputSatisfies outputSatisfies_simulate
  isCostBounded_bind_of_outputSatisfies isCostBounded_simulate)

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
local notation "VTup" =>
  Def2Tuple (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof)
local notation "VHonEntry" =>
  Def2HonestRedeemEntry (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge
    Nullifier Proof)
local notation "VExt" =>
  VitHExtractor SimState VInst VWit Proof Key ComDigest Salt Context Target Nullifier
local notation "VFlatSt" =>
  Def2FlatState SimState PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof

/-! ### Branch 1: Honest-Nullifier Reuse Bound (`def2Branch1_le`) -/

private abbrev Br1Spec (Key Context Nullifier : Type) (maxCtr qHon : ℕ) :=
  (fun _ : Key × Context × Fin maxCtr => Nullifier) ⊕ₒ
    (fun _ : Fin qHon × Context × Fin maxCtr => Nullifier)

private noncomputable abbrev br1Memo (Key Context Nullifier : Type)
    [DecidableEq Key] [DecidableEq Context] [Fintype Nullifier] [Nonempty Nullifier]
    (maxCtr qHon : ℕ) :=
  RandomOracle.memoizeSum
    (fun _ : Key × Context × Fin maxCtr => PMF.uniformOfFintype Nullifier)
    (fun _ : Fin qHon × Context × Fin maxCtr => PMF.uniformOfFintype Nullifier)

private def flatToBranch1 {maxCtr qHon : ℕ} (com : Key → ComDigest)
    (tag : ComDigest × Salt × Context → Target)
    (q : FlatROQuery Key ComDigest Salt Context maxCtr qHon) :
    ProbOracleComp (Br1Spec Key Context Nullifier maxCtr qHon)
      (flatROReply Key ComDigest Salt Context Target Nullifier maxCtr qHon q) :=
  match q with
  | .com k => pure (com k)
  | .tag c salt ctx => pure (tag (c, salt, ctx))
  | .derive k ctx ctr =>
    ProbOracleComp.query (spec := Br1Spec Key Context Nullifier maxCtr qHon) (.inl (k, ctx, ctr))
  | .nfHon h ctx ctr =>
    ProbOracleComp.query (spec := Br1Spec Key Context Nullifier maxCtr qHon) (.inr (h, ctx, ctr))

private noncomputable def probeBranch1 {maxCtr qHon : ℕ} (honestLog : List VHonEntry) :
    List (VTup × Option VWit) → ProbOracleComp (Br1Spec Key Context Nullifier maxCtr qHon) Bool
  | [] => pure false
  | (_, none) :: rest => probeBranch1 honestLog rest
  | (t, some w) :: rest =>
    if hc : w.ctr < maxCtr then do
      let nf ← ProbOracleComp.query (spec := Br1Spec Key Context Nullifier maxCtr qHon)
        (.inl (w.key, t.ctxRed, ⟨w.ctr, hc⟩))
      if open Classical in decide (nf ∈ honestLog.map Def2HonestRedeemEntry.nf) then pure true
      else probeBranch1 honestLog rest
    else probeBranch1 honestLog rest

private lemma interpret_pure_eq_eval_run {Q α : Type} {R : Q → Type}
    (f : (q : Q) → R q) (prog : ProbOracleComp R α) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (f q)) prog =
      ProbComp.eval (prog.run fun q => pure (f q)) := by
  rw [ProbOracleComp.eval_run]
  rfl

section Branch1Aux

variable [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier]
  (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ HOut) (maxCtr qHon : ℕ)
  (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
    SimState)
  (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
    OracleComp (fun _ : HQ => HOut) Bool)
  (com : Key → ComDigest) (tag : ComDigest × Salt × Context → Target)

private noncomputable def branch1Prog (Ext : VExt) (A : VAdv) :
    ProbOracleComp (Br1Spec Key Context Nullifier maxCtr qHon) Bool := do
  let (outs, stA, ws) ← ProbOracleComp.simulate (flatToBranch1 com tag)
    (def2ExtractProg p maxCtr qHon sim vithVerify Ext A)
  probeBranch1 (maxCtr := maxCtr) (qHon := qHon) stA.honestLog (outs.zip ws)

omit [DecidableEq PK] [Fintype Salt] [Nonempty Salt] in
private lemma probeBranch1_eager_eq
    (f : (q : (Key × Context × Fin maxCtr) ⊕ (Fin qHon × Context × Fin maxCtr)) →
      Br1Spec Key Context Nullifier maxCtr qHon q)
    (log : List VHonEntry) (pairs : List (VTup × Option VWit)) :
    let O := VoleOracleTables.toVoleOracles ⟨com, tag, fun q₁ => f (.inl q₁)⟩
    ProbComp.eval ((probeBranch1 (maxCtr := maxCtr) (qHon := qHon) log pairs).run
      fun q => pure (f q)) =
    PMF.pure (open Classical in decide (∃ t w, (t, some w) ∈ pairs ∧ w.ctr < maxCtr ∧
      O.derive (w.key, t.ctxRed, w.ctr) ∈ log.map Def2HonestRedeemEntry.nf)) := by
  intro O
  classical
  let P (t' : VTup) (w' : VWit) : Prop :=
    w'.ctr < maxCtr ∧ O.derive (w'.key, t'.ctxRed, w'.ctr) ∈ log.map Def2HonestRedeemEntry.nf
  change _ = PMF.pure (decide (∃ t w, (t, some w) ∈ pairs ∧ P t w))
  induction pairs with
  | nil => simp [probeBranch1]
  | cons hd tl ih =>
    rcases hd with ⟨t, w?⟩
    have hTail (hno : ∀ w, w? = some w → ¬ P t w) :
        decide (∃ t' w', (t', some w') ∈ tl ∧ P t' w') =
          decide (∃ t' w', (t', some w') ∈ (t, w?) :: tl ∧ P t' w') :=
      decide_eq_decide.mpr
        ⟨fun ⟨t', w', h1, h2⟩ => ⟨t', w', List.mem_cons_of_mem _ h1, h2⟩,
        fun ⟨t', w', h1, h2⟩ => (List.mem_cons.mp h1).elim
          (fun heq => by
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact absurd h2 (hno w' rfl))
          fun htl => ⟨t', w', htl, h2⟩⟩
    cases w? with
    | none => exact (congrArg PMF.pure (hTail fun _ h => nomatch h)).symm ▸ ih
    | some w =>
      dsimp only [probeBranch1]
      by_cases hc : w.ctr < maxCtr
      · simp only [hc, ↓reduceDIte, ProbOracleComp.run_bind, ProbOracleComp.run_query,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
        have hder : O.derive (w.key, t.ctxRed, w.ctr) = f (.inl (w.key, t.ctxRed, ⟨w.ctr, hc⟩)) :=
          by simp [O, VoleOracleTables.toVoleOracles, hc]
        split_ifs with hdec
        · simp only [ProbOracleComp.run_pure, ProbComp.eval_pure]
          exact congrArg PMF.pure (decide_eq_true ⟨t, w, List.mem_cons_self, hc, by
            simpa [hder, decide_eq_true_iff] using hdec⟩).symm
        · rw [ih]
          exact congrArg PMF.pure (hTail fun _ hw ⟨_, hmem⟩ =>
            absurd (hder ▸ Option.some.inj hw ▸ hmem) (by simpa [decide_eq_true_iff] using hdec))
      · simp only [hc, ↓reduceDIte, ih]
        exact congrArg PMF.pure (hTail fun _ hw ⟨hlt, _⟩ => absurd (Option.some.inj hw ▸ hlt) hc)

private lemma branch1Prog_costs (B : RomDef2Budgets) (Ext : VExt) (A : VAdv)
    (hB : RomDef2AdversaryBounded A B) :
    let cInl : (Key × Context × Fin maxCtr) ⊕ (Fin B.qHon × Context × Fin maxCtr) → ℕ :=
      Sum.elim (fun _ => 1) (fun _ => 0)
    let cInr : (Key × Context × Fin maxCtr) ⊕ (Fin B.qHon × Context × Fin maxCtr) → ℕ :=
      Sum.elim (fun _ => 0) (fun _ => 1)
    IsCostBounded (Sum.elim (fun _ => 0) cInl)
      (branch1Prog p maxCtr B.qHon sim vithVerify com tag Ext A)
      (B.qDerive + B.kMax * Ext.qDerivePerCall + B.kMax) ∧
    IsCostBounded (Sum.elim (fun _ => 0) cInr)
      (branch1Prog p maxCtr B.qHon sim vithVerify com tag Ext A) B.qRedeem := by
  intro cInl cInr
  let spec := Br1Spec Key Context Nullifier maxCtr B.qHon
  obtain ⟨_, hDer, hNf⟩ := def2ExtractProg_costs p maxCtr sim vithVerify B Ext A hB
  have hOut : OutputSatisfies (fun ⟨outs, _, ws⟩ => outs.length ≤ B.kMax ∧ ws.length = outs.length)
      (ProbOracleComp.simulate (flatToBranch1 com tag)
        (def2ExtractProg p maxCtr B.qHon sim vithVerify Ext A)) :=
    outputSatisfies_simulate _ (def2ExtractProg_out_inv p maxCtr sim vithVerify B Ext A hB)
  have hProbe : ∀ log (pairs : List (VTup × Option VWit)),
      IsCostBounded (Sum.elim (fun _ => 0) cInl)
        (probeBranch1 (maxCtr := maxCtr) (qHon := B.qHon) log pairs) pairs.length ∧
      IsCostBounded (Sum.elim (fun _ => 0) cInr)
        (probeBranch1 (maxCtr := maxCtr) (qHon := B.qHon) log pairs) 0 := fun log pairs => by
    induction pairs with
    | nil => exact ⟨.pure false 0, .pure false 0⟩
    | cons hd tl ih =>
      rcases hd with ⟨t, w?⟩
      cases w? with
      | none => exact ⟨ih.1.mono (Nat.le_succ _), ih.2⟩
      | some w =>
        dsimp only [probeBranch1]
        split_ifs with hc
        · refine ⟨((ProbOracleComp.isCostBounded_query (spec := spec) cInl
              (.inl (w.key, t.ctxRed, ⟨w.ctr, hc⟩))).bind (m := tl.length) fun _ => by
                split_ifs
                · exact .pure true _
                · exact ih.1).mono (by simp [cInl, Nat.add_comm]),
            (ProbOracleComp.isCostBounded_query (spec := spec) cInr
              (.inl (w.key, t.ctxRed, ⟨w.ctr, hc⟩))).bind_zero_left fun _ => by
                split_ifs
                · exact .pure true 0
                · exact ih.2⟩
        · exact ⟨ih.1.mono (Nat.le_succ _), ih.2⟩
  refine ⟨isCostBounded_bind_of_outputSatisfies
      (isCostBounded_simulate (fun q => by
        cases q with
        | com _ | tag _ _ _ => exact .pure _ 0
        | derive _ _ _ | nfHon _ _ _ =>
          exact ProbOracleComp.isCostBounded_query (spec := spec) cInl _) hDer)
      hOut fun ⟨outs, stA, ws⟩ ⟨hlen, hw⟩ =>
        (hProbe stA.honestLog (outs.zip ws)).1.mono (by simpa [List.length_zip, hw] using hlen),
    (isCostBounded_bind_of_outputSatisfies
      (isCostBounded_simulate (fun q => by
        cases q with
        | com _ | tag _ _ _ => exact .pure _ 0
        | derive _ _ _ | nfHon _ _ _ =>
          exact ProbOracleComp.isCostBounded_query (spec := spec) cInr _) hNf)
      hOut fun ⟨outs, stA, ws⟩ _ =>
        (hProbe stA.honestLog (outs.zip ws)).2).mono (by omega)⟩

private lemma runWith_support_cost_inv {Q S α : Type} {R : Q → Type}
    (h : (q : Q) → S → PMF (R q × S)) (c : Q → ℕ) (Inv : S → ℕ → Prop)
    (hAnti : ∀ s m n, m ≤ n → Inv s n → Inv s m)
    (hStep : ∀ q s n r s', Inv s (n + c q) → (r, s') ∈ (h q s).support → Inv s' n)
    {prog : ProbOracleComp R α} {n : ℕ} (hc : IsCostBounded (Sum.elim (fun _ => 0) c) prog n)
    {s : S} (hs : Inv s n) {a : α} {s' : S}
    (hm : (a, s') ∈ (ProbOracleComp.runWith h prog s).support) : Inv s' 0 := by
  induction hc generalizing s with
  | pure _ k =>
    supp_cases hm [ProbOracleComp.runWith_pure]
    exact hAnti s' 0 k (Nat.zero_le k) hs
  | liftBind op cont k _ ih =>
    rcases op with m | q
    · rw [← ProbOracleComp.sample_unifFin, ProbOracleComp.runWith_sample_bind] at hm
      supp_cases hm with ⟨x, hrest⟩
      exact ih x (by simpa using hs) hrest
    · rw [show OracleComp.query (Sum.inr q) = ProbOracleComp.query q from rfl,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hm
      supp_cases hm with ⟨⟨r, s₁⟩, hq, hrest⟩
      exact ih r (hStep q s k r s₁ hs hq) hrest

private lemma branch1_log_in_c2 [DecidableEq Key] [DecidableEq Context]
    [Fintype Nullifier] [Nonempty Nullifier] (hCap : p.maxShowsCap = some maxCtr)
    (A : VAdv) (hHon : IsCostBounded (Sum.elim (fun _ => 0) romDef2HonCost) A qHon)
    {outs stA c₁ c₂}
    (hm : ((outs, stA), (c₁, c₂)) ∈ (ProbOracleComp.runWith
      (br1Memo Key Context Nullifier maxCtr qHon)
      (ProbOracleComp.simulate (flatToBranch1 com tag)
        (def2FlatProg p maxCtr qHon sim vithVerify A)) ([], [])).support) :
    ∀ e ∈ stA.honestLog, ∃ q₂, (q₂, e.nf) ∈ c₂ := by
  let C := List ((Key × Context × Fin maxCtr) × Nullifier) ×
    List ((Fin qHon × Context × Fin maxCtr) × Nullifier)
  let hFlat := fun (q : FlatROQuery Key ComDigest Salt Context maxCtr qHon) =>
    ProbOracleComp.runWith (br1Memo Key Context Nullifier maxCtr qHon) (flatToBranch1 com tag q)
  let fused := fun q (sc : VFlatSt × C) =>
    (ProbOracleComp.runWith hFlat
      ((def2FlatStep p maxCtr qHon sim vithVerify q).run sc.1) sc.2).map
      fun ((r, st'), c') => (r, (st', c'))
  rw [ProbOracleComp.runWith_simulate, def2FlatProg, ProbOracleComp.runWith_simulateState] at hm
  supp_cases hm with ⟨⟨outs', stA', c'⟩, hm', ⟨rfl, rfl⟩, rfl⟩
  refine (runWith_support_cost_inv fused romDef2HonCost
    (fun sc n => sc.1.honMeta.length + n ≤ qHon ∧ ∀ e ∈ sc.1.honestLog, ∃ q₂, (q₂, e.nf) ∈ sc.2.2)
    (fun _ _ _ hle h => ⟨by omega, h.2⟩) (fun q ⟨st, c1, c2⟩ n r ⟨st₁, c₁'⟩ ⟨hlen, hlog⟩ hq => ?_)
    hHon ⟨by simp, by simp⟩ hm').2
  dsimp only [fused] at hq hlen
  supp_cases hq with ⟨⟨⟨_, st₁'⟩, c₁''⟩, hqStep, rfl, rfl, rfl⟩
  have hNoop {st' : VFlatSt} {c' : C}
      (h1 : st'.honMeta = st.honMeta) (h2 : st'.honestLog = st.honestLog) (h3 : c'.2 = c2) :
      st'.honMeta.length + n ≤ qHon ∧ ∀ e ∈ st'.honestLog, ∃ q₂, (q₂, e.nf) ∈ c'.2 :=
    ⟨Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) (h1 ▸ hlen),
      fun e he => h3 ▸ hlog e (h2 ▸ he)⟩
  rcases q with hq | eq | dq
  · supp_cases hqStep [def2FlatStep, StateT.run, ProbOracleComp.runWith_sample_bind,
      ProbOracleComp.runWith_pure]
    exact hNoop rfl rfl rfl
  · cases eq with
    | com _ | tag _ _ _ =>
      supp_cases hqStep [def2FlatStep, StateT.run, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, hFlat, flatToBranch1]
      exact hNoop rfl rfl rfl
    | derive k ctx ctr =>
      dsimp only [def2FlatStep, StateT.run] at hqStep
      split_ifs at hqStep
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure, hFlat, flatToBranch1, br1Memo,
          RandomOracle.memoizeSum_inl] at hqStep
        supp_cases hqStep with ⟨⟨_, _⟩, ⟨⟨_, _⟩, _, h1⟩, ⟨_, rfl⟩, rfl⟩
        exact hNoop rfl rfl (Prod.mk.inj (Prod.mk.inj h1).2).2.symm
      · supp_cases hqStep [ProbOracleComp.runWith_pure]
        exact hNoop rfl rfl rfl
  · cases dq with
    | keyGen =>
      supp_cases hqStep [def2FlatStep, StateT.run, ProbOracleComp.runWith_sample_bind,
        ProbOracleComp.runWith_pure]
      exact hNoop rfl rfl rfl
    | issue i ctx c0 =>
      cases hki : st.keys[i]? <;>
        (supp_cases hqStep [def2FlatStep, StateT.run, hki, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure, hFlat, flatToBranch1]
         exact hNoop rfl rfl rfl)
    | honestIssue i ctx =>
      cases hki : st.keys[i]? <;>
        supp_cases hqStep [def2FlatStep, StateT.run, hki, ProbOracleComp.runWith_pure]
      · exact hNoop rfl rfl rfl
      · exact ⟨by simpa [romDef2HonCost, Nat.add_assoc, Nat.add_comm 1 n] using hlen, hlog⟩
    | honestRedeem h P ctxRed chal Bd ctr =>
      cases hhm : st.honMeta[h]? with
      | none =>
        supp_cases hqStep [def2FlatStep, StateT.run, hhm, ProbOracleComp.runWith_pure]
        exact hNoop rfl rfl rfl
      | some hm' =>
        simp only [def2FlatStep, def2FlatRedeemTail, StateT.run, hhm] at hqStep
        by_cases hcond : (validPolicyList p.validPK p.maxAnchorsCap P && decide (hm'.1 ∈ P) &&
            voleValidBound p.maxShowsCap Bd && decide (ctr < Bd)) = true
        · have hltH : h < qHon :=
            Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hhm).1 (by omega)
          have hltC : ctr < maxCtr := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, voleValidBound, hCap] at hcond
            omega
          simp only [hcond, hltH, hltC, ↓reduceIte, ↓reduceDIte, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, hFlat, flatToBranch1, br1Memo,
            RandomOracle.memoizeSum_inr] at hqStep
          supp_cases hqStep with ⟨⟨nf', c'⟩, ⟨⟨nf, c2'⟩, hmemo, hEq2⟩, ⟨⟨⟨pf?, _⟩, _⟩, hsam, hpf⟩⟩
          rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
          have hmem2 := RandomOracle.mem_support_memoize_lookup _ _ hmemo
          have hOldIn : ∀ e ∈ st.honestLog, ∃ q₂, (q₂, e.nf) ∈ c2' :=
            fun e he => (hlog e he).imp fun _ hq => hmem2.2.2 _ hq
          have hLen' : st.honMeta.length + n ≤ qHon :=
            Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hlen
          supp_cases hsam [ProbOracleComp.runWith_sample]
          cases pf? with
          | none =>
            supp_cases hpf [ProbOracleComp.runWith_pure]
            exact ⟨hLen', hOldIn⟩
          | some _ =>
            supp_cases hpf [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure]
            rename_i a _
            refine ⟨hLen', fun e he => ?_⟩
            cases hok : a.1
            · exact hOldIn e (by simpa [hok] using he)
            · simp only [hok, ↓reduceIte, List.mem_cons] at he
              obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp hmem2.1
              exact he.elim (·.symm ▸ ⟨(⟨h, hltH⟩, ctxRed, ⟨ctr, hltC⟩), by simp [hlist]⟩)
                (hOldIn e)
        · supp_cases hqStep [hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure]
          exact hNoop rfl rfl rfl

private lemma branch1Prog_support_crossColl [DecidableEq Key] [DecidableEq Context]
    [Fintype Nullifier] [Nonempty Nullifier] (hCap : p.maxShowsCap = some maxCtr)
    (B : RomDef2Budgets) (Ext : VExt) (A : VAdv) (hB : RomDef2AdversaryBounded A B) {c₁ c₂}
    (hm : (true, (c₁, c₂)) ∈ (ProbOracleComp.runWith (br1Memo Key Context Nullifier maxCtr B.qHon)
      (branch1Prog p maxCtr B.qHon sim vithVerify com tag Ext A) ([], [])).support) :
    RandomOracle.HasCrossCollision (c₁, c₂) := by
  let Q₁ := Key × Context × Fin maxCtr
  let Q₂ := Fin B.qHon × Context × Fin maxCtr
  let hMemo := br1Memo Key Context Nullifier maxCtr B.qHon
  have hRetain : ∀ {α : Type} (pr : ProbOracleComp (Br1Spec Key Context Nullifier maxCtr B.qHon) α)
      (c c' : List (Q₁ × Nullifier) × List (Q₂ × Nullifier)) a,
      (a, c') ∈ (ProbOracleComp.runWith hMemo pr c).support →
      ∀ y ∈ c.2, y ∈ c'.2 := fun pr c c' a hm' =>
    ProbOracleComp.runWith_invariant hMemo (fun s => ∀ y ∈ c.2, y ∈ s.2)
      (fun q ⟨s₁, s₂⟩ h2 _ _ hstep => by
        rcases q with q₁ | q₂
        · supp_cases hstep [hMemo, RandomOracle.memoizeSum_inl] with ⟨⟨_, _⟩, _, rfl, rfl⟩
          exact h2
        · supp_cases hstep [hMemo, RandomOracle.memoizeSum_inr] with ⟨⟨_, _⟩, hme, rfl, rfl⟩
          exact fun y hy => (RandomOracle.mem_support_memoize_lookup _ _ hme).2.2 _ (h2 y hy))
      pr c (fun _ h => h) a c' hm'
  have hProbeCross : ∀ (log : List VHonEntry) pairs
      (c c' : List (Q₁ × Nullifier) × List (Q₂ × Nullifier)),
      (∀ e ∈ log, ∃ q₂, (q₂, e.nf) ∈ c.2) →
      (true, c') ∈ (ProbOracleComp.runWith hMemo
        (probeBranch1 (maxCtr := maxCtr) (qHon := B.qHon) log pairs) c).support →
      RandomOracle.HasCrossCollision c' := by
    intro log pairs
    induction pairs with
    | nil => simp [probeBranch1]
    | cons hd tl ih =>
      intro ⟨c1, c2⟩ c' hlog hmp
      rcases hd with ⟨t, none | w⟩
      · exact ih (c1, c2) c' hlog hmp
      · dsimp only [probeBranch1] at hmp
        split_ifs at hmp with hc
        · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hMemo,
            RandomOracle.memoizeSum_inl] at hmp
          supp_cases hmp with ⟨⟨nf', cmid⟩, ⟨⟨nf, c1'⟩, hme, hEq1⟩, hrest⟩
          rcases Prod.mk.inj hEq1 with ⟨rfl, rfl⟩
          split_ifs at hrest with hdec
          · supp_cases hrest [ProbOracleComp.runWith_pure]
            rcases List.mem_map.mp (by simpa [decide_eq_true_iff] using hdec) with ⟨e, he, rfl⟩
            obtain ⟨_, _, hlist, _⟩ :=
              List.lookup_eq_some_iff.mp (RandomOracle.mem_support_memoize_lookup _ _ hme).1
            obtain ⟨q₂, hq₂⟩ := hlog e he
            exact ⟨((w.key, t.ctxRed, ⟨w.ctr, hc⟩), e.nf), by simp [hlist], (q₂, e.nf), hq₂, rfl⟩
          · exact ih (c1', c2) c' hlog hrest
        · exact ih (c1, c2) c' hlog hmp
  supp_cases hm [branch1Prog, ProbOracleComp.runWith_bind] with ⟨⟨⟨outs, stA, ws⟩, cE⟩, hExt, hP⟩
  exact def2ExtractProg_support_elim p maxCtr B.qHon sim vithVerify (flatToBranch1 com tag) hMemo
    Ext A hExt fun cA pr hA hE =>
    have hlogA := branch1_log_in_c2 p maxCtr B.qHon sim vithVerify com tag hCap A hB.honBound hA
    hProbeCross stA.honestLog (outs.zip ws) cE (c₁, c₂)
      (fun e he =>
        let ⟨q₂, hq⟩ := hlogA e he
        ⟨q₂, hRetain pr cA cE ws hE _ hq⟩) hP

end Branch1Aux

/-- **Branch 1 (Honest-Nullifier Reuse) Bound**: at most
`B.qRedeem * (B.qDerive + B.kMax * Ext.qDerivePerCall + B.kMax) / |Nullifier|`. -/
private theorem def2Branch1_le [DecidableEq PK] [DecidableEq Key] [DecidableEq Context]
    [Fintype Key] [Fintype ComDigest] [DecidableEq ComDigest] [Nonempty ComDigest]
    [Fintype Salt] [DecidableEq Salt] [Nonempty Salt] [Fintype Context]
    [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier]
    [Inhabited Nullifier]
    (p : VParams) (maxCtr : ℕ) (hCap : p.maxShowsCap = some maxCtr) (B : RomDef2Budgets)
    (sim : VSim) (vithVerify : VVer) (Ext : VExt) (A : VAdv) (hB : RomDef2AdversaryBounded A B) :
    Game.succProbability (def2Branch1Game p maxCtr B.qHon sim vithVerify Ext A) ≤
      ((B.qRedeem * (B.qDerive + B.kMax * Ext.qDerivePerCall + B.kMax) : ℕ) : ℝ≥0) *
        (Fintype.card Nullifier : ℝ≥0)⁻¹ := by
  have hTotal : def2Branch1Game p maxCtr B.qHon sim vithVerify Ext A true ≤
      ((B.qRedeem * (B.qDerive + B.kMax * Ext.qDerivePerCall + B.kMax) : ℕ) : ℝ≥0∞) *
        (Fintype.card Nullifier : ℝ≥0∞)⁻¹ := by
    simp only [def2Branch1Game, def2BranchGame, PMF.bind_apply, map_decide_mem_apply_true]
    rw [tsum_sampleVoleOracles_mul]
    refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun com =>
      Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun tag => ?_
    let Q₁ := Key × Context × Fin maxCtr
    let Q₂ := Fin B.qHon × Context × Fin maxCtr
    have : ∀ q : Q₁ ⊕ Q₂, Fintype (Br1Spec Key Context Nullifier maxCtr B.qHon q) :=
      fun | .inl _ => inferInstance | .inr _ => inferInstance
    have : ∀ q : Q₁ ⊕ Q₂, Nonempty (Br1Spec Key Context Nullifier maxCtr B.qHon q) :=
      fun | .inl _ => inferInstance | .inr _ => inferInstance
    let prog := branch1Prog p maxCtr B.qHon sim vithVerify com tag Ext A
    have hEagEq : (∑' d : Q₁ → Nullifier, PMF.uniformOfFintype _ d *
          ∑' n : Q₂ → Nullifier, PMF.uniformOfFintype _ n *
            (def2ExtractRun p maxCtr B.qHon sim vithVerify Ext ⟨com, tag, d⟩ n A).toOuterMeasure
              (def2Branch1Event (VoleOracleTables.toVoleOracles ⟨com, tag, d⟩) maxCtr)) =
        ((PMF.uniformOfFintype
          ((q : Q₁ ⊕ Q₂) → Br1Spec Key Context Nullifier maxCtr B.qHon q)).bind fun f =>
            OracleComp.interpret
              (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (f q)) prog) true := by
      let e : ((q : Q₁ ⊕ Q₂) → Br1Spec Key Context Nullifier maxCtr B.qHon q) ≃
          (Q₁ → Nullifier) × (Q₂ → Nullifier) :=
        ⟨fun f => (fun q₁ => f (.inl q₁), fun q₂ => f (.inr q₂)),
         fun (d, n) q => match q with | .inl q₁ => d q₁ | .inr q₂ => n q₂,
         fun _ => funext fun | .inl _ => rfl | .inr _ => rfl, fun _ => rfl⟩
      have hRel : (PMF.uniformOfFintype (Q₁ → Nullifier)).bind (fun d =>
            (PMF.uniformOfFintype (Q₂ → Nullifier)).bind fun n =>
              OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q =>
                PMF.pure (e.symm (d, n) q)) prog) =
          (PMF.uniformOfFintype
            ((q : Q₁ ⊕ Q₂) → Br1Spec Key Context Nullifier maxCtr B.qHon q)).bind fun f =>
              OracleComp.interpret
                (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (f q)) prog := by
        relabel_uniform e.symm
      rw [← hRel]
      simp only [PMF.bind_apply]
      refine tsum_congr fun d => congrArg _ (tsum_congr fun n => congrArg _ (Eq.symm ?_))
      rw [interpret_pure_eq_eval_run]
      dsimp only [prog, branch1Prog]
      rw [ProbOracleComp.run_bind, ProbOracleComp.run_simulate, ProbComp.eval_bind,
        show (fun q => (flatToBranch1 com tag q).run fun q' => pure (e.symm (d, n) q')) =
          evalFlatRO ⟨com, tag, d⟩ n from funext fun q => by cases q <;> rfl]
      simp only [def2ExtractRun, PMF.bind_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun ⟨outs, stA, ws⟩ => ?_
      dsimp only
      rw [probeBranch1_eager_eq maxCtr B.qHon com tag (e.symm (d, n)), PMF.pure_apply]
      classical
      split_ifs with hdec
      · rw [mul_one, Set.indicator_of_mem
          (by simpa [e, def2Branch1Event, Set.mem_ofPred_eq, decide_eq_true_iff] using hdec.symm)]
      · rw [mul_zero, Set.indicator_of_notMem
          (by simpa [e, def2Branch1Event, Set.mem_ofPred_eq, decide_eq_true_iff] using
            Ne.symm hdec)]
    have hDist : (fun q : Q₁ ⊕ Q₂ =>
          PMF.uniformOfFintype (Br1Spec Key Context Nullifier maxCtr B.qHon q)) =
        OracleComp.sumHandler (spec₁ := fun _ : Q₁ => Nullifier) (spec₂ := fun _ : Q₂ => Nullifier)
          (fun _ => PMF.uniformOfFintype Nullifier) (fun _ => PMF.uniformOfFintype Nullifier) :=
      funext fun q => by
        cases q <;> exact PMF.ext fun _ => by
          simp only [OracleComp.sumHandler, PMF.uniformOfFintype_apply]
          exact congrArg (fun n : ℕ => (n : ℝ≥0∞)⁻¹)
            (congrArg (@Fintype.card Nullifier) (Subsingleton.elim _ _))
    rw [hEagEq, ← PMF.monad_bind_eq_bind, RandomOracle.uniform_interpret_prob_eq_lazy prog, hDist,
      ← RandomOracle.map_fst_runWith_memoizeSum_nil, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply]
    obtain ⟨hC1, hC2⟩ := branch1Prog_costs p maxCtr sim vithVerify com tag B Ext A hB
    exact (toOuterMeasure_le_of_support fun ⟨b, c₁, c₂⟩ hm hb => by
      cases (show b = true from hb)
      exact branch1Prog_support_crossColl p maxCtr sim vithVerify com tag hCap B Ext A hB hm).trans
      ((RandomOracle.crossCollision_memoizeSum_le prog hC1 hC2).trans_eq (by rw [Nat.mul_comm]))
  ennreal_to_nnreal [Game.succProbability] using hTotal

/-! ### Branch 2: `Com` Collision Bound (`def2Branch2_le`) -/

private def flatToBranch2 {maxCtr qHon : ℕ} (tag : ComDigest × Salt × Context → Target)
    (deriveFin : Key × Context × Fin maxCtr → Nullifier)
    (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier)
    (q : FlatROQuery Key ComDigest Salt Context maxCtr qHon) :
    ProbOracleComp (fun _ : Key => ComDigest)
      (flatROReply Key ComDigest Salt Context Target Nullifier maxCtr qHon q) :=
  match q with
  | .com k => ProbOracleComp.query (spec := fun _ : Key => ComDigest) k
  | .tag c salt ctx => pure (tag (c, salt, ctx))
  | .derive k ctx ctr => pure (deriveFin (k, ctx, ctr))
  | .nfHon h ctx ctr => pure (nfHon (h, ctx, ctr))

private def probeComPairs :
    List (Option VWit) → ProbOracleComp (fun _ : Key => ComDigest) (List (Key × ComDigest))
  | [] => pure []
  | none :: rest => probeComPairs rest
  | some w :: rest => do
    let d ← ProbOracleComp.query (spec := fun _ : Key => ComDigest) w.key
    let restP ← probeComPairs rest
    return (w.key, d) :: restP

section Branch2Aux

variable [DecidableEq PK] [DecidableEq Key] [DecidableEq ComDigest]
  [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier]
  (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ HOut) (maxCtr qHon : ℕ)
  (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
    SimState)
  (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
    OracleComp (fun _ : HQ => HOut) Bool)
  (tag : ComDigest × Salt × Context → Target)
  (deriveFin : Key × Context × Fin maxCtr → Nullifier)
  (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier)

private noncomputable def branch2Prog (Ext : VExt) (A : VAdv) :
    ProbOracleComp (fun _ : Key => ComDigest) Bool := do
  let (_, _, ws) ← ProbOracleComp.simulate (flatToBranch2 tag deriveFin nfHon)
    (def2ExtractProg p maxCtr qHon sim vithVerify Ext A)
  let ps ← probeComPairs ws
  return decide (∃ e₁ ∈ ps, ∃ e₂ ∈ ps, e₁.1 ≠ e₂.1 ∧ e₁.2 = e₂.2)

private lemma branch2Prog_isQueryBounded (B : RomDef2Budgets)
    (nfHon' : Fin B.qHon × Context × Fin maxCtr → Nullifier) (Ext : VExt) (A : VAdv)
    (hB : RomDef2AdversaryBounded A B) :
    (branch2Prog p maxCtr B.qHon sim vithVerify tag deriveFin nfHon' Ext A).IsQueryBounded
      (B.qCom + B.kMax * Ext.qComPerCall + B.kMax) := by
  have hOut : OutputSatisfies (fun ⟨outs, _, ws⟩ => outs.length ≤ B.kMax ∧ ws.length = outs.length)
      (ProbOracleComp.simulate (flatToBranch2 tag deriveFin nfHon')
        (def2ExtractProg p maxCtr B.qHon sim vithVerify Ext A)) :=
    outputSatisfies_simulate _ (def2ExtractProg_out_inv p maxCtr sim vithVerify B Ext A hB)
  have hProbe : ∀ ws : List (Option VWit), (probeComPairs ws).IsQueryBounded ws.length := fun ws =>
    by induction ws with
      | nil => exact .pure [] 0
      | cons w? _ ih =>
        cases w? with
        | none => exact ih.mono (Nat.le_succ _)
        | some w =>
          exact ((ProbOracleComp.IsQueryBounded.query w.key).bind fun _ => ih.bind_pure).mono
            (Nat.le_of_eq (by rw [List.length_cons, Nat.add_comm]))
  exact isCostBounded_bind_of_outputSatisfies
    (isCostBounded_simulate (fun q => by
      cases q with
      | com k => exact ProbOracleComp.IsQueryBounded.query k
      | tag _ _ _ | derive _ _ _ | nfHon _ _ _ => exact .pure _ 0)
      (def2ExtractProg_costs p maxCtr sim vithVerify B Ext A hB).1)
    hOut fun ⟨_, _, ws⟩ h => ((hProbe ws).bind_pure).mono (h.2.trans_le h.1)

private lemma branch2Prog_support_coll [Fintype ComDigest] [Nonempty ComDigest]
    (Ext : VExt) (A : VAdv) {cache}
    (hm : (true, cache) ∈ (ProbOracleComp.runWith
      (memoize fun _ : Key => PMF.uniformOfFintype ComDigest)
      (branch2Prog p maxCtr qHon sim vithVerify tag deriveFin nfHon Ext A) []).support) :
    RandomOracle.HasOutputCollision cache := by
  let hMem := memoize fun _ : Key => PMF.uniformOfFintype ComDigest
  have hProbeMem : ∀ (ws : List (Option VWit)) c ps c',
      (ps, c') ∈ (ProbOracleComp.runWith hMem (probeComPairs ws) c).support → ∀ e ∈ ps, e ∈ c' := by
    intro ws
    induction ws with
    | nil =>
      intro c ps c' hmp
      supp_cases hmp [probeComPairs, ProbOracleComp.runWith_pure]
      simp
    | cons w? rest ih =>
      intro c ps c' hmp
      rcases w? with _ | w
      · exact ih c ps c' hmp
      · supp_cases hmp [probeComPairs, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure] with ⟨⟨d, c1⟩, hq, ⟨ps', c2⟩, hrest, rfl, rfl⟩
        obtain ⟨_, _, hlist, _⟩ :=
          List.lookup_eq_some_iff.mp (RandomOracle.mem_support_memoize_lookup _ _ hq).1
        have hRet := ProbOracleComp.runWith_invariant hMem (fun s => (w.key, d) ∈ s)
          (fun q _ hs _ _ hst => (RandomOracle.mem_support_memoize_lookup _ q hst).2.2 _ hs)
          (probeComPairs rest) c1 (by simp [hlist]) ps' c' hrest
        exact fun e he => (List.mem_cons.mp he).elim (· ▸ hRet) (ih c1 ps' c' hrest e)
  supp_cases hm [branch2Prog, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] with
    ⟨⟨⟨_, _, ws⟩, c1⟩, _, ⟨ps, _⟩, hps, hdec, rfl⟩
  rcases (by simpa [decide_eq_true_iff] using hdec.symm :
      ∃ e₁ ∈ ps, ∃ e₂ ∈ ps, e₁.1 ≠ e₂.1 ∧ e₁.2 = e₂.2) with ⟨e₁, he₁, e₂, he₂, hne, hcom⟩
  exact ⟨e₁, hProbeMem ws c1 ps cache hps e₁ he₁, e₂, hProbeMem ws c1 ps cache hps e₂ he₂, hne,
    hcom⟩

end Branch2Aux

private lemma def2Branch2_le [DecidableEq PK] [DecidableEq Key] [DecidableEq Context]
    [Fintype Key] [Fintype ComDigest] [DecidableEq ComDigest] [Nonempty ComDigest]
    [Fintype Salt] [DecidableEq Salt] [Nonempty Salt] [Fintype Context]
    [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier]
    [Inhabited Nullifier]
    (p : VParams) (maxCtr : ℕ) (B : RomDef2Budgets) (sim : VSim) (vithVerify : VVer)
    (Ext : VExt) (A : VAdv) (hB : RomDef2AdversaryBounded A B) :
    Game.succProbability (def2Branch2Game p maxCtr B.qHon sim vithVerify Ext A) ≤
      (((B.qCom + B.kMax * Ext.qComPerCall + B.kMax).choose 2 : ℕ) : ℝ≥0) *
        (Fintype.card ComDigest : ℝ≥0)⁻¹ := by
  have hProbeEag : ∀ (com : Key → ComDigest) (ws : List (Option VWit)),
      ProbComp.eval ((probeComPairs ws).run fun k => pure (com k)) =
        PMF.pure (ws.filterMap fun w? => w?.map fun w => (w.key, com w.key)) := fun com ws => by
    induction ws with
    | nil => simp [probeComPairs]
    | cons w? _ ih => cases w? <;> simp [probeComPairs, ih]
  have hTotal : def2Branch2Game p maxCtr B.qHon sim vithVerify Ext A true ≤
      (((B.qCom + B.kMax * Ext.qComPerCall + B.kMax).choose 2 : ℕ) : ℝ≥0∞) *
        (Fintype.card ComDigest : ℝ≥0∞)⁻¹ := by
    simp only [def2Branch2Game, def2BranchGame, PMF.bind_apply, map_decide_mem_apply_true]
    rw [tsum_sampleVoleOracles_mul, tsum_swap_outer3]
    refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun tag =>
      Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun deriveFin =>
        Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun nfHon => ?_
    let prog := branch2Prog p maxCtr B.qHon sim vithVerify tag deriveFin nfHon Ext A
    have hEag : (∑' com : Key → ComDigest, PMF.uniformOfFintype _ com *
          (def2ExtractRun p maxCtr B.qHon sim vithVerify Ext ⟨com, tag, deriveFin⟩ nfHon
            A).toOuterMeasure
            (def2Branch2Event (VoleOracleTables.toVoleOracles ⟨com, tag, deriveFin⟩))) =
        ((PMF.uniformOfFintype (Key → ComDigest)).bind fun com =>
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun k => PMF.pure (com k))
            prog) true := by
      rw [PMF.bind_apply]
      refine tsum_congr fun com => congrArg _ (Eq.symm ?_)
      rw [interpret_pure_eq_eval_run]
      dsimp only [prog, branch2Prog]
      rw [ProbOracleComp.run_bind, ProbOracleComp.run_simulate, ProbComp.eval_bind,
        show (fun q => (flatToBranch2 tag deriveFin nfHon q).run fun k => pure (com k)) =
          evalFlatRO ⟨com, tag, deriveFin⟩ nfHon from funext fun q => by cases q <;> rfl]
      simp only [def2ExtractRun, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, hProbeEag, PMF.pure_bind, PMF.bind_apply,
        PMF.toOuterMeasure_apply]
      refine tsum_congr fun ⟨outs, stA, ws⟩ => ?_
      have hIff : (∃ e₁ ∈ ws.filterMap (fun w? => w?.map fun w => (w.key, com w.key)),
          ∃ e₂ ∈ ws.filterMap (fun w? => w?.map fun w => (w.key, com w.key)),
            e₁.1 ≠ e₂.1 ∧ e₁.2 = e₂.2) ↔
          (outs, stA, ws) ∈
            def2Branch2Event (VoleOracleTables.toVoleOracles ⟨com, tag, deriveFin⟩) := by
        simp only [def2Branch2Event, Set.mem_ofPred_eq, List.mem_filterMap,
          Option.map_eq_some_iff, VoleOracleTables.toVoleOracles]
        exact ⟨fun ⟨_, ⟨_, h1, w₁, h1', h1''⟩, _, ⟨_, h2, w₂, h2', h2''⟩, hne, hc⟩ => by
            subst h1' h1'' h2' h2''
            exact ⟨w₁, w₂, h1, h2, hne, hc⟩,
          fun ⟨w₁, w₂, h1, h2, hne, hc⟩ => ⟨_, ⟨some w₁, h1, w₁, rfl, rfl⟩,
            _, ⟨some w₂, h2, w₂, rfl, rfl⟩, hne, hc⟩⟩
      rw [PMF.pure_apply]
      dsimp only
      split_ifs with hdec
      · rw [mul_one, Set.indicator_of_mem (hIff.mp (@of_decide_eq_true _ _ hdec.symm))]
      · rw [mul_zero, Set.indicator_of_notMem
          (mt hIff.mpr (@of_decide_eq_false _ _ (Bool.eq_false_iff.mpr (Ne.symm hdec))))]
    rw [hEag, ← PMF.pi_uniformOfFintype, ← PMF.monad_bind_eq_bind,
      RandomOracle.interpret_prob_eq_memoize (fun _ => PMF.uniformOfFintype ComDigest) prog,
      ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    simpa only [div_eq_mul_inv] using
      (toOuterMeasure_le_of_support fun ⟨b, c⟩ hm hb => by
        cases (show b = true from hb)
        exact branch2Prog_support_coll p maxCtr B.qHon sim vithVerify tag deriveFin nfHon Ext A
          hm).trans
        (RandomOracle.toOuterMeasure_hasOutputCollision_runWith_memoize_uniform_le
          (branch2Prog_isQueryBounded p maxCtr sim vithVerify tag deriveFin B nfHon Ext A hB))
  ennreal_to_nnreal [Game.succProbability] using hTotal

end Branch1

/-! ### Public Headline Theorems and Certificates -/

public section

section HeadlineTheorems

variable {PK SK Target Preimage Key Prefix ComDigest Salt Context Challenge Nullifier Proof
  HQ HOut SimState : Type}

/-- Candidate-list simulation extractability transfers verbatim to `CExt.toExtractor p`. -/
theorem satisfiesSimExt_toExtractor_of_candidates
    [DecidableEq PK] [DecidableEq ComDigest] [DecidableEq Target] [DecidableEq Context]
    [DecidableEq Challenge] [DecidableEq Nullifier]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut)
    (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
      SimState)
    (CExt : VitHCandidateExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
      (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target
      Nullifier)
    {qSimH qSimP qCom qTag qDerive kMax : ℕ} {ε_ext : ℝ≥0}
    (hExt : SatisfiesSimExt p.vith sim CExt.candidates qSimH qSimP qCom qTag qDerive kMax ε_ext) :
    SatisfiesSimExt p.vith sim
      (fun st x pf => Option.toList <$> (CExt.toExtractor p).extract st x pf)
      qSimH qSimP qCom qTag qDerive kMax ε_ext := by
  intro O B hB
  let evalExt : (q : ExtQuery Key ComDigest Salt Context) →
      ProbComp (extReply Key ComDigest Salt Context Target Nullifier q) := fun q =>
    match q with
    | .com k => pure (O.com k)
    | .tag c salt ctx => pure (O.tag (c, salt, ctx))
    | .derive k ctx ctr => pure (O.derive (k, ctx, ctr))
  have hPick : ∀ x (ws : List (RedeemWitness Key Preimage ComDigest Salt)),
      ∃ w?, ProbComp.eval ((pickValidCandidate p x ws).run evalExt) = PMF.pure w? ∧
        ((∀ w ∈ w?.toList, ¬ (p.vith O).rel x w) ↔ (∀ w ∈ ws, ¬ (p.vith O).rel x w)) := by
    intro x ws
    induction ws with
    | nil => exact ⟨none, by simp [pickValidCandidate], by simp⟩
    | cons w rest ih =>
      dsimp only [pickValidCandidate]
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind, evalExt]
      let ok : Bool := validPolicyList p.validPK p.maxAnchorsCap x.policy &&
        voleValidBound p.maxShowsCap x.bound && decide (w.ctr < x.bound) &&
        decide (O.com w.key = w.com) && decide (O.derive (w.key, x.ctxRed, w.ctr) = x.nf) &&
        match x.policy[w.anchorIdx]? with
        | some pkI => decide (O.tag (w.com, w.salt, x.ctxIss) = p.sys.eval pkI w.preimage)
        | none => false
      have hok : ok = true ↔ (p.vith O).rel x w := by
        rw [p.vith_rel]
        have hRel := redeemRelBool_eq_true_iff p (fun _ : Key => ()) O x ((), w)
        cases hpol : x.policy[w.anchorIdx]? <;>
          simpa only [ok, redeemRelBool, hpol, Bool.and_eq_true, decide_eq_true_eq, true_and,
            and_assoc] using hRel
      by_cases h : ok = true
      · exact ⟨some w, by
            change ProbComp.eval ((if ok = true then pure (some w)
              else pickValidCandidate p x rest).run evalExt) = PMF.pure (some w)
            simp only [h, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure],
          ⟨fun h1 => (h1 w (by simp) (hok.mp h)).elim,
            fun h2 => (h2 w List.mem_cons_self (hok.mp h)).elim⟩⟩
      · obtain ⟨w?, hEval, hIff⟩ := ih
        exact ⟨w?, by
            change ProbComp.eval ((if ok = true then pure (some w)
              else pickValidCandidate p x rest).run evalExt) = PMF.pure w?
            simpa only [h, Bool.false_eq_true, ↓reduceIte] using hEval,
          hIff.trans ⟨fun hr w' hw' => (List.mem_cons.mp hw').elim
              (fun he => he ▸ mt hok.mpr h) (hr w'),
            fun hr w' hw' => hr w' (List.mem_cons_of_mem _ hw')⟩⟩
  have hEq : ProbComp.eval (simExtGame p.vith sim
      (fun st x pf => Option.toList <$> (CExt.toExtractor p).extract st x pf) O B) =
      ProbComp.eval (simExtGame p.vith sim CExt.candidates O B) := by
    unfold simExtGame
    simp only [ProbComp.eval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨pairs, stEnd⟩ _ => ?_
    suffices ∀ ps s,
        ProbComp.eval (simExtGame.checkAll p.vith sim
          (fun st x pf => Option.toList <$> (CExt.toExtractor p).extract st x pf) O evalExt
          stEnd ps s) =
        ProbComp.eval (simExtGame.checkAll p.vith sim CExt.candidates O evalExt stEnd ps s) from
      this pairs stEnd.simState
    intro ps
    induction ps with
    | nil => exact fun _ => rfl
    | cons hd tl ih =>
      intro s
      rcases hd with ⟨x, pf⟩
      dsimp only [simExtGame.checkAll, VitHCandidateExtractor.toExtractor]
      simp only [ProbOracleComp.run_map, ProbOracleComp.run_bind, ProbComp.eval_bind,
        ProbComp.eval_map, pmf_norm, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun ws _ => ?_
      obtain ⟨w?, hEval, hIff⟩ := hPick x ws
      rw [hEval, PMF.pure_bind]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨ok, s'⟩ _ => ?_
      rw [show (open Classical in decide (∀ w ∈ w?.toList, ¬ (p.vith O).rel x w)) =
          (open Classical in decide (∀ w ∈ ws, ¬ (p.vith O).rel x w)) from
        decide_eq_decide.mpr hIff]
      split_ifs
      · rfl
      · exact ih s'
  simpa only [Experiment.succProbability, Game.succProbability, hEq] using hExt O B hB

/-- Signing and hash query budget certificate for `def2SaltedForger`. -/
theorem def2SaltedForger_callBounded [DecidableEq PK] [DecidableEq Key]
    [DecidableEq ComDigest] [Fintype ComDigest] [Nonempty ComDigest] [Inhabited ComDigest]
    [Fintype Salt] [Nonempty Salt] [Inhabited Salt]
    [DecidableEq Context] [Inhabited Context] [DecidableEq Target]
    [Fintype Nullifier] [Nonempty Nullifier] [Inhabited Nullifier]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut) (maxCtr : ℕ) (B : RomDef2Budgets)
    (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
      SimState)
    (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
      OracleComp (fun _ : HQ => HOut) Bool)
    (Ext : VitHExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
      (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target
      Nullifier)
    (A : RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) (hB : RomDef2AdversaryBounded A B) :
    UOV.HashAndSign.ProbForgerCallBounded
      (def2SaltedForger p maxCtr B sim vithVerify Ext A)
      B.qIssue (B.qTag + B.qIssue + B.kMax * Ext.qTagPerCall + B.kMax) :=
  Internal.def2SaltedForger_callBounded p maxCtr sim vithVerify B Ext A hB

/-- Signing and hash query budget certificate for `def2SaltedForgerSharp`. -/
theorem def2SaltedForgerSharp_callBounded [DecidableEq PK] [DecidableEq Key]
    [DecidableEq ComDigest] [Fintype ComDigest] [Nonempty ComDigest] [Inhabited ComDigest]
    [DecidableEq Salt] [Fintype Salt] [Nonempty Salt] [Inhabited Salt]
    [DecidableEq Context] [Inhabited Context] [DecidableEq Target]
    [Fintype Nullifier] [Nonempty Nullifier] [Inhabited Nullifier]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut) (maxCtr : ℕ) (B : RomDef2Budgets)
    (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
      SimState)
    (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
      OracleComp (fun _ : HQ => HOut) Bool)
    (CExt : VitHCandidateExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
      (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target
      Nullifier)
    (A : RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) (hB : RomDef2AdversaryBounded A B) :
    UOV.HashAndSign.ProbForgerCallBounded
      (def2SaltedForgerSharp p maxCtr B sim vithVerify CExt A)
      B.qIssue (B.qTag + B.qIssue) :=
  Internal.def2SaltedForgerSharp_callBounded p maxCtr sim vithVerify B CExt A hB

/-- Uniform strict oracle-PPT certificate for `def2SaltedForgerWord` over `encParamInput`. -/
theorem isOraclePPTOn_def2SaltedForgerWord (W : WordVoleIhatBundle) (Ext : WordVitHExtractor)
    (A : WordRomDef2Adversary) :
    IsOraclePPTOn encParamInput encWordSaltedForgerOut (def2SaltedForgerWord W Ext A) :=
  Internal.isOraclePPTOn_def2SaltedForgerWord W Ext A

/-- Uniform strict oracle-PPT certificate for `def2SaltedForgerSharpWord` over `encParamInput`. -/
theorem isOraclePPTOn_def2SaltedForgerSharpWord (W : WordVoleIhatBundle)
    (CExt : WordVitHCandidateExtractor) (A : WordRomDef2Adversary) :
    IsOraclePPTOn encParamInput encWordSaltedForgerOut (def2SaltedForgerSharpWord W CExt A) :=
  Internal.isOraclePPTOn_def2SaltedForgerSharpWord W CExt A

/-- **Theorem 1A (VOLE-IHAT Strong Multi-Show Unforgeability)**: in the classical random-oracle
model for `(Com, Tag, Derive)` and internal `Pi_VitH` oracle `H`, any `B`-bounded adversary `A`
wins the strengthened Definition 2 unforgeability game `romDef2StrongGame` with probability at
most the sum of:
* `Pi_VitH` prefix-unpredictable ZK (`ε_zk`) and prefix-hit (`q'_H / |Prefix|`),
* `OHonestIssue` UOV inversion failure (`2 * q_Hon * ε_uov`) and honest-key decoupling
  (`2 * (C(q_Hon, 2) + q_Hon * q_Derive) / |Key|`),
* `Pi_VitH` oracle-aware simulation extractability (`ε_ext`),
* honest-nullifier reuse (`q_Redeem * (q_Derive + k_max * q_Ext^Derive + k_max) / |Nullifier|`),
* `Com` collision (`C(q_Com + k_max * q_Ext^Com + k_max, 2) / |ComDigest|`), and
* `q_KeyGen` times the salted-UOV `INV` / `PS` / salt-collision EUF-CMA bound for
  `def2SaltedForger` with hash budget `qTagTot = q_Tag + q_Issue + k_max * q_Ext^Tag + k_max`.

The `Derive` oracle in `VoleOracleTables.toVoleOracles` is truncated to `ctr < maxCtr` (returning
`default` for `ctr ≥ maxCtr`, matching `p.maxShowsCap = some maxCtr`). End-to-end asymptotic
composition with concrete `FAEST v3` VitH and `UOV` hardness assumptions remains tracked under
`#24661`. -/
theorem voleIhat_strongUnforgeability_le [DecidableEq PK] [DecidableEq Context]
    [DecidableEq Challenge] [DecidableEq Target] [DecidableEq Nullifier] [DecidableEq Prefix]
    [DecidableEq HQ] [Fintype HOut] [Nonempty HOut] [Fintype Prefix] [Nonempty Prefix]
    [Fintype Key] [DecidableEq Key] [Nonempty Key]
    [Fintype ComDigest] [DecidableEq ComDigest] [Inhabited ComDigest]
    [Fintype Salt] [DecidableEq Salt] [Inhabited Salt]
    [Fintype Context] [Inhabited Context] [Fintype Target] [Nonempty Target]
    [Fintype Nullifier] [Inhabited Nullifier] [Finite Preimage]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut) (prefixOfKey : Key → Prefix) (maxCtr : ℕ) (hCap : p.maxShowsCap = some maxCtr)
    (B : RomDef2Budgets)
    (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
      SimState)
    (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
      OracleComp (fun _ : HQ => HOut) Bool) {qVerify : ℕ}
    (hvVerify : ∀ O, (p.vith O).verify = vithVerify)
    (hqV : ∀ x pf, (vithVerify x pf).IsQueryBounded qVerify)
    (Ext : VitHExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
      (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target
      Nullifier)
    (A : RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) (hB : RomDef2AdversaryBounded A B)
    (hPreBal : ∀ wHat : Prefix,
      (Finset.univ.filter fun k : Key => prefixOfKey k = wHat).card * Fintype.card Prefix ≤
        Fintype.card Key)
    {ε_zk ε_uov ε_ext : ℝ≥0}
    (hZK : ∀ O,
      VoleVitH.SatisfiesPrefixUnpredictableZK
        (redeemRelBool p prefixOfKey O)
        (fun x pw s =>
          ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype HOut)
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
    let qTagTot := B.qTag + B.qIssue + B.kMax * Ext.qTagPerCall + B.kMax
    let forger := def2SaltedForger p maxCtr B sim vithVerify Ext A
    Game.succProbability (romDef2StrongGame p prefixOfKey maxCtr B.qHon vithVerify A) ≤
      ε_zk +
      ((B.qH + (B.qRedeem + B.kMax) * qVerify : ℕ) : ℝ≥0) * (Fintype.card Prefix : ℝ≥0)⁻¹ +
      2 * (B.qHon : ℝ≥0) * ε_uov +
      2 * ((B.qHon.choose 2 + B.qHon * B.qDerive : ℕ) : ℝ≥0) * (Fintype.card Key : ℝ≥0)⁻¹ +
      ε_ext +
      ((B.qRedeem * (B.qDerive + B.kMax * Ext.qDerivePerCall + B.kMax) : ℕ) : ℝ≥0) *
        (Fintype.card Nullifier : ℝ≥0)⁻¹ +
      (((B.qCom + B.kMax * Ext.qComPerCall + B.kMax).choose 2 : ℕ) : ℝ≥0) *
        (Fintype.card ComDigest : ℝ≥0)⁻¹ +
      (B.qKeyGen : ℝ≥0) *
        ((qTagTot + 1 : ℝ≥0) *
          Experiment.succProbability
            (Signature.targetExperiment p.sys.toRawScheme (fun _ => ProbComp.uniform Target)
              (UOV.HashAndSign.saltedInverter p.sys Salt qTagTot forger)) +
        Experiment.advantage
          (UOV.HashAndSign.psExperimentReal p.sys
            (UOV.HashAndSign.saltedPSDistinguisher p.sys Salt forger))
          (UOV.HashAndSign.psExperimentSim p.sys
            (UOV.HashAndSign.saltedPSDistinguisher p.sys Salt forger)) +
        ((B.qIssue * qTagTot + B.qIssue.choose 2 : ℕ) : ℝ≥0) *
          (Fintype.card Salt : ℝ≥0)⁻¹) := by
  intro qTagTot forger
  have hMain := Internal.def2Strong_le_of_branches p prefixOfKey maxCtr hCap B sim vithVerify
    hvVerify hqV Ext A hB hPreBal hZK hUOV hExt
  have hB1 := def2Branch1_le p maxCtr hCap B sim vithVerify Ext A hB
  have hB2 := def2Branch2_le p maxCtr B sim vithVerify Ext A hB
  have hB3 := Internal.def2Branch3_le p maxCtr B sim vithVerify Ext A hB
  refine hMain.trans ?_
  gcongr

/-- **Theorem 1B (Sharp Candidate-Extractor Variant)**: when the extractor comes from a `Tag`-free
`VitHCandidateExtractor` `CExt`, `def2SaltedForgerSharp` rejects unqueried `Tag` candidates using
its pre-extraction `tagLog`, shrinking the salted-UOV direct hash budget from
`q_Tag + q_Issue + k_max * q_Ext^Tag + k_max` down to `qTagSharp = q_Tag + q_Issue` at additive
cost `(k_max * CExt.qCand) / |Target|`.

As in Theorem 1A, `Derive` is truncated to `ctr < maxCtr` (returning `default` for `ctr ≥ maxCtr`,
matching `p.maxShowsCap = some maxCtr`), and end-to-end asymptotic composition with concrete
`FAEST v3` VitH and `UOV` hardness assumptions remains tracked under `#24661`. -/
theorem voleIhat_strongUnforgeability_sharp_le [DecidableEq PK] [DecidableEq Context]
    [DecidableEq Challenge] [DecidableEq Target] [DecidableEq Nullifier] [DecidableEq Prefix]
    [DecidableEq HQ] [Fintype HOut] [Nonempty HOut] [Fintype Prefix] [Nonempty Prefix]
    [Fintype Key] [DecidableEq Key] [Nonempty Key]
    [Fintype ComDigest] [DecidableEq ComDigest] [Inhabited ComDigest]
    [Fintype Salt] [DecidableEq Salt] [Inhabited Salt]
    [Fintype Context] [Inhabited Context] [Fintype Target] [Nonempty Target]
    [Fintype Nullifier] [Inhabited Nullifier] [Finite Preimage]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut) (prefixOfKey : Key → Prefix) (maxCtr : ℕ) (hCap : p.maxShowsCap = some maxCtr)
    (B : RomDef2Budgets)
    (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
      SimState)
    (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
      OracleComp (fun _ : HQ => HOut) Bool) {qVerify : ℕ}
    (hvVerify : ∀ O, (p.vith O).verify = vithVerify)
    (hqV : ∀ x pf, (vithVerify x pf).IsQueryBounded qVerify)
    (CExt : VitHCandidateExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
      (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target
      Nullifier)
    (A : RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) (hB : RomDef2AdversaryBounded A B)
    (hPreBal : ∀ wHat : Prefix,
      (Finset.univ.filter fun k : Key => prefixOfKey k = wHat).card * Fintype.card Prefix ≤
        Fintype.card Key)
    {ε_zk ε_uov ε_ext : ℝ≥0}
    (hZK : ∀ O,
      VoleVitH.SatisfiesPrefixUnpredictableZK
        (redeemRelBool p prefixOfKey O)
        (fun x pw s =>
          ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype HOut)
            ((p.vith O).prove x pw.2) s)
        (memoize fun _ => PMF.uniformOfFintype HOut) []
        ⟨sim.init, fun x s => ProbComp.eval ((sim.simP x).run s),
          fun q s => ProbComp.eval ((sim.simH q).run s)⟩
        B.qRedeem (B.qH + (B.qRedeem + B.kMax) * qVerify) (ε_zk : ℝ))
    (hUOV : ∀ kp ∈ (ProbComp.eval p.sys.keyGen).support, ∀ y,
      ProbComp.eval (p.sys.invert kp.2 y) none ≤ ε_uov ∧
      ∀ s, some s ∈ (ProbComp.eval (p.sys.invert kp.2 y)).support → p.sys.eval kp.1 s = y)
    (hExt : SatisfiesSimExt p.vith sim CExt.candidates
      B.qH B.qRedeem B.qCom (B.qTag + B.qIssue) B.qDerive B.kMax ε_ext) :
    let qTagSharp := B.qTag + B.qIssue
    let forger := def2SaltedForgerSharp p maxCtr B sim vithVerify CExt A
    Game.succProbability (romDef2StrongGame p prefixOfKey maxCtr B.qHon vithVerify A) ≤
      ε_zk +
      ((B.qH + (B.qRedeem + B.kMax) * qVerify : ℕ) : ℝ≥0) * (Fintype.card Prefix : ℝ≥0)⁻¹ +
      2 * (B.qHon : ℝ≥0) * ε_uov +
      2 * ((B.qHon.choose 2 + B.qHon * B.qDerive : ℕ) : ℝ≥0) * (Fintype.card Key : ℝ≥0)⁻¹ +
      ε_ext +
      ((B.qRedeem * (B.qDerive + B.kMax * (CExt.qDerivePerCall + CExt.qCand) + B.kMax) : ℕ) : ℝ≥0) *
        (Fintype.card Nullifier : ℝ≥0)⁻¹ +
      (((B.qCom + B.kMax * (CExt.qComPerCall + CExt.qCand) + B.kMax).choose 2 : ℕ) : ℝ≥0) *
        (Fintype.card ComDigest : ℝ≥0)⁻¹ +
      (B.qKeyGen : ℝ≥0) *
        ((qTagSharp + 1 : ℝ≥0) *
          Experiment.succProbability
            (Signature.targetExperiment p.sys.toRawScheme (fun _ => ProbComp.uniform Target)
              (UOV.HashAndSign.saltedInverter p.sys Salt qTagSharp forger)) +
        Experiment.advantage
          (UOV.HashAndSign.psExperimentReal p.sys
            (UOV.HashAndSign.saltedPSDistinguisher p.sys Salt forger))
          (UOV.HashAndSign.psExperimentSim p.sys
            (UOV.HashAndSign.saltedPSDistinguisher p.sys Salt forger)) +
        ((B.qIssue * qTagSharp + B.qIssue.choose 2 : ℕ) : ℝ≥0) *
          (Fintype.card Salt : ℝ≥0)⁻¹) +
      ((B.kMax * CExt.qCand : ℕ) : ℝ≥0) * (Fintype.card Target : ℝ≥0)⁻¹ := by
  intro qTagSharp forger
  have hExtW := satisfiesSimExt_toExtractor_of_candidates p sim CExt hExt
  have hMain := Internal.def2Strong_le_of_branches p prefixOfKey maxCtr hCap B sim vithVerify
    hvVerify hqV (CExt.toExtractor p) A hB hPreBal hZK hUOV hExtW
  have hB1 := def2Branch1_le p maxCtr hCap B sim vithVerify (CExt.toExtractor p) A hB
  have hB2 := def2Branch2_le p maxCtr B sim vithVerify (CExt.toExtractor p) A hB
  have hB3 := Internal.def2Branch3_sharp_le p maxCtr B
    (fun kp hkp y s hs => (hUOV kp hkp y).2 s hs) sim vithVerify CExt A hB
  refine (hMain.trans (add_le_add (add_le_add (add_le_add le_rfl hB1) hB2) hB3)).trans_eq ?_
  dsimp only [qTagSharp, VitHCandidateExtractor.toExtractor]
  ac_rfl

/-- **Corollary 1C (Composition with `UOV.HashAndSign.retryTrapdoorSystem`)**: when VOLE-IHAT
instantiates `p.sys = UOV.HashAndSign.retryTrapdoorSystem base K₂` with per-attempt inversion
failure at most `q_retry`, Theorem 1A transfers directly across retry caps `K₂ -> K₁`: the
`OHonestIssue` failure slack is bounded by `2 * q_Hon * q_retry ^ K₂`, and the `PS` advantage at
`K₂` shifts to `K₁` with additive slack `q_KeyGen * (q_Issue * q_retry ^ min K₁ K₂)` via
`UOV.HashAndSign.advantage_psExperiment_retry_shift_le`. -/
theorem voleIhat_strongUnforgeability_retryTrapdoorSystem_le [DecidableEq PK] [DecidableEq Context]
    [DecidableEq Challenge] [DecidableEq Target] [DecidableEq Nullifier] [DecidableEq Prefix]
    [DecidableEq HQ] [Fintype HOut] [Nonempty HOut] [Fintype Prefix] [Nonempty Prefix]
    [Fintype Key] [DecidableEq Key] [Nonempty Key]
    [Fintype ComDigest] [DecidableEq ComDigest] [Inhabited ComDigest]
    [Fintype Salt] [DecidableEq Salt] [Inhabited Salt]
    [Fintype Context] [Inhabited Context] [Fintype Target] [Nonempty Target]
    [Fintype Nullifier] [Inhabited Nullifier] [Finite Preimage]
    (base : UOV.HashAndSign.TrapdoorPreimageSystem PK SK Target Preimage) (K₁ K₂ : ℕ)
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut)
    (hsys : p.sys = UOV.HashAndSign.retryTrapdoorSystem base K₂)
    (prefixOfKey : Key → Prefix) (maxCtr : ℕ) (hCap : p.maxShowsCap = some maxCtr)
    (B : RomDef2Budgets)
    (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
      SimState)
    (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
      OracleComp (fun _ : HQ => HOut) Bool) {qVerify : ℕ}
    (hvVerify : ∀ O, (p.vith O).verify = vithVerify)
    (hqV : ∀ x pf, (vithVerify x pf).IsQueryBounded qVerify)
    (Ext : VitHExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
      (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target
      Nullifier)
    (A : RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) (hB : RomDef2AdversaryBounded A B)
    (hPreBal : ∀ wHat : Prefix,
      (Finset.univ.filter fun k : Key => prefixOfKey k = wHat).card * Fintype.card Prefix ≤
        Fintype.card Key)
    {ε_zk q_retry ε_ext : ℝ≥0}
    (hZK : ∀ O,
      VoleVitH.SatisfiesPrefixUnpredictableZK
        (redeemRelBool p prefixOfKey O)
        (fun x pw s =>
          ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype HOut)
            ((p.vith O).prove x pw.2) s)
        (memoize fun _ => PMF.uniformOfFintype HOut) []
        ⟨sim.init, fun x s => ProbComp.eval ((sim.simP x).run s),
          fun q s => ProbComp.eval ((sim.simH q).run s)⟩
        B.qRedeem (B.qH + (B.qRedeem + B.kMax) * qVerify) (ε_zk : ℝ))
    (hBase : ∀ kp ∈ (ProbComp.eval base.keyGen).support, ∀ y,
      ProbComp.eval (base.invert kp.2 y) none ≤ q_retry ∧
      ∀ s, some s ∈ (ProbComp.eval (base.invert kp.2 y)).support → base.eval kp.1 s = y)
    (hExt : SatisfiesSimExt p.vith sim (fun st x pf => Option.toList <$> Ext.extract st x pf)
      B.qH B.qRedeem B.qCom (B.qTag + B.qIssue) B.qDerive B.kMax ε_ext) :
    let qTagTot := B.qTag + B.qIssue + B.kMax * Ext.qTagPerCall + B.kMax
    let forger := def2SaltedForger p maxCtr B sim vithVerify Ext A
    let psDist := UOV.HashAndSign.saltedPSDistinguisher p.sys Salt forger
    Game.succProbability (romDef2StrongGame p prefixOfKey maxCtr B.qHon vithVerify A) ≤
      ε_zk +
      ((B.qH + (B.qRedeem + B.kMax) * qVerify : ℕ) : ℝ≥0) * (Fintype.card Prefix : ℝ≥0)⁻¹ +
      2 * (B.qHon : ℝ≥0) * q_retry ^ K₂ +
      2 * ((B.qHon.choose 2 + B.qHon * B.qDerive : ℕ) : ℝ≥0) * (Fintype.card Key : ℝ≥0)⁻¹ +
      ε_ext +
      ((B.qRedeem * (B.qDerive + B.kMax * Ext.qDerivePerCall + B.kMax) : ℕ) : ℝ≥0) *
        (Fintype.card Nullifier : ℝ≥0)⁻¹ +
      (((B.qCom + B.kMax * Ext.qComPerCall + B.kMax).choose 2 : ℕ) : ℝ≥0) *
        (Fintype.card ComDigest : ℝ≥0)⁻¹ +
      (B.qKeyGen : ℝ≥0) *
        ((qTagTot + 1 : ℝ≥0) *
          Experiment.succProbability
            (Signature.targetExperiment p.sys.toRawScheme (fun _ => ProbComp.uniform Target)
              (UOV.HashAndSign.saltedInverter p.sys Salt qTagTot forger)) +
        (Experiment.advantage
          (UOV.HashAndSign.psExperimentReal (UOV.HashAndSign.retryTrapdoorSystem base K₁) psDist)
          (UOV.HashAndSign.psExperimentSim (UOV.HashAndSign.retryTrapdoorSystem base K₁) psDist) +
          (B.qIssue : ℝ≥0) * q_retry ^ min K₁ K₂) +
        ((B.qIssue * qTagTot + B.qIssue.choose 2 : ℕ) : ℝ≥0) *
          (Fintype.card Salt : ℝ≥0)⁻¹) := by
  intro qTagTot forger psDist
  have hUOV : ∀ kp ∈ (ProbComp.eval p.sys.keyGen).support, ∀ y,
      ProbComp.eval (p.sys.invert kp.2 y) none ≤ ((q_retry ^ K₂ : ℝ≥0) : ℝ≥0∞) ∧
      ∀ s, some s ∈ (ProbComp.eval (p.sys.invert kp.2 y)).support → p.sys.eval kp.1 s = y :=
    fun kp hkp y => by
      rw [hsys] at hkp ⊢
      exact ⟨by simpa [UOV.HashAndSign.retryTrapdoorSystem, OracleComp.eval_retrySome_none,
            ENNReal.coe_pow] using pow_le_pow_left (hBase kp hkp y).1 K₂,
        fun s hs => (hBase kp hkp y).2 s (OracleComp.mem_support_eval_retrySome hs)⟩
  have hThm1A := voleIhat_strongUnforgeability_le p prefixOfKey maxCtr hCap B sim vithVerify
    hvVerify hqV Ext A hB hPreBal hZK hUOV hExt
  have hShift := UOV.HashAndSign.advantage_psExperiment_retry_shift_le base psDist
    (UOV.HashAndSign.saltedPSDistinguisher_queryBound p.sys forger
      (def2SaltedForger_callBounded p maxCtr B sim vithVerify Ext A hB))
    (fun kp hkp y => (hBase kp hkp y).1) K₁ K₂
  rw [← hsys] at hShift
  refine hThm1A.trans ?_
  gcongr

end HeadlineTheorems

end

/-! ### Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private noncomputable def witnessBaseSys :
    UOV.HashAndSign.TrapdoorPreimageSystem Unit Unit (Fin 32) (Fin 32) where
  keyGen := pure ((), ())
  eval _ s := s
  invert _ y := pure (some y)
  samplePreimage _ := ProbComp.uniform (Fin 32)

private noncomputable def witnessParams (K : ℕ) :
    VoleIhatParams Unit Unit (Fin 32) (Fin 32) (Fin 32) (Fin 32) (Fin 32) Unit Unit (Fin 32) Unit
      Unit Unit where
  sys := UOV.HashAndSign.retryTrapdoorSystem witnessBaseSys K
  validPK _ := true
  keyGen_validPK _ _ := rfl
  maxAnchorsCap := none
  maxShowsCap := some 1
  vith O :=
    { rel := RedeemRel (fun _ => true) (some 1) none
        (UOV.HashAndSign.retryTrapdoorSystem witnessBaseSys K).eval O
      prove := fun _ _ => pure none
      verify := fun _ _ => pure false }
  vith_rel _ _ _ := Iff.rfl

private def witnessSim :
    ProbPrefixSim (RedeemInstance Unit Unit Unit (Fin 32)) (Fin 32) Unit Unit Unit
      (List (Unit × Unit)) where
  init := []
  simP _ s := pure (none, s)
  simH q s := pure (((), none), match s.lookup q with | some _ => s | none => (q, ()) :: s)

private def witnessCandExt :
    VitHCandidateExtractor (List (Unit × Unit)) (RedeemInstance Unit Unit Unit (Fin 32))
      (RedeemWitness (Fin 32) (Fin 32) (Fin 32) (Fin 32)) Unit (Fin 32) (Fin 32) (Fin 32) Unit
      (Fin 32) (Fin 32) where
  candidates _ _ _ := pure []
  qCand := 0
  qComPerCall := 0
  qDerivePerCall := 0
  candBound _ _ _ := le_rfl
  comBounded _ _ _ := .pure [] 0
  tagFree _ _ _ := .pure [] 0
  deriveBounded _ _ _ := .pure [] 0

private lemma witness_hPreBal :
    ∀ wHat : Fin 32,
      (Finset.univ.filter fun k : Fin 32 => k = wHat).card * Fintype.card (Fin 32) ≤
        Fintype.card (Fin 32) := fun _ => by simp [Finset.filter_eq']

private lemma witness_hBase :
    ∀ kp ∈ (ProbComp.eval witnessBaseSys.keyGen).support, ∀ y,
      ProbComp.eval (witnessBaseSys.invert kp.2 y) none ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
      ∀ s, some s ∈ (ProbComp.eval (witnessBaseSys.invert kp.2 y)).support →
        witnessBaseSys.eval kp.1 s = y := fun _ _ _ =>
  ⟨by simp [witnessBaseSys], fun _ hs => by
    simpa [witnessBaseSys, ProbComp.eval_pure, PMF.mem_support_pure_iff] using hs⟩

private lemma witness_hZK (K : ℕ) (B : RomDef2Budgets) :
    ∀ O, VoleVitH.SatisfiesPrefixUnpredictableZK
      (redeemRelBool (witnessParams K) id O)
      (fun x pw s =>
        ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype Unit)
          (((witnessParams K).vith O).prove x pw.2) s)
      (memoize fun _ => PMF.uniformOfFintype Unit) []
      ⟨witnessSim.init, fun x s => ProbComp.eval ((witnessSim.simP x).run s),
        fun q s => ProbComp.eval ((witnessSim.simH q).run s)⟩
      B.qRedeem (B.qH + (B.qRedeem + B.kMax) * 0) ((0 : ℝ≥0) : ℝ) := by
  intro O prog _ _
  let hM := memoize fun _ : Unit => PMF.uniformOfFintype Unit
  let prove' := fun x (pw : Fin 32 × RedeemWitness (Fin 32) (Fin 32) (Fin 32) (Fin 32)) s =>
    ProbOracleComp.runWith hM (((witnessParams K).vith O).prove x pw.2) s
  let sim' : PrefixSim (RedeemInstance Unit Unit Unit (Fin 32)) (Fin 32) Unit Unit
      (fun _ => Unit) (List (Unit × Unit)) :=
    ⟨witnessSim.init, fun x s => ProbComp.eval ((witnessSim.simP x).run s),
      fun q s => ProbComp.eval ((witnessSim.simH q).run s)⟩
  have hStep : ∀ q (st : IdealPVState (List (Unit × Unit)) (Fin 32)),
      (idealPVHandler (redeemRelBool (witnessParams K) id O) sim' q st).map
        (fun (r, st') => (r, st'.sim)) =
      realPVHandler (redeemRelBool (witnessParams K) id O) prove' hM q st.sim := by
    intro q st
    rcases q with ⟨x, w⟩ | hq
    · dsimp only [idealPVHandler, realPVHandler, sim', prove', witnessSim, witnessParams]
      split_ifs <;> simp [ProbOracleComp.runWith_pure, StateT.run, ProbComp.eval_pure]
    · dsimp only [idealPVHandler, realPVHandler, sim', hM, witnessSim, memoize]
      cases hlk : st.sim.lookup hq with
      | some u =>
        cases u
        simp [StateT.run, ProbComp.eval_pure, hlk]
      | none =>
        have hUnif : PMF.uniformOfFintype Unit = PMF.pure () :=
          PMF.ext fun _ => by simp [PMF.uniformOfFintype_apply]
        simp [StateT.run, ProbComp.eval_pure, hlk, hUnif]
  have hEq : idealPVGame (redeemRelBool (witnessParams K) id O) sim' prog =
      realPVGame (redeemRelBool (witnessParams K) id O) prove' hM [] prog := by
    dsimp only [idealPVGame, realPVGame]
    rw [← ProbOracleComp.runWith_map_state
      (idealPVHandler (redeemRelBool (witnessParams K) id O) sim')
      (realPVHandler (redeemRelBool (witnessParams K) id O) prove' hM)
      (fun st => st.sim) hStep prog ⟨[], [], []⟩, PMF.map_comp]
    rfl
  rw [← hEq, Game.advantage_self, NNReal.coe_zero]
  exact add_nonneg le_rfl ENNReal.toReal_nonneg

private lemma witness_hExtCand (K : ℕ) (B : RomDef2Budgets) :
    SatisfiesSimExt (witnessParams K).vith witnessSim witnessCandExt.candidates
      B.qH B.qRedeem B.qCom (B.qTag + B.qIssue) B.qDerive B.kMax 0 := by
  intro O adv _
  suffices ProbComp.eval (simExtGame (witnessParams K).vith witnessSim witnessCandExt.candidates
      O adv) true = 0 by
    simp [Experiment.succProbability, Game.succProbability, this]
  unfold simExtGame
  simp only [ProbComp.eval_bind, PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun ⟨pairs, stEnd⟩ => mul_eq_zero.mpr (Or.inr ?_)
  generalize stEnd.simState = s
  induction pairs generalizing s with
  | nil => simp [simExtGame.checkAll]
  | cons hd tl ih =>
    dsimp only [simExtGame.checkAll, witnessParams, runVerifySimH]
    rw [OracleComp.interpret_pure, StateT.run_pure]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply, PMF.pure_bind,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact tsum_eq_zero_iff.mpr fun _ => mul_eq_zero.mpr (Or.inr (ih s))

/-- Concrete non-vacuity witness instantiating Theorem 1A (`voleIhat_strongUnforgeability_le`),
Theorem 1B (`voleIhat_strongUnforgeability_sharp_le`), and Corollary 1C
(`voleIhat_strongUnforgeability_retryTrapdoorSystem_le`) at nontrivial parameters (`|Key| = |Salt|
= |Target| = |ComDigest| = |Nullifier| = 32`, `K₁ = 2`, `K₂ = 3`, `q_retry = 1 / 4`, all query
budgets positive). -/
private example :
    let B : RomDef2Budgets := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1⟩
    let A : RomDef2Adversary Unit Unit (Fin 32) (Fin 32) (Fin 32) (Fin 32) (Fin 32) Unit Unit
      (Fin 32) Unit Unit Unit := PFunctor.FreeM.pure []
    let p := witnessParams 3
    let vithVerify : RedeemInstance Unit Unit Unit (Fin 32) → Unit →
      OracleComp (fun _ : Unit => Unit) Bool := fun _ _ => pure false
    let Ext := witnessCandExt.toExtractor p
    let f1 := def2SaltedForger p 1 B witnessSim vithVerify Ext A
    let f2 := def2SaltedForgerSharp p 1 B witnessSim vithVerify witnessCandExt A
    let baseBound : ℝ≥0 :=
      ((1 + (1 + 1) * 0 : ℕ) : ℝ≥0) * (32 : ℝ≥0)⁻¹ +
      2 * (1 : ℝ≥0) * (1 / 4 : ℝ≥0) ^ 3 +
      2 * ((Nat.choose 1 2 + 1 * 1 : ℕ) : ℝ≥0) * (32 : ℝ≥0)⁻¹ +
      ((1 * (1 + 1 * 0 + 1) : ℕ) : ℝ≥0) * (32 : ℝ≥0)⁻¹ +
      (((1 + 1 * 0 + 1).choose 2 : ℕ) : ℝ≥0) * (32 : ℝ≥0)⁻¹
    Game.succProbability (romDef2StrongGame p id 1 B.qHon vithVerify A) ≤
      baseBound + (1 : ℝ≥0) *
        (((1 + 1 + 1 * 0 + 1 : ℕ) + 1 : ℝ≥0) *
          Experiment.succProbability
            (Signature.targetExperiment p.sys.toRawScheme (fun _ => ProbComp.uniform (Fin 32))
              (UOV.HashAndSign.saltedInverter p.sys (Fin 32) 3 f1)) +
        (Experiment.advantage
          (UOV.HashAndSign.psExperimentReal (UOV.HashAndSign.retryTrapdoorSystem witnessBaseSys 2)
            (UOV.HashAndSign.saltedPSDistinguisher p.sys (Fin 32) f1))
          (UOV.HashAndSign.psExperimentSim (UOV.HashAndSign.retryTrapdoorSystem witnessBaseSys 2)
            (UOV.HashAndSign.saltedPSDistinguisher p.sys (Fin 32) f1)) +
          (1 : ℝ≥0) * (1 / 4 : ℝ≥0) ^ min 2 3) +
        ((1 * 3 + Nat.choose 1 2 : ℕ) : ℝ≥0) * (32 : ℝ≥0)⁻¹) ∧
    Game.succProbability (romDef2StrongGame p id 1 B.qHon vithVerify A) ≤
      baseBound + (1 : ℝ≥0) *
        (((1 + 1 : ℕ) + 1 : ℝ≥0) *
          Experiment.succProbability
            (Signature.targetExperiment p.sys.toRawScheme (fun _ => ProbComp.uniform (Fin 32))
              (UOV.HashAndSign.saltedInverter p.sys (Fin 32) 2 f2)) +
        Experiment.advantage
          (UOV.HashAndSign.psExperimentReal p.sys
            (UOV.HashAndSign.saltedPSDistinguisher p.sys (Fin 32) f2))
          (UOV.HashAndSign.psExperimentSim p.sys
            (UOV.HashAndSign.saltedPSDistinguisher p.sys (Fin 32) f2)) +
        ((1 * 2 + Nat.choose 1 2 : ℕ) : ℝ≥0) * (32 : ℝ≥0)⁻¹) +
      ((1 * 0 : ℕ) : ℝ≥0) * (32 : ℝ≥0)⁻¹ := by
  intro B A p vithVerify Ext f1 f2 baseBound
  have hB : RomDef2AdversaryBounded A B :=
    ⟨.pure _ _, .pure _ _, .pure _ _, .pure _ _, .pure _ _, .pure _ _, .pure _ _, .pure _ _,
      Nat.zero_le 1⟩
  have hqV : ∀ x pf, (vithVerify x pf).IsQueryBounded 0 := fun _ _ => .pure false 0
  have hUOV3 : ∀ kp ∈ (ProbComp.eval p.sys.keyGen).support, ∀ y,
      ProbComp.eval (p.sys.invert kp.2 y) none ≤ (((1 / 4 : ℝ≥0) ^ 3 : ℝ≥0) : ℝ≥0∞) ∧
      ∀ s, some s ∈ (ProbComp.eval (p.sys.invert kp.2 y)).support → p.sys.eval kp.1 s = y :=
    fun kp hkp y =>
      ⟨by simpa only [p, witnessParams, UOV.HashAndSign.retryTrapdoorSystem,
            OracleComp.eval_retrySome_none, ENNReal.coe_pow] using
          pow_le_pow_left (witness_hBase kp hkp y).1 3,
        fun s hs => (witness_hBase kp hkp y).2 s (OracleComp.mem_support_eval_retrySome hs)⟩
  have h1C := voleIhat_strongUnforgeability_retryTrapdoorSystem_le witnessBaseSys 2 3 p rfl id 1
    rfl B witnessSim vithVerify (fun _ => rfl) hqV Ext A hB witness_hPreBal (witness_hZK 3 B)
    witness_hBase (satisfiesSimExt_toExtractor_of_candidates p witnessSim witnessCandExt
      (witness_hExtCand 3 B))
  have h1B := voleIhat_strongUnforgeability_sharp_le p id 1 rfl B witnessSim vithVerify
    (fun _ => rfl) hqV witnessCandExt A hB witness_hPreBal (witness_hZK 3 B) hUOV3
    (witness_hExtCand 3 B)
  exact ⟨by simpa [B, Ext, f1, baseBound, witnessCandExt, VitHCandidateExtractor.toExtractor] using
      h1C,
    by simpa [B, f2, baseBound, witnessCandExt] using h1B⟩

section WordWitnesses

open Turing.MultiTapeTM

private noncomputable def witnessWordSys : UOV.HashAndSign.WordTrapdoorPreimageSystem where
  keyGen n := do
    let k ← BitString.sampleList (n + 1)
    return (k, k)
  targetLen n := n + 1
  eval n _ s := normalizeBits (n + 1) s
  invert n _ y := pure (some (normalizeBits (n + 1) y))
  samplePreimage n _ := BitString.sampleList (n + 1)
  keyGen_ppt := by realize_ppt
  targetLen_poly := by polytime
  eval_poly := by polytime
  eval_length n _ s := normalizeBits_length (n + 1) s
  invert_ppt := by realize_ppt
  samplePreimage_ppt := by realize_ppt

private noncomputable def witnessWordBundle : WordVoleIhatBundle where
  sys := witnessWordSys
  comLen n := n + 1
  saltLen n := n + 1
  nfLen n := n + 1
  sigCap n := 2 * n + 8
  maxCtr n := n + 1
  qKeyGenBound n := n + 1
  qHon n := n + 1
  validPK n pk := decide (pk.length = n + 1)
  maxAnchorsCap n := some (n + 1)
  simInit _ := [false]
  simP n _ s := pure (some (List.replicate (n + 1) true), s)
  simH _ q s := pure ((q, none), s)
  vithVerify _ _ pf := (fun r => !pf.isEmpty && !r.isEmpty) <$>
    (List.take 1 <$> OracleComp.query pf)
  comLen_poly := by polytime
  saltLen_poly := by polytime
  nfLen_poly := by polytime
  sigCap_poly := by polytime
  qKeyGenBound_poly := by polytime
  maxCtr_poly := by polytime
  qHon_poly := by polytime
  validPK_poly := by polytime
  keyGen_validPK n kp hkp := by
    supp_cases hkp
      [witnessWordSys, BitString.eval_sampleList, BitString.mem_support_uniformList_iff]
      with ⟨k, hk, rfl⟩
    exact decide_eq_true hk
  maxAnchorsCap_poly := by polytime
  simInit_poly := by polytime
  simP_ppt := by realize_ppt
  simH_ppt := by realize_ppt
  vithVerify_ppt := by
    have hEq : (fun p : WordVerifyIn => liftDetVerify
        ((fun r => !p.pf.isEmpty && !r.isEmpty) <$> (List.take 1 <$> OracleComp.query p.pf))) =
        fun p => do
          let r ← List.take 1 <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), p.pf)
          return !p.pf.isEmpty && !r.isEmpty := by
      funext p
      simp only [liftDetVerify, map_eq_pure_bind, bind_assoc, pure_bind,
        OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure]
    rw [hEq]
    realize_ppt
  simH_growth := ⟨1, 0, fun _ _ _ _ h => by
    supp_cases h
    exact Nat.le_add_right _ _⟩
  simP_growth := ⟨4, 1, fun n x s _ h => by
    supp_cases h
    refine ⟨Nat.le_add_right _ _, ?_⟩
    simp only [encOption_some, encBits_apply, List.length_cons, List.length_replicate, pow_one]
    omega⟩

private noncomputable def witnessWordAdv : WordRomDef2Adversary where
  prog n := do
    let pk ← List.take (n + 1) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), encWordRomDef2QuerySum (.inr (.inr (.inl ()))))
    return [⟨[pk], [false], [true], [false], 1, List.replicate (n + 1) false, [true]⟩]
  prog_ppt := by realize_ppt

private def witnessExtQuery : List Bool :=
  encSum encBits (encSum (encProd encBits (encProd encBits encBits))
    (encProd encBits (encProd encBits encNat))) (.inl [true])

private noncomputable def witnessWordExt : WordVitHExtractor where
  extractProg inp := do
    let c ← List.take (inp.secParam + 1) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), witnessExtQuery)
    return some ⟨[true], 0, [true], c, List.replicate (inp.secParam + 1) false, 0⟩
  qExt _ := 1
  extractProg_ppt := by realize_ppt
  extractProg_qBound _ :=
    ((isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query ((), witnessExtQuery))).bind_pure

private def witnessCandQuery : List Bool :=
  encSum encBits (encProd encBits (encProd encBits encNat)) (.inl [true])

private noncomputable def witnessWordCandExt : WordVitHCandidateExtractor where
  candProg inp := do
    let c ← List.take (inp.secParam + 1) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), witnessCandQuery)
    return [⟨[true], 0, [true], c, List.replicate (inp.secParam + 1) false, 0⟩]
  qCand _ := 1
  qExt _ := 1
  candProg_ppt := by realize_ppt
  candProg_candBound _ := ProbOracleComp.outputSatisfies_bind _ fun _ => le_rfl
  candProg_qBound _ :=
    ((isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query ((), witnessCandQuery))).bind_pure

/-- Concrete non-vacuity witness instantiating both `isOraclePPTOn_def2SaltedForgerWord` and
`isOraclePPTOn_def2SaltedForgerSharpWord` on concrete nontrivial inhabitants of all four uniform
word-level PPT structures (`WordVoleIhatBundle`, `WordRomDef2Adversary`, `WordVitHExtractor`, and
`WordVitHCandidateExtractor`). -/
private example :
    ∃ (W : WordVoleIhatBundle) (A : WordRomDef2Adversary)
      (Ext : WordVitHExtractor) (CExt : WordVitHCandidateExtractor),
      W.validPK 0 [false] = true ∧ W.validPK 0 [] = false ∧
      W.comLen 0 = 1 ∧ W.maxCtr 0 = 1 ∧
      IsOraclePPTOn encParamInput encWordSaltedForgerOut (def2SaltedForgerWord W Ext A) ∧
      IsOraclePPTOn encParamInput encWordSaltedForgerOut
        (def2SaltedForgerSharpWord W CExt A) :=
  ⟨witnessWordBundle, witnessWordAdv, witnessWordExt, witnessWordCandExt, rfl, rfl, rfl, rfl,
    isOraclePPTOn_def2SaltedForgerWord witnessWordBundle witnessWordExt witnessWordAdv,
    isOraclePPTOn_def2SaltedForgerSharpWord witnessWordBundle witnessWordCandExt witnessWordAdv⟩

end WordWitnesses

end NonVacuityWitnesses

end Cslib.Crypto.AnonymousToken.VoleIHAT
