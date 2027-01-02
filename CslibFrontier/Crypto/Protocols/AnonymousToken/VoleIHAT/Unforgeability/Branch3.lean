/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Unforgeability.SaltedForger
import CslibFrontier.Languages.Probabilistic.Oracle.LazyDraw
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# VOLE-IHAT Unforgeability: Phase-A Key-Embedding Coupling and Branches 3A & 3B

Proves the shared Phase-A key-embedding coupling (`def2Flat_embed_phaseA_eq`), the shared outer
averaging and per-anchor pointwise reduction templates, and both Branch 3 bounds:

* `def2Branch3_le` (Branch 3A, standard extractors);
* `def2Branch3_sharp_le` (Branch 3B, `Tag`-free candidate extractors).
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleIHAT.Internal

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.AnonymousToken.VoleVitH
open scoped ENNReal NNReal

variable {PK SK Target Preimage Key Prefix ComDigest Salt Context Challenge Nullifier Proof
  HQ HOut SimState : Type}

local notation "VParams" =>
  VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ HOut
local notation "VSim" =>
  ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut SimState
local notation "VVerify" =>
  RedeemInstance PK Context Challenge Nullifier → Proof → OracleComp (fun _ : HQ => HOut) Bool
local notation "VAdv" =>
  RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ HOut
local notation "VTuple" =>
  Def2Tuple (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof)
local notation "VFlatSt" =>
  Def2FlatState SimState PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof
local notation "VEagerSt" =>
  Def2ForgerEagerState SimState PK SK ComDigest Salt Context Target
local notation "VExt" =>
  VitHExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
    (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target Nullifier
local notation "VCExt" =>
  VitHCandidateExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
    (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target Nullifier
local notation "VExtSpec" => extReply Key ComDigest Salt Context Target Nullifier
local notation "VWit" => RedeemWitness Key Preimage ComDigest Salt
local notation "VSys" => UOV.HashAndSign.TrapdoorPreimageSystem PK SK Target Preimage
local notation "VPostCore" =>
  PK → SimState → List (ComDigest × Context) → List (((ComDigest × Context) × Salt) × Target) →
    List VTuple → ProbOracleComp VExtSpec ((ComDigest × Context) × (Salt × Option Preimage))
local notation "VTables" =>
  VoleOracleTables Key ComDigest Salt Context Target Nullifier
local notation "VOracles" =>
  VoleOracles Key ComDigest Salt Context Target Nullifier

/-! ### Shared Phase-A Key-Embedding Coupling -/

section PhaseACoupling

private def filterIssued (a : ℕ) (ics : List (ℕ × PK × Context × ComDigest)) :
    List (ComDigest × Context) :=
  (ics.filter fun (a', _, _, _) => decide (a' = a)).reverse.map fun (_, _, ctxIss, c) => (c, ctxIss)

private lemma not_mem_filterIssued_iff (a : ℕ) (ics : List (ℕ × PK × Context × ComDigest))
    (c : ComDigest) (ctxIss : Context) :
    (c, ctxIss) ∉ filterIssued a ics ↔
      ∀ r ∈ ics, ¬ (r.1 = a ∧ r.2.2.1 = ctxIss ∧ r.2.2.2 = c) := by
  simp only [filterIssued, List.mem_map, List.mem_reverse, List.mem_filter, decide_eq_true_eq,
    not_exists, not_and]
  refine ⟨fun h ⟨i, pk, ctx', c'⟩ hr hi hctx hc => h (i, pk, ctx', c') ⟨hr, hi⟩ (Prod.ext hc hctx),
    fun h ⟨i, pk, ctx', c'⟩ ⟨hr, hi⟩ heq => ?_⟩
  rcases Prod.mk.inj heq with ⟨hc, hctx⟩
  exact h (i, pk, ctx', c') hr hi hctx hc

private lemma filterIssued_append_singleton (a i : ℕ) (pkI : PK) (ctxIss : Context)
    (c : ComDigest) (ics : List (ℕ × PK × Context × ComDigest)) :
    filterIssued a (ics ++ [(i, pkI, ctxIss, c)]) =
      if i = a then (c, ctxIss) :: filterIssued a ics else filterIssued a ics := by
  unfold filterIssued
  by_cases h : i = a <;> simp [h, List.filter_append]

private def flatToTag {maxCtr qHon : ℕ}
    (com : Key → ComDigest) (deriveFin : Key × Context × Fin maxCtr → Nullifier)
    (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier)
    (q : FlatROQuery Key ComDigest Salt Context maxCtr qHon) :
    ProbOracleComp (fun _ : (ComDigest × Context) × Salt => Target)
      (flatROReply Key ComDigest Salt Context Target Nullifier maxCtr qHon q) :=
  match q with
  | .com k => pure (com k)
  | .tag c salt ctx => ProbOracleComp.query ((c, ctx), salt)
  | .derive k ctx ctr => pure (deriveFin (k, ctx, ctr))
  | .nfHon h ctx ctr => pure (nfHon (h, ctx, ctr))

private noncomputable def def2FlatToTagProg [DecidableEq PK] [Fintype Salt] [Nonempty Salt]
    [Inhabited Nullifier] (p : VParams) (maxCtr qHon : ℕ) (sim : VSim) (vithVerify : VVerify)
    (com : Key → ComDigest) (deriveFin : Key × Context × Fin maxCtr → Nullifier)
    (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier) (A : VAdv) :
    ProbOracleComp (fun _ : (ComDigest × Context) × Salt => Target) (List VTuple × VFlatSt) :=
  ProbOracleComp.simulate (flatToTag com deriveFin nfHon)
    (def2FlatProg p maxCtr qHon sim vithVerify A)

private lemma def2FlatToTagProg_eager_eq [DecidableEq PK] [Fintype Salt] [Nonempty Salt]
    [Inhabited Nullifier] (p : VParams) (maxCtr qHon : ℕ) (sim : VSim) (vithVerify : VVerify)
    (com : Key → ComDigest) (tag : ComDigest × Salt × Context → Target)
    (deriveFin : Key × Context × Fin maxCtr → Nullifier)
    (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier) (A : VAdv) :
    OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle
        fun ((c, ctx), salt) => PMF.pure (tag (c, salt, ctx)))
      (def2FlatToTagProg p maxCtr qHon sim vithVerify com deriveFin nfHon A) =
    ProbOracleComp.runWith
      (def2FlatHandler p maxCtr qHon sim vithVerify ⟨com, tag, deriveFin⟩ nfHon)
      A ⟨sim.init, [], [], [], []⟩ := by
  rw [← def2FlatProg_eval_eq, def2FlatToTagProg]
  change OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
    fun q : (ComDigest × Context) × Salt => ProbComp.eval (pure (tag (q.1.1, q.2, q.1.2)))) _ = _
  rw [← ProbOracleComp.eval_run, ProbOracleComp.run_simulate]
  congr 2
  funext q
  cases q <;> rfl

/-- Observable Phase-A summary preserved identically by key-embedding. -/
private structure PhaseAView (Out SimState PK ComDigest Context S : Type) where
  outs : List Out
  simState : SimState
  anchorPk : Option PK
  signed : List (ComDigest × Context)
  tagState : S

private def flatPhaseAView {S : Type} (a : ℕ) :
    (List VTuple × VFlatSt) × S → PhaseAView VTuple SimState PK ComDigest Context S
  | ((outs, stF), s) =>
    ⟨outs, stF.simState, stF.keys[a]?.map IHAT.KeyPair.pk, filterIssued a stF.issuedComs, s⟩

private def forgerPhaseAView {S : Type} (a : ℕ) :
    ((List VTuple × VEagerSt) × List (ComDigest × Context)) × S →
    PhaseAView VTuple SimState PK ComDigest Context S
  | (((outs, stS), sg), s) => ⟨outs, stS.simState, stS.anchors[a]?.map Prod.fst, sg, s⟩

private def embedMkCore (a : ℕ) (stF : VFlatSt) : VEagerSt :=
  ⟨stF.simState, stF.keys.mapIdx fun j kp => (kp.pk, if j = a then none else some kp.sk),
    stF.honMeta, [], []⟩

section EmbedSim

variable [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier] {S : Type}
  (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ HOut) (maxCtr qHon : ℕ)
  (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
    SimState)
  (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
    OracleComp (fun _ : HQ => HOut) Bool)
  (com : Key → ComDigest) (deriveFin : Key × Context × Fin maxCtr → Nullifier)
  (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier)
  (hTag : ((ComDigest × Context) × Salt) → StateT S PMF Target) (a : ℕ)

private noncomputable def embedFlatStepWith (dK : PMF (PK × SK))
    (q : HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof)
    (x : VFlatSt × S) :
    PMF (((fun _ : HQ => HOut) ⊕ₒ romDef2Reply PK SK Target Preimage Key ComDigest Salt Context
        Challenge Nullifier Proof) q × (VFlatSt × S)) :=
  match q with
  | .inr (.inr .keyGen) =>
    (if x.1.keys.length = a then dK else ProbComp.eval p.sys.keyGen).map fun kp =>
      (kp.1, ({ x.1 with keys := x.1.keys ++ [⟨kp.1, kp.2⟩] }, x.2))
  | q =>
    (ProbOracleComp.runWith hTag (ProbOracleComp.simulate (flatToTag com deriveFin nfHon)
      ((def2FlatStep p maxCtr qHon sim vithVerify q).run x.1)) x.2).map
      fun ((r, stF'), s') => (r, (stF', s'))

private noncomputable def embedCoreStep (recordTagOnNone : Bool) (kp : PK × SK)
    (q : HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof)
    (y : (VEagerSt × List (ComDigest × Context)) × S) :
    PMF (((fun _ : HQ => HOut) ⊕ₒ romDef2Reply PK SK Target Preimage Key ComDigest Salt Context
        Challenge Nullifier Proof) q × ((VEagerSt × List (ComDigest × Context)) × S)) :=
  (evalForgerTag p.sys hTag kp.2
    ((def2SaltedForgerStepEager p maxCtr qHon sim vithVerify com deriveFin nfHon kp.1 a
      recordTagOnNone q).run y.1.1) y.1.2 y.2).map
    fun (((r, stS'), sg'), s') => (r, ((stripForgerSt stS', sg'), s'))

private lemma embedFlatStepWith_keys_eq (dK : PMF (PK × SK))
    (q : HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof)
    (hne : q ≠ .inr (.inr .keyGen)) {x : VFlatSt × S} {r x'}
    (hm : (r, x') ∈ (embedFlatStepWith p maxCtr qHon sim vithVerify com deriveFin nfHon hTag a
      dK q x).support) : x'.1.keys = x.1.keys := by
  rcases x with ⟨stF, s⟩
  have hOut : OutputSatisfies (fun y => y.2.keys = stF.keys)
      ((def2FlatStep p maxCtr qHon sim vithVerify q).run stF) := by
    rcases q with _ | eq | dq
    · exact outputSatisfies_bind _ fun _ => rfl
    · cases eq with
      | com _ | tag _ _ _ => exact outputSatisfies_bind _ fun _ => rfl
      | derive _ _ _ =>
        dsimp only [def2FlatStep, StateT.run]
        split_ifs
        · exact outputSatisfies_bind _ fun _ => rfl
        · exact rfl
    · cases dq with
      | keyGen => exact (hne rfl).elim
      | issue i _ _ =>
        dsimp only [def2FlatStep, StateT.run]
        cases stF.keys[i]? with
        | none => exact rfl
        | some _ =>
          exact outputSatisfies_bind _ fun _ => outputSatisfies_bind _ fun _ =>
            outputSatisfies_bind _ fun _ => rfl
      | honestIssue i _ =>
        dsimp only [def2FlatStep, StateT.run]
        cases stF.keys[i]? <;> exact rfl
      | honestRedeem h _ _ _ _ _ =>
        dsimp only [def2FlatStep, def2FlatRedeemTail, StateT.run]
        cases stF.honMeta[h]? with
        | none => exact rfl
        | some _ =>
          dsimp only
          split_ifs
          all_goals first
            | exact rfl
            | exact outputSatisfies_bind _ fun _ => outputSatisfies_bind _ fun ⟨pf?, _⟩ => by
                cases pf? with
                | none => exact rfl
                | some _ => exact outputSatisfies_bind _ fun _ => rfl
  have hStep : embedFlatStepWith p maxCtr qHon sim vithVerify com deriveFin nfHon hTag a dK q
        (stF, s) =
      (ProbOracleComp.runWith hTag (ProbOracleComp.simulate (flatToTag com deriveFin nfHon)
        ((def2FlatStep p maxCtr qHon sim vithVerify q).run stF)) s).map
        fun ((r, stF'), s') => (r, (stF', s')) := by
    rcases q with _ | _ | dq
    · rfl
    · rfl
    · cases dq <;> first | exact (hne rfl).elim | rfl
  rw [hStep] at hm
  supp_cases hm with ⟨⟨⟨_, _⟩, _⟩, hm₁, _, rfl⟩
  exact OutputSatisfies.of_mem_support_runWith (outputSatisfies_simulate _ hOut) hm₁

private lemma embedFlat_to_core_step (recordTagOnNone : Bool)
    (hIdem : recordTagOnNone = true → ∀ q s t s',
      (t, s') ∈ (hTag q s).support → hTag q s' = PMF.pure (t, s')) (kp : PK × SK)
    (q : HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof)
    (x : VFlatSt × S) (hInv : ∀ (ha : a < x.1.keys.length), x.1.keys[a] = ⟨kp.1, kp.2⟩) :
    (embedFlatStepWith p maxCtr qHon sim vithVerify com deriveFin nfHon hTag a (PMF.pure kp) q
      x).map (fun (r, y) => (r, ((embedMkCore a y.1, filterIssued a y.1.issuedComs), y.2))) =
    embedCoreStep p maxCtr qHon sim vithVerify com deriveFin nfHon hTag a recordTagOnNone kp q
      ((embedMkCore a x.1, filterIssued a x.1.issuedComs), x.2) := by
  rcases x with ⟨stF, s⟩
  rcases q with hq | eq | dq
  · simp [embedFlatStepWith, embedCoreStep, def2FlatStep, def2SaltedForgerStepEager, forgerStepCore,
      StateT.run, embedMkCore, stripForgerSt, ProbOracleComp.simulate_sample, runWith_norm,
      pmf_norm, Function.comp_def]
  · cases eq with
    | com _ | tag _ _ _ =>
      simp [embedFlatStepWith, embedCoreStep, def2FlatStep, def2SaltedForgerStepEager,
        forgerStepCore, StateT.run, flatToTag, auxForgerToEager, ProbOracleComp.simulate_query,
        runWith_norm, embedMkCore, stripForgerSt, pmf_norm, Function.comp_def]
    | derive _ _ ctr =>
      dsimp only [embedFlatStepWith, embedCoreStep, def2FlatStep, def2SaltedForgerStepEager,
        forgerStepCore, StateT.run, stripForgerSt]
      by_cases hc : ctr < maxCtr <;>
        simp [hc, flatToTag, auxForgerToEager, ProbOracleComp.simulate_query,
          ProbOracleComp.simulate_pure, runWith_norm, embedMkCore, pmf_norm]
  · cases dq with
    | keyGen =>
      dsimp only [embedFlatStepWith, embedCoreStep, def2SaltedForgerStepEager, forgerStepCore,
        StateT.run, embedMkCore, stripForgerSt]
      by_cases hlen : stF.keys.length = a <;>
        simp [hlen, List.mapIdx_append, ProbOracleComp.simulate_sample,
          ProbOracleComp.simulate_pure, pmf_norm, Function.comp_def]
    | honestIssue i _ =>
      dsimp only [embedFlatStepWith, embedCoreStep, def2FlatStep, def2SaltedForgerStepEager,
        forgerStepCore, StateT.run, embedMkCore, stripForgerSt]
      by_cases hi : i < stF.keys.length <;>
        simp [hi, ProbOracleComp.simulate_pure, runWith_norm, pmf_norm]
    | issue i ctx c =>
      dsimp only [embedFlatStepWith, embedCoreStep, def2FlatStep, def2SaltedForgerStepEager,
        forgerStepCore, StateT.run, embedMkCore, stripForgerSt]
      by_cases hi : i < stF.keys.length
      · by_cases hia : i = a
        · subst hia
          have hka := hInv hi
          simp only [List.getElem?_eq_getElem hi, List.getElem?_mapIdx, Option.map_some, ↓reduceIte,
            hka, flatToTag, auxForgerToEager, ProbOracleComp.simulate_bind,
            ProbOracleComp.simulate_sample, ProbOracleComp.simulate_query,
            ProbOracleComp.simulate_pure, runWith_norm, ProbComp.eval_uniform, evalForgerTag_bind,
            evalForgerTag_sign, pmf_norm, Function.comp_def]
          refine PMF.bind_congr_on_support _ _ _ fun salt _ =>
            PMF.bind_congr_on_support _ _ _ fun ⟨t, s₁⟩ ht =>
              PMF.bind_congr_on_support _ _ _ fun s? _ => ?_
          cases s? with
          | some _ => simp [ProbOracleComp.simulate_pure, filterIssued_append_singleton]
          | none =>
            cases hrec : recordTagOnNone
            · simp [ProbOracleComp.simulate_pure, filterIssued_append_singleton]
            · simp only [↓reduceIte, auxForgerToEager, ProbOracleComp.simulate_bind,
                ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, pure_bind,
                evalForgerTag_bind, evalForgerTag_hash, evalForgerTag_pure,
                filterIssued_append_singleton, pmf_norm, Function.comp_def]
              rw [hIdem hrec _ _ _ _ ht]
              simp
        · simp [List.getElem?_eq_getElem hi, List.getElem?_mapIdx, hia, flatToTag, auxForgerToEager,
            ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
            ProbOracleComp.simulate_query, runWith_norm, ProbComp.eval_uniform,
            filterIssued_append_singleton, pmf_norm, Function.comp_def]
      · simp [List.getElem?_eq_none (Nat.le_of_not_lt hi), List.getElem?_mapIdx,
          ProbOracleComp.simulate_pure, runWith_norm, pmf_norm]
    | honestRedeem h P ctxRed chal Bd ctr =>
      dsimp only [embedFlatStepWith, embedCoreStep, def2FlatStep, def2FlatRedeemTail,
        def2SaltedForgerStepEager, forgerStepCore, forgerRedeemTail, StateT.run, embedMkCore,
        stripForgerSt]
      cases stF.honMeta[h]? with
      | none => simp [ProbOracleComp.simulate_pure, runWith_norm, pmf_norm]
      | some hm =>
        by_cases hcond : (validPolicyList p.validPK p.maxAnchorsCap P && decide (hm.1 ∈ P) &&
            voleValidBound p.maxShowsCap Bd && decide (ctr < Bd)) = true
        · simp only [hcond, ↓reduceIte]
          split_ifs
          all_goals
            simp only [flatToTag, auxForgerToEager, ProbOracleComp.simulate_bind,
              ProbOracleComp.simulate_query, ProbOracleComp.simulate_sample, pure_bind,
              runWith_norm, evalForgerTag_bind, evalForgerTag_sample, pmf_norm, Function.comp_def]
            refine PMF.bind_congr_on_support _ _ _ fun ⟨pf?, s₁⟩ _ => by
              cases pf? <;>
                simp [ProbOracleComp.simulate_map, ProbOracleComp.simulate_sample,
                  ProbOracleComp.simulate_pure, runWith_norm, pmf_norm, Function.comp_def]
        · simp [hcond, ProbOracleComp.simulate_pure, runWith_norm, pmf_norm]

private lemma embedFlat_keysAt_inv (kp : PK × SK)
    (q : HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof)
    (x : VFlatSt × S) (hInv : ∀ ha : a < x.1.keys.length, x.1.keys[a] = ⟨kp.1, kp.2⟩)
    {r x'} (hm : (r, x') ∈ (embedFlatStepWith p maxCtr qHon sim vithVerify com deriveFin nfHon hTag
      a (PMF.pure kp) q x).support) :
    ∀ ha : a < x'.1.keys.length, x'.1.keys[a] = ⟨kp.1, kp.2⟩ := by
  rcases x with ⟨stF, s⟩
  rcases x' with ⟨stF', s'⟩
  by_cases hq : q = .inr (.inr .keyGen)
  · subst hq
    dsimp only [embedFlatStepWith] at hm
    split_ifs at hm with hlen
    · supp_cases hm
      intro ha
      simp [List.getElem_append_right, hlen]
    · supp_cases hm
      intro ha
      have ha' : a < stF.keys.length := by
        simp only [List.length_append, List.length_singleton] at ha
        omega
      simpa [List.getElem_append_left ha'] using hInv ha'
  · have hk := embedFlatStepWith_keys_eq p maxCtr qHon sim vithVerify com deriveFin nfHon hTag a
      (PMF.pure kp) q hq hm
    exact fun ha => Option.some.inj (by
      rw [← List.getElem?_eq_getElem ha, hk, List.getElem?_eq_getElem (hk ▸ ha), hInv (hk ▸ ha)])

private lemma embedFlat_presample_full (A : VAdv) (s₀ : S) :
    ProbOracleComp.runWith (embedFlatStepWith p maxCtr qHon sim vithVerify com deriveFin nfHon
        hTag a (ProbComp.eval p.sys.keyGen)) A (⟨sim.init, [], [], [], []⟩, s₀) =
      (ProbComp.eval p.sys.keyGen).bind fun kp =>
        ProbOracleComp.runWith (embedFlatStepWith p maxCtr qHon sim vithVerify com deriveFin nfHon
          hTag a (PMF.pure kp)) A (⟨sim.init, [], [], [], []⟩, s₀) :=
  ProbOracleComp.runWith_presample_state
    (embedFlatStepWith p maxCtr qHon sim vithVerify com deriveFin nfHon hTag a)
    (ProbComp.eval p.sys.keyGen) (fun x => x.1.keys[a]?.map fun kp => (kp.pk, kp.sk))
    (⟨sim.init, [], [], [], []⟩, s₀) rfl (fun q ⟨stF, s⟩ => by
      by_cases hq : q = .inr (.inr .keyGen)
      · subst hq
        by_cases hlen : stF.keys.length = a
        · simp only [embedFlatStepWith, hlen, ↓reduceIte]
          exact ProbOracleComp.presample_draw_step (by simp [hlen])
            (fun kp => by simp [hlen]) (fun _ => by simp [hlen, pmf_norm])
        · simp only [embedFlatStepWith, hlen, ↓reduceIte]
          refine ProbOracleComp.presample_indep_step _ (fun r y hm => ?_) (fun _ => by simp [hlen])
          supp_cases hm
          by_cases ha : a < stF.keys.length
          · rw [List.getElem?_append_left ha]
          · rw [List.getElem?_eq_none, List.getElem?_eq_none]
            · dsimp only
              omega
            · simp only [List.length_append, List.length_singleton]
              omega
      · refine ProbOracleComp.presample_indep_step _ (fun r x' hm => by
            simp [embedFlatStepWith_keys_eq p maxCtr qHon sim vithVerify com deriveFin nfHon hTag a
              (ProbComp.eval p.sys.keyGen) q hq hm])
          (fun _ => by
            rcases q with _ | _ | dq
            · rfl
            · rfl
            · cases dq <;> first | exact (hq rfl).elim | rfl)) A

private lemma def2Flat_embed_phaseA_eq (recordTagOnNone : Bool)
    (hIdem : recordTagOnNone = true → ∀ q s t s',
      (t, s') ∈ (hTag q s).support → hTag q s' = PMF.pure (t, s'))
    (A : VAdv) (s₀ : S) :
    (ProbOracleComp.runWith hTag
      (def2FlatToTagProg p maxCtr qHon sim vithVerify com deriveFin nfHon A) s₀).map
        (flatPhaseAView a) =
    (ProbComp.eval p.sys.keyGen).bind fun kp =>
      (evalForgerTag p.sys hTag kp.2 ((ProbOracleComp.simulateState
        (def2SaltedForgerStepEager p maxCtr qHon sim vithVerify com deriveFin nfHon kp.1 a
          recordTagOnNone) A).run ⟨sim.init, [], [], [], []⟩) [] s₀).map (forgerPhaseAView a) := by
  have hFlatEq : ProbOracleComp.runWith hTag
        (def2FlatToTagProg p maxCtr qHon sim vithVerify com deriveFin nfHon A) s₀ =
      (ProbOracleComp.runWith (embedFlatStepWith p maxCtr qHon sim vithVerify com deriveFin nfHon
          hTag a (ProbComp.eval p.sys.keyGen)) A (⟨sim.init, [], [], [], []⟩, s₀)).map
        fun (outs, (stF, s')) => ((outs, stF), s') := by
    rw [def2FlatToTagProg, def2FlatProg, ProbOracleComp.simulate_simulateState,
      ProbOracleComp.runWith_simulateState]
    congr 2
    funext q ⟨stF, s⟩
    rcases q with _ | _ | dq
    · rfl
    · rfl
    · cases dq <;> try rfl
      simp [embedFlatStepWith, def2FlatStep, StateT.run, ProbOracleComp.simulate_sample,
        runWith_norm, pmf_norm, Function.comp_def]
  rw [hFlatEq,
    embedFlat_presample_full p maxCtr qHon sim vithVerify com deriveFin nfHon hTag a A s₀,
    PMF.map_comp, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun kp _ => ?_
  let coreView (x : List VTuple × ((VEagerSt × List (ComDigest × Context)) × S)) :
      PhaseAView VTuple SimState PK ComDigest Context S :=
    ⟨x.1, x.2.1.1.simState, x.2.1.1.anchors[a]?.map Prod.fst, x.2.1.2, x.2.2⟩
  have hStrip : (evalForgerTag p.sys hTag kp.2 ((ProbOracleComp.simulateState
        (def2SaltedForgerStepEager p maxCtr qHon sim vithVerify com deriveFin nfHon kp.1 a
          recordTagOnNone) A).run ⟨sim.init, [], [], [], []⟩) [] s₀).map (forgerPhaseAView a) =
      (ProbOracleComp.runWith
        (embedCoreStep p maxCtr qHon sim vithVerify com deriveFin nfHon hTag a recordTagOnNone kp)
        A ((⟨sim.init, [], [], [], []⟩, []), s₀)).map coreView := by
    rw [evalForgerTag_simulateState, PMF.map_comp]
    simpa only [PMF.map_comp, Function.comp_def, forgerPhaseAView, coreView, stripForgerSt] using
      congrArg (PMF.map coreView) (ProbOracleComp.runWith_map_state
        (fun q x => (evalForgerTag p.sys hTag kp.2
          ((def2SaltedForgerStepEager p maxCtr qHon sim vithVerify com deriveFin nfHon kp.1 a
            recordTagOnNone q).run x.1.1) x.1.2 x.2).map fun (((r, stS'), sg'), s') =>
            (r, ((stS', sg'), s')))
        (embedCoreStep p maxCtr qHon sim vithVerify com deriveFin nfHon hTag a recordTagOnNone kp)
        (fun ⟨⟨stS, sg⟩, s'⟩ => ((stripForgerSt stS, sg), s')) (fun q ⟨⟨stS, sg⟩, s'⟩ => by
          simpa only [embedCoreStep, def2SaltedForgerStepEager, StateT.run,
            ProbOracleComp.simulate_map, evalForgerTag_map, PMF.map_comp, Function.comp_def] using
            congrArg (fun m => (evalForgerTag p.sys hTag kp.2
              (ProbOracleComp.simulate (auxForgerToEager com deriveFin nfHon) m) sg s').map
              fun (((r, st'), sg'), s'') => (r, ((st', sg'), s'')))
              (forgerStepCore_strip p maxCtr qHon sim vithVerify kp.1 a recordTagOnNone q stS))
        A ((⟨sim.init, [], [], [], []⟩, []), s₀))
  have hDet := congrArg (PMF.map coreView) (ProbOracleComp.runWith_map_state_of_invariant
    (embedFlatStepWith p maxCtr qHon sim vithVerify com deriveFin nfHon hTag a (PMF.pure kp))
    (embedCoreStep p maxCtr qHon sim vithVerify com deriveFin nfHon hTag a recordTagOnNone kp)
    (fun x => ((embedMkCore a x.1, filterIssued a x.1.issuedComs), x.2))
    (fun x => ∀ ha : a < x.1.keys.length, x.1.keys[a] = ⟨kp.1, kp.2⟩)
    (fun q x hInv _ _ hm => embedFlat_keysAt_inv p maxCtr qHon sim vithVerify com deriveFin nfHon
      hTag a kp q x hInv hm)
    (embedFlat_to_core_step p maxCtr qHon sim vithVerify com deriveFin nfHon hTag a recordTagOnNone
      hIdem kp)
    A (⟨sim.init, [], [], [], []⟩, s₀) (fun ha => by simp at ha))
  simp only [embedMkCore, filterIssued, List.mapIdx_nil, List.filter_nil, List.reverse_nil,
    List.map_nil, coreView] at hDet
  rw [hStrip, ← hDet, PMF.map_comp]
  refine PMF.map_congr_on_support _ _ _ fun ⟨outs, ⟨stF, s'⟩⟩ _ => ?_
  simp only [Function.comp_def, flatPhaseAView, List.getElem?_mapIdx, Option.map_map]
  rfl

end EmbedSim

end PhaseACoupling

/-! ### Shared Branch-3 Decomposition & Pointwise Reduction Template -/

section Branch3Shared

private def def2Branch3At [DecidableEq PK] (p : VParams) (O : VOracles) (a : ℕ) :
    Set (List VTuple × VFlatSt × List (Option VWit)) :=
  {x | ∃ t w, ∃ (ha : a < x.2.1.keys.length) (hidx : w.anchorIdx < t.policy.length),
    (t, some w) ∈ x.1.zip x.2.2 ∧ x.2.1.keys[a].pk = t.policy[w.anchorIdx] ∧
    (∀ r ∈ x.2.1.issuedComs, ¬ (r.1 = a ∧ r.2.2.1 = t.ctxIss ∧ r.2.2.2 = w.com)) ∧
    O.tag (w.com, w.salt, t.ctxIss) = p.sys.eval x.2.1.keys[a].pk w.preimage}

private lemma flatPhaseAView_anchor_eq {S β γ : Type} (a : ℕ)
    (μA : PMF ((List VTuple × VFlatSt) × S)) (μP : SimState → List VTuple → PMF β)
    (mkOut : List VTuple → VFlatSt → S → β → γ)
    (AncSet : Set γ) (PostSet : PK → List (ComDigest × Context) → S → List VTuple → Set β)
    (hHit : ∀ outs stA s (ha : a < stA.keys.length) b,
      mkOut outs stA s b ∈ AncSet ↔
        b ∈ PostSet stA.keys[a].pk (filterIssued a stA.issuedComs) s outs)
    (hMiss : ∀ outs stA s, ¬ a < stA.keys.length → ∀ b, mkOut outs stA s b ∉ AncSet) :
    (μA.bind fun ((outs, stA), s) => (μP stA.simState outs).map (mkOut outs stA s)).toOuterMeasure
        AncSet =
      ∑' v, (μA.map (flatPhaseAView a)) v *
        match v.anchorPk with
        | none => 0
        | some pkStar =>
          (μP v.simState v.outs).toOuterMeasure (PostSet pkStar v.signed v.tagState v.outs) := by
  rw [PMF.toOuterMeasure_bind_apply, tsum_map_mul _ (flatPhaseAView a)]
  refine tsum_congr fun ⟨⟨outs, stA⟩, s⟩ => congrArg _ ?_
  dsimp only [flatPhaseAView]
  by_cases ha : a < stA.keys.length
  · rw [List.getElem?_eq_getElem ha, Option.map_some, PMF.toOuterMeasure_map_apply]
    exact congrArg _ (Set.ext (hHit outs stA s ha))
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt ha), Option.map_none,
      PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
    intro b
    simp [Set.indicator, Set.mem_preimage, hMiss outs stA s ha b]

private lemma toOuterMeasure_cons_eq_of_iff {α : Type} (μ : PMF (List α)) (hd : α)
    (S₁ S₂ : Set (List α)) (hIff : ∀ tl, hd :: tl ∈ S₁ ↔ tl ∈ S₂) :
    (μ.bind fun tl => PMF.pure (hd :: tl)).toOuterMeasure S₁ = μ.toOuterMeasure S₂ := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun tl => ?_
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases h : tl ∈ S₂
  · simp only [(hIff tl).mpr h, ↓reduceIte, Set.indicator_of_mem h, mul_one]
  · simp only [mt (hIff tl).mp h, ↓reduceIte, Set.indicator_of_notMem h, mul_zero]

section Branch3Common

variable [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier]
  (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ HOut) (maxCtr : ℕ) (B : RomDef2Budgets)
  (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
    SimState)
  (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
    OracleComp (fun _ : HQ => HOut) Bool)
  (A : RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ HOut)

private lemma def2ExtractRun_keys_length_le (Ext : VExt) (tbl : VTables maxCtr)
    (nfHon : Fin B.qHon × Context × Fin maxCtr → Nullifier) (hB : RomDef2AdversaryBounded A B)
    {x} (hx : x ∈ (def2ExtractRun p maxCtr B.qHon sim vithVerify Ext tbl nfHon A).support) :
    x.2.1.keys.length ≤ B.qKeyGen := by
  rw [def2ExtractRun_eq_bind, ← def2FlatProg_eval_eq] at hx
  supp_cases hx with ⟨⟨outs, stA⟩, hA, ws, _, rfl⟩
  exact (OutputSatisfies.of_mem_support_eval_run
    (def2FlatProg_inv p maxCtr sim vithVerify B A hB) hA).2.1

private lemma mul_qKeyGen_unwrap_eq_sum [DecidableEq ComDigest] [DecidableEq Context]
    [DecidableEq Target] {S : Type} (hKGPos : 0 < B.qKeyGen) (recordTagOnNone : Bool)
    (postCore : VPostCore) (com : Key → ComDigest)
    (deriveFin : Key × Context × Fin maxCtr → Nullifier)
    (nfHon : Fin B.qHon × Context × Fin maxCtr → Nullifier)
    (hTag : ((ComDigest × Context) × Salt) → StateT S PMF Target) (s₀ : S) :
    (B.qKeyGen : ℝ≥0∞) *
      ((ProbComp.eval p.sys.keyGen).bind fun kp =>
        (ProbOracleComp.runWith hTag (saltedForgerToHashProg p.sys kp.1 kp.2
          (def2SaltedForgerOfCoreEager p maxCtr B sim vithVerify A recordTagOnNone postCore com
            deriveFin nfHon kp.1)) s₀).map Prod.fst) true =
    ∑ a : Fin ((B.qKeyGen - 1) + 1),
      ((ProbComp.eval p.sys.keyGen).bind fun kp =>
        (ProbOracleComp.runWith hTag (saltedForgerToHashProg p.sys kp.1 kp.2
          (def2SaltedForgerOfCoreEagerAt p maxCtr B sim vithVerify A recordTagOnNone postCore com
            deriveFin nfHon a.val kp.1)) s₀).map Prod.fst) true := by
  have hUnwrap : ∀ kp : PK × SK,
      (ProbOracleComp.runWith hTag (saltedForgerToHashProg p.sys kp.1 kp.2
        (def2SaltedForgerOfCoreEager p maxCtr B sim vithVerify A recordTagOnNone postCore com
          deriveFin nfHon kp.1)) s₀).map Prod.fst =
      (PMF.uniformOfFintype (Fin ((B.qKeyGen - 1) + 1))).bind fun aStar =>
        (ProbOracleComp.runWith hTag (saltedForgerToHashProg p.sys kp.1 kp.2
          (def2SaltedForgerOfCoreEagerAt p maxCtr B sim vithVerify A recordTagOnNone postCore com
            deriveFin nfHon aStar.val kp.1)) s₀).map Prod.fst := fun kp => by
    rw [def2SaltedForgerOfCoreEager, saltedForgerToHashProg_runWith_sample_bind, PMF.map_bind,
      ProbComp.eval_unifFin]
  simp_rw [hUnwrap]
  rw [PMF.bind_comm, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PMF.uniformOfFintype_apply,
    show (Fintype.card (Fin ((B.qKeyGen - 1) + 1)) : ℝ≥0∞) = (B.qKeyGen : ℝ≥0∞) by
      simp [Nat.sub_add_cancel hKGPos],
    ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hKGPos)) (ENNReal.natCast_ne_top _),
    one_mul]

private lemma def2Branch3_pointwise_of_post [DecidableEq ComDigest] [DecidableEq Context]
    [DecidableEq Target] {S : Type} (com : Key → ComDigest)
    (deriveFin : Key × Context × Fin maxCtr → Nullifier)
    (nfHon : Fin B.qHon × Context × Fin maxCtr → Nullifier)
    (hTag : ((ComDigest × Context) × Salt) → StateT S PMF Target) (s₀ : S)
    (a : ℕ) (recordTagOnNone : Bool)
    (hIdem : recordTagOnNone = true → ∀ q s t s',
      (t, s') ∈ (hTag q s).support → hTag q s' = PMF.pure (t, s'))
    (postCore : VPostCore)
    (score : List VTuple → SimState → PK → List (ComDigest × Context) → S → ℝ≥0∞)
    (hPost : ∀ (kp : PK × SK), kp ∈ (ProbComp.eval p.sys.keyGen).support →
      ∀ outs stS signed s',
        (((outs, stS), signed), s') ∈ (evalForgerTag p.sys hTag kp.2
          ((ProbOracleComp.simulateState
            (def2SaltedForgerStepEager p maxCtr B.qHon sim vithVerify com deriveFin nfHon kp.1 a
              recordTagOnNone) A).run ⟨sim.init, [], [], [], []⟩) [] s₀).support →
        a < stS.anchors.length → stS.signedAtStar = signed →
        score outs stS.simState kp.1 signed s' ≤
          ((evalForgerTag p.sys hTag kp.2
            (liftExtToForgerEager maxCtr com deriveFin
              (postCore kp.1 stS.simState signed stS.tagLog outs)) signed s').bind
            fun (((mStar, (rStar, sigStar)), sg'), s'') =>
              (hTag (mStar, rStar) s'').map fun (yStar, _) =>
                p.sys.check kp.1 yStar sigStar && !sg'.contains mStar) true) :
    (∑' v, ((ProbOracleComp.runWith hTag
        (def2FlatToTagProg p maxCtr B.qHon sim vithVerify com deriveFin nfHon A) s₀).map
        (flatPhaseAView a)) v *
      match v.anchorPk with
      | none => 0
      | some pkStar => score v.outs v.simState pkStar v.signed v.tagState) ≤
    ((ProbComp.eval p.sys.keyGen).bind fun kp =>
      (ProbOracleComp.runWith hTag (saltedForgerToHashProg p.sys kp.1 kp.2
        (def2SaltedForgerOfCoreEagerAt p maxCtr B sim vithVerify A recordTagOnNone postCore com
          deriveFin nfHon a kp.1)) s₀).map Prod.fst) true := by
  rw [def2Flat_embed_phaseA_eq p maxCtr B.qHon sim vithVerify com deriveFin nfHon hTag a
    recordTagOnNone hIdem A s₀, tsum_bind_mul, PMF.bind_apply]
  refine tsum_le_tsum fun kp => ?_
  by_cases hkp : kp ∈ (ProbComp.eval p.sys.keyGen).support
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [tsum_map_mul _ (forgerPhaseAView a)]
    dsimp only [saltedForgerToHashProg, def2SaltedForgerOfCoreEagerAt]
    rw [ProbOracleComp.simulateState_bind, StateT.run_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_bind, PMF.map_bind, PMF.bind_bind, PMF.bind_apply]
    refine tsum_le_tsum fun ⟨⟨⟨outs, stS⟩, signed⟩, s'⟩ => ?_
    by_cases hsupp : (((outs, stS), signed), s') ∈ (evalForgerTag p.sys hTag kp.2
        ((ProbOracleComp.simulateState
          (def2SaltedForgerStepEager p maxCtr B.qHon sim vithVerify com deriveFin nfHon kp.1 a
            recordTagOnNone) A).run ⟨sim.init, [], [], [], []⟩) [] s₀).support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hInv := forgerPhaseA_inv p maxCtr B.qHon sim vithVerify com deriveFin nfHon hTag
        kp.1 kp.2 a recordTagOnNone (fun _ _ => True) s₀ trivial (fun _ _ _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ s? _ _ _ => by cases s? <;> simp) A hsupp
      dsimp only [forgerPhaseAView]
      by_cases ha : a < stS.anchors.length
      · rw [hInv.1 ha]
        simp only [Option.map_some, hInv.2.2.1]
        refine (hPost kp hkp outs stS signed s' hsupp ha hInv.2.2.1).trans (le_of_eq ?_)
        rw [evalForgerTag, PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun ⟨⟨⟨mStar, rStar, sigStar⟩, sg'⟩, s''⟩ => congrArg _ ?_
        simp only [runWith_norm, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt ha)]
        exact zero_le
    · rw [PMF.mem_support_iff, not_not] at hsupp
      dsimp only [evalForgerTag] at hsupp
      simp [evalForgerTag, hsupp]
  · rw [PMF.mem_support_iff, not_not] at hkp
    simp [hkp]

private lemma def2Branch3_le_qKeyGen_mul_worldGame [DecidableEq Key] [Fintype Key]
    [DecidableEq ComDigest] [Fintype ComDigest] [Nonempty ComDigest] [DecidableEq Salt]
    [DecidableEq Context] [Fintype Context] [DecidableEq Target] [Fintype Target] [Nonempty Target]
    [Fintype Nullifier] [Nonempty Nullifier] [Finite Preimage]
    (Ext : VExt) (hB : RomDef2AdversaryBounded A B) (recordTagOnNone : Bool)
    (postCore : VPostCore) (εExtra : ℝ≥0)
    (hPer : 0 < B.qKeyGen → ∀ com deriveFin nfHon,
      (∑' tag : ComDigest × Salt × Context → Target, PMF.uniformOfFintype _ tag *
        (def2ExtractRun p maxCtr B.qHon sim vithVerify Ext ⟨com, tag, deriveFin⟩ nfHon
          A).toOuterMeasure
          (def2Branch3Event p (VoleOracleTables.toVoleOracles ⟨com, tag, deriveFin⟩))) ≤
      (B.qKeyGen : ℝ≥0∞) *
        ROMSignature.worldGame (UOV.HashAndSign.saltedScheme (M := ComDigest × Context) p.sys Salt)
          (def2SaltedForgerOfCoreEager p maxCtr B sim vithVerify A recordTagOnNone postCore com
            deriveFin nfHon) UOV.HashAndSign.eufCmaAccept true + (εExtra : ℝ≥0∞)) :
    Game.succProbability (def2Branch3Game p maxCtr B.qHon sim vithVerify Ext A) ≤
      (B.qKeyGen : ℝ≥0) *
        Game.succProbability
          (ROMSignature.worldGame
            (UOV.HashAndSign.saltedScheme (M := ComDigest × Context) p.sys Salt)
            (def2SaltedForgerOfCore p maxCtr B sim vithVerify A recordTagOnNone postCore)
            UOV.HashAndSign.eufCmaAccept) + εExtra := by
  classical
  rw [← ENNReal.coe_le_coe]
  simp only [Game.succProbability, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  simp only [def2Branch3Game, def2BranchGame, PMF.bind_apply, map_decide_mem_apply_true]
  by_cases hKG : B.qKeyGen = 0
  · refine (le_of_eq (tsum_eq_zero_iff.mpr fun tbl => mul_eq_zero.mpr (Or.inr
      (tsum_eq_zero_iff.mpr fun nfHon => mul_eq_zero.mpr (Or.inr (le_antisymm
        ((toOuterMeasure_le_of_support (T := ∅) fun ⟨_, stA, _⟩ hx ⟨_, _, a, ha, _⟩ => by
          have hlen : stA.keys.length ≤ B.qKeyGen :=
            def2ExtractRun_keys_length_le p maxCtr B sim vithVerify A Ext tbl nfHon hB hx
          omega).trans (by simp)) zero_le)))))).trans zero_le
  rw [def2SaltedForgerOfCore_worldGame_eq_eager, tsum_sampleVoleOracles_mul]
  rw [tsum_congr fun _ => congrArg _ ((tsum_swap_outer1 ..).trans
    (tsum_congr fun _ => congrArg _ (tsum_swap_outer1 ..)))]
  refine (tsum_le_tsum fun com => mul_le_mul_of_nonneg_left
    (tsum_le_tsum fun deriveFin => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun nfHon => mul_le_mul_of_nonneg_left
        (hPer (Nat.pos_of_ne_zero hKG) com deriveFin nfHon) zero_le) zero_le) zero_le).trans_eq ?_
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.bind_apply]
  congr 1
  simp only [← ENNReal.tsum_mul_left]
  refine tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => ?_
  ring

end Branch3Common

end Branch3Shared

/-! ### Branch 3A: Standard Salted-UOV Forgery Reduction -/

section Branch3A

private def postBranch3Set [DecidableEq PK] (p : VParams)
    (tag : ComDigest × Salt × Context → Target) (pkStar : PK)
    (signed : List (ComDigest × Context)) (outs : List VTuple) : Set (List (Option VWit)) :=
  {ws | ∃ t w, ∃ hidx : w.anchorIdx < t.policy.length,
    (t, some w) ∈ outs.zip ws ∧ pkStar = t.policy[w.anchorIdx] ∧
    (w.com, t.ctxIss) ∉ signed ∧ tag (w.com, w.salt, t.ctxIss) = p.sys.eval pkStar w.preimage}

private lemma toOuterMeasure_exists_fin_le {α : Type} {n : ℕ} (μ : PMF α) (S : ℕ → Set α)
    (E : Set α) (hSub : ∀ x ∈ μ.support, x ∈ E → ∃ a : Fin n, x ∈ S a.val) :
    μ.toOuterMeasure E ≤ ∑ a : Fin n, μ.toOuterMeasure (S a.val) :=
  (toOuterMeasure_le_of_support fun x hx hE => Set.mem_iUnion.mpr (hSub x hx hE)).trans
    ((MeasureTheory.measure_iUnion_le _).trans (le_of_eq (tsum_fintype _)))

private lemma evalForgerTag_liftEager_unit [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier]
    {maxCtr : ℕ} {α : Type} (sys : VSys) (sk : SK) (com : Key → ComDigest)
    (tag : ComDigest × Salt × Context → Target)
    (deriveFin : Key × Context × Fin maxCtr → Nullifier)
    (signed : List (ComDigest × Context)) (e : ProbOracleComp VExtSpec α) :
    let O := VoleOracleTables.toVoleOracles ⟨com, tag, deriveFin⟩
    evalForgerTag sys (fun ((c, ctx), salt) (_ : Unit) => PMF.pure (tag (c, salt, ctx), ())) sk
        (liftExtToForgerEager maxCtr com deriveFin e) signed () =
      (ProbComp.eval (e.run fun q =>
        match q with
        | .com k => pure (O.com k)
        | .tag c salt ctx => pure (O.tag (c, salt, ctx))
        | .derive k ctx ctr => pure (O.derive (k, ctx, ctr)))).map fun r => ((r, signed), ()) := by
  intro O
  let evalO : (q : ExtQuery Key ComDigest Salt Context) → ProbComp (VExtSpec q) := fun
    | .com k => pure (O.com k)
    | .tag c salt ctx => pure (O.tag (c, salt, ctx))
    | .derive k ctx ctr => pure (O.derive (k, ctx, ctr))
  rw [evalForgerTag, liftExtToForgerEager, ProbOracleComp.simulateState_simulate,
    ProbOracleComp.runWith_simulateState, ProbOracleComp.eval_run,
    ← OracleComp.evalWith_eq_interpret]
  have hro := ProbOracleComp.runWith_readOnly (s := (signed, ()))
    (oracle := fun q _ => ProbComp.eval (evalO q)) e
  rw [show ProbOracleComp.runWith _ e (signed, ()) =
      ProbOracleComp.runWith (fun q st => (ProbComp.eval (evalO q)).map (·, st)) e (signed, ())
    from by
      congr 1
      funext q ⟨sg', ⟨⟩⟩
      cases q <;> (
        simp only [evalO, O, VoleOracleTables.toVoleOracles, ProbOracleComp.simulateState_pure,
          ProbOracleComp.simulateState_query, StateT.run_pure]
        simp [saltedSignHashStep, StateT.run, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure, PMF.map, Function.comp_def]),
    hro, PMF.map_comp]
  rfl

private lemma def2Branch3_post_le [DecidableEq PK] [DecidableEq ComDigest] [DecidableEq Context]
    [DecidableEq Target] [Fintype Salt] [Nonempty Salt] [Inhabited ComDigest] [Inhabited Salt]
    [Inhabited Context] [Inhabited Nullifier] (p : VParams) (maxCtr : ℕ) (Ext : VExt)
    (com : Key → ComDigest) (tag : ComDigest × Salt × Context → Target)
    (deriveFin : Key × Context × Fin maxCtr → Nullifier)
    (pkStar : PK) (skStar : SK) (simSt : SimState) (signed : List (ComDigest × Context))
    (outs : List VTuple) :
    let O := VoleOracleTables.toVoleOracles ⟨com, tag, deriveFin⟩
    let hUnit : ((ComDigest × Context) × Salt) → StateT Unit PMF Target :=
      fun ((c, ctx), salt) _ => PMF.pure (tag (c, salt, ctx), ())
    (ProbComp.eval (runExtAll Ext O simSt outs)).toOuterMeasure
        (postBranch3Set p tag pkStar signed outs) ≤
      ((evalForgerTag p.sys hUnit skStar
        (liftExtToForgerEager maxCtr com deriveFin
          (extractAndFindForgeryCore p Ext pkStar simSt signed outs)) signed ()).bind
        fun (((mStar, (rStar, sigStar)), sg'), s'') =>
          (hUnit (mStar, rStar) s'').map fun (yStar, _) =>
            p.sys.check pkStar yStar sigStar && !sg'.contains mStar) true := by
  intro O hUnit
  induction outs with
  | nil => simp [runExtAll, postBranch3Set]
  | cons t rest ih =>
    dsimp only [runExtAll, extractAndFindForgeryCore]
    rw [liftExtToForgerEager, ProbOracleComp.simulate_bind, evalForgerTag_bind,
      ← liftExtToForgerEager, evalForgerTag_liftEager_unit, ProbComp.eval_bind,
      PMF.toOuterMeasure_bind_apply, PMF.bind_map, PMF.bind_bind, PMF.bind_apply]
    refine tsum_le_tsum fun w? => mul_le_mul_of_nonneg_left ?_ zero_le
    dsimp only [Function.comp_def]
    have hTail : ∀ (hNot : ∀ w, w? = some w → ¬ ∃ hidx : w.anchorIdx < t.policy.length,
        pkStar = t.policy[w.anchorIdx] ∧ (w.com, t.ctxIss) ∉ signed ∧
        tag (w.com, w.salt, t.ctxIss) = p.sys.eval pkStar w.preimage),
        (ProbComp.eval (runExtAll Ext O simSt rest >>= fun restW =>
          pure (w? :: restW))).toOuterMeasure (postBranch3Set p tag pkStar signed (t :: rest)) =
        (ProbComp.eval (runExtAll Ext O simSt rest)).toOuterMeasure
          (postBranch3Set p tag pkStar signed rest) := fun hNot => by
      rw [ProbComp.eval_bind]
      exact toOuterMeasure_cons_eq_of_iff _ w? _ _ fun restW => by
        simp only [postBranch3Set, Set.mem_ofPred_eq, List.zip_cons_cons, List.mem_cons]
        refine ⟨?_, fun ⟨t', w', hidx', htl, hpk', hunm', htag'⟩ =>
          ⟨t', w', hidx', Or.inr htl, hpk', hunm', htag'⟩⟩
        rintro ⟨t', w', hidx', heq | htl, hpk', hunm', htag'⟩
        · rcases Prod.mk.inj heq with ⟨rfl, hw⟩
          exact absurd ⟨hidx', hpk', hunm', htag'⟩ (hNot w' hw.symm)
        · exact ⟨t', w', hidx', htl, hpk', hunm', htag'⟩
    cases w? with
    | none => exact (le_of_eq (hTail fun _ h => by cases h)).trans ih
    | some w =>
      rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, evalForgerTag_bind,
        evalForgerTag_hash, show hUnit ((w.com, t.ctxIss), w.salt) () =
          PMF.pure (tag (w.com, w.salt, t.ctxIss), ()) from rfl, PMF.pure_map, PMF.pure_bind]
      dsimp only
      split_ifs with hgood
      · simp only [ProbOracleComp.simulate_pure, evalForgerTag_pure, PMF.pure_bind, hUnit,
          PMF.pure_map]
        rw [show (p.sys.check pkStar (tag (w.com, w.salt, t.ctxIss)) (some w.preimage) &&
            !signed.contains (w.com, t.ctxIss)) = true by
          cases hp : t.policy[w.anchorIdx]? with
          | none => simp [hp] at hgood
          | some pkI =>
            simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hgood
            simp only [UOV.HashAndSign.TrapdoorPreimageSystem.check, hgood.1.2, hgood.2,
              decide_true, Bool.and_self],
          PMF.pure_apply_self]
        exact Probability.PMF.toOuterMeasure_le_one _ _
      · rw [← liftExtToForgerEager]
        refine (le_of_eq (hTail ?_)).trans ih
        rintro w' hw ⟨hidx, hpkT, hunm, htag⟩
        cases Option.some.inj hw
        apply hgood
        rw [List.getElem?_eq_getElem hidx]
        simp [hpkT.symm, htag.symm, hunm]

/-- **Branch 3A (Salted-UOV Forgery Bound, Standard Extractor)**. -/
theorem def2Branch3_le [DecidableEq PK] [DecidableEq Key] [Fintype Key]
    [DecidableEq ComDigest] [Fintype ComDigest] [Nonempty ComDigest] [Inhabited ComDigest]
    [DecidableEq Salt] [Fintype Salt] [Nonempty Salt] [Inhabited Salt]
    [DecidableEq Context] [Fintype Context] [Inhabited Context]
    [DecidableEq Target] [Fintype Target] [Nonempty Target]
    [Fintype Nullifier] [Nonempty Nullifier] [Inhabited Nullifier] [Finite Preimage]
    (p : VParams) (maxCtr : ℕ) (B : RomDef2Budgets) (sim : VSim) (vithVerify : VVerify)
    (Ext : VExt) (A : VAdv) (hB : RomDef2AdversaryBounded A B) :
    let qTagTot := B.qTag + B.qIssue + B.kMax * Ext.qTagPerCall + B.kMax
    let forger := def2SaltedForger p maxCtr B sim vithVerify Ext A
    Game.succProbability (def2Branch3Game p maxCtr B.qHon sim vithVerify Ext A) ≤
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
  let postCore := fun pkStar simSt signed
      (_ : List (((ComDigest × Context) × Salt) × Target)) outs =>
    extractAndFindForgeryCore p Ext pkStar simSt signed outs
  refine le_trans ((def2Branch3_le_qKeyGen_mul_worldGame p maxCtr B sim vithVerify A Ext hB false
      postCore 0 fun hKGPos com deriveFin nfHon => ?_).trans_eq (add_zero _))
    (mul_le_mul_of_nonneg_left (UOV.HashAndSign.saltedRomWorldEufCma_succProbability_le p.sys
      (def2SaltedForger p maxCtr B sim vithVerify Ext A)
      (def2SaltedForger_callBounded p maxCtr sim vithVerify B Ext A hB)) zero_le)
  rw [ENNReal.coe_zero, add_zero, (saltedWorldGame_eq_memoize_and_eager p.sys _).2, PMF.bind_comm,
    PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun tag => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  let tbl : VTables maxCtr := ⟨com, tag, deriveFin⟩
  let hUnit : ((ComDigest × Context) × Salt) → StateT Unit PMF Target :=
    fun ((c, ctx), salt) _ => PMF.pure (tag (c, salt, ctx), ())
  simp_rw [← runWith_unit_tag_eq_interpret tag]
  rw [mul_qKeyGen_unwrap_eq_sum p maxCtr B sim vithVerify A hKGPos false postCore com deriveFin
    nfHon hUnit ()]
  refine (toOuterMeasure_exists_fin_le (n := (B.qKeyGen - 1) + 1)
    (def2ExtractRun p maxCtr B.qHon sim vithVerify Ext tbl nfHon A)
    (def2Branch3At p tbl.toVoleOracles) (def2Branch3Event p tbl.toVoleOracles)
    fun ⟨_, stA, _⟩ hx ⟨t, w, a, ha, rest⟩ =>
      ⟨⟨a, by
        have hlen := def2ExtractRun_keys_length_le p maxCtr B sim vithVerify A Ext tbl nfHon hB hx
        dsimp only at hlen
        omega⟩, t, w, ha, rest⟩).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [def2ExtractRun_eq_bind,
    ← def2FlatToTagProg_eager_eq p maxCtr B.qHon sim vithVerify com tag deriveFin nfHon A,
    ← runWith_unit_tag_eq_interpret tag, PMF.bind_map]
  dsimp only [Function.comp_def]
  rw [flatPhaseAView_anchor_eq a.val _ (fun simSt outs => ProbComp.eval (runExtAll Ext
      tbl.toVoleOracles simSt outs)) (fun outs stA _ ws => (outs, stA, ws))
      (def2Branch3At p tbl.toVoleOracles a.val)
      (fun pkStar signed _ outs => postBranch3Set p tag pkStar signed outs)
      (fun outs stA _ ha ws => by
        simp only [def2Branch3At, postBranch3Set, tbl, VoleOracleTables.toVoleOracles,
          Set.mem_ofPred_eq, not_mem_filterIssued_iff]
        exact ⟨fun ⟨t, w, _, r⟩ => ⟨t, w, r⟩, fun ⟨t, w, r⟩ => ⟨t, w, ha, r⟩⟩)
      (fun _ _ _ ha _ ⟨_, _, ha', _⟩ => ha ha')]
  exact def2Branch3_pointwise_of_post p maxCtr B sim vithVerify A com deriveFin nfHon hUnit ()
    a.val false (fun h => by cases h) postCore
    (fun outs simSt pkStar signed _ =>
      (ProbComp.eval (runExtAll Ext tbl.toVoleOracles simSt outs)).toOuterMeasure
        (postBranch3Set p tag pkStar signed outs))
    (fun kp _ outs stS signed _ _ _ _ =>
      def2Branch3_post_le p maxCtr Ext com tag deriveFin kp.1 kp.2 stS.simState signed outs)

end Branch3A

/-! ### Branch 3B: Sharp Candidate-Extractor Forgery Bound -/

section Branch3B

section TagFree

variable [Nonempty Target] [Inhabited Nullifier] {maxCtr : ℕ}
  (com : Key → ComDigest) (deriveFin : Key × Context × Fin maxCtr → Nullifier)

private noncomputable def evalExtTagFree :
    (q : ExtQuery Key ComDigest Salt Context) → ProbComp (VExtSpec q)
  | .com k => pure (com k)
  | .tag _ _ _ => pure (Classical.arbitrary Target)
  | .derive k ctx ctr =>
    pure (if hlt : ctr < maxCtr then deriveFin (k, ctx, ⟨ctr, hlt⟩) else default)

private noncomputable def runCandAll (CExt : VCExt) (simSt : SimState) :
    List VTuple → ProbComp (List (List VWit))
  | [] => pure []
  | t :: rest => do
    let x : RedeemInstance PK Context Challenge Nullifier :=
      ⟨t.policy, t.proof.1, t.ctxIss, t.ctxRed, t.chal, t.bound⟩
    let ws ← (CExt.candidates simSt x t.proof.2).run (evalExtTagFree com deriveFin)
    let restWs ← runCandAll CExt simSt rest
    return ws :: restWs

private lemma ext_tagFree_runWith_eq {S α : Type}
    (h : (q : ExtQuery Key ComDigest Salt Context) → StateT S PMF (VExtSpec q))
    (hCom : ∀ k s, h (.com k) s = PMF.pure (com k, s))
    (hDer : ∀ k ctx ctr s, h (.derive k ctx ctr) s =
      PMF.pure (if hc : ctr < maxCtr then deriveFin (k, ctx, ⟨ctr, hc⟩) else default, s))
    (e : ProbOracleComp VExtSpec α)
    (hFree : IsCostBounded (Sum.elim (fun _ => 0) (extTagCost (Key := Key) (ComDigest := ComDigest)
      (Salt := Salt) (Context := Context))) e 0) (s : S) :
    ProbOracleComp.runWith h e s =
      (ProbComp.eval (ProbOracleComp.run e (evalExtTagFree com deriveFin))).map (·, s) := by
  induction e with
  | pure v => simp [ProbOracleComp.runWith_pure]
  | liftBind op cont ih =>
    rw [IsCostBounded.liftBind_iff] at hFree
    rcases op with k | eq
    · have hStep : (.liftBind (.inl k) cont : ProbOracleComp _ α) =
          ProbOracleComp.sample (ProbComp.unifFin k) >>= cont := rfl
      rw [hStep, ProbOracleComp.runWith_sample_bind, ProbOracleComp.eval_run,
        OracleComp.interpret_bind, PMF.monad_bind_eq_bind, ProbOracleComp.interpret_sample,
        PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun x => by
        simpa only [ProbOracleComp.eval_run] using ih x (by simpa using hFree.2 x))
    · rcases eq with k | ⟨_, _, _⟩ | ⟨k, ctx, ctr⟩
      · rw [show (.liftBind (.inr (ExtQuery.com k)) cont : ProbOracleComp VExtSpec α) =
            ProbOracleComp.query (ExtQuery.com k) >>= cont from rfl,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hCom, PMF.pure_bind,
          ProbOracleComp.eval_run, OracleComp.interpret_bind, ProbOracleComp.query,
          OracleComp.interpret_query,
          show OracleComp.sumHandler ProbComp.unifOracle
              (fun q => ProbComp.eval (evalExtTagFree com deriveFin q)) (.inr (.com k)) =
              PMF.pure (com k) from rfl]
        simpa only [PMF.monad_bind_eq_bind, PMF.pure_bind, ← ProbOracleComp.eval_run] using
          ih (com k) (by simpa [extTagCost] using hFree.2 (com k))
      · exact absurd hFree.1 (by simp [extTagCost])
      · rw [show (.liftBind (.inr (ExtQuery.derive k ctx ctr)) cont : ProbOracleComp VExtSpec α) =
            ProbOracleComp.query (ExtQuery.derive k ctx ctr) >>= cont from rfl,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hDer, PMF.pure_bind,
          ProbOracleComp.eval_run, OracleComp.interpret_bind, ProbOracleComp.query,
          OracleComp.interpret_query,
          show OracleComp.sumHandler ProbComp.unifOracle
              (fun q => ProbComp.eval (evalExtTagFree com deriveFin q)) (.inr (.derive k ctx ctr)) =
              PMF.pure (if hc : ctr < maxCtr then deriveFin (k, ctx, ⟨ctr, hc⟩) else default) from
            rfl]
        simpa only [PMF.monad_bind_eq_bind, PMF.pure_bind, ← ProbOracleComp.eval_run] using
          ih _ (by simpa [extTagCost] using hFree.2 _)

private lemma eval_ext_tagFree_eq {α : Type}
    (evalExt : (q : ExtQuery Key ComDigest Salt Context) → ProbComp (VExtSpec q))
    (hCom : ∀ k, evalExt (.com k) = pure (com k))
    (hDer : ∀ k ctx ctr, evalExt (.derive k ctx ctr) =
      pure (if hc : ctr < maxCtr then deriveFin (k, ctx, ⟨ctr, hc⟩) else default))
    (e : ProbOracleComp VExtSpec α)
    (hFree : IsCostBounded (Sum.elim (fun _ => 0) (extTagCost (Key := Key) (ComDigest := ComDigest)
      (Salt := Salt) (Context := Context))) e 0) :
    ProbComp.eval (ProbOracleComp.run e evalExt) =
    ProbComp.eval (ProbOracleComp.run e (evalExtTagFree com deriveFin)) := by
  have h1 := ext_tagFree_runWith_eq (S := Unit) com deriveFin
    (fun q u => (ProbComp.eval (evalExt q)).map (·, u))
    (fun k _ => by simp [hCom]) (fun k ctx ctr _ => by simp [hDer]) e hFree ()
  have hro := ProbOracleComp.runWith_readOnly (s := ())
    (oracle := fun q _ => ProbComp.eval (evalExt q)) e
  simpa only [ProbOracleComp.eval_run, OracleComp.evalWith_eq_interpret, PMF.map_comp,
    Function.comp_def, PMF.map_id'] using congrArg (PMF.map Prod.fst) (hro.symm.trans h1)

private lemma evalForgerTag_liftTagFree [Fintype Salt] [Nonempty Salt] {S α : Type}
    (sys : VSys) (hTag : ((ComDigest × Context) × Salt) → StateT S PMF Target) (sk : SK)
    (e : ProbOracleComp VExtSpec α)
    (hFree : IsCostBounded (Sum.elim (fun _ => 0) (extTagCost (Key := Key) (ComDigest := ComDigest)
      (Salt := Salt) (Context := Context))) e 0) (sg : List (ComDigest × Context)) (s : S) :
    evalForgerTag sys hTag sk (liftExtToForgerEager maxCtr com deriveFin e) sg s =
      (ProbComp.eval (ProbOracleComp.run e (evalExtTagFree com deriveFin))).map
        fun r => ((r, sg), s) := by
  rw [evalForgerTag, liftExtToForgerEager, ProbOracleComp.simulateState_simulate,
    ProbOracleComp.runWith_simulateState]
  refine (congrArg (PMF.map fun (a, s', t') => ((a, s'), t'))
    (ext_tagFree_runWith_eq com deriveFin _ ?_ ?_ e hFree (sg, s))).trans (by rw [PMF.map_comp])
  · intro k ⟨sg', s'⟩
    simp [ProbOracleComp.simulateState_pure, StateT.run_pure, runWith_norm]
  · intro k ctx ctr ⟨sg', s'⟩
    simp [ProbOracleComp.simulateState_pure, StateT.run_pure, runWith_norm]

private lemma runCandAll_flat_length_le (CExt : VCExt) (simSt : SimState) (outs : List VTuple)
    (cands : List (List VWit))
    (hmem : cands ∈ (ProbComp.eval (runCandAll com deriveFin CExt simSt outs)).support) :
    ((outs.zip cands).flatMap fun tc => tc.2.map (tc.1, ·)).length ≤ outs.length * CExt.qCand := by
  induction outs generalizing cands with
  | nil =>
    supp_cases hmem [runCandAll]
    simp
  | cons t rest ih =>
    supp_cases hmem [runCandAll] with ⟨ws, hws, restWs, hrest, rfl⟩
    have hlen1 := OutputSatisfies.of_mem_support_eval_run (CExt.candBound _ _ _) hws
    have hlen2 := ih restWs hrest
    simp only [List.zip_cons_cons, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end TagFree

private lemma pickValidCandidate_mem [DecidableEq PK] [DecidableEq ComDigest] [DecidableEq Target]
    [DecidableEq Nullifier] (p : VParams) (O : VOracles)
    (x : RedeemInstance PK Context Challenge Nullifier) (ws : List VWit) (w : VWit)
    (hw : some w ∈ (ProbComp.eval (ProbOracleComp.run (pickValidCandidate p x ws) fun q =>
      match q with
      | .com k => pure (O.com k)
      | .tag c salt ctx => pure (O.tag (c, salt, ctx))
      | .derive k ctx ctr => pure (O.derive (k, ctx, ctr)))).support) :
    w ∈ ws := by
  induction ws with
  | nil => simp [pickValidCandidate] at hw
  | cons hd tl ih =>
    dsimp only [pickValidCandidate] at hw
    rw [ProbOracleComp.eval_run] at hw
    simp only [ProbOracleComp.query, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.sumHandler, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.pure_bind] at hw
    split_ifs at hw
    · simp only [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff,
        Option.some.injEq] at hw
      exact hw ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by simpa only [ProbOracleComp.eval_run] using hw))

private def candBranch3Pred [DecidableEq PK] (p : VParams)
    (h : ((ComDigest × Context) × Salt) → Target) (outs : List VTuple) (stA : VFlatSt)
    (cands : List (List VWit)) : Prop :=
  ∃ t cs w, (t, cs) ∈ outs.zip cands ∧ w ∈ cs ∧
    ∃ (a : ℕ) (ha : a < stA.keys.length) (hidx : w.anchorIdx < t.policy.length),
      stA.keys[a].pk = t.policy[w.anchorIdx] ∧
      (∀ r ∈ stA.issuedComs, ¬ (r.1 = a ∧ r.2.2.1 = t.ctxIss ∧ r.2.2.2 = w.com)) ∧
      h ((w.com, t.ctxIss), w.salt) = p.sys.eval stA.keys[a].pk w.preimage

private lemma runExtAll_branch3_le_runCandAll [DecidableEq PK] [DecidableEq ComDigest]
    [DecidableEq Target] [DecidableEq Nullifier] [Nonempty Target] [Inhabited Nullifier]
    {maxCtr : ℕ} (p : VParams) (CExt : VCExt) (com : Key → ComDigest)
    (tag : ComDigest × Salt × Context → Target)
    (deriveFin : Key × Context × Fin maxCtr → Nullifier) (outs : List VTuple) (stA : VFlatSt) :
    let O := VoleOracleTables.toVoleOracles ⟨com, tag, deriveFin⟩
    (ProbComp.eval (runExtAll (CExt.toExtractor p) O stA.simState outs)).toOuterMeasure
        {ws | (outs, stA, ws) ∈ def2Branch3Event p O} ≤
      (ProbComp.eval (runCandAll com deriveFin CExt stA.simState outs)).toOuterMeasure
        {cands | candBranch3Pred p (fun q => tag (q.1.1, q.2, q.1.2)) outs stA cands} := by
  let O := VoleOracleTables.toVoleOracles ⟨com, tag, deriveFin⟩
  let badW (t : VTuple) (w : VWit) : Prop :=
    ∃ (a : ℕ) (ha : a < stA.keys.length) (hidx : w.anchorIdx < t.policy.length),
      stA.keys[a].pk = t.policy[w.anchorIdx] ∧
      (∀ r ∈ stA.issuedComs, ¬ (r.1 = a ∧ r.2.2.1 = t.ctxIss ∧ r.2.2.2 = w.com)) ∧
      tag (w.com, w.salt, t.ctxIss) = p.sys.eval stA.keys[a].pk w.preimage
  have hInd : ∀ l,
      (ProbComp.eval (runExtAll (CExt.toExtractor p) O stA.simState l)).toOuterMeasure
        {ws | ∃ t w, (t, some w) ∈ l.zip ws ∧ badW t w} ≤
      (ProbComp.eval (runCandAll com deriveFin CExt stA.simState l)).toOuterMeasure
        {cands | ∃ t cs w, (t, cs) ∈ l.zip cands ∧ w ∈ cs ∧ badW t w} := by
    intro l
    induction l with
    | nil => simp [runExtAll, runCandAll]
    | cons t rest ih =>
      dsimp only [runExtAll, runCandAll, VitHCandidateExtractor.toExtractor]
      let x : RedeemInstance PK Context Challenge Nullifier :=
        ⟨t.policy, t.proof.1, t.ctxIss, t.ctxRed, t.chal, t.bound⟩
      rw [ProbComp.eval_bind, ProbComp.eval_bind, ProbOracleComp.eval_run,
        OracleComp.interpret_bind, PMF.monad_bind_eq_bind]
      simp only [← ProbOracleComp.eval_run, O]
      rw [eval_ext_tagFree_eq com deriveFin _ (fun _ => rfl) (fun _ _ _ => rfl)
        (CExt.candidates stA.simState x t.proof.2) (CExt.tagFree _ _ _), PMF.bind_bind,
        PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      refine tsum_le_tsum fun ws => mul_le_mul_of_nonneg_left ?_ zero_le
      simp only [ProbComp.eval_bind]
      let μCandRest := ProbComp.eval (runCandAll com deriveFin CExt stA.simState rest)
      let μExtRest := ProbComp.eval (runExtAll (CExt.toExtractor p) O stA.simState rest)
      by_cases hHit : ∃ w ∈ ws, badW t w
      · rcases hHit with ⟨w, hw, hbw⟩
        refine (Probability.PMF.toOuterMeasure_le_one _ _).trans_eq ?_
        rw [PMF.toOuterMeasure_bind_apply]
        exact (PMF.tsum_coe μCandRest).symm.trans (tsum_congr fun restWs => by
          simp only [μCandRest, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply,
            show ws :: restWs ∈
              {cands | ∃ t' cs w, (t', cs) ∈ (t :: rest).zip cands ∧ w ∈ cs ∧ badW t' w} from
              ⟨t, ws, w, List.mem_cons_self, hw, hbw⟩, ↓reduceIte, mul_one])
      · rw [PMF.toOuterMeasure_bind_apply]
        refine Cslib.Probability.PMF.tsum_mul_le_of_support _ fun w? hm =>
          (le_of_eq ?_).trans (ih.trans ?_)
        · exact toOuterMeasure_cons_eq_of_iff μExtRest w? _ _ fun restW => by
            simp only [Set.mem_ofPred_eq, List.zip_cons_cons, List.mem_cons]
            refine ⟨fun ⟨t', w, hmem, hbw⟩ =>
                hmem.elim (fun heq => by
                  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                  exact absurd ⟨w, pickValidCandidate_mem p O x ws w hm, hbw⟩ hHit)
                (fun htl => ⟨t', w, htl, hbw⟩),
              fun ⟨t', w, htl, hbw⟩ => ⟨t', w, Or.inr htl, hbw⟩⟩
        · change μCandRest.toOuterMeasure _ ≤ (μCandRest.map (ws :: ·)).toOuterMeasure _
          rw [PMF.toOuterMeasure_map_apply]
          exact toOuterMeasure_le_of_support fun restWs _ ⟨t', cs, w, hmem', hw, hbw⟩ =>
            ⟨t', cs, w, List.mem_cons_of_mem _ hmem', hw, hbw⟩
  refine (le_of_eq (congrArg _ (Set.ext fun ws => ?_))).trans (hInd outs)
  exact ⟨fun ⟨t, w, a, ha, hidx, hzip, hpk, hunm, htag⟩ =>
      ⟨t, w, hzip, a, ha, hidx, hpk, hunm, htag⟩,
    fun ⟨t, w, hzip, a, ha, hidx, hpk, hunm, htag⟩ =>
      ⟨t, w, a, ha, hidx, hzip, hpk, hunm, htag⟩⟩

private lemma unqueried_cand_hit_le [DecidableEq PK] [Fintype ComDigest] [Fintype Salt]
    [Fintype Context] [Fintype Target] [Nonempty Target] (p : VParams)
    (cacheA : RandomOracle.Cache (fun _ : (ComDigest × Context) × Salt => Target))
    (flat : List (VTuple × VWit)) :
    (RandomOracle.complete (fun _ : (ComDigest × Context) × Salt => PMF.uniformOfFintype Target)
      cacheA).toOuterMeasure
      {h | ∃ tw ∈ flat, ∃ hidx : tw.2.anchorIdx < tw.1.policy.length,
        cacheA ((tw.2.com, tw.1.ctxIss), tw.2.salt) = none ∧
        h ((tw.2.com, tw.1.ctxIss), tw.2.salt) =
          p.sys.eval tw.1.policy[tw.2.anchorIdx] tw.2.preimage} ≤
      (flat.length : ℝ≥0∞) * (Fintype.card Target : ℝ≥0∞)⁻¹ := by
  classical
  let μ := RandomOracle.complete
    (fun _ : (ComDigest × Context) × Salt => PMF.uniformOfFintype Target) cacheA
  let hit (tw : VTuple × VWit) (h : ((ComDigest × Context) × Salt) → Target) : Prop :=
    ∃ hidx : tw.2.anchorIdx < tw.1.policy.length,
      cacheA ((tw.2.com, tw.1.ctxIss), tw.2.salt) = none ∧
      h ((tw.2.com, tw.1.ctxIss), tw.2.salt) = p.sys.eval tw.1.policy[tw.2.anchorIdx] tw.2.preimage
  rw [show {h | ∃ tw ∈ flat, hit tw h} = {h | flat.any (fun tw => decide (hit tw h)) = true} from
    Set.ext fun h => by simp [List.any_eq_true]]
  refine Cslib.Probability.PMF.toOuterMeasure_any_le μ flat (fun tw h => decide (hit tw h))
    fun tw _ => ?_
  by_cases hidx : tw.2.anchorIdx < tw.1.policy.length
  · by_cases hnone : cacheA ((tw.2.com, tw.1.ctxIss), tw.2.salt) = none
    · let q0 : (ComDigest × Context) × Salt := ((tw.2.com, tw.1.ctxIss), tw.2.salt)
      let y0 : Target := p.sys.eval tw.1.policy[tw.2.anchorIdx] tw.2.preimage
      rw [show {h | decide (hit tw h) = true} = (fun h => h q0) ⁻¹' {y0} from Set.ext fun h => by
          simp [hit, q0, y0, hidx, hnone],
        ← PMF.toOuterMeasure_map_apply,
        show μ.map (fun h => h q0) = PMF.uniformOfFintype Target by
          simp [μ, RandomOracle.complete, PMF.pi_map_eval, q0, hnone],
        PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
    · simp [hit, hnone]
  · simp [hit, hidx]

private lemma memoize_tagLog_lookup_step [DecidableEq ComDigest] [DecidableEq Context]
    [DecidableEq Salt] [Fintype Target] [Nonempty Target] (q : (ComDigest × Context) × Salt)
    (log cache cache' : List (((ComDigest × Context) × Salt) × Target)) (t : Target)
    (hlog : ∀ q', log.lookup q' = cache.lookup q')
    (hmem : (t, cache') ∈
      (memoize (fun _ : (ComDigest × Context) × Salt => PMF.uniformOfFintype Target) q
        cache).support) :
    (∀ q', ((q, t) :: log).lookup q' = cache'.lookup q') ∧
    memoize (fun _ : (ComDigest × Context) × Salt => PMF.uniformOfFintype Target) q cache' =
      PMF.pure (t, cache') := by
  refine ⟨fun q' => ?_,
    by simp [memoize, (RandomOracle.mem_support_memoize_lookup _ q hmem).1, PMF.monad_pure_eq_pure]⟩
  rcases (RandomOracle.mem_support_memoize_iff _ q cache (t, cache')).mp hmem with
    ⟨hlk, hc'⟩ | ⟨-, -, hc'⟩
  · dsimp only at hc'
    subst hc'
    by_cases heq : q' = q <;> simp [lookup_cons_eq_ite, heq, hlk, hlog q']
  · dsimp only at hc'
    subst hc'
    by_cases heq : q' = q <;> simp [lookup_cons_eq_ite, heq, hlog q']

private def postSharpSet [DecidableEq PK] [DecidableEq ComDigest] [DecidableEq Context]
    [DecidableEq Salt] (p : VParams) (pkStar : PK) (signed : List (ComDigest × Context))
    (cache : List (((ComDigest × Context) × Salt) × Target)) (outs : List VTuple) :
    Set (List (List VWit)) :=
  {cands | ∃ t cs w, ∃ hidx : w.anchorIdx < t.policy.length,
    (t, cs) ∈ outs.zip cands ∧ w ∈ cs ∧ pkStar = t.policy[w.anchorIdx] ∧
    (w.com, t.ctxIss) ∉ signed ∧
    cache.lookup ((w.com, t.ctxIss), w.salt) = some (p.sys.eval pkStar w.preimage)}

private def sharpAnchorSet [DecidableEq PK] [DecidableEq ComDigest] [DecidableEq Context]
    [DecidableEq Salt] (p : VParams) (a : ℕ) :
    Set (List VTuple × VFlatSt × List (((ComDigest × Context) × Salt) × Target) ×
      List (List VWit)) :=
  {x | ∃ t cs w, ∃ (ha : a < x.2.1.keys.length) (hidx : w.anchorIdx < t.policy.length),
    (t, cs) ∈ x.1.zip x.2.2.2 ∧ w ∈ cs ∧ x.2.1.keys[a].pk = t.policy[w.anchorIdx] ∧
    (∀ r ∈ x.2.1.issuedComs, ¬ (r.1 = a ∧ r.2.2.1 = t.ctxIss ∧ r.2.2.2 = w.com)) ∧
    x.2.2.1.lookup ((w.com, t.ctxIss), w.salt) = some (p.sys.eval x.2.1.keys[a].pk w.preimage)}

private lemma def2Branch3_sharp_post_le [DecidableEq PK] [DecidableEq ComDigest]
    [DecidableEq Salt] [DecidableEq Context] [DecidableEq Target] [Fintype Salt] [Nonempty Salt]
    [Fintype Target] [Nonempty Target] [Inhabited ComDigest] [Inhabited Salt] [Inhabited Context]
    [Inhabited Nullifier] {maxCtr : ℕ} (p : VParams) (CExt : VCExt) (com : Key → ComDigest)
    (deriveFin : Key × Context × Fin maxCtr → Nullifier) (pkStar : PK) (skStar : SK)
    (simSt : SimState) (signed : List (ComDigest × Context))
    (tagLog cache : List (((ComDigest × Context) × Salt) × Target))
    (hLogEq : ∀ q', tagLog.lookup q' = cache.lookup q') (outs : List VTuple) :
    let hMemo := memoize (fun _ : (ComDigest × Context) × Salt => PMF.uniformOfFintype Target)
    (ProbComp.eval (runCandAll com deriveFin CExt simSt outs)).toOuterMeasure
        (postSharpSet p pkStar signed cache outs) ≤
      ((evalForgerTag p.sys hMemo skStar
          (liftExtToForgerEager maxCtr com deriveFin
            (extractAndFindForgerySharpCore p CExt pkStar simSt signed tagLog outs))
          signed cache).bind fun (((mStar, (rStar, sigStar)), signed'), c') =>
        (hMemo (mStar, rStar) c').map fun (yStar, _) =>
          p.sys.check pkStar yStar sigStar && !signed'.contains mStar) true := by
  intro hMemo
  induction outs with
  | nil => simp [runCandAll, postSharpSet]
  | cons t rest ih =>
    dsimp only [runCandAll, extractAndFindForgerySharpCore]
    rw [ProbComp.eval_bind, PMF.toOuterMeasure_bind_apply, liftExtToForgerEager,
      ProbOracleComp.simulate_bind, evalForgerTag_bind, ← liftExtToForgerEager,
      evalForgerTag_liftTagFree com deriveFin p.sys hMemo skStar _ (CExt.tagFree _ _ _),
      PMF.bind_map, PMF.bind_bind, PMF.bind_apply]
    refine tsum_le_tsum fun ws => mul_le_mul_of_nonneg_left ?_ zero_le
    dsimp only [Function.comp_def]
    split
    · next w hFind =>
      rw [ProbOracleComp.simulate_pure, evalForgerTag_pure, PMF.pure_bind]
      have hPred := List.find?_some hFind
      cases hp : t.policy[w.anchorIdx]? with
      | none => simp [hp] at hPred
      | some pkI =>
        cases htl : tagLog.lookup ((w.com, t.ctxIss), w.salt) with
        | none => simp [hp, htl] at hPred
        | some tagVal =>
          simp only [hp, htl, Bool.and_eq_true, decide_eq_true_eq] at hPred
          rw [show hMemo ((w.com, t.ctxIss), w.salt) cache = PMF.pure (tagVal, cache) by
              simp [hMemo, memoize, (hLogEq _).symm.trans htl, PMF.monad_pure_eq_pure],
            PMF.pure_map,
            show (p.sys.check pkStar tagVal (some w.preimage) &&
                !signed.contains (w.com, t.ctxIss)) = true by
              simp only [UOV.HashAndSign.TrapdoorPreimageSystem.check, hPred.1.2, hPred.2,
                decide_true, Bool.and_self],
            PMF.pure_apply_self]
          exact Probability.PMF.toOuterMeasure_le_one _ _
    · next hFind =>
      refine (le_of_eq ?_).trans ih
      rw [ProbComp.eval_bind]
      exact toOuterMeasure_cons_eq_of_iff _ ws _ _ fun restWs => by
        simp only [postSharpSet, Set.mem_ofPred_eq, List.zip_cons_cons, List.mem_cons]
        refine ⟨?_, fun ⟨t', cs, w, hidx, htl, hw, hpk, hunm, hlk⟩ =>
          ⟨t', cs, w, hidx, Or.inr htl, hw, hpk, hunm, hlk⟩⟩
        rintro ⟨t', cs, w, hidx, heq | htl, hw, hpk, hunm, hlk⟩
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exfalso
          apply List.find?_eq_none.mp hFind w hw
          rw [List.getElem?_eq_getElem hidx, hLogEq, hlk]
          simp [hpk.symm, hunm]
        · exact ⟨t', cs, w, hidx, htl, hw, hpk, hunm, hlk⟩

section SharpPerCD

variable [DecidableEq PK] [DecidableEq ComDigest] [Fintype ComDigest] [DecidableEq Salt]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Context] [Fintype Context]
  [Fintype Target] [Nonempty Target] [Inhabited Nullifier]
  (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ HOut) (maxCtr : ℕ) (B : RomDef2Budgets)
  (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
    SimState)
  (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
    OracleComp (fun _ : HQ => HOut) Bool)
  (CExt : VitHCandidateExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
    (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target Nullifier)
  (A : RomDef2Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ HOut)
  (com : Key → ComDigest) (deriveFin : Key × Context × Fin maxCtr → Nullifier)
  (nfHon : Fin B.qHon × Context × Fin maxCtr → Nullifier)

private lemma sharp_eager_to_lazy_le [DecidableEq Target] [DecidableEq Nullifier] :
    let hMemo := memoize (fun _ : (ComDigest × Context) × Salt => PMF.uniformOfFintype Target)
    let distT : ((ComDigest × Context) × Salt) → PMF Target := fun _ => PMF.uniformOfFintype Target
    let progA := def2FlatToTagProg p maxCtr B.qHon sim vithVerify com deriveFin nfHon A
    (∑' tag : ComDigest × Salt × Context → Target, PMF.uniformOfFintype _ tag *
      (def2ExtractRun p maxCtr B.qHon sim vithVerify (CExt.toExtractor p)
        ⟨com, tag, deriveFin⟩ nfHon A).toOuterMeasure
        (def2Branch3Event p (VoleOracleTables.toVoleOracles ⟨com, tag, deriveFin⟩))) ≤
    ((ProbOracleComp.runWith hMemo progA []).bind fun ((outs, stA), cache) =>
      (ProbComp.eval (runCandAll com deriveFin CExt stA.simState outs)).bind fun cands =>
        (RandomOracle.complete distT (RandomOracle.ofList cache)).map
          fun h => ((outs, stA, cache, cands), h)).toOuterMeasure
      {z | candBranch3Pred p z.2 z.1.1 z.1.2.1 z.1.2.2.2} := by
  intro hMemo distT progA
  let tagEquiv : (ComDigest × Salt × Context → Target) ≃
      ((ComDigest × Context) × Salt → Target) :=
    ⟨fun tag q => tag (q.1.1, q.2, q.1.2), fun h q => h ((q.1, q.2.2), q.2.1),
      fun _ => rfl, fun _ => rfl⟩
  have h1 : (∑' tag : ComDigest × Salt × Context → Target, PMF.uniformOfFintype _ tag *
        (def2ExtractRun p maxCtr B.qHon sim vithVerify (CExt.toExtractor p)
          ⟨com, tag, deriveFin⟩ nfHon A).toOuterMeasure
          (def2Branch3Event p (VoleOracleTables.toVoleOracles ⟨com, tag, deriveFin⟩))) ≤
      (((PMF.uniformOfFintype (ComDigest × Salt × Context → Target)).bind fun tag =>
        (OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle
            fun q : (ComDigest × Context) × Salt => PMF.pure (tagEquiv tag q))
          progA).map (·, tagEquiv tag)).bind fun (x, h) =>
        (ProbComp.eval (runCandAll com deriveFin CExt x.2.simState x.1)).map
          fun cands => ((x.1, x.2, cands), h)).toOuterMeasure
        {z | candBranch3Pred p z.2 z.1.1 z.1.2.1 z.1.2.2} := by
    rw [PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
    refine tsum_le_tsum fun tag => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [def2ExtractRun_eq_bind, PMF.toOuterMeasure_bind_apply,
      ← def2FlatToTagProg_eager_eq p maxCtr B.qHon sim vithVerify com tag deriveFin nfHon A,
      PMF.bind_map, PMF.toOuterMeasure_bind_apply]
    refine tsum_le_tsum fun ⟨outs, stA⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [PMF.toOuterMeasure_map_apply, Function.comp_def, PMF.toOuterMeasure_map_apply]
    exact runExtAll_branch3_le_runCandAll p CExt com tag deriveFin outs stA
  have hJointEq : ((PMF.uniformOfFintype (ComDigest × Salt × Context → Target)).bind fun tag =>
        (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
            fun q : (ComDigest × Context) × Salt => PMF.pure (tagEquiv tag q))
          progA).map (·, tagEquiv tag)) =
      ((ProbOracleComp.runWith hMemo progA []).bind fun (res, cache) =>
        (RandomOracle.complete distT (RandomOracle.ofList cache)).map (res, ·)) := by
    have hComp := RandomOracle.run_interpret_answer_complete_prob distT progA (fun _ => none)
    simp only [PMF.monad_bind_eq_bind, RandomOracle.complete_empty] at hComp
    rw [show (fun _ => none) =
      RandomOracle.ofList ([] : List (((ComDigest × Context) × Salt) × Target)) from rfl,
      ← RandomOracle.run_interpret_memoize_prob distT progA [], PMF.bind_map] at hComp
    refine Eq.trans ?_ hComp.symm
    dsimp only [distT]
    rw [PMF.pi_uniformOfFintype]
    symm
    relabel_uniform tagEquiv with tag
  refine h1.trans (le_of_eq ?_)
  rw [hJointEq, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun ⟨⟨outs, stA⟩, cache⟩ => congrArg _ ?_
  simp only [PMF.map]
  rw [PMF.bind_comm]
  simp only [PMF.toOuterMeasure_bind_apply, Function.comp_def, PMF.toOuterMeasure_pure_apply]
  rfl

private lemma sharp_split_queried_unqueried (hB : RomDef2AdversaryBounded A B) :
    let hMemo := memoize (fun _ : (ComDigest × Context) × Salt => PMF.uniformOfFintype Target)
    let distT : ((ComDigest × Context) × Salt) → PMF Target := fun _ => PMF.uniformOfFintype Target
    let progA := def2FlatToTagProg p maxCtr B.qHon sim vithVerify com deriveFin nfHon A
    let μLazy := (ProbOracleComp.runWith hMemo progA []).bind fun ((outs, stA), cache) =>
      (ProbComp.eval (runCandAll com deriveFin CExt stA.simState outs)).map
        fun cands => (outs, stA, cache, cands)
    ((ProbOracleComp.runWith hMemo progA []).bind fun ((outs, stA), cache) =>
        (ProbComp.eval (runCandAll com deriveFin CExt stA.simState outs)).bind fun cands =>
          (RandomOracle.complete distT (RandomOracle.ofList cache)).map
            fun h => ((outs, stA, cache, cands), h)).toOuterMeasure
        {z | candBranch3Pred p z.2 z.1.1 z.1.2.1 z.1.2.2.2} ≤
      μLazy.toOuterMeasure {x | ∃ a, x ∈ sharpAnchorSet p a} +
      ((B.kMax * CExt.qCand : ℕ) : ℝ≥0∞) * (Fintype.card Target : ℝ≥0∞)⁻¹ := by
  intro hMemo distT progA μLazy
  have hInvProg := outputSatisfies_simulate (flatToTag com deriveFin nfHon)
    (def2FlatProg_inv p maxCtr sim vithVerify B A hB)
  rw [show ((ProbOracleComp.runWith hMemo progA []).bind fun ((outs, stA), cache) =>
        (ProbComp.eval (runCandAll com deriveFin CExt stA.simState outs)).bind fun cands =>
          (RandomOracle.complete distT (RandomOracle.ofList cache)).map
            fun h => ((outs, stA, cache, cands), h)) = μLazy.bind fun x =>
      (RandomOracle.complete distT (RandomOracle.ofList x.2.2.1)).map (x, ·) by
        simp only [μLazy, pmf_norm, Function.comp_def], PMF.toOuterMeasure_bind_apply]
  refine (tsum_le_tsum (g := fun x => Set.indicator {x | ∃ a, x ∈ sharpAnchorSet p a} μLazy x +
      μLazy x * (((B.kMax * CExt.qCand : ℕ) : ℝ≥0∞) * (Fintype.card Target : ℝ≥0∞)⁻¹))
    fun x => ?_).trans_eq
    (by rw [tsum_add, PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  by_cases hxm : x ∈ μLazy.support
  · by_cases hQ : x ∈ {x | ∃ a, x ∈ sharpAnchorSet p a}
    · simp only [Set.indicator_of_mem hQ]
      exact (mul_le_of_le_one_right zero_le
        (Probability.PMF.toOuterMeasure_le_one _ _)).trans le_self_add
    · simp only [Set.indicator_of_notMem hQ, zero_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rcases x with ⟨outs', stA', cache', cands'⟩
      supp_cases hxm [μLazy] with ⟨⟨⟨outs, stA⟩, cache⟩, hA', cands, hCands, rfl, rfl, rfl, rfl⟩
      have hFlatLen := (runCandAll_flat_length_le com deriveFin CExt stA.simState outs cands
        hCands).trans (Nat.mul_le_mul_right CExt.qCand
          (OutputSatisfies.of_mem_support_runWith hInvProg hA').1)
      rw [PMF.toOuterMeasure_map_apply]
      refine (toOuterMeasure_le_of_support ?_).trans
        ((unqueried_cand_hit_le p (RandomOracle.ofList cache)
          ((outs.zip cands).flatMap fun tc => tc.2.map (tc.1, ·))).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hFlatLen) zero_le))
      rintro h hhm ⟨t, cs, w, hzip, hw, a, ha, hidx, hpk, hunm, hh⟩
      cases hlk : cache.lookup ((w.com, t.ctxIss), w.salt) with
      | some y =>
        exact absurd ⟨a, t, cs, w, ha, hidx, hzip, hw, hpk, hunm, hlk.trans (congrArg some
          ((RandomOracle.complete_agrees distT (RandomOracle.ofList cache) h hhm _ y
            hlk).symm.trans hh))⟩ hQ
      | none =>
        exact ⟨(t, w), List.mem_flatMap.mpr ⟨(t, cs), hzip, List.mem_map.mpr ⟨w, hw, rfl⟩⟩,
          hidx, hlk, hpk ▸ hh⟩
  · rw [PMF.mem_support_iff, not_not] at hxm
    simp [Set.indicator, hxm]

end SharpPerCD

/-- **Branch 3B (Sharp Candidate-Extractor Salted-UOV Forgery Bound)**. -/
theorem def2Branch3_sharp_le [DecidableEq PK] [DecidableEq Key] [Fintype Key]
    [DecidableEq ComDigest] [Fintype ComDigest] [Nonempty ComDigest] [Inhabited ComDigest]
    [DecidableEq Salt] [Fintype Salt] [Nonempty Salt] [Inhabited Salt]
    [DecidableEq Context] [Fintype Context] [Inhabited Context]
    [DecidableEq Target] [Fintype Target] [Nonempty Target]
    [DecidableEq Nullifier] [Fintype Nullifier] [Nonempty Nullifier] [Inhabited Nullifier]
    [Finite Preimage] (p : VParams) (maxCtr : ℕ) (B : RomDef2Budgets)
    (hUOV_sound : ∀ kp ∈ (ProbComp.eval p.sys.keyGen).support,
      ∀ y s, some s ∈ (ProbComp.eval (p.sys.invert kp.2 y)).support → p.sys.eval kp.1 s = y)
    (sim : VSim) (vithVerify : VVerify) (CExt : VCExt) (A : VAdv)
    (hB : RomDef2AdversaryBounded A B) :
    let qTagSharp := B.qTag + B.qIssue
    let forger := def2SaltedForgerSharp p maxCtr B sim vithVerify CExt A
    Game.succProbability
        (def2Branch3Game p maxCtr B.qHon sim vithVerify (CExt.toExtractor p) A) ≤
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
  let postSharpCore := fun pkStar simSt signed tagLog outs =>
    extractAndFindForgerySharpCore p CExt pkStar simSt signed tagLog outs
  refine le_trans (def2Branch3_le_qKeyGen_mul_worldGame p maxCtr B sim vithVerify A
    (CExt.toExtractor p) hB true postSharpCore
    (((B.kMax * CExt.qCand : ℕ) : ℝ≥0) * (Fintype.card Target : ℝ≥0)⁻¹)
    fun hKGPos com deriveFin nfHon => ?_)
    (add_le_add (mul_le_mul_of_nonneg_left
      (UOV.HashAndSign.saltedRomWorldEufCma_succProbability_le p.sys
        (def2SaltedForgerSharp p maxCtr B sim vithVerify CExt A)
        (def2SaltedForgerSharp_callBounded p maxCtr sim vithVerify B CExt A hB)) zero_le) le_rfl)
  have hNeT : (Fintype.card Target : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [(saltedWorldGame_eq_memoize_and_eager p.sys _).1]
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_inv hNeT]
  let hMemo := memoize (fun _ : (ComDigest × Context) × Salt => PMF.uniformOfFintype Target)
  let progA := def2FlatToTagProg p maxCtr B.qHon sim vithVerify com deriveFin nfHon A
  let μLazy := (ProbOracleComp.runWith hMemo progA []).bind fun ((outs, stA), cache) =>
    (ProbComp.eval (runCandAll com deriveFin CExt stA.simState outs)).map
      fun cands => (outs, stA, cache, cands)
  have hInvProg := outputSatisfies_simulate (flatToTag com deriveFin nfHon)
    (def2FlatProg_inv p maxCtr sim vithVerify B A hB)
  have hUnionQ := toOuterMeasure_exists_fin_le (n := (B.qKeyGen - 1) + 1) μLazy
    (sharpAnchorSet p) {x | ∃ a, x ∈ sharpAnchorSet p a}
    fun ⟨outs', stA', cache', cands'⟩ hm ⟨a, t, cs, w, ha, rest⟩ => by
      supp_cases hm [μLazy] with ⟨⟨⟨outs, stA⟩, cache⟩, hA', cands, _, rfl, rfl, rfl, rfl⟩
      have hlen := (OutputSatisfies.of_mem_support_runWith hInvProg hA').2.1
      dsimp only at ha hlen
      exact ⟨⟨a, by omega⟩, t, cs, w, ha, rest⟩
  rw [mul_qKeyGen_unwrap_eq_sum p maxCtr B sim vithVerify A hKGPos true postSharpCore com deriveFin
    nfHon hMemo []]
  refine ((sharp_eager_to_lazy_le p maxCtr B sim vithVerify CExt A com deriveFin nfHon).trans
    (sharp_split_queried_unqueried p maxCtr B sim vithVerify CExt A com deriveFin nfHon hB)).trans
    ((add_le_add hUnionQ le_rfl).trans (add_le_add (Finset.sum_le_sum fun a _ => ?_) le_rfl))
  rw [flatPhaseAView_anchor_eq a.val (ProbOracleComp.runWith hMemo progA [])
    (fun simSt outs => ProbComp.eval (runCandAll com deriveFin CExt simSt outs))
    (fun outs stA cache cands => (outs, stA, cache, cands)) (sharpAnchorSet p a.val)
    (fun pkStar signed cache outs => postSharpSet p pkStar signed cache outs)
    (fun outs stA cache ha cands => by
      simp only [sharpAnchorSet, postSharpSet, Set.mem_ofPred_eq, not_mem_filterIssued_iff]
      exact ⟨fun ⟨t, cs, w, _, r⟩ => ⟨t, cs, w, r⟩, fun ⟨t, cs, w, r⟩ => ⟨t, cs, w, ha, r⟩⟩)
    (fun _ _ _ ha _ ⟨_, _, _, ha', _⟩ => ha ha')]
  exact def2Branch3_pointwise_of_post p maxCtr B sim vithVerify A com deriveFin nfHon hMemo []
    a.val true (fun _ q s t s' hm => (memoize_tagLog_lookup_step q s s s' t (fun _ => rfl) hm).2)
    postSharpCore
    (fun outs simSt pkStar signed cache =>
      (ProbComp.eval (runCandAll com deriveFin CExt simSt outs)).toOuterMeasure
        (postSharpSet p pkStar signed cache outs))
    (fun kp hkp outs stS signed cache hsupp _ _ =>
      def2Branch3_sharp_post_le p CExt com deriveFin kp.1 kp.2 stS.simState signed stS.tagLog cache
        (forgerPhaseA_inv p maxCtr B.qHon sim vithVerify com deriveFin nfHon hMemo kp.1 kp.2 a.val
          true (fun log c => ∀ q', log.lookup q' = c.lookup q') [] (fun _ => rfl)
          (fun q log c t c' hlog ht => (memoize_tagLog_lookup_step q log c c' t hlog ht).1)
          (fun q log c t c₁ s? hlog ht hs? => by
            have hStep := memoize_tagLog_lookup_step q log c c₁ t hlog ht
            cases s? with
            | some pre => simpa only [hUOV_sound kp hkp t pre hs?] using hStep.1
            | none =>
              intro t' c₂ ht'
              dsimp only [hMemo] at ht'
              rw [hStep.2, PMF.mem_support_pure_iff] at ht'
              rcases Prod.mk.inj ht' with ⟨rfl, rfl⟩
              exact hStep.1) A hsupp).2.2.2 outs)

end Branch3B

end Cslib.Crypto.AnonymousToken.VoleIHAT.Internal
