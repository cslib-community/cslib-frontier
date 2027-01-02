/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Unforgeability.Branches
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign.Salted
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# VOLE-IHAT Unforgeability: Salted-UOV Forger Budgets, Eager Bridge, and Phase-A Coupling

Establishes exact `(q_S, q_H)` query budgets (`def2SaltedForger_callBounded`,
`def2SaltedForgerSharp_callBounded`), world-game normalization
(`saltedWorldGame_eq_memoize_and_eager`), and lazy-to-eager equivalence
(`def2SaltedForgerOfCore_worldGame_eq_eager`) via `forgerProgCore`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleIHAT.Internal

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.AnonymousToken.VoleVitH
open Cslib.ProbOracleComp (OutputSatisfies outputSatisfies_simulateState
  isCostBounded_bind_of_outputSatisfies isCostBounded_add_scale isCostBounded_simulate)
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
local notation "VSys" => UOV.HashAndSign.TrapdoorPreimageSystem PK SK Target Preimage
local notation "VForgerSpec" =>
  ROMSignature.ForgerSpec (ComDigest × Context) ((ComDigest × Context) × Salt)
    (Salt × Option Preimage) Target
local notation "VExtSpec" => extReply Key ComDigest Salt Context Target Nullifier
local notation "VPostCore" =>
  PK → SimState → List (ComDigest × Context) → List (((ComDigest × Context) × Salt) × Target) →
    List VTuple → ProbOracleComp VExtSpec ((ComDigest × Context) × (Salt × Option Preimage))
local notation "VForgerSt" =>
  Def2ForgerState SimState PK SK Key ComDigest Salt Context Target Nullifier
local notation "VExt" =>
  VitHExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
    (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target Nullifier
local notation "VCExt" =>
  VitHCandidateExtractor SimState (RedeemInstance PK Context Challenge Nullifier)
    (RedeemWitness Key Preimage ComDigest Salt) Proof Key ComDigest Salt Context Target Nullifier
local notation "VRomQ" =>
  HQ ⊕ RomDef2Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof
local notation "VRomR" =>
  (fun _ : HQ => HOut) ⊕ₒ
    romDef2Reply PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
local notation "VTagQ" => (ComDigest × Context) × Salt
local notation "VCache3" =>
  List (Key × ComDigest) × List ((Key × Context × ℕ) × Nullifier) ×
    List ((ℕ × Context × ℕ) × Nullifier)

/-- Eager-oracle state for `def2SaltedForgerOfCoreEager` (no lazy RO caches). -/
structure Def2ForgerEagerState (SimState PK SK ComDigest Salt Context Target : Type) where
  /-- Current simulator state. -/
  simState : SimState
  /-- Issuer anchor table (`none` marks the embedded challenge key `pkStar`). -/
  anchors : List (PK × Option SK)
  /-- Honest-issue metadata `(pk, ctxIss)`. -/
  honMeta : List (PK × Context)
  /-- Pairs `(com, ctxIss)` signed under `pkStar`. -/
  signedAtStar : List (ComDigest × Context)
  /-- Recorded `Tag` input-output pairs observed during Phase A. -/
  tagLog : List (((ComDigest × Context) × Salt) × Target)

local notation "VEagerSt" =>
  Def2ForgerEagerState SimState PK SK ComDigest Salt Context Target

/-! ### Shared Salted-UOV World-Game Normalization & `evalForgerTag` -/

section WorldNorm

/-- Stateful handler turning `ROMSignature.ForgerSpec` signing queries into `Hash` + `sys.invert`.
-/
@[expose] noncomputable def saltedSignHashStep [Fintype Salt] [Nonempty Salt] (sys : VSys)
    (sk : SK) (q : (ComDigest × Context) ⊕ VTagQ) :
    StateT (List (ComDigest × Context)) (ProbOracleComp (fun _ : VTagQ => Target))
      (VForgerSpec q) :=
  fun signed =>
    match q with
    | .inl m => do
      let r ← ProbOracleComp.sample (ProbComp.uniform Salt)
      let y ← ProbOracleComp.query (spec := fun _ : VTagQ => Target) (m, r)
      let s? ← ProbOracleComp.sample (sys.invert sk y)
      return ((r, s?), m :: signed)
    | .inr hq => do
      let y ← ProbOracleComp.query (spec := fun _ : VTagQ => Target) hq
      return (y, signed)

/-- Express a salted EUF-CMA forger execution + verification as a single hash-only program. -/
@[expose] noncomputable def saltedForgerToHashProg [DecidableEq ComDigest] [DecidableEq Context]
    [DecidableEq Target] [Fintype Salt] [Nonempty Salt] (sys : VSys) (pk : PK) (sk : SK)
    (prog : ProbOracleComp VForgerSpec ((ComDigest × Context) × (Salt × Option Preimage))) :
    ProbOracleComp (fun _ : VTagQ => Target) Bool := do
  let ((mStar, (rStar, sigStar)), signed) ←
    (ProbOracleComp.simulateState (saltedSignHashStep sys sk) prog).run []
  let yStar ← ProbOracleComp.query (spec := fun _ : VTagQ => Target) (mStar, rStar)
  return sys.check pk yStar sigStar && !signed.contains mStar

/-- World-game normalization into both lazy `memoize` form and eager `tag` table form. -/
lemma saltedWorldGame_eq_memoize_and_eager [DecidableEq ComDigest] [Fintype ComDigest]
    [DecidableEq Salt] [Fintype Salt] [Nonempty Salt] [DecidableEq Context] [Fintype Context]
    [DecidableEq Target] [Fintype Target] [Nonempty Target] [Finite Preimage] (sys : VSys)
    (forger : PK → ProbOracleComp VForgerSpec ((ComDigest × Context) × (Salt × Option Preimage))) :
    ROMSignature.worldGame (UOV.HashAndSign.saltedScheme (M := ComDigest × Context) sys Salt)
        forger UOV.HashAndSign.eufCmaAccept =
      (ProbComp.eval sys.keyGen).bind (fun kp =>
        (ProbOracleComp.runWith
          (memoize (fun _ : (ComDigest × Context) × Salt => PMF.uniformOfFintype Target))
          (saltedForgerToHashProg sys kp.1 kp.2 (forger kp.1)) []).map Prod.fst) ∧
    ROMSignature.worldGame (UOV.HashAndSign.saltedScheme (M := ComDigest × Context) sys Salt)
        forger UOV.HashAndSign.eufCmaAccept =
      (ProbComp.eval sys.keyGen).bind (fun kp =>
        (PMF.uniformOfFintype (ComDigest × Salt × Context → Target)).bind fun tag =>
          OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifOracle
              fun ((c, ctx), salt) => PMF.pure (tag (c, salt, ctx)))
            (saltedForgerToHashProg sys kp.1 kp.2 (forger kp.1))) := by
  let hMemo := memoize (fun _ : (ComDigest × Context) × Salt => PMF.uniformOfFintype Target)
  have hLazy : ROMSignature.worldGame
      (UOV.HashAndSign.saltedScheme (M := ComDigest × Context) sys Salt)
      forger UOV.HashAndSign.eufCmaAccept =
      (ProbComp.eval sys.keyGen).bind fun kp =>
        (ProbOracleComp.runWith hMemo
          (saltedForgerToHashProg sys kp.1 kp.2 (forger kp.1)) []).map Prod.fst := by
    unfold ROMSignature.worldGame
    refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
    rw [UOV.HashAndSign.eval_world_eufCmaAccept]
    let fused q (sc : List (ComDigest × Context) ×
        List (((ComDigest × Context) × Salt) × Target)) :=
      (ProbOracleComp.runWith hMemo ((saltedSignHashStep sys sk q).run sc.1) sc.2).map
        fun ((r, s'), c') => (r, (s', c'))
    have hPhase := ProbOracleComp.runWith_map_state
      (ROMSignature.handler (UOV.HashAndSign.saltedScheme sys Salt) sk) fused
      (fun (c, s) => (s, c)) (fun q ⟨cache, signed⟩ => by
        rcases q with m | hq
        · dsimp only [ROMSignature.handler, UOV.HashAndSign.saltedScheme, fused, saltedSignHashStep,
            StateT.run, ROMSignature.oracle]
          rw [ProbOracleComp.runWith_sample_bind]
          simp only [ProbComp.eval_uniform, interp_norm, pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
          conv_lhs =>
            dsimp only [ROMSignature.oracle, Bind.bind, Pure.pure, StateT.bind, StateT.pure]
            simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
          dsimp only [hMemo]
          rw [PMF.bind_comm, PMF.map_bind]
          refine PMF.bind_congr_on_support _ _ _ fun ⟨y, cache'⟩ _ => ?_
          rw [ProbOracleComp.runWith_sample_bind]
          simp only [ProbOracleComp.runWith_pure,
            ← PMF.pi_map_eval (fun t => ProbComp.eval (sys.invert sk t)) y,
            PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
        · simp [ROMSignature.handler, fused, saltedSignHashStep, StateT.run, ROMSignature.oracle,
            hMemo, runWith_norm, pmf_norm, PMF.map, Function.comp_def])
      (forger pk) ([], [])
    dsimp only [saltedForgerToHashProg]
    rw [ProbOracleComp.runWith_bind, PMF.map_bind, ProbOracleComp.runWith_simulateState]
    change _ = ((ProbOracleComp.runWith fused (forger pk) ([], [])).map _).bind _
    rw [← hPhase, PMF.map_comp, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ _ => by
      simp only [UOV.HashAndSign.saltedScheme, ROMSignature.oracle, hMemo, runWith_norm,
        interp_norm, pmf_norm]
      rfl
  refine ⟨hLazy, hLazy.trans (PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_)⟩
  rw [← RandomOracle.interpret_prob_eq_memoize
      (fun _ : (ComDigest × Context) × Salt => PMF.uniformOfFintype Target)
      (saltedForgerToHashProg sys pk sk (forger pk)),
    PMF.pi_uniformOfFintype, PMF.monad_bind_eq_bind]
  relabel_uniform (⟨fun tag q => tag (q.1.1, q.2, q.1.2), fun h q => h ((q.1, q.2.2), q.2.1),
    fun _ => rfl, fun _ => rfl⟩ :
    (ComDigest × Salt × Context → Target) ≃ ((ComDigest × Context) × Salt → Target)) with tag

lemma runWith_unit_tag_eq_interpret {α : Type}
    (tag : ComDigest × Salt × Context → Target)
    (prog : ProbOracleComp (fun _ : (ComDigest × Context) × Salt => Target) α) :
    (ProbOracleComp.runWith (fun ((c, ctx), salt) (_ : Unit) =>
        PMF.pure (tag (c, salt, ctx), ())) prog ()).map Prod.fst =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        fun ((c, ctx), salt) => PMF.pure (tag (c, salt, ctx))) prog := by
  rw [← OracleComp.evalWith_eq_interpret]
  simpa [PMF.map, Function.comp_def, PMF.map_comp, PMF.map_id] using
    congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_readOnly (s := ())
      (oracle := fun ((c, ctx), salt) (_ : Unit) => PMF.pure (tag (c, salt, ctx))) prog)

/-- Evaluate a `ROMSignature.ForgerSpec` program under `saltedSignHashStep sys sk` and `hTag`. -/
@[expose] noncomputable def evalForgerTag [Fintype Salt] [Nonempty Salt] {S α : Type} (sys : VSys)
    (hTag : VTagQ → StateT S PMF Target) (sk : SK)
    (prog : ProbOracleComp VForgerSpec α) (sg : List (ComDigest × Context)) (s : S) :
    PMF ((α × List (ComDigest × Context)) × S) :=
  ProbOracleComp.runWith hTag
    ((ProbOracleComp.simulateState (saltedSignHashStep sys sk) prog).run sg) s

section EvalForgerTagLemmas

variable [Fintype Salt] [Nonempty Salt] {S α β : Type}
  (sys : UOV.HashAndSign.TrapdoorPreimageSystem PK SK Target Preimage)
  (hTag : ((ComDigest × Context) × Salt) → StateT S PMF Target) (sk : SK)

@[scoped simp] lemma evalForgerTag_pure (x : α) sg s :
    evalForgerTag sys hTag sk (pure x) sg s = PMF.pure ((x, sg), s) := by
  simp [evalForgerTag, ProbOracleComp.simulateState_pure, StateT.run_pure, runWith_norm]

@[scoped simp] lemma evalForgerTag_bind (m : ProbOracleComp VForgerSpec α)
    (f : α → ProbOracleComp VForgerSpec β) sg s :
    evalForgerTag (α := β) sys hTag sk (m >>= f) sg s =
      (evalForgerTag (α := α) sys hTag sk m sg s).bind fun ((x, sg'), s') =>
        evalForgerTag sys hTag sk (f x) sg' s' := by
  simp only [evalForgerTag, ProbOracleComp.simulateState_bind, StateT.run_bind, runWith_norm]

@[scoped simp] lemma evalForgerTag_map (f : α → β) (prog : ProbOracleComp VForgerSpec α) sg s :
    evalForgerTag sys hTag sk (f <$> prog) sg s =
      (evalForgerTag sys hTag sk prog sg s).map fun (((a, sg'), s')) => (((f a, sg'), s')) := by
  rw [map_eq_pure_bind, evalForgerTag_bind]
  simp [evalForgerTag_pure, PMF.map, Function.comp_def]

@[scoped simp] lemma evalForgerTag_sample (c : ProbComp α) sg s :
    evalForgerTag sys hTag sk (ProbOracleComp.sample c) sg s =
      (ProbComp.eval c).map fun x => ((x, sg), s) := by
  simp [evalForgerTag, ProbOracleComp.simulateState_sample, StateT.run_lift, runWith_norm,
    PMF.map, Function.comp_def]

@[scoped simp] lemma evalForgerTag_sign (m : ComDigest × Context) sg s :
    evalForgerTag (α := Salt × Option Preimage) sys hTag sk
      (ProbOracleComp.query (spec := VForgerSpec) (Sum.inl m)) sg s =
      (PMF.uniformOfFintype Salt).bind fun salt =>
        (hTag (m, salt) s).bind fun (t, s') =>
          (ProbComp.eval (sys.invert sk t)).map fun s? => (((salt, s?), m :: sg), s') := by
  simp only [evalForgerTag, ProbOracleComp.simulateState_query, saltedSignHashStep, StateT.run,
    runWith_norm, ProbComp.eval_uniform, PMF.map, Function.comp_def]

@[scoped simp] lemma evalForgerTag_hash (q : (ComDigest × Context) × Salt) sg s :
    evalForgerTag (α := Target) sys hTag sk
      (ProbOracleComp.query (spec := VForgerSpec) (Sum.inr q)) sg s =
      (hTag q s).map fun (t, s') => ((t, sg), s') := by
  simp only [evalForgerTag, ProbOracleComp.simulateState_query, saltedSignHashStep, StateT.run,
    runWith_norm, PMF.map, Function.comp_def]

lemma saltedForgerToHashProg_runWith_sample_bind [DecidableEq ComDigest] [DecidableEq Context]
    [DecidableEq Target] (pk : PK) (c : ProbComp α)
    (body : α → ProbOracleComp VForgerSpec ((ComDigest × Context) × (Salt × Option Preimage)))
    (s : S) :
    ProbOracleComp.runWith hTag (saltedForgerToHashProg sys pk sk (ProbOracleComp.sample c >>=
        body)) s =
      (ProbComp.eval c).bind fun a =>
        ProbOracleComp.runWith hTag (saltedForgerToHashProg sys pk sk (body a)) s := by
  dsimp only [saltedForgerToHashProg]
  rw [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_sample, StateT.run_bind,
    StateT.run_lift]
  simp only [bind_assoc, pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    PMF.bind_map, Function.comp_def]

end EvalForgerTagLemmas
end WorldNorm

/-! ### Unified 3-Channel Auxiliary-Oracle Forger & Lazy-to-Eager Equivalence -/

section LazyToEager

/-- Unified 3-channel non-`Tag` auxiliary random oracle (`Com`, `Derive`, `nfHon`). -/
private inductive AuxROQuery (Key Context : Type) (maxCtr qHon : ℕ) where
  | com (k : Key) | derive (k : Key) (ctx : Context) (ctr : Fin maxCtr)
  | nfHon (h : Fin qHon) (ctx : Context) (ctr : Fin maxCtr)
  deriving DecidableEq

/-- Reply family for auxiliary non-`Tag` random-oracle queries (`com`, `derive`, `nfHon`). -/
private abbrev auxROReply (ComDigest Nullifier : Type) {Key Context : Type} {maxCtr qHon : ℕ} :
    AuxROQuery Key Context maxCtr qHon → Type
  | .com _ => ComDigest
  | .derive _ _ _ | .nfHon _ _ _ => Nullifier

private local instance [Fintype ComDigest] [Fintype Nullifier] {Key Context : Type}
    {maxCtr qHon : ℕ} :
    ∀ q : AuxROQuery Key Context maxCtr qHon, Fintype (auxROReply ComDigest Nullifier q) :=
  fun | .com _ | .derive _ _ _ | .nfHon _ _ _ => inferInstance

private local instance [Nonempty ComDigest] [Nonempty Nullifier] {Key Context : Type}
    {maxCtr qHon : ℕ} :
    ∀ q : AuxROQuery Key Context maxCtr qHon, Nonempty (auxROReply ComDigest Nullifier q) :=
  fun | .com _ | .derive _ _ _ | .nfHon _ _ _ => inferInstance

/-- Combined oracle spec joining auxiliary random oracles with the salted-UOV `ForgerSpec`. -/
private abbrev ForgerAuxSpec (Key ComDigest Salt Context Target Preimage Nullifier : Type)
    (maxCtr qHon : ℕ) :=
  auxROReply ComDigest Nullifier (Key := Key) (Context := Context) (maxCtr := maxCtr)
    (qHon := qHon) ⊕ₒ
  ROMSignature.ForgerSpec (ComDigest × Context) ((ComDigest × Context) × Salt)
    (Salt × Option Preimage) Target

local notation "VAuxSpec" =>
  ForgerAuxSpec Key ComDigest Salt Context Target Preimage Nullifier

private def auxROEquiv {Key Context : Type} {maxCtr qHon : ℕ} :
    AuxROQuery Key Context maxCtr qHon ≃
      Key ⊕ (Key × Context × Fin maxCtr) ⊕ (Fin qHon × Context × Fin maxCtr) :=
  ⟨fun | .com k => .inl k | .derive k ctx ctr => .inr (.inl (k, ctx, ctr))
       | .nfHon h ctx ctr => .inr (.inr (h, ctx, ctr)),
   fun | .inl k => .com k | .inr (.inl (k, ctx, ctr)) => .derive k ctx ctr
       | .inr (.inr (h, ctx, ctr)) => .nfHon h ctx ctr,
   fun q => by cases q <;> rfl, fun x => by rcases x with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl⟩

private def auxTableEquiv {Key Context ComDigest Nullifier : Type} {maxCtr qHon : ℕ} :
    ((q : AuxROQuery Key Context maxCtr qHon) → auxROReply ComDigest Nullifier q) ≃
      (Key → ComDigest) × (Key × Context × Fin maxCtr → Nullifier) ×
      (Fin qHon × Context × Fin maxCtr → Nullifier) :=
  ⟨fun f => (fun k => f (.com k), fun x => f (.derive x.1 x.2.1 x.2.2),
      fun x => f (.nfHon x.1 x.2.1 x.2.2)),
   fun t => fun | .com k => t.1 k | .derive k ctx ctr => t.2.1 (k, ctx, ctr)
                | .nfHon h ctx ctr => t.2.2 (h, ctx, ctr),
   fun _ => funext fun q => by cases q <;> rfl, fun _ => rfl⟩

private def toAuxCache [DecidableEq Key] [DecidableEq Context] {maxCtr qHon : ℕ}
    (cc : List (Key × ComDigest)) (dc : List ((Key × Context × ℕ) × Nullifier))
    (nc : List ((ℕ × Context × ℕ) × Nullifier)) :
    RandomOracle.Cache (auxROReply ComDigest Nullifier (Key := Key) (Context := Context)
      (maxCtr := maxCtr) (qHon := qHon))
  | .com k => cc.lookup k
  | .derive k ctx ctr => dc.lookup (k, ctx, ctr.val)
  | .nfHon h ctx ctr => nc.lookup (h.val, ctx, ctr.val)

private def extToAuxForger [Inhabited Nullifier] {maxCtr qHon : ℕ} {α : Type}
    (prog : ProbOracleComp VExtSpec α) : ProbOracleComp (VAuxSpec maxCtr qHon) α :=
  ProbOracleComp.simulate (fun q =>
    match q with
    | .com k => ProbOracleComp.query (spec := VAuxSpec maxCtr qHon) (.inl (.com k))
    | .tag c salt ctx =>
      ProbOracleComp.query (spec := VAuxSpec maxCtr qHon) (.inr (.inr ((c, ctx), salt)))
    | .derive k ctx ctr =>
      if hc : ctr < maxCtr then
        ProbOracleComp.query (spec := VAuxSpec maxCtr qHon) (.inl (.derive k ctx ⟨ctr, hc⟩))
      else pure default) prog

/-- Eagerly resolve auxiliary RO queries while forwarding forger queries. -/
private def auxForgerToEager {maxCtr qHon : ℕ}
    (com : Key → ComDigest) (deriveFin : Key × Context × Fin maxCtr → Nullifier)
    (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier)
    (q : AuxROQuery Key Context maxCtr qHon ⊕ ((ComDigest × Context) ⊕ VTagQ)) :
    ProbOracleComp VForgerSpec (VAuxSpec maxCtr qHon q) :=
  match q with
  | .inl (.com k) => pure (com k)
  | .inl (.derive k ctx ctr) => pure (deriveFin (k, ctx, ctr))
  | .inl (.nfHon h ctx ctr) => pure (nfHon (h, ctx, ctr))
  | .inr fq => ProbOracleComp.query fq

/-- Eager `ExtQuery` translator into `ROMSignature.ForgerSpec`. -/
@[expose] def liftExtToForgerEager [Inhabited Nullifier] (maxCtr : ℕ)
    (com : Key → ComDigest) (deriveFin : Key × Context × Fin maxCtr → Nullifier) {α : Type}
    (prog : ProbOracleComp VExtSpec α) : ProbOracleComp VForgerSpec α :=
  ProbOracleComp.simulate (fun q =>
    match q with
    | .com k => pure (com k)
    | .tag c salt ctx => ProbOracleComp.query (spec := VForgerSpec) (Sum.inr ((c, ctx), salt))
    | .derive k ctx ctr =>
      pure (if hc : ctr < maxCtr then deriveFin (k, ctx, ⟨ctr, hc⟩) else default)) prog

private noncomputable def auxForgerToAux [Fintype Salt] [Nonempty Salt] {maxCtr qHon : ℕ}
    (sys : VSys) (sk : SK) (tag : ComDigest × Salt × Context → Target)
    (q : AuxROQuery Key Context maxCtr qHon ⊕ ((ComDigest × Context) ⊕ VTagQ)) :
    StateT (List (ComDigest × Context))
      (ProbOracleComp (auxROReply ComDigest Nullifier (Key := Key) (Context := Context)
        (maxCtr := maxCtr) (qHon := qHon))) (VAuxSpec maxCtr qHon q) :=
  fun sg => match q with
    | .inl aq => (·, sg) <$> ProbOracleComp.query aq
    | .inr (.inl m) => do
      let r ← ProbOracleComp.sample (ProbComp.uniform Salt)
      let s? ← ProbOracleComp.sample (sys.invert sk (tag (m.1, r, m.2)))
      return ((r, s?), m :: sg)
    | .inr (.inr hq) => pure (tag (hq.1.1, hq.2, hq.1.2), sg)

private noncomputable def auxForgerToLazy [DecidableEq Key] [Fintype ComDigest] [Nonempty ComDigest]
    [DecidableEq Context] [Fintype Nullifier] [Nonempty Nullifier] {maxCtr qHon : ℕ}
    (q : AuxROQuery Key Context maxCtr qHon ⊕ ((ComDigest × Context) ⊕ VTagQ)) :
    StateT VCache3 (ProbOracleComp VForgerSpec) (VAuxSpec maxCtr qHon q) :=
  fun (cc, dc, nc) => match q with
  | .inl (.com k) => do
    let (c, cc') ← ProbOracleComp.sample (lazyLookupOrSample k cc)
    return (c, (cc', dc, nc))
  | .inl (.derive k ctx ctr) => do
    let (nf, dc') ← ProbOracleComp.sample (lazyLookupOrSample (k, ctx, ctr.val) dc)
    return (nf, (cc, dc', nc))
  | .inl (.nfHon h ctx ctr) => do
    let (nf, nc') ← ProbOracleComp.sample (lazyLookupOrSample (h.val, ctx, ctr.val) nc)
    return (nf, (cc, dc, nc'))
  | .inr fq => do
    let r ← ProbOracleComp.query fq
    return (r, (cc, dc, nc))

private lemma lazyLookup_aux_channel {K V : Type} [DecidableEq K] [Fintype V] [Nonempty V]
    {Q : Type} [DecidableEq Q] {R : Q → Type}
    (dist : (q : Q) → PMF (R q)) (q : Q) (k : K) (l : List (K × V))
    (pack : List (K × V) → RandomOracle.Cache R)
    (hEqR : R q = V) (hDist : dist q = hEqR ▸ PMF.uniformOfFintype V)
    (hRead : pack l q = hEqR ▸ l.lookup k)
    (hUpd : ∀ y : V, pack ((k, y) :: l) = Function.update (pack l) q (some (hEqR ▸ y))) :
    (ProbComp.eval (lazyLookupOrSample k l)).map (fun (y, l') => (hEqR ▸ y, pack l')) =
      RandomOracle.answer dist q (pack l) := by
  subst hEqR
  dsimp only [lazyLookupOrSample, RandomOracle.answer]
  rw [hRead, hDist]
  cases l.lookup k <;>
    simp [ProbComp.eval_uniform, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, hUpd]

lemma lookup_cons_eq_ite {K V : Type} [DecidableEq K] (k k' : K) (y : V) (l : List (K × V)) :
    ((k, y) :: l).lookup k' = if k' = k then some y else l.lookup k' := by
  by_cases h : k' = k
  · subst h
    simp
  · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h, h]

private lemma lazyLookup_toAuxCache [DecidableEq Key] [DecidableEq Context]
    [Fintype ComDigest] [Nonempty ComDigest] [Fintype Nullifier] [Nonempty Nullifier]
    {maxCtr qHon : ℕ}
    (cc : List (Key × ComDigest)) (dc : List ((Key × Context × ℕ) × Nullifier))
    (nc : List ((ℕ × Context × ℕ) × Nullifier)) :
    let distAux := fun q : AuxROQuery Key Context maxCtr qHon =>
      PMF.uniformOfFintype (auxROReply ComDigest Nullifier q)
    (∀ k, (ProbComp.eval (lazyLookupOrSample k cc)).map
        (fun (y, cc') => (y, toAuxCache cc' dc nc)) =
      RandomOracle.answer distAux (.com k) (toAuxCache cc dc nc)) ∧
    (∀ k ctx (ctr : Fin maxCtr),
      (ProbComp.eval (lazyLookupOrSample (k, ctx, ctr.val) dc)).map
        (fun (y, dc') => (y, toAuxCache cc dc' nc)) =
      RandomOracle.answer distAux (.derive k ctx ctr) (toAuxCache cc dc nc)) ∧
    (∀ (h : Fin qHon) ctx (ctr : Fin maxCtr),
      (ProbComp.eval (lazyLookupOrSample (h.val, ctx, ctr.val) nc)).map
        (fun (y, nc') => (y, toAuxCache cc dc nc')) =
      RandomOracle.answer distAux (.nfHon h ctx ctr) (toAuxCache cc dc nc)) := by
  intro distAux
  refine ⟨fun k => lazyLookup_aux_channel distAux (.com k) k cc (fun c => toAuxCache c dc nc)
      rfl rfl rfl fun y => funext fun q => ?_,
    fun k ctx ctr => lazyLookup_aux_channel distAux (.derive k ctx ctr) (k, ctx, ctr.val) dc
      (fun d => toAuxCache cc d nc) rfl rfl rfl fun y => funext fun q => ?_,
    fun h ctx ctr => lazyLookup_aux_channel distAux (.nfHon h ctx ctr) (h.val, ctx, ctr.val) nc
      (fun n => toAuxCache cc dc n) rfl rfl rfl fun y => funext fun q => ?_⟩
  · by_cases h : q = .com k
    · subst h
      simp [toAuxCache, Function.update]
    · simp only [Function.update_of_ne h]
      cases q with
      | com _ =>
        simp only [toAuxCache, lookup_cons_eq_ite, ite_eq_right_iff]
        exact fun he => (h (he ▸ rfl)).elim
      | derive _ _ _ | nfHon _ _ _ => rfl
  · by_cases h : q = .derive k ctx ctr
    · subst h
      simp [toAuxCache, Function.update]
    · simp only [Function.update_of_ne h]
      cases q with
      | derive _ _ _ =>
        simp only [toAuxCache, lookup_cons_eq_ite, Prod.ext_iff, ← Fin.ext_iff, ite_eq_right_iff]
        exact fun ⟨h1, h2, h3⟩ => (h (by rw [h1, h2, h3])).elim
      | com _ | nfHon _ _ _ => rfl
  · by_cases h : q = .nfHon h ctx ctr
    · subst h
      simp [toAuxCache, Function.update]
    · simp only [Function.update_of_ne h]
      cases q with
      | nfHon _ _ _ =>
        simp only [toAuxCache, lookup_cons_eq_ite, Prod.ext_iff, ← Fin.ext_iff, ite_eq_right_iff]
        exact fun ⟨h1, h2, h3⟩ => (h (by rw [h1, h2, h3])).elim
      | com _ | derive _ _ _ => rfl

private lemma auxForger_eager_eq [Fintype Salt] [Nonempty Salt] {maxCtr qHon : ℕ} {α : Type}
    (sys : VSys) (sk : SK) (tag : ComDigest × Salt × Context → Target)
    (m : ProbOracleComp (VAuxSpec maxCtr qHon) α) (com : Key → ComDigest)
    (deriveFin : Key × Context × Fin maxCtr → Nullifier)
    (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier) :
    let tbl := auxTableEquiv.symm (com, deriveFin, nfHon)
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (tbl q))
        ((ProbOracleComp.simulateState (auxForgerToAux sys sk tag) m).run []) =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          fun ((c, ctx), salt) => PMF.pure (tag (c, salt, ctx)))
        ((ProbOracleComp.simulateState (saltedSignHashStep sys sk)
          (ProbOracleComp.simulate (auxForgerToEager com deriveFin nfHon) m)).run []) := by
  intro tbl
  rw [← runWith_unit_tag_eq_interpret tag, ProbOracleComp.simulateState_simulate,
    ProbOracleComp.runWith_simulateState, PMF.map_comp,
    show (fun q => PMF.pure (tbl q)) = fun q => ProbComp.eval (pure (tbl q)) from rfl,
    ← ProbOracleComp.eval_run, ProbOracleComp.run_simulateState, ProbOracleComp.eval_runState]
  symm
  exact ProbOracleComp.runWith_map_state _ _ Prod.fst (fun q ⟨sg, _⟩ => by
    rcases q with aq | fq
    · dsimp only [auxForgerToEager]
      cases aq <;> (
        simp only [tbl, auxTableEquiv, ProbOracleComp.simulateState_pure, StateT.run_pure]
        simp [auxForgerToAux, StateT.run, ProbComp.eval_pure, runWith_norm])
    · cases fq <;> simp [auxForgerToEager, auxForgerToAux, saltedSignHashStep, StateT.run,
        ProbOracleComp.simulateState_query, runWith_norm, ProbComp.eval_uniform, PMF.map,
        PMF.bind_bind, PMF.pure_bind, Function.comp_def]) m ([], ())

private lemma auxForger_lazy_eq [DecidableEq Key] [Fintype ComDigest] [Nonempty ComDigest]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Context] [Fintype Nullifier] [Nonempty Nullifier]
    {maxCtr qHon : ℕ} {α : Type} (sys : VSys) (sk : SK)
    (tag : ComDigest × Salt × Context → Target)
    (m : ProbOracleComp (VAuxSpec maxCtr qHon) α) :
    (ProbOracleComp.runWith
        (RandomOracle.answer fun q : AuxROQuery Key Context maxCtr qHon =>
          PMF.uniformOfFintype (auxROReply ComDigest Nullifier q))
        ((ProbOracleComp.simulateState (auxForgerToAux sys sk tag) m).run []) (fun _ => none)).map
        Prod.fst =
      (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          fun ((c, ctx), salt) => PMF.pure (tag (c, salt, ctx)))
        ((ProbOracleComp.simulateState (saltedSignHashStep sys sk)
          ((ProbOracleComp.simulateState (auxForgerToLazy (Preimage := Preimage)) m).run
            ([], [], []))).run [])).map fun ((r, _), sg) => (r, sg) := by
  let distAux := fun q : AuxROQuery Key Context maxCtr qHon =>
    PMF.uniformOfFintype (auxROReply ComDigest Nullifier q)
  let hUnit : VTagQ → StateT Unit PMF Target := fun q _ => PMF.pure (tag (q.1.1, q.2, q.1.2), ())
  let hFused (q : AuxROQuery Key Context maxCtr qHon ⊕ ((ComDigest × Context) ⊕ VTagQ))
      (s : (VCache3 × List (ComDigest × Context)) × Unit) :=
    (ProbOracleComp.runWith hUnit ((ProbOracleComp.simulateState (saltedSignHashStep sys sk)
      ((auxForgerToLazy (Preimage := Preimage) q).run s.1.1)).run s.1.2) s.2).map
      fun (((r, c'), sg'), u') => (r, ((c', sg'), u'))
  rw [← runWith_unit_tag_eq_interpret tag, ProbOracleComp.runWith_simulateState, PMF.map_comp]
  have hFuse := congrArg (fun p => (ProbOracleComp.runWith hUnit p ()).map
      fun ((r, (_, sg)), _) => (r, sg))
    (ProbOracleComp.map_simulateState_simulateState (auxForgerToLazy (Preimage := Preimage))
      (saltedSignHashStep sys sk) m ([], [], []) []).symm
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulateState] at hFuse
  simp only [Prod.map, Function.comp_def, id_eq, ProbOracleComp.fuseStateHandler, StateT.run,
    runWith_norm, PMF.map_comp] at hFuse
  have hMap := ProbOracleComp.runWith_map_state hFused
    (fun q s => (ProbOracleComp.runWith (RandomOracle.answer distAux)
        ((auxForgerToAux sys sk tag q).run s.1) s.2).map fun ((r, sg'), ac') => (r, (sg', ac')))
    (fun ⟨⟨⟨cc, dc, nc⟩, sg⟩, _⟩ => (sg, toAuxCache cc dc nc))
    (fun q ⟨⟨⟨cc, dc, nc⟩, sg⟩, ⟨⟩⟩ => by
      have hL := lazyLookup_toAuxCache (maxCtr := maxCtr) (qHon := qHon) cc dc nc
      dsimp only [hFused]
      rw [PMF.map_comp,
        show (auxForgerToLazy (Preimage := Preimage) q).run (cc, dc, nc) =
          auxForgerToLazy (Preimage := Preimage) q (cc, dc, nc) from rfl,
        show (auxForgerToAux sys sk tag q).run sg = auxForgerToAux sys sk tag q sg from rfl]
      rcases q with aq | fq
      · cases aq <;> (
          simp only [auxForgerToLazy, auxForgerToAux, ProbOracleComp.simulateState_bind,
            ProbOracleComp.simulateState_sample, ProbOracleComp.simulateState_pure,
            StateT.run_bind, StateT.run_lift, StateT.run_pure, runWith_norm, pmf_norm,
            Function.comp_def]
          first | rw [← hL.1 _, PMF.map_comp] | rw [← hL.2.1 _ _ _, PMF.map_comp]
                | rw [← hL.2.2 _ _ _, PMF.map_comp]
          rfl)
      · cases fq <;> (
          simp only [auxForgerToLazy, auxForgerToAux, ProbOracleComp.simulateState_bind,
            ProbOracleComp.simulateState_query, ProbOracleComp.simulateState_pure, StateT.run_bind,
            StateT.run_pure]
          simp [saltedSignHashStep, StateT.run, hUnit, runWith_norm, ProbComp.eval_uniform,
            PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]))
    m ((([], [], []), []), ())
  rw [show (fun _ => none) = toAuxCache (maxCtr := maxCtr) (qHon := qHon) ([] : List _) [] []
    from funext fun q => by cases q <;> rfl]
  simp only [PMF.map_comp, Function.comp_def]
  exact (by simpa only [hFused, StateT.run, PMF.map_comp, Function.comp_def] using
    (congrArg (PMF.map fun x => (x.1, x.2.1)) hMap).symm : _ = _).trans hFuse

private lemma simulateState_map_state {Q₁ Q₂ S₁ S₂ α : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
    (h₁ : (q : Q₁) → StateT S₁ (ProbOracleComp R₂) (R₁ q))
    (h₂ : (q : Q₁) → StateT S₂ (ProbOracleComp R₂) (R₁ q)) (f : S₁ → S₂)
    (hstep : ∀ q s, (fun (r, s') => (r, f s')) <$> (h₁ q).run s = (h₂ q).run (f s))
    (pr : ProbOracleComp R₁ α) (s : S₁) :
    (fun (a, s') => (a, f s')) <$> (ProbOracleComp.simulateState h₁ pr).run s =
      (ProbOracleComp.simulateState h₂ pr).run (f s) := by
  induction pr generalizing s with
  | pure _ => simp [ProbOracleComp.simulateState_pure, StateT.run_pure]
  | liftBind op cont ih =>
    rcases op with n | q
    · rw [show (.liftBind (.inl n) cont : ProbOracleComp R₁ α) =
          ProbOracleComp.sample (ProbComp.unifFin n) >>= cont from rfl,
        ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_sample, StateT.run_bind,
        StateT.run_lift, map_bind, bind_assoc]
      exact congrArg (Bind.bind _) (funext fun x => (pure_bind ..).trans (ih x s))
    · rw [show (.liftBind (.inr q) cont : ProbOracleComp R₁ α) =
          ProbOracleComp.query q >>= cont from rfl]
      simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
        StateT.run_bind, map_bind]
      rw [← hstep q s, bind_map_left]
      exact congrArg (Bind.bind _) (funext fun ⟨r, s'⟩ => ih r s')

section ForgerCore

variable [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier]
  (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ HOut) (maxCtr : ℕ)

/-- Shared `honestRedeem` simulation tail for Phase-A forger handlers. -/
@[expose] noncomputable def forgerRedeemTail {Q : Type} {R : Q → Type} (sim : VSim)
    (vithVerify : VVerify) (P : List PK) (ctxIss ctxRed : Context) (chal : Challenge) (Bd : ℕ)
    (st : VEagerSt) (nf : Nullifier) :
    ProbOracleComp R (Option (Nullifier × Proof) × VEagerSt) := do
  let (pf?, s₁) ← ProbOracleComp.sample
    ((sim.simP ⟨P, nf, ctxIss, ctxRed, chal, Bd⟩).run st.simState)
  match pf? with
  | none => return (none, { st with simState := s₁ })
  | some pf => do
    let (_, s₂) ← ProbOracleComp.sample
      (runVerifySimH sim vithVerify ⟨P, nf, ctxIss, ctxRed, chal, Bd⟩ pf s₁)
    return (some (nf, pf), { st with simState := s₂ })

/-- Generic Phase-A forger query handler parameterized by its `(Com, Derive, nfHon, Sign, Tag)`
oracle actions, shared between the private `AuxROQuery`-backed lazy bridge (`forgerStepCore`) and
the public eager handler (`def2SaltedForgerStepEager`). -/
@[expose] noncomputable def def2SaltedForgerStepWith {Q : Type} {R : Q → Type} (qHon : ℕ)
    (sim : VSim) (vithVerify : VVerify)
    (onCom : Key → ProbOracleComp R ComDigest)
    (onDerive : Key → Context → Fin maxCtr → ProbOracleComp R Nullifier)
    (onNfHon : Fin qHon → Context → Fin maxCtr → ProbOracleComp R Nullifier)
    (onSign : ComDigest × Context → ProbOracleComp R (Salt × Option Preimage))
    (onTag : VTagQ → ProbOracleComp R Target) (pkStar : PK) (aStar : ℕ) (recordTagOnNone : Bool)
    (q : VRomQ) : StateT VEagerSt (ProbOracleComp R) (VRomR q) := fun st =>
  match q with
  | .inl hq => do
    let ((y, _), s') ← ProbOracleComp.sample ((sim.simH hq).run st.simState)
    return (y, { st with simState := s' })
  | .inr (.inl (.com k)) => do
    let c ← onCom k
    return (c, st)
  | .inr (.inl (.tag c salt ctx)) => do
    let t ← onTag ((c, ctx), salt)
    return (t, { st with tagLog := (((c, ctx), salt), t) :: st.tagLog })
  | .inr (.inl (.derive k ctx ctr)) =>
    if hc : ctr < maxCtr then do
      let nf ← onDerive k ctx ⟨ctr, hc⟩
      return (nf, st)
    else pure (default, st)
  | .inr (.inr .keyGen) =>
    if st.anchors.length = aStar then
      pure (pkStar, { st with anchors := st.anchors ++ [(pkStar, none)] })
    else do
      let kp ← ProbOracleComp.sample p.sys.keyGen
      return (kp.1, { st with anchors := st.anchors ++ [(kp.1, some kp.2)] })
  | .inr (.inr (.issue i ctxIss c)) =>
    match st.anchors[i]? with
    | none => pure (none, st)
    | some (pkI, none) => do
      let (salt, s?) ← onSign (c, ctxIss)
      let log' ←
        match s? with
        | some s => pure ((((c, ctxIss), salt), p.sys.eval pkI s) :: st.tagLog)
        | none =>
          if recordTagOnNone then do
            let t ← onTag ((c, ctxIss), salt)
            pure ((((c, ctxIss), salt), t) :: st.tagLog)
          else pure st.tagLog
      return (s?.map (salt, ·),
        { st with signedAtStar := (c, ctxIss) :: st.signedAtStar, tagLog := log' })
    | some (_, some sk) => do
      let salt ← ProbOracleComp.sample (ProbComp.uniform Salt)
      let t ← onTag ((c, ctxIss), salt)
      let s? ← ProbOracleComp.sample (p.sys.invert sk t)
      return (s?.map (salt, ·), { st with tagLog := (((c, ctxIss), salt), t) :: st.tagLog })
  | .inr (.inr (.honestIssue i ctxIss)) =>
    match st.anchors[i]? with
    | none => pure ((), st)
    | some (pkI, _) => pure ((), { st with honMeta := st.honMeta ++ [(pkI, ctxIss)] })
  | .inr (.inr (.honestRedeem h P ctxRed chal Bd ctr)) =>
    match st.honMeta[h]? with
    | none => pure (none, st)
    | some (pkI, ctxIss) =>
      if validPolicyList p.validPK p.maxAnchorsCap P && decide (pkI ∈ P) &&
          voleValidBound p.maxShowsCap Bd && decide (ctr < Bd) then do
        let nf ←
          if hh : h < qHon then
            if hc : ctr < maxCtr then onNfHon ⟨h, hh⟩ ctxRed ⟨ctr, hc⟩
            else pure default
          else pure default
        forgerRedeemTail sim vithVerify P ctxIss ctxRed chal Bd st nf
      else pure (none, st)

/-- Single-step core forger handler parameterized over `AuxROQuery ⊕ ForgerSpec`. -/
private noncomputable def forgerStepCore (qHon : ℕ) (sim : VSim) (vithVerify : VVerify)
    (pkStar : PK) (aStar : ℕ) (recordTagOnNone : Bool) (q : VRomQ) :
    StateT VEagerSt (ProbOracleComp (VAuxSpec maxCtr qHon)) (VRomR q) :=
  def2SaltedForgerStepWith p maxCtr qHon sim vithVerify
    (fun k => ProbOracleComp.query (spec := VAuxSpec maxCtr qHon) (.inl (.com k)))
    (fun k ctx ctr =>
      ProbOracleComp.query (spec := VAuxSpec maxCtr qHon) (.inl (.derive k ctx ctr)))
    (fun h ctx ctr =>
      ProbOracleComp.query (spec := VAuxSpec maxCtr qHon) (.inl (.nfHon h ctx ctr)))
    (fun m => ProbOracleComp.query (spec := VAuxSpec maxCtr qHon) (.inr (.inl m)))
    (fun hq => ProbOracleComp.query (spec := VAuxSpec maxCtr qHon) (.inr (.inr hq)))
    pkStar aStar recordTagOnNone q

/-- Eager Phase-A step over fixed `(com, deriveFin, nfHon)` tables. -/
@[expose] noncomputable def def2SaltedForgerStepEager (qHon : ℕ) (sim : VSim) (vithVerify : VVerify)
    (com : Key → ComDigest) (deriveFin : Key × Context × Fin maxCtr → Nullifier)
    (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier)
    (pkStar : PK) (aStar : ℕ) (recordTagOnNone : Bool) (q : VRomQ) :
    StateT VEagerSt (ProbOracleComp VForgerSpec) (VRomR q) :=
  def2SaltedForgerStepWith p maxCtr qHon sim vithVerify
    (fun k => pure (com k)) (fun k ctx ctr => pure (deriveFin (k, ctx, ctr)))
    (fun h ctx ctr => pure (nfHon (h, ctx, ctr)))
    (fun m => ProbOracleComp.query (spec := VForgerSpec) (.inl m))
    (fun hq => ProbOracleComp.query (spec := VForgerSpec) (.inr hq))
    pkStar aStar recordTagOnNone q

private lemma simulate_forgerStepCore_eq_eager (qHon : ℕ) (sim : VSim) (vithVerify : VVerify)
    (com : Key → ComDigest) (deriveFin : Key × Context × Fin maxCtr → Nullifier)
    (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier)
    (pkStar : PK) (aStar : ℕ) (recordTagOnNone : Bool) (q : VRomQ) (st : VEagerSt) :
    ProbOracleComp.simulate (auxForgerToEager com deriveFin nfHon)
      ((forgerStepCore p maxCtr qHon sim vithVerify pkStar aStar recordTagOnNone q).run st) =
    (def2SaltedForgerStepEager p maxCtr qHon sim vithVerify com deriveFin nfHon pkStar aStar
      recordTagOnNone q).run st := by
  have hTail : ∀ P ctxIss ctxRed chal Bd nf,
      ProbOracleComp.simulate (auxForgerToEager com deriveFin nfHon)
        (forgerRedeemTail (R := VAuxSpec maxCtr qHon) sim vithVerify P ctxIss ctxRed chal Bd
          st nf) =
      forgerRedeemTail (R := VForgerSpec) sim vithVerify P ctxIss ctxRed chal Bd st nf :=
    fun _ _ _ _ _ _ => by
      simp only [forgerRedeemTail, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      exact congrArg (Bind.bind _) (funext fun ⟨pf?, _⟩ => by
        cases pf? <;> simp [ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure])
  rcases q with hq | eq | dq
  · simp [forgerStepCore, def2SaltedForgerStepEager, def2SaltedForgerStepWith, StateT.run,
      ProbOracleComp.simulate_sample]
  · cases eq with
    | com _ | tag _ _ _ =>
      simp [forgerStepCore, def2SaltedForgerStepEager, def2SaltedForgerStepWith, StateT.run,
        auxForgerToEager, ProbOracleComp.simulate_query]
    | derive _ _ _ =>
      dsimp only [forgerStepCore, def2SaltedForgerStepEager, def2SaltedForgerStepWith, StateT.run]
      split_ifs <;> simp [auxForgerToEager, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure]
  · rcases dq with _ | ⟨i, _, _⟩ | ⟨i, _⟩ | ⟨h, _, _, _, _, _⟩
    all_goals
      dsimp only [forgerStepCore, def2SaltedForgerStepEager, def2SaltedForgerStepWith, StateT.run]
    · split_ifs <;> simp [ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure]
    · cases st.anchors[i]? with
      | none => simp [ProbOracleComp.simulate_pure]
      | some anc =>
        rcases anc with ⟨_, _ | _⟩
        · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, auxForgerToEager]
          refine congrArg (Bind.bind _) (funext fun ⟨_, s?⟩ => ?_)
          cases s? <;> split_ifs <;>
            simp [auxForgerToEager, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure]
        · simp [auxForgerToEager, ProbOracleComp.simulate_sample, ProbOracleComp.simulate_query]
    · cases st.anchors[i]? <;> simp [ProbOracleComp.simulate_pure]
    · cases st.honMeta[h]? with
      | none => simp [ProbOracleComp.simulate_pure]
      | some _ =>
        dsimp only
        split_ifs <;>
          simp [ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, auxForgerToEager,
            hTail]

private noncomputable def forgerProgCore (B : RomDef2Budgets) (sim : VSim) (vithVerify : VVerify)
    (A : VAdv) (recordTagOnNone : Bool) (postCore : VPostCore) (aStar : ℕ) (pkStar : PK) :
    ProbOracleComp (VAuxSpec maxCtr B.qHon)
      ((ComDigest × Context) × (Salt × Option Preimage)) :=
  (ProbOracleComp.simulateState (forgerStepCore p maxCtr B.qHon sim vithVerify pkStar aStar
    recordTagOnNone) A).run ⟨sim.init, [], [], [], []⟩ >>= fun (outs, st) =>
  extToAuxForger (postCore pkStar st.simState st.signedAtStar st.tagLog outs)

/-- Eager-oracle version of `def2SaltedForgerOfCore` at pinned target anchor `aStar`. -/
@[expose] noncomputable def def2SaltedForgerOfCoreEagerAt (B : RomDef2Budgets) (sim : VSim)
    (vithVerify : VVerify) (A : VAdv) (recordTagOnNone : Bool) (postCore : VPostCore)
    (com : Key → ComDigest) (deriveFin : Key × Context × Fin maxCtr → Nullifier)
    (nfHon : Fin B.qHon × Context × Fin maxCtr → Nullifier) (aStar : ℕ) (pkStar : PK) :
    ProbOracleComp VForgerSpec ((ComDigest × Context) × (Salt × Option Preimage)) :=
  (ProbOracleComp.simulateState (def2SaltedForgerStepEager p maxCtr B.qHon sim vithVerify com
    deriveFin nfHon pkStar aStar recordTagOnNone) A).run ⟨sim.init, [], [], [], []⟩ >>=
  fun (outs, st) => liftExtToForgerEager maxCtr com deriveFin
    (postCore pkStar st.simState st.signedAtStar st.tagLog outs)

/-- Eager-oracle version of `def2SaltedForgerOfCore` sampling `aStar ← unifFin (B.qKeyGen - 1)`. -/
@[expose] noncomputable def def2SaltedForgerOfCoreEager (B : RomDef2Budgets) (sim : VSim)
    (vithVerify : VVerify) (A : VAdv) (recordTagOnNone : Bool) (postCore : VPostCore)
    (com : Key → ComDigest) (deriveFin : Key × Context × Fin maxCtr → Nullifier)
    (nfHon : Fin B.qHon × Context × Fin maxCtr → Nullifier) (pkStar : PK) :
    ProbOracleComp VForgerSpec ((ComDigest × Context) × (Salt × Option Preimage)) :=
  ProbOracleComp.sample (ProbComp.unifFin (B.qKeyGen - 1)) >>= fun aStar =>
    def2SaltedForgerOfCoreEagerAt p maxCtr B sim vithVerify A recordTagOnNone postCore com deriveFin
      nfHon aStar.val pkStar

omit [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier] in
private lemma forgerRedeemTail_lazy_eq [DecidableEq Key] [Fintype ComDigest] [Nonempty ComDigest]
    [DecidableEq Context] [Fintype Nullifier] [Nonempty Nullifier]
    {qHon : ℕ} (sim : VSim) (vithVerify : VVerify) P ctxIss ctxRed chal Bd (stE : VEagerSt)
    (cc : List (Key × ComDigest)) (dc : List ((Key × Context × ℕ) × Nullifier))
    (nf : Nullifier) (nc' : List ((ℕ × Context × ℕ) × Nullifier)) :
    (fun ((r, stE'), (cc', dc', nc'')) => (r,
      (⟨stE'.simState, stE'.anchors, stE'.honMeta, stE'.signedAtStar, stE'.tagLog,
        cc', dc', nc''⟩ : VForgerSt))) <$>
      (ProbOracleComp.simulateState (auxForgerToLazy (Preimage := Preimage))
        (forgerRedeemTail (R := VAuxSpec maxCtr qHon) sim vithVerify P ctxIss ctxRed chal Bd
          stE nf)).run (cc, dc, nc') =
    (do
      let (pf?, s₁) ← ProbOracleComp.sample
        ((sim.simP ⟨P, nf, ctxIss, ctxRed, chal, Bd⟩).run stE.simState)
      match pf? with
    | none =>
      return (none, ⟨s₁, stE.anchors, stE.honMeta, stE.signedAtStar, stE.tagLog, cc, dc, nc'⟩)
    | some pf => do
      let (_, s₂) ← ProbOracleComp.sample
        (runVerifySimH sim vithVerify ⟨P, nf, ctxIss, ctxRed, chal, Bd⟩ pf s₁)
      return (some (nf, pf),
        ⟨s₂, stE.anchors, stE.honMeta, stE.signedAtStar, stE.tagLog, cc, dc, nc'⟩)) := by
  simp only [forgerRedeemTail, ProbOracleComp.simulateState_bind,
    ProbOracleComp.simulateState_sample, StateT.run_bind, StateT.run_lift, map_bind, bind_assoc,
    pure_bind]
  refine congrArg (Bind.bind _) (funext fun ⟨pf?, _⟩ => ?_)
  cases pf? <;> simp [ProbOracleComp.simulateState_sample, ProbOracleComp.simulateState_pure,
    StateT.run_lift, StateT.run_pure]

private lemma forgerStepCore_lazy_eq [DecidableEq Key] [Fintype ComDigest] [Nonempty ComDigest]
    [DecidableEq Context] [Fintype Nullifier] [Nonempty Nullifier]
    (qHon : ℕ) (sim : VSim) (vithVerify : VVerify) (pkStar : PK) (aStar : ℕ)
    (recordTagOnNone : Bool) (q : VRomQ) (stE : VEagerSt) (cc : List (Key × ComDigest))
    (dc : List ((Key × Context × ℕ) × Nullifier)) (nc : List ((ℕ × Context × ℕ) × Nullifier)) :
    (fun ((r, stE'), (cc', dc', nc')) => (r,
      (⟨stE'.simState, stE'.anchors, stE'.honMeta, stE'.signedAtStar, stE'.tagLog,
        cc', dc', nc'⟩ : VForgerSt))) <$>
      (ProbOracleComp.simulateState (auxForgerToLazy (Preimage := Preimage))
        ((forgerStepCore p maxCtr qHon sim vithVerify pkStar aStar recordTagOnNone q).run stE)).run
        (cc, dc, nc) =
    (def2SaltedForgerStep p maxCtr qHon sim vithVerify pkStar aStar recordTagOnNone q).run
      ⟨stE.simState, stE.anchors, stE.honMeta, stE.signedAtStar, stE.tagLog, cc, dc, nc⟩ := by
  change _ <$> (ProbOracleComp.simulateState (auxForgerToLazy (Preimage := Preimage))
      (forgerStepCore p maxCtr qHon sim vithVerify pkStar aStar recordTagOnNone q stE)).run
      (cc, dc, nc) = def2SaltedForgerStep p maxCtr qHon sim vithVerify pkStar aStar recordTagOnNone
        q ⟨stE.simState, stE.anchors, stE.honMeta, stE.signedAtStar, stE.tagLog, cc, dc, nc⟩
  rcases q with hq | eq | dq
  · simp [forgerStepCore, def2SaltedForgerStepWith, def2SaltedForgerStep,
      ProbOracleComp.simulateState_sample, StateT.run_lift]
  · cases eq with
    | com _ | tag _ _ _ =>
      simp only [forgerStepCore, def2SaltedForgerStepWith, def2SaltedForgerStep,
        ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
        ProbOracleComp.simulateState_pure, StateT.run_bind, StateT.run_pure, map_bind]
      simp [auxForgerToLazy, StateT.run]
    | derive _ _ _ =>
      dsimp only [forgerStepCore, def2SaltedForgerStepWith, def2SaltedForgerStep]
      split_ifs <;> (
        simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
          ProbOracleComp.simulateState_pure, StateT.run_bind, StateT.run_pure, map_bind]
        simp [auxForgerToLazy, StateT.run])
  · rcases dq with _ | ⟨i, ctx, c⟩ | ⟨i, _⟩ | ⟨h, P, ctxRed, chal, Bd, ctr⟩
    all_goals dsimp only [forgerStepCore, def2SaltedForgerStepWith, def2SaltedForgerStep]
    · split_ifs <;> simp [ProbOracleComp.simulateState_sample, ProbOracleComp.simulateState_pure,
        StateT.run_lift, StateT.run_pure]
    · cases stE.anchors[i]? with
      | none => simp [ProbOracleComp.simulateState_pure, StateT.run_pure]
      | some anc =>
        rcases anc with ⟨_, _ | _⟩
        · simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
            StateT.run_bind, map_bind]
          rw [show (auxForgerToLazy (Preimage := Preimage)
              (Sum.inr (Sum.inl (c, ctx)))).run (cc, dc, nc) =
              (do let r ← ProbOracleComp.query (Sum.inl (c, ctx)); return (r, (cc, dc, nc))) from
                rfl, bind_assoc]
          refine congrArg (Bind.bind _) (funext fun ⟨_, s?⟩ => ?_)
          simp only [pure_bind]
          cases s? <;> split_ifs <;> (
            simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
              ProbOracleComp.simulateState_pure, StateT.run_bind, StateT.run_pure, map_bind]
            simp [auxForgerToLazy, StateT.run])
        · simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_sample,
            ProbOracleComp.simulateState_query, ProbOracleComp.simulateState_pure, StateT.run_bind,
            StateT.run_lift, StateT.run_pure, map_bind]
          simp [auxForgerToLazy, StateT.run]
    · cases stE.anchors[i]? <;> simp [ProbOracleComp.simulateState_pure, StateT.run_pure]
    · cases stE.honMeta[h]? with
      | none => simp [ProbOracleComp.simulateState_pure, StateT.run_pure]
      | some hm =>
        by_cases hcond : (validPolicyList p.validPK p.maxAnchorsCap P && decide (hm.1 ∈ P)
            && voleValidBound p.maxShowsCap Bd && decide (ctr < Bd)) = true
        · simp only [hcond, ↓reduceIte]
          split_ifs with hh hc
          · simp only [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query,
              StateT.run_bind, map_bind]
            rw [show (auxForgerToLazy (Preimage := Preimage)
                (Sum.inl (.nfHon ⟨h, hh⟩ ctxRed ⟨ctr, hc⟩))).run (cc, dc, nc) =
                (do let (nf, nc') ← ProbOracleComp.sample (lazyLookupOrSample (h, ctxRed, ctr) nc)
                    return (nf, (cc, dc, nc'))) from rfl, bind_assoc]
            exact congrArg (Bind.bind _) (funext fun ⟨nf, nc'⟩ =>
              (pure_bind ..).trans (forgerRedeemTail_lazy_eq maxCtr sim vithVerify P hm.2 ctxRed
                chal Bd stE cc dc nf nc'))
          all_goals
            exact forgerRedeemTail_lazy_eq maxCtr sim vithVerify P hm.2 ctxRed chal Bd stE cc dc
              default nc
        · simp [hcond, ProbOracleComp.simulateState_pure, StateT.run_pure]

private lemma forgerProgCore_eager (B : RomDef2Budgets) (sim : VSim) (vithVerify : VVerify)
    (A : VAdv) (recordTagOnNone : Bool) (postCore : VPostCore) (aStar : ℕ) (pkStar : PK)
    (com : Key → ComDigest) (deriveFin : Key × Context × Fin maxCtr → Nullifier)
    (nfHon : Fin B.qHon × Context × Fin maxCtr → Nullifier) :
    ProbOracleComp.simulate (auxForgerToEager com deriveFin nfHon)
        (forgerProgCore p maxCtr B sim vithVerify A recordTagOnNone postCore aStar pkStar) =
      def2SaltedForgerOfCoreEagerAt p maxCtr B sim vithVerify A recordTagOnNone postCore com
        deriveFin nfHon aStar pkStar := by
  dsimp only [forgerProgCore, def2SaltedForgerOfCoreEagerAt, extToAuxForger, liftExtToForgerEager]
  rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_simulateState]
  have hStepEq : (fun q st => ProbOracleComp.simulate (auxForgerToEager com deriveFin nfHon)
        (forgerStepCore p maxCtr B.qHon sim vithVerify pkStar aStar recordTagOnNone q st)) =
      def2SaltedForgerStepEager p maxCtr B.qHon sim vithVerify com deriveFin nfHon pkStar aStar
        recordTagOnNone :=
    funext fun q => funext fun st =>
      simulate_forgerStepCore_eq_eager p maxCtr B.qHon sim vithVerify com deriveFin nfHon pkStar
        aStar recordTagOnNone q st
  rw [hStepEq]
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  rw [ProbOracleComp.simulate_simulate]
  congr 1
  funext q
  cases q with
  | com _ | tag _ _ _ => rfl
  | derive _ _ ctr =>
    by_cases hc : ctr < maxCtr <;>
      simp [hc, auxForgerToEager, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure]

private lemma forgerProgCore_lazy [DecidableEq Key] [Fintype ComDigest] [Nonempty ComDigest]
    [DecidableEq Context] [Fintype Nullifier] [Nonempty Nullifier]
    (B : RomDef2Budgets) (sim : VSim) (vithVerify : VVerify) (A : VAdv) (recordTagOnNone : Bool)
    (postCore : VPostCore) (aStar : ℕ) (pkStar : PK) :
    Prod.fst <$> (ProbOracleComp.simulateState (auxForgerToLazy (Preimage := Preimage))
      (forgerProgCore p maxCtr B sim vithVerify A recordTagOnNone postCore aStar pkStar)).run
        ([], [], []) =
    (do
      let (outs, st) ← (ProbOracleComp.simulateState
        (def2SaltedForgerStep p maxCtr B.qHon sim vithVerify pkStar aStar recordTagOnNone)
        A).run ⟨sim.init, [], [], [], [], [], [], []⟩
      Prod.fst <$> (liftExtToForgerLazy maxCtr
        (postCore pkStar st.simState st.signedAtStar st.tagLog outs)).run
        (st.comCache, st.deriveCache)) := by
  let step := forgerStepCore p maxCtr B.qHon sim vithVerify pkStar aStar recordTagOnNone
  let lazyStep := def2SaltedForgerStep p maxCtr B.qHon sim vithVerify pkStar aStar recordTagOnNone
  let pack : VEagerSt × VCache3 → VForgerSt := fun (stE, (cc, dc, nc)) =>
    ⟨stE.simState, stE.anchors, stE.honMeta, stE.signedAtStar, stE.tagLog, cc, dc, nc⟩
  have hPack := (congrArg ((fun (r, s) => (r, pack s)) <$> ·)
    (ProbOracleComp.map_simulateState_simulateState step (auxForgerToLazy (Preimage := Preimage)) A
      ⟨sim.init, [], [], [], []⟩ ([], [], []))).trans
    (simulateState_map_state
      (ProbOracleComp.fuseStateHandler step (auxForgerToLazy (Preimage := Preimage))) lazyStep pack
      (fun q ⟨stE, cc, dc, nc⟩ => by
        simpa only [ProbOracleComp.fuseStateHandler, StateT.run, map_eq_pure_bind, bind_assoc,
          pure_bind, pack, step, lazyStep] using
          forgerStepCore_lazy_eq p maxCtr B.qHon sim vithVerify pkStar aStar recordTagOnNone q stE
            cc dc nc)
      A (⟨sim.init, [], [], [], []⟩, ([], [], [])))
  simp only [map_eq_pure_bind, bind_assoc, pure_bind] at hPack
  have hExt : ∀ {β : Type} (p0 : ProbOracleComp VExtSpec β) cc0 dc0 nc0,
      (fun x => (x.1, (x.2.1, x.2.2.1))) <$>
        (ProbOracleComp.simulateState (auxForgerToLazy (Preimage := Preimage))
          (extToAuxForger (maxCtr := maxCtr) (qHon := B.qHon) p0)).run (cc0, dc0, nc0) =
      (liftExtToForgerLazy (Preimage := Preimage) maxCtr p0).run (cc0, dc0) := fun p0 cc0 dc0 nc0 =>
    (congrArg _ (by rw [extToAuxForger, ProbOracleComp.simulateState_simulate])).trans
      (simulateState_map_state _ _ (fun (cc, dc, _) => (cc, dc)) (fun q ⟨cc, dc, nc⟩ => by
        cases q with
        | com _ | tag _ _ _ =>
          simp only [ProbOracleComp.simulateState_query]
          simp [auxForgerToLazy, StateT.run]
        | derive _ _ _ =>
          dsimp only
          split_ifs <;> (
            simp only [ProbOracleComp.simulateState_query, ProbOracleComp.simulateState_pure,
              StateT.run_pure]
            simp [auxForgerToLazy, StateT.run])) p0 (cc0, dc0, nc0))
  dsimp only [forgerProgCore]
  rw [ProbOracleComp.simulateState_bind, StateT.run_bind, map_bind, ← hPack]
  simp only [bind_assoc, pure_bind]
  refine congrArg (Bind.bind _) (funext fun ⟨⟨outs, stE⟩, cc, dc, nc⟩ => ?_)
  simpa only [map_eq_pure_bind, bind_assoc, pure_bind, pack] using congrArg (Prod.fst <$> ·)
    (hExt (postCore pkStar stE.simState stE.signedAtStar stE.tagLog outs) cc dc nc)

/-- Single-shot lazy-to-eager equivalence for `def2SaltedForgerOfCore`. -/
lemma def2SaltedForgerOfCore_worldGame_eq_eager [DecidableEq Key] [Fintype Key]
    [DecidableEq ComDigest] [Fintype ComDigest] [Nonempty ComDigest] [DecidableEq Salt]
    [DecidableEq Context] [Fintype Context] [DecidableEq Target] [Fintype Target] [Nonempty Target]
    [Fintype Nullifier] [Nonempty Nullifier] [Finite Preimage]
    (B : RomDef2Budgets) (sim : VSim) (vithVerify : VVerify)
    (A : VAdv) (recordTagOnNone : Bool) (postCore : VPostCore) :
    ROMSignature.worldGame (UOV.HashAndSign.saltedScheme (M := ComDigest × Context) p.sys Salt)
        (def2SaltedForgerOfCore p maxCtr B sim vithVerify A recordTagOnNone postCore)
        UOV.HashAndSign.eufCmaAccept =
      (PMF.uniformOfFintype (Key → ComDigest)).bind fun com =>
        (PMF.uniformOfFintype (Key × Context × Fin maxCtr → Nullifier)).bind fun deriveFin =>
          (PMF.uniformOfFintype (Fin B.qHon × Context × Fin maxCtr → Nullifier)).bind fun nfHon =>
            ROMSignature.worldGame
              (UOV.HashAndSign.saltedScheme (M := ComDigest × Context) p.sys Salt)
              (def2SaltedForgerOfCoreEager p maxCtr B sim vithVerify A recordTagOnNone postCore
                com deriveFin nfHon)
              UOV.HashAndSign.eufCmaAccept := by
  have : Fintype (AuxROQuery Key Context maxCtr B.qHon) := Fintype.ofEquiv _ auxROEquiv.symm
  rw [(saltedWorldGame_eq_memoize_and_eager p.sys _).2]
  simp_rw [(saltedWorldGame_eq_memoize_and_eager p.sys _).2, def2SaltedForgerOfCore,
    def2SaltedForgerOfCoreEager, ← runWith_unit_tag_eq_interpret,
    saltedForgerToHashProg_runWith_sample_bind, PMF.map_bind, runWith_unit_tag_eq_interpret]
  let hE (tag : ComDigest × Salt × Context → Target) :=
    OracleComp.sumHandler ProbComp.unifOracle (spec₂ := fun _ : VTagQ => Target)
      fun ((c, ctx), salt) => PMF.pure (tag (c, salt, ctx))
  trans ((ProbComp.eval p.sys.keyGen).bind fun kp => (PMF.uniformOfFintype _).bind fun tag =>
      (ProbComp.eval (ProbComp.unifFin (B.qKeyGen - 1))).bind fun aStar =>
        (PMF.uniformOfFintype _).bind fun com => (PMF.uniformOfFintype _).bind fun deriveFin =>
          (PMF.uniformOfFintype _).bind fun nfHon => OracleComp.interpret (hE tag)
            (saltedForgerToHashProg p.sys kp.1 kp.2 (def2SaltedForgerOfCoreEagerAt p maxCtr B sim
              vithVerify A recordTagOnNone postCore com deriveFin nfHon aStar.val kp.1)))
  · refine PMF.bind_congr_on_support _ _ _ fun kp _ => PMF.bind_congr_on_support _ _ _ fun tag _ =>
      PMF.bind_congr_on_support _ _ _ fun aStar _ => ?_
    let core := forgerProgCore p maxCtr B sim vithVerify A recordTagOnNone postCore aStar.val kp.1
    let checkOut : ((ComDigest × Context) × (Salt × Option Preimage)) ×
        List (ComDigest × Context) → Bool := fun ((mStar, (rStar, sigStar)), sg) =>
      p.sys.check kp.1 (tag (mStar.1, rStar, mStar.2)) sigStar && !sg.contains mStar
    have hToCheck : ∀ prog, OracleComp.interpret (hE tag) (saltedForgerToHashProg p.sys kp.1 kp.2
        prog) = (OracleComp.interpret (hE tag) ((ProbOracleComp.simulateState
        (saltedSignHashStep p.sys kp.2) prog).run [])).map checkOut := fun prog => by
      rw [saltedForgerToHashProg, OracleComp.interpret_bind, PMF.monad_bind_eq_bind, PMF.map]
      exact PMF.bind_congr_on_support _ _ _ fun ⟨⟨_, _, _⟩, _⟩ _ => by
        simp [hE, checkOut, ProbOracleComp.query, OracleComp.interpret_query, OracleComp.sumHandler]
    rw [hToCheck, ← forgerProgCore_lazy p maxCtr B sim vithVerify A recordTagOnNone postCore
        aStar.val kp.1, ProbOracleComp.simulateState_map, StateT.run_map, OracleComp.interpret_map,
      PMF.monad_map_eq_map, PMF.map_comp]
    change (OracleComp.interpret (hE tag)
      ((ProbOracleComp.simulateState (saltedSignHashStep p.sys kp.2)
        ((ProbOracleComp.simulateState (auxForgerToLazy (Preimage := Preimage)) core).run
          ([], [], []))).run [])).map (checkOut ∘ fun ((r, _), sg) => (r, sg)) = _
    rw [← PMF.map_comp, ← auxForger_lazy_eq p.sys kp.2 tag core,
      ← RandomOracle.uniform_interpret_prob_eq_lazy, PMF.monad_bind_eq_bind, PMF.map_bind]
    relabel_uniform auxTableEquiv.symm with t
    rcases t with ⟨com, deriveFin, nfHon⟩
    rw [auxForger_eager_eq p.sys kp.2 tag core com deriveFin nfHon,
      forgerProgCore_eager p maxCtr B sim vithVerify A recordTagOnNone postCore aStar.val kp.1
        com deriveFin nfHon, hToCheck]
  · pmf_swap with com deriveFin nfHon kp tag aStar
    rfl

/-! ### Exact Query-Budget Bounds (Factored via `forgerProgCore_lazy`) -/

private lemma forgerStepCore_costBound (qHon : ℕ) (sim : VSim) (vithVerify : VVerify)
    (pkStar : PK) (aStar : ℕ) (recordTagOnNone : Bool) (c : (ComDigest × Context) ⊕ VTagQ → ℕ)
    (bS bH : ℕ) (hcS : ∀ m, c (.inl m) ≤ bS) (hcH : ∀ hq, c (.inr hq) ≤ bH) (q : VRomQ)
    (st : VEagerSt) :
    IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) c))
      ((forgerStepCore p maxCtr qHon sim vithVerify pkStar aStar recordTagOnNone q).run st)
      (bH * romDef2TagCost q + (bS + bH) * romDef2IssueCost q) := by
  let cAux := Sum.elim (fun _ : AuxROQuery Key Context maxCtr qHon => 0) c
  have hqB := ProbOracleComp.isCostBounded_query (spec := VAuxSpec maxCtr qHon) cAux
  have hTail : ∀ P ctxIss ctxRed chal Bd nf, IsCostBounded (Sum.elim (fun _ => 0) cAux)
      (forgerRedeemTail (R := VAuxSpec maxCtr qHon) sim vithVerify P ctxIss ctxRed chal Bd st nf)
      0 := fun _ _ _ _ _ _ =>
    ProbOracleComp.isCostBounded_sample_bind fun ⟨pf?, _⟩ => by
      cases pf? <;> first
        | exact .pure _ 0 | exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
  rcases q with hq | eq | dq
  · exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
  · cases eq <;> dsimp only [forgerStepCore, def2SaltedForgerStepWith, StateT.run, romDef2TagCost,
      romDef2IssueCost]
    · exact (hqB (.inl _)).bind_pure
    · simpa only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] using
        ((hqB (.inr (.inr _))).mono (hcH _)).bind_pure
    · split_ifs <;> first | exact (hqB (.inl _)).bind_pure | exact .pure _ 0
  · rcases dq with _ | ⟨i, ctx, c'⟩ | ⟨i, _⟩ | ⟨h, _, _, _, _, _⟩
    all_goals
      dsimp only [forgerStepCore, def2SaltedForgerStepWith, StateT.run, romDef2IssueCost,
        romDef2TagCost]
    · split_ifs <;> first
        | exact .pure _ 0 | exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
    · rw [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
      cases st.anchors[i]? with
      | none => exact .pure _ _
      | some a =>
        rcases a with ⟨_, _ | _⟩
        · refine ((hqB (.inr (.inl (c', ctx)))).mono (hcS _)).bind fun ⟨salt, s?⟩ => ?_
          cases s? <;> split_ifs <;> first
            | exact ((hqB (.inr (.inr ((c', ctx), salt)))).mono (hcH _)).bind_pure
            | exact .pure _ _
        · exact ProbOracleComp.isCostBounded_sample_bind fun salt =>
            (((hqB (.inr (.inr ((c', ctx), salt)))).mono (hcH _)).bind_zero_right fun _ =>
              ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono
                (Nat.le_add_left _ _)
    · cases st.anchors[i]? <;> exact .pure _ 0
    · cases st.honMeta[h]? with
      | none => exact .pure _ 0
      | some _ =>
        dsimp only
        split_ifs <;> first
          | exact (hqB (.inl _)).bind_zero_left fun _ => hTail .. | exact hTail .. | exact .pure _ 0

section CallBounds

variable [DecidableEq Key] [Fintype ComDigest] [Nonempty ComDigest]
  [DecidableEq Context] [Fintype Nullifier] [Nonempty Nullifier]
  (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
    SimState)
  (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
    OracleComp (fun _ : HQ => HOut) Bool)

private lemma def2SaltedForgerOfCore_callBounded (B : RomDef2Budgets) (A : VAdv)
    (hB : RomDef2AdversaryBounded A B) (recordTagOnNone : Bool) (postCore : VPostCore)
    {qPost : ℕ}
    (hPost : ∀ pk simSt signed tagLog outs, outs.length ≤ B.kMax →
      IsCostBounded (Sum.elim (fun _ => 0) extTagCost)
        (postCore pk simSt signed tagLog outs) qPost) :
    UOV.HashAndSign.ProbForgerCallBounded
      (def2SaltedForgerOfCore p maxCtr B sim vithVerify A recordTagOnNone postCore)
      B.qIssue (B.qTag + B.qIssue + qPost) := by
  have hOfCost : ∀ (c : (ComDigest × Context) ⊕ VTagQ → ℕ)
      (ec : ExtQuery Key ComDigest Salt Context → ℕ) (bS bH nA nP : ℕ),
      (∀ m, c (.inl m) ≤ bS) → (∀ hq, c (.inr hq) ≤ bH) →
      (∀ cm salt ctx, c (.inr ((cm, ctx), salt)) ≤ ec (.tag cm salt ctx)) →
      IsCostBounded (Sum.elim (fun _ => 0) fun q =>
        bH * romDef2TagCost q + (bS + bH) * romDef2IssueCost q) A nA →
      (∀ pk simSt signed tagLog outs, outs.length ≤ B.kMax →
        IsCostBounded (Sum.elim (fun _ => 0) ec) (postCore pk simSt signed tagLog outs) nP) →
      ∀ pkStar, IsCostBounded (Sum.elim (fun _ => 0) c)
        (def2SaltedForgerOfCore p maxCtr B sim vithVerify A recordTagOnNone postCore pkStar)
        (nA + nP) := fun c ec bS bH _ _ hcS hcH hTagLe hA hP pkStar => by
    refine ProbOracleComp.isCostBounded_sample_bind fun aStar => ?_
    rw [← forgerProgCore_lazy p maxCtr B sim vithVerify A recordTagOnNone postCore aStar.val pkStar,
      isCostBounded_map_iff Prod.fst]
    let step := forgerStepCore p maxCtr B.qHon sim vithVerify pkStar aStar.val recordTagOnNone
    refine ProbOracleComp.IsCostBounded.run_interpret (fun q ⟨_, _, _⟩ => by
      rcases q with aq | fq
      · cases aq <;> exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
      · exact (ProbOracleComp.isCostBounded_query (spec := VForgerSpec) c fq).bind_pure)
      (isCostBounded_bind_of_outputSatisfies
        (ProbOracleComp.IsCostBounded.run_interpret (fun q st => forgerStepCore_costBound p maxCtr
          B.qHon sim vithVerify pkStar aStar.val recordTagOnNone c bS bH hcS hcH q st)
          hA ⟨sim.init, [], [], [], []⟩)
        (outputSatisfies_simulateState step hB.outBound ⟨sim.init, [], [], [], []⟩)
        fun ⟨outs, st⟩ hlen =>
          isCostBounded_simulate (fun q => by
            have hqA := ProbOracleComp.isCostBounded_query (spec := VAuxSpec maxCtr B.qHon)
              (Sum.elim (fun _ => 0) c)
            cases q with
            | com _ => exact (hqA (.inl _)).mono (Nat.zero_le _)
            | tag cm salt ctx => exact (hqA (.inr _)).mono (hTagLe cm salt ctx)
            | derive _ _ _ =>
              dsimp only
              split_ifs <;> first
                | exact (hqA (.inl _)).mono (Nat.zero_le _) | exact .pure _ _)
            (hP pkStar st.simState st.signedAtStar st.tagLog outs hlen))
      ([], [], [])
  exact fun pkStar => ⟨by
      simpa only [Nat.add_zero] using hOfCost ROMSignature.signingCost (fun _ => 0) 1 0 B.qIssue 0
        (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
        (by simpa [Nat.zero_mul, Nat.zero_add, Nat.one_mul] using hB.issueBound)
        (fun _ _ _ _ _ _ => IsCostBounded.of_forall_cost_eq_zero (fun | .inl _ | .inr _ => rfl) _)
        pkStar,
    hOfCost ROMSignature.hashCost extTagCost 0 1 (B.qTag + B.qIssue) qPost
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
      (by simpa [Nat.zero_add, Nat.one_mul] using
        (isCostBounded_add_scale (k := 1) hB.tagBound hB.issueBound))
      hPost pkStar⟩

/-- Exact call budget of `def2SaltedForger`. -/
theorem def2SaltedForger_callBounded [DecidableEq ComDigest] [Inhabited ComDigest]
    [Inhabited Salt] [Inhabited Context] [DecidableEq Target] (B : RomDef2Budgets)
    (Ext : VExt) (A : VAdv) (hB : RomDef2AdversaryBounded A B) :
    UOV.HashAndSign.ProbForgerCallBounded
      (def2SaltedForger p maxCtr B sim vithVerify Ext A)
      B.qIssue (B.qTag + B.qIssue + B.kMax * Ext.qTagPerCall + B.kMax) := by
  have hPost : ∀ pk simSt signed outs, IsCostBounded (Sum.elim (fun _ => 0) extTagCost)
      (extractAndFindForgeryCore p Ext pk simSt signed outs)
      (outs.length * (Ext.qTagPerCall + 1)) := fun pk simSt signed outs => by
    induction outs with
    | nil => simpa [extractAndFindForgeryCore] using IsCostBounded.pure _ 0
    | cons t rest ih =>
      dsimp only [extractAndFindForgeryCore]
      refine ((Ext.tagBounded simSt _ t.proof.2).bind (m := 1 + rest.length * (Ext.qTagPerCall + 1))
        fun w? => ?_).mono (by simp [Nat.add_mul, Nat.add_assoc, Nat.add_comm])
      cases w? with
      | none => exact ih.mono (Nat.le_add_left _ _)
      | some w =>
        exact (ProbOracleComp.isCostBounded_query (spec := VExtSpec) extTagCost
          (.tag w.com w.salt t.ctxIss)).bind fun _ => by
            split_ifs <;> first | exact .pure _ _ | exact ih
  simpa only [def2SaltedForger, Nat.add_assoc] using
    def2SaltedForgerOfCore_callBounded p maxCtr sim vithVerify B A hB false
      (fun pkStar simSt signed _ outs => extractAndFindForgeryCore p Ext pkStar simSt signed outs)
      (qPost := B.kMax * Ext.qTagPerCall + B.kMax)
      (fun pk simSt signed _ outs hlen => (hPost pk simSt signed outs).mono
        (by simpa [Nat.mul_add] using Nat.mul_le_mul_right (Ext.qTagPerCall + 1) hlen))

/-- Exact call budget of `def2SaltedForgerSharp`. -/
theorem def2SaltedForgerSharp_callBounded [DecidableEq ComDigest] [Inhabited ComDigest]
    [DecidableEq Salt] [Inhabited Salt] [Inhabited Context] [DecidableEq Target]
    (B : RomDef2Budgets) (CExt : VCExt) (A : VAdv) (hB : RomDef2AdversaryBounded A B) :
    UOV.HashAndSign.ProbForgerCallBounded
      (def2SaltedForgerSharp p maxCtr B sim vithVerify CExt A)
      B.qIssue (B.qTag + B.qIssue) := by
  simpa only [def2SaltedForgerSharp, add_zero] using
    def2SaltedForgerOfCore_callBounded p maxCtr sim vithVerify B A hB true
      (extractAndFindForgerySharpCore p CExt) (qPost := 0) fun pk simSt signed tagLog outs hlen =>
        by
          induction outs with
          | nil => exact .pure _ 0
          | cons t rest ih =>
            dsimp only [extractAndFindForgerySharpCore]
            refine (CExt.tagFree simSt _ t.proof.2).bind_zero_left fun ws => ?_
            cases List.find? _ ws <;> first | exact ih (Nat.le_of_succ_le hlen) | exact .pure _ 0

end CallBounds
end ForgerCore
end LazyToEager

/-! ### Phase-A Support Invariant & Write-Only Log Stripping -/

section PhaseASupport

/-- Fuse `evalForgerTag` with an inner `ProbOracleComp.simulateState` into a single `runWith`. -/
lemma evalForgerTag_simulateState [Fintype Salt] [Nonempty Salt] {Q S σ α : Type}
    {R : Q → Type} (sys : VSys) (hTag : ((ComDigest × Context) × Salt) → StateT S PMF Target)
    (sk : SK) (step : (q : Q) → StateT σ (ProbOracleComp VForgerSpec) (R q))
    (prog : ProbOracleComp R α) (st₀ : σ) (sg₀ : List (ComDigest × Context)) (s₀ : S) :
    evalForgerTag sys hTag sk ((ProbOracleComp.simulateState step prog).run st₀) sg₀ s₀ =
      (ProbOracleComp.runWith
        (fun q ((st, sg), s) =>
          (evalForgerTag sys hTag sk ((step q).run st) sg s).map
            fun (((r, st'), sg'), s') => (r, ((st', sg'), s')))
        prog ((st₀, sg₀), s₀)).map fun (a, ((st', sg'), s')) => (((a, st'), sg'), s') := by
  let re : (α × (σ × List (ComDigest × Context))) × S →
      (((α × σ) × List (ComDigest × Context)) × S) := fun x => (((x.1.1, x.1.2.1), x.1.2.2), x.2)
  have h1 := congrArg (fun p => (ProbOracleComp.runWith hTag p s₀).map re)
    (ProbOracleComp.map_simulateState_simulateState step (saltedSignHashStep sys sk) prog st₀ sg₀)
  rw [ProbOracleComp.runWith_map, PMF.map_comp,
    show (re ∘ Prod.map (fun ((a, t₁), t₂) => (a, (t₁, t₂))) id) = id from
      funext fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl, PMF.map_id] at h1
  rw [evalForgerTag, h1, ProbOracleComp.runWith_simulateState, PMF.map_comp]
  simp only [ProbOracleComp.fuseStateHandler, StateT.run, runWith_norm, PMF.map_comp,
    Function.comp_def, evalForgerTag, re]

/-- Erase the write-only `signedAtStar` and `tagLog` fields of `VEagerSt`. -/
@[expose] def stripForgerSt (st : VEagerSt) : VEagerSt :=
  ⟨st.simState, st.anchors, st.honMeta, [], []⟩

/-- Phase-A `def2SaltedForgerStepEager` never reads `signedAtStar` or `tagLog`. -/
lemma def2SaltedForgerStepEager_strip [DecidableEq PK] [Fintype Salt] [Nonempty Salt]
    [Inhabited Nullifier] (p : VParams) (maxCtr qHon : ℕ) (sim : VSim) (vithVerify : VVerify)
    (com : Key → ComDigest) (deriveFin : Key × Context × Fin maxCtr → Nullifier)
    (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier)
    (pkStar : PK) (a : ℕ) (recordTagOnNone : Bool) (q : VRomQ) (st : VEagerSt) :
    (fun (r, st') => (r, stripForgerSt st')) <$>
      (def2SaltedForgerStepEager p maxCtr qHon sim vithVerify com deriveFin nfHon pkStar a
        recordTagOnNone q).run st =
    (fun (r, st') => (r, stripForgerSt st')) <$>
      (def2SaltedForgerStepEager p maxCtr qHon sim vithVerify com deriveFin nfHon pkStar a
        recordTagOnNone q).run (stripForgerSt st) := by
  rcases q with hq | eq | dq
  · simp [def2SaltedForgerStepEager, def2SaltedForgerStepWith, StateT.run, stripForgerSt]
  · cases eq with
    | com _ | tag _ _ _ =>
      simp [def2SaltedForgerStepEager, def2SaltedForgerStepWith, StateT.run, stripForgerSt]
    | derive _ _ _ =>
      dsimp only [def2SaltedForgerStepEager, def2SaltedForgerStepWith, StateT.run, stripForgerSt]
      split_ifs <;> simp
  · rcases dq with _ | ⟨i, ctx, c⟩ | ⟨i, _⟩ | ⟨h, P, ctxRed, chal, Bd, ctr⟩
    all_goals
      dsimp only [def2SaltedForgerStepEager, def2SaltedForgerStepWith, StateT.run, stripForgerSt]
    · split_ifs <;> simp
    · cases st.anchors[i]? with
      | none => rfl
      | some anc =>
        rcases anc with ⟨_, _ | _⟩
        · simp only [map_bind]
          refine congrArg (Bind.bind _) (funext fun ⟨_, s?⟩ => ?_)
          cases s? <;> split_ifs <;> simp
        · simp only [map_bind]
          exact congrArg (Bind.bind _) (funext fun _ =>
            congrArg (Bind.bind _) (funext fun _ => by simp))
    · cases st.anchors[i]? <;> rfl
    · cases st.honMeta[h]? with
      | none => rfl
      | some hm =>
        rcases hm with ⟨_, ctxIss⟩
        dsimp only
        have hRedTail : ∀ nf, (fun (r, st') => (r, stripForgerSt st')) <$>
            forgerRedeemTail (R := VForgerSpec) sim vithVerify P ctxIss ctxRed chal Bd st nf =
            (fun (r, st') => (r, stripForgerSt st')) <$>
            forgerRedeemTail (R := VForgerSpec) sim vithVerify P ctxIss ctxRed chal Bd
              (stripForgerSt st) nf := fun _ => by
          simp only [forgerRedeemTail, stripForgerSt, map_eq_pure_bind, bind_assoc]
          exact congrArg (Bind.bind _) (funext fun ⟨pf?, _⟩ => by cases pf? <;> simp)
        split_ifs <;> first
          | exact (map_bind ..).trans (congrArg (Bind.bind _) (funext hRedTail)) | rfl

private lemma anchors_append_inv (anchors : List (PK × Option SK)) (a : ℕ) (pkStar : PK)
    (h1 : a < anchors.length → anchors[a]? = some (pkStar, none))
    (h2 : ∀ (i : ℕ) (pkI : PK), anchors[i]? = some (pkI, none) → pkI = pkStar)
    (e : PK × Option SK) (he : e.2 = none → e.1 = pkStar)
    (ha : anchors.length = a → e = (pkStar, none)) :
    (a < (anchors ++ [e]).length → (anchors ++ [e])[a]? = some (pkStar, none)) ∧
      (∀ (i : ℕ) (pkI : PK), (anchors ++ [e])[i]? = some (pkI, none) → pkI = pkStar) := by
  refine ⟨fun hlt => ?_, fun i pkI hi => ?_⟩
  · by_cases hlt' : a < anchors.length
    · simpa [List.getElem?_append_left hlt'] using h1 hlt'
    · have heq : anchors.length = a := by
        simp only [List.length_append, List.length_singleton] at hlt
        omega
      simp [heq, ha heq]
  · by_cases hlt : i < anchors.length
    · exact h2 i pkI (by rwa [List.getElem?_append_left hlt] at hi)
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
      cases hsub : i - anchors.length with
      | zero =>
        simp only [hsub, List.getElem?_cons_zero, Option.some.injEq] at hi
        exact (congrArg Prod.fst hi).symm.trans (he (congrArg Prod.snd hi))
      | succ _ => simp [hsub] at hi

/-- Phase-A invariant relating anchor slots, `signedAtStar`, and `tagLog` to tag-handler state. -/
private abbrev ForgerInv {S : Type} (pkStar : PK) (a : ℕ)
    (InvTag : List (VTagQ × Target) → S → Prop)
    (st : VEagerSt) (sg : List (ComDigest × Context)) (s : S) : Prop :=
  (a < st.anchors.length → st.anchors[a]? = some (pkStar, none)) ∧
  (∀ (i : ℕ) (pkI : PK), st.anchors[i]? = some (pkI, none) → pkI = pkStar) ∧
  st.signedAtStar = sg ∧ InvTag st.tagLog s

/-- Preservation condition for `InvTag` across a challenge-key `issue` signing step. -/
private abbrev SignPush {S : Type} (sys : VSys) (hTag : VTagQ → StateT S PMF Target) (pkStar : PK)
    (skStar : SK) (recordTagOnNone : Bool) (InvTag : List (VTagQ × Target) → S → Prop) : Prop :=
  ∀ q log s t s₁ s?, InvTag log s → (t, s₁) ∈ (hTag q s).support →
    s? ∈ (ProbComp.eval (sys.invert skStar t)).support →
    match s? with
    | some pre => InvTag ((q, sys.eval pkStar pre) :: log) s₁
    | none =>
      if recordTagOnNone then ∀ t' s₂, (t', s₂) ∈ (hTag q s₁).support → InvTag ((q, t') :: log) s₂
      else InvTag log s₁

section PhaseAInv

variable [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [Inhabited Nullifier] {S : Type}
  (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ HOut) (maxCtr qHon : ℕ)
  (sim : ProbPrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ HOut
    SimState)
  (vithVerify : RedeemInstance PK Context Challenge Nullifier → Proof →
    OracleComp (fun _ : HQ => HOut) Bool)
  (com : Key → ComDigest) (deriveFin : Key × Context × Fin maxCtr → Nullifier)
  (nfHon : Fin qHon × Context × Fin maxCtr → Nullifier)
  (hTag : ((ComDigest × Context) × Salt) → StateT S PMF Target)
  (pkStar : PK) (skStar : SK) (a : ℕ) (recordTagOnNone : Bool)
  (InvTag : List (((ComDigest × Context) × Salt) × Target) → S → Prop)

private lemma forgerPhaseA_issue_inv
    (hTagPush : ∀ q log s t s', InvTag log s → (t, s') ∈ (hTag q s).support →
      InvTag ((q, t) :: log) s')
    (hSignPush : SignPush p.sys hTag pkStar skStar recordTagOnNone InvTag)
    {st : VEagerSt} {sg : List (ComDigest × Context)} {s : S}
    (hI : ForgerInv pkStar a InvTag st sg s)
    {i : ℕ} {ctx : Context} {c0 : ComDigest} {r st' sg' s'}
    (hstep : (((r, st'), sg'), s') ∈ (evalForgerTag p.sys hTag skStar
      ((def2SaltedForgerStepEager p maxCtr qHon sim vithVerify com deriveFin nfHon pkStar a
        recordTagOnNone (.inr (.inr (.issue i ctx c0)))).run st) sg s).support) :
    ForgerInv pkStar a InvTag st' sg' s' := by
  dsimp only [def2SaltedForgerStepEager, def2SaltedForgerStepWith, StateT.run] at hstep
  cases ha0 : st.anchors[i]? with
  | none =>
    supp_cases hstep [ha0, evalForgerTag_pure] with ⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩
    exact hI
  | some anc =>
    rcases anc with ⟨pkI, _ | _⟩
    · have hpk : pkI = pkStar := hI.2.1 i pkI ha0
      simp only [ha0, evalForgerTag_bind, evalForgerTag_sign, pmf_norm, Function.comp_def] at hstep
      supp_cases hstep with ⟨salt, ⟨t, s₁⟩, ht, s?, hs?, htail⟩
      have hSP := hSignPush ((c0, ctx), salt) st.tagLog s t s₁ s? hI.2.2.2 ht hs?
      cases s? with
      | some pre =>
        supp_cases htail [pure_bind, evalForgerTag_pure] with ⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩
        exact ⟨hI.1, hI.2.1, congrArg ((c0, ctx) :: ·) hI.2.2.1, hpk ▸ hSP⟩
      | none =>
        split_ifs at htail with hrec
        · supp_cases htail [evalForgerTag_bind, evalForgerTag_hash, evalForgerTag_pure,
            PMF.bind_map, Function.comp_def] with ⟨⟨t', _⟩, ht', ⟨⟨_, rfl⟩, rfl⟩, rfl⟩
          simp only [hrec, ↓reduceIte] at hSP
          exact ⟨hI.1, hI.2.1, congrArg ((c0, ctx) :: ·) hI.2.2.1, hSP t' _ ht'⟩
        · supp_cases htail [pure_bind, evalForgerTag_pure] with ⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩
          exact ⟨hI.1, hI.2.1, congrArg ((c0, ctx) :: ·) hI.2.2.1,
            by simpa only [hrec, Bool.false_eq_true, ↓reduceIte] using hSP⟩
    · supp_cases hstep [ha0, evalForgerTag_bind, evalForgerTag_sample, evalForgerTag_hash,
        evalForgerTag_pure, PMF.bind_map, Function.comp_def] with
          ⟨salt, ⟨t, _⟩, ht, _, _, ⟨⟨_, rfl⟩, rfl⟩, rfl⟩
      exact ⟨hI.1, hI.2.1, hI.2.2.1, hTagPush _ st.tagLog s t _ hI.2.2.2 ht⟩

omit [Inhabited Nullifier] in
private lemma forgerRedeemTail_inv {P : List PK} {ctxIss ctxRed : Context} {chal : Challenge}
    {Bd : ℕ} {st : VEagerSt} {nf : Nullifier} {sg : List (ComDigest × Context)} {s : S}
    {r st' sg' s'} (hI : ForgerInv pkStar a InvTag st sg s)
    (hstep : (((r, st'), sg'), s') ∈ (evalForgerTag p.sys hTag skStar
      (forgerRedeemTail (R := VForgerSpec) sim vithVerify P ctxIss ctxRed chal Bd st nf)
      sg s).support) :
    ForgerInv pkStar a InvTag st' sg' s' := by
  simp only [forgerRedeemTail, evalForgerTag_bind, evalForgerTag_sample, PMF.bind_map,
    Function.comp_def] at hstep
  supp_cases hstep with ⟨⟨pf?, _⟩, _, htail⟩
  cases pf? <;>
    (supp_cases htail [evalForgerTag_bind, evalForgerTag_sample, evalForgerTag_pure,
      PMF.bind_map, Function.comp_def]
     exact hI)

/-- Unified Phase-A support invariant for `def2SaltedForgerStepEager`. -/
lemma forgerPhaseA_inv (s₀ : S) (hInit : InvTag [] s₀)
    (hTagPush : ∀ q log s t s', InvTag log s → (t, s') ∈ (hTag q s).support →
      InvTag ((q, t) :: log) s')
    (hSignPush : ∀ q log s t s₁ s?, InvTag log s → (t, s₁) ∈ (hTag q s).support →
      s? ∈ (ProbComp.eval (p.sys.invert skStar t)).support →
      match s? with
      | some pre => InvTag ((q, p.sys.eval pkStar pre) :: log) s₁
      | none =>
        if recordTagOnNone then ∀ t' s₂, (t', s₂) ∈ (hTag q s₁).support → InvTag ((q, t') :: log) s₂
        else InvTag log s₁)
    (A : VAdv) {outs stS signed s'}
    (hmem : (((outs, stS), signed), s') ∈ (evalForgerTag p.sys hTag skStar
      ((ProbOracleComp.simulateState
        (def2SaltedForgerStepEager p maxCtr qHon sim vithVerify com deriveFin nfHon pkStar a
          recordTagOnNone) A).run ⟨sim.init, [], [], [], []⟩) [] s₀).support) :
    (a < stS.anchors.length → stS.anchors[a]? = some (pkStar, none)) ∧
    (∀ (i : ℕ) (pkI : PK), stS.anchors[i]? = some (pkI, none) → pkI = pkStar) ∧
    stS.signedAtStar = signed ∧ InvTag stS.tagLog s' := by
  rw [evalForgerTag_simulateState] at hmem
  supp_cases hmem with ⟨⟨outs', ⟨st', sg'⟩, s''⟩, hrun, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  refine ProbOracleComp.runWith_invariant _ (fun x => ForgerInv pkStar a InvTag x.1.1 x.1.2 x.2)
    (fun q ⟨⟨st, sg⟩, s⟩ hI _ _ hm => ?_) A ((⟨sim.init, [], [], [], []⟩, []), s₀)
    ⟨fun ha => by simp at ha, fun _ _ h => by simp at h, rfl, hInit⟩ outs' ((st', sg'), s'') hrun
  supp_cases hm with ⟨⟨⟨⟨r, st'⟩, sg'⟩, s'⟩, hstep, rfl, ⟨rfl, rfl⟩, rfl⟩
  rcases q with hq | eq | dq
  · supp_cases hstep [def2SaltedForgerStepEager, def2SaltedForgerStepWith, StateT.run,
      evalForgerTag_bind, evalForgerTag_sample, evalForgerTag_pure, PMF.bind_map,
      Function.comp_def] with ⟨⟨_, _⟩, _, ⟨⟨_, rfl⟩, rfl⟩, rfl⟩
    exact hI
  · dsimp only [def2SaltedForgerStepEager, def2SaltedForgerStepWith, StateT.run] at hstep
    cases eq with
    | com _ =>
      supp_cases hstep [pure_bind, evalForgerTag_pure]
      exact hI
    | derive _ _ _ =>
      dsimp only at hstep
      split_ifs at hstep <;> (
        supp_cases hstep [pure_bind, evalForgerTag_pure]
        exact hI)
    | tag _ _ _ =>
      supp_cases hstep [evalForgerTag_bind, evalForgerTag_hash, evalForgerTag_pure, PMF.bind_map,
        Function.comp_def] with ⟨⟨t, _⟩, ht, ⟨⟨_, rfl⟩, rfl⟩, rfl⟩
      exact ⟨hI.1, hI.2.1, hI.2.2.1, hTagPush _ st.tagLog s t _ hI.2.2.2 ht⟩
  · cases dq with
    | issue _ _ _ =>
      exact forgerPhaseA_issue_inv p maxCtr qHon sim vithVerify com deriveFin nfHon hTag pkStar
        skStar a recordTagOnNone InvTag hTagPush hSignPush hI hstep
    | keyGen =>
      dsimp only [def2SaltedForgerStepEager, def2SaltedForgerStepWith, StateT.run] at hstep
      split_ifs at hstep with hlen
      · supp_cases hstep [evalForgerTag_pure] with ⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩
        have hA := anchors_append_inv st.anchors a pkStar hI.1 hI.2.1 (pkStar, none)
          (fun _ => rfl) (fun _ => rfl)
        exact ⟨hA.1, hA.2, hI.2.2.1, hI.2.2.2⟩
      · supp_cases hstep [evalForgerTag_bind, evalForgerTag_sample, evalForgerTag_pure,
          PMF.bind_map, Function.comp_def] with ⟨kp, _, ⟨⟨_, rfl⟩, rfl⟩, rfl⟩
        have hA := anchors_append_inv st.anchors a pkStar hI.1 hI.2.1 (kp.1, some kp.2)
          (fun h => by cases h) (fun h => absurd h hlen)
        exact ⟨hA.1, hA.2, hI.2.2.1, hI.2.2.2⟩
    | honestIssue i _ =>
      cases ha0 : st.anchors[i]? <;> (
        supp_cases hstep [def2SaltedForgerStepEager, def2SaltedForgerStepWith, StateT.run, ha0,
          evalForgerTag_pure]
        exact hI)
    | honestRedeem h P ctxRed chal Bd ctr =>
      dsimp only [def2SaltedForgerStepEager, def2SaltedForgerStepWith, StateT.run] at hstep
      cases hm0 : st.honMeta[h]? with
      | none =>
        supp_cases hstep [hm0, evalForgerTag_pure]
        exact hI
      | some hm1 =>
        by_cases hcond : (validPolicyList p.validPK p.maxAnchorsCap P && decide (hm1.1 ∈ P) &&
            voleValidBound p.maxShowsCap Bd && decide (ctr < Bd)) = true
        · simp only [hm0, hcond, ↓reduceIte] at hstep
          split_ifs at hstep <;>
            exact forgerRedeemTail_inv p sim vithVerify hTag pkStar skStar a InvTag hI
              (by simpa only [pure_bind] using hstep)
        · supp_cases hstep [hm0, hcond, Bool.false_eq_true, ↓reduceIte, evalForgerTag_pure]
          exact hI

end PhaseAInv
end PhaseASupport

end Cslib.Crypto.AnonymousToken.VoleIHAT.Internal
