/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBinding
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.LazyDraw
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Public Per-Hop Couplings for Key-Averaged ACT Challenge Binding

Exposes the exact per-hop `PMF` law equalities and simulated-execution decomposition for
`Cslib.Crypto.AnonymousToken.MintPresent.commitProveACT` so word-level reductions over arbitrary
(possibly randomized) `WordOpeningCommitment.keyGen` distributions can perform the ZK and hiding
hops after averaging over `ck ← cfg.com.keyGen n` (preserving exact `Game.advantage` without a
per-key triangle/Jensen loss).

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.eval_actChalBindExperiment_eq_zk_false`: exact `PMF`
  equality `ACT.chalBindExperiment = secretOpeningZKExperiment ... (actChalBindZKDist ...) false`.
* `Cslib.Crypto.AnonymousToken.MintPresent.eval_actChalBindZK_true_eq_hide_false`: exact `PMF`
  equality `secretOpeningZKExperiment ... true = multiCommitExperiment ... false`.
* `Cslib.Crypto.AnonymousToken.MintPresent.eval_actChalBindHide_true_eq_simExt_sim`: exact `PMF`
  equality `multiCommitExperiment ... true = G₂'` (lazy-nullifier simulated execution).
* `Cslib.Crypto.AnonymousToken.MintPresent.succProb_actChalBindSimExt_sim_le`: concrete Sim-Ext
  and `Q`-slot one-way `deriveNf` inversion bound on `G₂'`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.ProbOracleComp (simulateState)
open scoped ENNReal NNReal

section ChalBindHopsBridge

variable {C : ActCarriers}

private lemma stateT_run_lift_bind {σ α β : Type} (p : ProbComp α)
    (f : α → StateT σ ProbComp β) (s : σ) :
    ((StateT.lift p >>= f).run s) = p >>= fun a => (f a).run s := by
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]

private lemma stateT_run_get_bind {σ β : Type} (f : σ → StateT σ ProbComp β) (s : σ) :
    ((get >>= f).run s) = (f s).run s := by
  simp only [StateT.run_bind, StateT.run_get, pure_bind]

private lemma stateT_run_set_bind {σ β : Type} (s' : σ) (f : Unit → StateT σ ProbComp β) (s : σ) :
    ((set s' >>= f).run s) = (f ()).run s' := by
  simp only [StateT.run_bind, StateT.run_set, pure_bind]

private lemma stateT_pure_apply {σ α : Type} (a : α) (s : σ) :
    (pure a : StateT σ ProbComp α) s = pure (a, s) := rfl

private lemma stateT_bind_apply {σ α β : Type} (x : StateT σ ProbComp α)
    (f : α → StateT σ ProbComp β) (s : σ) :
    (x >>= f) s = x s >>= fun p => f p.1 p.2 := rfl

private lemma stateT_lift_apply {σ α : Type} (p : ProbComp α) (s : σ) :
    (StateT.lift p : StateT σ ProbComp α) s = p >>= fun a => pure (a, s) := rfl

private lemma runState_freePure {Query σ α : Type} {spec : Query → Type}
    (a : α) (O : (q : Query) → StateT σ ProbComp (spec q)) :
    ProbOracleComp.runState (PFunctor.FreeM.pure a : ProbOracleComp spec α) O = pure a := rfl

private lemma runState_freeBind {Query σ α β : Type} {spec : Query → Type}
    (p : ProbOracleComp spec α) (k : α → ProbOracleComp spec β)
    (O : (q : Query) → StateT σ ProbComp (spec q)) :
    ProbOracleComp.runState (PFunctor.FreeM.bind p k : ProbOracleComp spec β) O =
      ProbOracleComp.runState p O >>= fun a => ProbOracleComp.runState (k a) O :=
  ProbOracleComp.runState_bind p k O

private lemma eval_freePure {α : Type} (a : α) :
    ProbComp.eval (PFunctor.FreeM.pure a) = PMF.pure a := rfl

private lemma list_set_eq_self {α : Type} :
    ∀ (xs : List α) (i : ℕ) (a : α), xs[i]? = some a → xs.set i a = xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases Option.some.inj h; rfl
  | _ :: xs, i + 1, a, h => by simp only [List.set_cons_succ, list_set_eq_self xs i a h]

private lemma lt_length_of_getElem?_eq_some {α : Type*} {l : List α} {i : ℕ} {a : α}
    (h : l[i]? = some a) : i < l.length := by
  by_contra hge
  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
  cases h

/-! ### 1. ZK hop (`ACT.chalBindExperiment = ZK(false)` and `ZK(true) = Hide(false)`) -/

private structure ActZKInv (cfg : ActConfig C) (pk : C.PK) (st : ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) : Prop where
  tokens_ok : ∀ ht, some ht ∈ st.tokens →
    ∃ r, zk[ht.cid]? = some (⟨ht.nfSec, ht.ctxIss, ht.t⟩, r) ∧
      ht.t ≤ cfg.maxCredit ∧ ht.x ≤ cfg.maxCredit ∧
      (if cfg.proofFreeIssue then ht.isInit = true → ht.t = 0 else ht.isInit = false) ∧
      cfg.mint.com.eval ⟨ht.nfSec, ht.ctxIss, ht.t⟩ r = ht.c ∧
      cfg.mint.sig.verify pk (cfg.mint.tag ht.c ⟨ht.isInit, ht.x, ht.ctxIss⟩) ht.s = true
  pending_ok : ∀ hps, some hps ∈ st.pendingSpends →
    ∃ r, zk[hps.cidNext]? = some (⟨hps.nfSecNext, hps.ctxIss, hps.tNext⟩, r) ∧
      hps.tNext ≤ cfg.maxCredit ∧
      cfg.mint.com.eval ⟨hps.nfSecNext, hps.ctxIss, hps.tNext⟩ r = hps.cNext

private noncomputable def actZKJointOracle (cfg : ActConfig C) (useSim : Bool) (pk : C.PK)
    (sk : C.SK) (q : ACT.ChalBindQuery (actTypes C))
    (st : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening)) :
    PMF (ACT.chalBindReply (actTypes C) q ×
      (ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening))) :=
  (ProbComp.eval (((actChalBindZKHandler cfg pk sk q st.1).runState
    (secretOpeningZKOracle cfg.mint.com (actCombinedSys cfg) actMkWit useSim)).run st.2)).map
    fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')

private lemma actZKJoint_pure (cfg : ActConfig C) (useSim : Bool) {α : Type}
    (x : α × ActChalBindSimState C) (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) :
    (ProbComp.eval (((pure x : ProbOracleComp (ActZKSpec C) _).runState
        (secretOpeningZKOracle cfg.mint.com (actCombinedSys cfg) actMkWit useSim)).run zk)).map
        (fun ⟨⟨a, s'⟩, t'⟩ => (a, s', t')) =
      PMF.pure (x.1, x.2, zk) := by
  simp only [ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm]

private lemma actZKJoint_sample (cfg : ActConfig C) (useSim : Bool) {α β : Type}
    (p : ProbComp β) (f : β → α × ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) :
    (ProbComp.eval (((ProbOracleComp.sample p >>= fun b =>
          (pure (f b) : ProbOracleComp (ActZKSpec C) _)).runState
        (secretOpeningZKOracle cfg.mint.com (actCombinedSys cfg) actMkWit useSim)).run zk)).map
        (fun ⟨⟨a, s'⟩, t'⟩ => (a, s', t')) =
      p.eval.map fun b => ((f b).1, (f b).2, zk) := by
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure, PMF.map,
    pmf_norm]

private lemma actZKJoint_clientIssue (cfg : ActConfig C) (useSim : Bool) (pk : C.PK) (sk : C.SK)
    (c₀ : ℕ) (ctxIss : C.Context) (st : ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening))
    (hguard : (decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀) = true) :
    actZKJointOracle cfg useSim pk sk (.clientIssue c₀ ctxIss) (st, zk) =
      cfg.nfSecretGen.eval.bind fun nfSec => cfg.mint.com.openSample.eval.bind fun r =>
        let tInit := if cfg.proofFreeIssue then 0 else c₀
        let c := cfg.mint.com.eval ⟨nfSec, ctxIss, tInit⟩ r
        let zk' := zk ++ [(⟨nfSec, ctxIss, tInit⟩, r)]
        (if useSim then cfg.mint.issueProof.simProve ⟨ctxIss, c₀, c⟩
          else cfg.mint.issueProof.prove ⟨ctxIss, c₀, c⟩ ⟨nfSec, r⟩).eval.bind fun pf =>
          if !cfg.mint.issueProof.verify ⟨ctxIss, c₀, c⟩ pf then PMF.pure (none, (st, zk'))
          else (cfg.mint.sig.sign sk
              (cfg.mint.tag c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss))).eval.bind fun σ =>
            if !cfg.mint.sig.verify pk
                (cfg.mint.tag c (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ then
              PMF.pure (none, (st, zk'))
            else
              let xInit := if cfg.proofFreeIssue then c₀ else 0
              let tok : ActSimToken C :=
                ⟨zk.length, ctxIss, nfSec, tInit, xInit, cfg.proofFreeIssue, c, σ⟩
              PMF.pure (some ⟨st.tokens.length, ⟨c, pf⟩, ⟨c₀, σ⟩⟩,
                ({ st with tokens := st.tokens ++ [some tok] }, zk')) := by
  have hc₀_le : c₀ ≤ cfg.maxCredit := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact hguard.1.2
  have hrel (nfSec : C.NfSecret) (r : C.Opening) :
      (actCombinedSys cfg).rel
        (.inl ⟨ctxIss, c₀,
          cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩)
        (.inl ⟨nfSec, r⟩) := by
    simp only [actCombinedSys, PresentationSystem.sum, cfg.issueRel_iff]
    cases cfg.proofFreeIssue
    · exact ⟨hc₀_le, rfl⟩
    · trivial
  dsimp only [actZKJointOracle, actChalBindZKHandler]
  rw [hguard]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_query, StateT.run_bind,
    StateT.run_lift]
  simp only [StateT.run, secretOpeningZKOracle, PMF.map, pmf_norm]
  refine congrArg _ (funext fun nfSec => congrArg _ (funext fun r => ?_))
  have hget : (zk ++ [(⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩, r)])[zk.length]? =
      some (⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩, r) := by
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
  simp only [List.mapM_cons, List.mapM_nil, hget, Option.bind_some, Option.pure_def,
    Option.bind_eq_bind, actMkWit, hrel nfSec r, ↓reduceIte]
  cases useSim <;> simp only [actCombinedSys, PresentationSystem.sum, Bool.false_eq_true,
    ↓reduceIte, pmf_norm] <;>
    refine congrArg _ (funext fun pf => ?_) <;>
    (cases cfg.mint.issueProof.verify
        ⟨ctxIss, c₀, cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩ pf
     · simp only [Bool.not_false, ↓reduceIte, runState_freePure, eval_freePure, StateT.pure,
         Pure.pure, pmf_norm]
     · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, runState_freeBind,
         ProbOracleComp.runState_sample, StateT.bind, StateT.lift, Bind.bind,
         ProbComp.eval_freeMBind, pmf_norm]
       refine congrArg _ (funext fun σ => ?_)
       cases cfg.mint.sig.verify pk
           (cfg.mint.tag (cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r)
             (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ <;>
         simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
           runState_freePure, eval_freePure, StateT.pure, Pure.pure, pmf_norm])

private lemma actZKJoint_clientSpend (cfg : ActConfig C) (useSim : Bool) (pk : C.PK) (sk : C.SK)
    (tid : ℕ) (chal : C.Challenge) (debit : ℕ) (st : ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) (ht : ActSimToken C)
    (hget : st.tokens[tid]? = some (some ht)) (hinv : ActZKInv cfg pk st zk)
    (hguard : decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
      ht.t + ht.x - debit ≤ cfg.maxCredit) = true) :
    ∃ rOld, zk[ht.cid]? = some (⟨ht.nfSec, ht.ctxIss, ht.t⟩, rOld) ∧
      actZKJointOracle cfg useSim pk sk (.clientSpend tid chal debit) (st, zk) =
        cfg.nfSecretGen.eval.bind fun nfSecNext => cfg.mint.com.openSample.eval.bind fun rNext =>
          let tNext := ht.t + ht.x - debit
          let cNext := cfg.mint.com.eval ⟨nfSecNext, ht.ctxIss, tNext⟩ rNext
          let nf := cfg.deriveNf ht.nfSec
          let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
            ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
          let wit : ActSpendWit C.NfSecret C.Opening C.Com C.Sig :=
            ⟨ht.nfSec, ht.t, rOld, ht.x, ht.isInit, ht.c, ht.s, nfSecNext, tNext, rNext⟩
          (if useSim then cfg.spendSys.simProve stmt else cfg.spendSys.prove stmt wit).eval.bind
            fun pf =>
              PMF.pure (some (st.pendingSpends.length, ⟨nf, debit, cNext, pf⟩),
                ({ st with
                    tokens := st.tokens.set tid none
                    pendingSpends := st.pendingSpends ++
                      [some ⟨zk.length, ht.ctxIss, nfSecNext, tNext, cNext⟩]
                    honestNullifiers := nf :: st.honestNullifiers
                    logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: st.logged },
                  zk ++ [(⟨nfSecNext, ht.ctxIss, tNext⟩, rNext)])) := by
  obtain ⟨rOld, hzkOld, ht_le, hx_le, hinit, hcom, hsig⟩ :=
    hinv.tokens_ok ht (List.mem_of_getElem? hget)
  have hlt : ht.cid < zk.length := lt_length_of_getElem?_eq_some hzkOld
  obtain ⟨hd_le, hd_bal, htNext_le⟩ := of_decide_eq_true hguard
  refine ⟨rOld, hzkOld, ?_⟩
  dsimp only [actZKJointOracle, actChalBindZKHandler]
  simp only [hget, hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_query,
    StateT.run_bind, StateT.run_lift]
  simp only [StateT.run, secretOpeningZKOracle, PMF.map, pmf_norm]
  refine congrArg _ (funext fun nfSecNext => congrArg _ (funext fun rNext => ?_))
  have h1 : (zk ++ [(⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩, rNext)])[ht.cid]? =
      some (⟨ht.nfSec, ht.ctxIss, ht.t⟩, rOld) := by
    rw [List.getElem?_append_left hlt, hzkOld]
  have h2 : (zk ++ [(⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩, rNext)])[zk.length]? =
      some (⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩, rNext) := by
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
  have hrel : (actCombinedSys cfg).rel
      (.inr ⟨pk, ht.ctxIss, chal, cfg.deriveNf ht.nfSec, debit,
        cfg.mint.com.eval ⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩ rNext⟩)
      (.inr ⟨ht.nfSec, ht.t, rOld, ht.x, ht.isInit, ht.c, ht.s, nfSecNext,
        ht.t + ht.x - debit, rNext⟩) := by
    simp only [actCombinedSys, PresentationSystem.sum, cfg.spendRel_iff]
    exact ⟨ht_le, hx_le, htNext_le, hd_le, by dsimp only; omega, hinit, rfl, hcom, hsig, rfl⟩
  simp only [List.mapM_cons, List.mapM_nil, h1, h2, Option.bind_some, Option.pure_def,
    Option.bind_eq_bind, actMkWit, hrel, ↓reduceIte]
  cases useSim <;> simp only [actCombinedSys, PresentationSystem.sum, Bool.false_eq_true,
    ↓reduceIte, runState_freePure, eval_freePure, StateT.pure, Pure.pure, pmf_norm]

private lemma actZKInv_extend_zk {cfg : ActConfig C} {pk : C.PK} {st : ActChalBindSimState C}
    {zk : List (ActComMsg C.NfSecret C.Context × C.Opening)}
    (hinv : ActZKInv cfg pk st zk) (e : ActComMsg C.NfSecret C.Context × C.Opening) :
    ActZKInv cfg pk st (zk ++ [e]) := by
  have hget {i : ℕ} {v : ActComMsg C.NfSecret C.Context × C.Opening} (h : zk[i]? = some v) :
      (zk ++ [e])[i]? = some v := by
    rw [List.getElem?_append_left (lt_length_of_getElem?_eq_some h), h]
  refine ⟨fun ht hmem => ?_, fun hps hmem => ?_⟩
  · obtain ⟨r, hz, h1, h2, h3, h4, h5⟩ := hinv.tokens_ok ht hmem
    exact ⟨r, hget hz, h1, h2, h3, h4, h5⟩
  · obtain ⟨r, hz, h1, h2⟩ := hinv.pending_ok hps hmem
    exact ⟨r, hget hz, h1, h2⟩

private lemma actZKInv_step_clientIssue (cfg : ActConfig C) (useSim : Bool) (pk : C.PK) (sk : C.SK)
    (c₀ : ℕ) (ctxIss : C.Context) (st : ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) (hinv : ActZKInv cfg pk st zk)
    (a : ACT.chalBindReply (actTypes C) (.clientIssue c₀ ctxIss))
    (st' : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening))
    (hstep : (a, st') ∈
      (actZKJointOracle cfg useSim pk sk (.clientIssue c₀ ctxIss) (st, zk)).support) :
    ActZKInv cfg pk st'.1 st'.2 := by
  cases hg : decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀
  · simp only [actZKJointOracle, actChalBindZKHandler, hg, Bool.not_false, ↓reduceIte,
      actZKJoint_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
    exact hstep.2 ▸ hinv
  · rw [actZKJoint_clientIssue cfg useSim pk sk c₀ ctxIss st zk hg] at hstep
    have hc₀_le : c₀ ≤ cfg.maxCredit := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg.1.2
    simp only [PMF.mem_support_bind_iff] at hstep
    obtain ⟨nfSec, _, r, _, pf, _, hstep⟩ := hstep
    have hext := actZKInv_extend_zk hinv (⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩, r)
    cases hv : cfg.mint.issueProof.verify
        ⟨ctxIss, c₀, cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩ pf
    · simp only [hv, Bool.not_false, ↓reduceIte, PMF.mem_support_pure_iff] at hstep
      exact (Prod.mk.inj hstep).2 ▸ hext
    · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        PMF.mem_support_bind_iff] at hstep
      obtain ⟨σ, _, hstep⟩ := hstep
      cases hsig : cfg.mint.sig.verify pk
          (cfg.mint.tag
            (cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r)
            (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ
      · simp only [hsig, Bool.not_false, ↓reduceIte, PMF.mem_support_pure_iff] at hstep
        exact (Prod.mk.inj hstep).2 ▸ hext
      · simp only [hsig, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          PMF.mem_support_pure_iff] at hstep
        obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
        refine ⟨fun ht hmem => (List.mem_append.mp hmem).elim (hext.tokens_ok ht) fun hm => ?_,
          hext.pending_ok⟩
        rw [List.mem_singleton, Option.some.injEq] at hm
        subst hm
        refine ⟨r, by rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero],
          ?_, ?_, ?_, rfl, ?_⟩ <;> cases hpf : cfg.proofFreeIssue <;>
          simp only [hpf, actIssueAttr, Bool.false_eq_true, ↓reduceIte, Nat.zero_le, hc₀_le,
            true_implies] at hsig ⊢ <;> exact hsig

private lemma actZKInv_step_clientSpend (cfg : ActConfig C) (useSim : Bool) (pk : C.PK) (sk : C.SK)
    (tid : ℕ) (chal : C.Challenge) (debit : ℕ) (st : ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) (hinv : ActZKInv cfg pk st zk)
    (a : ACT.chalBindReply (actTypes C) (.clientSpend tid chal debit))
    (st' : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening))
    (hstep : (a, st') ∈
      (actZKJointOracle cfg useSim pk sk (.clientSpend tid chal debit) (st, zk)).support) :
    ActZKInv cfg pk st'.1 st'.2 := by
  cases hget : st.tokens[tid]? with
  | none =>
    simp only [actZKJointOracle, actChalBindZKHandler, hget, actZKJoint_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
    exact hstep.2 ▸ hinv
  | some slot =>
    cases slot with
    | none =>
      simp only [actZKJointOracle, actChalBindZKHandler, hget, actZKJoint_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
      exact hstep.2 ▸ hinv
    | some ht =>
      cases hg : decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
          ht.t + ht.x - debit ≤ cfg.maxCredit)
      · simp only [actZKJointOracle, actChalBindZKHandler, hget, hg, Bool.not_false, ↓reduceIte,
          actZKJoint_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
        exact hstep.2 ▸ hinv
      · obtain ⟨_, _, hEq⟩ := actZKJoint_clientSpend cfg useSim pk sk tid chal debit st zk ht
          hget hinv hg
        rw [hEq] at hstep
        supp_cases hstep with ⟨nfSecNext, _, rNext, _, pf, _, _, rfl⟩
        have hext := actZKInv_extend_zk hinv (⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩, rNext)
        refine ⟨fun tok hmem => hext.tokens_ok tok (mem_of_mem_set_none hmem),
          fun hps hmem => (List.mem_append.mp hmem).elim (hext.pending_ok hps) fun hm => ?_⟩
        rw [List.mem_singleton, Option.some.injEq] at hm
        subst hm
        exact ⟨rNext,
          by rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero],
          (of_decide_eq_true hg).2.2, rfl⟩

private lemma actZKInv_step (cfg : ActConfig C) (useSim : Bool) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C))
    (st : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening))
    (hinv : ActZKInv cfg pk st.1 st.2) (a : ACT.chalBindReply (actTypes C) q)
    (st' : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening))
    (hstep : (a, st') ∈ (actZKJointOracle cfg useSim pk sk q st).support) :
    ActZKInv cfg pk st'.1 st'.2 := by
  rcases st with ⟨s, zk⟩
  cases q with
  | clientIssue c₀ ctxIss =>
    exact actZKInv_step_clientIssue cfg useSim pk sk c₀ ctxIss s zk hinv a st' hstep
  | clientSpend tid chal debit =>
    exact actZKInv_step_clientSpend cfg useSim pk sk tid chal debit s zk hinv a st' hstep
  | issue _ _ _ =>
    dsimp only [actZKJointOracle, actChalBindZKHandler] at hstep
    split at hstep
    · rw [actZKJoint_pure, PMF.mem_support_pure_iff] at hstep
      exact (Prod.mk.inj hstep).2 ▸ hinv
    · rw [actZKJoint_sample, PMF.mem_support_map_iff] at hstep
      obtain ⟨_, _, hEq⟩ := hstep
      exact (Prod.mk.inj hEq).2 ▸ hinv
  | spend _ _ _ =>
    dsimp only [actZKJointOracle, actChalBindZKHandler] at hstep
    split at hstep
    · rw [actZKJoint_pure, PMF.mem_support_pure_iff] at hstep
      obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
      exact ⟨hinv.tokens_ok, hinv.pending_ok⟩
    · rw [actZKJoint_pure, PMF.mem_support_pure_iff] at hstep
      exact (Prod.mk.inj hstep).2 ▸ hinv
  | refund rid _ =>
    dsimp only [actZKJointOracle, actChalBindZKHandler] at hstep
    split at hstep
    · split at hstep
      · rw [actZKJoint_pure, PMF.mem_support_pure_iff] at hstep
        obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
        exact ⟨hinv.tokens_ok, hinv.pending_ok⟩
      · rw [actZKJoint_sample, PMF.mem_support_map_iff] at hstep
        obtain ⟨_, _, hEq⟩ := hstep
        obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
        exact ⟨hinv.tokens_ok, hinv.pending_ok⟩
    · rw [actZKJoint_pure, PMF.mem_support_pure_iff] at hstep
      exact (Prod.mk.inj hstep).2 ▸ hinv
  | clientFinalize psid resp =>
    dsimp only [actZKJointOracle, actChalBindZKHandler] at hstep
    split at hstep
    · rename_i hps hget
      split at hstep
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [actZKJoint_pure, PMF.mem_support_pure_iff] at hstep
        obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
        obtain ⟨r, hz, ht_le, hcom⟩ := hinv.pending_ok hps (List.mem_of_getElem? hget)
        refine ⟨fun tok hmem => (List.mem_append.mp hmem).elim (hinv.tokens_ok tok) fun hm => ?_,
          fun p hp => hinv.pending_ok p (mem_of_mem_set_none hp)⟩
        rw [List.mem_singleton, Option.some.injEq] at hm
        subst hm
        exact ⟨r, hz, ht_le, hc.1, by cases cfg.proofFreeIssue <;> simp, hcom, hc.2⟩
      · rw [actZKJoint_pure, PMF.mem_support_pure_iff] at hstep
        exact (Prod.mk.inj hstep).2 ▸ hinv
    · rw [actZKJoint_pure, PMF.mem_support_pure_iff] at hstep
      exact (Prod.mk.inj hstep).2 ▸ hinv

private def zkToChalBindState
    (st : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening)) :
    ACT.ChalBindState (actTypes C) where
  pendingRef := st.1.pendingRef
  tokens := st.1.tokens.map fun o => o.bind fun ht =>
    (st.2[ht.cid]?).map fun entry => ⟨ht.ctxIss, ⟨ht.nfSec, ht.t, entry.2, ht.x, ht.isInit,
      ht.c, ht.s⟩⟩
  pendingSpends := st.1.pendingSpends.map fun o => o.bind fun hps =>
    (st.2[hps.cidNext]?).map fun entry => ⟨hps.ctxIss, ⟨hps.nfSecNext, hps.tNext, entry.2,
      hps.ctxIss, hps.cNext⟩⟩
  honestNullifiers := st.1.honestNullifiers
  logged := st.1.logged

private lemma zkToChalBindState_extend {cfg : ActConfig C} {pk : C.PK} {s : ActChalBindSimState C}
    {zk : List (ActComMsg C.NfSecret C.Context × C.Opening)} (hinv : ActZKInv cfg pk s zk)
    (e : ActComMsg C.NfSecret C.Context × C.Opening) :
    zkToChalBindState (s, zk ++ [e]) = zkToChalBindState (s, zk) := by
  simp only [zkToChalBindState, ACT.ChalBindState.mk.injEq, true_and, and_true]
  refine ⟨List.map_congr_left fun o ho => ?_, List.map_congr_left fun o ho => ?_⟩
  · cases o with
    | none => rfl
    | some ht =>
      obtain ⟨_, hz, _⟩ := hinv.tokens_ok ht ho
      simp only [Option.bind_some, List.getElem?_append_left (lt_length_of_getElem?_eq_some hz)]
  · cases o with
    | none => rfl
    | some hps =>
      obtain ⟨_, hz, _⟩ := hinv.pending_ok hps ho
      simp only [Option.bind_some, List.getElem?_append_left (lt_length_of_getElem?_eq_some hz)]

private lemma zkToChalBind_step_clientSpend [DecidableEq C.Context] [DecidableEq C.Com]
    (cfg : ActConfig C) (hSpend : cfg.spendSys.Complete) (pk : C.PK) (sk : C.SK)
    (tid : ℕ) (chal : C.Challenge) (debit : ℕ) (s : ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) (hinv : ActZKInv cfg pk s zk) :
    (actZKJointOracle cfg false pk sk (.clientSpend tid chal debit) (s, zk)).map
        (fun x => (x.1, zkToChalBindState x.2)) =
      ProbComp.eval (ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩
        (.clientSpend tid chal debit) (zkToChalBindState (s, zk))) := by
  change _ = ProbComp.eval ((ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩
    (.clientSpend tid chal debit)).run (zkToChalBindState (s, zk)))
  rcases hget : s.tokens[tid]? with _ | _ | ht
  · simp only [actZKJointOracle, actChalBindZKHandler, hget, actZKJoint_pure, ACT.chalBindOracle,
      stateT_run_get_bind, zkToChalBindState, List.getElem?_map, Option.map_none, StateT.run_pure,
      pmf_norm]
  · simp only [actZKJointOracle, actChalBindZKHandler, hget, actZKJoint_pure, ACT.chalBindOracle,
      stateT_run_get_bind, zkToChalBindState, List.getElem?_map, Option.map_some, Option.bind_none,
      StateT.run_pure, pmf_norm]
  · obtain ⟨rOld, hzkOld, ht_le, hx_le, hinit, hcom, hsig⟩ :=
      hinv.tokens_ok ht (List.mem_of_getElem? hget)
    have hinitB : (if cfg.proofFreeIssue then !ht.isInit || decide (ht.t = 0)
        else !ht.isInit) = true := by
      cases hpf : cfg.proofFreeIssue <;> cases his : ht.isInit <;>
        simp only [hpf, his, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_false,
          Bool.not_true, Bool.false_or, Bool.true_or, decide_eq_true_eq, true_implies] at hinit ⊢
      exact hinit
    have hgetCB : (zkToChalBindState (s, zk)).tokens[tid]? =
        some (some ⟨ht.ctxIss, ⟨ht.nfSec, ht.t, rOld, ht.x, ht.isInit, ht.c, ht.s⟩⟩) := by
      simp only [zkToChalBindState, List.getElem?_map, hget, Option.map_some, Option.bind_some,
        hzkOld]
    cases hg : decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
        ht.t + ht.x - debit ≤ cfg.maxCredit)
    · have hguardF : (decide (ht.t ≤ cfg.maxCredit ∧ ht.x ≤ cfg.maxCredit ∧
            debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
            ht.t + ht.x - debit ≤ cfg.maxCredit) &&
          (if cfg.proofFreeIssue then !ht.isInit || decide (ht.t = 0) else !ht.isInit) &&
          decide (cfg.mint.com.eval ⟨ht.nfSec, ht.ctxIss, ht.t⟩ rOld = ht.c) &&
          cfg.mint.sig.verify pk (cfg.mint.tag ht.c ⟨ht.isInit, ht.x, ht.ctxIss⟩) ht.s) =
          false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hg ⊢
        exact Or.inl (Or.inl (Or.inl fun ⟨_, _, h1, h2, h3⟩ => hg ⟨h1, h2, h3⟩))
      simp only [actZKJointOracle, actChalBindZKHandler, hget, hg, Bool.not_false, ↓reduceIte,
        actZKJoint_pure, ACT.chalBindOracle, stateT_run_get_bind, hgetCB, stateT_run_lift_bind,
        commitProveACT, hguardF, StateT.run_pure, pmf_norm]
    · obtain ⟨hd_le, hd_bal, htNext_le⟩ := of_decide_eq_true hg
      obtain ⟨rOld', hzkOld', hEq⟩ := actZKJoint_clientSpend cfg false pk sk tid chal debit s zk
        ht hget hinv hg
      rw [hzkOld] at hzkOld'
      obtain rfl : rOld' = rOld := (Prod.mk.inj (Option.some.inj hzkOld')).2.symm
      rw [hEq]
      simp only [ht_le, hx_le, hd_le, hd_bal, htNext_le, hinitB, hcom, hsig, and_self, decide_true,
        Bool.and_true, Bool.false_eq_true, ↓reduceIte, ACT.chalBindOracle, stateT_run_get_bind,
        hgetCB, stateT_run_lift_bind, commitProveACT, Bool.not_true, PMF.map, pmf_norm]
      refine congrArg _ (funext fun nfSecNext => congrArg _ (funext fun rNext => ?_))
      refine Probability.PMF.bind_congr_on_support _ _ _ fun pf hpf => ?_
      have hver : cfg.spendSys.verify ⟨pk, ht.ctxIss, chal, cfg.deriveNf ht.nfSec, debit,
            cfg.mint.com.eval ⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩ rNext⟩ pf = true :=
        hSpend _ _ ((cfg.spendRel_iff _ _).mpr
          ⟨ht_le, hx_le, htNext_le, hd_le, by dsimp only; omega, hinit, rfl, hcom, hsig, rfl⟩)
          pf hpf
      have hext := zkToChalBindState_extend hinv
        (⟨nfSecNext, ht.ctxIss, ht.t + ht.x - debit⟩, rNext)
      have htokEq := congrArg (fun l => l.set tid none) (congrArg ACT.ChalBindState.tokens hext)
      have hpendEq := congrArg ACT.ChalBindState.pendingSpends hext
      simp only [hver, Bool.and_true, ↓reduceIte, stateT_run_set_bind,
        StateT.run_pure, zkToChalBindState, List.length_map, List.map_set, Option.bind_none,
        List.map_append, List.map_singleton, Option.bind_some, List.getElem?_append_right le_rfl,
        Nat.sub_self, List.getElem?_cons_zero, Option.map_some, pmf_norm] at htokEq hpendEq ⊢
      rw [htokEq, hpendEq]

private lemma zkToChalBind_step_clientIssue [DecidableEq C.Context] [DecidableEq C.Com]
    (cfg : ActConfig C) (pk : C.PK) (sk : C.SK) (c₀ : ℕ) (ctxIss : C.Context)
    (s : ActChalBindSimState C) (zk : List (ActComMsg C.NfSecret C.Context × C.Opening))
    (hinv : ActZKInv cfg pk s zk) :
    (actZKJointOracle cfg false pk sk (.clientIssue c₀ ctxIss) (s, zk)).map
        (fun x => (x.1, zkToChalBindState x.2)) =
      ProbComp.eval (ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩
        (.clientIssue c₀ ctxIss) (zkToChalBindState (s, zk))) := by
  change _ = ProbComp.eval ((ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩
    (.clientIssue c₀ ctxIss)).run (zkToChalBindState (s, zk)))
  have hmax : (commitProveACT cfg).maxCredit = cfg.maxCredit := rfl
  cases hg1 : decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit)
  · simp only [actZKJointOracle, actChalBindZKHandler, hg1, Bool.false_and, Bool.not_false,
      ↓reduceIte, actZKJoint_pure, ACT.chalBindOracle, hmax, StateT.run_pure, pmf_norm]
  · cases hg2 : actValidInitCredit cfg c₀
    · simp only [actZKJointOracle, actChalBindZKHandler, hg1, hg2, Bool.and_false, Bool.not_false,
        ↓reduceIte, actZKJoint_pure, ACT.chalBindOracle, Bool.not_true, Bool.false_eq_true,
        stateT_run_lift_bind, commitProveACT, StateT.run_pure, pmf_norm]
    · have hg : (decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀) = true := by
        simp only [hg1, hg2, Bool.and_true]
      rw [actZKJoint_clientIssue cfg false pk sk c₀ ctxIss s zk hg]
      simp only [Bool.false_eq_true, ↓reduceIte, ACT.chalBindOracle, hg1, Bool.not_true,
        stateT_run_lift_bind, commitProveACT, hg2, PMF.map, pmf_norm]
      refine congrArg _ (funext fun nfSec => congrArg _ (funext fun r =>
        congrArg _ (funext fun pf => ?_)))
      have hext := zkToChalBindState_extend hinv
        (⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩, r)
      cases hv : cfg.mint.issueProof.verify
          ⟨ctxIss, c₀, cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩ pf
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pmf_norm, hext]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pmf_norm]
        refine congrArg _ (funext fun σ => ?_)
        cases hs : cfg.mint.sig.verify pk
            (cfg.mint.tag
              (cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r)
              (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ
        · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
            StateT.run_pure, pmf_norm, hext]
        · have htokEq := congrArg ACT.ChalBindState.tokens hext
          have hpendEq := congrArg ACT.ChalBindState.pendingSpends hext
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, and_self, decide_true,
            Bool.and_true, stateT_run_get_bind, stateT_run_set_bind, StateT.run_pure,
            zkToChalBindState, List.length_map, List.map_append, List.map_singleton,
            Option.bind_some, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero, Option.map_some, pmf_norm] at htokEq hpendEq ⊢
          rw [htokEq, hpendEq]

private lemma zkToChalBind_step [DecidableEq C.Context] [DecidableEq C.Com]
    (cfg : ActConfig C) (hSpend : cfg.spendSys.Complete) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C))
    (st : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening))
    (hinv : ActZKInv cfg pk st.1 st.2) :
    (actZKJointOracle cfg false pk sk q st).map (fun x => (x.1, zkToChalBindState x.2)) =
      ProbComp.eval (ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩ q
        (zkToChalBindState st)) := by
  rcases st with ⟨s, zk⟩
  cases q with
  | clientIssue c₀ ctxIss => exact zkToChalBind_step_clientIssue cfg pk sk c₀ ctxIss s zk hinv
  | clientSpend tid chal debit =>
    exact zkToChalBind_step_clientSpend cfg hSpend pk sk tid chal debit s zk hinv
  | issue req c₀ ctxIss =>
    change _ = ProbComp.eval ((ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩
      (.issue req c₀ ctxIss)).run (zkToChalBindState (s, zk)))
    dsimp only [actZKJointOracle, actChalBindZKHandler, ACT.chalBindOracle, commitProveACT]
    cases decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) <;> cases actValidInitCredit cfg c₀ <;>
      cases cfg.mint.issueProof.verify ⟨ctxIss, c₀, req.c⟩ req.proof <;>
      simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.runState_pure, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample, StateT.run_pure, StateT.run_bind, StateT.run_lift,
        PMF.map, Function.comp_def, pmf_norm]
  | spend req ctxIss chal =>
    change _ = ProbComp.eval ((ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩
      (.spend req ctxIss chal)).run (zkToChalBindState (s, zk)))
    dsimp only [actZKJointOracle, actChalBindZKHandler, ACT.chalBindOracle, commitProveACT]
    cases decide (req.debit ≤ cfg.maxCredit) &&
        cfg.spendSys.verify ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩ req.proof <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runState_pure, StateT.run_pure,
        stateT_run_get_bind, stateT_run_set_bind, zkToChalBindState, pmf_norm]
  | refund rid amount =>
    change _ = ProbComp.eval ((ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩
      (.refund rid amount)).run (zkToChalBindState (s, zk)))
    dsimp only [actZKJointOracle, actChalBindZKHandler, ACT.chalBindOracle, commitProveACT]
    simp only [stateT_run_get_bind, zkToChalBindState]
    rcases s.pendingRef[rid]? with _ | _ | refSt <;>
      try (simp only [ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm]; done)
    cases decide (amount ≤ cfg.maxCredit) <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runState_pure, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample, StateT.run_pure, StateT.run_bind, StateT.run_lift,
        StateT.run_set, PMF.map, Function.comp_def, pure_bind, pmf_norm]
  | clientFinalize psid resp =>
    change _ = ProbComp.eval ((ACT.chalBindOracle (commitProveACT cfg) ⟨pk, pk, sk⟩
      (.clientFinalize psid resp)).run (zkToChalBindState (s, zk)))
    dsimp only [actZKJointOracle, actChalBindZKHandler, ACT.chalBindOracle, commitProveACT]
    simp only [stateT_run_get_bind]
    rcases hget : s.pendingSpends[psid]? with _ | _ | hps <;>
      try (simp only [zkToChalBindState, List.getElem?_map, hget, Option.map_none,
        Option.map_some, Option.bind_none, ProbOracleComp.runState_pure, StateT.run_pure,
        pmf_norm]; done)
    obtain ⟨r, hz, _, _⟩ := hinv.pending_ok hps (List.mem_of_getElem? hget)
    simp only [zkToChalBindState, List.getElem?_map, hget, Option.map_some, Option.bind_some, hz]
    cases hcond : decide (resp.refund ≤ cfg.maxCredit) &&
        cfg.mint.sig.verify pk (cfg.mint.tag hps.cNext ⟨false, resp.refund, hps.ctxIss⟩) resp.sig
    · simp only [true_and, hcond, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runState_pure,
        StateT.run_pure, pmf_norm]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp only [hcond.1, hcond.2, and_self, decide_true, Bool.and_true, ↓reduceIte,
        ProbOracleComp.runState_pure, StateT.run_pure, stateT_run_set_bind, List.length_map,
        List.map_set, Option.bind_none, List.map_append, List.map_singleton, Option.bind_some,
        hz, Option.map_some, pmf_norm]

private lemma actZKJointOracle_eq_runWith (cfg : ActConfig C) (useSim : Bool) (pk : C.PK)
    (sk : C.SK) :
    (fun q (st : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening)) =>
      PMF.map (fun ⟨⟨a, s'⟩, t'⟩ => (a, s', t'))
        (ProbOracleComp.runWith
          (fun q' t =>
            (secretOpeningZKOracle cfg.mint.com (actCombinedSys cfg) actMkWit useSim q' t).eval)
          ((actChalBindZKHandler cfg pk sk q).run st.1) st.2)) =
      actZKJointOracle cfg useSim pk sk := by
  funext q st
  simp only [actZKJointOracle, ProbOracleComp.eval_runState]
  rfl

/-- Exact `PMF` equality between `ACT.chalBindExperiment (commitProveACT cfg)` and the real world
(`useSim = false`) of `secretOpeningZKExperiment` on `actChalBindZKDist`, assuming
`cfg.spendSys.Complete`. -/
theorem eval_actChalBindExperiment_eq_zk_false [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (hSpend : cfg.spendSys.Complete) (mode : ACT.VerifiabilityMode)
    (A : ACT.ChalBindAdversary (actTypes C)) :
    ProbComp.eval (ACT.chalBindExperiment (commitProveACT cfg) mode A) =
      ProbComp.eval (secretOpeningZKExperiment cfg.mint.com (actCombinedSys cfg) actMkWit
        (actChalBindZKDist cfg mode A) false) := by
  simp only [ACT.chalBindExperiment, secretOpeningZKExperiment, actChalBindZKDist,
    show (commitProveACT cfg).keyGen = (fun kp => ⟨kp.1, kp.1, kp.2⟩) <$> cfg.mint.sig.keyGen
      from rfl,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_lift, StateT.run_pure, ProbOracleComp.runState_simulateState,
    ProbOracleComp.eval_runState, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun kp _ => ?_
  have hvk : mode.exposedKey ⟨kp.1, kp.1, kp.2⟩ =
      match (generalizing := false) mode with | .pub => some kp.1 | .priv => none := by
    cases mode <;> rfl
  rw [hvk, actZKJointOracle_eq_runWith]
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (actZKJointOracle cfg false kp.1 kp.2)
    (fun q st => ProbComp.eval (ACT.chalBindOracle (commitProveACT cfg) ⟨kp.1, kp.1, kp.2⟩ q st))
    zkToChalBindState (fun st => ActZKInv cfg kp.1 st.1 st.2)
    (actZKInv_step cfg false kp.1 kp.2) (zkToChalBind_step cfg hSpend kp.1 kp.2)
    (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
    (⟨[], [], [], [], []⟩, []) ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  have hmap := congrArg (PMF.map fun x => ACT.chalBindAccept (commitProveACT cfg) kp.1 x.2 x.1) hsim
  simp only [zkToChalBindState, List.map_nil, PMF.map, Function.comp_def, PMF.bind_bind,
    PMF.pure_bind] at hmap
  rw [← hmap]
  refine congrArg _ (funext fun ⟨out, s, zk⟩ => congrArg PMF.pure ?_)
  dsimp only [ACT.chalBindAccept, commitProveACT, zkToChalBindState]
  cases decide (out.req.debit ≤ cfg.maxCredit) &&
      cfg.spendSys.verify ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
        out.req.proof <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and]

private def clearCid (st : ActChalBindSimState C) : ActChalBindSimState C where
  pendingRef := st.pendingRef
  tokens := st.tokens.map fun o => o.map fun ht => { ht with cid := 0 }
  pendingSpends := st.pendingSpends.map fun o => o.map fun hps => { hps with cidNext := 0 }
  honestNullifiers := st.honestNullifiers
  logged := st.logged

private lemma zkTrueToHide_step_clientIssue [DecidableEq C.Com] (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (c₀ : ℕ) (ctxIss : C.Context) (s : ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) :
    (actZKJointOracle cfg true pk sk (.clientIssue c₀ ctxIss) (s, zk)).map
        (fun x => (x.1, clearCid x.2.1)) =
      ProbComp.eval (((actChalBindHideHandler cfg dm pk sk (.clientIssue c₀ ctxIss)).run
        (clearCid s)).run fun p =>
          cfg.mint.com.toCommitmentScheme.commitment () (p.select false)) := by
  cases hg : decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀
  · simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, hg,
      Bool.not_false, ↓reduceIte, StateT.run, stateT_pure_apply, ProbOracleComp.runState_pure,
      ProbOracleComp.run_pure, pmf_norm]
  · rw [actZKJoint_clientIssue cfg true pk sk c₀ ctxIss s zk hg]
    simp only [↓reduceIte, actChalBindHideHandler, hg, Bool.not_true, Bool.false_eq_true,
      StateT.run, ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
      Commitment.Scheme.commitment, BlindCom.toCommitmentScheme, MessagePair.select_false,
      PMF.map, pmf_norm]
    refine congrArg _ (funext fun nfSec => congrArg _ (funext fun r =>
      congrArg _ (funext fun pf => ?_)))
    cases cfg.mint.issueProof.verify
        ⟨ctxIss, c₀, cfg.mint.com.eval ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r⟩ pf
    · simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, pmf_norm]
      refine congrArg _ (funext fun σ => ?_)
      cases cfg.mint.sig.verify pk (cfg.mint.tag (cfg.mint.com.eval
          ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩ r)
          (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.run_pure, clearCid, List.length_map, List.map_append,
          List.map_singleton, Option.map_some, pmf_norm]

private lemma zkTrueToHide_step_clientSpend [DecidableEq C.Com] (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (tid : ℕ) (chal : C.Challenge) (debit : ℕ) (s : ActChalBindSimState C)
    (zk : List (ActComMsg C.NfSecret C.Context × C.Opening)) (hinv : ActZKInv cfg pk s zk) :
    (actZKJointOracle cfg true pk sk (.clientSpend tid chal debit) (s, zk)).map
        (fun x => (x.1, clearCid x.2.1)) =
      ProbComp.eval (((actChalBindHideHandler cfg dm pk sk (.clientSpend tid chal debit)).run
        (clearCid s)).run fun p =>
          cfg.mint.com.toCommitmentScheme.commitment () (p.select false)) := by
  rcases hget : s.tokens[tid]? with _ | _ | ht <;>
    try (simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, clearCid,
      List.getElem?_map, hget, Option.map_none, Option.map_some, StateT.run, stateT_pure_apply,
      ProbOracleComp.runState_pure, ProbOracleComp.run_pure, pmf_norm]; done)
  cases hg : decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
      ht.t + ht.x - debit ≤ cfg.maxCredit)
  · simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, clearCid,
      List.getElem?_map, hget, Option.map_some, hg, Bool.not_false, ↓reduceIte, StateT.run,
      stateT_pure_apply, ProbOracleComp.runState_pure, ProbOracleComp.run_pure, pmf_norm]
  · obtain ⟨_, _, hEq⟩ := actZKJoint_clientSpend cfg true pk sk tid chal debit s zk ht hget hinv hg
    rw [hEq]
    simp only [↓reduceIte, actChalBindHideHandler, clearCid, List.getElem?_map, hget,
      Option.map_some, hg, Bool.not_true, Bool.false_eq_true, StateT.run,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, Commitment.Scheme.commitment, BlindCom.toCommitmentScheme,
      MessagePair.select_false, List.length_map, List.map_set, Option.map_none,
      List.map_append, List.map_singleton, PMF.map, pmf_norm]

private lemma zkTrueToHide_step [DecidableEq C.Com] (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C))
    (st : ActChalBindSimState C × List (ActComMsg C.NfSecret C.Context × C.Opening))
    (hinv : ActZKInv cfg pk st.1 st.2) :
    (actZKJointOracle cfg true pk sk q st).map (fun x => (x.1, clearCid x.2.1)) =
      ProbComp.eval (((actChalBindHideHandler cfg dm pk sk q).run (clearCid st.1)).run
        fun p => cfg.mint.com.toCommitmentScheme.commitment () (p.select false)) := by
  rcases st with ⟨s, zk⟩
  cases q with
  | clientIssue c₀ ctxIss =>
    exact zkTrueToHide_step_clientIssue cfg dm pk sk c₀ ctxIss s zk
  | clientSpend tid chal debit =>
    exact zkTrueToHide_step_clientSpend cfg dm pk sk tid chal debit s zk hinv
  | issue req c₀ ctxIss =>
    cases hg : decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀ &&
        cfg.mint.issueProof.verify ⟨ctxIss, c₀, req.c⟩ req.proof <;>
      simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, hg,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run,
        ProbOracleComp.runState_pure, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
        stateT_pure_apply, stateT_bind_apply, stateT_lift_apply, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, ProbOracleComp.run_pure, PMF.map, Function.comp_def, pmf_norm]
  | spend req ctxIss chal =>
    cases hg : decide (req.debit ≤ cfg.maxCredit) &&
        cfg.spendSys.verify ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩ req.proof <;>
      simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, clearCid, hg,
        Bool.false_eq_true, ↓reduceIte, StateT.run, stateT_pure_apply,
        ProbOracleComp.runState_pure, ProbOracleComp.run_pure, pmf_norm]
  | refund rid amount =>
    rcases hget : s.pendingRef[rid]? with _ | _ | _ <;>
      try (simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, clearCid,
        hget, StateT.run, stateT_pure_apply, ProbOracleComp.runState_pure, ProbOracleComp.run_pure,
        pmf_norm]; done)
    cases hg : decide (amount ≤ cfg.maxCredit) <;>
      simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, clearCid, hget,
        hg, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run,
        ProbOracleComp.runState_pure, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample, stateT_pure_apply, stateT_bind_apply, stateT_lift_apply,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure, PMF.map,
        Function.comp_def, pmf_norm]
  | clientFinalize psid resp =>
    rcases hget : s.pendingSpends[psid]? with _ | _ | hps <;>
      try (simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, clearCid,
        List.getElem?_map, hget, Option.map_none, Option.map_some, StateT.run, stateT_pure_apply,
        ProbOracleComp.runState_pure, ProbOracleComp.run_pure, pmf_norm]; done)
    cases hg : decide (resp.refund ≤ cfg.maxCredit) &&
        cfg.mint.sig.verify pk (cfg.mint.tag hps.cNext ⟨false, resp.refund, hps.ctxIss⟩)
          resp.sig <;>
      simp only [actZKJointOracle, actChalBindZKHandler, actChalBindHideHandler, clearCid,
        List.getElem?_map, hget, Option.map_some, hg, Bool.false_eq_true, ↓reduceIte, StateT.run,
        stateT_pure_apply, ProbOracleComp.runState_pure, ProbOracleComp.run_pure,
        List.length_map, List.map_set, Option.map_none, List.map_append, List.map_singleton,
        pmf_norm]

/-- Exact `PMF` equality between the simulated world (`useSim = true`) of
`secretOpeningZKExperiment` on `actChalBindZKDist` and the left world (`b = false`) of
`Commitment.multiCommitExperiment` on `actChalBindHideProg`. -/
theorem eval_actChalBindZK_true_eq_hide_false [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode) (dummyNfSec : C.NfSecret)
    (dummyCtx : C.Context) (A : ACT.ChalBindAdversary (actTypes C)) :
    ProbComp.eval (secretOpeningZKExperiment cfg.mint.com (actCombinedSys cfg) actMkWit
        (actChalBindZKDist cfg mode A) true) =
      ProbComp.eval (Commitment.multiCommitExperiment cfg.mint.com.toCommitmentScheme
        (fun _ => actChalBindHideProg cfg mode dummyNfSec dummyCtx A) false) := by
  simp only [secretOpeningZKExperiment, actChalBindZKDist, Commitment.multiCommitExperiment,
    BlindCom.toCommitmentScheme, actChalBindHideProg, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift,
    StateT.run_pure, ProbOracleComp.runState_simulateState, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_pure, ProbOracleComp.run_simulateState,
    ProbOracleComp.eval_runState, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun kp _ => ?_
  rw [actZKJointOracle_eq_runWith]
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (actZKJointOracle cfg true kp.1 kp.2)
    (fun q st => ProbComp.eval (((actChalBindHideHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩
      kp.1 kp.2 q).run st).run fun p =>
        cfg.mint.com.toCommitmentScheme.commitment () (p.select false)))
    (fun x => clearCid x.1) (fun st => ActZKInv cfg kp.1 st.1 st.2)
    (actZKInv_step cfg true kp.1 kp.2)
    (zkTrueToHide_step cfg ⟨dummyNfSec, dummyCtx, 0⟩ kp.1 kp.2)
    (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
    (⟨[], [], [], [], []⟩, []) ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  have hmap := congrArg (PMF.map fun x => decide (x.1.req.debit ≤ cfg.maxCredit) &&
      cfg.spendSys.verify ⟨kp.1, x.1.ctxIss, x.1.chal, x.1.req.nf, x.1.req.debit, x.1.req.cNext⟩
        x.1.req.proof &&
      decide (x.1.req.nf ∈ x.2.honestNullifiers ∧
        (⟨x.1.req.nf, x.1.ctxIss, x.1.chal, x.1.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
          x.2.logged)) hsim
  simp only [clearCid, List.map_nil, PMF.map, Function.comp_def, PMF.bind_bind,
    PMF.pure_bind] at hmap
  exact hmap

/-! ### 2. Lazy-nullifier hop (`Hide(true) = SimExt(simProve)`) -/

private noncomputable def resampleList {α : Type} (setSeed : α → C.NfSecret → α)
    (gen : ProbComp C.NfSecret) : List (Option α) → PMF (List (Option α))
  | [] => PMF.pure []
  | none :: xs => (resampleList setSeed gen xs).map (none :: ·)
  | some a :: xs => gen.eval.bind fun s =>
      (resampleList setSeed gen xs).map (some (setSeed a s) :: ·)

private lemma resampleList_length {α : Type} (setSeed : α → C.NfSecret → α)
    (gen : ProbComp C.NfSecret) (xs : List (Option α)) :
    ∀ ys ∈ (resampleList setSeed gen xs).support, ys.length = xs.length := by
  induction xs with
  | nil =>
    intro ys h
    supp_cases h [resampleList]
    rfl
  | cons o xs ih =>
    cases o with
    | none =>
      intro ys h
      supp_cases h [resampleList] with ⟨tl, htl, rfl⟩
      simp only [List.length_cons, ih tl htl]
    | some _ =>
      intro ys h
      supp_cases h [resampleList] with ⟨_, _, tl, htl, rfl⟩
      simp only [List.length_cons, ih tl htl]

private lemma resampleList_append_some {α : Type} (setSeed : α → C.NfSecret → α)
    (gen : ProbComp C.NfSecret) (xs : List (Option α)) (a : α) :
    resampleList setSeed gen (xs ++ [some a]) =
      gen.eval.bind fun s =>
        (resampleList setSeed gen xs).map fun ys => ys ++ [some (setSeed a s)] := by
  induction xs with
  | nil => simp only [List.nil_append, resampleList, PMF.pure_map]
  | cons o xs ih =>
    cases o with
    | none =>
      simp only [List.cons_append, resampleList, ih, PMF.map_bind, PMF.map_comp, Function.comp_def]
    | some _ =>
      simp only [List.cons_append, resampleList, ih, PMF.map_bind, PMF.map_comp, Function.comp_def]
      exact PMF.bind_comm _ _ _

private lemma resampleList_getElem?_none {α : Type} (setSeed : α → C.NfSecret → α)
    (gen : ProbComp C.NfSecret) {xs : List (Option α)} {i : ℕ} (h : xs[i]? = none) :
    ∀ ys ∈ (resampleList setSeed gen xs).support, ys[i]? = none := fun ys hys =>
  List.getElem?_eq_none ((resampleList_length setSeed gen xs ys hys).symm ▸
    List.getElem?_eq_none_iff.mp h)

private lemma resampleList_getElem?_some_none {α : Type} (setSeed : α → C.NfSecret → α)
    (gen : ProbComp C.NfSecret) :
    ∀ (xs : List (Option α)) (i : ℕ), xs[i]? = some none →
      ∀ ys ∈ (resampleList setSeed gen xs).support, ys[i]? = some none
  | [], _, h, _, _ => by cases h
  | none :: xs, 0, _, ys, hys => by
    supp_cases hys [resampleList]
    rfl
  | some _ :: _, 0, h, _, _ => by cases h
  | none :: xs, i + 1, h, ys, hys => by
    supp_cases hys [resampleList] with ⟨tl, htl, rfl⟩
    exact resampleList_getElem?_some_none setSeed gen xs i h tl htl
  | some _ :: xs, i + 1, h, ys, hys => by
    supp_cases hys [resampleList] with ⟨_, _, tl, htl, rfl⟩
    exact resampleList_getElem?_some_none setSeed gen xs i h tl htl

private lemma resampleList_split_some {α : Type} (setSeed : α → C.NfSecret → α)
    (gen : ProbComp C.NfSecret) :
    ∀ (xs : List (Option α)) (i : ℕ) (a : α), xs[i]? = some (some a) →
      resampleList setSeed gen xs =
        gen.eval.bind fun s => (resampleList setSeed gen (xs.set i none)).map
          fun ys => ys.set i (some (setSeed a s))
  | [], _, _, h => by cases h
  | none :: _, 0, _, h => by cases h
  | some _ :: xs, 0, a, h => by
    cases Option.some.inj (Option.some.inj h)
    simp only [resampleList, List.set_cons_zero, PMF.map_comp, Function.comp_def]
  | none :: xs, i + 1, a, h => by
    simp only [resampleList, List.set_cons_succ, resampleList_split_some setSeed gen xs i a h,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
  | some _ :: xs, i + 1, a, h => by
    simp only [resampleList, List.set_cons_succ, resampleList_split_some setSeed gen xs i a h,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact PMF.bind_comm _ _ _

private noncomputable def resampleSimState (cfg : ActConfig C) (st : ActChalBindSimState C) :
    PMF (ActChalBindSimState C) :=
  (resampleList (fun (ht : ActSimToken C) s => { ht with nfSec := s }) cfg.nfSecretGen
      st.tokens).bind fun toks =>
    (resampleList (fun (hps : ActSimPending C) s => { hps with nfSecNext := s }) cfg.nfSecretGen
      st.pendingSpends).map fun pends =>
      { st with tokens := toks, pendingSpends := pends }

private lemma resampleSimState_step_clientSpend [DecidableEq C.Com] (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (tid : ℕ) (chal : C.Challenge) (debit : ℕ) (st : ActChalBindSimState C) :
    (ProbComp.eval (((actChalBindSimExtHandler cfg dm pk sk (.clientSpend tid chal debit)).run
          st).run cfg.spendSys.simProve)).bind
        (fun x => (resampleSimState cfg x.2).map (x.1, ·)) =
      (resampleSimState cfg st).bind fun st' =>
        ProbComp.eval (((actChalBindHideHandler cfg dm pk sk (.clientSpend tid chal debit)).run
          st').run fun p => cfg.mint.com.toCommitmentScheme.commitment () (p.select true)) := by
  rcases hget : st.tokens[tid]? with _ | _ | ht
  · simp only [actChalBindSimExtHandler, hget, StateT.run, ProbOracleComp.run_pure, pmf_norm,
      resampleSimState]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun toks htoks =>
      Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
    simp only [actChalBindHideHandler, resampleList_getElem?_none _ _ hget toks htoks,
      ProbOracleComp.run_pure, pmf_norm]
  · simp only [actChalBindSimExtHandler, hget, StateT.run, ProbOracleComp.run_pure, pmf_norm,
      resampleSimState]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun toks htoks =>
      Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
    simp only [actChalBindHideHandler,
      resampleList_getElem?_some_none _ _ st.tokens tid hget toks htoks,
      ProbOracleComp.run_pure, pmf_norm]
  · have hlt : tid < st.tokens.length := lt_length_of_getElem?_eq_some hget
    cases hg : decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
        ht.t + ht.x - debit ≤ cfg.maxCredit)
    · simp only [actChalBindSimExtHandler, hget, hg, Bool.not_false, ↓reduceIte, StateT.run,
        ProbOracleComp.run_pure, pmf_norm, resampleSimState]
      rw [resampleList_split_some _ _ st.tokens tid ht hget]
      simp only [PMF.map, pmf_norm]
      refine congrArg _ (funext fun _ => Probability.PMF.bind_congr_on_support _ _ _
        fun toks htoks => Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => ?_)
      have hlen := List.length_set ▸ resampleList_length _ _ (st.tokens.set tid none) toks htoks
      simp only [actChalBindHideHandler, List.getElem?_set_self (hlen.symm ▸ hlt), hg,
        Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm]
    · simp only [actChalBindSimExtHandler, hget, hg, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, StateT.run, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, resampleSimState,
        resampleList_append_some, PMF.map, pmf_norm]
      rw [resampleList_split_some _ _ st.tokens tid ht hget]
      simp only [PMF.map, pmf_norm]
      refine congrArg _ (funext fun nfSec => ?_)
      pmf_hoist (resampleList _ cfg.nfSecretGen (st.tokens.set tid none))
      refine Probability.PMF.bind_congr_on_support _ _ _ fun toks htoks => ?_
      have hlen := List.length_set ▸ resampleList_length _ _ (st.tokens.set tid none) toks htoks
      have hself : (toks.set tid (some { ht with nfSec := nfSec }))[tid]? =
          some (some { ht with nfSec := nfSec }) := List.getElem?_set_self (hlen.symm ▸ hlt)
      have hreset : (toks.set tid (some { ht with nfSec := nfSec })).set tid none = toks := by
        rw [List.set_set, list_set_eq_self _ _ _ (resampleList_getElem?_some_none _ _
          (st.tokens.set tid none) tid (List.getElem?_set_self hlt) toks htoks)]
      pmf_hoist (resampleList _ cfg.nfSecretGen st.pendingSpends)
      refine Probability.PMF.bind_congr_on_support _ _ _ fun pends hpends => ?_
      have hplen := resampleList_length _ _ st.pendingSpends pends hpends
      simp only [actChalBindHideHandler, hself, hg, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
        ProbOracleComp.run_pure, Commitment.Scheme.commitment, BlindCom.toCommitmentScheme,
        MessagePair.select_true, hreset, hplen, pmf_norm]
      pmf_swap

private lemma resampleSimState_step_clientFinalize [DecidableEq C.Com] (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (psid : ℕ) (resp : ActSpendResponse C.Sig) (st : ActChalBindSimState C) :
    (ProbComp.eval (((actChalBindSimExtHandler cfg dm pk sk (.clientFinalize psid resp)).run
          st).run cfg.spendSys.simProve)).bind
        (fun x => (resampleSimState cfg x.2).map (x.1, ·)) =
      (resampleSimState cfg st).bind fun st' =>
        ProbComp.eval (((actChalBindHideHandler cfg dm pk sk (.clientFinalize psid resp)).run
          st').run fun p => cfg.mint.com.toCommitmentScheme.commitment () (p.select true)) := by
  cases hget : st.pendingSpends[psid]? with
  | none =>
    simp only [actChalBindSimExtHandler, hget, StateT.run, ProbOracleComp.run_pure, pmf_norm,
      resampleSimState]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun pends hpends => ?_
    simp only [actChalBindHideHandler, resampleList_getElem?_none _ _ hget pends hpends,
      ProbOracleComp.run_pure, pmf_norm]
  | some slot =>
    cases slot with
    | none =>
      simp only [actChalBindSimExtHandler, hget, StateT.run, ProbOracleComp.run_pure, pmf_norm,
        resampleSimState]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
        Probability.PMF.bind_congr_on_support _ _ _ fun pends hpends => ?_
      simp only [actChalBindHideHandler,
        resampleList_getElem?_some_none _ _ st.pendingSpends psid hget pends hpends,
        ProbOracleComp.run_pure, pmf_norm]
    | some hps =>
      have hlt : psid < st.pendingSpends.length := lt_length_of_getElem?_eq_some hget
      cases hc : decide (resp.refund ≤ cfg.maxCredit) &&
          cfg.mint.sig.verify pk (cfg.mint.tag hps.cNext ⟨false, resp.refund, hps.ctxIss⟩)
            resp.sig
      · simp only [actChalBindSimExtHandler, hget, hc, Bool.false_eq_true, ↓reduceIte, StateT.run,
          ProbOracleComp.run_pure, pmf_norm, resampleSimState]
        rw [resampleList_split_some _ _ st.pendingSpends psid hps hget]
        simp only [PMF.map, pmf_norm]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
          congrArg _ (funext fun _ => Probability.PMF.bind_congr_on_support _ _ _
            fun pends hpends => ?_)
        have hlen :=
          List.length_set ▸ resampleList_length _ _ (st.pendingSpends.set psid none) pends hpends
        simp only [actChalBindHideHandler, List.getElem?_set_self (hlen.symm ▸ hlt), hc,
          Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm]
      · simp only [actChalBindSimExtHandler, hget, hc, ↓reduceIte, StateT.run,
          ProbOracleComp.run_pure, resampleSimState, resampleList_append_some, PMF.map, pmf_norm]
        rw [resampleList_split_some _ _ st.pendingSpends psid hps hget]
        simp only [PMF.map, pmf_norm]
        rw [PMF.bind_comm cfg.nfSecretGen.eval]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun toks htoks => ?_
        have htlen := resampleList_length _ _ st.tokens toks htoks
        refine congrArg _ (funext fun s => Probability.PMF.bind_congr_on_support _ _ _
          fun pends hpends => ?_)
        have hplen :=
          List.length_set ▸ resampleList_length _ _ (st.pendingSpends.set psid none) pends hpends
        have hself : (pends.set psid (some { hps with nfSecNext := s }))[psid]? =
            some (some { hps with nfSecNext := s }) := List.getElem?_set_self (hplen.symm ▸ hlt)
        have hreset : (pends.set psid (some { hps with nfSecNext := s })).set psid none =
            pends := by
          have hnone := resampleList_getElem?_some_none _ _ (st.pendingSpends.set psid none) psid
            (List.getElem?_set_self hlt) pends hpends
          rw [List.set_set, list_set_eq_self _ _ _ hnone]
        simp only [actChalBindHideHandler, hself, hc, ↓reduceIte, ProbOracleComp.run_pure, htlen,
          hreset, pmf_norm]

private lemma resampleSimState_step [DecidableEq C.Com] (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) (st : ActChalBindSimState C) :
    (ProbComp.eval (((actChalBindSimExtHandler cfg dm pk sk q).run st).run
          cfg.spendSys.simProve)).bind
        (fun x => (resampleSimState cfg x.2).map (x.1, ·)) =
      (resampleSimState cfg st).bind fun st' =>
        ProbComp.eval (((actChalBindHideHandler cfg dm pk sk q).run st').run
          fun p => cfg.mint.com.toCommitmentScheme.commitment () (p.select true)) := by
  cases q with
  | clientSpend tid chal debit =>
    exact resampleSimState_step_clientSpend cfg dm pk sk tid chal debit st
  | clientFinalize psid resp =>
    exact resampleSimState_step_clientFinalize cfg dm pk sk psid resp st
  | clientIssue c₀ ctxIss =>
    dsimp only [actChalBindSimExtHandler, actChalBindHideHandler, StateT.run]
    cases decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀
    · simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, PMF.map, pmf_norm]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, ProbOracleComp.run_query, Commitment.Scheme.commitment,
        BlindCom.toCommitmentScheme, MessagePair.select_true, pmf_norm]
      pmf_hoist cfg.mint.com.openSample.eval
      refine congrArg _ (funext fun r => ?_)
      pmf_hoist (cfg.mint.issueProof.simProve _).eval
      refine congrArg _ (funext fun pf => ?_)
      cases cfg.mint.issueProof.verify ⟨ctxIss, c₀, cfg.mint.com.eval dm r⟩ pf
      · simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, PMF.map, pmf_norm,
          PMF.bind_const]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
          ProbOracleComp.run_sample, pmf_norm]
        pmf_hoist (cfg.mint.sig.sign sk _).eval
        refine congrArg _ (funext fun σ => ?_)
        cases cfg.mint.sig.verify pk (cfg.mint.tag (cfg.mint.com.eval dm r)
            (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ
        · simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, PMF.map, pmf_norm,
            PMF.bind_const]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure,
            resampleSimState, resampleList_append_some, PMF.map, pmf_norm]
          pmf_hoist (resampleList _ cfg.nfSecretGen st.tokens)
          refine Probability.PMF.bind_congr_on_support _ _ _ fun toks htoks => ?_
          rw [resampleList_length _ _ st.tokens toks htoks]
          pmf_swap
  | issue req c₀ ctxIss =>
    dsimp only [actChalBindSimExtHandler, actChalBindHideHandler, StateT.run]
    cases decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit) && actValidInitCredit cfg c₀ &&
        cfg.mint.issueProof.verify ⟨ctxIss, c₀, req.c⟩ req.proof
    · simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, PMF.map, pmf_norm]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, ProbOracleComp.run_pure, PMF.map, pmf_norm]
      pmf_swap
  | spend req ctxIss chal =>
    dsimp only [actChalBindSimExtHandler, actChalBindHideHandler, StateT.run]
    cases decide (req.debit ≤ cfg.maxCredit) &&
        cfg.spendSys.verify ⟨pk, ctxIss, chal, req.nf, req.debit, req.cNext⟩ req.proof <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, resampleSimState,
        PMF.map, pmf_norm]
  | refund rid amount =>
    dsimp only [actChalBindSimExtHandler, actChalBindHideHandler, StateT.run]
    rcases hget : st.pendingRef[rid]? with _ | _ | refSt
    · simp only [resampleSimState, hget, ProbOracleComp.run_pure, PMF.map, pmf_norm]
    · simp only [resampleSimState, hget, ProbOracleComp.run_pure, PMF.map, pmf_norm]
    · cases decide (amount ≤ cfg.maxCredit)
      · simp only [resampleSimState, hget, Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure,
          PMF.map, pmf_norm]
      · simp only [resampleSimState, hget, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure, PMF.map,
          pmf_norm]
        pmf_swap

/-- Exact `PMF` equality between the right world (`b = true`) of `Commitment.multiCommitExperiment`
on `actChalBindHideProg` and the lazy-nullifier simulated execution `actChalBindSimExtHandler` run
against `cfg.spendSys.simProve`. -/
theorem eval_actChalBindHide_true_eq_simExt_sim [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode) (dummyNfSec : C.NfSecret)
    (dummyCtx : C.Context) (A : ACT.ChalBindAdversary (actTypes C)) :
    ProbComp.eval (Commitment.multiCommitExperiment cfg.mint.com.toCommitmentScheme
        (fun _ => actChalBindHideProg cfg mode dummyNfSec dummyCtx A) true) =
      ProbComp.eval (do
        let (pk, sk) ← cfg.mint.sig.keyGen
        let vk? : Option C.PK := match mode with | .pub => some pk | .priv => none
        let (out, st) ←
          ((simulateState (actChalBindSimExtHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩ pk sk)
            (A pk vk?)).run ⟨[], [], [], [], []⟩).run cfg.spendSys.simProve
        return decide (out.req.debit ≤ cfg.maxCredit) &&
          cfg.spendSys.verify ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
            out.req.proof &&
          decide (out.req.nf ∈ st.honestNullifiers ∧
            (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
              st.logged)) := by
  have hkg : cfg.mint.com.toCommitmentScheme.keyGen = pure () := rfl
  simp only [Commitment.multiCommitExperiment, hkg, actChalBindHideProg,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
    ProbOracleComp.run_simulateState, ProbOracleComp.eval_runState, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun kp _ => ?_
  have hsim := ProbOracleComp.runWith_simulation
    (fun q st => ProbComp.eval (((actChalBindSimExtHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩
      kp.1 kp.2 q).run st).run cfg.spendSys.simProve))
    (fun q st => ProbComp.eval (((actChalBindHideHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩
      kp.1 kp.2 q).run st).run fun p =>
        cfg.mint.com.toCommitmentScheme.commitment () (p.select true)))
    (resampleSimState cfg) (resampleSimState_step cfg ⟨dummyNfSec, dummyCtx, 0⟩ kp.1 kp.2)
    (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
    ⟨[], [], [], [], []⟩
  have hinit : resampleSimState cfg ⟨[], [], [], [], []⟩ = PMF.pure ⟨[], [], [], [], []⟩ := by
    simp only [resampleSimState, resampleList, PMF.pure_bind, PMF.pure_map]
  rw [hinit, PMF.pure_bind] at hsim
  have hmap := congrArg (PMF.map fun ⟨out, st⟩ => decide (out.req.debit ≤ cfg.maxCredit) &&
      cfg.spendSys.verify ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
        out.req.proof &&
      decide (out.req.nf ∈ st.honestNullifiers ∧
        (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
          st.logged)) hsim
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind] at hmap
  refine hmap.symm.trans ?_
  refine congrArg _ (funext fun ⟨_, _⟩ => ?_)
  refine (Probability.PMF.bind_congr_on_support (resampleSimState cfg _) _ (fun _ => PMF.pure _)
    fun _ hs => ?_).trans (PMF.bind_const _ _)
  supp_cases hs [resampleSimState]
  rfl

/-! ### 3. Sim-Ext and one-way `deriveNf` decomposition on `G₂'` -/

private def actSimExtLogO (cfg : ActConfig C) :
    ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      StateT (List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof))
        ProbComp C.SpendProof :=
  fun q log => (fun pf => (pf, log ++ [(q, pf)])) <$> cfg.spendSys.simProve q

private noncomputable def actSimExtJointOracle (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C))
    (st : ActChalBindSimState C ×
      List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof)) :
    PMF (ACT.chalBindReply (actTypes C) q ×
      (ActChalBindSimState C ×
        List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof))) :=
  (ProbComp.eval (((actChalBindSimExtHandler cfg dm pk sk q st.1).runState
    (actSimExtLogO cfg)).run st.2)).map
    fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')

private lemma actSimExtJoint_pure (cfg : ActConfig C) {α : Type}
    (x : α × ActChalBindSimState C)
    (l : List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof)) :
    (ProbComp.eval (((pure x : ProbOracleComp _ _).runState
        (actSimExtLogO cfg)).run l)).map
        (fun ⟨⟨a, s'⟩, t'⟩ => (a, s', t')) = PMF.pure (x.1, x.2, l) := by
  simp only [ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm]

private lemma actSimExtJoint_sample (cfg : ActConfig C) {α β : Type}
    (p : ProbComp β) (f : β → α × ActChalBindSimState C)
    (l : List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof)) :
    (ProbComp.eval (((ProbOracleComp.sample p >>= fun b =>
          (pure (f b) : ProbOracleComp _ _)).runState
        (actSimExtLogO cfg)).run l)).map
        (fun ⟨⟨a, s'⟩, t'⟩ => (a, s', t')) =
      p.eval.map fun b => ((f b).1, (f b).2, l) := by
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure, PMF.map,
    pmf_norm]

private lemma actSimExtJointOracle_proj (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context)
    (pk : C.PK) (sk : C.SK) (q : ACT.ChalBindQuery (actTypes C))
    (st : ActChalBindSimState C ×
      List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof)) :
    (actSimExtJointOracle cfg dm pk sk q st).map (fun ⟨a, s, _⟩ => (a, s)) =
      ProbComp.eval (((actChalBindSimExtHandler cfg dm pk sk q).run st.1).run
        cfg.spendSys.simProve) := by
  dsimp only [actSimExtJointOracle]
  rw [PMF.map_comp,
    show ((fun x : ACT.chalBindReply (actTypes C) q × ActChalBindSimState C ×
        List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof) =>
        (x.1, x.2.1)) ∘ fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')) = Prod.fst from rfl,
    ProbOracleComp.eval_runState, ProbOracleComp.eval_run, ← OracleComp.evalWith_eq_interpret]
  have h := ProbOracleComp.runWith_map_fst_of_invariant
    (fun q' l => (actSimExtLogO cfg q' l).eval)
    (fun q' (_ : Unit) => (cfg.spendSys.simProve q').eval.map (·, ()))
    (fun _ => ()) (fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun q' _ _ => by simp only [actSimExtLogO, ProbComp.eval_map, PMF.map_comp, Function.comp_def])
    (actChalBindSimExtHandler cfg dm pk sk q st.1) st.2 trivial
  rw [h, ProbOracleComp.runWith_memoryless, PMF.map_comp,
    show (Prod.fst ∘ fun a => (a, ())) = id from rfl, PMF.map_id]
  rfl

private lemma actSimExtJoint_log_inv_clientIssue (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK) (c₀ : ℕ) (ctxIss : C.Context)
    (s : ActChalBindSimState C)
    (l : List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof))
    (hinv : ∀ x ∈ l.map Prod.fst,
      (⟨x.nf, x.ctxIss, x.chal, x.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∈ s.logged)
    (a : ACT.chalBindReply (actTypes C) (.clientIssue c₀ ctxIss))
    (st' : ActChalBindSimState C ×
      List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof))
    (hstep : (a, st') ∈
      (actSimExtJointOracle cfg dm pk sk (.clientIssue c₀ ctxIss) (s, l)).support) :
    ∀ x ∈ st'.2.map Prod.fst,
      (⟨x.nf, x.ctxIss, x.chal, x.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∈ st'.1.logged := by
  dsimp only [actSimExtJointOracle, actChalBindSimExtHandler] at hstep
  split at hstep
  · supp_cases hstep [actSimExtJoint_pure]
    exact hinv
  · supp_cases hstep with ⟨⟨⟨a', s₁⟩, l₁⟩, hstep, rfl, rfl⟩
    supp_cases hstep [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      StateT.run_bind, StateT.run_lift, pmf_norm] with ⟨r, _, pf, _, hstep⟩
    cases hv : cfg.mint.issueProof.verify ⟨ctxIss, c₀, cfg.mint.com.eval dm r⟩ pf
    · simp only [hv, Bool.not_false, ↓reduceIte] at hstep
      supp_cases hstep [ProbOracleComp.runState_pure, StateT.run_pure]
      exact hinv
    · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      supp_cases hstep [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
        StateT.run_bind, StateT.run_lift, pmf_norm] with ⟨σ, _, hstep⟩
      cases hs : cfg.mint.sig.verify pk (cfg.mint.tag (cfg.mint.com.eval dm r)
          (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ <;>
        simp only [hs, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep <;>
        supp_cases hstep [ProbOracleComp.runState_pure, StateT.run_pure] <;> exact hinv

private lemma actSimExtJoint_log_inv (cfg : ActConfig C) (dm : ActComMsg C.NfSecret C.Context)
    (pk : C.PK) (sk : C.SK) (q : ACT.ChalBindQuery (actTypes C))
    (st : ActChalBindSimState C ×
      List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof))
    (hinv : ∀ s ∈ st.2.map Prod.fst,
      (⟨s.nf, s.ctxIss, s.chal, s.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∈ st.1.logged)
    (a : ACT.chalBindReply (actTypes C) q)
    (st' : ActChalBindSimState C ×
      List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof))
    (hstep : (a, st') ∈ (actSimExtJointOracle cfg dm pk sk q st).support) :
    ∀ s ∈ st'.2.map Prod.fst,
      (⟨s.nf, s.ctxIss, s.chal, s.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∈ st'.1.logged := by
  rcases st with ⟨s, l⟩
  cases q with
  | clientIssue c₀ ctxIss =>
    exact actSimExtJoint_log_inv_clientIssue cfg dm pk sk c₀ ctxIss s l hinv a st' hstep
  | issue _ _ _ =>
    dsimp only [actSimExtJointOracle, actChalBindSimExtHandler] at hstep
    split at hstep
    · supp_cases hstep [actSimExtJoint_pure]
      exact hinv
    · supp_cases hstep [actSimExtJoint_sample]
      exact hinv
  | spend _ _ _ =>
    dsimp only [actSimExtJointOracle, actChalBindSimExtHandler] at hstep
    split at hstep <;> supp_cases hstep [actSimExtJoint_pure] <;> exact hinv
  | refund rid _ =>
    dsimp only [actSimExtJointOracle, actChalBindSimExtHandler] at hstep
    rcases hget : s.pendingRef[rid]? with _ | _ | _ <;> simp only [hget] at hstep
    · supp_cases hstep [actSimExtJoint_pure]
      exact hinv
    · supp_cases hstep [actSimExtJoint_pure]
      exact hinv
    · split at hstep
      · supp_cases hstep [actSimExtJoint_pure]
        exact hinv
      · supp_cases hstep [actSimExtJoint_sample]
        exact hinv
  | clientSpend tid chal debit =>
    dsimp only [actSimExtJointOracle, actChalBindSimExtHandler] at hstep
    rcases hget : s.tokens[tid]? with _ | _ | ht <;> simp only [hget] at hstep
    · supp_cases hstep [actSimExtJoint_pure]
      exact hinv
    · supp_cases hstep [actSimExtJoint_pure]
      exact hinv
    · split at hstep
      · supp_cases hstep [actSimExtJoint_pure]
        exact hinv
      · supp_cases hstep with ⟨⟨⟨a', s₁⟩, l₁⟩, hstep, rfl, rfl⟩
        supp_cases hstep [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
          ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
          StateT.run_lift, StateT.run_pure, pmf_norm] with ⟨_, _, _, _, w, hw, ⟨_, rfl⟩, rfl⟩
        supp_cases hw [actSimExtLogO, StateT.run] with ⟨_, _, rfl⟩
        intro s' hs'
        simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hs'
        rcases hs' with h1 | rfl
        · exact List.mem_cons_of_mem _ (hinv s' h1)
        · exact List.mem_cons_self
  | clientFinalize psid _ =>
    dsimp only [actSimExtJointOracle, actChalBindSimExtHandler] at hstep
    rcases hget : s.pendingSpends[psid]? with _ | _ | _ <;> simp only [hget] at hstep
    · supp_cases hstep [actSimExtJoint_pure]
      exact hinv
    · supp_cases hstep [actSimExtJoint_pure]
      exact hinv
    · split at hstep <;> supp_cases hstep [actSimExtJoint_pure] <;> exact hinv

private lemma actSimExt_honestNullifiers_unchanged (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) (hne : ∀ tid chal debit, q ≠ .clientSpend tid chal debit)
    (s : ActChalBindSimState C) (ans : ACT.chalBindReply (actTypes C) q)
    (s' : ActChalBindSimState C)
    (hstep : (ans, s') ∈ (ProbComp.eval
      (((actChalBindSimExtHandler cfg dm pk sk q).run s).run cfg.spendSys.simProve)).support) :
    s'.honestNullifiers = s.honestNullifiers := by
  cases q with
  | clientSpend tid chal debit => exact (hne tid chal debit rfl).elim
  | issue _ _ _ =>
    dsimp only [actChalBindSimExtHandler, StateT.run] at hstep
    split at hstep
    · supp_cases hstep [ProbOracleComp.run_pure]
      rfl
    · supp_cases hstep [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure]
      rfl
  | spend _ _ _ =>
    dsimp only [actChalBindSimExtHandler, StateT.run] at hstep
    split at hstep <;> supp_cases hstep [ProbOracleComp.run_pure] <;> rfl
  | refund _ _ =>
    dsimp only [actChalBindSimExtHandler, StateT.run] at hstep
    split at hstep
    · split at hstep
      · supp_cases hstep [ProbOracleComp.run_pure]
        rfl
      · supp_cases hstep [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
          ProbOracleComp.run_pure]
        rfl
    · supp_cases hstep [ProbOracleComp.run_pure]
      rfl
  | clientIssue c₀ ctxIss =>
    dsimp only [actChalBindSimExtHandler, StateT.run] at hstep
    split at hstep
    · supp_cases hstep [ProbOracleComp.run_pure]
      rfl
    · supp_cases hstep [ProbOracleComp.run_bind, ProbOracleComp.run_sample] with
        ⟨r, _, pf, _, hstep⟩
      cases hv : cfg.mint.issueProof.verify ⟨ctxIss, c₀, cfg.mint.com.eval dm r⟩ pf
      · simp only [hv, Bool.not_false, ↓reduceIte] at hstep
        supp_cases hstep [ProbOracleComp.run_pure]
        rfl
      · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        supp_cases hstep [ProbOracleComp.run_bind, ProbOracleComp.run_sample] with ⟨σ, _, hstep⟩
        cases hs : cfg.mint.sig.verify pk (cfg.mint.tag (cfg.mint.com.eval dm r)
            (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ <;>
          simp only [hs, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep <;>
          supp_cases hstep [ProbOracleComp.run_pure] <;> rfl
  | clientFinalize _ _ =>
    dsimp only [actChalBindSimExtHandler, StateT.run] at hstep
    split at hstep
    · split at hstep <;> supp_cases hstep [ProbOracleComp.run_pure] <;> rfl
    · supp_cases hstep [ProbOracleComp.run_pure]
      rfl

private lemma actSimExt_honestNullifiers_step (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    (q : ACT.ChalBindQuery (actTypes C)) (s : ActChalBindSimState C)
    (ans : ACT.chalBindReply (actTypes C) q) (s' : ActChalBindSimState C)
    (hstep : (ans, s') ∈ (ProbComp.eval
      (((actChalBindSimExtHandler cfg dm pk sk q).run s).run cfg.spendSys.simProve)).support) :
    s'.honestNullifiers.length ≤ s.honestNullifiers.length + 1 := by
  cases q with
  | clientSpend _ _ _ =>
    dsimp only [actChalBindSimExtHandler, StateT.run] at hstep
    split at hstep
    · split at hstep
      · supp_cases hstep [ProbOracleComp.run_pure]; omega
      · supp_cases hstep [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
          ProbOracleComp.run_query, ProbOracleComp.run_pure]
        simp only [List.length_cons, le_refl]
    · supp_cases hstep [ProbOracleComp.run_pure]; omega
  | issue _ _ _ | spend _ _ _ | refund _ _ | clientIssue _ _ | clientFinalize _ _ =>
    rw [actSimExt_honestNullifiers_unchanged cfg dm pk sk _
      (fun _ _ _ h => by cases h) s ans s' hstep]
    omega

private lemma actSimExt_honestNullifiers_len_le (cfg : ActConfig C)
    (dm : ActComMsg C.NfSecret C.Context) (pk : C.PK) (sk : C.SK)
    {Q : ℕ}
    {prog : ProbOracleComp (ACT.chalBindReply (actTypes C)) (ACT.ChalBindOutput (actTypes C))}
    (hQ : prog.IsQueryBounded Q) {out : ACT.ChalBindOutput (actTypes C)}
    {st : ActChalBindSimState C}
    (hmem : (out, st) ∈ (ProbOracleComp.runWith
      (fun q s => ProbComp.eval (((actChalBindSimExtHandler cfg dm pk sk q).run s).run
        cfg.spendSys.simProve)) prog ⟨[], [], [], [], []⟩).support) :
    st.honestNullifiers.length ≤ Q := by
  rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
  have h := hQ.run_interpret_invariant
    (fun q s => ProbComp.eval (((actChalBindSimExtHandler cfg dm pk sk q).run s).run
      cfg.spendSys.simProve))
    (fun rem s => s.honestNullifiers.length + rem ≤ Q)
    (fun _ _ hr => by omega)
    (fun rem q s hrem ans s' hstep => by
      have hlen := actSimExt_honestNullifiers_step cfg dm pk sk q s ans s' hstep
      omega)
    (by simp only [List.length_nil, zero_add, le_refl]) out st hmem
  omega

private def actChalBindInvOracle (cfg : ActConfig C) (dummyNfSec : C.NfSecret)
    (dummyCtx : C.Context) (pk : C.PK) (sk : C.SK) (jVal : ℕ) (nfStar : C.Nullifier)
    (qry : ACT.ChalBindQuery (actTypes C)) :
    StateT (ActChalBindSimState C) ProbComp (ACT.chalBindReply (actTypes C) qry) := fun st =>
  match qry with
  | .clientSpend tid chal debit =>
    match st.tokens[tid]? with
    | some (some ht) =>
      if !decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
          ht.t + ht.x - debit ≤ cfg.maxCredit) then pure (none, st)
      else do
        let nf ← if st.honestNullifiers.length = jVal then pure nfStar
                 else cfg.deriveNf <$> cfg.nfSecretGen
        let rNext ← cfg.mint.com.openSample
        let tNext := ht.t + ht.x - debit
        let cNext := cfg.mint.com.eval ⟨dummyNfSec, dummyCtx, 0⟩ rNext
        let pf ← cfg.spendSys.simProve ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
        let psid := st.pendingSpends.length
        return (some (psid, ⟨nf, debit, cNext, pf⟩),
          { st with
            tokens := st.tokens.set tid none
            pendingSpends := st.pendingSpends ++ [some ⟨0, ht.ctxIss, dummyNfSec, tNext, cNext⟩]
            honestNullifiers := nf :: st.honestNullifiers
            logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: st.logged })
    | _ => pure (none, st)
  | other =>
    ((actChalBindSimExtHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩ pk sk other).run st).run
      cfg.spendSys.simProve

private lemma actChalBind_presample_step (cfg : ActConfig C)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (pk : C.PK) (sk : C.SK)
    (jVal : ℕ) (q : ACT.ChalBindQuery (actTypes C)) (st : ActChalBindSimState C) :
    let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
    let dNf : PMF C.Nullifier := (cfg.deriveNf <$> cfg.nfSecretGen).eval
    let read : ActChalBindSimState C → Option C.Nullifier :=
      fun s => s.honestNullifiers.reverse[jVal]?
    (ProbComp.eval (((actChalBindSimExtHandler cfg dm pk sk q).run st).run
          cfg.spendSys.simProve)).bind
        (fun x => (ProbOracleComp.presampleRelate dNf read x.2).map (x.1, ·)) =
      (ProbOracleComp.presampleRelate dNf read st).bind fun p =>
        (ProbComp.eval (actChalBindInvOracle cfg dummyNfSec dummyCtx pk sk jVal p.2 q p.1)).map
          fun x => (x.1, (x.2, p.2)) := by
  intro dm dNf read
  cases q with
  | clientSpend tid chal debit =>
    rcases hget : st.tokens[tid]? with _ | _ | ht
    · simp only [actChalBindSimExtHandler, hget, StateT.run, ProbOracleComp.run_pure,
        ProbComp.eval_pure]
      exact ProbOracleComp.presample_pure_step rfl fun _ => by
        simp only [actChalBindInvOracle, hget, ProbComp.eval_pure, PMF.pure_map]
    · simp only [actChalBindSimExtHandler, hget, StateT.run, ProbOracleComp.run_pure,
        ProbComp.eval_pure]
      exact ProbOracleComp.presample_pure_step rfl fun _ => by
        simp only [actChalBindInvOracle, hget, ProbComp.eval_pure, PMF.pure_map]
    · cases hg : decide (debit ≤ cfg.maxCredit ∧ debit ≤ ht.t + ht.x ∧
          ht.t + ht.x - debit ≤ cfg.maxCredit)
      · simp only [actChalBindSimExtHandler, hget, hg, Bool.not_false, ↓reduceIte, StateT.run,
          ProbOracleComp.run_pure, ProbComp.eval_pure]
        exact ProbOracleComp.presample_pure_step rfl fun _ => by
          simp only [actChalBindInvOracle, hget, hg, Bool.not_false, ↓reduceIte,
            ProbComp.eval_pure, PMF.pure_map]
      · by_cases hlen : st.honestNullifiers.length = jVal
        · have hnone : read st = none := by
            simp only [read, List.getElem?_eq_none_iff, List.length_reverse, hlen, le_refl]
          have hidx : st.honestNullifiers.reverse.length ≤ jVal := by
            rw [List.length_reverse]; exact le_of_eq hlen
          simp only [actChalBindSimExtHandler, hget, hg, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, StateT.run, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
            ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbOracleComp.presampleRelate,
            hnone, actChalBindInvOracle, hlen, dNf, dm, ProbComp.eval_map, PMF.map, pmf_norm]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            congrArg _ (funext fun _ => ?_)))
          simp only [read, List.reverse_cons, List.getElem?_append_right hidx,
            List.length_reverse, hlen, Nat.sub_self, List.getElem?_cons_zero, PMF.pure_bind]
        · refine ProbOracleComp.presample_indep_step _ (fun _ _ hm => ?_) (fun _ => ?_)
          · supp_cases hm [actChalBindSimExtHandler, hget, hg, Bool.not_true, Bool.false_eq_true,
              StateT.run, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
              ProbOracleComp.run_query, ProbOracleComp.run_pure] with
              ⟨nfSec, _, _, _, _, _, rfl, rfl⟩
            simp only [read, List.reverse_cons]
            rcases lt_or_gt_of_ne hlen with hlt | hgt
            · have h1 : (st.honestNullifiers.reverse ++ [cfg.deriveNf nfSec]).length ≤ jVal := by
                simp only [List.length_append, List.length_reverse, List.length_singleton]; omega
              have h2 : st.honestNullifiers.reverse.length ≤ jVal := by
                simp only [List.length_reverse]; omega
              rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
            · rw [List.getElem?_append_left (by simp only [List.length_reverse]; exact hgt)]
          · simp only [actChalBindInvOracle, actChalBindSimExtHandler, hget, hg, hlen,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run, ProbOracleComp.run_bind,
              ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbOracleComp.run_pure,
              dm, ProbComp.eval_map, PMF.map, pmf_norm]
  | issue _ _ _ | spend _ _ _ | refund _ _ | clientIssue _ _ | clientFinalize _ _ =>
    refine ProbOracleComp.presample_indep_step _ (fun a s' hm => ?_) (fun _ => rfl)
    have hnf := actSimExt_honestNullifiers_unchanged cfg dm pk sk _
      (fun _ _ _ h => by cases h) st a s' hm
    simp only [read, hnf]

private lemma actChalBind_presample_slot (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) (kp : C.PK × C.SK) (jVal : ℕ) :
    let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
    let vk? : Option C.PK := match mode with | .pub => some kp.1 | .priv => none
    let evalOut (out : ACT.ChalBindOutput (actTypes C)) : C.Nullifier :=
      cfg.deriveNf (match spendExtract
          ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
          out.req.proof with
        | some w => w.nfSec | none => dummyNfSec)
    (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (((actChalBindSimExtHandler cfg dm kp.1 kp.2 q).run s).run
          cfg.spendSys.simProve)) (A kp.1 vk?) ⟨[], [], [], [], []⟩).bind
      (fun ⟨out, st⟩ =>
        (ProbOracleComp.presampleRelate (cfg.deriveNf <$> cfg.nfSecretGen).eval
          (fun s => s.honestNullifiers.reverse[jVal]?) st).map fun p => (evalOut out, p.2)) =
      cfg.nfSecretGen.eval.bind fun nfSecStar =>
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval (actChalBindInvOracle cfg dummyNfSec dummyCtx kp.1 kp.2
            jVal (cfg.deriveNf nfSecStar) q s)) (A kp.1 vk?) ⟨[], [], [], [], []⟩).map
          fun ⟨out, _⟩ => (evalOut out, cfg.deriveNf nfSecStar) := by
  intro dm vk? evalOut
  have hsim := ProbOracleComp.runWith_simulation
    (fun q s => ProbComp.eval (((actChalBindSimExtHandler cfg dm kp.1 kp.2 q).run s).run
      cfg.spendSys.simProve))
    (fun q p => (ProbComp.eval (actChalBindInvOracle cfg dummyNfSec dummyCtx kp.1 kp.2 jVal
      p.2 q p.1)).map fun x => (x.1, (x.2, p.2)))
    (ProbOracleComp.presampleRelate (cfg.deriveNf <$> cfg.nfSecretGen).eval
      fun s => s.honestNullifiers.reverse[jVal]?)
    (actChalBind_presample_step cfg dummyNfSec dummyCtx kp.1 kp.2 jVal)
    (A kp.1 vk?) ⟨[], [], [], [], []⟩
  have hinit : ProbOracleComp.presampleRelate (cfg.deriveNf <$> cfg.nfSecretGen).eval
      (fun s : ActChalBindSimState C => s.honestNullifiers.reverse[jVal]?)
      ⟨[], [], [], [], []⟩ =
      (cfg.deriveNf <$> cfg.nfSecretGen).eval.map (⟨[], [], [], [], []⟩, ·) := by
    simp only [ProbOracleComp.presampleRelate, List.reverse_nil, List.getElem?_nil]
  rw [hinit, PMF.bind_map] at hsim
  have hmap := congrArg (PMF.map fun x => (evalOut x.1, x.2.2)) hsim
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, ProbComp.eval_map, PMF.bind_map] at hmap
  rw [ProbComp.eval_map, hmap]
  refine congrArg _ (funext fun nfSecStar => ?_)
  rw [← ProbOracleComp.runWith_map_state
    (fun q s => ProbComp.eval (actChalBindInvOracle cfg dummyNfSec dummyCtx kp.1 kp.2 jVal
      (cfg.deriveNf nfSecStar) q s))
    (fun q p => (ProbComp.eval (actChalBindInvOracle cfg dummyNfSec dummyCtx kp.1 kp.2 jVal
      p.2 q p.1)).map fun x => (x.1, (x.2, p.2)))
    (·, cfg.deriveNf nfSecStar) (fun _ _ => rfl)]
  simp only [PMF.map_comp, Function.comp_def]

private noncomputable def actChalBindSimRun (cfg : ActConfig C) (mode : ACT.VerifiabilityMode)
    (dummyNfSec : C.NfSecret) (dummyCtx : C.Context) (A : ACT.ChalBindAdversary (actTypes C)) :
    PMF ((C.PK × C.SK) × (ACT.ChalBindOutput (actTypes C) × ActChalBindSimState C)) :=
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  cfg.mint.sig.keyGen.eval.bind fun kp =>
    (ProbOracleComp.runWith
      (fun q s => ProbComp.eval (((actChalBindSimExtHandler cfg dm kp.1 kp.2 q).run s).run
        cfg.spendSys.simProve))
      (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
      ⟨[], [], [], [], []⟩).map (kp, ·)

private lemma succProb_simExt_fail_le
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode) (dummyNfSec : C.NfSecret)
    (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) :
    Game.succProbability ((actChalBindSimRun cfg mode dummyNfSec dummyCtx A).map
        fun ⟨⟨pk, _⟩, out, st⟩ =>
          let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
            ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
          decide (out.req.debit ≤ cfg.maxCredit) && cfg.spendSys.verify stmt out.req.proof &&
            decide (out.req.nf ∈ st.honestNullifiers ∧
              (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
                st.logged) &&
            match spendExtract stmt out.req.proof with
            | none => true
            | some w => !@decide (cfg.spendSys.rel stmt w) (Classical.propDecidable _)) ≤
      Experiment.succProbability (simExtractFailExperiment cfg.spendSys spendExtract
        (actChalBindSimExtAdv cfg mode dummyNfSec dummyCtx A)) := by
  let dm : ActComMsg C.NfSecret C.Context := ⟨dummyNfSec, dummyCtx, 0⟩
  refine Game.succProbability_mono ?_
  simp only [simExtractFailExperiment, actChalBindSimExtAdv, actChalBindSimRun,
    ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    StateT.run_bind, StateT.run_lift, ProbOracleComp.runState_simulateState,
    ProbOracleComp.eval_runState, PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun kp _ => ?_
  have hproj := ProbOracleComp.runWith_map_state (actSimExtJointOracle cfg dm kp.1 kp.2)
    (fun q s => ProbComp.eval (((actChalBindSimExtHandler cfg dm kp.1 kp.2 q).run s).run
      cfg.spendSys.simProve))
    Prod.fst (actSimExtJointOracle_proj cfg dm kp.1 kp.2)
    (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
    (⟨[], [], [], [], []⟩, [])
  have hrunEq : (fun q (st : ActChalBindSimState C ×
        List (ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com × C.SpendProof)) =>
      PMF.map (fun ⟨⟨a, s'⟩, t'⟩ => (a, s', t'))
        (ProbOracleComp.runWith
          (fun q' l => PMF.map (fun r => (r, l ++ [(q', r)])) (cfg.spendSys.simProve q').eval)
          ((actChalBindSimExtHandler cfg dm kp.1 kp.2 q).run st.1) st.2)) =
      actSimExtJointOracle cfg dm kp.1 kp.2 := by
    funext q st
    simp only [actSimExtJointOracle, actSimExtLogO, ProbOracleComp.eval_runState, ProbComp.eval_map]
    rfl
  rw [hrunEq, ← hproj]
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨out, st, log⟩ hmem => ?_
  have hlogInv := ProbOracleComp.runWith_invariant (actSimExtJointOracle cfg dm kp.1 kp.2)
    (fun p => ∀ s ∈ p.2.map Prod.fst,
      (⟨s.nf, s.ctxIss, s.chal, s.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∈ p.1.logged)
    (actSimExtJoint_log_inv cfg dm kp.1 kp.2) _ _
    (by simp only [List.map_nil, List.not_mem_nil, false_implies, implies_true]) out (st, log) hmem
  cases h1 : decide (out.req.debit ≤ cfg.maxCredit)
  · simp only [Bool.false_and, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  · cases h2 : decide (out.req.nf ∈ st.honestNullifiers ∧
        (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
          st.logged)
    · simp only [Bool.and_false, Bool.false_and, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        zero_le]
    · have hfresh : (⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩ :
          ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com) ∉ log.map Prod.fst :=
        fun hm => (of_decide_eq_true h2).2 (hlogInv _ hm)
      simp only [Bool.true_and, Bool.and_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        pmf_norm, hfresh, not_false_eq_true, decide_true]
      cases spendExtract
          ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩ out.req.proof with
      | none => exact le_refl _
      | some w =>
        by_cases hrel : cfg.spendSys.rel
            ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩ w <;>
          simp only [hrel, decide_true, decide_false, le_refl]

private lemma actChalBindInverter_eval_eq [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode) (dummyNfSec : C.NfSecret)
    (dummyCtx : C.Context) (q : ℕ)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) :
    (inversionExperiment cfg.nfSecretGen cfg.deriveNf
        (actChalBindInverter cfg mode dummyNfSec dummyCtx (q + 1) spendExtract A)).eval =
      (PMF.uniformOfFintype (Fin (q + 1))).bind fun j =>
        cfg.mint.sig.keyGen.eval.bind fun kp => cfg.nfSecretGen.eval.bind fun nfSecStar =>
          (ProbOracleComp.runWith
            (fun qry s => ProbComp.eval (actChalBindInvOracle cfg dummyNfSec dummyCtx kp.1 kp.2
              j.val (cfg.deriveNf nfSecStar) qry s))
            (A kp.1 (match (generalizing := false) mode with | .pub => some kp.1 | .priv => none))
            ⟨[], [], [], [], []⟩).map fun x => (cfg.deriveNf (match spendExtract
              ⟨kp.1, x.1.ctxIss, x.1.chal, x.1.req.nf, x.1.req.debit, x.1.req.cNext⟩ x.1.req.proof
              with | some w => w.nfSec | none => dummyNfSec) == cfg.deriveNf nfSecStar) := by
  simp only [inversionExperiment, actChalBindInverter, ProbOracleComp.eval_runState,
    ProbComp.eval_unifFin, PMF.map, pmf_norm]
  pmf_swap with j kp nfSecStar
  refine congrArg₂ PMF.bind (congrArg (fun O => ProbOracleComp.runWith O (A kp.1 _)
      (⟨[], [], [], [], []⟩ : ActChalBindSimState C)) (funext fun qry => funext fun _ => by
    cases qry <;> rfl)) (funext fun ⟨out, _⟩ => by
      cases spendExtract ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit,
        out.req.cNext⟩ out.req.proof <;> simp only [pmf_norm])

private lemma succProb_simExt_inv_le [DecidableEq C.Nullifier]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode) (dummyNfSec : C.NfSecret)
    (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) {Q : ℕ}
    (hQ : ∀ kp ∈ cfg.mint.sig.keyGen.eval.support,
      (A kp.1 (match mode with | .pub => some kp.1 | .priv => none)).IsQueryBounded Q) :
    Game.succProbability ((actChalBindSimRun cfg mode dummyNfSec dummyCtx A).map
        fun ⟨⟨pk, _⟩, out, st⟩ =>
          decide (out.req.nf ∈ st.honestNullifiers) &&
            match spendExtract ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
                out.req.proof with
            | none => false | some w => decide (cfg.deriveNf w.nfSec = out.req.nf)) ≤
      (Q : ℝ≥0) * Experiment.succProbability
        (inversionExperiment cfg.nfSecretGen cfg.deriveNf
          (actChalBindInverter cfg mode dummyNfSec dummyCtx Q spendExtract A)) := by
  let invPred :
      (C.PK × C.SK) × (ACT.ChalBindOutput (actTypes C) × ActChalBindSimState C) → Bool :=
    fun ⟨⟨pk, _⟩, out, st⟩ => decide (out.req.nf ∈ st.honestNullifiers) &&
      match spendExtract ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
          out.req.proof with
      | none => false | some w => decide (cfg.deriveNf w.nfSec = out.req.nf)
  change Game.succProbability ((actChalBindSimRun cfg mode dummyNfSec dummyCtx A).map invPred) ≤ _
  have hlenOf : ∀ {kp out st}, (kp, out, st) ∈
      (actChalBindSimRun cfg mode dummyNfSec dummyCtx A).support →
      st.honestNullifiers.length ≤ Q := fun hm => by
    supp_cases hm [actChalBindSimRun] with ⟨kp, hkp, _, hrun, rfl, rfl⟩
    exact actSimExt_honestNullifiers_len_le cfg ⟨dummyNfSec, dummyCtx, 0⟩ _ _ (hQ kp hkp) hrun
  cases Q with
  | zero =>
    suffices ((actChalBindSimRun cfg mode dummyNfSec dummyCtx A).map invPred) true = 0 by
      simp only [Game.succProbability, this, ENNReal.toNNReal_zero, zero_le]
    rw [Probability.PMF.map_apply_true]
    refine tsum_eq_zero_iff.mpr fun ⟨kp, out, st⟩ => ?_
    by_cases hm : (kp, out, st) ∈ (actChalBindSimRun cfg mode dummyNfSec dummyCtx A).support
    · have he := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hlenOf hm))
      simp only [invPred, he, List.not_mem_nil, decide_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, mul_zero]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hm, zero_mul]
  | succ q =>
    refine succProb_le_card_mul_unif _ invPred
      (fun j ⟨kp, out, st⟩ =>
        invPred (kp, out, st) && decide (st.honestNullifiers.reverse[j.val]? = some out.req.nf))
      _ _ ?_ ?_ (actChalBindInverter_eval_eq cfg mode dummyNfSec dummyCtx q spendExtract A)
    · rintro ⟨kp, out, st⟩ hm hinv
      simp only [invPred, Bool.and_eq_true, decide_eq_true_eq] at hinv
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (List.mem_reverse.mpr hinv.1)
      exact ⟨⟨idx, Nat.lt_of_lt_of_le (List.length_reverse ▸ hidx) (hlenOf hm)⟩, Finset.mem_univ _,
        by simp only [invPred, hinv.1, hinv.2, decide_true, Bool.and_true,
          List.getElem?_eq_getElem hidx, heq]⟩
    · intro j
      simp only [actChalBindSimRun, PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine Probability.PMF.bind_apply_mono_on_support _ true fun kp _ => ?_
      have hpre := congrArg (PMF.map fun p => p.1 == p.2)
        (actChalBind_presample_slot cfg mode dummyNfSec dummyCtx spendExtract A kp j.val)
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hpre
      rw [← hpre]
      simp only [PMF.map, Function.comp_def]
      refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨out, st⟩ _ => ?_
      by_cases ha : (invPred (kp, out, st) &&
          decide (st.honestNullifiers.reverse[j.val]? = some out.req.nf)) = true
      · simp only [invPred, Bool.and_eq_true, decide_eq_true_eq] at ha
        cases hext : spendExtract ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit,
            out.req.cNext⟩ out.req.proof with
        | none =>
          simp only [hext, Bool.false_eq_true, and_false] at ha
          exact False.elim ha.1
        | some w =>
          simp only [hext, decide_eq_true_eq] at ha
          simp only [invPred, ha.1.1, ha.1.2, ha.2, hext, decide_true, Bool.and_true,
            ProbOracleComp.presampleRelate, PMF.pure_bind, beq_self_eq_true, le_refl]
      · simp only [Bool.eq_false_iff.mpr ha, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          zero_le]

/-- Concrete decomposition of the lazy-nullifier simulated execution `G₂'` into fresh-statement
Sim-Ext failure (`actChalBindSimExtAdv`) plus `Q` times `deriveNf` inversion
(`actChalBindInverter`), requiring the query bound only on keys in
`cfg.mint.sig.keyGen.eval.support`. -/
theorem succProb_actChalBindSimExt_sim_le
    [DecidableEq C.PK] [DecidableEq C.Context] [DecidableEq C.Challenge]
    [DecidableEq C.Nullifier] [DecidableEq C.Com]
    (cfg : ActConfig C) (mode : ACT.VerifiabilityMode) (dummyNfSec : C.NfSecret)
    (dummyCtx : C.Context)
    (spendExtract : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com →
      C.SpendProof → Option (ActSpendWit C.NfSecret C.Opening C.Com C.Sig))
    (A : ACT.ChalBindAdversary (actTypes C)) {Q : ℕ}
    (hQ : ∀ kp ∈ cfg.mint.sig.keyGen.eval.support,
      (A kp.1 (match mode with | .pub => some kp.1 | .priv => none)).IsQueryBounded Q) :
    Experiment.succProbability (do
      let (pk, sk) ← cfg.mint.sig.keyGen
      let vk? : Option C.PK :=
        match (generalizing := false) mode with | .pub => some pk | .priv => none
      let (out, st) ←
        ((simulateState (actChalBindSimExtHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩ pk sk)
          (A pk vk?)).run ⟨[], [], [], [], []⟩).run cfg.spendSys.simProve
      return decide (out.req.debit ≤ cfg.maxCredit) &&
        cfg.spendSys.verify ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
          out.req.proof &&
        decide (out.req.nf ∈ st.honestNullifiers ∧
          (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
            st.logged)) ≤
      Experiment.succProbability
        (simExtractFailExperiment cfg.spendSys spendExtract
          (actChalBindSimExtAdv cfg mode dummyNfSec dummyCtx A)) +
      (Q : ℝ≥0) * Experiment.succProbability
        (inversionExperiment cfg.nfSecretGen cfg.deriveNf
          (actChalBindInverter cfg mode dummyNfSec dummyCtx Q spendExtract A)) := by
  have hG2Eq : Experiment.succProbability (do
      let (pk, sk) ← cfg.mint.sig.keyGen
      let vk? : Option C.PK :=
        match (generalizing := false) mode with | .pub => some pk | .priv => none
      let (out, st) ←
        ((simulateState (actChalBindSimExtHandler cfg ⟨dummyNfSec, dummyCtx, 0⟩ pk sk)
          (A pk vk?)).run ⟨[], [], [], [], []⟩).run cfg.spendSys.simProve
      return decide (out.req.debit ≤ cfg.maxCredit) &&
        cfg.spendSys.verify ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
          out.req.proof &&
        decide (out.req.nf ∈ st.honestNullifiers ∧
          (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
            st.logged)) =
      Game.succProbability ((actChalBindSimRun cfg mode dummyNfSec dummyCtx A).map
        fun ⟨⟨pk, _⟩, out, st⟩ =>
          decide (out.req.debit ≤ cfg.maxCredit) &&
            cfg.spendSys.verify ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
              out.req.proof &&
            decide (out.req.nf ∈ st.honestNullifiers ∧
              (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry (actTypes C)) ∉
                st.logged)) := by
    rw [Experiment.succProbability]
    congr 1
    simp only [actChalBindSimRun, ProbOracleComp.run_simulateState, ProbOracleComp.eval_runState,
      PMF.map, pmf_norm]
  refine hG2Eq.le.trans ((Game.succProbability_bind_pure_le_add
      (actChalBindSimRun cfg mode dummyNfSec dummyCtx A) fun ⟨⟨pk, _⟩, out, st⟩ _ hwin => ?_).trans
    (add_le_add (succProb_simExt_fail_le cfg mode dummyNfSec dummyCtx spendExtract A)
      (succProb_simExt_inv_le cfg mode dummyNfSec dummyCtx spendExtract A hQ)))
  let stmt : ActSpendStmt C.PK C.Context C.Challenge C.Nullifier C.Com :=
    ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
  cases hext : spendExtract stmt out.req.proof with
  | none => exact Or.inl (by simp only [hwin, hext, stmt, Bool.and_true])
  | some w =>
    by_cases hrel : cfg.spendSys.rel stmt w
    · refine Or.inr ?_
      have hnfEq : cfg.deriveNf w.nfSec = out.req.nf := ((cfg.spendRel_iff _ _).mp hrel).nf_eq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
      simp only [stmt, hext, hwin.2.1, hnfEq, decide_true, Bool.and_true]
    · exact Or.inl (by simp only [hwin, hext, stmt, hrel, decide_false, Bool.not_false,
        Bool.and_true])

end ChalBindHopsBridge

end Cslib.Crypto.AnonymousToken.MintPresent
