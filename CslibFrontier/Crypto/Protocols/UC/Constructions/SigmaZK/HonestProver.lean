/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledge

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Hop1
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Steps

/-!
# Honest-Prover Indistinguishability Proofs for UC Sigma Zero-Knowledge

Internal proof module for `CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK.lean`
proving the unified honest-prover bound (`0 ∉ C`, covering both `C = {1}` and `C = ∅`) with
distinguishing advantage at most `δ κ`. The proof factors through Shared Hop 1
(`runWith_real_eq_realNorm`) followed by one-shot approximate simulation (`closeTo_runWith_oneShot`)
consuming the HVZK budget `δ κ` at most once.

## Main results

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.advantage_sigmaZK_honestProver`.
-/

open Cslib.Crypto.Protocols.UC
open Cslib.Probability (CloseTo)
open scoped ENNReal NNReal

namespace Cslib.Crypto.Protocols.UC.SigmaZKInternal

/-! ### Private one-shot approximate simulation and simulator helper -/

private def OneShotStep {α S₁ S₂ : Type} (rep : S₁ → S₂) (inv : S₁ → Prop) (spent : S₁ → Bool)
    (ε : ℝ≥0∞) (s : S₁) (μ₁ : PMF (α × S₁)) (μ₂ : PMF (α × S₂)) : Prop :=
  ((∀ y ∈ μ₁.support, inv y.2 ∧ spent y.2 = spent s) ∧ μ₁.map (Prod.map id rep) = μ₂) ∨
  (spent s = false ∧ (∀ y ∈ μ₁.support, inv y.2 ∧ spent y.2 = true) ∧
    CloseTo (μ₁.map (Prod.map id rep)) μ₂ ε)

private theorem closeTo_runWith_oneShot {Query : Type} {spec : Query → Type}
    {S₁ S₂ α : Type} (o₁ : (q : Query) → S₁ → PMF (spec q × S₁))
    (o₂ : (q : Query) → S₂ → PMF (spec q × S₂)) (rep : S₁ → S₂) (inv : S₁ → Prop)
    (spent : S₁ → Bool) (ε : ℝ≥0∞)
    (hstep : ∀ q s, inv s → OneShotStep rep inv spent ε s (o₁ q s) (o₂ q (rep s)))
    (prog : ProbOracleComp spec α) (s : S₁) (hs : inv s) :
    CloseTo ((ProbOracleComp.runWith o₁ prog s).map Prod.fst)
      ((ProbOracleComp.runWith o₂ prog (rep s)).map Prod.fst)
      (if spent s then 0 else ε) := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact (CloseTo.refl (PMF.pure a)).mono zero_le
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
      PMF.map_bind]
    exact CloseTo.bind_right _ fun i _ => ih i s hs
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    rcases hstep q s hs with ⟨hkeep, heq⟩ | ⟨hsp, hflip, hcl⟩
    · rw [← heq, PMF.bind_map]
      refine CloseTo.bind_right (o₁ q s) fun ⟨a, s'⟩ hmem => ?_
      obtain ⟨hs', hsp'⟩ := hkeep (a, s') hmem
      simpa only [Function.comp_apply, Prod.map_apply, id_eq, hsp'] using ih a s' hs'
    · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
      have h1 : CloseTo ((o₁ q s).bind fun x =>
            (ProbOracleComp.runWith o₁ (cont x.1) x.2).map Prod.fst)
            ((o₁ q s).bind fun x =>
              (ProbOracleComp.runWith o₂ (cont x.1) (rep x.2)).map Prod.fst) 0 := by
        refine CloseTo.bind_right (o₁ q s) fun x hmem => ?_
        obtain ⟨hs', hsp'⟩ := hflip x hmem
        simpa only [hsp', ↓reduceIte] using ih x.1 x.2 hs'
      have h2 := hcl.bind_left fun y => (ProbOracleComp.runWith o₂ (cont y.1) y.2).map Prod.fst
      rw [PMF.bind_map] at h2
      simpa only [zero_add] using h1.trans h2

private theorem oneShot_pure {α S₁ S₂ : Type} {rep : S₁ → S₂} {inv : S₁ → Prop}
    {spent : S₁ → Bool} {ε : ℝ≥0∞} {s s' : S₁} {a : α} {t' : S₂}
    (hs' : inv s') (hsp : spent s' = spent s) (hrep : rep s' = t') :
    OneShotStep rep inv spent ε s (PMF.pure (a, s')) (PMF.pure (a, t')) :=
  Or.inl ⟨fun _ hy => by rw [PMF.mem_support_pure_iff] at hy; subst hy; exact ⟨hs', hsp⟩,
    by simp [hrep]⟩

/-! ### Unified invariant, state map, and normalized-prover helper lemmas (`0 ∉ C`) -/

variable {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)

private def proverStmtNorm : ZKProverNormState W X T Z → Option X
  | .idle => none
  | .ready x _ | .sentCommitNorm x _ _ | .sentResp x _ _ => some x

private def proverSpent : ZKProverNormState W X T Z → Bool
  | .idle | .ready _ _ => false
  | .sentCommitNorm _ _ _ | .sentResp _ _ _ => true

private def spentNorm : RealNormState W X T E Z → Bool
  | ((p, _), _) => proverSpent p

private def proverRelNorm : ZKProverNormState W X T Z → Prop
  | .ready x w => cfg.rel w x
  | _ => True

private def verifierStmtInv (p : ZKProverNormState W X T Z) (v : ZKVerifierState X T E) : Prop :=
  match v with
  | .opened _ x _ | .done (some x) => proverStmtNorm p = some x
  | _ => True

private def invHonestNorm (C : Finset (Fin 2)) : RealNormState W X T E Z → Prop
  | ((p, v), _) => ((1 : Fin 2) ∈ C → v = .idle) ∧ proverRelNorm cfg p ∧ verifierStmtInv p v

private def repHonest : RealNormState W X T E Z → IdealState X T E Z
  | ((p, v), fc) =>
    let tr : Option (X × T × Z) := match p with
      | .sentCommitNorm x t z | .sentResp x t z => some (x, t, z)
      | _ => none
    let rs : Bool := match p with | .sentResp _ _ _ => true | _ => false
    let del : Bool := match v with | .done (some _) => true | _ => false
    ({ fcom := fc, verifier := v, simTranscript := tr, respSent := rs },
     { corrupt0 := false, stmt := proverStmtNorm p, delivered := del })

private theorem verifierStmtInv_of_stmt_eq {p p' : ZKProverNormState W X T Z}
    {v : ZKVerifierState X T E} (heq : proverStmtNorm p' = proverStmtNorm p)
    (hv : verifierStmtInv p v) : verifierStmtInv p' v := by
  cases v with
  | idle | committed _ => trivial
  | opened _ _ _ => simpa [verifierStmtInv, heq] using hv
  | done ox => cases ox with
    | none => trivial
    | some _ => simpa [verifierStmtInv, heq] using hv

private theorem commitStep_oneShot {simComp : ℕ → X → E → ProbComp (T × Z)} {δ : ℕ → ℝ≥0}
    {α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (hhvzk : ∀ w x, cfg.rel w x → ∀ e,
      CloseTo ((cfg.proto κ).transcript w x e) (simComp κ x e).eval (δ κ))
    {p : ZKProverNormState W X T Z} {v : ZKVerifierState X T E} {fc : ValComState E}
    (hrel : proverRelNorm cfg p)
    (fR : Option (X × T) × ZKProverNormState W X T Z → α × RealNormState W X T E Z)
    (fI : Option (X × T) × SigmaZKSimState X T E Z → α × IdealState X T E Z)
    (hinv : ∀ mo p', proverRelNorm cfg p' → proverStmtNorm p' = proverStmtNorm p →
      (∀ x t, mo = some (x, t) → proverStmtNorm p' = some x) →
      invHonestNorm cfg C (fR (mo, p')).2 ∧ spentNorm (fR (mo, p')).2 = proverSpent p')
    (hrep : ∀ mo p', proverStmtNorm p' = proverStmtNorm p →
      Prod.map id repHonest (fR (mo, p')) = fI (mo, (repHonest ((p', v), fc)).1)) :
    OneShotStep repHonest (invHonestNorm cfg C) spentNorm (δ κ) ((p, v), fc)
      ((ensureProverCommitNormPMF cfg κ p fc).map fR)
      ((simEnsureTranscriptPMF simComp κ
        (repHonest ((p, v), fc)).1 (repHonest ((p, v), fc)).2).map fI) := by
  let st := repHonest ((p, v), fc)
  have hpure (mo : Option (X × T)) (hsome : ∀ x t, mo = some (x, t) → proverStmtNorm p = some x)
      (hr : ensureProverCommitNormPMF cfg κ p fc = PMF.pure (mo, p))
      (hi : simEnsureTranscriptPMF simComp κ st.1 st.2 = PMF.pure (mo, st.1)) :
      OneShotStep repHonest (invHonestNorm cfg C) spentNorm (δ κ) ((p, v), fc)
        ((ensureProverCommitNormPMF cfg κ p fc).map fR)
        ((simEnsureTranscriptPMF simComp κ st.1 st.2).map fI) := by
    rw [hr, hi, PMF.pure_map, PMF.pure_map]
    refine Or.inl ⟨fun _ hy => ?_, by rw [PMF.pure_map, hrep mo p rfl]⟩
    rw [PMF.mem_support_pure_iff] at hy
    subst hy
    exact hinv mo p hrel rfl hsome
  cases p with
  | idle =>
    refine hpure none (fun _ _ h => by cases h) rfl ?_
    cases fc with
    | idle => rfl
    | active _ ph =>
      cases ph.recDelivered <;> simp [st, simEnsureTranscriptPMF, repHonest, proverStmtNorm]
  | sentCommitNorm x t _ | sentResp x t _ =>
    exact hpure (some (x, t))
      (fun _ _ h => by
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        simp [proverStmtNorm, h.1])
      rfl rfl
  | ready x w =>
    cases fc with
    | idle => exact hpure none (fun _ _ h => by cases h) rfl rfl
    | active e ph =>
      by_cases hrec : ph.recDelivered = true
      · refine Or.inr ⟨rfl, fun _ hy => ?_, ?_⟩
        · simp only [ensureProverCommitNormPMF, hrec, ↓reduceIte, PMF.map_comp,
            PMF.mem_support_map_iff] at hy
          rcases hy with ⟨tz, _, rfl⟩
          exact hinv (some (x, tz.1)) (.sentCommitNorm x tz.1 tz.2) trivial rfl fun _ _ h => by
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            simp [proverStmtNorm, h.1]
        · simp only [ensureProverCommitNormPMF, simEnsureTranscriptPMF, repHonest,
            proverStmtNorm, hrec, ↓reduceIte, PMF.map_comp]
          convert (hhvzk w x hrel e).map _ using 2
          funext tz
          exact (hrep (some (x, tz.1)) (.sentCommitNorm x tz.1 tz.2) rfl).symm
      · exact hpure none (fun _ _ h => by cases h)
          (by simp [ensureProverCommitNormPMF, hrec])
          (by simp [st, simEnsureTranscriptPMF, repHonest, hrec])

private theorem ensureProverRespNormVal_spec (p : ZKProverNormState W X T Z)
    (v : ZKVerifierState X T E) (fc : ValComState E) :
    let mp := ensureProverRespNormVal p fc
    (proverRelNorm cfg p → proverRelNorm cfg mp.2) ∧
    proverStmtNorm mp.2 = proverStmtNorm p ∧
    proverSpent mp.2 = proverSpent p ∧
    simEnsureResp (repHonest ((p, v), fc)).1 = (mp.1, (repHonest ((mp.2, v), fc)).1) := by
  cases p with
  | idle | ready _ _ | sentResp _ _ _ => exact ⟨id, rfl, rfl, rfl⟩
  | sentCommitNorm _ _ _ =>
    cases fc with
    | idle => exact ⟨id, rfl, rfl, rfl⟩
    | active _ ph =>
      by_cases hop : ph.openDelivered = true <;>
        simp [ensureProverRespNormVal, simEnsureResp, repHonest, hop, proverRelNorm,
          proverStmtNorm, proverSpent]

private theorem repHonest_verifier (p : ZKProverNormState W X T Z) (v : ZKVerifierState X T E)
    (fc : ValComState E) : (repHonest ((p, v), fc)).1.verifier = v := rfl

public section

/-- Unified dummy-adversary distinguishing bound when prover `0` is honest (`0 ∉ C`, covering both
`C = ∅` and `C = {1}`): error at most `δ κ`. -/
theorem advantage_sigmaZK_honestProver [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {δ : ℕ → ℝ≥0} (κ : ℕ)
    (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C)
    (hcom : (cfg.proto κ).CommitRealizedBy (cfg.sampleCommit κ))
    (hhvzk : ∀ w x, cfg.rel w x → ∀ e,
      CloseTo ((cfg.proto κ).transcript w x e) (simComp κ x e).eval (δ κ))
    (Env : Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
    (z : List Bool) :
    advantage (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
        (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
      (sigmaZKSim cfg simComp) C Env κ z ≤ δ κ := by
  unfold advantage
  rw [← Game.closeTo_iff_advantage_le, exec_real_eq_runWith, exec_ideal_eq_runWith,
    runWith_real_eq_realNorm cfg κ C (cfg.sampleChallenge κ).eval.support_nonempty.some hcom]
  simp only [h0, decide_false]
  have h := closeTo_runWith_oneShot
    (o₁ := realNormStep cfg κ C) (o₂ := idealStep cfg simComp κ C)
    (rep := repHonest) (inv := invHonestNorm cfg C) (spent := spentNorm) (ε := (δ κ : ℝ≥0∞))
    (hstep := ?_) (Env κ z) ((.idle, .idle), .idle) ⟨fun _ => rfl, trivial, trivial⟩
  · simpa [spentNorm, proverSpent, repHonest, proverStmtNorm] using h
  · intro q ⟨⟨p, v⟩, fc⟩ ⟨hvC, hp, hv⟩
    have hstay {α} {a : α} {fc' : ValComState E} :
        OneShotStep repHonest (invHonestNorm cfg C) spentNorm (δ κ) ((p, v), fc)
          (PMF.pure (a, ((p, v), fc'))) (PMF.pure (a, repHonest ((p, v), fc'))) :=
      oneShot_pure ⟨hvC, hp, hv⟩ rfl rfl
    rcases q with ⟨i, inp⟩ | _ | oq | _
    · fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, realNormStep, realStepOf, idealStep, h0, ↓reduceIte]
        cases inp <;> [skip; exact hstay]
        cases p with
        | idle =>
          rename_i x w
          simp only [repHonest, proverStmtNorm, Option.isNone_none, ↓reduceIte]
          split_ifs with hR
          · refine oneShot_pure ⟨hvC, hR, ?_⟩ rfl rfl
            cases v with
            | idle | committed _ => trivial
            | opened _ _ _ => simp [verifierStmtInv, proverStmtNorm] at hv
            | done ox => cases ox <;> simp [verifierStmtInv, proverStmtNorm] at hv ⊢
          · exact hstay
        | _ =>
          simp only [repHonest, proverStmtNorm, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
          exact hstay
      · simp only [Fin.mk_one, Fin.isValue, realNormStep, realStepOf, idealStep, Fin.reduceEq]
        by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] <;> [exact hstay; skip]
        cases inp <;> [exact hstay; skip]
        cases v with
        | done ox =>
          cases ox with
          | none =>
            simp only [repHonest, Bool.false_eq_true, ↓reduceIte]
            exact hstay
          | some x' =>
            have hv' : proverStmtNorm p = some x' := hv
            simp only [repHonest, ↓reduceIte, hv', Option.map_some]
            exact oneShot_pure ⟨hvC, hp, hv⟩ rfl (by simp only [repHonest, hv'])
        | _ =>
          simp only [repHonest, Bool.false_eq_true, ↓reduceIte]
          exact hstay
    · exact hstay
    · cases oq with
      | initChallenge =>
        simp only [realNormStep, realStepOf, idealStep, repHonest_verifier]
        by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] <;> [exact hstay; skip]
        cases v <;> [skip; exact hstay; exact hstay; exact hstay]
        refine Or.inl ⟨fun _ hy => ?_, by simp [repHonest, PMF.map_comp, Function.comp_def]⟩
        rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨e, _, rfl⟩
        exact ⟨⟨fun h1' => (h1 h1').elim, hp, trivial⟩, rfl⟩
      | readCommit =>
        simp only [realNormStep, realStepOf, idealStep, h0, ↓reduceIte]
        exact commitStep_oneShot cfg κ C hhvzk hp _ _
          (fun _ _ hrel' hst _ => ⟨⟨hvC, hrel', verifierStmtInv_of_stmt_eq hst hv⟩, rfl⟩)
          (fun _ _ hst => by simp only [Prod.map_apply, id_eq, repHonest, hst])
      | deliverCommit x' t' =>
        simp only [realNormStep, realStepOf, idealStep, repHonest_verifier]
        by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] <;> [exact hstay; skip]
        cases v <;> [exact hstay; skip; exact hstay; exact hstay]
        simp only [h0, ↓reduceIte]
        refine commitStep_oneShot cfg κ C hhvzk hp _ _ (fun _ _ hrel' _ hsome => ?_)
          (fun _ _ hst => by dsimp only; split_ifs <;> simp only [Prod.map_apply, id_eq,
            repHonest, hst])
        dsimp only
        split_ifs with heq
        · exact ⟨⟨fun h1' => (h1 h1').elim, hrel', hsome x' t' heq⟩, rfl⟩
        · exact ⟨⟨hvC, hrel', trivial⟩, rfl⟩
      | readResp =>
        obtain ⟨hrel, hst, hsp, hsim⟩ := ensureProverRespNormVal_spec cfg p v fc
        simp only [realNormStep, realStepOf, idealStep, h0, ↓reduceIte, hsim]
        exact oneShot_pure ⟨hvC, hrel hp, verifierStmtInv_of_stmt_eq hst hv⟩ hsp
          (by simp only [repHonest, hst])
      | deliverResp z' =>
        simp only [realNormStep, realStepOf, idealStep, repHonest_verifier]
        by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] <;> [exact hstay; skip]
        cases v <;> [exact hstay; exact hstay; skip; exact hstay]
        rename_i e x' t'
        obtain ⟨hrel, hst, hsp, hsim⟩ :=
          ensureProverRespNormVal_spec cfg p (.opened e x' t') fc
        simp only [h0, ↓reduceIte, hsim]
        split_ifs
        · have hv' : proverStmtNorm p = some x' := hv
          exact oneShot_pure ⟨fun h1' => (h1 h1').elim, hrel hp, hst.trans hv'⟩ hsp
            (by simp only [repHonest, fzkMembershipStepDeliver, hv', Option.isSome_some,
              ↓reduceIte, hst.trans hv'])
        · exact oneShot_pure ⟨fun h1' => (h1 h1').elim, hrel hp, trivial⟩ hsp
            (by simp only [repHonest, hst])
        · exact oneShot_pure ⟨fun h1' => (h1 h1').elim, hrel hp, hst.trans hv⟩ hsp
            (by simp only [repHonest, hst])
    · exact hstay

end

end Cslib.Crypto.Protocols.UC.SigmaZKInternal
