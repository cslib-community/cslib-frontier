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
proving the two honest-prover cases (`0 ∉ C`) with distinguishing advantage at most `δ κ`:

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.advantage_sigmaZK_C1`: corrupted verifier (`C = {1}`).
* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.advantage_sigmaZK_CE`: both parties honest (`C = ∅`).

Both cases factor through Shared Hop 1 (`runWith_real_eq_realNorm`) followed by one-shot
approximate simulation (`closeTo_runWith_oneShot_pair`) consuming the HVZK budget `δ κ` at most
once.
-/

open Cslib.Crypto.Protocols.UC
open Cslib.Probability (CloseTo)
open scoped ENNReal NNReal

namespace Cslib.Crypto.Protocols.UC.SigmaZKInternal

variable {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)

/-! ### Case 2: Corrupted verifier (`C = {1}`, error `≤ δ κ`) -/

private def spentNorm {W X T E Z : Type} : RealNormState W X T E Z → Bool
  | ((.idle, _), _) | ((.ready _ _, _), _) => false
  | ((.sentCommitNorm _ _ _, _), _) | ((.sentResp _ _ _, _), _) => true

private def invC1Norm : RealNormState W X T E Z → Prop
  | ((p, v), fc) =>
    v = .idle ∧ fcomValid fc ∧
    match p with
    | .ready x w => cfg.rel w x
    | _ => True

private def repC1 : RealNormState W X T E Z → IdealState X T E Z
  | ((p, _), fc) =>
    match p with
    | .idle => ({ fcom := fc, verifier := .idle, simTranscript := none, respSent := false },
        { corrupt0 := false, stmt := none, delivered := false })
    | .ready x _ => ({ fcom := fc, verifier := .idle, simTranscript := none, respSent := false },
        { corrupt0 := false, stmt := some x, delivered := false })
    | .sentCommitNorm x t z =>
      ({ fcom := fc, verifier := .idle, simTranscript := some (x, t, z), respSent := false },
        { corrupt0 := false, stmt := some x, delivered := false })
    | .sentResp x t z =>
      ({ fcom := fc, verifier := .idle, simTranscript := some (x, t, z), respSent := true },
        { corrupt0 := false, stmt := some x, delivered := false })

public section

/-- Dummy-adversary distinguishing bound for corrupted verifier (`C = {1}`): error at most `δ κ`. -/
theorem advantage_sigmaZK_C1 [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {pCom pCh pSim : Polynomial ℕ}
    {δ α : ℕ → ℝ≥0} (hsec : SigmaZKSecurity cfg simComp pCom pCh pSim δ α) (κ : ℕ)
    (Env : Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
    (z : List Bool) :
    advantage (sigmaZKProtocol cfg) (fzk cfg.rel).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
        (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
      (sigmaZKSim cfg simComp) ({1} : Finset (Fin 2)) Env κ z ≤ δ κ := by
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  let e₀ : E := (cfg.sampleChallenge κ).eval.support_nonempty.some
  have hreal := exec_real_eq_runWith cfg ({1} : Finset (Fin 2)) Env κ z
  have hideal := exec_ideal_eq_runWith cfg simComp ({1} : Finset (Fin 2)) Env κ z
  have hnorm := runWith_real_eq_realNorm cfg κ ({1} : Finset (Fin 2)) e₀
    (hsec.commit_realized κ) (Env κ z)
  have hclose : CloseTo
      ((ProbOracleComp.runWith (realNormStep cfg κ {1}) (Env κ z) ((.idle, .idle), .idle)).map
        Prod.fst)
      ((ProbOracleComp.runWith (idealStep cfg simComp κ {1}) (Env κ z)
        ({}, { corrupt0 := false })).map Prod.fst) (δ κ) := by
    have h := closeTo_runWith_oneShot_pair
      (o₁ := realNormStep cfg κ {1}) (o₂ := idealStep cfg simComp κ {1})
      (rep := repC1) (inv := invC1Norm cfg) (spent := spentNorm) (ε := (δ κ : ℝ≥0∞))
      (hpres := ?_) (hmono := ?_) (hspent := ?_) (hunspent := ?_)
      (Env κ z) ((.idle, .idle), .idle) ⟨rfl, trivial, trivial⟩
    · simpa [spentNorm, repC1] using h
    · intro q ⟨⟨p, v⟩, fc⟩ ⟨hv, hfc, hp⟩ y hy
      subst hv
      rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | (⟨i, cx⟩ | bq)))
      · rcases fin2_eq i with rfl | rfl
        · simp only [realNormStep, h0, ↓reduceIte] at hy
          cases inp <;> cases p <;> simp only [PMF.mem_support_pure_iff] at hy
          all_goals try (subst hy; exact ⟨rfl, hfc, hp⟩)
          · rename_i x w
            by_cases hR : cfg.rel w x <;>
              simp only [hR, ↓reduceIte, PMF.mem_support_pure_iff] at hy <;> subst hy
            · exact ⟨rfl, hfc, hR⟩
            · exact ⟨rfl, hfc, trivial⟩
        · simp only [realNormStep, h1, ↓reduceIte, PMF.mem_support_pure_iff] at hy
          subst hy; exact ⟨rfl, hfc, hp⟩
      · simp only [realNormStep, PMF.mem_support_pure_iff] at hy
        subst hy; exact ⟨rfl, hfc, hp⟩
      · cases oq with
        | initChallenge | deliverCommit _ _ | deliverResp _ =>
          simp only [realNormStep, h1, ↓reduceIte, PMF.mem_support_pure_iff] at hy
          subst hy; exact ⟨rfl, hfc, hp⟩
        | readCommit =>
          simp only [realNormStep, h0, ↓reduceIte, PMF.mem_support_map_iff] at hy
          rcases hy with ⟨mp, hmp, rfl⟩
          cases p with
          | idle | sentCommitNorm _ _ _ | sentResp _ _ _ =>
            simp only [ensureProverCommitNormPMF, PMF.mem_support_pure_iff] at hmp
            subst hmp; exact ⟨rfl, hfc, trivial⟩
          | ready x w =>
            cases fc with
            | idle =>
              simp only [ensureProverCommitNormPMF, PMF.mem_support_pure_iff] at hmp
              subst hmp; exact ⟨rfl, hfc, hp⟩
            | active e ph =>
              cases hrec : ph.recDelivered
              · simp only [ensureProverCommitNormPMF, hrec, Bool.false_eq_true, ↓reduceIte,
                  PMF.mem_support_pure_iff] at hmp
                subst hmp; exact ⟨rfl, hfc, hp⟩
              · simp only [ensureProverCommitNormPMF, hrec, ↓reduceIte,
                  PMF.mem_support_map_iff] at hmp
                rcases hmp with ⟨tz, _, rfl⟩; exact ⟨rfl, hfc, trivial⟩
        | readResp =>
          simp only [realNormStep, h0, ↓reduceIte, PMF.mem_support_pure_iff] at hy
          subst hy
          cases p with
          | idle | ready _ _ | sentResp _ _ _ => exact ⟨rfl, hfc, hp⟩
          | sentCommitNorm _ _ _ =>
            cases fc with
            | idle => exact ⟨rfl, hfc, trivial⟩
            | active e ph =>
              by_cases hop : ph.openDelivered = true <;>
                simp [ensureProverRespNormVal, hop, invC1Norm, hfc]
      · by_cases hi : i ∈ ({1} : Finset (Fin 2))
        · simp only [realNormStep, hi, ↓reduceIte, PMF.mem_support_pure_iff] at hy
          subst hy; exact ⟨rfl, fcomValid_valComStepInput i cx hfc, hp⟩
        · simp only [realNormStep, hi, ↓reduceIte, PMF.mem_support_pure_iff] at hy
          subst hy; exact ⟨rfl, hfc, hp⟩
      · simp only [realNormStep, PMF.mem_support_pure_iff] at hy
        subst hy; exact ⟨rfl, fcomValid_valComStepBackdoor bq hfc, hp⟩
    · intro q ⟨⟨p, v⟩, fc⟩ ⟨hv, _, _⟩ hsp y hy
      subst hv
      rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | (⟨i, cx⟩ | bq)))
      · rcases fin2_eq i with rfl | rfl
        · cases p <;> simp_all [spentNorm, realNormStep]
        · simp only [realNormStep, h1, ↓reduceIte, PMF.mem_support_pure_iff] at hy
          subst hy; exact hsp
      · simp only [realNormStep, PMF.mem_support_pure_iff] at hy; subst hy; cases p <;> exact hsp
      · cases oq with
        | initChallenge | deliverCommit _ _ | deliverResp _ =>
          simp only [realNormStep, h1, ↓reduceIte, PMF.mem_support_pure_iff] at hy
          subst hy; exact hsp
        | readCommit =>
          cases p <;> simp_all [spentNorm, realNormStep, ensureProverCommitNormPMF]
        | readResp =>
          cases p with
          | idle | ready _ _ => simp [spentNorm] at hsp
          | sentCommitNorm _ _ _ =>
            simp only [realNormStep, h0, ↓reduceIte, PMF.mem_support_pure_iff] at hy
            subst hy
            cases fc with
            | idle => rfl
            | active _ ph =>
              by_cases hop : ph.openDelivered = true <;>
                simp [ensureProverRespNormVal, hop, spentNorm]
          | sentResp _ _ _ =>
            simp only [realNormStep, h0, ↓reduceIte, PMF.mem_support_pure_iff] at hy
            subst hy; rfl
      · by_cases hi : i ∈ ({1} : Finset (Fin 2)) <;>
          (simp only [realNormStep, hi, ↓reduceIte, PMF.mem_support_pure_iff] at hy;
           subst hy; cases p <;> exact hsp)
      · simp only [realNormStep, PMF.mem_support_pure_iff] at hy; subst hy; cases p <;> exact hsp
    · intro q ⟨⟨p, v⟩, fc⟩ ⟨hv, _, _⟩ hsp
      subst hv
      cases p with
      | idle | ready _ _ => simp [spentNorm] at hsp
      | sentCommitNorm x t z =>
        rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | (⟨i, cx⟩ | bq)))
        · rcases fin2_eq i with rfl | rfl
          · cases inp <;> simp [realNormStep, idealStep, h0, repC1]
          · simp [realNormStep, idealStep, h1, repC1]
        · simp [realNormStep, idealStep, repC1]
        · cases oq with
          | initChallenge | deliverCommit _ _ | deliverResp _ =>
            simp [realNormStep, idealStep, h1, repC1]
          | readCommit =>
            simp [realNormStep, idealStep, h0, repC1, ensureProverCommitNormPMF,
              simEnsureTranscriptPMF]
          | readResp =>
            cases fc with
            | idle =>
              simp [realNormStep, idealStep, h0, repC1, ensureProverRespNormVal, simEnsureResp]
            | active e ph =>
              by_cases hop : ph.openDelivered = true <;>
                simp [realNormStep, idealStep, h0, repC1, ensureProverRespNormVal, simEnsureResp,
                  hop]
        · by_cases hi : i ∈ ({1} : Finset (Fin 2)) <;>
            simp [realNormStep, idealStep, hi, repC1]
        · simp [realNormStep, idealStep, repC1]
      | sentResp x t z =>
        rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | (⟨i, cx⟩ | bq)))
        · rcases fin2_eq i with rfl | rfl
          · cases inp <;> simp [realNormStep, idealStep, h0, repC1]
          · simp [realNormStep, idealStep, h1, repC1]
        · simp [realNormStep, idealStep, repC1]
        · cases oq with
          | initChallenge | deliverCommit _ _ | deliverResp _ =>
            simp [realNormStep, idealStep, h1, repC1]
          | readCommit =>
            simp [realNormStep, idealStep, h0, repC1, ensureProverCommitNormPMF,
              simEnsureTranscriptPMF]
          | readResp =>
            simp [realNormStep, idealStep, h0, repC1, ensureProverRespNormVal, simEnsureResp]
        · by_cases hi : i ∈ ({1} : Finset (Fin 2)) <;>
            simp [realNormStep, idealStep, hi, repC1]
        · simp [realNormStep, idealStep, repC1]
    · intro q ⟨⟨p, v⟩, fc⟩ ⟨hv, hfc, hp⟩ hsp
      subst hv
      cases p with
      | sentCommitNorm _ _ _ | sentResp _ _ _ => simp [spentNorm] at hsp
      | idle =>
        left
        rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | (⟨i, cx⟩ | bq)))
        · rcases fin2_eq i with rfl | rfl
          · cases inp with
            | query =>
              simp [realNormStep, idealStep, h0, repC1, spentNorm]
            | prove x w =>
              by_cases hR : cfg.rel w x <;>
                simp [realNormStep, idealStep, h0, repC1, spentNorm, hR]
          · simp [realNormStep, idealStep, h1, repC1, spentNorm]
        · simp [realNormStep, idealStep, repC1, spentNorm]
        · cases oq with
          | initChallenge | deliverCommit _ _ | deliverResp _ =>
            simp [realNormStep, idealStep, h1, repC1, spentNorm]
          | readCommit =>
            simp [realNormStep, idealStep, h0, repC1, spentNorm, ensureProverCommitNormPMF,
              simEnsureTranscriptPMF_of_stmt_none]
          | readResp =>
            simp [realNormStep, idealStep, h0, repC1, spentNorm, ensureProverRespNormVal,
              simEnsureResp]
        · by_cases hi : i ∈ ({1} : Finset (Fin 2)) <;>
            simp [realNormStep, idealStep, hi, repC1, spentNorm]
        · simp [realNormStep, idealStep, repC1, spentNorm]
      | ready x w =>
        rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | (⟨i, cx⟩ | bq)))
        · left
          rcases fin2_eq i with rfl | rfl
          · cases inp <;> simp [realNormStep, idealStep, h0, repC1, spentNorm]
          · simp [realNormStep, idealStep, h1, repC1, spentNorm]
        · left; simp [realNormStep, idealStep, repC1, spentNorm]
        · cases oq with
          | initChallenge | deliverCommit _ _ | deliverResp _ =>
            left; simp [realNormStep, idealStep, h1, repC1, spentNorm]
          | readResp =>
            left
            simp [realNormStep, idealStep, h0, repC1, spentNorm, ensureProverRespNormVal,
              simEnsureResp]
          | readCommit =>
            cases fc with
            | idle =>
              left
              simp [realNormStep, idealStep, h0, repC1, spentNorm, ensureProverCommitNormPMF,
                simEnsureTranscriptPMF]
            | active e ph =>
              by_cases hrec : ph.recDelivered = true
              · right
                refine ⟨?_, ?_⟩
                · intro y hy
                  simp only [realNormStep, h0, ↓reduceIte, ensureProverCommitNormPMF, hrec,
                    PMF.map_comp, PMF.mem_support_map_iff] at hy
                  rcases hy with ⟨tz, _, rfl⟩; rfl
                · simp only [realNormStep, idealStep, h0, ↓reduceIte, ensureProverCommitNormPMF,
                    simEnsureTranscriptPMF, hrec, repC1, PMF.map_comp, Function.comp_def,
                    Prod.map_apply, id_eq]
                  exact (hsec.hvzk κ w x hp e).map _
              · left
                simp [realNormStep, idealStep, h0, repC1, spentNorm, ensureProverCommitNormPMF,
                  simEnsureTranscriptPMF, hrec]
        · left
          by_cases hi : i ∈ ({1} : Finset (Fin 2)) <;>
            simp [realNormStep, idealStep, hi, repC1, spentNorm]
        · left; simp [realNormStep, idealStep, repC1, spentNorm]
  unfold advantage
  rw [← Game.closeTo_iff_advantage_le]
  simp only [Finset.mem_singleton, zero_ne_one, decide_false] at hideal
  rw [hreal, hideal, hnorm]
  exact hclose

end

/-! ### Case 3: Both parties honest (`C = ∅`, error `≤ δ κ`) -/

private def proverStmtNorm {W X T Z : Type} : ZKProverNormState W X T Z → Option X
  | .idle => none
  | .ready x _ => some x
  | .sentCommitNorm x _ _ => some x
  | .sentResp x _ _ => some x

private def invCENorm : RealNormState W X T E Z → Prop
  | ((p, v), fc) =>
    fcomValid fc ∧
    (match p with | .ready x w => cfg.rel w x | _ => True) ∧
    (match v with
     | .opened _ x _ => proverStmtNorm p = some x
     | .done (some x) => proverStmtNorm p = some x
     | _ => True)

private def repCE (s : RealNormState W X T E Z) : IdealState X T E Z :=
  let ((p, v), fc) := s
  let del : Bool := match v with | .done (some _) => true | _ => false
  match p with
  | .idle => ({ fcom := fc, verifier := v, simTranscript := none, respSent := false },
      { corrupt0 := false, stmt := none, delivered := del })
  | .ready x _ => ({ fcom := fc, verifier := v, simTranscript := none, respSent := false },
      { corrupt0 := false, stmt := some x, delivered := del })
  | .sentCommitNorm x t z =>
    ({ fcom := fc, verifier := v, simTranscript := some (x, t, z), respSent := false },
      { corrupt0 := false, stmt := some x, delivered := del })
  | .sentResp x t z =>
    ({ fcom := fc, verifier := v, simTranscript := some (x, t, z), respSent := true },
      { corrupt0 := false, stmt := some x, delivered := del })

public section

/-- Dummy-adversary distinguishing bound when both parties are honest (`C = ∅`): error at most
`δ κ`. -/
theorem advantage_sigmaZK_CE [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {pCom pCh pSim : Polynomial ℕ}
    {δ α : ℕ → ℝ≥0} (hsec : SigmaZKSecurity cfg simComp pCom pCh pSim δ α) (κ : ℕ)
    (Env : Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
    (z : List Bool) :
    advantage (sigmaZKProtocol cfg) (fzk cfg.rel).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
        (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
      (sigmaZKSim cfg simComp) (∅ : Finset (Fin 2)) Env κ z ≤ δ κ := by
  let e₀ : E := (cfg.sampleChallenge κ).eval.support_nonempty.some
  have hreal := exec_real_eq_runWith cfg (∅ : Finset (Fin 2)) Env κ z
  have hideal := exec_ideal_eq_runWith cfg simComp (∅ : Finset (Fin 2)) Env κ z
  have hnorm := runWith_real_eq_realNorm cfg κ (∅ : Finset (Fin 2)) e₀
    (hsec.commit_realized κ) (Env κ z)
  have hclose : CloseTo
      ((ProbOracleComp.runWith (realNormStep cfg κ ∅) (Env κ z) ((.idle, .idle), .idle)).map
        Prod.fst)
      ((ProbOracleComp.runWith (idealStep cfg simComp κ ∅) (Env κ z)
        ({}, { corrupt0 := false })).map Prod.fst) (δ κ) := by
    have h := closeTo_runWith_oneShot_pair
      (o₁ := realNormStep cfg κ ∅) (o₂ := idealStep cfg simComp κ ∅)
      (rep := repCE) (inv := invCENorm cfg) (spent := spentNorm) (ε := (δ κ : ℝ≥0∞))
      (hpres := ?_) (hmono := ?_) (hspent := ?_) (hunspent := ?_)
      (Env κ z) ((.idle, .idle), .idle) ⟨trivial, trivial, trivial⟩
    · simpa [spentNorm, repCE] using h
    · intro q ⟨⟨p, v⟩, fc⟩ ⟨hfc, hp, hv⟩ y hy
      rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | (⟨i, cx⟩ | bq)))
      · rcases fin2_eq i with rfl | rfl
        · simp only [realNormStep, Finset.notMem_empty, ↓reduceIte] at hy
          cases inp <;> cases p <;> simp only [PMF.mem_support_pure_iff] at hy
          all_goals try (subst hy; exact ⟨hfc, hp, hv⟩)
          · rename_i x w
            by_cases hR : cfg.rel w x <;>
              simp only [hR, ↓reduceIte, PMF.mem_support_pure_iff] at hy <;> subst hy
            · refine ⟨hfc, hR, ?_⟩
              cases v with
              | idle | committed _ => trivial
              | opened _ x' _ => simp [proverStmtNorm] at hv
              | done ox =>
                cases ox with
                | none => trivial
                | some x' => simp [proverStmtNorm] at hv
            · exact ⟨hfc, trivial, hv⟩
        · simp only [realNormStep, Finset.notMem_empty, Fin.reduceEq, ↓reduceIte] at hy
          cases inp with
          | prove _ _ => rw [PMF.mem_support_pure_iff] at hy; subst hy; exact ⟨hfc, hp, hv⟩
          | query =>
            cases v with
            | done ox =>
              cases ox <;> (rw [PMF.mem_support_pure_iff] at hy; subst hy; exact ⟨hfc, hp, hv⟩)
            | idle | committed _ | opened _ _ _ =>
              rw [PMF.mem_support_pure_iff] at hy; subst hy; exact ⟨hfc, hp, hv⟩
      · simp only [realNormStep, PMF.mem_support_pure_iff] at hy; subst hy; exact ⟨hfc, hp, hv⟩
      · cases oq with
        | initChallenge =>
          simp only [realNormStep, Finset.notMem_empty, ↓reduceIte] at hy
          cases v with
          | idle =>
            rw [PMF.mem_support_map_iff] at hy
            rcases hy with ⟨e, _, rfl⟩
            exact ⟨fcomValid_valComStepInput 1 (.commit e) hfc, hp, trivial⟩
          | committed _ | opened _ _ _ | done _ =>
            rw [PMF.mem_support_pure_iff] at hy; subst hy; exact ⟨hfc, hp, hv⟩
        | readCommit =>
          simp only [realNormStep, Finset.notMem_empty, ↓reduceIte,
            PMF.mem_support_map_iff] at hy
          rcases hy with ⟨mp, hmp, rfl⟩
          cases p with
          | idle | sentCommitNorm _ _ _ | sentResp _ _ _ =>
            simp only [ensureProverCommitNormPMF, PMF.mem_support_pure_iff] at hmp
            subst hmp; exact ⟨hfc, hp, hv⟩
          | ready x w =>
            cases fc with
            | idle =>
              simp only [ensureProverCommitNormPMF, PMF.mem_support_pure_iff] at hmp
              subst hmp; exact ⟨hfc, hp, hv⟩
            | active e ph =>
              cases hrec : ph.recDelivered
              · simp only [ensureProverCommitNormPMF, hrec, Bool.false_eq_true, ↓reduceIte,
                  PMF.mem_support_pure_iff] at hmp
                subst hmp; exact ⟨hfc, hp, hv⟩
              · simp only [ensureProverCommitNormPMF, hrec, ↓reduceIte,
                  PMF.mem_support_map_iff] at hmp
                rcases hmp with ⟨tz, _, rfl⟩
                exact ⟨hfc, trivial, by cases v <;> simp_all [proverStmtNorm]⟩
        | deliverCommit x t =>
          simp only [realNormStep, Finset.notMem_empty, ↓reduceIte] at hy
          cases v with
          | committed e =>
            rw [PMF.mem_support_map_iff] at hy
            rcases hy with ⟨mp, hmp, rfl⟩
            cases p with
            | idle =>
              simp only [ensureProverCommitNormPMF, PMF.mem_support_pure_iff] at hmp
              subst hmp; simp [invCENorm, hfc]
            | ready x₀ w =>
              cases fc with
              | idle =>
                simp only [ensureProverCommitNormPMF, PMF.mem_support_pure_iff] at hmp
                subst hmp; simp [invCENorm, hfc, hp]
              | active e' ph =>
                cases hrec : ph.recDelivered
                · simp only [ensureProverCommitNormPMF, hrec, Bool.false_eq_true, ↓reduceIte,
                    PMF.mem_support_pure_iff] at hmp
                  subst hmp; simp [invCENorm, hfc, hp]
                · simp only [ensureProverCommitNormPMF, hrec, ↓reduceIte,
                    PMF.mem_support_map_iff] at hmp
                  rcases hmp with ⟨tz, _, rfl⟩
                  split_ifs with heq
                  · simp only [Option.some.injEq, Prod.mk.injEq] at heq
                    exact ⟨fcomValid_valComApplyOpen hfc, trivial,
                      by simp [proverStmtNorm, heq.1]⟩
                  · exact ⟨hfc, trivial, trivial⟩
            | sentCommitNorm x₀ t₀ z₀ =>
              simp only [ensureProverCommitNormPMF, PMF.mem_support_pure_iff] at hmp
              subst hmp
              split_ifs with heq
              · simp only [Option.some.injEq, Prod.mk.injEq] at heq
                exact ⟨fcomValid_valComApplyOpen hfc, trivial, by simp [proverStmtNorm, heq.1]⟩
              · exact ⟨hfc, trivial, trivial⟩
            | sentResp x₀ t₀ z₀ =>
              simp only [ensureProverCommitNormPMF, PMF.mem_support_pure_iff] at hmp
              subst hmp
              split_ifs with heq
              · simp only [Option.some.injEq, Prod.mk.injEq] at heq
                exact ⟨fcomValid_valComApplyOpen hfc, trivial, by simp [proverStmtNorm, heq.1]⟩
              · exact ⟨hfc, trivial, trivial⟩
          | idle | opened _ _ _ | done _ =>
            rw [PMF.mem_support_pure_iff] at hy; subst hy; exact ⟨hfc, hp, hv⟩
        | readResp =>
          simp only [realNormStep, Finset.notMem_empty, ↓reduceIte,
            PMF.mem_support_pure_iff] at hy
          subst hy
          cases p with
          | idle | ready _ _ | sentResp _ _ _ => exact ⟨hfc, hp, hv⟩
          | sentCommitNorm x t z =>
            cases fc with
            | idle => exact ⟨hfc, trivial, hv⟩
            | active _ ph =>
              by_cases hop : ph.openDelivered = true <;>
                simp only [ensureProverRespNormVal, hop, ↓reduceIte]
              · exact ⟨hfc, trivial, by cases v <;> simp_all [proverStmtNorm]⟩
              · exact ⟨hfc, trivial, hv⟩
        | deliverResp z =>
          simp only [realNormStep, Finset.notMem_empty, ↓reduceIte] at hy
          cases v with
          | opened e x t =>
            have hstmt : proverStmtNorm (ensureProverRespNormVal p fc).2 = some x := by
              cases p with
              | idle | ready _ _ | sentResp _ _ _ => exact hv
              | sentCommitNorm x' t' z' =>
                cases fc with
                | idle => exact hv
                | active _ ph =>
                  by_cases hop : ph.openDelivered = true <;>
                    simpa [ensureProverRespNormVal, hop, proverStmtNorm] using hv
            have hp' : match (ensureProverRespNormVal p fc).2 with
                | .ready x w => cfg.rel w x | _ => True := by
              cases p with
              | idle | ready _ _ | sentResp _ _ _ => exact hp
              | sentCommitNorm _ _ _ =>
                cases fc with
                | idle => trivial
                | active _ ph =>
                  by_cases hop : ph.openDelivered = true <;>
                    simp [ensureProverRespNormVal, hop]
            by_cases hz : (ensureProverRespNormVal p fc).1 = some z
            · simp only [hz, ↓reduceIte] at hy
              by_cases hvf : (cfg.proto κ).verify x t e z = true <;>
                simp only [hvf, ↓reduceIte, PMF.mem_support_pure_iff] at hy <;> subst hy
              · exact ⟨hfc, hp', hstmt⟩
              · exact ⟨hfc, hp', trivial⟩
            · simp only [hz, ↓reduceIte, PMF.mem_support_pure_iff] at hy
              subst hy; exact ⟨hfc, hp', hstmt⟩
          | idle | committed _ | done _ =>
            rw [PMF.mem_support_pure_iff] at hy; subst hy; exact ⟨hfc, hp, hv⟩
      · simp only [realNormStep, Finset.notMem_empty, ↓reduceIte, PMF.mem_support_pure_iff] at hy
        subst hy; exact ⟨hfc, hp, hv⟩
      · simp only [realNormStep, PMF.mem_support_pure_iff] at hy
        subst hy; exact ⟨fcomValid_valComStepBackdoor bq hfc, hp, hv⟩
    · intro q ⟨⟨p, v⟩, fc⟩ _ hsp y hy
      rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | (⟨i, cx⟩ | bq)))
      · rcases fin2_eq i with rfl | rfl
        · cases p <;> simp_all [spentNorm, realNormStep]
        · simp only [realNormStep, Finset.notMem_empty, Fin.reduceEq, ↓reduceIte] at hy
          cases inp with
          | prove _ _ => rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hsp
          | query =>
            cases v with
            | done ox =>
              cases ox <;> (rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hsp)
            | idle | committed _ | opened _ _ _ =>
              rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hsp
      · simp only [realNormStep, PMF.mem_support_pure_iff] at hy; subst hy; exact hsp
      · cases oq with
        | initChallenge =>
          cases v with
          | idle =>
            simp only [realNormStep, Finset.notMem_empty, ↓reduceIte,
              PMF.mem_support_map_iff] at hy
            rcases hy with ⟨e, _, rfl⟩; cases p <;> exact hsp
          | committed _ | opened _ _ _ | done _ =>
            simp only [realNormStep, Finset.notMem_empty, ↓reduceIte,
              PMF.mem_support_pure_iff] at hy
            subst hy; exact hsp
        | readCommit =>
          cases p <;> simp_all [spentNorm, realNormStep, ensureProverCommitNormPMF]
        | deliverCommit x t =>
          cases v with
          | committed e =>
            cases p with
            | idle | ready _ _ => simp [spentNorm] at hsp
            | sentCommitNorm _ _ _ | sentResp _ _ _ =>
              simp only [realNormStep, Finset.notMem_empty, ↓reduceIte, ensureProverCommitNormPMF,
                PMF.pure_map, PMF.mem_support_pure_iff] at hy
              subst hy; split_ifs <;> rfl
          | idle | opened _ _ _ | done _ =>
            simp only [realNormStep, Finset.notMem_empty, ↓reduceIte,
              PMF.mem_support_pure_iff] at hy
            subst hy; exact hsp
        | readResp =>
          cases p with
          | idle | ready _ _ => simp [spentNorm] at hsp
          | sentCommitNorm _ _ _ =>
            simp only [realNormStep, Finset.notMem_empty, ↓reduceIte,
              PMF.mem_support_pure_iff] at hy
            subst hy
            cases fc with
            | idle => rfl
            | active _ ph =>
              by_cases hop : ph.openDelivered = true <;>
                simp [ensureProverRespNormVal, hop, spentNorm]
          | sentResp _ _ _ =>
            simp only [realNormStep, Finset.notMem_empty, ↓reduceIte,
              PMF.mem_support_pure_iff] at hy
            subst hy; rfl
        | deliverResp z =>
          cases v with
          | opened e x t =>
            cases p with
            | idle | ready _ _ => simp [spentNorm] at hsp
            | sentCommitNorm _ _ _ =>
              simp only [realNormStep, Finset.notMem_empty, ↓reduceIte] at hy
              cases fc with
              | idle =>
                simp only [ensureProverRespNormVal, reduceCtorEq, ↓reduceIte,
                  PMF.mem_support_pure_iff] at hy
                subst hy; rfl
              | active _ ph =>
                by_cases hop : ph.openDelivered = true <;>
                  simp only [ensureProverRespNormVal, hop, ↓reduceIte] at hy
                · split_ifs at hy <;> (rw [PMF.mem_support_pure_iff] at hy; subst hy; rfl)
                · simp only [reduceCtorEq, ↓reduceIte, PMF.mem_support_pure_iff] at hy
                  subst hy; rfl
            | sentResp _ _ z' =>
              simp only [realNormStep, Finset.notMem_empty, ↓reduceIte,
                ensureProverRespNormVal] at hy
              by_cases hz : some z' = some z <;>
                simp only [hz, ↓reduceIte, PMF.mem_support_pure_iff] at hy <;> subst hy <;> rfl
          | idle | committed _ | done _ =>
            simp only [realNormStep, Finset.notMem_empty, ↓reduceIte,
              PMF.mem_support_pure_iff] at hy
            subst hy; exact hsp
      · simp only [realNormStep, Finset.notMem_empty, ↓reduceIte, PMF.mem_support_pure_iff] at hy
        subst hy; exact hsp
      · simp only [realNormStep, PMF.mem_support_pure_iff] at hy; subst hy; cases p <;> exact hsp
    · intro q ⟨⟨p, v⟩, fc⟩ ⟨_, _, hv⟩ hsp
      cases p with
      | idle | ready _ _ => simp [spentNorm] at hsp
      | sentCommitNorm x t z =>
        rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | (⟨i, cx⟩ | bq)))
        · rcases fin2_eq i with rfl | rfl
          · cases inp <;> simp [realNormStep, idealStep, repCE]
          · cases inp with
            | prove _ _ => simp [realNormStep, idealStep, repCE]
            | query =>
              cases v with
              | done ox =>
                cases ox with
                | none => simp [realNormStep, idealStep, repCE]
                | some x' =>
                  simp only [proverStmtNorm, Option.some.injEq] at hv
                  simp [realNormStep, idealStep, repCE, hv]
              | idle | committed _ | opened _ _ _ => simp [realNormStep, idealStep, repCE]
        · simp [realNormStep, idealStep, repCE]
        · cases oq with
          | initChallenge =>
            cases v <;> simp [realNormStep, idealStep, repCE, PMF.map_comp, Function.comp_def]
          | readCommit =>
            simp [realNormStep, idealStep, repCE, ensureProverCommitNormPMF,
              simEnsureTranscriptPMF]
          | deliverCommit x' t' =>
            cases v with
            | committed e =>
              by_cases heq : some (x, t) = some (x', t') <;>
                simp [realNormStep, idealStep, repCE, ensureProverCommitNormPMF,
                  simEnsureTranscriptPMF, heq]
            | idle | opened _ _ _ | done _ => simp [realNormStep, idealStep, repCE]
          | readResp =>
            cases fc with
            | idle =>
              simp [realNormStep, idealStep, repCE, ensureProverRespNormVal, simEnsureResp]
            | active _ ph =>
              by_cases hop : ph.openDelivered = true <;>
                simp [realNormStep, idealStep, repCE, ensureProverRespNormVal, simEnsureResp, hop]
          | deliverResp z' =>
            cases v with
            | opened e x' t' =>
              cases fc with
              | idle =>
                simp [realNormStep, idealStep, repCE, ensureProverRespNormVal, simEnsureResp]
              | active _ ph =>
                by_cases hop : ph.openDelivered = true
                · by_cases hz : some z = some z'
                  · by_cases hvf : (cfg.proto κ).verify x' t' e z' = true <;>
                      simp [realNormStep, idealStep, repCE, ensureProverRespNormVal, simEnsureResp,
                        hop, hz, hvf, fzkStepDeliver]
                  · simp [realNormStep, idealStep, repCE, ensureProverRespNormVal, simEnsureResp,
                      hop, hz]
                · simp [realNormStep, idealStep, repCE, ensureProverRespNormVal, simEnsureResp,
                    hop]
            | idle | committed _ | done _ => simp [realNormStep, idealStep, repCE]
        · simp [realNormStep, idealStep, repCE]
        · simp [realNormStep, idealStep, repCE]
      | sentResp x t z =>
        rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | (⟨i, cx⟩ | bq)))
        · rcases fin2_eq i with rfl | rfl
          · cases inp <;> simp [realNormStep, idealStep, repCE]
          · cases inp with
            | prove _ _ => simp [realNormStep, idealStep, repCE]
            | query =>
              cases v with
              | done ox =>
                cases ox with
                | none => simp [realNormStep, idealStep, repCE]
                | some x' =>
                  simp only [proverStmtNorm, Option.some.injEq] at hv
                  simp [realNormStep, idealStep, repCE, hv]
              | idle | committed _ | opened _ _ _ => simp [realNormStep, idealStep, repCE]
        · simp [realNormStep, idealStep, repCE]
        · cases oq with
          | initChallenge =>
            cases v <;> simp [realNormStep, idealStep, repCE, PMF.map_comp, Function.comp_def]
          | readCommit =>
            simp [realNormStep, idealStep, repCE, ensureProverCommitNormPMF,
              simEnsureTranscriptPMF]
          | deliverCommit x' t' =>
            cases v with
            | committed e =>
              by_cases heq : some (x, t) = some (x', t') <;>
                simp [realNormStep, idealStep, repCE, ensureProverCommitNormPMF,
                  simEnsureTranscriptPMF, heq]
            | idle | opened _ _ _ | done _ => simp [realNormStep, idealStep, repCE]
          | readResp =>
            simp [realNormStep, idealStep, repCE, ensureProverRespNormVal, simEnsureResp]
          | deliverResp z' =>
            cases v with
            | opened e x' t' =>
              by_cases hz : some z = some z'
              · by_cases hvf : (cfg.proto κ).verify x' t' e z' = true <;>
                  simp [realNormStep, idealStep, repCE, ensureProverRespNormVal, simEnsureResp,
                    hz, hvf, fzkStepDeliver]
              · simp [realNormStep, idealStep, repCE, ensureProverRespNormVal, simEnsureResp, hz]
            | idle | committed _ | done _ => simp [realNormStep, idealStep, repCE]
        · simp [realNormStep, idealStep, repCE]
        · simp [realNormStep, idealStep, repCE]
    · intro q ⟨⟨p, v⟩, fc⟩ ⟨_, hp, hv⟩ hsp
      cases p with
      | sentCommitNorm _ _ _ | sentResp _ _ _ => simp [spentNorm] at hsp
      | idle =>
        left
        rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | (⟨i, cx⟩ | bq)))
        · rcases fin2_eq i with rfl | rfl
          · cases inp with
            | query => simp [realNormStep, idealStep, repCE, spentNorm]
            | prove x w =>
              by_cases hR : cfg.rel w x <;>
                simp [realNormStep, idealStep, repCE, spentNorm, hR]
          · cases inp with
            | prove _ _ => simp [realNormStep, idealStep, repCE, spentNorm]
            | query =>
              cases v with
              | done ox =>
                cases ox with
                | none => simp [realNormStep, idealStep, repCE, spentNorm]
                | some x' => simp [proverStmtNorm] at hv
              | idle | committed _ | opened _ _ _ =>
                simp [realNormStep, idealStep, repCE, spentNorm]
        · simp [realNormStep, idealStep, repCE, spentNorm]
        · cases oq with
          | initChallenge =>
            cases v <;> simp [realNormStep, idealStep, repCE, spentNorm, PMF.map_comp,
              Function.comp_def]
          | readCommit =>
            simp [realNormStep, idealStep, repCE, spentNorm, ensureProverCommitNormPMF,
              simEnsureTranscriptPMF_of_stmt_none]
          | deliverCommit _ _ =>
            cases v <;> simp [realNormStep, idealStep, repCE, spentNorm,
              ensureProverCommitNormPMF, simEnsureTranscriptPMF_of_stmt_none]
          | readResp =>
            simp [realNormStep, idealStep, repCE, spentNorm, ensureProverRespNormVal,
              simEnsureResp]
          | deliverResp _ =>
            cases v <;> simp [realNormStep, idealStep, repCE, spentNorm,
              ensureProverRespNormVal, simEnsureResp]
        · simp [realNormStep, idealStep, repCE, spentNorm]
        · simp [realNormStep, idealStep, repCE, spentNorm]
      | ready x w =>
        rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | (⟨i, cx⟩ | bq)))
        · left
          rcases fin2_eq i with rfl | rfl
          · cases inp <;> simp [realNormStep, idealStep, repCE, spentNorm]
          · cases inp with
            | prove _ _ => simp [realNormStep, idealStep, repCE, spentNorm]
            | query =>
              cases v with
              | done ox =>
                cases ox with
                | none => simp [realNormStep, idealStep, repCE, spentNorm]
                | some x' =>
                  simp only [proverStmtNorm, Option.some.injEq] at hv
                  simp [realNormStep, idealStep, repCE, spentNorm, hv]
              | idle | committed _ | opened _ _ _ =>
                simp [realNormStep, idealStep, repCE, spentNorm]
        · left; simp [realNormStep, idealStep, repCE, spentNorm]
        · cases oq with
          | initChallenge =>
            left
            cases v <;> simp [realNormStep, idealStep, repCE, spentNorm, PMF.map_comp,
              Function.comp_def]
          | readResp =>
            left
            simp [realNormStep, idealStep, repCE, spentNorm, ensureProverRespNormVal,
              simEnsureResp]
          | deliverResp _ =>
            left
            cases v <;> simp [realNormStep, idealStep, repCE, spentNorm,
              ensureProverRespNormVal, simEnsureResp]
          | readCommit =>
            cases fc with
            | idle =>
              left
              simp [realNormStep, idealStep, repCE, spentNorm, ensureProverCommitNormPMF,
                simEnsureTranscriptPMF]
            | active e ph =>
              by_cases hrec : ph.recDelivered = true
              · right
                refine ⟨?_, ?_⟩
                · intro y hy
                  simp only [realNormStep, Finset.notMem_empty, ↓reduceIte,
                    ensureProverCommitNormPMF, hrec, PMF.map_comp, PMF.mem_support_map_iff] at hy
                  rcases hy with ⟨tz, _, rfl⟩; rfl
                · simp only [realNormStep, idealStep, Finset.notMem_empty, ↓reduceIte,
                    ensureProverCommitNormPMF, simEnsureTranscriptPMF, hrec, repCE,
                    PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
                  exact (hsec.hvzk κ w x hp e).map _
              · left
                simp [realNormStep, idealStep, repCE, spentNorm, ensureProverCommitNormPMF,
                  simEnsureTranscriptPMF, hrec]
          | deliverCommit x' t' =>
            cases v with
            | committed e =>
              cases fc with
              | idle =>
                left
                simp [realNormStep, idealStep, repCE, spentNorm, ensureProverCommitNormPMF,
                  simEnsureTranscriptPMF]
              | active e' ph =>
                by_cases hrec : ph.recDelivered = true
                · right
                  refine ⟨?_, ?_⟩
                  · intro y hy
                    simp only [realNormStep, Finset.notMem_empty, ↓reduceIte,
                      ensureProverCommitNormPMF, hrec, PMF.map_comp,
                      PMF.mem_support_map_iff] at hy
                    rcases hy with ⟨tz, _, rfl⟩
                    dsimp only [Function.comp_apply]; split_ifs <;> rfl
                  · simp only [realNormStep, idealStep, Finset.notMem_empty, ↓reduceIte,
                      ensureProverCommitNormPMF, simEnsureTranscriptPMF, hrec, repCE,
                      PMF.map_comp, Function.comp_def]
                    let f : T × Z → ExecSpec W X T E Z (.inr (.inr (.inl (.deliverCommit x' t')))) ×
                        IdealState X T E Z := fun tz =>
                      if some (x, tz.1) = some (x', t') then
                        (.inr (.inl .ack),
                          ({ fcom := valComApplyOpen (.active e' ph),
                             verifier := .opened e x' t',
                             simTranscript := some (x, tz.1, tz.2), respSent := false },
                           { corrupt0 := false, stmt := some x, delivered := false }))
                      else
                        (.inr (.inl .ack),
                          ({ fcom := .active e' ph, verifier := .committed e,
                             simTranscript := some (x, tz.1, tz.2), respSent := false },
                           { corrupt0 := false, stmt := some x, delivered := false }))
                    have hfn : (fun tz : T × Z =>
                        Prod.map id (repCE (W := W))
                          (if some (x, tz.1) = some (x', t') then
                            ((.inr (.inl .ack) : ExecSpec W X T E Z
                              (.inr (.inr (.inl (.deliverCommit x' t'))))),
                              ((.sentCommitNorm x tz.1 tz.2, .opened e x' t'),
                                valComApplyOpen (.active e' ph)))
                           else
                            ((.inr (.inl .ack) : ExecSpec W X T E Z
                              (.inr (.inr (.inl (.deliverCommit x' t'))))),
                              ((.sentCommitNorm x tz.1 tz.2, .committed e), .active e' ph)))) =
                        f := by
                      funext tz; dsimp only [f]; split_ifs <;> rfl
                    rw [hfn]
                    exact (hsec.hvzk κ w x hp e').map f
                · left
                  simp [realNormStep, idealStep, repCE, spentNorm, ensureProverCommitNormPMF,
                    simEnsureTranscriptPMF, hrec]
            | idle | opened _ _ _ | done _ =>
              left; simp [realNormStep, idealStep, repCE, spentNorm]
        · left; simp [realNormStep, idealStep, repCE, spentNorm]
        · left; simp [realNormStep, idealStep, repCE, spentNorm]
  unfold advantage
  rw [← Game.closeTo_iff_advantage_le]
  simp only [Finset.notMem_empty, decide_false] at hideal
  rw [hreal, hideal, hnorm]
  exact hclose

end

end Cslib.Crypto.Protocols.UC.SigmaZKInternal
