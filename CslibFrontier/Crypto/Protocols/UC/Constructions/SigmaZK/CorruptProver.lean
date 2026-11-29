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
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

/-!
# Corrupt-Prover Indistinguishability Proofs for UC Sigma Zero-Knowledge

Internal proof module for `CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK.lean`
proving the two corrupt-prover cases (`0 ∈ C`):

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.advantage_sigmaZK_C01`: both parties corrupted
  (`C = {0, 1}`), exact `0` advantage.
* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.advantage_sigmaZK_C0`: corrupted prover with honest
  verifier (`C = {0}`), advantage at most `α κ` via lazy-challenge sampling (`MidC0State`),
  `IdenticalUntilBad`, 2-special soundness, and `oneShotBad_le_pair`.
-/

open Cslib.Crypto.Protocols.UC
open Cslib.Probability (CloseTo)
open scoped ENNReal NNReal

namespace Cslib.Crypto.Protocols.UC.SigmaZKInternal

variable {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)

/-! ### Case 1: Both parties corrupted (`C = {0, 1}`, exact `0` error) -/

private def invC01 {κ : ℕ} : RealState cfg κ → Prop
  | ((p, v), _) => p = .idle ∧ v = .idle

private def repC01 {κ : ℕ} : RealState cfg κ → IdealState X T E Z
  | ((_, _), fc) => ({ fcom := fc }, { corrupt0 := true })

public section

/-- Dummy-adversary distinguishing bound when both parties are corrupted (`C = {0, 1}`): exact `0`.
-/
theorem advantage_sigmaZK_C01 [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} (κ : ℕ)
    (Env : Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
    (z : List Bool) :
    advantage (sigmaZKProtocol cfg) (fzk cfg.rel).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
        (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
      (sigmaZKSim cfg simComp) ({0, 1} : Finset (Fin 2)) Env κ z = 0 := by
  have hreal := exec_real_eq_runWith cfg ({0, 1} : Finset (Fin 2)) Env κ z
  have hideal := exec_ideal_eq_runWith cfg simComp ({0, 1} : Finset (Fin 2)) Env κ z
  have hsim : ∀ q s, invC01 cfg s →
      (∀ x ∈ (realStep cfg κ {0, 1} q s).support, invC01 cfg x.2) ∧
      (realStep cfg κ {0, 1} q s).map (Prod.map id (repC01 cfg)) =
        idealStep cfg simComp κ {0, 1} q (repC01 cfg s) := by
    intro q ⟨⟨p, v⟩, fc⟩ ⟨hp, hv⟩
    subst hp; subst hv
    rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | (oq | (⟨i, cx⟩ | bq)))
    · have hi : i ∈ ({0, 1} : Finset (Fin 2)) := by fin_cases i <;> decide
      simp [realStep, idealStep, hi, invC01, repC01]
    · simp [realStep, idealStep, invC01, repC01]
    · cases oq <;> simp [realStep, idealStep, invC01, repC01]
    · have hi : i ∈ ({0, 1} : Finset (Fin 2)) := by fin_cases i <;> decide
      simp [realStep, idealStep, hi, invC01, repC01]
    · simp [realStep, idealStep, invC01, repC01]
  have hmap := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := realStep cfg κ {0, 1}) (oracle' := idealStep cfg simComp κ {0, 1})
    (represent := repC01 cfg) (invariant := invC01 cfg)
    (fun q s hs a s' h => (hsim q s hs).1 (a, s') h) (fun q s hs => (hsim q s hs).2)
    (Env κ z) ((.idle, .idle), .idle) ⟨rfl, rfl⟩
  have heq : (exec (sigmaZKProtocol cfg) (dummyAdversary 2 _ _) {0, 1} Env κ z).eval =
      (exec (fzk cfg.rel).toProtocol (sigmaZKSim cfg simComp) {0, 1} Env κ z).eval := by
    rw [hreal, hideal]
    have hfst := congrArg (PMF.map Prod.fst) hmap
    simpa [PMF.map_comp, Function.comp_def, repC01] using hfst
  unfold advantage
  rw [heq, Game.advantage_self]

end

/-! ### Case 4: Corrupted prover (`C = {0}`, 3 hops via `MidC0`, error `≤ α κ`) -/

private inductive MidC0State (X T E : Type) : Type
  | idle
  | pending (recDel : Bool)
  | opened (e : E) (x : X) (t : T) (recDel opDel : Bool)
  | done (e : E) (out : Option X) (recDel opDel : Bool)

private noncomputable def midC0Step (κ : ℕ) (isIdeal : Bool) (q : ExecQ W X T E Z)
    (s : MidC0State X T E) : PMF (ExecSpec W X T E Z q × MidC0State X T E) :=
  match q with
  | .inl (i, inp) =>
    if i = 1 then
      match inp, s with
      | .query, .done _ (some x) _ _ =>
        let r : Option (ZKOutput X) :=
          if isIdeal then
            (if Classical.propDecidable (∃ w, cfg.rel w x) |>.decide then some (.verified x)
             else none)
          else some (.verified x)
        PMF.pure (r, s)
      | _, _ => PMF.pure (none, s)
    else PMF.pure (none, s)
  | .inr (.inl (_, _)) => PMF.pure (.inl none, s)
  | .inr (.inr (.inl .initChallenge)) =>
    match s with
    | .idle => PMF.pure (.inr (.inl .ack), .pending false)
    | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl .readCommit)) => PMF.pure (.inr (.inl (.commitMsg none)), s)
  | .inr (.inr (.inl (.deliverCommit x t))) =>
    match s with
    | .pending recDel =>
      (cfg.sampleChallenge κ).eval.map fun e => (.inr (.inl .ack), .opened e x t recDel false)
    | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl .readResp)) => PMF.pure (.inr (.inl (.respMsg none)), s)
  | .inr (.inr (.inl (.deliverResp z))) =>
    match s with
    | .opened e x t recDel opDel =>
      let out := if (cfg.proto κ).verify x t e z then some x else none
      PMF.pure (.inr (.inl .ack), .done e out recDel opDel)
    | _ => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr (.inl (i, cx)))) =>
    if i = 0 then
      match cx, s with
      | .query, .idle => PMF.pure (.inr (.inr (.inl none)), .idle)
      | .query, .pending recDel =>
        PMF.pure (.inr (.inr (.inl (if recDel then some .receipt else none))), .pending recDel)
      | .query, .opened e x t recDel opDel =>
        let rv := if opDel then some (.opened e) else if recDel then some .receipt else none
        PMF.pure (.inr (.inr (.inl rv)), .opened e x t recDel opDel)
      | .query, .done e out recDel opDel =>
        let rv := if opDel then some (.opened e) else if recDel then some .receipt else none
        PMF.pure (.inr (.inr (.inl rv)), .done e out recDel opDel)
      | _, _ => PMF.pure (.inr (.inr (.inl none)), s)
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr bq))) =>
    match bq, s with
    | .query, .idle => PMF.pure (.inr (.inr (.inr none)), .idle)
    | .query, .pending recDel => PMF.pure (.inr (.inr (.inr (some .receipt))), .pending recDel)
    | .query, .opened e x t recDel opDel =>
      PMF.pure (.inr (.inr (.inr (some (.opened e)))), .opened e x t recDel opDel)
    | .query, .done e out recDel opDel =>
      PMF.pure (.inr (.inr (.inr (some (.opened e)))), .done e out recDel opDel)
    | .deliverCommit, .idle => PMF.pure (.inr (.inr (.inr none)), .idle)
    | .deliverCommit, .pending _ => PMF.pure (.inr (.inr (.inr none)), .pending true)
    | .deliverCommit, .opened e x t _ opDel =>
      PMF.pure (.inr (.inr (.inr none)), .opened e x t true opDel)
    | .deliverCommit, .done e out _ opDel =>
      PMF.pure (.inr (.inr (.inr none)), .done e out true opDel)
    | .deliverOpen, .idle => PMF.pure (.inr (.inr (.inr none)), .idle)
    | .deliverOpen, .pending recDel => PMF.pure (.inr (.inr (.inr none)), .pending recDel)
    | .deliverOpen, .opened e x t recDel opDel =>
      PMF.pure (.inr (.inr (.inr none)), .opened e x t recDel (if recDel then true else opDel))
    | .deliverOpen, .done e out recDel opDel =>
      PMF.pure (.inr (.inr (.inr none)), .done e out recDel (if recDel then true else opDel))

private noncomputable def relateC0Real (κ : ℕ) : MidC0State X T E → PMF (RealState cfg κ)
  | .idle => PMF.pure ((.idle, .idle), .idle)
  | .pending recDel => (cfg.sampleChallenge κ).eval.map fun e =>
      ((.idle, .committed e), .active e ⟨false, recDel, false⟩)
  | .opened e x t recDel opDel => PMF.pure ((.idle, .opened e x t),
      .active e { opened := true, recDelivered := recDel, openDelivered := opDel })
  | .done e out recDel opDel => PMF.pure ((.idle, .done out),
      .active e { opened := true, recDelivered := recDel, openDelivered := opDel })

private noncomputable def relateC0Ideal (κ : ℕ) : MidC0State X T E → PMF (IdealState X T E Z)
  | .idle => PMF.pure ({}, { corrupt0 := true })
  | .pending recDel => (cfg.sampleChallenge κ).eval.map fun e =>
      ({ fcom := .active e { opened := false, recDelivered := recDel, openDelivered := false },
         verifier := .committed e }, { corrupt0 := true })
  | .opened e x t recDel opDel => PMF.pure
      ({ fcom := .active e { opened := true, recDelivered := recDel, openDelivered := opDel },
         verifier := .opened e x t }, { corrupt0 := true })
  | .done e out recDel opDel =>
    let sf : ZKState X :=
      match out with
      | some x =>
        if Classical.propDecidable (∃ w, cfg.rel w x) |>.decide then
          { corrupt0 := true, stmt := some x, delivered := true }
        else { corrupt0 := true }
      | none => { corrupt0 := true }
    PMF.pure ({
      fcom := .active e ⟨true, recDel, opDel⟩
      verifier := .done out
    }, sf)

private theorem runWith_midC0_real [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) (prog : ProbOracleComp (ExecSpec W X T E Z) Bool) :
    (ProbOracleComp.runWith (midC0Step cfg κ false) prog .idle).map Prod.fst =
      (ProbOracleComp.runWith (realStep cfg κ {0}) prog ((.idle, .idle), .idle)).map Prod.fst
    := by
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hsim := ProbOracleComp.runWith_simulation
    (oracle := midC0Step cfg κ false) (oracle' := realStep cfg κ {0})
    (relate := relateC0Real cfg κ) ?_ prog .idle
  · have hfst := congrArg (PMF.map Prod.fst) hsim
    simpa [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.map_const, PMF.map,
      relateC0Real] using hfst
  · intro q s
    rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | (⟨i, cx⟩ | bq)))
    · rcases fin2_eq i with rfl | rfl
      · cases s <;> simp [midC0Step, realStep, relateC0Real, h0, PMF.map, Function.comp_def]
      · cases inp with
        | prove _ _ =>
          cases s <;> simp [midC0Step, realStep, relateC0Real, h1, PMF.map, Function.comp_def]
        | query =>
          cases s with
          | done _ ox _ _ =>
            cases ox <;> simp [midC0Step, realStep, relateC0Real, h1, PMF.map, Function.comp_def]
          | idle | pending _ | opened _ _ _ _ _ =>
            simp [midC0Step, realStep, relateC0Real, h1, PMF.map, Function.comp_def]
    · cases s <;> simp [midC0Step, realStep, relateC0Real, PMF.map, Function.comp_def]
    · cases oq with
      | initChallenge =>
        cases s <;> simp [midC0Step, realStep, relateC0Real, h1, valComStepInput,
          ValComState.committed, PMF.map, Function.comp_def]
      | readCommit =>
        cases s <;> simp [midC0Step, realStep, relateC0Real, h0, PMF.map, Function.comp_def]
      | deliverCommit x t =>
        cases s <;> simp [midC0Step, realStep, relateC0Real, h0, h1, valComApplyOpen, PMF.map,
          Function.comp_def]
      | readResp =>
        cases s <;> simp [midC0Step, realStep, relateC0Real, h0, PMF.map, Function.comp_def]
      | deliverResp z =>
        cases s <;> simp [midC0Step, realStep, relateC0Real, h0, h1, PMF.map, Function.comp_def]
    · rcases fin2_eq i with rfl | rfl
      · cases cx <;> cases s <;>
          simp [midC0Step, realStep, relateC0Real, h0, valComStepInput, valComReceiverView,
            PMF.map, Function.comp_def]
      · cases s <;> simp [midC0Step, realStep, relateC0Real, h1, PMF.map, Function.comp_def]
    · cases bq with
      | query | deliverCommit =>
        cases s <;> simp [midC0Step, realStep, relateC0Real, valComStepBackdoor,
          valComBackdoorView, valComApplyDeliverCommit, PMF.map, Function.comp_def]
      | deliverOpen =>
        cases s with
        | idle | pending _ =>
          simp [midC0Step, realStep, relateC0Real, valComStepBackdoor, valComApplyDeliverOpen,
            PMF.map, Function.comp_def]
        | opened _ _ _ rd _ | done _ _ rd _ =>
          cases rd <;> simp [midC0Step, realStep, relateC0Real, valComStepBackdoor,
            valComApplyDeliverOpen, PMF.map, Function.comp_def]

private theorem runWith_midC0_ideal [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} (κ : ℕ)
    (prog : ProbOracleComp (ExecSpec W X T E Z) Bool) :
    (ProbOracleComp.runWith (midC0Step cfg κ true) prog .idle).map Prod.fst =
      (ProbOracleComp.runWith (idealStep cfg simComp κ {0}) prog ({}, { corrupt0 := true })).map
        Prod.fst := by
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hsim := ProbOracleComp.runWith_simulation
    (oracle := midC0Step cfg κ true) (oracle' := idealStep cfg simComp κ {0})
    (relate := relateC0Ideal cfg κ) ?_ prog .idle
  · have hfst := congrArg (PMF.map Prod.fst) hsim
    simpa [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.map_const, PMF.map,
      relateC0Ideal] using hfst
  · intro q s
    rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | (⟨i, cx⟩ | bq)))
    · rcases fin2_eq i with rfl | rfl
      · cases s <;> simp [midC0Step, idealStep, relateC0Ideal, h0, PMF.map, Function.comp_def]
      · cases inp with
        | prove _ _ =>
          cases s <;> simp [midC0Step, idealStep, relateC0Ideal, h1, PMF.map, Function.comp_def]
        | query =>
          cases s with
          | idle | pending _ | opened _ _ _ _ _ =>
            simp [midC0Step, idealStep, relateC0Ideal, h1, PMF.map, Function.comp_def]
          | done e out recDel opDel =>
            cases out with
            | none => simp [midC0Step, idealStep, relateC0Ideal, h1]
            | some x =>
              classical
              by_cases hex : ∃ w, cfg.rel w x <;>
                simp [midC0Step, idealStep, relateC0Ideal, h1, hex]
    · cases s <;> simp [midC0Step, idealStep, relateC0Ideal, PMF.map, Function.comp_def]
    · cases oq with
      | initChallenge =>
        cases s <;> simp [midC0Step, idealStep, relateC0Ideal, h1, valComStepInput,
          ValComState.committed, PMF.map, Function.comp_def]
      | readCommit =>
        cases s <;> simp [midC0Step, idealStep, relateC0Ideal, h0, PMF.map, Function.comp_def]
      | deliverCommit x t =>
        cases s <;> simp [midC0Step, idealStep, relateC0Ideal, h0, h1, valComApplyOpen, PMF.map,
          Function.comp_def]
      | readResp =>
        cases s <;> simp [midC0Step, idealStep, relateC0Ideal, h0, PMF.map, Function.comp_def]
      | deliverResp z =>
        cases s with
        | idle | pending _ | done _ _ _ _ =>
          simp [midC0Step, idealStep, relateC0Ideal, h1, PMF.map, Function.comp_def]
        | opened e x t recDel opDel =>
          by_cases hvf : (cfg.proto κ).verify x t e z = true
          · classical
            by_cases hex : ∃ w, cfg.rel w x <;>
              simp [midC0Step, idealStep, relateC0Ideal, h0, h1, hvf, hex, fzkStepCorruptProve,
                fzkStepDeliver]
          · simp [midC0Step, idealStep, relateC0Ideal, h0, h1, hvf]
    · rcases fin2_eq i with rfl | rfl
      · cases cx <;> cases s <;>
          simp [midC0Step, idealStep, relateC0Ideal, h0, valComStepInput, valComReceiverView,
            PMF.map, Function.comp_def]
      · cases s <;> simp [midC0Step, idealStep, relateC0Ideal, h1, PMF.map, Function.comp_def]
    · cases bq with
      | query | deliverCommit =>
        cases s <;> simp [midC0Step, idealStep, relateC0Ideal, valComStepBackdoor,
          valComBackdoorView, valComApplyDeliverCommit, PMF.map, Function.comp_def]
      | deliverOpen =>
        cases s with
        | idle | pending _ =>
          simp [midC0Step, idealStep, relateC0Ideal, valComStepBackdoor, valComApplyDeliverOpen,
            PMF.map, Function.comp_def]
        | opened _ _ _ rd _ | done _ _ rd _ =>
          cases rd <;> simp [midC0Step, idealStep, relateC0Ideal, valComStepBackdoor,
            valComApplyDeliverOpen, PMF.map, Function.comp_def]

private noncomputable def midC0FlagStep (κ : ℕ) (isIdeal : Bool) (q : ExecQ W X T E Z)
    (s : MidC0State X T E) : PMF (ExecSpec W X T E Z q × (MidC0State X T E × Bool)) :=
  match q, s with
  | .inr (.inr (.inl (.deliverCommit x t))), .pending recDel =>
    (cfg.sampleChallenge κ).eval.map fun e =>
      let bad : Bool :=
        (Classical.propDecidable ((¬ ∃ w, cfg.rel w x) ∧ ∃ z, (cfg.proto κ).Accepts x t e z)).decide
      (.inr (.inl .ack), (.opened e x t recDel false, bad))
  | .inl (1, .query), .done e (some x) recDel opDel =>
    let r : Option (ZKOutput X) :=
      if isIdeal then
        (if (Classical.propDecidable (∃ w, cfg.rel w x)).decide then some (.verified x) else none)
      else some (.verified x)
    let bad : Bool := (Classical.propDecidable (¬ ∃ w, cfg.rel w x)).decide
    PMF.pure (r, (.done e (some x) recDel opDel, bad))
  | q, s => (midC0Step cfg κ isIdeal q s).map fun x => (x.1, (x.2, false))

private theorem midC0FlagStep_map_fst (κ : ℕ) (isIdeal : Bool) (q : ExecQ W X T E Z)
    (s : MidC0State X T E) :
    (midC0FlagStep cfg κ isIdeal q s).map (Prod.map id Prod.fst) =
      midC0Step cfg κ isIdeal q s := by
  have hmapid : ∀ {α : Type} (μ : PMF α), μ.map (fun x => x) = μ := PMF.map_id
  rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | (⟨i, cx⟩ | bq)))
  · rcases fin2_eq i with rfl | rfl
    · simp [midC0FlagStep, PMF.map_comp, Function.comp_def, hmapid]
    · cases inp with
      | prove _ _ =>
        cases s <;> simp [midC0FlagStep, PMF.map_comp, Function.comp_def, hmapid]
      | query =>
        cases s with
        | done _ ox _ _ =>
          cases ox <;> simp [midC0FlagStep, midC0Step]
        | idle | pending _ | opened _ _ _ _ _ =>
          simp [midC0FlagStep, PMF.map_comp, Function.comp_def, hmapid]
  · simp [midC0FlagStep, PMF.map_comp, Function.comp_def, hmapid]
  · cases oq <;> cases s <;> simp [midC0FlagStep, midC0Step, PMF.map_comp, Function.comp_def]
  · simp [midC0FlagStep, PMF.map_comp, Function.comp_def, hmapid]
  · simp [midC0FlagStep, PMF.map_comp, Function.comp_def, hmapid]

private def goodC0 (κ : ℕ) : MidC0State X T E → Prop
  | .idle | .pending _ => True
  | .opened e x t _ _ => (∃ w, cfg.rel w x) ∨ ¬ ∃ z, (cfg.proto κ).Accepts x t e z
  | .done _ (some x) _ _ => ∃ w, cfg.rel w x
  | .done _ none _ _ => True

private def armedC0 {X T E : Type} : MidC0State X T E → Bool
  | .idle | .pending _ => true
  | .opened _ _ _ _ _ | .done _ _ _ _ => false

public section

/-- Dummy-adversary distinguishing bound for corrupted prover (`C = {0}`): error at most `α κ`. -/
theorem advantage_sigmaZK_C0 [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {pCom pCh pSim : Polynomial ℕ}
    {δ α : ℕ → ℝ≥0} (hsec : SigmaZKSecurity cfg simComp pCom pCh pSim δ α) (κ : ℕ)
    (Env : Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
    (z : List Bool) :
    advantage (sigmaZKProtocol cfg) (fzk cfg.rel).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
        (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
      (sigmaZKSim cfg simComp) ({0} : Finset (Fin 2)) Env κ z ≤ α κ := by
  have hreal := exec_real_eq_runWith cfg ({0} : Finset (Fin 2)) Env κ z
  have hideal := exec_ideal_eq_runWith cfg simComp ({0} : Finset (Fin 2)) Env κ z
  have hmidR := runWith_midC0_real cfg κ (Env κ z)
  have hmidI := runWith_midC0_ideal cfg (simComp := simComp) κ (Env κ z)
  have hiub : ProbOracleComp.IdenticalUntilBad
      (OracleComp.withBadFlag (midC0FlagStep cfg κ false))
      (OracleComp.withBadFlag (midC0FlagStep cfg κ true)) OracleComp.FlagBad := by
    apply ProbOracleComp.identicalUntilBad_withBadFlag
    intro q s a s'
    rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | (⟨i, cx⟩ | bq)))
    · rcases fin2_eq i with rfl | rfl
      · simp [midC0FlagStep, midC0Step]
      · cases inp with
        | prove _ _ => simp [midC0FlagStep, midC0Step]
        | query =>
          cases s with
          | done e ox recDel opDel =>
            cases ox with
            | none => simp [midC0FlagStep, midC0Step]
            | some x =>
              classical
              by_cases hex : ∃ w, cfg.rel w x <;> simp [midC0FlagStep, hex]
          | idle | pending _ | opened _ _ _ _ _ => simp [midC0FlagStep, midC0Step]
    · simp [midC0FlagStep, midC0Step]
    · cases oq <;> cases s <;> simp [midC0FlagStep, midC0Step]
    · simp [midC0FlagStep, midC0Step]
    · simp [midC0FlagStep, midC0Step]
  have hbad : (ProbOracleComp.runWith (OracleComp.withBadFlag (midC0FlagStep cfg κ false))
      (Env κ z) (.idle, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤ (α κ : ℝ≥0∞) := by
    have h := oneShotBad_le_pair (step := midC0FlagStep cfg κ false) (good := goodC0 cfg κ)
      (armed := armedC0) (ε := (α κ : ℝ≥0∞)) (hstep := ?_) (Env κ z) .idle trivial
    · simpa [armedC0] using h
    · intro q s hs
      rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | (⟨i, cx⟩ | bq)))
      · left
        rcases fin2_eq i with rfl | rfl
        · simp only [midC0FlagStep, midC0Step, Fin.reduceEq, ↓reduceIte, pmf_map_pure,
            PMF.mem_support_pure_iff]
          rintro ⟨a, ⟨s', b⟩⟩ h; injection h with _ h2; injection h2 with h2 hb
          subst h2; subst hb; exact ⟨rfl, hs, id⟩
        · cases inp with
          | prove _ _ =>
            simp only [midC0FlagStep, midC0Step, ↓reduceIte, pmf_map_pure,
              PMF.mem_support_pure_iff]
            rintro ⟨a, ⟨s', b⟩⟩ h; injection h with _ h2; injection h2 with h2 hb
            subst h2; subst hb; exact ⟨rfl, hs, id⟩
          | query =>
            cases s with
            | idle | pending _ | opened _ _ _ _ _ =>
              simp only [midC0FlagStep, midC0Step, ↓reduceIte, pmf_map_pure,
                PMF.mem_support_pure_iff]
              rintro ⟨a, ⟨s', b⟩⟩ h; injection h with _ h2; injection h2 with h2 hb
              subst h2; subst hb; exact ⟨rfl, hs, id⟩
            | done e ox recDel opDel =>
              cases ox with
              | none =>
                simp only [midC0FlagStep, midC0Step, ↓reduceIte, pmf_map_pure,
                  PMF.mem_support_pure_iff]
                rintro ⟨a, ⟨s', b⟩⟩ h; injection h with _ h2; injection h2 with h2 hb
                subst h2; subst hb; exact ⟨rfl, hs, id⟩
              | some x =>
                have hex : ∃ w, cfg.rel w x := hs
                simp only [midC0FlagStep, hex, not_true_eq_false, decide_false,
                  PMF.mem_support_pure_iff]
                rintro ⟨a, ⟨s', b⟩⟩ h; injection h with _ h2; injection h2 with h2 hb
                subst h2; subst hb; exact ⟨rfl, hs, id⟩
      · left
        simp only [midC0FlagStep, midC0Step, pmf_map_pure, PMF.mem_support_pure_iff]
        rintro ⟨a, ⟨s', b⟩⟩ h; injection h with _ h2; injection h2 with h2 hb
        subst h2; subst hb; exact ⟨rfl, hs, id⟩
      · cases oq with
        | initChallenge =>
          left
          cases s with
          | idle =>
            simp only [midC0FlagStep, midC0Step, pmf_map_pure, PMF.mem_support_pure_iff]
            rintro ⟨a, ⟨s', b⟩⟩ h; injection h with _ h2; injection h2 with h2 hb
            subst h2; subst hb; exact ⟨rfl, trivial, fun _ => rfl⟩
          | pending _ | opened _ _ _ _ _ | done _ _ _ _ =>
            simp only [midC0FlagStep, midC0Step, pmf_map_pure, PMF.mem_support_pure_iff]
            rintro ⟨a, ⟨s', b⟩⟩ h; injection h with _ h2; injection h2 with h2 hb
            subst h2; subst hb; exact ⟨rfl, hs, id⟩
        | readCommit | readResp =>
          left
          simp only [midC0FlagStep, midC0Step, pmf_map_pure, PMF.mem_support_pure_iff]
          rintro ⟨a, ⟨s', b⟩⟩ h; injection h with _ h2; injection h2 with h2 hb
          subst h2; subst hb; exact ⟨rfl, hs, id⟩
        | deliverCommit x t =>
          cases s with
          | pending recDel =>
            right
            refine ⟨rfl, ?_, ?_⟩
            · rintro ⟨a, ⟨s', b⟩⟩ hy hb
              simp only [midC0FlagStep, PMF.mem_support_map_iff] at hy
              rcases hy with ⟨e, _, heq⟩
              injection heq with _ h2; injection h2 with hs' hb'
              subst hs'; subst hb
              refine ⟨?_, rfl⟩
              simp only [decide_eq_false_iff_not, not_and] at hb'
              by_cases hex : ∃ w, cfg.rel w x
              · exact Or.inl hex
              · exact Or.inr (hb' hex)
            · simp only [midC0FlagStep, PMF.toOuterMeasure_map_apply]
              let S : Set E := {e | (¬ ∃ w, cfg.rel w x) ∧ ∃ z, (cfg.proto κ).Accepts x t e z}
              have hpre : (fun e : E =>
                  ((.inr (.inl .ack) :
                      ExecSpec W X T E Z (.inr (.inr (.inl (.deliverCommit x t))))),
                   (MidC0State.opened e x t recDel false,
                    (Classical.propDecidable
                      ((¬ ∃ w, cfg.rel w x) ∧ ∃ z, (cfg.proto κ).Accepts x t e z)).decide))) ⁻¹'
                  {y | OracleComp.FlagBad y.2} = S := by
                ext e; simp [S, OracleComp.FlagBad]
              rw [hpre]
              apply toOuterMeasure_subsingleton_le (cfg.sampleChallenge κ).eval _
                (hsec.challenge_atom κ)
              intro e₁ he₁ e₂ he₂
              by_contra hne
              obtain ⟨extract, hsound⟩ := hsec.sound κ
              obtain ⟨z₁, hz₁⟩ := he₁.2
              obtain ⟨z₂, hz₂⟩ := he₂.2
              exact he₁.1 (hsound.exists_witness hne hz₁ hz₂)
          | idle | opened _ _ _ _ _ | done _ _ _ _ =>
            left
            simp only [midC0FlagStep, midC0Step, pmf_map_pure, PMF.mem_support_pure_iff]
            rintro ⟨a, ⟨s', b⟩⟩ h; injection h with _ h2; injection h2 with h2 hb
            subst h2; subst hb; exact ⟨rfl, hs, id⟩
        | deliverResp z =>
          left
          cases s with
          | idle | pending _ | done _ _ _ _ =>
            simp only [midC0FlagStep, midC0Step, pmf_map_pure, PMF.mem_support_pure_iff]
            rintro ⟨a, ⟨s', b⟩⟩ h; injection h with _ h2; injection h2 with h2 hb
            subst h2; subst hb; exact ⟨rfl, hs, id⟩
          | opened e x t recDel opDel =>
            simp only [midC0FlagStep, midC0Step, pmf_map_pure, PMF.mem_support_pure_iff]
            rintro ⟨a, ⟨s', b⟩⟩ h; injection h with _ h2; injection h2 with h2 hb
            subst h2; subst hb
            refine ⟨rfl, ?_, fun h => (Bool.false_ne_true h).elim⟩
            by_cases hvf : (cfg.proto κ).verify x t e z = true
            · simp only [hvf, ↓reduceIte, goodC0]
              rcases hs with hex | hno
              · exact hex
              · exact (hno ⟨z, hvf⟩).elim
            · simp [hvf, goodC0]
      · left
        rcases fin2_eq i with rfl | rfl
        · cases cx <;> cases s <;>
            (simp only [midC0FlagStep, midC0Step, ↓reduceIte, pmf_map_pure,
              PMF.mem_support_pure_iff];
             rintro ⟨a, ⟨s', b⟩⟩ h; injection h with _ h2; injection h2 with h2 hb;
             subst h2; subst hb; exact ⟨rfl, hs, id⟩)
        · simp only [midC0FlagStep, midC0Step, Fin.reduceEq, ↓reduceIte, pmf_map_pure,
            PMF.mem_support_pure_iff]
          rintro ⟨a, ⟨s', b⟩⟩ h; injection h with _ h2; injection h2 with h2 hb
          subst h2; subst hb; exact ⟨rfl, hs, id⟩
      · left
        cases bq <;>
          (cases s with
          | idle | pending _ | opened _ _ _ _ _ =>
            simp only [midC0FlagStep, midC0Step, pmf_map_pure, PMF.mem_support_pure_iff]
            rintro ⟨a, ⟨s', b⟩⟩ h; injection h with _ h2; injection h2 with h2 hb
            subst h2; subst hb; exact ⟨rfl, hs, id⟩
          | done _ ox _ _ =>
            cases ox <;>
              (simp only [midC0FlagStep, midC0Step, pmf_map_pure, PMF.mem_support_pure_iff];
               rintro ⟨a, ⟨s', b⟩⟩ h; injection h with _ h2; injection h2 with h2 hb;
               subst h2; subst hb; exact ⟨rfl, hs, id⟩))
  have hcloseFlag := hiub.closeTo_run (Env κ z) (.idle, false) |>.mono hbad
  have hcloseFst := hcloseFlag.map Prod.fst
  have hmargF : (ProbOracleComp.runWith (OracleComp.withBadFlag (midC0FlagStep cfg κ false))
      (Env κ z) (.idle, false)).map Prod.fst =
      (ProbOracleComp.runWith (midC0Step cfg κ false) (Env κ z) .idle).map Prod.fst := by
    have := ProbOracleComp.runWith_withBadFlag_map_fst (midC0FlagStep cfg κ false)
      (midC0Step cfg κ false) (midC0FlagStep_map_fst cfg κ false) (Env κ z) .idle false
    simpa [PMF.map_comp, Function.comp_def] using congrArg (PMF.map Prod.fst) this
  have hmargT : (ProbOracleComp.runWith (OracleComp.withBadFlag (midC0FlagStep cfg κ true))
      (Env κ z) (.idle, false)).map Prod.fst =
      (ProbOracleComp.runWith (midC0Step cfg κ true) (Env κ z) .idle).map Prod.fst := by
    have := ProbOracleComp.runWith_withBadFlag_map_fst (midC0FlagStep cfg κ true)
      (midC0Step cfg κ true) (midC0FlagStep_map_fst cfg κ true) (Env κ z) .idle false
    simpa [PMF.map_comp, Function.comp_def] using congrArg (PMF.map Prod.fst) this
  unfold advantage
  rw [← Game.closeTo_iff_advantage_le]
  simp only [Finset.mem_singleton, decide_true] at hideal
  rw [hreal, hideal, ← hmidR, ← hmidI, ← hmargF, ← hmargT]
  exact hcloseFst

end

end Cslib.Crypto.Protocols.UC.SigmaZKInternal
