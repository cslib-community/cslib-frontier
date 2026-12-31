/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Impossibility.CommitmentLaws
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Dummy
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Impossibility.CommitmentConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.SuppCases

/-!
# Canetti-Fischlin Plain-Model Impossibility in `UC.TypedPush`

This module lifts the plain-model UC bit-commitment impossibility results of
`CslibFrontier/Crypto/Protocols/UC/Impossibility/Commitment.lean` and
`CslibFrontier/Crypto/Protocols/UC/Impossibility/CommitmentConcrete.lean` into the statically typed
single-token push runtime `Cslib.Crypto.Protocols.UC.TypedPush` (original library adaptation;
background context: [CanettiFischlin2001], Theorem 6, and [Canetti2020]), building on the native
environments and execution laws in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Impossibility/CommitmentDefs.lean` and
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Impossibility/CommitmentLaws.lean`.

It provides both layers:

1. **Pull-bridge concrete trade-off:**
   `acceptProb_add_le_of_ucTypedPushGame_indistinguishableWithin` lifts
   `acceptProb_add_le_of_indistinguishableWithin` directly to `ucTypedPushGame` whenever the four
   scheduler fuels meet `ucPullBridgeFuel`.
2. **Native push-semantics impossibility:** proves the ideal-world binding inequality for *every*
   native push adversary `S₀` (no call, cascade, or fuel hypothesis needed), and derives the
   quantitative trade-off plus concrete and asymptotic impossibility theorems for
   `ucPushProtocol scheme.toProtocol C` vs. `ucPushProtocol fcom.toProtocol C` under
   `PushEmulatesDummyWithin`, `PushEmulatesWithin`, and `PushEmulates`.

## Model and scope

This is an adaptation and special case of [CanettiFischlin2001], Theorem 6, in the **statistical,
unbounded-local-computation, call-bounded, single-token push runtime** with fixed static port
wiring (not Canetti's PPT ITM UC model). In particular:
- `PlainCommitmentScheme` sends exactly one commitment message and one opening message;
- budgets count sampling calls, external queries, reply-cascade rounds, and environment emissions,
  not Turing-machine or Word-RAM running time;
- the native push impossibility results allow *independent* simulators `S₁` (for `C = {1}`) and
  `S₀` (for `C = {0}`), and allow `S₁` and `S₀` to yield or halt freely, while still fixing each
  simulator before the environment is chosen (environment-dependent simulators are not covered);
- the asymptotic result assumes `1 + c ≤ scheme.acceptProb κ false + scheme.acceptProb κ true`
  eventually for a constant `c > 0`.

## Main results

* `acceptProb_add_le_of_ucTypedPushGame_indistinguishableWithin`: concrete `ucTypedPushGame`
  trade-off lifting `acceptProb_add_le_of_indistinguishableWithin`.
* `succProbability_pushExec_fcom_pushCorruptCommitterEnv_add_le_one`: ideal-world binding
  inequality for every native push adversary `S₀` and every scheduler fuel.
* `acceptProb_add_le_one_add_pushAdvantage`: quantitative native `UC.TypedPush` Canetti-Fischlin
  trade-off.
* `not_pushEmulatesDummyWithin_fcom`, `not_pushEmulatesWithin_fcom`, `not_pushEmulates_fcom`,
  `not_pushEmulates_fcom_of_perfectlyComplete`: concrete and asymptotic native `UC.TypedPush`
  impossibility of plain-model UC bit commitment.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2
  and Theorem 6 (background inspiration for this narrower statistical, call-bounded adaptation).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and single-token push
  activation context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Pull-bridge concrete trade-off (`ucTypedPushGame`) -/

section PullBridgeConcrete

/-- **Concrete `ucTypedPushGame` trade-off** lifting `acceptProb_add_le_of_indistinguishableWithin`
across the pull-to-push bridge `ucTypedPushGame` whenever the four scheduler fuels meet
`ucPullBridgeFuel`. -/
theorem acceptProb_add_le_of_ucTypedPushGame_indistinguishableWithin {CommitMsg OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {S₁ S₀ : PlainCommitmentSim CommitMsg OpenMsg} {κ pV tS tS₀ : ℕ} (z : List Bool)
    (hV : ∀ c o, (scheme.verify κ c o).IsQueryBounded pV)
    (hS : (S₁ κ {1}).IsBounded tS)
    (hS₀ : ∀ q s, ProbOracleComp.IsQueryBounded (((S₀ κ {0}).handle q).run s) tS₀)
    {fuel₁R fuel₁I fuel₀R fuel₀I : ℕ → List Bool → ℕ}
    (hf₁R : ucPullBridgeFuel (pV + 4) 1 ≤ fuel₁R κ z)
    (hf₁I : ucPullBridgeFuel (pV + 4) tS ≤ fuel₁I κ z)
    (hf₀R : ucPullBridgeFuel (3 * tS + 4) 1 ≤ fuel₀R κ z)
    (hf₀I : ucPullBridgeFuel (3 * tS + 4) tS₀ ≤ fuel₀I κ z)
    {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (h1 : Game.IndistinguishableWithin
      (ucTypedPushGame scheme.toProtocol (dummyAdversary 2 _ _) fuel₁R)
      (ucTypedPushGame fcom.toProtocol S₁ fuel₁I)
      (fun κ' q test => test.corrupted = {1} ∧ test.aux = z ∧ ucWithinCalls κ' q test) ε₁)
    (h0 : Game.IndistinguishableWithin
      (ucTypedPushGame scheme.toProtocol (dummyAdversary 2 _ _) fuel₀R)
      (ucTypedPushGame fcom.toProtocol S₀ fuel₀I)
      (fun κ' q test => test.corrupted = {0} ∧ test.aux = z ∧ ucWithinCalls κ' q test) ε₀) :
    scheme.acceptProb κ false + scheme.acceptProb κ true ≤
      1 + 2 * ε₁ κ (pV + 4) + 2 * ε₀ κ (3 * tS + 4) := by
  have hD : ∀ (C : Finset (Fin 2)) q s,
      ProbOracleComp.IsQueryBounded (((dummyAdversary 2
        (UC.RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
        (UC.RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)) κ C).handle q).run s) 1 :=
    fun _ q s => by
      dsimp only [dummyAdversary, Machine.id, StateT.lift, StateT.run]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr q))
  have h1Eq (b : Bool) :
      Game.advantage
        (UC.exec scheme.toProtocol (dummyAdversary 2 _ _) {1}
          (corruptReceiverEnv scheme b) κ z).eval
        (UC.exec fcom.toProtocol S₁ {1} (corruptReceiverEnv scheme b) κ z).eval ≤
        ε₁ κ (pV + 4) := by
    have hZ := isQueryBounded_corruptReceiverEnv hV b z
    have hZE : ProbOracleComp.IsQueryBounded (corruptReceiverEnv scheme b κ z) (pV + 4) :=
      hZ.of_le fun q => by cases q <;> simp
    have ht := h1 κ (pV + 4) ⟨{1}, corruptReceiverEnv scheme b, z⟩ ⟨rfl, rfl, hZ⟩
    rw [ucTypedPushGame_eq_ucGame _ _ _ hZE (hD {1}) hf₁R,
      ucTypedPushGame_eq_ucGame _ _ _ hZE
        (fun q s => (hS.2 q s).of_le fun q' => by cases q' <;> simp) hf₁I] at ht
    exact ht
  have h0Eq (b : Bool) :
      Game.advantage
        (UC.exec scheme.toProtocol (dummyAdversary 2 _ _) {0}
          (corruptCommitterEnv S₁ b) κ z).eval
        (UC.exec fcom.toProtocol S₀ {0} (corruptCommitterEnv S₁ b) κ z).eval ≤
        ε₀ κ (3 * tS + 4) := by
    have hZ := isQueryBounded_corruptCommitterEnv hS b z
    have hZE : ProbOracleComp.IsQueryBounded (corruptCommitterEnv S₁ b κ z) (3 * tS + 4) :=
      hZ.of_le fun q => by cases q <;> simp
    have ht := h0 κ (3 * tS + 4) ⟨{0}, corruptCommitterEnv S₁ b, z⟩ ⟨rfl, rfl, hZ⟩
    rw [ucTypedPushGame_eq_ucGame _ _ _ hZE (hD {0}) hf₀R,
      ucTypedPushGame_eq_ucGame _ _ _ hZE hS₀ hf₀I] at ht
    exact ht
  have htr := acceptProb_add_le_one_add_advantage scheme S₁ S₀ κ z
  have hrF := h1Eq false
  have hrT := h1Eq true
  have hcF := h0Eq false
  have hcT := h0Eq true
  calc
    scheme.acceptProb κ false + scheme.acceptProb κ true ≤
        1 + ε₁ κ (pV + 4) + ε₁ κ (pV + 4) + ε₀ κ (3 * tS + 4) + ε₀ κ (3 * tS + 4) :=
      htr.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hrF) hrT) hcF) hcT)
    _ = 1 + 2 * ε₁ κ (pV + 4) + 2 * ε₀ κ (3 * tS + 4) := by ring

end PullBridgeConcrete

/-! ### Ideal-world binding for arbitrary native push adversaries -/

section IdealBinding

variable {CommitMsg OpenMsg : Type}

private theorem succProb_bind_add_le_one {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (h : ∀ a ∈ p.support, Game.succProbability (f a) + Game.succProbability (g a) ≤ 1) :
    Game.succProbability (p.bind f) + Game.succProbability (p.bind g) ≤ 1 := by
  have hsum (k : α → PMF Bool) : Summable (fun a => (p a).toReal * (k a true).toReal) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (by simpa [Game.coe_succProbability] using
          NNReal.coe_le_coe.mpr (Game.succProbability_le_one (k a))))
      (Probability.PMF.summable_toReal p)
  have hle (a) (ha : a ∈ p.support) : (f a true).toReal + (g a true).toReal ≤ 1 := by
    simpa only [NNReal.coe_add, NNReal.coe_one, Game.coe_succProbability] using
      NNReal.coe_le_coe.mpr (h a ha)
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_one, Game.coe_succProbability,
    Probability.PMF.bind_apply_toReal_tsum, ← (hsum f).tsum_add (hsum g)]
  refine (tsum_congr fun a => (mul_add _ _ _).symm).trans_le ?_
  refine Probability.PMF.tsum_toReal_mul_le_of_support p ?_ hle
  refine Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun a => ?_) (Probability.PMF.summable_toReal p)
  by_cases ha : a ∈ p.support
  · exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hle a ha)
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

private theorem succProb_bind_eq_zero {α : Type} (p : PMF α) (f : α → PMF Bool)
    (h : ∀ a ∈ p.support, Game.succProbability (f a) = 0) :
    Game.succProbability (p.bind f) = 0 := by
  rw [← NNReal.coe_eq_zero, Game.coe_succProbability, Probability.PMF.bind_apply_toReal_tsum]
  refine (tsum_congr fun a => ?_).trans tsum_zero
  by_cases ha : a ∈ p.support
  · have hf := congrArg (fun x : ℝ≥0 => (x : ℝ)) (h a ha)
    rw [Game.coe_succProbability, NNReal.coe_zero] at hf
    simp [hf]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

private def commEnvBeforeOpen {St : Type} : CommEnvState St → Bool
  | .start | .afterDeliverCommit _ _ | .afterRecQuery _ _ => true
  | .afterDeliverOpen | .afterOpenQuery | .done => false

private def commEnvAfterReceipt {St : Type} : CommEnvState St → Prop
  | .afterDeliverOpen | .afterOpenQuery | .done => True
  | _ => False

private def FcomReceiptLocked {AdvQ AdvR : Type}
    (ts : SchedulerState (ucEnvSig 2 CommitmentInput CommitmentOutput AdvQ AdvR)
      (ucNodeSig 2 CommitmentInput CommitmentOutput
        CommitmentBackdoor (Option CommitmentOutput) AdvQ AdvR))
    (sP : CommitmentState) : Prop :=
  ts.token = .env (.deliver ⟨PushEnvIn.partyReply, some .receipt⟩) →
    ∃ bStar phase, sP = .active bStar phase

private theorem mem_support_close_sample_pure {α : Type} {a x : α}
    (h : x ∈ (Machine.closeProgram (ProbOracleComp.sample (pure a))).eval.support) : x = a := by
  rw [Machine.closeProgram_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
  exact h

private theorem fcom_active_step_preserves (κ : ℕ) (bStar : Bool) (phase : CommitmentPhase)
    (q : UC.RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
    (x : UC.RoutedNetR CommitmentOutput (Option CommitmentOutput) × CommitmentState)
    (hx : x ∈ (Machine.closeProgram
      (((UC.corruptRouter {0} (fcom.toProtocol κ {0})).handle (.inr q)).run
        (.active bStar phase))).eval.support) :
    ∃ phase', x.2 = .active bStar phase' := by
  rcases q with ⟨i, y⟩ | q
  · fin_cases i <;> cases y <;> rcases phase with ⟨_ | _, _ | _, _ | _⟩ <;>
      (dsimp only [UC.corruptRouter, fcom, fcomVal, IdealFunctionality.toProtocol,
        ValComState.stepInput, ValComState.applyOpen, StateT.run, Pure.pure, StateT.pure] at hx;
       have := mem_support_close_sample_pure hx; subst this; exact ⟨_, rfl⟩)
  · cases q <;> rcases phase with ⟨_ | _, _ | _, _ | _⟩ <;>
      (dsimp only [UC.corruptRouter, fcom, fcomVal, IdealFunctionality.toProtocol,
        ValComState.stepBackdoor, ValComState.applyDeliverCommit, ValComState.applyDeliverOpen,
        StateT.run, Pure.pure, StateT.pure] at hx;
       have := mem_support_close_sample_pure hx; subst this; exact ⟨_, rfl⟩)

private theorem fcom_active_party_preserves (κ : ℕ) (bStar : Bool) (phase : CommitmentPhase)
    (i : Fin 2) (y : CommitmentInput)
    (x : Option CommitmentOutput × CommitmentState)
    (hx : x ∈ (Machine.closeProgram
      (((UC.corruptRouter {0} (fcom.toProtocol κ {0})).handle (.inl (i, y))).run
        (.active bStar phase))).eval.support) :
    x.1 ≠ some (.opened (!bStar)) ∧ ∃ phase', x.2 = .active bStar phase' := by
  fin_cases i <;> cases y <;> rcases phase with ⟨_ | _, _ | _, _ | _⟩ <;> cases bStar <;>
    (dsimp only [UC.corruptRouter, fcom, fcomVal, IdealFunctionality.toProtocol,
      ValComState.stepInput, ValComState.receiverView, ValComState.applyOpen, StateT.run,
      Pure.pure, StateT.pure] at hx;
     have h := mem_support_close_sample_pure hx; subst h; exact ⟨by simp, _, rfl⟩)

private theorem fcom_receipt_implies_active (κ : ℕ) (sP : CommitmentState)
    (i : Fin 2) (y : CommitmentInput)
    (x : Option CommitmentOutput × CommitmentState)
    (hx : x ∈ (Machine.closeProgram
      (((UC.corruptRouter {0} (fcom.toProtocol κ {0})).handle (.inl (i, y))).run sP)).eval.support)
    (hrec : x.1 = some .receipt) :
    ∃ bStar phase, x.2 = .active bStar phase := by
  cases sP with
  | idle =>
    fin_cases i <;> cases y <;>
      (dsimp only [UC.corruptRouter, fcom, fcomVal, IdealFunctionality.toProtocol,
        ValComState.stepInput, ValComState.receiverView, ValComState.applyOpen, StateT.run,
        Pure.pure, StateT.pure] at hx;
       have h := mem_support_close_sample_pure hx; subst h; simp at hrec)
  | active bStar phase =>
    obtain ⟨_, phase', hp'⟩ := fcom_active_party_preserves κ bStar phase i y x hx
    exact ⟨bStar, phase', hp'⟩

private theorem fcomReceiptLocked_step
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (S₀ : PushCommitmentSim CommitMsg OpenMsg)
    (b : Bool) (κ : ℕ) {ts ts' : SchedulerState _ _}
    {st st' : SystemState (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
      (pushCorruptCommitterEnv S₁ b κ))}
    (hlock : FcomReceiptLocked ts (st.node .proto))
    (hstep : (ts', st') ∈ (step _ ts st).eval.support) :
    FcomReceiptLocked ts' (st'.node .proto) := by
  unfold step at hstep
  cases ho : ts.output with
  | some _ =>
    simp only [ho, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hstep
    rcases hstep with ⟨rfl, rfl⟩
    exact hlock
  | none =>
    cases ht : ts.token with
    | env d =>
      simp only [ho, ht] at hstep
      supp_cases hstep with ⟨⟨o, _⟩, _, rfl, rfl⟩
      cases o with
      | emit p _ =>
        cases p <;> simp [FcomReceiptLocked, SchedulerState.stepEnv, execSystem,
          pushWiring, ActiveToken.ofDest]
      | decide _ =>
        exact hlock
    | node i inp =>
      by_cases hh : i ∈ ts.halted
      · simp only [ho, ht, hh, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hstep
        rcases hstep with ⟨rfl, rfl⟩; simp [FcomReceiptLocked]
      · simp only [ho, ht, hh, ↓reduceIte] at hstep
        supp_cases hstep with ⟨⟨o, s'⟩, hhand, rfl, rfl⟩
        cases i with
        | adv =>
          cases o with
          | emit p _ =>
            cases p <;> simp [FcomReceiptLocked, SchedulerState.stepNode, execSystem,
              pushWiring, ActiveToken.ofDest]
          | yield | halt =>
            simp [FcomReceiptLocked, SchedulerState.stepNode]
        | proto =>
          rcases inp with ⟨_ | _, q⟩
          · dsimp only [execSystem, ucProtoComp] at hhand
            supp_cases hhand with ⟨x, hx, hEq⟩; cases hEq
            intro h
            have hrec : x.1 = some .receipt := by
              simpa [SchedulerState.stepNode, execSystem, pushWiring, ActiveToken.ofDest] using h
            rw [SystemState.updateNode_node_self]
            exact fcom_receipt_implies_active κ (st.node .proto) q.1 q.2 x hx hrec
          · dsimp only [execSystem, ucProtoComp] at hhand
            supp_cases hhand with ⟨x, _, hEq⟩; cases hEq
            simp [FcomReceiptLocked, SchedulerState.stepNode, execSystem,
              pushWiring, ActiveToken.ofDest]

private theorem lockedPostInv_step
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (S₀ : PushCommitmentSim CommitMsg OpenMsg)
    (bStar : Bool) (κ : ℕ) {ts ts' : SchedulerState _ _}
    {st st' : SystemState (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
      (pushCorruptCommitterEnv S₁ (!bStar) κ))}
    (ho : ts.output ≠ some true)
    (hact : ∃ phase, st.node .proto = .active bStar phase)
    (hpost : commEnvAfterReceipt st.env)
    (htok : ts.token ≠ .env (.deliver ⟨PushEnvIn.partyReply, some (.opened (!bStar))⟩))
    (hst : (ts', st') ∈ (step _ ts st).eval.support) :
    ts'.output ≠ some true ∧ (∃ phase, st'.node .proto = .active bStar phase) ∧
      commEnvAfterReceipt st'.env ∧
      ts'.token ≠ .env (.deliver ⟨PushEnvIn.partyReply, some (.opened (!bStar))⟩) := by
  have hnot0 : ∀ {α : Type} {x y : α}, (PMF.pure y x = 0 → False) → x = y := fun h => by
    by_contra hne; exact h (by simp [PMF.pure_apply, hne])
  unfold step at hst
  cases h0 : ts.output with
  | some _ =>
    simp only [h0, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hst
    rcases hst with ⟨rfl, rfl⟩; exact ⟨ho, hact, hpost, htok⟩
  | none =>
    cases h1 : ts.token with
    | env d =>
      simp only [h0, h1] at hst
      supp_cases hst with ⟨⟨o, e'⟩, hhand, rfl, rfl⟩
      cases hs : st.env <;> simp [hs, commEnvAfterReceipt] at hpost <;>
        (rw [hs] at hhand; rcases d with _ | ⟨p, r⟩ | _ <;> (try cases p) <;>
          (simp only [execSystem, pushCorruptCommitterEnv, ProbComp.eval_pure] at hhand
           rcases hnot0 hhand with ⟨rfl, rfl⟩
           refine ⟨?_, hact, by simp [commEnvAfterReceipt], ?_⟩
           · simp only [SchedulerState.stepEnv]
             first
             | exact ho
             | (simp only [ne_eq, Option.some.injEq]
                first
                | exact Bool.false_ne_true
                | (rw [decide_eq_true_eq]; intro h; rw [h1, h] at htok; exact htok rfl))
           · simp only [SchedulerState.stepEnv]
             first | exact htok | simp [execSystem, pushWiring, ActiveToken.ofDest]))
    | node i inp =>
      by_cases hh : i ∈ ts.halted
      · simp only [h0, h1, hh, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hst
        rcases hst with ⟨rfl, rfl⟩; exact ⟨by simp, hact, hpost, by simp⟩
      · simp only [h0, h1, hh, ↓reduceIte] at hst
        supp_cases hst with ⟨⟨o, s'⟩, hhand, rfl, rfl⟩
        cases i with
        | adv =>
          have hne : PushRole.proto ≠ .adv := by decide
          refine ⟨by cases o <;> simp [SchedulerState.stepNode, h0],
            by simpa only [SystemState.updateNode_node_ne _ hne] using hact, hpost, ?_⟩
          cases o with
          | emit p _ =>
            cases p <;> simp [SchedulerState.stepNode, execSystem, pushWiring, ActiveToken.ofDest]
          | yield | halt => simp [SchedulerState.stepNode]
        | proto =>
          obtain ⟨phase, hph⟩ := hact
          rcases inp with ⟨_ | _, q⟩
          · dsimp only [execSystem, ucProtoComp] at hhand
            supp_cases hhand with ⟨x, hx, hEq⟩; cases hEq
            rw [hph] at hx
            obtain ⟨hne, phase', hp'⟩ := fcom_active_party_preserves κ bStar phase q.1 q.2 x hx
            exact ⟨by simp [SchedulerState.stepNode, h0],
              ⟨phase', by rw [SystemState.updateNode_node_self]; exact hp'⟩, hpost,
              by simpa [SchedulerState.stepNode, execSystem, pushWiring, ActiveToken.ofDest]
                using hne⟩
          · dsimp only [execSystem, ucProtoComp] at hhand
            supp_cases hhand with ⟨x, hx, hEq⟩; cases hEq
            rw [hph] at hx
            obtain ⟨phase', hp'⟩ := fcom_active_step_preserves κ bStar phase q x hx
            exact ⟨by simp [SchedulerState.stepNode, h0],
              ⟨phase', by rw [SystemState.updateNode_node_self]; exact hp'⟩, hpost,
              by simp [SchedulerState.stepNode, execSystem, pushWiring, ActiveToken.ofDest]⟩

private theorem eval_runFrom_pushCommitter_locked_not_aux
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (S₀ : PushCommitmentSim CommitMsg OpenMsg)
    (bStar : Bool) (κ : ℕ) :
    ∀ (fuel : ℕ) (ts : SchedulerState _ _)
      (st : SystemState (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
        (pushCorruptCommitterEnv S₁ (!bStar) κ))),
      ts.output ≠ some true → (∃ phase, st.node .proto = .active bStar phase) →
      commEnvAfterReceipt st.env →
      ts.token ≠ .env (.deliver ⟨PushEnvIn.partyReply, some (.opened (!bStar))⟩) →
      Game.succProbability (((runFrom _ fuel ts st).eval).map
        fun x => x.1.output.getD false) = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro ts st ho _ _ _
    rw [runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rcases h : ts.output with _ | (_ | _)
    · exact Game.succProbability_pure_false
    · exact Game.succProbability_pure_false
    · exact (ho h).elim
  | succ fuel ih =>
    intro ts st ho hact hpost htok
    rw [runFrom_succ, ProbComp.eval_bind, PMF.map_bind]
    refine succProb_bind_eq_zero _ _ fun x hx => ?_
    obtain ⟨h1, h2, h3, h4⟩ := lockedPostInv_step S₁ S₀ bStar κ ho hact hpost htok hx
    exact ih x.1 x.2 h1 h2 h3 h4

private theorem pushCommitter_step_before_open
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (S₀ : PushCommitmentSim CommitMsg OpenMsg)
    (κ : ℕ) {ts ts' : SchedulerState _ _}
    {st st' : SystemState (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
      (pushCorruptCommitterEnv S₁ false κ))}
    (ho : ts.output = none) (hbef : commEnvBeforeOpen st.env = true)
    (hntrig : ∀ st₁ recDel₁, st.env = .afterRecQuery st₁ recDel₁ →
      ts.token ≠ .env (.deliver ⟨PushEnvIn.partyReply, some .receipt⟩))
    (hst : (ts', st') ∈ (step _ ts st).eval.support) :
    (ts'.output = none ∧ commEnvBeforeOpen st'.env = true) ∨ ts'.output = some false := by
  have hnot0 : ∀ {α : Type} {x y : α}, (PMF.pure y x = 0 → False) → x = y := fun h => by
    by_contra hne; exact h (by simp [PMF.pure_apply, hne])
  unfold step at hst
  rw [ho] at hst
  cases htok : ts.token with
  | env d =>
    rw [htok] at hst
    supp_cases hst with ⟨⟨o, e'⟩, hhand, rfl, rfl⟩
    cases hs : st.env with
    | start =>
      rw [hs] at hhand
      rcases d with _ | ⟨p, r⟩ | _
      · dsimp only [execSystem, pushCorruptCommitterEnv] at hhand
        rw [ProbComp.eval_bind] at hhand
        change _ ∈ ((simCommit S₁ κ).eval.bind _).support at hhand
        rw [PMF.mem_support_bind_iff] at hhand
        obtain ⟨⟨⟨r₁, st₁⟩, recDel₁⟩, _, hEq⟩ := hhand
        rcases r₁ with _ | ⟨(_ | c) | _ | _⟩ <;>
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hEq
        · rcases hEq with ⟨rfl, rfl⟩; exact Or.inr rfl
        · rcases hEq with ⟨rfl, rfl⟩; exact Or.inr rfl
        · rcases hEq with ⟨rfl, rfl⟩; exact Or.inl ⟨by simp [SchedulerState.stepEnv, ho], rfl⟩
        · rcases hEq with ⟨rfl, rfl⟩; exact Or.inr rfl
        · rcases hEq with ⟨rfl, rfl⟩; exact Or.inr rfl
      · cases p <;>
          (simp only [execSystem, pushCorruptCommitterEnv, ProbComp.eval_pure] at hhand
           rcases hnot0 hhand with ⟨rfl, rfl⟩; exact Or.inr (by simp [SchedulerState.stepEnv]))
      · simp only [execSystem, pushCorruptCommitterEnv, ProbComp.eval_pure] at hhand
        rcases hnot0 hhand with ⟨rfl, rfl⟩; exact Or.inr (by simp [SchedulerState.stepEnv])
    | afterDeliverCommit _ _ =>
      rw [hs] at hhand
      rcases d with _ | ⟨p, r⟩ | _ <;> (try cases p) <;>
        (simp only [execSystem, pushCorruptCommitterEnv, ProbComp.eval_pure] at hhand
         rcases hnot0 hhand with ⟨rfl, rfl⟩
         first
         | exact Or.inl ⟨by simp [SchedulerState.stepEnv, ho], rfl⟩
         | exact Or.inr (by simp [SchedulerState.stepEnv]))
    | afterRecQuery st₁ recDel₁ =>
      rw [hs] at hhand
      rcases d with _ | ⟨p, r⟩ | _ <;> (try cases p)
      case deliver.partyReply =>
        rcases r with _ | (_ | _)
        case some.receipt => exact (hntrig st₁ recDel₁ hs htok).elim
        all_goals
          simp only [execSystem, pushCorruptCommitterEnv, ProbComp.eval_pure] at hhand
          rcases hnot0 hhand with ⟨rfl, rfl⟩
          exact Or.inr (by simp [SchedulerState.stepEnv])
      all_goals
        simp only [execSystem, pushCorruptCommitterEnv, ProbComp.eval_pure] at hhand
        rcases hnot0 hhand with ⟨rfl, rfl⟩
        exact Or.inr (by simp [SchedulerState.stepEnv])
    | afterDeliverOpen | afterOpenQuery | done => simp [hs, commEnvBeforeOpen] at hbef
  | node i inp =>
    rw [htok] at hst
    by_cases hh : i ∈ ts.halted
    · simp only [hh, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hst
      rcases hst with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, hbef⟩
    · simp only [hh, ↓reduceIte] at hst
      supp_cases hst with ⟨⟨o, _⟩, _, rfl, rfl⟩
      exact Or.inl ⟨by cases o <;> exact ho, hbef⟩

private theorem commTrigger_zero
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (S₀ : PushCommitmentSim CommitMsg OpenMsg)
    (bStar : Bool) (κ fuel : ℕ) (ts : SchedulerState _ _) (sA : (S₀ κ).State)
    (phase : CommitmentPhase) (st₁ : (S₁ κ {1}).State) (recDel₁ : Bool)
    (ho : ts.output = none)
    (htok : ts.token = .env (.deliver ⟨PushEnvIn.partyReply, some .receipt⟩)) :
    Game.succProbability (((runFrom (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
      (pushCorruptCommitterEnv S₁ (!bStar) κ)) (fuel + 1) ts
      ⟨.afterRecQuery st₁ recDel₁,
        fun i => PushRole.casesOn i sA (.active bStar phase)⟩).eval).map
      fun y => y.1.output.getD false) = 0 := by
  let SB := execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
    (pushCorruptCommitterEnv S₁ (!bStar) κ)
  rw [runFrom_succ_env SB fuel ho htok,
    show SB.env.handle (.deliver ⟨PushEnvIn.partyReply, some .receipt⟩)
      (.afterRecQuery st₁ recDel₁) = simOpen S₁ (!bStar) κ st₁ recDel₁ >>= fun r₂ => match r₂ with
        | .inr (.openMsg (some o)) =>
          pure (.emit .advQuery (.inr (.deliverOpen o)), .afterDeliverOpen)
        | _ => pure (.decide false, .done) from rfl,
    ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_bind, PMF.bind_bind]
  refine succProb_bind_eq_zero _ _ fun r₂ _ => ?_
  have hfalse : ∀ (ts' : SchedulerState _ _) (st' : SystemState SB), ts'.output = some false →
      Game.succProbability (((runFrom SB fuel ts' st').eval).map
        fun y => y.1.output.getD false) = 0 := fun ts' st' h => by
    rw [runFrom_of_output_isSome SB fuel (by simp [h]), ProbComp.eval_pure, PMF.pure_map]
    simp [h, Game.succProbability_pure_false]
  rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> simp only [ProbComp.eval_pure, PMF.pure_bind]
  case inr.openMsg.some =>
    exact eval_runFrom_pushCommitter_locked_not_aux S₁ S₀ bStar κ fuel _ _
      (by simp [SchedulerState.stepEnv, ho]) ⟨phase, rfl⟩ (by simp [commEnvAfterReceipt])
      (by simp [SchedulerState.stepEnv, SB, execSystem, pushWiring, ActiveToken.ofDest])
  all_goals exact hfalse _ _ (by simp [SchedulerState.stepEnv])

private abbrev commStepProj (S₁ : PlainCommitmentSim CommitMsg OpenMsg)
    (S₀ : PushCommitmentSim CommitMsg OpenMsg) (κ : ℕ) (b : Bool)
    (x : SchedulerState
        (ucEnvSig 2 CommitmentInput CommitmentOutput
          (UC.RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
          (UC.RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)))
        (ucNodeSig 2 CommitmentInput CommitmentOutput CommitmentBackdoor (Option CommitmentOutput)
          (UC.RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
          (UC.RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg))) ×
      SystemState (execSystem (ucProtoComp fcom.toProtocol κ {0})
        (S₀ κ) (pushCorruptCommitterEnv S₁ b κ))) :=
  (x.1, x.2.env, x.2.node PushRole.adv, x.2.node PushRole.proto)

private theorem commStep_proj_eq
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (S₀ : PushCommitmentSim CommitMsg OpenMsg)
    (κ : ℕ) (ts : SchedulerState _ _) (sA : (S₀ κ).State) (sP : CommitmentState)
    (sE : CommEnvState (S₁ κ {1}).State) (ho : ts.output = none)
    (hbef : commEnvBeforeOpen sE = true)
    (hntrig : ∀ st₁ rd, sE = .afterRecQuery st₁ rd →
      ts.token ≠ .env (.deliver ⟨PushEnvIn.partyReply, some .receipt⟩)) :
    (step (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
      (pushCorruptCommitterEnv S₁ false κ)) ts
      ⟨sE, fun i => PushRole.casesOn i sA sP⟩).eval.map (commStepProj S₁ S₀ κ false) =
    (step (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
      (pushCorruptCommitterEnv S₁ true κ)) ts
      ⟨sE, fun i => PushRole.casesOn i sA sP⟩).eval.map (commStepProj S₁ S₀ κ true) := by
  unfold step; rw [ho]
  cases htok : ts.token with
  | env d =>
    have hheq : (pushCorruptCommitterEnv S₁ false κ).handle d sE =
        (pushCorruptCommitterEnv S₁ true κ).handle d sE := by
      cases sE with
      | start | afterDeliverCommit _ _ =>
        rcases d with _ | ⟨p, r⟩ | _ <;> (try cases p) <;>
          first | rfl | (rcases r with _ | (_ | _) <;> rfl)
      | afterRecQuery st₁ rd =>
        rcases d with _ | ⟨p, r⟩ | _ <;> (try cases p) <;>
          first | rfl | (rcases r with _ | (_ | _) <;>
            first | rfl | exact (hntrig st₁ rd rfl htok).elim)
      | afterDeliverOpen | afterOpenQuery | done => simp [commEnvBeforeOpen] at hbef
    change PMF.map (commStepProj S₁ S₀ κ false)
        (((pushCorruptCommitterEnv S₁ false κ).handle d sE >>= fun x =>
          pure (SchedulerState.stepEnv (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
              (pushCorruptCommitterEnv S₁ false κ)).wiring ts x.1,
            ⟨x.2, fun i => PushRole.casesOn i sA sP⟩)).eval) =
      PMF.map (commStepProj S₁ S₀ κ true)
        (((pushCorruptCommitterEnv S₁ true κ).handle d sE >>= fun x =>
          pure (SchedulerState.stepEnv (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
              (pushCorruptCommitterEnv S₁ true κ)).wiring ts x.1,
            ⟨x.2, fun i => PushRole.casesOn i sA sP⟩)).eval)
    refine (congrArg (PMF.map (commStepProj S₁ S₀ κ false))
      ((congrArg (fun p => ProbComp.eval (p >>= fun x =>
        pure (SchedulerState.stepEnv (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
            (pushCorruptCommitterEnv S₁ false κ)).wiring ts x.1,
          ⟨x.2, fun i => PushRole.casesOn i sA sP⟩))) hheq).trans (ProbComp.eval_bind _ _))).trans
      ((PMF.map_bind _ _ _).trans (Eq.symm ?_))
    refine (congrArg (PMF.map (commStepProj S₁ S₀ κ true)) (ProbComp.eval_bind _ _)).trans
      ((PMF.map_bind _ _ _).trans (congrArg _ (funext fun ⟨_, _⟩ => ?_)))
    rw [ProbComp.eval_pure, PMF.pure_map, ProbComp.eval_pure, PMF.pure_map]; rfl
  | node i _ =>
    by_cases hh : i ∈ ts.halted
    · simp only [hh, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]; rfl
    · simp only [hh, ↓reduceIte, ProbComp.eval_bind, PMF.map_bind]
      refine congrArg _ (funext fun ⟨_, _⟩ => ?_)
      rw [ProbComp.eval_pure, PMF.pure_map, ProbComp.eval_pure, PMF.pure_map]; rfl

private theorem succProb_pushCommitter_add_le_one_aux
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (S₀ : PushCommitmentSim CommitMsg OpenMsg)
    (κ : ℕ) :
    ∀ (fuel : ℕ) (ts : SchedulerState _ _) (sA : (S₀ κ).State) (sP : CommitmentState)
      (sE : CommEnvState (S₁ κ {1}).State),
      ts.output = none → commEnvBeforeOpen sE = true → FcomReceiptLocked ts sP →
      Game.succProbability (((runFrom (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
        (pushCorruptCommitterEnv S₁ false κ)) fuel ts
        ⟨sE, fun i => PushRole.casesOn i sA sP⟩).eval).map fun x => x.1.output.getD false) +
      Game.succProbability (((runFrom (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
        (pushCorruptCommitterEnv S₁ true κ)) fuel ts
        ⟨sE, fun i => PushRole.casesOn i sA sP⟩).eval).map fun x => x.1.output.getD false) ≤ 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro ts _ _ _ ho _ _
    simp [runFrom_zero, ho, PMF.pure_map, Game.succProbability_pure_false]
  | succ fuel ih =>
    intro ts sA sP sE ho hbef hlock
    by_cases htrig : ∃ st₁ recDel₁, sE = .afterRecQuery st₁ recDel₁ ∧
        ts.token = .env (.deliver ⟨PushEnvIn.partyReply, some .receipt⟩)
    · obtain ⟨st₁, recDel₁, rfl, htok⟩ := htrig
      obtain ⟨bStar, phase, rfl⟩ := hlock htok
      cases bStar
      · have hz := commTrigger_zero S₁ S₀ false κ fuel ts sA phase st₁ recDel₁ ho htok
        dsimp only [Bool.not] at hz
        rw [hz, add_zero]; exact Game.succProbability_le_one _
      · have hz := commTrigger_zero S₁ S₀ true κ fuel ts sA phase st₁ recDel₁ ho htok
        dsimp only [Bool.not] at hz
        rw [hz, zero_add]; exact Game.succProbability_le_one _
    · have hntrig : ∀ st₁ rd, sE = .afterRecQuery st₁ rd →
          ts.token ≠ .env (.deliver ⟨PushEnvIn.partyReply, some .receipt⟩) :=
        fun st₁ rd hs ht => htrig ⟨st₁, rd, hs, ht⟩
      have hmapBind (b : Bool) :
          ((runFrom (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
              (pushCorruptCommitterEnv S₁ b κ)) (fuel + 1) ts
              ⟨sE, fun i => PushRole.casesOn i sA sP⟩).eval).map
            (fun y => y.1.output.getD false) =
          ((step (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
              (pushCorruptCommitterEnv S₁ b κ)) ts
              ⟨sE, fun i => PushRole.casesOn i sA sP⟩).eval.map
            (commStepProj S₁ S₀ κ b)).bind fun q =>
              ((runFrom (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
                (pushCorruptCommitterEnv S₁ b κ)) fuel q.1
                ⟨q.2.1, fun i => PushRole.casesOn i q.2.2.1 q.2.2.2⟩).eval).map
                fun y => y.1.output.getD false := by
        rw [runFrom_succ _, ProbComp.eval_bind, PMF.map_bind, PMF.bind_map]
        refine congrArg _ (funext fun ⟨_, st'⟩ => ?_)
        have hst' : (⟨st'.env, fun i => PushRole.casesOn i (st'.node .adv) (st'.node .proto)⟩ :
            SystemState (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
              (pushCorruptCommitterEnv S₁ b κ))) = st' := by
          cases st' with | mk e nd =>
            exact congrArg (SystemState.mk e) (funext fun i => by cases i <;> rfl)
        dsimp only [commStepProj, Function.comp_def]; rw [hst']
      rw [hmapBind false, hmapBind true, ← commStep_proj_eq S₁ S₀ κ ts sA sP sE ho hbef hntrig]
      refine succProb_bind_add_le_one _ _ _ fun ⟨ts', e', a', p'⟩ hmem => ?_
      rw [PMF.mem_support_map_iff] at hmem
      obtain ⟨⟨ts₁, st₁⟩, hst, hproj⟩ := hmem
      simp only [commStepProj, Prod.mk.injEq] at hproj
      rcases hproj with ⟨hT, hE, hA, hP⟩; subst hT hE hA hP
      rcases pushCommitter_step_before_open S₁ S₀ κ ho hbef hntrig hst with ⟨h0, hbef'⟩ | hfalse
      · exact ih ts₁ (st₁.node .adv) (st₁.node .proto) st₁.env h0 hbef'
          (fcomReceiptLocked_step S₁ S₀ false κ hlock hst)
      · rw [runFrom_of_output_isSome _ fuel (by simp [hfalse]),
          runFrom_of_output_isSome _ fuel (by simp [hfalse])]
        simp [hfalse, PMF.pure_map, Game.succProbability_pure_false]

/-- **Ideal-world binding in native `UC.TypedPush`:** for *every* native push adversary `S₀`
(with no call, cascade, or halting restriction) and *every* scheduler fuel `fuel`, the ideal
success probabilities of `pushCorruptCommitterEnv S₁ false` and `pushCorruptCommitterEnv S₁ true`
against `fcom` sum to at most `1`. -/
theorem succProbability_pushExec_fcom_pushCorruptCommitterEnv_add_le_one
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (S₀ : PushCommitmentSim CommitMsg OpenMsg)
    (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    Game.succProbability (pushExec (ucPushProtocol fcom.toProtocol {0}) S₀
      (pushCorruptCommitterEnv S₁ false) κ z fuel).eval +
    Game.succProbability (pushExec (ucPushProtocol fcom.toProtocol {0}) S₀
      (pushCorruptCommitterEnv S₁ true) κ z fuel).eval ≤ 1 := by
  rw [eval_pushExec_ucPush_eq_bind, eval_pushExec_ucPush_eq_bind]
  simp only [pushCorruptCommitterEnv, fcom, fcomVal, IdealFunctionality.toProtocol,
    ProbComp.eval_pure, PMF.pure_bind]
  exact succProb_bind_add_le_one (S₀ κ).init.eval _ _ fun sA _ =>
    succProb_pushCommitter_add_le_one_aux S₁ S₀ κ fuel (SchedulerState.initial z) sA .idle .start
      rfl rfl (fun h => by simp [SchedulerState.initial] at h)

end IdealBinding

/-! ### Quantitative trade-off and impossibility theorems in `UC.TypedPush` -/

section Impossibility

variable {CommitMsg OpenMsg : Type} [DecidableEq CommitMsg] [DecidableEq OpenMsg]

/-- **Native `UC.TypedPush` Canetti-Fischlin Quantitative Trade-Off** (adapted from
[CanettiFischlin2001], Theorem 6): for any plain-model scheme, any native push simulator `S₁`
(`C = {1}`) with cascade budget `t₁ κ`, and *any* native push simulator `S₀` (`C = {0}`, no budget
needed), at any `fuel₁ ≥ pushExecFuel 4 (t₁ κ)` and any `fuel₀ ≥ pushExecFuel 4 0`,
`scheme.acceptProb κ false + scheme.acceptProb κ true` is bounded by `1` plus the four
`pushAdvantage` terms on `pushCorruptReceiverEnv` and `pushCorruptCommitterEnv`. -/
theorem acceptProb_add_le_one_add_pushAdvantage
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ S₀ : PushCommitmentSim CommitMsg OpenMsg) (t₁ : ℕ → ℕ)
    (κ : ℕ) (z : List Bool) {fuel₁ fuel₀ : ℕ}
    (hC₁ : (S₁ κ).CascadeBounded (pushAdvCascadeSpec _ _ _ _) (t₁ κ))
    (hf₁ : pushExecFuel 4 (t₁ κ) ≤ fuel₁) (hf₀ : pushExecFuel 4 0 ≤ fuel₀) :
    scheme.acceptProb κ false + scheme.acceptProb κ true ≤
      1 +
      pushAdvantage (ucPushProtocol scheme.toProtocol {1}) (ucPushProtocol fcom.toProtocol {1})
        (pushDummyAdversary _ _) S₁ (pushCorruptReceiverEnv scheme false) κ z fuel₁ +
      pushAdvantage (ucPushProtocol scheme.toProtocol {1}) (ucPushProtocol fcom.toProtocol {1})
        (pushDummyAdversary _ _) S₁ (pushCorruptReceiverEnv scheme true) κ z fuel₁ +
      pushAdvantage (ucPushProtocol scheme.toProtocol {0}) (ucPushProtocol fcom.toProtocol {0})
        (pushDummyAdversary _ _) S₀ (pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) false)
        κ z fuel₀ +
      pushAdvantage (ucPushProtocol scheme.toProtocol {0}) (ucPushProtocol fcom.toProtocol {0})
        (pushDummyAdversary _ _) S₀ (pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) true)
        κ z fuel₀ := by
  have hbit (b : Bool) :
      scheme.acceptProb κ b ≤
        Game.succProbability (pushExec (ucPushProtocol fcom.toProtocol {0}) S₀
          (pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) b) κ z fuel₀).eval +
        pushAdvantage (ucPushProtocol scheme.toProtocol {1}) (ucPushProtocol fcom.toProtocol {1})
          (pushDummyAdversary _ _) S₁ (pushCorruptReceiverEnv scheme b) κ z fuel₁ +
        pushAdvantage (ucPushProtocol scheme.toProtocol {0}) (ucPushProtocol fcom.toProtocol {0})
          (pushDummyAdversary _ _) S₀ (pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) b)
          κ z fuel₀ := by
    have hf₁0 : pushExecFuel 4 0 ≤ fuel₁ := (pushExecFuel_mono le_rfl (Nat.zero_le _)).trans hf₁
    rw [PlainCommitmentScheme.acceptProb,
      ← eval_pushExec_real_pushCorruptReceiverEnv scheme b κ z hf₁0, pushAdvantage, pushAdvantage]
    rw [eval_pushExec_real_pushCorruptCommitterEnv_eq_fcom scheme S₁ t₁ b κ z z hC₁ hf₀ hf₁,
      add_right_comm]
    refine (Game.succProbability_le_add_of_advantage_le
      (g₁ := (pushExec (ucPushProtocol fcom.toProtocol {1}) S₁
        (pushCorruptReceiverEnv scheme b) κ z fuel₁).eval) le_rfl).trans ?_
    exact add_le_add (Game.succProbability_le_add_of_advantage_le le_rfl) le_rfl
  have hF := hbit false
  have hT := hbit true
  have hideal := succProbability_pushExec_fcom_pushCorruptCommitterEnv_add_le_one
    (pullOfPushSim S₁ t₁) S₀ κ z fuel₀
  rw [← NNReal.coe_le_coe] at hF hT hideal ⊢
  push_cast at hF hT hideal ⊢; linarith

/-- **Concrete Native Push Impossibility against `pushDummyAdversary`:** if `scheme.verify` has
polynomial call budget `pV` and at `κ` the error bounds `ε₁, ε₀` leave a positive completeness gap
above `1 + 2 * ε₁ (pV + 4) κ + 2 * ε₀ (2 * pushSimToPullPoly pD₁ + 4) κ`, then `scheme.toProtocol`
cannot `PushEmulatesDummyWithin` `fcom.toProtocol` at both `C = {1}` and `C = {0}`. -/
theorem not_pushEmulatesDummyWithin_fcom
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {pV : Polynomial ℕ} (hV : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ))
    (pD₁ pD₀ : Polynomial ℕ) (ε₁ ε₀ : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 1 + 2 * ε₁ (pV + 4) κ + 2 * ε₀ (2 * pushSimToPullPoly pD₁ + 4) κ <
      scheme.acceptProb κ false + scheme.acceptProb κ true) :
    ¬ (PushEmulatesDummyWithin (ucPushProtocol scheme.toProtocol {1})
        (ucPushProtocol fcom.toProtocol {1}) pD₁ ε₁ ∧
      PushEmulatesDummyWithin (ucPushProtocol scheme.toProtocol {0})
        (ucPushProtocol fcom.toProtocol {0}) pD₀ ε₀) := by
  rintro ⟨⟨S₁, hS₁, hadv₁⟩, ⟨S₀, hS₀, hadv₀⟩⟩
  refine not_lt_of_ge ?_ hgap
  let f₁ := pushExecFuel ((pV + 4).eval κ) (pD₁.eval κ)
  let f₀ := pushExecFuel ((2 * pushSimToPullPoly pD₁ + 4).eval κ) (pD₀.eval κ)
  have hf₁ : pushExecFuel 4 (pD₁.eval κ) ≤ f₁ :=
    pushExecFuel_mono (by simp only [Polynomial.eval_add, Polynomial.eval_ofNat]; omega) le_rfl
  have hf₀ : pushExecFuel 4 0 ≤ f₀ :=
    pushExecFuel_mono
      (by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]; omega)
      (Nat.zero_le _)
  have hS₁p := fun κ' => pullOfPushSim_polyBounded hS₁ κ' {1}
  grw [acceptProb_add_le_one_add_pushAdvantage scheme S₁ S₀ pD₁.eval κ [] (hS₁ κ).2 hf₁ hf₀,
    hadv₁ _ (pV + 4) (pushCorruptReceiverEnv_polyBounded hV false) κ [] f₁ le_rfl,
    hadv₁ _ (pV + 4) (pushCorruptReceiverEnv_polyBounded hV true) κ [] f₁ le_rfl,
    hadv₀ _ (2 * pushSimToPullPoly pD₁ + 4)
      (pushCorruptCommitterEnv_polyBounded hS₁p false) κ [] f₀ le_rfl,
    hadv₀ _ (2 * pushSimToPullPoly pD₁ + 4)
      (pushCorruptCommitterEnv_polyBounded hS₁p true) κ [] f₀ le_rfl]
  exact le_of_eq (by ring)

/-- **Concrete Native Push Impossibility (`PushEmulatesWithin`):** follows immediately from
`not_pushEmulatesDummyWithin_fcom` via `PushEmulatesWithin.pushEmulatesDummyWithin`. -/
theorem not_pushEmulatesWithin_fcom
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {pV : Polynomial ℕ} (hV : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ))
    (g₁ g₀ : Polynomial ℕ) (ε₁ ε₀ : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : 1 + 2 * ε₁ 0 (pV + 4) κ + 2 * ε₀ 0 (2 * pushSimToPullPoly g₁ + 4) κ <
      scheme.acceptProb κ false + scheme.acceptProb κ true) :
    ¬ (PushEmulatesWithin (ucPushProtocol scheme.toProtocol {1})
        (ucPushProtocol fcom.toProtocol {1}) g₁ ε₁ ∧
      PushEmulatesWithin (ucPushProtocol scheme.toProtocol {0})
        (ucPushProtocol fcom.toProtocol {0}) g₀ ε₀) :=
  fun ⟨h₁, h₀⟩ => not_pushEmulatesDummyWithin_fcom hV g₁ g₀ (ε₁ 0) (ε₀ 0) κ hgap
    ⟨h₁.pushEmulatesDummyWithin, h₀.pushEmulatesDummyWithin⟩

/-- **Canetti-Fischlin Impossibility in Native `UC.TypedPush` (special case of
[CanettiFischlin2001], Theorem 6):** no plain-model single-commit single-open commitment scheme
with polynomial-call-bounded verification and eventual completeness sum `≥ 1 + c` (`0 < c`) can
satisfy `PushEmulates` against `fcom` at both `C = {1}` and `C = {0}` (statistical, call-bounded,
unbounded-local-computation single-token push runtime). -/
theorem not_pushEmulates_fcom
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {pV : Polynomial ℕ} (hV : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ))
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop,
      1 + c ≤ scheme.acceptProb κ false + scheme.acceptProb κ true) :
    ¬ (PushEmulates (ucPushProtocol scheme.toProtocol {1})
        (ucPushProtocol fcom.toProtocol {1}) ∧
      PushEmulates (ucPushProtocol scheme.toProtocol {0})
        (ucPushProtocol fcom.toProtocol {0})) := by
  rintro ⟨h₁, h₀⟩
  obtain ⟨S₁, pD₁, hS₁, hsim₁⟩ := (pushEmulates_iff_pushEmulatesDummy _ _).mp h₁
  obtain ⟨S₀, pD₀, hS₀, hsim₀⟩ := (pushEmulates_iff_pushEmulatesDummy _ _).mp h₀
  obtain ⟨ε₁, hε₁_neg, hε₁⟩ := hsim₁ (pV + 4)
  obtain ⟨ε₀, hε₀_neg, hε₀⟩ := hsim₀ (2 * pushSimToPullPoly pD₁ + 4)
  have ht : Filter.Tendsto (fun κ => 2 * ε₁ κ + 2 * ε₀ κ) Filter.atTop (nhds 0) := by
    simpa using ((hε₁_neg.const_mul 2).add (hε₀_neg.const_mul 2)) 0
  obtain ⟨κ, hκ_complete, hκ_lt⟩ := (hcomplete.and (ht.eventually_lt_const hc)).exists
  let f₁ := pushExecFuel ((pV + 4).eval κ) (pD₁.eval κ)
  let f₀ := pushExecFuel ((2 * pushSimToPullPoly pD₁ + 4).eval κ) (pD₀.eval κ)
  have hf₁ : pushExecFuel 4 (pD₁.eval κ) ≤ f₁ :=
    pushExecFuel_mono (by simp only [Polynomial.eval_add, Polynomial.eval_ofNat]; omega) le_rfl
  have hf₀ : pushExecFuel 4 0 ≤ f₀ :=
    pushExecFuel_mono
      (by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]; omega)
      (Nat.zero_le _)
  have hS₁p := fun κ' => pullOfPushSim_polyBounded hS₁ κ' {1}
  refine not_lt_of_ge ?_ (add_lt_add_right hκ_lt 1)
  grw [hκ_complete,
    acceptProb_add_le_one_add_pushAdvantage scheme S₁ S₀ pD₁.eval κ [] (hS₁ κ).2 hf₁ hf₀,
    hε₁ _ (pushCorruptReceiverEnv_polyBounded hV false) κ [] f₁ le_rfl,
    hε₁ _ (pushCorruptReceiverEnv_polyBounded hV true) κ [] f₁ le_rfl,
    hε₀ _ (pushCorruptCommitterEnv_polyBounded hS₁p false) κ [] f₀ le_rfl,
    hε₀ _ (pushCorruptCommitterEnv_polyBounded hS₁p true) κ [] f₀ le_rfl]
  exact le_of_eq (by ring)

/-- **Native `UC.TypedPush` Impossibility for Perfectly Complete Schemes:** no perfectly complete
plain-model commitment scheme with polynomial-call-bounded verification can `PushEmulates` `fcom` at
both `C = {1}` and `C = {0}`. -/
theorem not_pushEmulates_fcom_of_perfectlyComplete
    {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {pV : Polynomial ℕ} (hV : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ))
    (hcomplete : scheme.PerfectlyComplete) :
    ¬ (PushEmulates (ucPushProtocol scheme.toProtocol {1})
        (ucPushProtocol fcom.toProtocol {1}) ∧
      PushEmulates (ucPushProtocol scheme.toProtocol {0})
        (ucPushProtocol fcom.toProtocol {0})) :=
  not_pushEmulates_fcom hV (c := 1) zero_lt_one (Filter.Eventually.of_forall fun κ => by
    rw [hcomplete κ false, hcomplete κ true])

end Impossibility

/-! ### Inline non-vacuity and boundary witnesses -/

section Witnesses

private def trivialScheme : PlainCommitmentScheme Bool Unit where
  commit _ b := pure (b, ())
  verify _ c _ := pure (some c)

-- Non-vacuity: the trivial perfectly complete plain-model scheme satisfies the hypotheses of
-- `not_pushEmulates_fcom_of_perfectlyComplete` and cannot push-emulate `fcom` on `{1}` and `{0}`.
private example :
    ¬ (PushEmulates (ucPushProtocol trivialScheme.toProtocol {1})
        (ucPushProtocol fcom.toProtocol {1}) ∧
      PushEmulates (ucPushProtocol trivialScheme.toProtocol {0})
        (ucPushProtocol fcom.toProtocol {0})) :=
  not_pushEmulates_fcom_of_perfectlyComplete (pV := 0)
    (fun _ _ _ => by simp only [Polynomial.eval_zero]; exact .pure _ 0) fun _ b => by
    simp [PlainCommitmentScheme.acceptProb, PlainCommitmentScheme.acceptGame, trivialScheme,
      Game.succProbability]

-- Boundary witness: a native push simulator that immediately halts on every activation satisfies
-- `eval_pushExec_fcom_pushCorruptReceiverEnv` and causes `pushCorruptReceiverEnv` to decide
-- `false` identically in both push and pull executions.
private example (b : Bool) (κ : ℕ) (z : List Bool) :
    let sHalt : PushCommitmentSim Bool Unit :=
      fun _ => PushComponent.stateless fun _ => .halt
    (pushExec (ucPushProtocol fcom.toProtocol {1}) sHalt
      (pushCorruptReceiverEnv trivialScheme b) κ z (pushExecFuel 4 0)).eval = PMF.pure false := by
  intro sHalt
  have hC : (sHalt κ).CascadeBounded (pushAdvCascadeSpec _ _ _ _) 0 :=
    ⟨fun _ _ => True, fun _ _ => trivial, fun {k s inp out s'} _ hm => by
      have hm' : (out, s') = (.halt, s) := by
        change (out, s') ∈ (ProbComp.eval (pure (PushOutcome.halt, s))).support at hm
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
        exact hm
      rcases hm' with ⟨rfl, rfl⟩
      cases inp.1 <;> simp [pushAdvCascadeSpec]⟩
  have hrun :
      (Machine.closeProgram (fcomCommittedView.runFrom
        (pure (Sum.inl none, ()) :
          ProbOracleComp (UC.netSpec (UC.RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
            (UC.RoutedNetR CommitmentOutput (Option CommitmentOutput)))
            ((Option CommitmentOutput ⊕ PlainNetR Bool Unit) × Unit))
        (false : fcomCommittedView.State))).eval =
      PMF.pure ((Sum.inl none, ()), (false : fcomCommittedView.State)) :=
    (congrArg (fun q => (Machine.closeProgram q).eval)
      (Machine.runFrom_pure fcomCommittedView (Sum.inl none, ()) false)).trans
      (by rw [Machine.closeProgram_pure, ProbComp.eval_pure]; rfl)
  rw [eval_pushExec_fcom_pushCorruptReceiverEnv trivialScheme sHalt (fun _ => 0) b κ z hC le_rfl,
    exec_fcom_corruptReceiverEnv_eq]
  simp only [simulatedTranscriptGame, simCommit, pullOfPushSim, pullOfPushAdvLoop?, sHalt,
    PushComponent.stateless, PushComponent.ofPure, StateT.run, ProbOracleComp.sample,
    OracleComp.substitute_pure, pure_bind, map_pure, Option.getD_none, ProbComp.eval_bind]
  change ((Machine.closeProgram (fcomCommittedView.runFrom
      (pure (Sum.inl none, ())) (false : fcomCommittedView.State))).eval.bind _) = PMF.pure false
  rw [hrun]
  exact (PMF.pure_bind ((Sum.inl none, ()), (false : fcomCommittedView.State)) _).trans
    (ProbComp.eval_pure false)

end Witnesses

end Cslib.Crypto.Protocols.UC.TypedPush
