/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module

import CslibFrontier.Crypto.Protocols.AnonymousToken.DraftUOVBridge
import CslibFrontier.Crypto.Protocols.AnonymousToken.IssuerBridge
import CslibFrontier.Crypto.Protocols.UOV.HashAndSign
import Mathlib.Algebra.Field.ZMod

/-!
# Clients and boundary regressions for classical-ROM draft VOLE-ACT via UOV

Exercises `Cslib.Crypto.AnonymousToken.DraftUOVBridge` through an ordinary `module` import across:
* concrete non-vacuity with `bijectiveSys` over `ZMod 5` and stateful `draftPolicy16`:
  - `bijectiveDraftHonestAdv` runs `.agreeIssue` (`0` request cost), `.issue`, and `.spend` with
    genuine acceptance (`ist.accepted.length = 2`), refund `1`, and `Game.succProbability = 0`;
  - `bijectiveDraftForger` forges a spend without prior issuance, witnessing
    `Game.succProbability = 1` on both `romDraftExtractedConservationExperiment` and
    `UOV.HashAndSign.romExtractedConservationExperiment` via `romDraftBridgeAdversary`;
* `(V4)`, policy range, and salt-size boundary regressions: `bound = 0` drives
  `Game.succProbability` to `0` for `bijectiveDraftForger` and `bijectiveDraftSaltedForger`, while
  `saltedScheme` bounds scale inversely in salt cardinality (`Fin 2` vs `Fin 256`);
* `UOV.idealUOVSystem (ZMod 257) 1 1` + `(Fin 4 → ZMod 257)` ROM hash-and-sign client and
  `detPolicy257` (`hint = 255` vs `256`), exercising `romDraftExtractedHandler`, the negative
  unbounded-`ℕ` collision witness for `com257Scheme` (`t = 0` vs `257`), the positive range-bounded
  `Fin 256` commitment scheme `com257Fin256Scheme` (zero binding error and conservation transfer via
  both `detScheme` and `saltedScheme` `_of_finBound` and `_eq_zero_of_injOn` theorems), and
  `.spend`/RO-exercising `detScheme` and `saltedScheme` bounds.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AnonymousTokenDraftUOVBridge

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.DraftUOVBridge
open Cslib.Crypto.AnonymousToken.IssuerBridge
open Cslib.Crypto.UOV Cslib.Crypto.UOV.HashAndSign Cslib.Crypto.Protocols
open Cslib.OracleComp (IsCostBounded)
open Probability
open scoped NNReal

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 1. Non-vacuity: positive honest run and winning forgery (`bijectiveSys` over `ZMod 5`) -/

private noncomputable def bijectiveSys : TrapdoorPreimageSystem Unit Unit (ZMod 5) (ZMod 5) where
  keyGen := pure ((), ())
  eval _ x := x
  invert _ y := pure (some y)
  samplePreimage _ := ProbComp.uniform (ZMod 5)

private def testCom (nf ctx t _r : ℕ) : ℕ × ℕ × ℕ := (nf, ctx, t)

private def draftPolicy16 : IssuerPolicy ℕ ℕ ℕ (ℕ × ℕ × ℕ) ℕ where
  init := pure 0
  agreeIssue _ hint := fun st =>
    if 1 ≤ hint ∧ hint < 16 then pure (some hint, st + 1) else pure (none, st)
  chooseRefund _ _ debit _ := fun st =>
    if st < 16 ∧ debit < 16 then pure (some st, st + 1) else pure (none, st)

/-- Honest 3-step adversary (`agreeIssue`, `issue`, `spend`): `agreeIssue` costs `0` in `q_R`. -/
private def bijectiveDraftHonestAdv :
    ROMDraftExtractedAdversary ℕ ℕ ℕ (ℕ × ℕ × ℕ) Unit (Option (ZMod 5))
      ((ℕ × ℕ × ℕ) × ℕ) (ZMod 5) ℕ := fun _ => do
  let _ ← ProbOracleComp.query
    (spec := (fun q : DraftQuery ℕ ℕ ℕ (ℕ × ℕ × ℕ) (Option (ZMod 5)) ℕ =>
      draftReply (Option (ZMod 5)) q) ⊕ₒ (fun _ : (ℕ × ℕ × ℕ) × ℕ => ZMod 5))
    (.inl (.agreeIssue 1 10))
  let sig? ← ProbOracleComp.query
    (spec := (fun q : DraftQuery ℕ ℕ ℕ (ℕ × ℕ × ℕ) (Option (ZMod 5)) ℕ =>
      draftReply (Option (ZMod 5)) q) ⊕ₒ (fun _ : (ℕ × ℕ × ℕ) × ℕ => ZMod 5))
    (.inl (.issue ⟨0, (1, 1, 10), 1, 0⟩))
  match sig? with
  | none => return 1
  | some sig =>
    let _ ← ProbOracleComp.query
      (spec := (fun q : DraftQuery ℕ ℕ ℕ (ℕ × ℕ × ℕ) (Option (ZMod 5)) ℕ =>
        draftReply (Option (ZMod 5)) q) ⊕ₒ (fun _ : (ℕ × ℕ × ℕ) × ℕ => ZMod 5))
      (.inl (.spend
        { ctx := 1, nullifier := 1, debit := 5, changeCommitment := (2, 1, 5),
          oldCredit := 10, oldOpening := 0, oldRefund := 0, signature := sig,
          newNullifier := 2, newCredit := 5, newOpening := 0 }))
    return 1

example : ROMDraftExtractedCallBounded bijectiveDraftHonestAdv 2 0 := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · rw [← Nat.zero_add 2]
    refine (ProbOracleComp.isCostBounded_query romDraftRequestCost
      (.inl (.agreeIssue 1 10))).bind fun _ => ?_
    rw [show (2 : ℕ) = 1 + 1 from rfl]
    refine (ProbOracleComp.isCostBounded_query romDraftRequestCost
      (.inl (.issue ⟨0, (1, 1, 10), 1, 0⟩))).bind fun sig? => ?_
    cases sig? with
    | none => exact OracleComp.IsCostBounded.pure 1 1
    | some sig =>
      rw [show (1 : ℕ) = 1 + 0 from rfl]
      exact (ProbOracleComp.isCostBounded_query romDraftRequestCost
        (.inl (.spend
          { ctx := 1, nullifier := 1, debit := 5, changeCommitment := (2, 1, 5),
            oldCredit := 10, oldOpening := 0, oldRefund := 0, signature := sig,
            newNullifier := 2, newCredit := 5, newOpening := 0 }))).bind fun _ =>
        OracleComp.IsCostBounded.pure 1 0
  · rw [← Nat.zero_add 0]
    refine (ProbOracleComp.isCostBounded_query romDraftDirectHashCost
      (.inl (.agreeIssue 1 10))).bind fun _ => ?_
    rw [← Nat.zero_add 0]
    refine (ProbOracleComp.isCostBounded_query romDraftDirectHashCost
      (.inl (.issue ⟨0, (1, 1, 10), 1, 0⟩))).bind fun sig? => ?_
    cases sig? with
    | none => exact OracleComp.IsCostBounded.pure 1 0
    | some sig =>
      rw [← Nat.zero_add 0]
      exact (ProbOracleComp.isCostBounded_query romDraftDirectHashCost
        (.inl (.spend
          { ctx := 1, nullifier := 1, debit := 5, changeCommitment := (2, 1, 5),
            oldCredit := 10, oldOpening := 0, oldRefund := 0, signature := sig,
            newNullifier := 2, newCredit := 5, newOpening := 0 }))).bind fun _ =>
        OracleComp.IsCostBounded.pure 1 0

/-- Genuine non-vacuous execution of `bijectiveDraftHonestAdv`: every supported run accepts both
`.issue` and `.spend` (`ist.accepted.length = 2`, granting refund `1`) and yields
`succProbability = 0`. -/
example :
    (∀ targetCtx cache ist,
      (targetCtx, cache, ist) ∈
        (runROMDraftExtractedConservation testCom (detScheme bijectiveSys) draftPolicy16 16
          bijectiveDraftHonestAdv).support →
        ist.accepted.length = 2) ∧
    Game.succProbability
      (romDraftExtractedConservationExperiment testCom (detScheme bijectiveSys) draftPolicy16 16
        bijectiveDraftHonestAdv) = 0 := by
  have hlen :
      ∀ targetCtx cache ist,
        (targetCtx, cache, ist) ∈
          (runROMDraftExtractedConservation testCom (detScheme bijectiveSys) draftPolicy16 16
            bijectiveDraftHonestAdv).support →
          targetCtx = 1 ∧ ist.accepted.length = 2 ∧
          Conservation.issuedAmount ist.accepted targetCtx = 10 ∧
          Conservation.grantedRefund ist.accepted targetCtx = 1 ∧
          Conservation.spentDebit ist.accepted targetCtx = 5 := by
    intro targetCtx cache ist hsupp
    simp only [runROMDraftExtractedConservation, detScheme, bijectiveSys, draftPolicy16,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsupp
    obtain ⟨⟨_, ⟨_, invTable⟩⟩, hkeys, _, rfl, hres⟩ := hsupp
    obtain ⟨⟨pk₀, sk₀⟩, _, f, hf, hkeq⟩ := hkeys
    rcases pk₀ with ⟨⟩
    rcases sk₀ with ⟨⟩
    rw [PMF.mem_support_pi_iff] at hf
    rcases Prod.mk.inj hkeq with ⟨_, hsk_eq⟩
    obtain ⟨_, htable⟩ := Prod.mk.inj hsk_eq
    have hinv : ∀ y : ZMod 5, invTable y = some y := fun y => by
      subst htable
      simpa using hf y
    dsimp only [bijectiveDraftHonestAdv] at hres
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hres
    obtain ⟨⟨a₁, cache₁, ist₁⟩, ha₁, hres1⟩ := hres
    dsimp only [romDraftExtractedHandler, romDraftStep, agreeIssueTransition, draftPolicy16,
      StateT.run, Bind.bind, StateT.bind, StateT.lift] at ha₁
    simp only [Nat.reduceLeDiff, Nat.reduceLT, and_self, ↓reduceIte] at ha₁
    erw [ProbComp.eval_pure, PMF.pure_bind] at ha₁
    simp only [Pure.pure, StateT.pure, PMF.map, PMF.pure_bind,
      Function.comp_def] at ha₁
    erw [PMF.mem_support_pure_iff] at ha₁
    rcases Prod.mk.inj ha₁ with ⟨-, hst₁⟩
    rcases Prod.mk.inj hst₁ with ⟨rfl, rfl⟩
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      PMF.mem_support_bind_iff] at hres1
    obtain ⟨⟨a₂, cache₂, ist₂⟩, ha₂, hres2⟩ := hres1
    dsimp only [romDraftExtractedHandler, romDraftStep, acceptDraftIssue, commitDraftIssue, testCom,
      Conservation.Request.signedMessage, detScheme] at ha₂
    simp only [List.nil_append, List.getElem?_cons_zero, List.not_mem_nil, not_false_eq_true,
      Nat.reduceLeDiff, Nat.reduceLT, and_self, ↓reduceIte, StateT.run_bind, StateT.run_lift,
      StateT.run_pure, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def] at ha₂
    rw [ROMSignature.run_oracle_of_lookup_eq_none (by rfl), PMF.bind_bind,
      PMF.mem_support_bind_iff] at ha₂
    obtain ⟨y₁, -, hy₁⟩ := ha₂
    rw [PMF.pure_bind, hinv y₁] at hy₁
    erw [StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind] at hy₁
    dsimp only at hy₁
    rw [PMF.mem_support_pure_iff] at hy₁
    rcases Prod.mk.inj hy₁ with ⟨rfl, hst₂⟩
    rcases Prod.mk.inj hst₂ with ⟨rfl, rfl⟩
    dsimp only at hres2
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff] at hres2
    obtain ⟨⟨a₃, cache₃, ist₃⟩, ha₃, hres3⟩ := hres2
    rw [PMF.mem_support_pure_iff] at hres3
    rcases Prod.mk.inj hres3 with ⟨rfl, hst₃⟩
    rcases Prod.mk.inj hst₃ with ⟨rfl, rfl⟩
    dsimp only [romDraftExtractedHandler, romDraftStep, acceptedSpendRefund, commitDraftSpend,
      Conservation.Request.signedMessage, detScheme, bijectiveSys,
      TrapdoorPreimageSystem.check, draftPolicy16] at ha₃
    simp only [romDraftSpendPreCond, DraftSpendRequest.withinRange, testCom, Credit.target,
      Conservation.hasSpentNullifier, Nat.reduceLT, Nat.reduceAdd, and_self, decide_true,
      List.any_cons, List.any_nil, Bool.or_false, Bool.not_false, Bool.true_and, ↓reduceIte,
      OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def,
      PMF.mem_support_bind_iff] at ha₃
    obtain ⟨⟨ok, c₂⟩, hy₂, hres_ok⟩ := ha₃
    rw [ROMSignature.run_oracle_of_lookup_eq_some (c := y₁) (by rfl),
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hy₂
    obtain ⟨rfl, rfl⟩ := hy₂
    simp only [decide_true, ↓reduceIte, StateT.run, Nat.reduceLT, and_true,
      ProbComp.eval_pure] at hres_ok
    simp only [StateT.lift, Bind.bind, StateT.bind, StateT.pure, Pure.pure, Nat.reduceLT,
      ↓reduceIte, DraftSpendRequest.toSpendRequest, PMF.bind_bind, PMF.pure_bind,
      PMF.mem_support_bind_iff] at hres_ok
    obtain ⟨⟨y₂, c₃⟩, hy₃, hres_fin⟩ := hres_ok
    obtain ⟨⟨y₂', c₃'⟩, hro, hp₃⟩ := hy₃
    change (y₂', c₃') ∈ ((ROMSignature.oracle (ZMod 5) ((2, 1, 5), 1)).run
      [(((1, 1, 10), 0), ok)]).support at hro
    rw [ROMSignature.run_oracle_of_lookup_eq_none (by rfl), PMF.mem_support_bind_iff] at hro
    obtain ⟨y₂'', -, hp₄⟩ := hro
    rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hp₄
    obtain ⟨rfl, rfl⟩ := hp₄
    rw [hinv y₂'] at hp₃
    erw [PMF.mem_support_pure_iff] at hp₃
    rcases Prod.mk.inj hp₃ with ⟨hy₂', -⟩
    erw [PMF.mem_support_pure_iff] at hres_fin
    rcases Prod.mk.inj hres_fin with ⟨-, hstate⟩
    rcases Prod.mk.inj hstate with ⟨-, rfl⟩
    rw [congrArg Prod.snd hy₂']
    simp [Conservation.issuedAmount, Conservation.grantedRefund, Conservation.spentDebit,
      Conservation.issuesIn, Conservation.spendsIn, Conservation.spends]
  refine ⟨fun ctx cache ist hsupp => (hlen ctx cache ist hsupp).2.1, ?_⟩
  have hfalse :
      romDraftExtractedConservationExperiment testCom (detScheme bijectiveSys) draftPolicy16 16
        bijectiveDraftHonestAdv = PMF.pure false := by
    rw [← PMF.map_const
      (runROMDraftExtractedConservation testCom (detScheme bijectiveSys) draftPolicy16 16
        bijectiveDraftHonestAdv) false]
    refine Probability.PMF.map_congr_on_support _ _ _ fun ⟨ctx, cache, ist⟩ hsupp => ?_
    obtain ⟨_, _, hi, hg, hs⟩ := hlen ctx cache ist hsupp
    simp [hi, hg, hs]
  simp [Game.succProbability, hfalse]

/-- Forging adversary against `detScheme bijectiveSys`: queries `H ((1, 1, 10), 0)` without issuing
and submits an unissued spend of debit `5`, winning conservation with probability `1`. -/
private def bijectiveDraftForger :
    ROMDraftExtractedAdversary ℕ ℕ ℕ (ℕ × ℕ × ℕ) Unit (Option (ZMod 5))
      ((ℕ × ℕ × ℕ) × ℕ) (ZMod 5) ℕ := fun _ => do
  let y ← ProbOracleComp.query
    (spec := (fun q : DraftQuery ℕ ℕ ℕ (ℕ × ℕ × ℕ) (Option (ZMod 5)) ℕ =>
      draftReply (Option (ZMod 5)) q) ⊕ₒ (fun _ : (ℕ × ℕ × ℕ) × ℕ => ZMod 5))
    (.inr ((1, 1, 10), 0))
  let _ ← ProbOracleComp.query
    (spec := (fun q : DraftQuery ℕ ℕ ℕ (ℕ × ℕ × ℕ) (Option (ZMod 5)) ℕ =>
      draftReply (Option (ZMod 5)) q) ⊕ₒ (fun _ : (ℕ × ℕ × ℕ) × ℕ => ZMod 5))
    (.inl (.spend
      { ctx := 1, nullifier := 1, debit := 5, changeCommitment := (2, 1, 5),
        oldCredit := 10, oldOpening := 0, oldRefund := 0, signature := some y,
        newNullifier := 2, newCredit := 5, newOpening := 0 }))
  return 1

example : ROMDraftExtractedCallBounded bijectiveDraftForger 1 1 := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · rw [← Nat.zero_add 1]
    refine (ProbOracleComp.isCostBounded_query romDraftRequestCost
      (.inr ((1, 1, 10), 0))).bind fun y => ?_
    rw [← Nat.add_zero 1]
    exact (ProbOracleComp.isCostBounded_query romDraftRequestCost
      (.inl (.spend
        { ctx := 1, nullifier := 1, debit := 5, changeCommitment := (2, 1, 5),
          oldCredit := 10, oldOpening := 0, oldRefund := 0, signature := some y,
          newNullifier := 2, newCredit := 5, newOpening := 0 }))).bind fun _ =>
      OracleComp.IsCostBounded.pure 1 0
  · rw [← Nat.add_zero 1]
    refine (ProbOracleComp.isCostBounded_query romDraftDirectHashCost
      (.inr ((1, 1, 10), 0))).bind fun y => ?_
    rw [← Nat.zero_add 0]
    exact (ProbOracleComp.isCostBounded_query romDraftDirectHashCost
      (.inl (.spend
        { ctx := 1, nullifier := 1, debit := 5, changeCommitment := (2, 1, 5),
          oldCredit := 10, oldOpening := 0, oldRefund := 0, signature := some y,
          newNullifier := 2, newCredit := 5, newOpening := 0 }))).bind fun _ =>
      OracleComp.IsCostBounded.pure 1 0

/-- Both `romDraftExtractedConservationExperiment` and the reduced
`UOV.HashAndSign.romExtractedConservationExperiment` on `romDraftBridgeAdversary` achieve exact
win probability `1` under `bijectiveDraftForger`. -/
example :
    Game.succProbability
        (romDraftExtractedConservationExperiment testCom (detScheme bijectiveSys) draftPolicy16 16
          bijectiveDraftForger) = 1 ∧
    Game.succProbability
        (romExtractedConservationExperiment testCom (detScheme bijectiveSys)
          (romDraftBridgeAdversary testCom (detScheme bijectiveSys) draftPolicy16 16
            bijectiveDraftForger)) = 1 := by
  have htrue :
      romDraftExtractedConservationExperiment testCom (detScheme bijectiveSys) draftPolicy16 16
        bijectiveDraftForger = PMF.pure true := by
    rw [← PMF.map_const
      (runROMDraftExtractedConservation testCom (detScheme bijectiveSys) draftPolicy16 16
        bijectiveDraftForger) true]
    refine Probability.PMF.map_congr_on_support _ _ _ fun ⟨ctx, cache, ist⟩ hsupp => ?_
    simp only [runROMDraftExtractedConservation, detScheme, bijectiveSys, draftPolicy16,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsupp
    obtain ⟨keys, -, _, rfl, hres⟩ := hsupp
    dsimp only [bijectiveDraftForger] at hres
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hres
    obtain ⟨⟨y, cache₁, ist₁⟩, hy, hres1⟩ := hres
    dsimp only [romDraftExtractedHandler, romDraftStep, StateT.run_bind, StateT.run_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hy
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] at hy
    rw [ROMSignature.run_oracle_of_lookup_eq_none (by rfl), PMF.bind_bind,
      PMF.mem_support_bind_iff] at hy
    obtain ⟨y', -, hp⟩ := hy
    rw [PMF.pure_bind, PMF.mem_support_pure_iff] at hp
    rcases Prod.mk.inj hp with ⟨rfl, hst₁⟩
    rcases Prod.mk.inj hst₁ with ⟨rfl, rfl⟩
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hres1
    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff] at hres1
    obtain ⟨⟨_, cache₂, ist₂⟩, ha₂, hres2⟩ := hres1
    rw [PMF.mem_support_pure_iff] at hres2
    rcases Prod.mk.inj hres2 with ⟨rfl, hst₂⟩
    rcases Prod.mk.inj hst₂ with ⟨rfl, rfl⟩
    dsimp only [romDraftExtractedHandler, romDraftStep, romDraftSpendPreCond, acceptedSpendRefund,
      commitDraftSpend, DraftSpendRequest.withinRange, testCom, Credit.target,
      Conservation.SpendRequest.inputNote, Conservation.hasSpentNullifier,
      Conservation.Request.signedMessage, detScheme, bijectiveSys,
      TrapdoorPreimageSystem.check] at ha₂
    simp only [List.any_nil, Bool.not_false, Nat.reduceLT, and_self, decide_true, Bool.true_and,
      ↓reduceIte, StateT.run_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      PMF.monad_bind_eq_bind, PMF.map, PMF.bind_bind, Function.comp_def] at ha₂
    rw [ROMSignature.run_oracle_of_lookup_eq_some (c := y) (by rfl), PMF.pure_bind] at ha₂
    simp only [OracleComp.interpret_pure, decide_true, ↓reduceIte, StateT.run,
      ProbComp.eval_pure, Nat.reduceLT, and_self, PMF.mem_support_bind_iff] at ha₂
    obtain ⟨⟨y₂, c₃⟩, hy₃, hres3⟩ := ha₂
    simp only [StateT.pure, Pure.pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy₃
    obtain ⟨rfl, rfl⟩ := hy₃
    simp only [↓reduceIte, StateT.lift, Bind.bind, StateT.bind, StateT.pure, Pure.pure,
      PMF.bind_bind, PMF.pure_bind, Nat.reduceLT, PMF.mem_support_bind_iff] at hres3
    obtain ⟨⟨y₂', c₄⟩, hy₃, hres4⟩ := hres3
    obtain ⟨⟨y₂'', c₅⟩, hro, hp₃⟩ := hy₃
    dsimp only [DraftSpendRequest.toSpendRequest] at hro
    change (y₂'', c₅) ∈ ((ROMSignature.oracle (ZMod 5) ((2, 1, 5), 0)).run
      [(((1, 1, 10), 0), y)]).support at hro
    rw [ROMSignature.run_oracle_of_lookup_eq_none (by rfl), PMF.mem_support_bind_iff] at hro
    obtain ⟨y₂''', -, hp₄⟩ := hro
    rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hp₄
    obtain ⟨rfl, rfl⟩ := hp₄
    erw [PMF.mem_support_pure_iff] at hp₃
    rcases Prod.mk.inj hp₃ with ⟨hy₂', -⟩
    erw [PMF.mem_support_pure_iff] at hres4
    rcases Prod.mk.inj hres4 with ⟨-, hstate'⟩
    rcases Prod.mk.inj hstate' with ⟨-, rfl⟩
    rw [congrArg Prod.snd hy₂']
    simp [Conservation.issuedAmount, Conservation.grantedRefund, Conservation.spentDebit,
      Conservation.issuesIn, Conservation.spendsIn, Conservation.spends,
      DraftSpendRequest.toSpendRequest]
  refine ⟨by simp [Game.succProbability, htrue], ?_⟩
  rw [← eval_romDraftExtractedConservationExperiment_eq]
  simp [Game.succProbability, htrue]

/-! ### 2. `(V4)` `bound = 0`, policy range, and salt-size boundary regressions -/

private theorem romDraftExtracted_bound_zero_eq_zero
    {PolicyState Nullifier Context Opening Commitment PK SK Sig Query Digest IssueHint : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (A : ROMDraftExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest
      IssueHint) :
    Game.succProbability (romDraftExtractedConservationExperiment com scheme policy 0 A) = 0 := by
  have hnil_step : ∀ keys q cache (ist : IssuerState Nullifier Context Opening Commitment Sig
      PolicyState), ist.accepted = [] →
      ∀ a s', (a, s') ∈ (romDraftExtractedHandler com scheme policy 0 keys q (cache, ist)).support →
        s'.2.accepted = [] := by
    intro keys q cache ist heq a s' hsupp
    rcases q with (⟨ctx, hint⟩ | req | req) | x
    · simp only [romDraftExtractedHandler, romDraftStep, StateT.run_bind, StateT.run_lift,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map, PMF.bind_bind,
        PMF.pure_bind, PMF.mem_support_bind_iff] at hsupp
      obtain ⟨⟨amt?, pst'⟩, -, htail⟩ := hsupp
      cases amt? <;>
        · obtain ⟨a₁, ha₁, hmatch⟩ := htail
          erw [StateT.run_pure] at ha₁
          simp only [PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at ha₁
          rcases ha₁ with rfl
          simp only [Function.comp_def, agreeIssueTransition, PMF.mem_support_pure_iff] at hmatch
          rcases Prod.mk.inj hmatch with ⟨-, hst⟩
          rw [hst]
          exact heq
    · have hacc : acceptDraftIssue com 0 req ist = none := by
        simp only [acceptDraftIssue]
        cases ist.pending[req.ticket]? <;> simp
      simp only [romDraftExtractedHandler, romDraftStep, StateT.run_pure, PMF.monad_pure_eq_pure,
        hacc, PMF.map, Function.comp_def, PMF.pure_bind, PMF.mem_support_pure_iff] at hsupp
      rcases Prod.mk.inj hsupp with ⟨-, hst⟩
      rcases Prod.mk.inj hst with ⟨-, rfl⟩
      exact heq
    · have hpre : romDraftSpendPreCond com 0 req ist.accepted = false := by
        simp [romDraftSpendPreCond, DraftSpendRequest.withinRange]
      simp only [romDraftExtractedHandler, romDraftStep, StateT.run_pure, PMF.monad_pure_eq_pure,
        hpre, Bool.false_eq_true, ↓reduceIte, PMF.map, Function.comp_def, PMF.pure_bind,
        PMF.mem_support_pure_iff] at hsupp
      rcases Prod.mk.inj hsupp with ⟨-, hst⟩
      rcases Prod.mk.inj hst with ⟨-, rfl⟩
      exact heq
    · simp only [romDraftExtractedHandler, romDraftStep, StateT.run_bind, StateT.run_pure,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map, Function.comp_def,
        PMF.bind_bind, PMF.pure_bind, PMF.mem_support_bind_iff] at hsupp
      obtain ⟨⟨d, c'⟩, -, heq'⟩ := hsupp
      rw [PMF.mem_support_pure_iff] at heq'
      rcases Prod.mk.inj heq' with ⟨-, hst⟩
      rcases Prod.mk.inj hst with ⟨-, rfl⟩
      exact heq
  have hfalse : romDraftExtractedConservationExperiment com scheme policy 0 A = PMF.pure false := by
    rw [← PMF.map_const (runROMDraftExtractedConservation com scheme policy 0 A) false]
    refine Probability.PMF.map_congr_on_support _ _ _ fun ⟨ctx, cache, ist⟩ hsupp => ?_
    simp only [runROMDraftExtractedConservation, PMF.monad_bind_eq_bind,
      PMF.mem_support_bind_iff] at hsupp
    obtain ⟨keys, -, pst₀, -, hrun⟩ := hsupp
    have hacc : ist.accepted = [] :=
      ProbOracleComp.runWith_invariant (romDraftExtractedHandler com scheme policy 0 keys)
        (fun s => s.2.accepted = [])
        (fun q s hs a s' => hnil_step keys q s.1 s.2 hs a s')
        (A keys.1) ([], ⟨pst₀, [], [], []⟩) rfl ctx (cache, ist) hrun
    simp [hacc, Conservation.issuedAmount, Conservation.grantedRefund, Conservation.spentDebit,
      Conservation.issuesIn, Conservation.spendsIn, Conservation.spends]
  simp [Game.succProbability, hfalse]

/-- `(V4)` boundary check: changing only `bound` from `16` to `0` eliminates
`bijectiveDraftForger`'s probability-`1` win completely. -/
example :
    Game.succProbability
      (romDraftExtractedConservationExperiment testCom (detScheme bijectiveSys) draftPolicy16 0
        bijectiveDraftForger) = 0 :=
  romDraftExtracted_bound_zero_eq_zero testCom (detScheme bijectiveSys) draftPolicy16
    bijectiveDraftForger

private def testComScheme : Crypto.Commitment.Scheme Unit (ℕ × ℕ × ℕ) (ℕ × ℕ × ℕ) ℕ where
  keyGen := pure ()
  commit _ m := pure (testCom m.1 m.2.1 m.2.2 0, 0)
  verify _ m c o := decide (testCom m.1 m.2.1 m.2.2 o = c)
  nontrivial_msg := ⟨(0, 0, 0), (0, 0, 1), by decide⟩

private def bijectiveDraftSaltedForger (Salt : Type) [Inhabited Salt] :
    ROMDraftExtractedAdversary ℕ ℕ ℕ (ℕ × ℕ × ℕ) Unit (Salt × Option (ZMod 5))
      (((ℕ × ℕ × ℕ) × ℕ) × Salt) (ZMod 5) ℕ := fun _ => do
  let y ← ProbOracleComp.query
    (spec := (fun q : DraftQuery ℕ ℕ ℕ (ℕ × ℕ × ℕ) (Salt × Option (ZMod 5)) ℕ =>
      draftReply (Salt × Option (ZMod 5)) q) ⊕ₒ
      (fun _ : ((ℕ × ℕ × ℕ) × ℕ) × Salt => ZMod 5))
    (.inr (((1, 1, 10), 0), default))
  let _ ← ProbOracleComp.query
    (spec := (fun q : DraftQuery ℕ ℕ ℕ (ℕ × ℕ × ℕ) (Salt × Option (ZMod 5)) ℕ =>
      draftReply (Salt × Option (ZMod 5)) q) ⊕ₒ
      (fun _ : ((ℕ × ℕ × ℕ) × ℕ) × Salt => ZMod 5))
    (.inl (.spend
      { ctx := 1, nullifier := 1, debit := 5, changeCommitment := (2, 1, 5),
        oldCredit := 10, oldOpening := 0, oldRefund := 0, signature := (default, some y),
        newNullifier := 2, newCredit := 5, newOpening := 0 }))
  return 1

private theorem bijectiveDraftSaltedForger_callBounded (Salt : Type) [Inhabited Salt] :
    ROMDraftExtractedCallBounded (bijectiveDraftSaltedForger Salt) 1 1 := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · rw [← Nat.zero_add 1]
    refine (ProbOracleComp.isCostBounded_query romDraftRequestCost
      (.inr (((1, 1, 10), 0), default))).bind fun y => ?_
    rw [← Nat.add_zero 1]
    exact (ProbOracleComp.isCostBounded_query romDraftRequestCost
      (.inl (.spend
        { ctx := 1, nullifier := 1, debit := 5, changeCommitment := (2, 1, 5),
          oldCredit := 10, oldOpening := 0, oldRefund := 0, signature := (default, some y),
          newNullifier := 2, newCredit := 5, newOpening := 0 }))).bind fun _ =>
      OracleComp.IsCostBounded.pure 1 0
  · rw [← Nat.add_zero 1]
    refine (ProbOracleComp.isCostBounded_query romDraftDirectHashCost
      (.inr (((1, 1, 10), 0), default))).bind fun y => ?_
    rw [← Nat.zero_add 0]
    exact (ProbOracleComp.isCostBounded_query romDraftDirectHashCost
      (.inl (.spend
        { ctx := 1, nullifier := 1, debit := 5, changeCommitment := (2, 1, 5),
          oldCredit := 10, oldOpening := 0, oldRefund := 0, signature := (default, some y),
          newNullifier := 2, newCredit := 5, newOpening := 0 }))).bind fun _ =>
      OracleComp.IsCostBounded.pure 1 0

/-- Salt-size and `(V4)` boundary regressions for `saltedScheme`: `bound = 0` drives
`succProbability` to `0` even for `Fin 2`, and
`romDraftExtractedConservation_saltedScheme_succProbability_le` binds both `Fin 2` (`1 / 2`) and
`Fin 256` (`1 / 256`) salt spaces. -/
example :
    Game.succProbability
      (romDraftExtractedConservationExperiment testCom (saltedScheme bijectiveSys (Fin 2))
        draftPolicy16 0 (bijectiveDraftSaltedForger (Fin 2))) = 0 ∧
    (let boundTerm (Salt : Type) [Fintype Salt] : ℝ≥0 :=
      ((1 * (1 + 1 + 1) + Nat.choose 1 2 : ℕ) : ℝ≥0) * (Fintype.card Salt : ℝ≥0)⁻¹;
    boundTerm (Fin 256) < boundTerm (Fin 2) ∧
      ∀ (Salt : Type) [DecidableEq Salt] [Fintype Salt] [Inhabited Salt],
        Game.succProbability
            (romDraftExtractedConservationExperiment testCom (saltedScheme bijectiveSys Salt)
              draftPolicy16 16 (bijectiveDraftSaltedForger Salt)) ≤
          (1 + 1 + 1 + 1 : ℝ≥0) *
            (Signature.targetExperiment bijectiveSys.toRawScheme
              (fun _ => ProbComp.uniform (ZMod 5))
              (saltedInverter bijectiveSys Salt (1 + 1 + 1)
                (romTargetForger testCom (saltedScheme bijectiveSys Salt)
                  (romDraftBridgeAdversary testCom (saltedScheme bijectiveSys Salt)
                    draftPolicy16 16 (bijectiveDraftSaltedForger Salt))))).succProbability +
          (psExperimentReal bijectiveSys
              (saltedPSDistinguisher bijectiveSys Salt
                (romTargetForger testCom (saltedScheme bijectiveSys Salt)
                  (romDraftBridgeAdversary testCom (saltedScheme bijectiveSys Salt)
                    draftPolicy16 16 (bijectiveDraftSaltedForger Salt))))).advantage
            (psExperimentSim bijectiveSys
              (saltedPSDistinguisher bijectiveSys Salt
                (romTargetForger testCom (saltedScheme bijectiveSys Salt)
                  (romDraftBridgeAdversary testCom (saltedScheme bijectiveSys Salt)
                    draftPolicy16 16 (bijectiveDraftSaltedForger Salt))))) +
          boundTerm Salt +
          (testComScheme.bindingExperiment
            (saltedCommitmentBindingReduction testCom bijectiveSys
              (romDraftBridgeAdversary testCom (saltedScheme bijectiveSys Salt)
                draftPolicy16 16 (bijectiveDraftSaltedForger Salt)))).succProbability) := by
  refine ⟨romDraftExtracted_bound_zero_eq_zero testCom (saltedScheme bijectiveSys (Fin 2))
      draftPolicy16 (bijectiveDraftSaltedForger (Fin 2)), ?_, ?_⟩
  · simp only [Nat.choose, Fintype.card_fin]
    norm_num
  · intro Salt _ _ _
    dsimp only
    simpa only [Nat.cast_one] using
      romDraftExtractedConservation_saltedScheme_succProbability_le testCom testComScheme
        (fun _ _ _ _ _ _ => rfl) bijectiveSys draftPolicy16 16
        (bijectiveDraftSaltedForger Salt) (bijectiveDraftSaltedForger_callBounded Salt)

/-! ### 3. `UOV.idealUOVSystem (ZMod 257) 1 1` + `Fin 4 → ZMod 257` ROM hash-and-sign clients -/

private instance : Fact (Nat.Prime 257) := ⟨by decide +kernel⟩

private def detPolicy257 :
    IssuerPolicy ℕ (ZMod 257) (ZMod 257) (Fin 4 → ZMod 257) ℕ where
  init := pure 0
  agreeIssue _ hint := fun st =>
    if 1 ≤ hint ∧ hint < 256 then pure (some hint, st + 1) else pure (none, st)
  chooseRefund _ _ debit _ := fun st =>
    if st < 256 ∧ debit < 256 then pure (some st, st + 1) else pure (none, st)

/-- Finite-field commitment map reducing `t : ℕ` modulo `257`: injective in `(nf, ctx, t)` only on
`t < 257` (and therefore non-binding when wrapped over unbounded `ℕ`). -/
private def com257 (nf ctx : ZMod 257) (t r : ℕ) : Fin 4 → ZMod 257 :=
  ![nf, ctx, (t : ZMod 257), (r : ZMod 257)]

private def com257Scheme :
    Crypto.Commitment.Scheme Unit (ZMod 257 × ZMod 257 × ℕ) (Fin 4 → ZMod 257) ℕ where
  keyGen := pure ()
  commit _ m := pure (com257 m.1 m.2.1 m.2.2 0, 0)
  verify _ m c o := decide (com257 m.1 m.2.1 m.2.2 o = c)
  nontrivial_msg := ⟨(0, 0, 0), (0, 0, 1), by decide⟩

/-- Range-bounded `Fin 256` wrapper for `com257`: perfectly binding because `t < 256 < 257`
prevents wrap-around modulo `257`. -/
private def com257Fin256Scheme :
    Crypto.Commitment.Scheme Unit (ZMod 257 × ZMod 257 × Fin 256) (Fin 4 → ZMod 257) ℕ where
  keyGen := pure ()
  commit _ m := pure (com257 m.1 m.2.1 m.2.2.val 0, 0)
  verify _ m c o := decide (com257 m.1 m.2.1 m.2.2.val o = c)
  nontrivial_msg := ⟨(0, 0, ⟨0, by decide⟩), (0, 0, ⟨1, by decide⟩), by decide⟩

private theorem com257_injOn_lt_256 :
    ∀ (nf₁ ctx₁ : ZMod 257) (t₁ o₁ : ℕ) (nf₂ ctx₂ : ZMod 257) (t₂ o₂ : ℕ),
      t₁ < 256 → t₂ < 256 → com257 nf₁ ctx₁ t₁ o₁ = com257 nf₂ ctx₂ t₂ o₂ →
      nf₁ = nf₂ ∧ ctx₁ = ctx₂ ∧ t₁ = t₂ := by
  intro nf₁ ctx₁ t₁ o₁ nf₂ ctx₂ t₂ o₂ ht₁ ht₂ h
  have h0 : nf₁ = nf₂ := by simpa [com257] using congrFun h 0
  have h1 : ctx₁ = ctx₂ := by simpa [com257] using congrFun h 1
  have h2 : (t₁ : ZMod 257) = (t₂ : ZMod 257) := by simpa [com257] using congrFun h 2
  have hval := congrArg ZMod.val h2
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hval
  exact ⟨h0, h1, hval⟩

-- Negative witness: over unbounded `ℕ`, `com257Scheme` is trivially non-binding (`succProbability
-- = 1`) via `(0, 0, 0)` vs `(0, 0, 257)`.
example :
    let badAdv : Unit →
        ProbComp (Crypto.Commitment.BindingCollision (ZMod 257 × ZMod 257 × ℕ)
          (Fin 4 → ZMod 257) ℕ) := fun _ => pure
      { commitment := ![0, 0, 0, 0]
        msg₀ := (0, 0, 0)
        opening₀ := 0
        msg₁ := (0, 0, 257)
        opening₁ := 0 }
    (com257Scheme.bindingExperiment badAdv).succProbability = 1 := by
  intro badAdv
  have h257 : com257 0 0 257 0 = ![0, 0, 0, 0] := by
    ext i
    fin_cases i <;> decide
  have h0 : com257 0 0 0 0 = ![0, 0, 0, 0] := by
    ext i
    fin_cases i <;> decide
  have heval : ProbComp.eval (com257Scheme.bindingExperiment badAdv) = PMF.pure true := by
    simp [Crypto.Commitment.Scheme.bindingExperiment, Crypto.Commitment.Scheme.isBindingCollision,
      com257Scheme, badAdv, h0, h257]
  simp [Experiment.succProbability, Game.succProbability, heval]

-- Positive witness: on `t < 256`, `com257Fin256Scheme` has binding success probability `0` against
-- every adversary, and the `detCommitmentBindingReduction` term for `com257Scheme` at `bound = 256`
-- is also `0` via `bindingExperiment_detCommitmentBindingReduction_romDraftBridge_eq_zero_of_injOn`
-- on `t < 256`.
example (derive : IdealKeyMaterial (ZMod 257) 1 1 → (Fin 1 → ZMod 257) →
    ProbComp (Option (Fin (1 + 1) → ZMod 257)))
    (A : ROMDraftExtractedAdversary (ZMod 257) (ZMod 257) ℕ (Fin 4 → ZMod 257)
      (MultivariateQuadraticMap (ZMod 257) (Fin (1 + 1)) (Fin 1))
      (Option (Fin (1 + 1) → ZMod 257)) ((Fin 4 → ZMod 257) × ℕ) (Fin 1 → ZMod 257) ℕ) :
    (com257Fin256Scheme.bindingExperiment
      (fun k => clampBindingCollisionFin (by decide : 0 < 256) <$>
        detCommitmentBindingReduction com257 (idealUOVSystem (ZMod 257) 1 1 derive)
          (romDraftBridgeAdversary com257 (detScheme (idealUOVSystem (ZMod 257) 1 1 derive))
            detPolicy257 256 A) k)).succProbability = 0 ∧
    (com257Scheme.bindingExperiment
      (detCommitmentBindingReduction com257 (idealUOVSystem (ZMod 257) 1 1 derive)
        (romDraftBridgeAdversary com257 (detScheme (idealUOVSystem (ZMod 257) 1 1 derive))
          detPolicy257 256 A))).succProbability = 0 := by
  have hfin : ProbComp.eval (com257Fin256Scheme.bindingExperiment
      (fun k => clampBindingCollisionFin (by decide : 0 < 256) <$>
        detCommitmentBindingReduction com257 (idealUOVSystem (ZMod 257) 1 1 derive)
          (romDraftBridgeAdversary com257 (detScheme (idealUOVSystem (ZMod 257) 1 1 derive))
            detPolicy257 256 A) k)) = PMF.pure false := by
    simp only [Crypto.Commitment.Scheme.bindingExperiment, com257Fin256Scheme, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
    refine (congrArg (PMF.bind _) (funext fun col => congrArg PMF.pure ?_)).trans
      (PMF.bind_const _ _)
    simp only [Crypto.Commitment.Scheme.isBindingCollision, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    by_cases hne : col.msg₀ = col.msg₁
    · exact Or.inl (Or.inl (not_not.mpr hne))
    · by_cases hc0 : com257 col.msg₀.1 col.msg₀.2.1 col.msg₀.2.2.val col.opening₀ = col.commitment
      · right
        intro hc1
        obtain ⟨h1, h2, h3⟩ := com257_injOn_lt_256 _ _ _ _ _ _ _ _ col.msg₀.2.2.isLt
          col.msg₁.2.2.isLt (hc0.trans hc1.symm)
        exact hne (Prod.ext h1 (Prod.ext h2 (Fin.ext h3)))
      · exact Or.inl (Or.inr hc0)
  refine ⟨by simp [Experiment.succProbability, Game.succProbability, hfin],
    bindingExperiment_detCommitmentBindingReduction_romDraftBridge_eq_zero_of_injOn com257
      (idealUOVSystem (ZMod 257) 1 1 derive) detPolicy257 256 com257Scheme
      (fun _ _ _ _ _ _ => rfl) com257_injOn_lt_256 A⟩

/-- `detPolicy257` inside `romDraftExtractedHandler` (paired with `UOV.idealUOVSystem (ZMod 257)
1 1`) accepts `hint = 255` (appending one pending ticket and advancing policy state to `1`) and
rejects `hint = 256` (`none`, leaving pending empty and policy state unchanged). -/
example (derive : IdealKeyMaterial (ZMod 257) 1 1 → (Fin 1 → ZMod 257) →
    ProbComp (Option (Fin (1 + 1) → ZMod 257)))
    (keys : MultivariateQuadraticMap (ZMod 257) (Fin (1 + 1)) (Fin 1) ×
      (IdealKeyMaterial (ZMod 257) 1 1 ×
        ((Fin 1 → ZMod 257) → Option (Fin (1 + 1) → ZMod 257)))) :
    (∀ reply cache' ist',
      (reply, cache', ist') ∈
        (romDraftExtractedHandler com257 (detScheme (idealUOVSystem (ZMod 257) 1 1 derive))
          detPolicy257 256 keys (.inl (.agreeIssue 0 255)) ([], ⟨0, [], [], []⟩)).support →
        reply = some { ticket := 0, amount := 255 } ∧
          ist'.pending.length = 1 ∧ ist'.policyState = 1) ∧
    (∀ reply cache' ist',
      (reply, cache', ist') ∈
        (romDraftExtractedHandler com257 (detScheme (idealUOVSystem (ZMod 257) 1 1 derive))
          detPolicy257 256 keys (.inl (.agreeIssue 0 256)) ([], ⟨0, [], [], []⟩)).support →
        reply = none ∧ ist'.pending = [] ∧ ist'.policyState = 0) := by
  refine ⟨fun reply cache' ist' h => ?_, fun reply cache' ist' h => ?_⟩
  · dsimp only [romDraftExtractedHandler, romDraftStep, agreeIssueTransition, detPolicy257,
      StateT.run, Bind.bind, StateT.bind, StateT.lift] at h
    simp only [Nat.reduceLeDiff, Nat.reduceLT, and_self, ↓reduceIte] at h
    erw [ProbComp.eval_pure, PMF.pure_bind] at h
    simp only [Pure.pure, StateT.pure, PMF.map, PMF.pure_bind, Function.comp_def] at h
    erw [PMF.mem_support_pure_iff] at h
    rcases Prod.mk.inj h with ⟨rfl, hst⟩
    rcases Prod.mk.inj hst with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · dsimp only [romDraftExtractedHandler, romDraftStep, agreeIssueTransition, detPolicy257,
      StateT.run, Bind.bind, StateT.bind, StateT.lift] at h
    simp only [Nat.reduceLeDiff, Nat.lt_irrefl, and_false, ↓reduceIte] at h
    erw [ProbComp.eval_pure, PMF.pure_bind] at h
    simp only [Pure.pure, StateT.pure, PMF.map, PMF.pure_bind, Function.comp_def] at h
    erw [PMF.mem_support_pure_iff] at h
    rcases Prod.mk.inj h with ⟨rfl, hst⟩
    rcases Prod.mk.inj hst with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

/-- `agreeIssue`-only client over `UOV.idealUOVSystem (ZMod 257) 1 1` (`0` spend/RO queries). -/
private def idealUOV257AgreeOnlyClient :
    ROMDraftExtractedAdversary (ZMod 257) (ZMod 257) ℕ (Fin 4 → ZMod 257)
      (MultivariateQuadraticMap (ZMod 257) (Fin (1 + 1)) (Fin 1))
      (Option (Fin (1 + 1) → ZMod 257)) ((Fin 4 → ZMod 257) × ℕ) (Fin 1 → ZMod 257) ℕ :=
  fun _ => do
    let _ ← ProbOracleComp.query
      (spec := (fun q : DraftQuery (ZMod 257) (ZMod 257) ℕ (Fin 4 → ZMod 257)
          (Option (Fin (1 + 1) → ZMod 257)) ℕ =>
        draftReply (Option (Fin (1 + 1) → ZMod 257)) q) ⊕ₒ
        (fun _ : (Fin 4 → ZMod 257) × ℕ => Fin 1 → ZMod 257))
      (.inl (.agreeIssue 0 255))
    return 0

/-- `.spend` + direct-RO exercising client over `UOV.idealUOVSystem (ZMod 257) 1 1` (`q_R = 2`,
`q_H = 1`): queries `.agreeIssue`, `.issue`, direct RO, and `.spend` with `com257`. -/
private def idealUOV257SpendClient :
    ROMDraftExtractedAdversary (ZMod 257) (ZMod 257) ℕ (Fin 4 → ZMod 257)
      (MultivariateQuadraticMap (ZMod 257) (Fin (1 + 1)) (Fin 1))
      (Option (Fin (1 + 1) → ZMod 257)) ((Fin 4 → ZMod 257) × ℕ) (Fin 1 → ZMod 257) ℕ :=
  fun _ => do
    let _ ← ProbOracleComp.query
      (spec := (fun q : DraftQuery (ZMod 257) (ZMod 257) ℕ (Fin 4 → ZMod 257)
          (Option (Fin (1 + 1) → ZMod 257)) ℕ =>
        draftReply (Option (Fin (1 + 1) → ZMod 257)) q) ⊕ₒ
        (fun _ : (Fin 4 → ZMod 257) × ℕ => Fin 1 → ZMod 257))
      (.inl (.agreeIssue 1 10))
    let sig? ← ProbOracleComp.query
      (spec := (fun q : DraftQuery (ZMod 257) (ZMod 257) ℕ (Fin 4 → ZMod 257)
          (Option (Fin (1 + 1) → ZMod 257)) ℕ =>
        draftReply (Option (Fin (1 + 1) → ZMod 257)) q) ⊕ₒ
        (fun _ : (Fin 4 → ZMod 257) × ℕ => Fin 1 → ZMod 257))
      (.inl (.issue ⟨0, com257 1 1 10 0, 1, 0⟩))
    let _ ← ProbOracleComp.query
      (spec := (fun q : DraftQuery (ZMod 257) (ZMod 257) ℕ (Fin 4 → ZMod 257)
          (Option (Fin (1 + 1) → ZMod 257)) ℕ =>
        draftReply (Option (Fin (1 + 1) → ZMod 257)) q) ⊕ₒ
        (fun _ : (Fin 4 → ZMod 257) × ℕ => Fin 1 → ZMod 257))
      (.inr (com257 1 1 10 0, 0))
    let _ ← ProbOracleComp.query
      (spec := (fun q : DraftQuery (ZMod 257) (ZMod 257) ℕ (Fin 4 → ZMod 257)
          (Option (Fin (1 + 1) → ZMod 257)) ℕ =>
        draftReply (Option (Fin (1 + 1) → ZMod 257)) q) ⊕ₒ
        (fun _ : (Fin 4 → ZMod 257) × ℕ => Fin 1 → ZMod 257))
      (.inl (.spend
        { ctx := 1, nullifier := 1, debit := 5, changeCommitment := com257 2 1 5 0,
          oldCredit := 10, oldOpening := 0, oldRefund := 0, signature := sig?.getD none,
          newNullifier := 2, newCredit := 5, newOpening := 0 }))
    return 1

private theorem idealUOV257SpendClient_callBounded :
    ROMDraftExtractedCallBounded idealUOV257SpendClient 2 1 := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · unfold idealUOV257SpendClient
    refine OracleComp.IsCostBounded.mono ?_ (show 0 + (1 + (0 + (1 + 0))) ≤ 2 by decide)
    refine (ProbOracleComp.isCostBounded_query romDraftRequestCost _).bind fun _ => ?_
    refine (ProbOracleComp.isCostBounded_query romDraftRequestCost _).bind fun _ => ?_
    refine (ProbOracleComp.isCostBounded_query romDraftRequestCost _).bind fun _ => ?_
    refine (ProbOracleComp.isCostBounded_query romDraftRequestCost _).bind fun _ => ?_
    exact OracleComp.IsCostBounded.pure 1 0
  · unfold idealUOV257SpendClient
    refine OracleComp.IsCostBounded.mono ?_ (show 0 + (0 + (1 + (0 + 0))) ≤ 1 by decide)
    refine (ProbOracleComp.isCostBounded_query romDraftDirectHashCost _).bind fun _ => ?_
    refine (ProbOracleComp.isCostBounded_query romDraftDirectHashCost _).bind fun _ => ?_
    refine (ProbOracleComp.isCostBounded_query romDraftDirectHashCost _).bind fun _ => ?_
    refine (ProbOracleComp.isCostBounded_query romDraftDirectHashCost _).bind fun _ => ?_
    exact OracleComp.IsCostBounded.pure 1 0

/-- End-to-end draft-issuer conservation theorem instantiated with the range-bounded `Fin 256`
commitment scheme `com257Fin256Scheme` on `UOV.idealUOVSystem (ZMod 257) 1 1`, `detPolicy257`,
and the `.issue`/`.spend`/RO-exercising client `idealUOV257SpendClient` (alongside the
`agreeIssue`-only check `idealUOV257AgreeOnlyClient` and a `.spend`-exercising `detScheme` bound
on `bijectiveDraftForger`). -/
example (derive : IdealKeyMaterial (ZMod 257) 1 1 → (Fin 1 → ZMod 257) →
    ProbComp (Option (Fin (1 + 1) → ZMod 257))) :
    Game.succProbability
        (romDraftExtractedConservationExperiment com257
          (detScheme (idealUOVSystem (ZMod 257) 1 1 derive)) detPolicy257 256
          idealUOV257SpendClient) ≤
      (1 + 2 + 2 + 1 : ℝ≥0) *
        ((Signature.targetExperiment (idealUOVSystem (ZMod 257) 1 1 derive).toRawScheme
            (fun _ => ProbComp.uniform (Fin 1 → ZMod 257))
            (detInverter (idealUOVSystem (ZMod 257) 1 1 derive) (1 + 2 + 2)
              (romTargetForger com257 (detScheme (idealUOVSystem (ZMod 257) 1 1 derive))
                (romDraftBridgeAdversary com257
                  (detScheme (idealUOVSystem (ZMod 257) 1 1 derive)) detPolicy257 256
                  idealUOV257SpendClient)))).succProbability +
          (psExperimentReal (idealUOVSystem (ZMod 257) 1 1 derive)
              (detPSOneDistinguisher (idealUOVSystem (ZMod 257) 1 1 derive) (1 + 2 + 2)
                (romTargetForger com257 (detScheme (idealUOVSystem (ZMod 257) 1 1 derive))
                  (romDraftBridgeAdversary com257
                    (detScheme (idealUOVSystem (ZMod 257) 1 1 derive)) detPolicy257 256
                    idealUOV257SpendClient)))).advantage
            (psExperimentSim (idealUOVSystem (ZMod 257) 1 1 derive)
              (detPSOneDistinguisher (idealUOVSystem (ZMod 257) 1 1 derive) (1 + 2 + 2)
                (romTargetForger com257 (detScheme (idealUOVSystem (ZMod 257) 1 1 derive))
                  (romDraftBridgeAdversary com257
                    (detScheme (idealUOVSystem (ZMod 257) 1 1 derive)) detPolicy257 256
                    idealUOV257SpendClient))))) +
      (psExperimentReal (idealUOVSystem (ZMod 257) 1 1 derive)
          (detPSDistinguisher (idealUOVSystem (ZMod 257) 1 1 derive)
            (romTargetForger com257 (detScheme (idealUOVSystem (ZMod 257) 1 1 derive))
              (romDraftBridgeAdversary com257
                (detScheme (idealUOVSystem (ZMod 257) 1 1 derive)) detPolicy257 256
                idealUOV257SpendClient)))).advantage
        (psExperimentSim (idealUOVSystem (ZMod 257) 1 1 derive)
          (detPSDistinguisher (idealUOVSystem (ZMod 257) 1 1 derive)
            (romTargetForger com257 (detScheme (idealUOVSystem (ZMod 257) 1 1 derive))
              (romDraftBridgeAdversary com257
                (detScheme (idealUOVSystem (ZMod 257) 1 1 derive)) detPolicy257 256
                idealUOV257SpendClient)))) +
      ((2 + (1 + 2 + 2)).choose 2 : ℝ≥0) * (Fintype.card (Fin 1 → ZMod 257) : ℝ≥0)⁻¹ +
      (com257Fin256Scheme.bindingExperiment
        (fun k => clampBindingCollisionFin (by decide : 0 < 256) <$>
          detCommitmentBindingReduction com257 (idealUOVSystem (ZMod 257) 1 1 derive)
            (romDraftBridgeAdversary com257 (detScheme (idealUOVSystem (ZMod 257) 1 1 derive))
              detPolicy257 256 idealUOV257SpendClient) k)).succProbability := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using
    romDraftExtractedConservation_detScheme_succProbability_le_of_finBound com257
      (idealUOVSystem (ZMod 257) 1 1 derive) detPolicy257 256 (by decide : 0 < 256)
      com257Fin256Scheme (fun _ _ _ _ _ _ => rfl) idealUOV257SpendClient
      idealUOV257SpendClient_callBounded

-- `agreeIssue`-only `idealUOV257AgreeOnlyClient` bound check (using `com257Fin256Scheme`) plus a
-- `.spend`/RO-exercising `detScheme` bound check on `bijectiveDraftForger` (where LHS = `1`).
example (derive : IdealKeyMaterial (ZMod 257) 1 1 → (Fin 1 → ZMod 257) →
    ProbComp (Option (Fin (1 + 1) → ZMod 257))) :
    Game.succProbability
        (romDraftExtractedConservationExperiment com257
          (detScheme (idealUOVSystem (ZMod 257) 1 1 derive)) detPolicy257 256
          idealUOV257AgreeOnlyClient) ≤
      (0 + 0 + 0 + 1 : ℝ≥0) *
        ((Signature.targetExperiment (idealUOVSystem (ZMod 257) 1 1 derive).toRawScheme
            (fun _ => ProbComp.uniform (Fin 1 → ZMod 257))
            (detInverter (idealUOVSystem (ZMod 257) 1 1 derive) (0 + 0 + 0)
              (romTargetForger com257 (detScheme (idealUOVSystem (ZMod 257) 1 1 derive))
                (romDraftBridgeAdversary com257
                  (detScheme (idealUOVSystem (ZMod 257) 1 1 derive)) detPolicy257 256
                  idealUOV257AgreeOnlyClient)))).succProbability +
          (psExperimentReal (idealUOVSystem (ZMod 257) 1 1 derive)
              (detPSOneDistinguisher (idealUOVSystem (ZMod 257) 1 1 derive) (0 + 0 + 0)
                (romTargetForger com257 (detScheme (idealUOVSystem (ZMod 257) 1 1 derive))
                  (romDraftBridgeAdversary com257
                    (detScheme (idealUOVSystem (ZMod 257) 1 1 derive)) detPolicy257 256
                    idealUOV257AgreeOnlyClient)))).advantage
            (psExperimentSim (idealUOVSystem (ZMod 257) 1 1 derive)
              (detPSOneDistinguisher (idealUOVSystem (ZMod 257) 1 1 derive) (0 + 0 + 0)
                (romTargetForger com257 (detScheme (idealUOVSystem (ZMod 257) 1 1 derive))
                  (romDraftBridgeAdversary com257
                    (detScheme (idealUOVSystem (ZMod 257) 1 1 derive)) detPolicy257 256
                    idealUOV257AgreeOnlyClient))))) +
      (psExperimentReal (idealUOVSystem (ZMod 257) 1 1 derive)
          (detPSDistinguisher (idealUOVSystem (ZMod 257) 1 1 derive)
            (romTargetForger com257 (detScheme (idealUOVSystem (ZMod 257) 1 1 derive))
              (romDraftBridgeAdversary com257
                (detScheme (idealUOVSystem (ZMod 257) 1 1 derive)) detPolicy257 256
                idealUOV257AgreeOnlyClient)))).advantage
        (psExperimentSim (idealUOVSystem (ZMod 257) 1 1 derive)
          (detPSDistinguisher (idealUOVSystem (ZMod 257) 1 1 derive)
            (romTargetForger com257 (detScheme (idealUOVSystem (ZMod 257) 1 1 derive))
              (romDraftBridgeAdversary com257
                (detScheme (idealUOVSystem (ZMod 257) 1 1 derive)) detPolicy257 256
                idealUOV257AgreeOnlyClient)))) +
      ((0 + (0 + 0 + 0)).choose 2 : ℝ≥0) * (Fintype.card (Fin 1 → ZMod 257) : ℝ≥0)⁻¹ +
      (com257Fin256Scheme.bindingExperiment
        (fun k => clampBindingCollisionFin (by decide : 0 < 256) <$>
          detCommitmentBindingReduction com257 (idealUOVSystem (ZMod 257) 1 1 derive)
            (romDraftBridgeAdversary com257 (detScheme (idealUOVSystem (ZMod 257) 1 1 derive))
              detPolicy257 256 idealUOV257AgreeOnlyClient) k)).succProbability ∧
    Game.succProbability
        (romDraftExtractedConservationExperiment testCom (detScheme bijectiveSys) draftPolicy16 16
          bijectiveDraftForger) ≤
      (1 + 1 + 1 + 1 : ℝ≥0) *
        ((Signature.targetExperiment bijectiveSys.toRawScheme (fun _ => ProbComp.uniform (ZMod 5))
            (detInverter bijectiveSys (1 + 1 + 1)
              (romTargetForger testCom (detScheme bijectiveSys)
                (romDraftBridgeAdversary testCom (detScheme bijectiveSys) draftPolicy16 16
                  bijectiveDraftForger)))).succProbability +
          (psExperimentReal bijectiveSys
              (detPSOneDistinguisher bijectiveSys (1 + 1 + 1)
                (romTargetForger testCom (detScheme bijectiveSys)
                  (romDraftBridgeAdversary testCom (detScheme bijectiveSys) draftPolicy16 16
                    bijectiveDraftForger)))).advantage
            (psExperimentSim bijectiveSys
              (detPSOneDistinguisher bijectiveSys (1 + 1 + 1)
                (romTargetForger testCom (detScheme bijectiveSys)
                  (romDraftBridgeAdversary testCom (detScheme bijectiveSys) draftPolicy16 16
                    bijectiveDraftForger))))) +
      (psExperimentReal bijectiveSys
          (detPSDistinguisher bijectiveSys
            (romTargetForger testCom (detScheme bijectiveSys)
              (romDraftBridgeAdversary testCom (detScheme bijectiveSys) draftPolicy16 16
                bijectiveDraftForger)))).advantage
        (psExperimentSim bijectiveSys
          (detPSDistinguisher bijectiveSys
            (romTargetForger testCom (detScheme bijectiveSys)
              (romDraftBridgeAdversary testCom (detScheme bijectiveSys) draftPolicy16 16
                bijectiveDraftForger)))) +
      ((1 + (1 + 1 + 1)).choose 2 : ℝ≥0) * (Fintype.card (ZMod 5) : ℝ≥0)⁻¹ +
      (testComScheme.bindingExperiment
        (detCommitmentBindingReduction testCom bijectiveSys
          (romDraftBridgeAdversary testCom (detScheme bijectiveSys) draftPolicy16 16
            bijectiveDraftForger))).succProbability := by
  have hcb0 : ROMDraftExtractedCallBounded idealUOV257AgreeOnlyClient 0 0 := by
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [← Nat.zero_add 0]
      exact (ProbOracleComp.isCostBounded_query romDraftRequestCost
        (.inl (.agreeIssue 0 255))).bind fun _ => OracleComp.IsCostBounded.pure (0 : ZMod 257) 0
    · rw [← Nat.zero_add 0]
      exact (ProbOracleComp.isCostBounded_query romDraftDirectHashCost
        (.inl (.agreeIssue 0 255))).bind fun _ => OracleComp.IsCostBounded.pure (0 : ZMod 257) 0
  have hcb1 : ROMDraftExtractedCallBounded bijectiveDraftForger 1 1 := by
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [← Nat.zero_add 1]
      refine (ProbOracleComp.isCostBounded_query romDraftRequestCost
        (.inr ((1, 1, 10), 0))).bind fun y => ?_
      rw [← Nat.add_zero 1]
      exact (ProbOracleComp.isCostBounded_query romDraftRequestCost
        (.inl (.spend
          { ctx := 1, nullifier := 1, debit := 5, changeCommitment := (2, 1, 5),
            oldCredit := 10, oldOpening := 0, oldRefund := 0, signature := some y,
            newNullifier := 2, newCredit := 5, newOpening := 0 }))).bind fun _ =>
        OracleComp.IsCostBounded.pure 1 0
    · rw [← Nat.add_zero 1]
      refine (ProbOracleComp.isCostBounded_query romDraftDirectHashCost
        (.inr ((1, 1, 10), 0))).bind fun y => ?_
      rw [← Nat.zero_add 0]
      exact (ProbOracleComp.isCostBounded_query romDraftDirectHashCost
        (.inl (.spend
          { ctx := 1, nullifier := 1, debit := 5, changeCommitment := (2, 1, 5),
            oldCredit := 10, oldOpening := 0, oldRefund := 0, signature := some y,
            newNullifier := 2, newCredit := 5, newOpening := 0 }))).bind fun _ =>
        OracleComp.IsCostBounded.pure 1 0
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_zero] using
      romDraftExtractedConservation_detScheme_succProbability_le_of_finBound com257
        (idealUOVSystem (ZMod 257) 1 1 derive) detPolicy257 256 (by decide : 0 < 256)
        com257Fin256Scheme (fun _ _ _ _ _ _ => rfl) idealUOV257AgreeOnlyClient hcb0
  · simpa only [Nat.cast_one] using
      romDraftExtractedConservation_detScheme_succProbability_le testCom testComScheme
        (fun _ _ _ _ _ _ => rfl) bijectiveSys draftPolicy16 16 bijectiveDraftForger hcb1

/-- `.spend` + direct-RO exercising salted client over `UOV.idealUOVSystem (ZMod 257) 1 1` with
`Salt := Fin 256` (`q_R = 2`, `q_H = 1`). -/
private def idealUOV257SaltedSpendClient :
    ROMDraftExtractedAdversary (ZMod 257) (ZMod 257) ℕ (Fin 4 → ZMod 257)
      (MultivariateQuadraticMap (ZMod 257) (Fin (1 + 1)) (Fin 1))
      (Fin 256 × Option (Fin (1 + 1) → ZMod 257))
      (((Fin 4 → ZMod 257) × ℕ) × Fin 256) (Fin 1 → ZMod 257) ℕ :=
  fun _ => do
    let _ ← ProbOracleComp.query
      (spec := (fun q : DraftQuery (ZMod 257) (ZMod 257) ℕ (Fin 4 → ZMod 257)
          (Fin 256 × Option (Fin (1 + 1) → ZMod 257)) ℕ =>
        draftReply (Fin 256 × Option (Fin (1 + 1) → ZMod 257)) q) ⊕ₒ
        (fun _ : ((Fin 4 → ZMod 257) × ℕ) × Fin 256 => Fin 1 → ZMod 257))
      (.inl (.agreeIssue 1 10))
    let sig? ← ProbOracleComp.query
      (spec := (fun q : DraftQuery (ZMod 257) (ZMod 257) ℕ (Fin 4 → ZMod 257)
          (Fin 256 × Option (Fin (1 + 1) → ZMod 257)) ℕ =>
        draftReply (Fin 256 × Option (Fin (1 + 1) → ZMod 257)) q) ⊕ₒ
        (fun _ : ((Fin 4 → ZMod 257) × ℕ) × Fin 256 => Fin 1 → ZMod 257))
      (.inl (.issue ⟨0, com257 1 1 10 0, 1, 0⟩))
    let _ ← ProbOracleComp.query
      (spec := (fun q : DraftQuery (ZMod 257) (ZMod 257) ℕ (Fin 4 → ZMod 257)
          (Fin 256 × Option (Fin (1 + 1) → ZMod 257)) ℕ =>
        draftReply (Fin 256 × Option (Fin (1 + 1) → ZMod 257)) q) ⊕ₒ
        (fun _ : ((Fin 4 → ZMod 257) × ℕ) × Fin 256 => Fin 1 → ZMod 257))
      (.inr ((com257 1 1 10 0, 0), 0))
    let _ ← ProbOracleComp.query
      (spec := (fun q : DraftQuery (ZMod 257) (ZMod 257) ℕ (Fin 4 → ZMod 257)
          (Fin 256 × Option (Fin (1 + 1) → ZMod 257)) ℕ =>
        draftReply (Fin 256 × Option (Fin (1 + 1) → ZMod 257)) q) ⊕ₒ
        (fun _ : ((Fin 4 → ZMod 257) × ℕ) × Fin 256 => Fin 1 → ZMod 257))
      (.inl (.spend
        { ctx := 1, nullifier := 1, debit := 5, changeCommitment := com257 2 1 5 0,
          oldCredit := 10, oldOpening := 0, oldRefund := 0, signature := sig?.getD (0, none),
          newNullifier := 2, newCredit := 5, newOpening := 0 }))
    return 1

private theorem idealUOV257SaltedSpendClient_callBounded :
    ROMDraftExtractedCallBounded idealUOV257SaltedSpendClient 2 1 := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · unfold idealUOV257SaltedSpendClient
    refine OracleComp.IsCostBounded.mono ?_ (show 0 + (1 + (0 + (1 + 0))) ≤ 2 by decide)
    refine (ProbOracleComp.isCostBounded_query romDraftRequestCost _).bind fun _ => ?_
    refine (ProbOracleComp.isCostBounded_query romDraftRequestCost _).bind fun _ => ?_
    refine (ProbOracleComp.isCostBounded_query romDraftRequestCost _).bind fun _ => ?_
    refine (ProbOracleComp.isCostBounded_query romDraftRequestCost _).bind fun _ => ?_
    exact OracleComp.IsCostBounded.pure 1 0
  · unfold idealUOV257SaltedSpendClient
    refine OracleComp.IsCostBounded.mono ?_ (show 0 + (0 + (1 + (0 + 0))) ≤ 1 by decide)
    refine (ProbOracleComp.isCostBounded_query romDraftDirectHashCost _).bind fun _ => ?_
    refine (ProbOracleComp.isCostBounded_query romDraftDirectHashCost _).bind fun _ => ?_
    refine (ProbOracleComp.isCostBounded_query romDraftDirectHashCost _).bind fun _ => ?_
    refine (ProbOracleComp.isCostBounded_query romDraftDirectHashCost _).bind fun _ => ?_
    exact OracleComp.IsCostBounded.pure 1 0

/-- Salted `Fin 256` range-bounded commitment-binding and conservation transfer checks on
`saltedScheme (idealUOVSystem (ZMod 257) 1 1 derive) (Fin 256)` with `com257Fin256Scheme` and
`com257_injOn_lt_256`. -/
example (derive : IdealKeyMaterial (ZMod 257) 1 1 → (Fin 1 → ZMod 257) →
    ProbComp (Option (Fin (1 + 1) → ZMod 257))) :
    (com257Scheme.bindingExperiment
      (saltedCommitmentBindingReduction (Salt := Fin 256) com257
        (idealUOVSystem (ZMod 257) 1 1 derive)
        (romDraftBridgeAdversary com257
          (saltedScheme (idealUOVSystem (ZMod 257) 1 1 derive) (Fin 256))
          detPolicy257 256 idealUOV257SaltedSpendClient))).succProbability = 0 ∧
    Game.succProbability
        (romDraftExtractedConservationExperiment com257
          (saltedScheme (idealUOVSystem (ZMod 257) 1 1 derive) (Fin 256)) detPolicy257 256
          idealUOV257SaltedSpendClient) ≤
      (1 + 2 + 2 + 1 : ℝ≥0) *
        (Signature.targetExperiment (idealUOVSystem (ZMod 257) 1 1 derive).toRawScheme
            (fun _ => ProbComp.uniform (Fin 1 → ZMod 257))
            (saltedInverter (idealUOVSystem (ZMod 257) 1 1 derive) (Fin 256) (1 + 2 + 2)
              (romTargetForger com257
                (saltedScheme (idealUOVSystem (ZMod 257) 1 1 derive) (Fin 256))
                (romDraftBridgeAdversary com257
                  (saltedScheme (idealUOVSystem (ZMod 257) 1 1 derive) (Fin 256)) detPolicy257 256
                  idealUOV257SaltedSpendClient)))).succProbability +
      (psExperimentReal (idealUOVSystem (ZMod 257) 1 1 derive)
          (saltedPSDistinguisher (idealUOVSystem (ZMod 257) 1 1 derive) (Fin 256)
            (romTargetForger com257
              (saltedScheme (idealUOVSystem (ZMod 257) 1 1 derive) (Fin 256))
              (romDraftBridgeAdversary com257
                (saltedScheme (idealUOVSystem (ZMod 257) 1 1 derive) (Fin 256)) detPolicy257 256
                idealUOV257SaltedSpendClient)))).advantage
        (psExperimentSim (idealUOVSystem (ZMod 257) 1 1 derive)
          (saltedPSDistinguisher (idealUOVSystem (ZMod 257) 1 1 derive) (Fin 256)
            (romTargetForger com257
              (saltedScheme (idealUOVSystem (ZMod 257) 1 1 derive) (Fin 256))
              (romDraftBridgeAdversary com257
                (saltedScheme (idealUOVSystem (ZMod 257) 1 1 derive) (Fin 256)) detPolicy257 256
                idealUOV257SaltedSpendClient)))) +
      ((2 * (1 + 2 + 2) + Nat.choose 2 2 : ℕ) : ℝ≥0) * (Fintype.card (Fin 256) : ℝ≥0)⁻¹ +
      (com257Fin256Scheme.bindingExperiment
        (fun k => clampBindingCollisionFin (by decide : 0 < 256) <$>
          saltedCommitmentBindingReduction (Salt := Fin 256) com257
            (idealUOVSystem (ZMod 257) 1 1 derive)
            (romDraftBridgeAdversary com257
              (saltedScheme (idealUOVSystem (ZMod 257) 1 1 derive) (Fin 256)) detPolicy257 256
              idealUOV257SaltedSpendClient) k)).succProbability := by
  refine ⟨bindingExperiment_saltedCommitmentBindingReduction_romDraftBridge_eq_zero_of_injOn
      com257 (idealUOVSystem (ZMod 257) 1 1 derive) detPolicy257 256 com257Scheme
      (fun _ _ _ _ _ _ => rfl) com257_injOn_lt_256 idealUOV257SaltedSpendClient, ?_⟩
  simpa only [Nat.cast_one, Nat.cast_ofNat] using
    romDraftExtractedConservation_saltedScheme_succProbability_le_of_finBound (Salt := Fin 256)
      com257 (idealUOVSystem (ZMod 257) 1 1 derive) detPolicy257 256 (by decide : 0 < 256)
      com257Fin256Scheme (fun _ _ _ _ _ _ => rfl) idealUOV257SaltedSpendClient
      idealUOV257SaltedSpendClient_callBounded

end CslibFrontierTests.Crypto.AnonymousTokenDraftUOVBridge
