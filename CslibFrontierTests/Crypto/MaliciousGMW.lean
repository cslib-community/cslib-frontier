/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.MaliciousGMW.ActiveSeparation

import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Tests: Idealized `(F_CT, F_Com, F_ZK^Ω)`-Hybrid Malicious GMW Compiler Witnesses

Concrete boundary and cheating witnesses for `Cslib.Crypto.Protocols.MPC.MaliciousGMW`:

1. Positive `(true, true)` delivery (`honestOut 1 = some true`) and empty-coalition `C = ∅`
   delivery (`o.Delivered`) for `realHybridExec twoPartyAndProtocol ot14World`.
2. Concrete cheating adversary failing `fZKProveVerify` (`= false`) on `twoPartyMulProtocol`,
   triggering unanimous `o.Aborted` (`witness_maliciousGMW_cheating_zk_abort`).
3. Concrete Phase-1 `none` refusal abort and Phase-2 `ok2 = false` coin-toss abort triggering
   `o.Aborted` (`witness_maliciousGMW_phase12_abort`).
-/

public section

namespace CslibFrontierTests.Crypto.MaliciousGMW

open Cslib.Crypto
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious
open Cslib.Crypto.Protocols.MPC.MaliciousGMW
open scoped NNReal

/-- Cheating adversary against `twoPartyMulProtocol` at `C = {0}` that submits the constant
all-`true` OT sender table while claiming dummy witness `(false, false)` to `F_ZK^Ω`. -/
noncomputable def cheatingZKAdversary :
    ActiveAdversary twoPartyMulProtocol ({0} : Finset (Fin 2)) Unit where
  State1 := Unit
  State2 := Unit
  phase1Commit _ := PMF.pure (fun _ => some (false, false), ())
  onAbort1 _ := PMF.pure ()
  phase2CoinToss _ _ := PMF.pure (fun _ => true, ())
  onAbort2 _ := PMF.pure ()
  phase3 :=
    .oracle
      (fun _ => PMF.pure (fun _ => true,
        fun s _ =>
          if hs0 : s = 0 then
            hs0.symm ▸ some (fun _ => true, ((false, false), false))
          else none,
        ()))
      (fun _ => PMF.pure ())
      (fun _ _ => PMF.pure ())
      (.done fun _ => PMF.pure (fun _ => true, ()))

/-- Phase-1 refusal adversary (`comC 0 = none`) against `twoPartyMulProtocol` at `C = {0}`. -/
noncomputable def phase1AbortAdversary :
    ActiveAdversary twoPartyMulProtocol ({0} : Finset (Fin 2)) Unit where
  State1 := Unit
  State2 := Unit
  phase1Commit _ := PMF.pure (fun _ => none, ())
  onAbort1 _ := PMF.pure ()
  phase2CoinToss _ _ := PMF.pure (fun _ => false, ())
  onAbort2 _ := PMF.pure ()
  phase3 :=
    .oracle (fun _ => PMF.pure (fun _ => false, fun _ _ => none, ()))
      (fun _ => PMF.pure ()) (fun _ _ => PMF.pure ())
      (.done fun _ => PMF.pure (fun _ => false, ()))

/-- Phase-2 coin-toss abort adversary (`ok2 0 = false`) against `twoPartyMulProtocol`
at `C = {0}`. -/
noncomputable def phase2AbortAdversary :
    ActiveAdversary twoPartyMulProtocol ({0} : Finset (Fin 2)) Unit where
  State1 := Unit
  State2 := Unit
  phase1Commit xC := PMF.pure (fun i => some (xC i), ())
  onAbort1 _ := PMF.pure ()
  phase2CoinToss _ _ := PMF.pure (fun _ => false, ())
  onAbort2 _ := PMF.pure ()
  phase3 :=
    .oracle (fun _ => PMF.pure (fun _ => false, fun _ _ => none, ()))
      (fun _ => PMF.pure ()) (fun _ _ => PMF.pure ())
      (.done fun _ => PMF.pure (fun _ => false, ()))

/-- Witness 1: positive `(true, true)` honest delivery (`honestOut 1 = some true`) and `C = ∅`
unconditional delivery (`o.Delivered`) for `twoPartyAndProtocol`. -/
theorem witness_maliciousGMW_honest_delivery :
    (∀ o ∈ (realHybridExec twoPartyAndProtocol ot14World ({0} : Finset (Fin 2))
        (honestAdversary twoPartyAndProtocol ({0} : Finset (Fin 2))) (fun _ => true)).support,
      o.honestOut 1 (by decide) = some true) ∧
    (∀ (A : ActiveAdversary twoPartyAndProtocol (∅ : Finset (Fin 2)) Unit)
        (o : ExecutionOutcome (Fin 2) (fun _ => Bool) (∅ : Finset (Fin 2)) Unit),
      o ∈ (realHybridExec twoPartyAndProtocol ot14World ∅ A (fun _ => true)).support →
      o.Delivered) := by
  refine ⟨fun o ho => ?_,
    fun A o ho => idealHybrid_correct_empty twoPartyAndProtocol ot14World A _ ho⟩
  rw [realHybridExec_honestAdversary, PMF.mem_support_map_iff] at ho
  rcases ho with ⟨⟨_, outs⟩, hsup, rfl⟩
  have hmem :
      outs ∈ ((twoPartyAndProtocol.evalWith ot14World (fun _ => true)).map Prod.snd).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨_, hsup, rfl⟩
  have hp := perfectSemiHonestPrivate_twoPartyAnd ∅ (fun _ => true)
  have hproj := congrArg (PMF.map Prod.snd) hp
  simp only [Protocol.realJoint, eval_idealJoint, twoPartyAndFunctionality,
    Functionality.ofDeterministic, Cslib.ProbComp.eval_pure, PMF.pure_bind,
    PMF.map_comp, Function.comp_def] at hproj
  change outs ∈ (PMF.map (fun x => (Prod.map (∅ : Finset (Fin 2)).restrict id x).2)
    (twoPartyAndProtocol.evalWith ot14World (fun _ => true))).support at hmem
  rw [← hproj, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨_, _, rfl⟩
  simp

/-- Witness 2a: cheating `F_ZK^Ω` witness (`cheatingZKAdversary`) triggers unanimous `o.Aborted`. -/
theorem witness_maliciousGMW_cheating_zk_abort :
    ∀ o ∈ (realHybridExec twoPartyMulProtocol ot14World ({0} : Finset (Fin 2))
        cheatingZKAdversary (fun _ => (false, false))).support, o.Aborted := by
  intro o ho
  rw [realHybridExec_eq] at ho
  simp only [cheatingZKAdversary] at ho
  rw [PMF.mem_support_bind_iff] at ho
  rcases ho with ⟨⟨comC, st1⟩, h1, ho⟩
  rw [PMF.mem_support_pure_iff] at h1
  rcases h1 with ⟨rfl, rfl⟩
  split_ifs at ho with hcom
  · rw [PMF.mem_support_bind_iff] at ho
    rcases ho with ⟨comR, _, ho⟩
    rw [PMF.mem_support_bind_iff] at ho
    rcases ho with ⟨⟨ok2, st2⟩, h2, ho⟩
    rw [PMF.mem_support_pure_iff] at h2
    rcases h2 with ⟨rfl, rfl⟩
    split_ifs at ho with hok2
    · dsimp only [twoPartyMulProtocol] at ho
      rw [execSteps_oracle, PMF.pure_bind] at ho
      dsimp only at ho
      split_ifs at ho with hhall
      · exfalso
        have h00 : (Function.Embedding.refl (Fin 2)) 0 ∈ ({0} : Finset (Fin 2)) := by decide
        have h0 := hhall.2 0
        dsimp only [resolveGuard] at h0
        simp only [h00, ↓reduceDIte] at h0
        erw [verifyHybrid_apply] at h0
        have hp0 : patchInput ({0} : Finset (Fin 2)) (fun _ => (false, false))
            (fun i => (some (false, false)).get (hcom i))
            ((Function.Embedding.refl (Fin 2)) 0) = (false, false) := by
          rw [Function.Embedding.refl_apply, patchInput_mem _ _ _ (by decide)]
          rfl
        erw [hp0] at h0
        have hne : ∀ b : Bool,
            (fun _ : Fin 4 => true) ≠ twoPartyMulQuery 0 ((false, false), b) := by
          intro b heq
          cases b
          · have h := congrFun heq 0
            simp only [twoPartyMulQuery, twoPartyMulResidual, fin4ToBoolPair] at h
            erw [Fin.cases_zero] at h
            exact absurd h (by decide)
          · have h := congrFun heq 3
            simp only [twoPartyMulQuery, twoPartyMulResidual, fin4ToBoolPair] at h
            erw [Fin.cases_zero] at h
            exact absurd h (by decide)
        erw [fZKProveVerify_eq_false_of_ne (hne _)] at h0
        simp at h0
      · rw [PMF.mem_support_map_iff] at ho
        rcases ho with ⟨a, _, rfl⟩
        exact fun _ _ => rfl
    · exfalso; exact hok2 (by simp)
  · exfalso; exact hcom fun _ => rfl

/-- Witness 2b: both Phase-1 refusal (`phase1AbortAdversary`) and Phase-2 coin-toss abort
(`phase2AbortAdversary`) trigger `o.Aborted`. -/
theorem witness_maliciousGMW_phase12_abort :
    (∀ o ∈ (realHybridExec twoPartyMulProtocol ot14World ({0} : Finset (Fin 2))
        phase1AbortAdversary (fun _ => (false, false))).support, o.Aborted) ∧
    (∀ o ∈ (realHybridExec twoPartyMulProtocol ot14World ({0} : Finset (Fin 2))
        phase2AbortAdversary (fun _ => (false, false))).support, o.Aborted) := by
  refine ⟨fun o ho => ?_, fun o ho => ?_⟩
  · rw [realHybridExec_eq] at ho
    simp only [phase1AbortAdversary] at ho
    rw [PMF.mem_support_bind_iff] at ho
    rcases ho with ⟨⟨comC, st1⟩, h1, ho⟩
    rw [PMF.mem_support_pure_iff] at h1
    rcases h1 with ⟨rfl, rfl⟩
    split_ifs at ho with hcom
    · exfalso; simp at hcom
    · rw [PMF.mem_support_map_iff] at ho
      rcases ho with ⟨a, _, rfl⟩
      exact fun _ _ => rfl
  · rw [realHybridExec_eq] at ho
    simp only [phase2AbortAdversary] at ho
    rw [PMF.mem_support_bind_iff] at ho
    rcases ho with ⟨⟨comC, st1⟩, h1, ho⟩
    rw [PMF.mem_support_pure_iff] at h1
    rcases h1 with ⟨rfl, rfl⟩
    split_ifs at ho with hcom
    · rw [PMF.mem_support_bind_iff] at ho
      rcases ho with ⟨comR, _, ho⟩
      rw [PMF.mem_support_bind_iff] at ho
      rcases ho with ⟨⟨ok2, st2⟩, h2, ho⟩
      rw [PMF.mem_support_pure_iff] at h2
      rcases h2 with ⟨rfl, rfl⟩
      split_ifs at ho with hok2
      · exfalso; simp at hok2
      · rw [PMF.mem_support_map_iff] at ho
        rcases ho with ⟨a, _, rfl⟩
        exact fun _ _ => rfl
    · exfalso; exact hcom fun _ => rfl

end CslibFrontierTests.Crypto.MaliciousGMW
