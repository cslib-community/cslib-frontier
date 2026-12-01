/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE
import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for Ideal Symmetric AE (`fae`) and `aeProtocol` Endpoints

Private client exercising `faeFixedLen`, `faeWord`, `aeProtocol`, `aeSim`, and the standalone
endpoint certificates on a concrete deterministic tagged cipher (`taggedCipher`):
* honest (`C = ∅`) length-only leakage, replay tolerance, first-write-wins collision immutability,
  and immediate-poll rejection of an unknown ciphertext (`some (.received none)`);
* late-registration freshness under `C = ∅`: delivering an initially unknown ciphertext and
  registering it before `poll` opens to the registered plaintext (poll-time lookup semantics);
* arbitrary-length acceptance in `faeWord` versus `κ`-bit filtering in `faeFixedLen`;
* corrupted-party (`C = {0}`, `C = {1}`) key exposure, plaintext leakage, forged delivery, and
  exact distribution equality via `eval_exec_aeProtocol_of_nonempty`;
* standalone endpoint strict-PPT certificates `fae_isPPT` and `aeProtocol_isPPT`.
-/

namespace CslibFrontierTests.Crypto.UCSymmetricAE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

private noncomputable def taggedCipher : SymmetricCipher where
  keyGen κ := pure (List.replicate κ true)
  encrypt _ _ msg := pure (true :: msg)
  decrypt _ _ ct := match ct with | true :: msg => some msg | _ => none
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by
    have hhead : ComputableInPolyTime (fun w : ℕ × List Bool × List Bool => w.2.2.headD false)
        (encProd encUnary (encProd encBits encBits)) encBool :=
      (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp (by polytime)
    have htail : ComputableInPolyTime (fun w : ℕ × List Bool × List Bool => w.2.2.tail)
        (encProd encUnary (encProd encBits encBits)) encBits :=
      (ListEncoding.tail (enc₁ := encBool) (enc := encBits)).computableInPolyTime.comp
        (by polytime)
    exact (ComputableInPolyTime.ite hhead
      ((ComputableInPolyTime.optionSome encBits).comp htail)
      (ComputableInPolyTime.const none)).of_enc_eq fun ⟨_, _, ct⟩ => by
        cases ct with | nil => rfl | cons b _ => cases b <;> rfl
  decrypt_encrypt := by
    intro _ _ _ _ _ _ hct
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct; subst hct; rfl

private theorem taggedCipher_keyGen (κ : ℕ) :
    taggedCipher.keyGen κ = pure (List.replicate κ true) := rfl
private theorem taggedCipher_encrypt (κ : ℕ) (k msg : List Bool) :
    taggedCipher.encrypt κ k msg = pure (true :: msg) := rfl
private theorem taggedCipher_decrypt (κ : ℕ) (k ct : List Bool) :
    taggedCipher.decrypt κ k ct = match ct with | true :: msg => some msg | _ => none := rfl
private theorem taggedCipher_keyLenBound_two : 2 ≤ keyLenBound taggedCipher 2 := by
  simpa using keyLenBound_ge taggedCipher 2 [true, true]
    (by simp [taggedCipher_keyGen, ProbComp.eval_pure])
private theorem stateT_map_apply {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : α → β) (x : StateT σ m α) (s : σ) :
    (f <$> x) s = Prod.map f id <$> x s := StateT.run_map f x s

local macro "run_fae" : tactic => `(tactic| (
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, corruptRouter, routeNet, IdealFunctionality.toProtocol,
    faeFixedLen, faeWord, fae, AEState.input, AEState.backdoor, AEReady1.resolve,
    insertTableIfAbsent, Machine.closeProgram_bind, Machine.closeProgram_map,
    Machine.closeProgram_pure, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
    StateT.run_map, ProbOracleComp.sample_pure, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure]
  simp [StateT.run_map, StateT.run, stateT_map_apply, PMF.pure_bind, PMF.pure_map]))

private def faeHonestSchedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (.inl (0, .send [true]))
    let r0 ← ProbOracleComp.query (.inr (.inr .readPendingSend))
    let _ ← ProbOracleComp.query (.inl (0, .send [true, false]))
    let r1 ← ProbOracleComp.query (.inr (.inr .readPendingSend))
    let _ ← ProbOracleComp.query (.inr (.inr (.deliverSend [true, true])))
    let _ ← ProbOracleComp.query (.inr (.inr (.deliverRecv [true, true] none)))
    let p1 ← ProbOracleComp.query (.inl (1, .poll))
    let _ ← ProbOracleComp.query (.inr (.inr (.deliverRecv [true, true] none)))
    let p2 ← ProbOracleComp.query (.inl (1, .poll))
    let _ ← ProbOracleComp.query (.inl (0, .send [false, true]))
    let _ ← ProbOracleComp.query (.inr (.inr (.deliverSend [true, true])))
    let _ ← ProbOracleComp.query (.inr (.inr (.deliverRecv [true, true] none)))
    let p3 ← ProbOracleComp.query (.inl (1, .poll))
    let _ ← ProbOracleComp.query (.inr (.inr (.deliverRecv [false, false] (some [false, false]))))
    let p4 ← ProbOracleComp.query (.inl (1, .poll))
    return decide (r0 = Sum.inr (.pendingSend none) ∧
      r1 = Sum.inr (.pendingSend (some (.leakage 2))) ∧
      p1 = some (.received (some [true, false])) ∧ p2 = some (.received (some [true, false])) ∧
      p3 = some (.received (some [true, false])) ∧ p4 = some (.received none))

/-- Concrete honest (`C = ∅`) execution of `faeFixedLen`: wrong-length filtering, length-only
leakage, replay tolerance, first-write-wins collision immutability, and immediate-poll rejection. -/
example : (exec faeFixedLen.toProtocol (dummyAdversary 2 _ _) ∅ faeHonestSchedule 2 []).eval =
    PMF.pure true := by unfold faeHonestSchedule; run_fae

private def faeLateRegSchedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (.inr (.inr (.deliverRecv [false, true] none)))
    let _ ← ProbOracleComp.query (.inl (0, .send [true, false]))
    let _ ← ProbOracleComp.query (.inr (.inr (.deliverSend [false, true])))
    let p ← ProbOracleComp.query (.inl (1, .poll))
    return decide (p = some (.received (some [true, false])))

/-- Late-registration freshness distinction under `C = ∅`: registering an initially unknown
ciphertext between `deliverRecv` and `poll` opens the pending slot to the registered message. -/
example : (exec faeFixedLen.toProtocol (dummyAdversary 2 _ _) ∅ faeLateRegSchedule 2 []).eval =
    PMF.pure true := by unfold faeLateRegSchedule; run_fae

private def faeWordSchedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (.inl (0, .send [true, false, true]))
    let r ← ProbOracleComp.query (.inr (.inr .readPendingSend))
    return decide (r = Sum.inr (.pendingSend (some (.leakage 3))))

/-- `faeWord` accepts arbitrary-length bit strings (3 bits at `κ = 2`) and leaks length. -/
example : (exec faeWord.toProtocol (dummyAdversary 2 _ _) ∅ faeWordSchedule 2 []).eval =
    PMF.pure true := by unfold faeWordSchedule; run_fae

private def faeCorruptSchedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (.inl (0, .send [true, false]))
    let r ← ProbOracleComp.query (.inr (.inr .readPendingSend))
    let _ ← ProbOracleComp.query (.inr (.inr (.deliverRecv [false] (some [false, true]))))
    let p ← ProbOracleComp.query (.inr (.inl (1, .poll)))
    return decide (r = Sum.inr (.pendingSend (some (.plaintext [true, false]))) ∧
      p = Sum.inl (some (.received (some [false, true]))))

/-- Corrupted (`C = {1}`) behavior of `faeFixedLen`: plaintext leakage and backdoor delivery. -/
example : (exec faeFixedLen.toProtocol (dummyAdversary 2 _ _) {1} faeCorruptSchedule 2 []).eval =
    PMF.pure true := by unfold faeCorruptSchedule; run_fae

private def honestAESchedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) :=
  fun _ _ => do
    let k? ← ProbOracleComp.query (.inr (.inr .getKey))
    let _ ← ProbOracleComp.query (.inl (0, .send [true, false]))
    let c? ← ProbOracleComp.query (.inr (.inr .deliverSend))
    match (c? : RoutedNetR AEOutput AENetR) with
    | Sum.inr (some c) =>
      let _ ← ProbOracleComp.query (.inr (.inr (.deliverRecv c)))
      let pGood ← ProbOracleComp.query (.inl (1, .poll))
      let _ ← ProbOracleComp.query (.inr (.inr (.deliverRecv [false, true, false])))
      let pBad ← ProbOracleComp.query (.inl (1, .poll))
      return decide (k? = Sum.inr none ∧ pGood = some (.received (some [true, false])) ∧
        pBad = some (.received none))
    | _ => return false

local macro "run_real_ae" : tactic => `(tactic| (
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, corruptRouter, routeNet, aeProtocol, RealAEState.partyStep,
    RealAEState.netStep, taggedCipher_keyGen, taggedCipher_encrypt, taggedCipher_decrypt,
    decryptChecked, Machine.closeProgram_bind, Machine.closeProgram_map, Machine.runFrom_bind,
    Machine.runFrom_query, StateT.run_map, map_pure, ProbOracleComp.sample_pure,
    ProbComp.eval_bind, ProbComp.eval_map]
  simp [StateT.run_map, StateT.run, stateT_map_apply, PMF.pure_bind, PMF.pure_map]))

/-- Real `aeProtocol taggedCipher` passes all honest checks. -/
example : (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) ∅ honestAESchedule 2 []).eval =
    PMF.pure true := by unfold honestAESchedule; run_real_ae

/-- Ideal `faeFixedLen` + `aeSim taggedCipher` passes all honest functional checks. -/
example :
    (exec faeFixedLen.toProtocol (compSim (aeSim taggedCipher) (dummyAdversary 2 _ _)) ∅
      honestAESchedule 2 []).eval = PMF.pure true := by
  simp only [exec, execMachine, compSim, dummyAdversary, Machine.run_comp, Machine.liftRight_comp,
    Machine.liftRight_id, Machine.link_comp, Machine.link_id]
  simp only [Machine.link, Machine.liftRight, honestAESchedule, aeSim, aeSimOf, taggedCipher_keyGen,
    taggedCipher_encrypt, Machine.runFrom_bind, Machine.runFrom_query, ProbOracleComp.sample_pure]
  simp [Machine.run, Machine.link, corruptRouter, IdealFunctionality.toProtocol, faeFixedLen, fae,
    AEState.input, AEState.backdoor, AEReady1.resolve, insertTableIfAbsent, StateT.run,
    StateT.lift, stateT_map_apply, taggedCipher_keyLenBound_two]

private def corrupt0Schedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) :=
  fun _ _ => do
    let k? ← ProbOracleComp.query (.inr (.inr .getKey))
    let _ ← ProbOracleComp.query (.inr (.inl (0, .send [true, false])))
    let c? ← ProbOracleComp.query (.inr (.inr .deliverSend))
    let _ ← ProbOracleComp.query (.inr (.inr (.deliverRecv [true, false, true])))
    let p1 ← ProbOracleComp.query (.inl (1, .poll))
    return decide (k? = Sum.inr (some [true, true]) ∧ c? = Sum.inr (some [true, true, false]) ∧
      p1 = some (.received (some [false, true])))

/-- Real and ideal worlds both evaluate to `PMF.pure true` for `C = {0}` and coincide via
`eval_exec_aeProtocol_of_nonempty`. -/
example :
    (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) {0} corrupt0Schedule 2 []).eval =
      PMF.pure true ∧
    (exec faeFixedLen.toProtocol (compSim (aeSim taggedCipher) (dummyAdversary 2 _ _)) {0}
      corrupt0Schedule 2 []).eval = PMF.pure true := by
  have hReal : (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) {0}
      corrupt0Schedule 2 []).eval = PMF.pure true := by unfold corrupt0Schedule; run_real_ae
  refine ⟨hReal, ?_⟩
  rw [← eval_exec_aeProtocol_of_nonempty taggedCipher (dummyAdversary 2 _ _)
    (by simp : ({0} : Finset (Fin 2)).Nonempty) corrupt0Schedule 2 []]; exact hReal

/-- Corrupted-receiver (`C = {1}`) exact distribution equality. -/
example (Z : Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ)
    (RoutedNetR AEOutput AENetR)) (κ : ℕ) (z : List Bool) :
    (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) {1} Z κ z).eval =
      (exec faeFixedLen.toProtocol (compSim (aeSim taggedCipher) (dummyAdversary 2 _ _)) {1}
        Z κ z).eval :=
  eval_exec_aeProtocol_of_nonempty taggedCipher _ (by simp) Z κ z

/-- Standalone endpoint strict-PPT certificates on `faeFixedLen` and `aeProtocol taggedCipher`. -/
example : faeFixedLen.IsPPT aePartyPort aeBackPort ∧
    (aeProtocol taggedCipher).IsPPT aePartyPort aeNetPort :=
  ⟨fae_isPPT (fun κ m => m.length == κ) (by polytime), aeProtocol_isPPT taggedCipher⟩

end CslibFrontierTests.Crypto.UCSymmetricAE
