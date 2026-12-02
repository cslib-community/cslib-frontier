/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE
import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.PPT.Link
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for Ideal Symmetric AE (`fae`) and UC Realization (`aeProtocol`)

Strict private `module` client exercising `faeFixedLen`, `aeProtocol`, `aeSim`, `ucToAEAdversary`,
strict-PPT and reply-bound certificates, dummy and non-dummy adversary admission, and the unified
`UC.Computational.EmulatesOn` headlines:
* honest (`C = ∅`) length-only leakage, replay tolerance, first-write-wins collision immutability,
  immediate-poll rejection of unknown ciphertexts, and late-registration freshness;
* corrupted-party (`C = {0}`, `C = {1}`, `C = {0, 1}`) key exposure, plaintext leakage, valid-length
  delivery, invalid-length `deliverRecv` filtering, and exact distribution equality via
  `eval_exec_aeProtocol_of_nonempty`;
* tight `1:1` honest-case reduction `advantage_uc_ae_eq_realIdealAE` witnessing unit advantage `1`
  on the non-hiding `taggedCipher`;
* strict-PPT and reply-bound certificates (`fae_isPPT`, `aeProtocol_isPPT`, `aeSim_isPPT`,
  `aeSim_isReplyBounded`, `compSim_aeSim_isPPT`), admission of both `dummyAdversary` and a concrete
  non-dummy strict-PPT adversary `keyProbeAdv` (with custom control port and `AdversaryCap`), and
  witness extraction from `emulatesOn_aeProtocol`,
  `emulatesOn_aeProtocol_of_authenticatedEncryption`, `emulatesOn_aeProtocol_of_indcca_encForge`,
  `emulatesOn_encryptThenMAC`, and `emulatesOn_prfEncryptThenMAC`.
-/

set_option linter.privateModule false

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
private theorem taggedCipher_ctLenLE (n : ℕ) : taggedCipher.CiphertextLengthLE n (n + 1) := by
  intro _ _ msg hmsg ct hct
  rw [taggedCipher_encrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct; simp [hmsg]
private theorem taggedCipher_keyLenBound_two : 2 ≤ keyLenBound taggedCipher 2 := by
  simpa using keyLenBound_ge taggedCipher 2 [true, true]
    (by simp [taggedCipher_keyGen, ProbComp.eval_pure])
private theorem stateT_map_apply {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : α → β) (x : StateT σ m α) (s : σ) :
    (f <$> x) s = Prod.map f id <$> x s := StateT.run_map f x s

local macro "run_fae" : tactic => `(tactic| (
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, corruptRouter, routeNet, IdealFunctionality.toProtocol,
    faeFixedLen, fae, AEState.input, AEState.backdoor, AEReady1.resolve,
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

private def faeCorruptSchedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (.inl (0, .send [true, false]))
    let r ← ProbOracleComp.query (.inr (.inr .readPendingSend))
    let _ ← ProbOracleComp.query (.inr (.inr (.deliverRecv [false] (some [false, true]))))
    let p ← ProbOracleComp.query (.inr (.inl (1, .poll)))
    return decide (r = Sum.inr (.pendingSend (some (.plaintext [true, false]))) ∧
      p = Sum.inl (some (.received (some [false, true]))))

/-- Corrupted (`C = {1}`) behavior of `faeFixedLen`: plaintext leakage and valid-length delivery. -/
example : (exec faeFixedLen.toProtocol (dummyAdversary 2 _ _) {1} faeCorruptSchedule 2 []).eval =
    PMF.pure true := by unfold faeCorruptSchedule; run_fae

private def faeCorruptInvalidLenSchedule :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (.inr (.inr (.deliverRecv [false] (some [true]))))
    let p ← ProbOracleComp.query (.inr (.inl (1, .poll)))
    return decide (p = Sum.inl (some (.received none)))

/-- Corrupted (`C = {1}`) `deliverRecv` filters out invalid-length payloads on `faeFixedLen`. -/
example :
    (exec faeFixedLen.toProtocol (dummyAdversary 2 _ _) {1}
      faeCorruptInvalidLenSchedule 2 []).eval = PMF.pure true := by
  unfold faeCorruptInvalidLenSchedule; run_fae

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

/-! ### Honest-case `1:1` reduction bridge and unit-advantage separation -/

private def distinguishEnv :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (.inl (0, .send [true, false]))
    let c? ← ProbOracleComp.query (.inr (.inr .deliverSend))
    return decide (c? = Sum.inr (some [true, true, false]))

/-- Distinguisher checking whether the emitted ciphertext equals `true :: [true, false]` achieves
advantage `1` on the non-hiding `taggedCipher`, matched identically by `ucToAEAdversary` via
`advantage_uc_ae_eq_realIdealAE`. -/
example :
    Game.advantage
      (ProbComp.eval (taggedCipher.aeRealGame
        (ucToAEAdversary (fun n => n + 1) (dummyAdversary 2 _ _) distinguishEnv
          (fun _ => pure [])) 2))
      (ProbComp.eval (taggedCipher.aeIdealGame
        (ucToAEAdversary (fun n => n + 1) (dummyAdversary 2 _ _) distinguishEnv
          (fun _ => pure [])) 2)) = 1 := by
  rw [← advantage_uc_ae_eq_realIdealAE taggedCipher (fun n => n + 1) taggedCipher_ctLenLE]
  have hReal : Computational.sampled
      (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) ∅ distinguishEnv)
      (fun _ => pure []) 2 = PMF.pure true := by
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
    unfold distinguishEnv; run_real_ae
  have hIdeal : Computational.sampled
      (exec faeFixedLen.toProtocol (compSim (aeSim taggedCipher) (dummyAdversary 2 _ _)) ∅
        distinguishEnv) (fun _ => pure []) 2 = PMF.pure false := by
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
    simp only [exec, execMachine, compSim, dummyAdversary, Machine.run_comp,
      Machine.liftRight_comp, Machine.liftRight_id, Machine.link_comp, Machine.link_id]
    simp only [Machine.link, Machine.liftRight, distinguishEnv, aeSim, aeSimOf,
      taggedCipher_keyGen, taggedCipher_encrypt, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.runFrom_pure, ProbOracleComp.sample_pure]
    simp [Machine.run, Machine.link, corruptRouter, IdealFunctionality.toProtocol, faeFixedLen, fae,
      AEState.input, AEState.backdoor, AEReady1.resolve, insertTableIfAbsent, StateT.run,
      StateT.lift, stateT_map_apply, taggedCipher_keyLenBound_two]
  rw [hReal, hIdeal]; simp [Game.advantage, Game.succProbability]

/-! ### Corrupted-party exact equality (`C = {0}` and `C = {1}`) -/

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

/-- Corrupted-receiver (`C = {1}`) and both-corrupted (`C = {0, 1}`) exact distribution equality
via `eval_exec_aeProtocol_of_nonempty`. -/
example (Z : Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ)
    (RoutedNetR AEOutput AENetR)) (κ : ℕ) (z : List Bool) :
    (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) {1} Z κ z).eval =
      (exec faeFixedLen.toProtocol (compSim (aeSim taggedCipher) (dummyAdversary 2 _ _)) {1}
        Z κ z).eval ∧
    (exec (aeProtocol taggedCipher) (dummyAdversary 2 _ _) {0, 1} Z κ z).eval =
      (exec faeFixedLen.toProtocol (compSim (aeSim taggedCipher) (dummyAdversary 2 _ _)) {0, 1}
        Z κ z).eval :=
  ⟨eval_exec_aeProtocol_of_nonempty taggedCipher (dummyAdversary 2 _ _)
      (by simp : ({1} : Finset (Fin 2)).Nonempty) Z κ z,
   eval_exec_aeProtocol_of_nonempty taggedCipher (dummyAdversary 2 _ _)
      (by simp : ({0, 1} : Finset (Fin 2)).Nonempty) Z κ z⟩

/-! ### Non-dummy strict-PPT adversary admission and `AdversaryCap` -/

private def unitNetControlPort : WordPort Unit AENetR where
  query := encUnit
  queryDecoder := Decoder.unit
  reply := encOption encBits
  replyDecoder := Decoder.option Decoder.bits

private def keyProbeAdv :
    ExecAdversary 2 AEInput AEOutput AENetQ AENetR Unit AENetR :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle := fun () () => do
      match ← ProbOracleComp.query (spec := netSpec _ _) (.inr .getKey) with
      | .inr r => pure (r, ())
      | .inl _ => pure (none, ())
  }

private def unitCodec : WordCodec Unit where
  enc := encUnit
  decode _ := ()
  decode_enc _ := rfl

private theorem keyProbeAdv_isPPT : keyProbeAdv.IsPPT aeRealNetPort unitNetControlPort := by
  let Call := PPTParam 2 × ((WordInterface.net unitNetControlPort).Channel × List Bool) × List Bool
  let encC : Call ↪ List Bool :=
    encHandlerCall (encPPTParam 2)
      (encFinite (WordInterface.net unitNetControlPort).Channel) encBits
  have hRb : ComputableInPolyTime (fun x : Call => x.1.replyBound) encC encUnary :=
    (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.replyBound)
      (encPPTParam 2) encUnary).comp (ComputableInPolyTime.fst _ _)
  have hDec :
      ComputableInPolyTime (fun z : Call × List Bool => aeRealNetPort.replyDecoder.decode z.2)
      (encProd encC encBits) (encSum aePartyPort.reply (encOption encBits)) :=
    (aeRealNetPort.replyDecoder.computableInPolyTime.comp
      (ComputableInPolyTime.snd encC encBits)).of_enc_eq fun _ => by
        simp [aeRealNetPort, WordPort.sum, aeNetPort]
  have hPost : ComputableInPolyTime (fun z : Call × List Bool =>
      match aeRealNetPort.replyDecoder.decode z.2 with
      | .inr r => (unitNetControlPort.reply r, encUnit ())
      | .inl _ => (unitNetControlPort.reply none, encUnit ()))
      (encProd encC encBits) (encProd encBits encBits) :=
    (ComputableInPolyTime.sumElimWithInput
      (left := fun _ (_ : Option AEOutput) => (unitNetControlPort.reply none, encUnit ()))
      (right := fun _ (r : Option (List Bool)) => (unitNetControlPort.reply r, encUnit ()))
      hDec (ComputableInPolyTime.const (unitNetControlPort.reply none, encUnit ()))
      ((ComputableInPolyTime.snd (encProd encC encBits) (encOption encBits)).encoding_comp.prod
        (ComputableInPolyTime.const (encUnit ())))).of_enc_eq fun z => by
          cases aeRealNetPort.replyDecoder.decode z.2 <;> rfl
  have hHandle : IsOraclePPTOn (Operation := (WordInterface.net aeRealNetPort).Channel)
      encC (encProd encBits encBits)
      (fun x => wordHandle keyProbeAdv (WordInterface.net aeRealNetPort)
        (WordInterface.net unitNetControlPort) (fun _ _ => unitCodec) x.1 x.2.1 x.2.2) :=
    ((IsOraclePPTOn.query_take () (ComputableInPolyTime.const (aeRealNetPort.query (.inr .getKey)))
      hRb).map_with (f := fun _ w => match aeRealNetPort.replyDecoder.decode w with
        | .inr r => (unitNetControlPort.reply r, encUnit ())
        | .inl _ => (unitNetControlPort.reply none, encUnit ())) hPost).congr
      fun ⟨p, ⟨⟨⟩, req⟩, st⟩ _ oracle s => by
        dsimp only [wordHandle, keyProbeAdv, unitCodec, WordInterface.net, StateT.run]
        simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, WordInterface.lowerQuery, map_bind, Functor.map_map,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          PMF.bind_map, Function.comp_def, Prod.map, id_eq]
        rw [PMF.map]; congr 1; funext ⟨w, s'⟩
        dsimp only [Function.comp_def, Prod.map, id_eq]
        cases aeRealNetPort.replyDecoder.decode (List.take p.replyBound w) <;>
          simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map,
            Prod.map, id_eq] <;> rfl
  refine ⟨{
    codec := fun _ _ => unitCodec
    init := (ComputableInPolyTime.const (encUnit ())).isPPTOn.congr fun _ => by
      simp [keyProbeAdv, unitCodec]; rfl
    handle := hHandle
    normalize := ComputableInPolyTime.const (encUnit ())
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun p ⟨⟨⟩, req⟩ () ⟨r, s'⟩ hres => by
      dsimp only [wordHandle] at hres
      obtain ⟨⟨_, ⟨⟩⟩, _, hEq⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      cases (Prod.mk.inj hEq).2; simp [unitCodec] }⟩

private theorem keyProbeAdv_isReplyBounded :
    Machine.IsReplyBounded keyProbeAdv
      (WordInterface.net aeRealNetPort) (WordInterface.net unitNetControlPort) := by
  obtain ⟨bTake, hbTake_poly, hbTake⟩ :=
    WordInterface.exists_polyBounded_reply_take (n := 2) (WordInterface.net aeRealNetPort)
  refine ⟨bTake, hbTake_poly, fun p () () x hx => ?_⟩
  dsimp only [keyProbeAdv, StateT.run] at hx
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery, WordInterface.net] at hx
  obtain ⟨r, hr, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
  obtain ⟨t, ht, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ht
  cases hr' : aeRealNetPort.replyDecoder.decode (List.take p.replyBound w) with
  | inl _ =>
    simp only [hr', ProbOracleComp.simulate_pure] at hx'
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
    simp [WordInterface.net, unitNetControlPort]
  | inr o =>
    simp only [hr', ProbOracleComp.simulate_pure] at hx'
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
    have h1 := hbTake p (.inr .getKey) w
    dsimp only [WordInterface.net] at h1; rw [hr'] at h1
    simp only [WordInterface.net, aeRealNetPort, WordPort.sum, aeNetPort, unitNetControlPort,
      encSum_inr, List.length_cons] at h1 ⊢; omega

private theorem keyProbeAdv_cap (C : Finset (Fin 2))
    (Z : Environment 2 AEInput AEOutput Unit AENetR) :
    Computational.AdversaryCap aePartyPort aeRealNetPort unitNetControlPort keyProbeAdv C Z :=
  Computational.ReplyCap.of_global Z C keyProbeAdv_isReplyBounded.liftRight

private theorem dummyAdv_cap (C : Finset (Fin 2))
    (Z : Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ)
      (RoutedNetR AEOutput AENetR)) :
    Computational.AdversaryCap aePartyPort aeRealNetPort aeRealNetPort
      (dummyAdversary 2 _ _) C Z :=
  Computational.ReplyCap.of_global Z C
    (Machine.isReplyBounded_id (WordInterface.net aeRealNetPort)).liftRight

/-! ### Strict-PPT certificates and unified `UC.Computational.EmulatesOn` headlines -/

/-- Endpoint and simulator strict-PPT and reply-bound certificates on `taggedCipher` for both
`dummyAdversary` and the non-dummy `keyProbeAdv`. -/
example :
    faeFixedLen.IsPPT aePartyPort aeBackPort ∧
    (aeProtocol taggedCipher).IsPPT aePartyPort aeNetPort ∧
    (aeSim taggedCipher).IsPPT aeIdealNetPort aeRealNetPort ∧
    Machine.IsReplyBounded (aeSim taggedCipher)
      (WordInterface.net aeIdealNetPort) (WordInterface.net aeRealNetPort) ∧
    (compSim (aeSim taggedCipher) (dummyAdversary 2 _ _)).IsPPT aeIdealNetPort aeRealNetPort ∧
    (compSim (aeSim taggedCipher) keyProbeAdv).IsPPT aeIdealNetPort unitNetControlPort :=
  ⟨fae_isPPT (fun κ m => m.length == κ) (by polytime), aeProtocol_isPPT taggedCipher,
    aeSim_isPPT taggedCipher, aeSim_isReplyBounded taggedCipher,
    compSim_aeSim_isPPT taggedCipher aeRealNetPort (dummyAdversary 2 _ _)
      (Adversary.isPPT_dummyAdversary 2 aeRealNetPort),
    compSim_aeSim_isPPT taggedCipher unitNetControlPort keyProbeAdv keyProbeAdv_isPPT⟩

/-- Unified `emulatesOn_aeProtocol` witness extraction and tester admission (`AdversaryCap`) for
the non-dummy strict-PPT adversary `keyProbeAdv` on custom control port `unitNetControlPort`. -/
example (E : SymmetricCipher) (hAE : E.RealIdealAE)
    (C : Finset (Fin 2)) (Z : Environment 2 AEInput AEOutput Unit AENetR)
    (hZ : Z.IsPPT aePartyPort unitNetControlPort) :
    ∃ S, Computational.Close (exec (aeProtocol E) keyProbeAdv C Z)
      (exec faeFixedLen.toProtocol S C Z) := by
  obtain ⟨S, hW⟩ := emulatesOn_aeProtocol E unitNetControlPort hAE keyProbeAdv
    ⟨keyProbeAdv_isPPT, trivial⟩
  exact ⟨S, hW.close C Z ⟨hZ, keyProbeAdv_cap C Z⟩⟩

/-- Independent instantiation of `emulatesOn_aeProtocol_of_authenticatedEncryption` under
`E.AuthenticatedEncryption` alone. -/
example (E : SymmetricCipher) (hAE : E.AuthenticatedEncryption)
    (C : Finset (Fin 2)) (Z : Environment 2 AEInput AEOutput Unit AENetR)
    (hZ : Z.IsPPT aePartyPort unitNetControlPort) :
    ∃ S, Computational.Close (exec (aeProtocol E) keyProbeAdv C Z)
      (exec faeFixedLen.toProtocol S C Z) := by
  obtain ⟨S, hW⟩ := emulatesOn_aeProtocol_of_authenticatedEncryption E unitNetControlPort hAE
    keyProbeAdv ⟨keyProbeAdv_isPPT, trivial⟩
  exact ⟨S, hW.close C Z ⟨hZ, keyProbeAdv_cap C Z⟩⟩

/-- Independent instantiation of `emulatesOn_aeProtocol_of_indcca_encForge` under `INDCCA ∧
EncForge` alone. -/
example (E : SymmetricCipher) (hcca : E.INDCCA) (hef : E.EncForge)
    (C : Finset (Fin 2))
    (Z : Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR))
    (hZ : Z.IsPPT aePartyPort aeRealNetPort) :
    ∃ S, Computational.Close (exec (aeProtocol E) (dummyAdversary 2 _ _) C Z)
      (exec faeFixedLen.toProtocol S C Z) := by
  obtain ⟨S, hW⟩ := emulatesOn_aeProtocol_of_indcca_encForge E aeRealNetPort hcca hef
    (dummyAdversary 2 _ _) ⟨Adversary.isPPT_dummyAdversary 2 aeRealNetPort, trivial⟩
  exact ⟨S, hW.close C Z ⟨hZ, dummyAdv_cap C Z⟩⟩

/-- Concrete `emulatesOn_encryptThenMAC` instantiation yielding `Computational.Close`. -/
example (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (hcpa : E.INDCPA) (hmac : M.SUFCMA)
    (C : Finset (Fin 2))
    (Z : Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR))
    (hZ : Z.IsPPT aePartyPort aeRealNetPort) :
    ∃ S, Computational.Close
      (exec (aeProtocol (encryptThenMAC E M hctLen)) (dummyAdversary 2 _ _) C Z)
      (exec faeFixedLen.toProtocol S C Z) := by
  obtain ⟨S, hW⟩ := emulatesOn_encryptThenMAC E M hctLen aeRealNetPort hcpa hmac
    (dummyAdversary 2 _ _) ⟨Adversary.isPPT_dummyAdversary 2 aeRealNetPort, trivial⟩
  exact ⟨S, hW.close C Z ⟨hZ, dummyAdv_cap C Z⟩⟩

/-- Concrete `emulatesOn_prfEncryptThenMAC` instantiation from a PRF alone yielding
`Computational.Close`. -/
example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family)
    (C : Finset (Fin 2))
    (Z : Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AENetQ) (RoutedNetR AEOutput AENetR))
    (hZ : Z.IsPPT aePartyPort aeRealNetPort) :
    ∃ S, Computational.Close
      (exec (aeProtocol (prfEncryptThenMAC family hprf.polyTime hprf.length_eq))
        (dummyAdversary 2 _ _) C Z)
      (exec faeFixedLen.toProtocol S C Z) := by
  obtain ⟨S, hW⟩ := emulatesOn_prfEncryptThenMAC hprf aeRealNetPort
    (dummyAdversary 2 _ _) ⟨Adversary.isPPT_dummyAdversary 2 aeRealNetPort, trivial⟩
  exact ⟨S, hW.close C Z ⟨hZ, dummyAdv_cap C Z⟩⟩

end CslibFrontierTests.Crypto.UCSymmetricAE
