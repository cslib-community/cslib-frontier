/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Certificates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Functionality.PKEConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Tests for Ideal UC PKE, Canonical Protocol, Simulator, and PPT Certificates

This test suite exercises concrete behavior and non-vacuous instantiations across:

1. **Word ports and malformed-word decoding**: total decoding of malformed bit words by
   `pkeInputPort`, `pkePartyPort`, `pkeNetPort`, `pkeBackPort`, `pkeRealNetPort`, and
   `pkeIdealNetPort`, the round trip of both `pkeNetPort` queries, and the separation of
   `PKEOutput.plaintext none` from `PKEOutput.plaintext (some [])` at the word level.
2. **Ideal functionality disclosures and collision rule**: concrete evaluation of
   `insertTableIfAbsent` plus full `fpkeWord` executions verifying wrong-key vs. registered-key
   `readPending1` leakage (and non-recording of wrong-key ciphertexts) and first-write-wins
   ciphertext collision behavior (ignoring arbitrary `deliverDecrypt` answers on recorded keys).
3. **Concrete randomized toy `WordPKEScheme` (`toyPKE`)**: draws a uniform 1-bit key and a uniform
   1-bit encryption nonce, uses standard length-leakage `dummy`, and satisfies `toyPKE.IsPPT` (it
   is a toy scheme whose ciphertext exposes the plaintext as a suffix, not an IND-CCA witness).
4. **Multi-step real and ideal executions**: an explicit environment drives `keyGen → deliver0 →
   poll → encrypt → deliver1 → poll → decrypt → deliver0 → poll` and evaluates to `PMF.pure true`
   in both the real `pkeProtocol toyPKE` execution and the ideal `fpke` + `pkeSim toyPKE`
   execution; a second environment checks unrecorded-ciphertext decryption (`plaintext none`), and
   a corrupted-decryptor (`C = {0}`) environment drives party `0` through the adversary-routed
   party port `Sum.inl (0, ...)`, verifying both real and ideal (via `eval_exec_pkeProtocol_of_mem`)
   keygen/encrypt/decrypt round-trips evaluate to `PMF.pure true`.
5. **Non-vacuous PPT and `Computational.Witness` instantiations**: instantiates `pkeSim_isPPT`,
   `compSim_pkeSim_isPPT` on `dummyAdversary`, the call budgets of `fpke` and `pkeSim toyPKE`, and
   `Computational.Witness` for corrupted decryptor sets `(0 : Fin 2) ∈ C` via
   `Computational.Close.of_eval_eq`.
6. **Sealed-key corruption boundary witnesses (`C = {0}` and `C = {0, 1}`)**: proves that under
   `pkeProtocol`'s sealed-key model, changing the secret key (`[false]` vs. `[true]`) or key-gen
   coin distribution (`uniform Bool` vs. deterministic) while keeping `pk`, `encrypt`, and
   black-box `decrypt` identical induces the exact same real execution distribution for every
   adversary `A` and environment `Z`, even when decryptor `0` (or both parties `{0, 1}`) is
   statically corrupted.
7. **Concrete `fpkeChallenge` hiding and `fpke` decryption correctness (`PKEConcrete`)**:
   non-vacuous execution and `Game.IndistinguishableWithin` / `Game.SuccWithin` instantiations
   for `fpkeChallenge` (`C = {1}`), `execMachine_fpke_mem_support_table_lookup` (`C = {1}`), and
   `fpke_decCorrect_succWithin` (`C = ∅`), paired with `private` sharpness witnesses for corrupt
   decryptor `0 ∈ C`, unmasked `readPending1` leakage (`fpkeLeakyChallenge`), and unchecked
   decryption delivery (`fpkeUncheckedDecrypt`).
-/

public section

namespace CslibFrontierTests.Crypto.UCPKE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Malformed-word decoding and word-level separation -/

example : pkeInputPort.reply (.plaintext none) ≠ pkeInputPort.reply (.plaintext (some [])) := by
  intro h
  have h' := congrArg pkeInputPort.replyDecoder.decode h
  rw [pkeInputPort.replyDecoder.decode_enc, pkeInputPort.replyDecoder.decode_enc] at h'
  cases h'

example :
    pkeInputPort.queryDecoder.decode [] = .keyGen ∧
    pkeInputPort.queryDecoder.decode [true] = .encrypt [] [] ∧
    pkeInputPort.replyDecoder.decode [] = .publicKey [] := by
  decide

example : pkePartyPort.queryDecoder.decode [] = (0, .keyGen) := by
  decide

example :
    pkeNetPort.queryDecoder.decode (pkeNetPort.query .deliver0) = .deliver0 ∧
    pkeNetPort.queryDecoder.decode (pkeNetPort.query .deliver1) = .deliver1 ∧
    pkeNetPort.queryDecoder.decode [] = .deliver0 ∧
    pkeNetPort.replyDecoder.decode [true, false] = () := by
  decide

example :
    pkeBackPort.queryDecoder.decode [] = .readPending0 ∧
    pkeBackPort.replyDecoder.decode [] = .pending0 none := by
  decide

example :
    pkeRealNetPort.queryDecoder.decode [] = .inl (0, .keyGen) ∧
    pkeIdealNetPort.queryDecoder.decode [] = .inl (0, .keyGen) := by
  decide

/-! ### 2. Ideal `fpkeWord` leakage and first-write-wins collision tests -/

example :
    let t₁ := insertTableIfAbsent [] [true] [false]
    let t₂ := insertTableIfAbsent t₁ [true] [true, true]
    let t₃ := insertTableIfAbsent t₂ [false] [true]
    t₂.lookup [true] = some [false] ∧
    t₃.lookup [true] = some [false] ∧
    t₃.lookup [false] = some [true] := by
  decide

private def fpkeLeakageEnv :
    Environment 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverKeyGen [true]))
    let _ ← queryParty 1 (.encrypt [false] [true, true])
    let leakWrong ← queryAdv (.inr .readPending1)
    let _ ← queryAdv (.inr (.deliverEncrypt [false, false]))
    let _ ← queryParty 0 (.decrypt [false, false])
    let pendWrong ← queryAdv (.inr .readPending0)
    let _ ← queryAdv (.inr (.deliverDecrypt none))
    let _ ← queryParty 1 (.encrypt [true] [true, true])
    let leakReg ← queryAdv (.inr .readPending1)
    let _ ← queryAdv (.inr (.deliverEncrypt [true, false]))
    let _ ← queryParty 0 (.decrypt [true, false])
    let pendReg ← queryAdv (.inr .readPending0)
    pure (decide (
      leakWrong = .inr (.pending1 (some ([false], [true, true]))) ∧
      pendWrong = .inr (.pending0 (some (.decrypt [false, false]))) ∧
      leakReg = .inr (.pending1 (some ([true], [false, false]))) ∧
      pendReg = .inr (.pending0 (some .decryptRecorded))))

/-- Through the full `fpkeWord` functionality, a wrong-key encryption exposes the full plaintext on
`readPending1` and is not recorded in `table`, whereas a matching registered-key encryption exposes
only the length-preserving dummy `[false, false]` and hides recorded decryption behind
`decryptRecorded`. -/
example (κ : ℕ) (z : List Bool) :
    (exec fpkeWord.toProtocol (dummyAdversary 2 _ _) ∅ fpkeLeakageEnv κ z).eval =
      PMF.pure true := by
  have hprog :
      exec fpkeWord.toProtocol (dummyAdversary 2 _ _) ∅ fpkeLeakageEnv κ z = pure true := by
    rw [exec_dummyAdversary]
    simp only [Machine.run, Machine.link, fpkeLeakageEnv, queryParty, queryAdv,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
      Machine.closeProgram_bind, Machine.closeProgram_sample,
      Machine.closeProgram_pure, map_bind, map_pure]
    rfl
  rw [hprog, ProbComp.eval_pure]

private def fpkeCollisionEnv :
    Environment 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverKeyGen [true]))
    let _ ← queryParty 1 (.encrypt [true] [false])
    let _ ← queryAdv (.inr (.deliverEncrypt [true]))
    let _ ← queryParty 1 (.encrypt [true] [true])
    let _ ← queryAdv (.inr (.deliverEncrypt [true]))
    let _ ← queryParty 0 (.decrypt [true])
    let seen0 ← queryAdv (.inr .readPending0)
    let _ ← queryAdv (.inr (.deliverDecrypt (some [true, true])))
    let decOut ← queryParty 0 .poll
    pure (decide (
      seen0 = .inr (.pending0 (some .decryptRecorded)) ∧
      decOut = some (.plaintext (some [false]))))

/-- Through the full `fpkeWord` functionality, delivering the same ciphertext `[true]` for two
distinct honest-key messages `[false]` and `[true]` retains the first plaintext `[false]`
(first-write-wins), hides the decryption behind `decryptRecorded`, and ignores the backdoor's
supplied decryption answer. -/
example (κ : ℕ) (z : List Bool) :
    (exec fpkeWord.toProtocol (dummyAdversary 2 _ _) ∅ fpkeCollisionEnv κ z).eval =
      PMF.pure true := by
  have hprog :
      exec fpkeWord.toProtocol (dummyAdversary 2 _ _) ∅ fpkeCollisionEnv κ z = pure true := by
    rw [exec_dummyAdversary]
    simp only [Machine.run, Machine.link, fpkeCollisionEnv, queryParty, queryAdv,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
      Machine.closeProgram_bind, Machine.closeProgram_sample,
      Machine.closeProgram_pure, map_bind, map_pure]
    rfl
  rw [hprog, ProbComp.eval_pure]

/-! ### 3. Concrete randomized toy `WordPKEScheme` -/

/-- Toy randomized bit-string PKE scheme: key generation draws a uniform 1-bit key pair, encryption
prepends a uniform 1-bit nonce to the plaintext, and decryption drops the nonce (rejecting the empty
ciphertext with `none`). Uses the standard length-leakage dummy. -/
noncomputable def toyPKE : WordPKEScheme where
  keyGen _ := (fun b => ([b], [b])) <$> ProbComp.uniform Bool
  encrypt _ _ m := (fun r => [r] ++ m) <$> ProbComp.uniform Bool
  decrypt _ _ c := if c.isEmpty then none else some (c.drop 1)
  validMsg _ _ := true
  dummy _ m := List.replicate m.length false

/-- The three algorithms of `toyPKE` run in uniform strict polynomial time. -/
theorem toyPKE_isPPT : toyPKE.IsPPT where
  keyGen := by
    have hMap : ComputableInPolyTime (fun b : Bool => ([b], [b])) encBool
        (encProd encBits encBits) :=
      ComputableInPolyTime.of_finite (fun b : Bool => ([b], [b]))
    exact (isPPTOn_uniform_bool encUnary).map hMap
  encrypt := by
    let EIn := encKeyedInput encBits
    have hBase : IsPPTOn EIn encBool (fun _ => ProbComp.uniform Bool) := isPPTOn_uniform_bool EIn
    have hMsg : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) EIn encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd encUnary (encProd encBits encBits))
    have hHead : ComputableInPolyTime (fun p : (ℕ × List Bool × List Bool) × Bool => [p.2])
        (encProd EIn encBool) encBits :=
      (ComputableInPolyTime.of_finite (fun b : Bool => [b]) (encIn := encBool)
        (encOut := encBits)).comp (ComputableInPolyTime.snd EIn encBool)
    have hStep : ComputableInPolyTime
        (fun p : (ℕ × List Bool × List Bool) × Bool => [p.2] ++ p.1.2.2)
        (encProd EIn encBool) encBits :=
      ComputableInPolyTime.bitsAppend hHead (hMsg.comp (ComputableInPolyTime.fst EIn encBool))
    exact (IsPPTOn.map_with (f := fun p r => [r] ++ p.2.2) hBase hStep).congr fun p => by
      simp only [toyPKE, ProbComp.eval_map]
  decrypt := by
    let EIn := encKeyedInput encBits
    have hC : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) EIn encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd encUnary (encProd encBits encBits))
    have hEmpty : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2.isEmpty)
        EIn encBool := by
      have hLen : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2.length)
          EIn encUnary := ComputableInPolyTime.length_bits.comp hC
      have hZero : ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encUnary encBool := by
        fun_prop
      have hEq : (fun p : ℕ × List Bool × List Bool => decide (p.2.2.length = 0)) =
          (fun p => p.2.2.isEmpty) := funext fun p => by cases p.2.2 <;> rfl
      exact hEq ▸ hZero.comp hLen
    have hDrop : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2.drop 1)
        EIn encBits :=
      ComputableInPolyTime.bitsDropWithInput hC (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.ite hEmpty
      (ComputableInPolyTime.const (encIn := EIn) (encOut := encSilentOption encBits) none)
      ((ComputableInPolyTime.optionSome encBits).comp hDrop)

/-! ### 4. Concrete multi-step real and ideal executions -/

/-- Concrete environment driving a full honest keyGen -> encrypt -> decrypt round-trip for `m` and
checking that the decrypted plaintext matches `some m`. -/
private def roundTripEnv (m : List Bool) :
    Environment 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr .deliver0)
    let pkOut ← queryParty 0 .poll
    let pk := match pkOut with | some (.publicKey pk) => pk | _ => []
    let _ ← queryParty 1 (.encrypt pk m)
    let _ ← queryAdv (.inr .deliver1)
    let ctOut ← queryParty 1 .poll
    let c := match ctOut with | some (.ciphertext c) => c | _ => []
    let _ ← queryParty 0 (.decrypt c)
    let _ ← queryAdv (.inr .deliver0)
    let decOut ← queryParty 0 .poll
    pure (decide (decOut = some (.plaintext (some m))))

/-- Concrete environment submitting an invalid empty ciphertext to party `0` after key generation
and verifying that decryption returns `plaintext none` (distinct from `plaintext (some [])`). -/
private def emptyCiphertextEnv :
    Environment 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr .deliver0)
    let _ ← queryParty 0 (.decrypt [])
    let _ ← queryAdv (.inr .deliver0)
    let decOut ← queryParty 0 .poll
    pure (decide (decOut = some (.plaintext none)))

/-- Concrete environment under `C = {0}` driving corrupted party `0` through the adversary-routed
party port `Sum.inl (0, ...)` and honest party `1` directly, checking both the delivered public key
and decrypted plaintext. -/
private def corruptOwnerRoundTripEnv (m : List Bool) :
    Environment 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit) :=
  fun _ _ => do
    let _ ← queryAdv (.inl (0, .keyGen))
    let _ ← queryAdv (.inr .deliver0)
    let pkOut ← queryAdv (.inl (0, .poll))
    let pk := match pkOut with | .inl (some (.publicKey pk)) => pk | _ => []
    let _ ← queryParty 1 (.encrypt pk m)
    let _ ← queryAdv (.inr .deliver1)
    let ctOut ← queryParty 1 .poll
    let c := match ctOut with | some (.ciphertext c) => c | _ => []
    let _ ← queryAdv (.inl (0, .decrypt c))
    let _ ← queryAdv (.inr .deliver0)
    let decOut ← queryAdv (.inl (0, .poll))
    pure (decide (
      pkOut = .inl (some (.publicKey pk)) ∧
      decOut = .inl (some (.plaintext (some m)))))

private def toyRealState (C : Finset (Fin 2)) (κ : ℕ) (s : RealPKEState) :
    (corruptRouter C (pkeProtocol toyPKE κ C)).State := s

private def toyRealPartyReply (i : Fin 2) (x : PKEInput) (o : Option PKEOutput) :
    protocolSpec 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)
      (.inl (i, x)) := o

private def toyRealNetReply (q : RoutedNetQ 2 PKEInput PKENetQ) (r : RoutedNetR PKEOutput Unit) :
    protocolSpec 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)
      (.inr q) := r

private theorem handle_toyReal_keyGen (κ : ℕ) :
    ((corruptRouter (∅ : Finset (Fin 2)) (pkeProtocol toyPKE κ ∅)).handle (.inl (0, .keyGen))).run
      (toyRealState ∅ κ ⟨none, none, none, none, none⟩) =
      (fun b : Bool =>
        (toyRealPartyReply 0 .keyGen none,
          toyRealState ∅ κ ⟨none, some (.keyGen ([b], [b])), none, none, none⟩)) <$>
        ProbOracleComp.sample (ProbComp.uniform Bool) := by
  change (ProbOracleComp.sample (toyPKE.keyGen κ) >>= fun keys =>
    pure (toyRealPartyReply 0 .keyGen none,
      toyRealState ∅ κ ⟨none, some (.keyGen keys), none, none, none⟩)) = _
  simp only [toyPKE, ProbOracleComp.sample_map, bind_pure_comp]
  rfl

private theorem handle_toyReal_corrupt0_keyGen (κ : ℕ) :
    ((corruptRouter ({0} : Finset (Fin 2)) (pkeProtocol toyPKE κ {0})).handle
      (.inr (.inl (0, .keyGen)))).run
      (toyRealState {0} κ ⟨none, none, none, none, none⟩) =
      (fun b : Bool =>
        (toyRealNetReply (.inl (0, .keyGen)) (.inl none),
          toyRealState {0} κ ⟨none, some (.keyGen ([b], [b])), none, none, none⟩)) <$>
        ProbOracleComp.sample (ProbComp.uniform Bool) := by
  rw [corruptRouter_handle_inr_inl_of_mem _ _ (by simp)]
  change (fun p : Option PKEOutput × RealPKEState =>
    (toyRealNetReply (.inl (0, .keyGen)) (.inl p.1), p.2)) <$>
      (ProbOracleComp.sample (toyPKE.keyGen κ) >>= fun keys =>
        pure (none, (⟨none, some (.keyGen keys), none, none, none⟩ : RealPKEState))) = _
  simp only [toyPKE, ProbOracleComp.sample_map, bind_pure_comp]
  rfl

private theorem handle_toyReal_encrypt (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C)
    (κ : ℕ) (b : Bool) (m : List Bool) :
    ((corruptRouter C (pkeProtocol toyPKE κ C)).handle
      (.inl (1, .encrypt [b] m))).run
      (toyRealState C κ ⟨some ([b], [b]), none, some .keyReady, none, none⟩) =
      (fun r : Bool =>
        (toyRealPartyReply 1 (.encrypt [b] m) none,
          toyRealState C κ ⟨some ([b], [b]), none, some .keyReady, some (r :: m), none⟩)) <$>
        ProbOracleComp.sample (ProbComp.uniform Bool) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ h1]
  change (ProbOracleComp.sample (toyPKE.encrypt κ [b] m) >>= fun c =>
    pure (toyRealPartyReply 1 (.encrypt [b] m) none,
      toyRealState C κ ⟨some ([b], [b]), none, some .keyReady, some c, none⟩)) = _
  simp only [toyPKE, ProbOracleComp.sample_map, bind_pure_comp]
  rfl

private def toyIdealState (κ : ℕ) (sS : Option (List Bool × List Bool)) (sF : PKEState) :
    (execMachine (fpke toyPKE.validMsg toyPKE.dummy).toProtocol (pkeSim toyPKE) κ ∅).State :=
  (sS, sF)

private def toyIdealReply (q : RoutedNetQ 2 PKEInput PKENetQ) (r : RoutedNetR PKEOutput Unit) :
    execSpec 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)
      (.inr q) := r

private theorem handle_toyIdeal_deliver0_keyGen (κ : ℕ) :
    ((execMachine (fpke toyPKE.validMsg toyPKE.dummy).toProtocol (pkeSim toyPKE) κ ∅).handle
      (.inr (.inr .deliver0))).run
      (toyIdealState κ none
        { secParam := κ, decryptorCorrupt := false, pending0 := some .keyGen }) =
      (fun b : Bool =>
        (toyIdealReply (.inr .deliver0) (.inr ()),
          toyIdealState κ (some ([b], [b]))
            { secParam := κ, decryptorCorrupt := false, pk := some [b],
              ready0 := some (.publicKey [b]) })) <$>
        ProbOracleComp.sample (ProbComp.uniform Bool) := by
  change Equiv.prodAssoc _ _ _ <$>
    (corruptRouter (∅ : Finset (Fin 2))
      ((fpke toyPKE.validMsg toyPKE.dummy).toProtocol κ ∅)).runFrom
      (liftNet (((pkeSim toyPKE κ ∅).handle (.inr .deliver0)).run none))
      { secParam := κ, decryptorCorrupt := false, pending0 := some .keyGen } = _
  dsimp only [pkeSim, StateT.run, liftNet]
  erw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.runFrom_bind,
    Machine.runFrom_query]
  change Equiv.prodAssoc _ _ _ <$>
    (pure (f := ProbOracleComp OracleSpec.empty) (Sum.inr (PKEBackR.pending0 (some .keyGen)),
      ({ secParam := κ, decryptorCorrupt := false, pending0 := some .keyGen } : PKEState))
        >>= _) = _
  erw [pure_bind, Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
    Machine.runFrom_bind, Machine.runFrom_sample]
  rw [← bind_pure_comp (f := fun b : Bool => _)]
  simp only [toyPKE, ProbOracleComp.sample_map, map_bind, bind_map_left]
  refine bind_congr fun b => ?_
  erw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.runFrom_bind,
    Machine.runFrom_query]
  rfl

private theorem handle_toyIdeal_deliver1_encrypt (κ : ℕ) (b : Bool) (m : List Bool) :
    ((execMachine (fpke toyPKE.validMsg toyPKE.dummy).toProtocol (pkeSim toyPKE) κ ∅).handle
      (.inr (.inr .deliver1))).run
      (toyIdealState κ (some ([b], [b]))
        { secParam := κ, decryptorCorrupt := false, pk := some [b],
          ready0 := some (.publicKey [b]), pending1 := some ([b], m) }) =
      (fun r : Bool =>
        (toyIdealReply (.inr .deliver1) (.inr ()),
          toyIdealState κ (some ([b], [b]))
            { secParam := κ, decryptorCorrupt := false, pk := some [b],
              ready0 := some (.publicKey [b]),
              ready1 := some (.ciphertext (r :: List.replicate m.length false)),
              table := [(r :: List.replicate m.length false, m)] })) <$>
        ProbOracleComp.sample (ProbComp.uniform Bool) := by
  cases b <;>
  · change Equiv.prodAssoc _ _ _ <$>
      (corruptRouter (∅ : Finset (Fin 2))
        ((fpke toyPKE.validMsg toyPKE.dummy).toProtocol κ ∅)).runFrom
        (liftNet (((pkeSim toyPKE κ ∅).handle (.inr .deliver1)).run (some ([_], [_]))))
        { secParam := κ, decryptorCorrupt := false, pk := some [_],
          ready0 := some (.publicKey [_]), pending1 := some ([_], m) } = _
    dsimp only [pkeSim, StateT.run, liftNet]
    erw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.runFrom_bind,
      Machine.runFrom_query]
    change Equiv.prodAssoc _ _ _ <$>
      (pure (f := ProbOracleComp OracleSpec.empty)
        (Sum.inr (PKEBackR.pending1 (some ([_], List.replicate m.length false))),
        ({ secParam := κ, decryptorCorrupt := false, pk := some [_],
           ready0 := some (.publicKey [_]), pending1 := some ([_], m) } : PKEState)) >>= _) = _
    erw [pure_bind, Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
      Machine.runFrom_bind, Machine.runFrom_sample]
    rw [← bind_pure_comp (f := fun r : Bool => _)]
    simp only [toyPKE, ProbOracleComp.sample_map, map_bind, bind_map_left]
    refine bind_congr fun r => ?_
    erw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.runFrom_bind,
      Machine.runFrom_query]
    rfl

private theorem handle_toyIdeal_deliver0_decryptRecorded (κ : ℕ) (b : Bool) (c m : List Bool) :
    ((execMachine (fpke toyPKE.validMsg toyPKE.dummy).toProtocol (pkeSim toyPKE) κ ∅).handle
      (.inr (.inr .deliver0))).run
      (toyIdealState κ (some ([b], [b]))
        { secParam := κ, decryptorCorrupt := false, pk := some [b],
          pending0 := some (.decrypt c), ready0 := some (.publicKey [b]),
          ready1 := some (.ciphertext c), table := [(c, m)] }) =
      pure (toyIdealReply (.inr .deliver0) (.inr ()),
        toyIdealState κ (some ([b], [b]))
          { secParam := κ, decryptorCorrupt := false, pk := some [b],
            pending0 := none, ready0 := some (.decryptTable c),
            ready1 := some (.ciphertext c), table := [(c, m)] }) := by
  change Equiv.prodAssoc _ _ _ <$>
    (corruptRouter (∅ : Finset (Fin 2))
      ((fpke toyPKE.validMsg toyPKE.dummy).toProtocol κ ∅)).runFrom
      (liftNet (((pkeSim toyPKE κ ∅).handle (.inr .deliver0)).run (some ([b], [b]))))
      { secParam := κ, decryptorCorrupt := false, pk := some [b],
        pending0 := some (.decrypt c), ready0 := some (.publicKey [b]),
        ready1 := some (.ciphertext c), table := [(c, m)] } = _
  dsimp only [pkeSim, StateT.run, liftNet]
  erw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.runFrom_bind,
    Machine.runFrom_query]
  let s0 : PKEState :=
    { secParam := κ, decryptorCorrupt := false, pk := some [b],
      pending0 := some (.decrypt c), ready0 := some (.publicKey [b]),
      ready1 := some (.ciphertext c), table := [(c, m)] }
  have hlu : ([(c, m)].lookup c) = some m := by simp [List.lookup]
  have hstep1 : (((corruptRouter (∅ : Finset (Fin 2))
      ((fpke toyPKE.validMsg toyPKE.dummy).toProtocol κ ∅)).handle
      (.inr (.inr .readPending0))).run s0) =
      pure (Sum.inr (PKEBackR.pending0 (some .decryptRecorded)), s0) := by
    change (ProbOracleComp.sample (if (!false && ([(c, m)].lookup c).isSome) = true then
        pure (PKEBackR.pending0 (some .decryptRecorded), s0)
      else pure (PKEBackR.pending0 (some (.decrypt c)), s0)) >>=
      fun p => pure (Sum.inr p.1, p.2)) = _
    simp only [hlu, Option.isSome_some, Bool.not_false, Bool.and_self, ↓reduceIte,
      ProbOracleComp.sample_pure, pure_bind]
  have hstep2 : (((corruptRouter (∅ : Finset (Fin 2))
      ((fpke toyPKE.validMsg toyPKE.dummy).toProtocol κ ∅)).handle
      (.inr (.inr (.deliverDecrypt none)))).run s0) =
      pure (Sum.inr PKEBackR.ack,
        { s0 with pending0 := none, ready0 := some (.decryptTable c) }) := by
    let r0 := if (!false && ([(c, m)].lookup c).isSome) = true
      then PKEReady0.decryptTable c else PKEReady0.plaintext none
    change (fun p : PKEBackR × PKEState => (Sum.inr p.1, p.2)) <$>
      ProbOracleComp.sample (pure (PKEBackR.ack, { s0 with pending0 := none, ready0 := some r0 })) =
      _
    simp only [r0, hlu, Option.isSome_some, Bool.not_false, Bool.and_self, ↓reduceIte,
      ProbOracleComp.sample_pure, map_pure]
    rfl
  erw [hstep1, pure_bind, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    Machine.runFrom_bind, Machine.runFrom_query, hstep2, pure_bind,
    Machine.liftRightProgram_pure, Machine.runFrom_pure, map_pure]
  rfl

/-- Honest real-world round-trip of `pkeProtocol toyPKE` outputs `true` with probability `1`. -/
example (m : List Bool) (κ : ℕ) (z : List Bool) :
    (exec (pkeProtocol toyPKE) (dummyAdversary 2 _ _) ∅ (roundTripEnv m) κ z).eval =
      PMF.pure true := by
  have hprog : exec (pkeProtocol toyPKE) (dummyAdversary 2 _ _) ∅ (roundTripEnv m) κ z =
      (ProbComp.uniform Bool >>= fun _ => ProbComp.uniform Bool >>= fun _ => pure true) := by
    rw [exec_dummyAdversary]
    simp only [Machine.run, Machine.link, roundTripEnv, queryParty, queryAdv,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_bind,
      Machine.closeProgram_map, Machine.closeProgram_sample, map_bind]
    change (Machine.closeProgram (((corruptRouter (∅ : Finset (Fin 2))
      (pkeProtocol toyPKE κ ∅)).handle (.inl (0, .keyGen))).run
      (toyRealState ∅ κ ⟨none, none, none, none, none⟩))) >>= _ = _
    rw [handle_toyReal_keyGen]
    simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
    refine bind_congr fun b => ?_
    change (Machine.closeProgram (((corruptRouter (∅ : Finset (Fin 2))
      (pkeProtocol toyPKE κ ∅)).handle (.inl (1, .encrypt [b] m))).run
      (toyRealState ∅ κ ⟨some ([b], [b]), none, some .keyReady, none, none⟩))) >>= _ = _
    rw [handle_toyReal_encrypt ∅ (by simp)]
    simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
    refine bind_congr fun r => ?_
    simp only [Machine.runFrom_pure, Machine.closeProgram_pure, map_pure]
    change pure (f := ProbComp)
      (decide (some (PKEOutput.plaintext (some m)) = some (PKEOutput.plaintext (some m)))) =
      pure true
    simp
  rw [hprog]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

/-- Honest ideal-world round-trip of `fpke` + `pkeSim toyPKE` exercises table insertion,
`decryptRecorded`, and deferred lookup on `poll`, outputting `true` with probability `1`. -/
example (m : List Bool) (κ : ℕ) (z : List Bool) :
    (exec (fpke toyPKE.validMsg toyPKE.dummy).toProtocol (pkeSim toyPKE) ∅
      (roundTripEnv m) κ z).eval = PMF.pure true := by
  have hprog : exec (fpke toyPKE.validMsg toyPKE.dummy).toProtocol (pkeSim toyPKE) ∅
      (roundTripEnv m) κ z =
      (ProbComp.uniform Bool >>= fun _ => ProbComp.uniform Bool >>= fun _ => pure true) := by
    simp only [exec, Machine.run, Machine.link, roundTripEnv, queryParty, queryAdv,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_bind,
      Machine.closeProgram_map, Machine.closeProgram_sample, map_bind]
    change (Machine.closeProgram (((execMachine (fpke toyPKE.validMsg toyPKE.dummy).toProtocol
      (pkeSim toyPKE) κ ∅).handle (.inr (.inr .deliver0))).run
      (toyIdealState κ none
        { secParam := κ, decryptorCorrupt := false, pending0 := some .keyGen }))) >>= _ = _
    rw [handle_toyIdeal_deliver0_keyGen]
    simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
    refine bind_congr fun b => ?_
    change (Machine.closeProgram (((execMachine (fpke toyPKE.validMsg toyPKE.dummy).toProtocol
      (pkeSim toyPKE) κ ∅).handle (.inr (.inr .deliver1))).run
      (toyIdealState κ (some ([b], [b]))
        { secParam := κ, decryptorCorrupt := false, pk := some [b],
          ready0 := some (.publicKey [b]), pending1 := some ([b], m) }))) >>= _ = _
    rw [handle_toyIdeal_deliver1_encrypt]
    simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
    refine bind_congr fun r => ?_
    change (Machine.closeProgram (((execMachine (fpke toyPKE.validMsg toyPKE.dummy).toProtocol
      (pkeSim toyPKE) κ ∅).handle (.inr (.inr .deliver0))).run
      (toyIdealState κ (some ([b], [b]))
        { secParam := κ, decryptorCorrupt := false, pk := some [b],
          pending0 := some (.decrypt (r :: List.replicate m.length false)),
          ready0 := some (.publicKey [b]),
          ready1 := some (.ciphertext (r :: List.replicate m.length false)),
          table := [(r :: List.replicate m.length false, m)] }))) >>= _ = _
    rw [handle_toyIdeal_deliver0_decryptRecorded]
    simp only [Machine.closeProgram_pure, pure_bind, Machine.runFrom_pure, map_pure]
    have hlu : ([(r :: List.replicate m.length false, m)].lookup
        (r :: List.replicate m.length false)) = some m := by simp [List.lookup]
    change pure (f := ProbComp) (decide (some (PKEOutput.plaintext
      ([(r :: List.replicate m.length false, m)].lookup (r :: List.replicate m.length false))) =
      some (PKEOutput.plaintext (some m)))) = pure true
    rw [hlu]
    simp
  rw [hprog]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

/-- Unrecorded empty ciphertext decrypts to `plaintext none` in both the real protocol and the ideal
world (`fpke` + `pkeSim`). -/
example (κ : ℕ) (z : List Bool) :
    (exec (pkeProtocol toyPKE) (dummyAdversary 2 _ _) ∅ emptyCiphertextEnv κ z).eval =
      PMF.pure true ∧
    (exec (fpke toyPKE.validMsg toyPKE.dummy).toProtocol (pkeSim toyPKE) ∅
      emptyCiphertextEnv κ z).eval = PMF.pure true := by
  constructor
  · have hprog : exec (pkeProtocol toyPKE) (dummyAdversary 2 _ _) ∅ emptyCiphertextEnv κ z =
        (ProbComp.uniform Bool >>= fun _ => pure true) := by
      rw [exec_dummyAdversary]
      simp only [Machine.run, Machine.link, emptyCiphertextEnv, queryParty, queryAdv,
        Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_bind,
        Machine.closeProgram_map, Machine.closeProgram_sample, map_bind]
      change (Machine.closeProgram (((corruptRouter (∅ : Finset (Fin 2))
        (pkeProtocol toyPKE κ ∅)).handle (.inl (0, .keyGen))).run
        (toyRealState ∅ κ ⟨none, none, none, none, none⟩))) >>= _ = _
      rw [handle_toyReal_keyGen]
      simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
      refine bind_congr fun b => ?_
      simp only [Machine.runFrom_pure, Machine.closeProgram_pure, map_pure]
      rfl
    rw [hprog]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  · have hprog : exec (fpke toyPKE.validMsg toyPKE.dummy).toProtocol (pkeSim toyPKE) ∅
        emptyCiphertextEnv κ z = (ProbComp.uniform Bool >>= fun _ => pure true) := by
      simp only [exec, Machine.run, Machine.link, emptyCiphertextEnv, queryParty, queryAdv,
        Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_bind,
        Machine.closeProgram_map, Machine.closeProgram_sample, map_bind]
      change (Machine.closeProgram (((execMachine (fpke toyPKE.validMsg toyPKE.dummy).toProtocol
        (pkeSim toyPKE) κ ∅).handle (.inr (.inr .deliver0))).run
        (toyIdealState κ none
          { secParam := κ, decryptorCorrupt := false, pending0 := some .keyGen }))) >>= _ = _
      rw [handle_toyIdeal_deliver0_keyGen]
      simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
      refine bind_congr fun b => ?_
      simp only [Machine.runFrom_pure, Machine.closeProgram_pure, map_pure]
      rfl
    rw [hprog]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

/-- Corrupted-decryptor (`C = {0}`) full keygen/encrypt/decrypt round-trip driving party `0`
through the adversary-routed party port `Sum.inl (0, ...)`: both the real execution and the ideal
execution (via `eval_exec_pkeProtocol_of_mem`) evaluate to `PMF.pure true`. -/
example (m : List Bool) (κ : ℕ) (z : List Bool) :
    (exec (pkeProtocol toyPKE) (dummyAdversary 2 _ _) {0}
      (corruptOwnerRoundTripEnv m) κ z).eval = PMF.pure true ∧
    (exec (fpke toyPKE.validMsg toyPKE.dummy).toProtocol
      (compSim (pkeSim toyPKE) (dummyAdversary 2 _ _)) {0}
      (corruptOwnerRoundTripEnv m) κ z).eval = PMF.pure true := by
  have hreal : (exec (pkeProtocol toyPKE) (dummyAdversary 2 _ _) {0}
      (corruptOwnerRoundTripEnv m) κ z).eval = PMF.pure true := by
    have hprog : exec (pkeProtocol toyPKE) (dummyAdversary 2 _ _) {0}
        (corruptOwnerRoundTripEnv m) κ z =
        (ProbComp.uniform Bool >>= fun _ => ProbComp.uniform Bool >>= fun _ => pure true) := by
      rw [exec_dummyAdversary]
      simp only [Machine.run, Machine.link, corruptOwnerRoundTripEnv, queryParty, queryAdv,
        Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_bind,
        Machine.closeProgram_map, Machine.closeProgram_sample, map_bind]
      change (Machine.closeProgram (((corruptRouter ({0} : Finset (Fin 2))
        (pkeProtocol toyPKE κ {0})).handle (.inr (.inl (0, .keyGen)))).run
        (toyRealState {0} κ ⟨none, none, none, none, none⟩))) >>= _ = _
      rw [handle_toyReal_corrupt0_keyGen]
      simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
      refine bind_congr fun b => ?_
      change (Machine.closeProgram (((corruptRouter ({0} : Finset (Fin 2))
        (pkeProtocol toyPKE κ {0})).handle (.inl (1, .encrypt [b] m))).run
        (toyRealState {0} κ ⟨some ([b], [b]), none, some .keyReady, none, none⟩))) >>= _ = _
      rw [handle_toyReal_encrypt {0} (by decide)]
      simp only [Machine.closeProgram_map, Machine.closeProgram_sample, bind_map_left]
      refine bind_congr fun r => ?_
      simp only [Machine.runFrom_pure, Machine.closeProgram_pure, map_pure]
      change pure (f := ProbComp) (decide (
        (Sum.inl (β := Unit) (some (PKEOutput.publicKey [b])) =
          Sum.inl (some (PKEOutput.publicKey [b]))) ∧
        (Sum.inl (β := Unit) (some (PKEOutput.plaintext (some m))) =
          Sum.inl (some (PKEOutput.plaintext (some m)))))) = pure true
      simp
    rw [hprog]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  exact ⟨hreal,
    (eval_exec_pkeProtocol_of_mem toyPKE (dummyAdversary 2 _ _) (C := {0}) (by simp)
      (corruptOwnerRoundTripEnv m) κ z).symm.trans hreal⟩

/-! ### 5. Non-vacuous PPT and Computational UC instantiations -/

/-- `pkeSim toyPKE` and `compSim (pkeSim toyPKE) (dummyAdversary 2 _ _)` are strict PPT. -/
example :
    (pkeSim toyPKE).IsPPT pkeIdealNetPort pkeRealNetPort ∧
    (compSim (pkeSim toyPKE) (dummyAdversary 2 _ _)).IsPPT pkeIdealNetPort pkeRealNetPort :=
  ⟨pkeSim_isPPT toyPKE_isPPT,
   compSim_pkeSim_isPPT toyPKE_isPPT (Adversary.isPPT_dummyAdversary 2 pkeRealNetPort)⟩

/-- `fpke` and `pkeSim toyPKE` satisfy polynomial call budgets. -/
example :
    (fpke toyPKE.validMsg toyPKE.dummy).toProtocol.PolyBounded 0 ∧
    (pkeSim toyPKE).PolyBounded (1 + 1 + Polynomial.C 2) := by
  refine ⟨fpke_polyBounded toyPKE.validMsg toyPKE.dummy,
    pkeSim_polyBounded (pK := 1) (pE := 1) (fun κ => ?_) (fun κ _ _ => ?_)⟩
  · rw [Polynomial.eval_one]
    simp only [toyPKE, ProbComp.uniform]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _))
  · rw [Polynomial.eval_one]
    simp only [toyPKE, ProbComp.uniform]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _))

/-- Non-vacuous `Computational.Witness` for `pkeProtocol toyPKE` vs `fpke` restricted to
corrupted-decryptor environments (`(0 : Fin 2) ∈ C`), combining `compSim_pkeSim_isPPT` with
`Computational.Close.of_eval_eq (eval_exec_pkeProtocol_of_mem ...)`. -/
example {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (hA : A.IsPPT pkeRealNetPort control) :
    let realProf : Computational.Profile 2 PKEInput PKEOutput PKENetQ Unit Q R :=
      ⟨pkeRealNetPort, fun _ => True, fun _ C _ => (0 : Fin 2) ∈ C⟩
    let idealProf : Computational.Profile 2 PKEInput PKEOutput PKEBackQ PKEBackR Q R :=
      ⟨pkeIdealNetPort, fun _ => True, fun _ C _ => (0 : Fin 2) ∈ C⟩
    Computational.Witness pkePartyPort control realProf idealProf
      (pkeProtocol toyPKE) (fpke toyPKE.validMsg toyPKE.dummy).toProtocol
      A (compSim (pkeSim toyPKE) A) :=
  { eligible := ⟨compSim_pkeSim_isPPT toyPKE_isPPT hA, trivial⟩
    carry := fun _ _ ⟨hZ, h0⟩ => ⟨hZ, h0⟩
    close := fun _ Z ⟨_, h0⟩ =>
      Computational.Close.of_eval_eq (eval_exec_pkeProtocol_of_mem toyPKE A h0 Z) }

/-! ### 6. Sealed-key corruption boundary witnesses (`C = {0}` and `C = {0, 1}`) -/

/-- Minimal `WordPKEScheme` whose key generator outputs fixed public key `[]` paired with a secret
key sampled from `skDist`, while `encrypt` and `decrypt` ignore the secret key. -/
private def sealedSkScheme (skDist : ProbComp (List Bool)) : WordPKEScheme where
  keyGen _ := (fun sk => ([], sk)) <$> skDist
  encrypt _ _ m := pure m
  decrypt _ _ c := some c

/-- Erases the secret key stored in `RealPKEState.keys` and `RealPKEState.pending0` (replacing it
with `[]`). -/
private def eraseRealPKEStateSk (s : RealPKEState) : RealPKEState :=
  { s with
    keys := s.keys.map fun ks => (ks.1, [])
    pending0 := s.pending0.map fun
      | .keyGen ks => .keyGen (ks.1, [])
      | .decrypt c => .decrypt c }

private theorem sealedSkScheme_step (skDist : ProbComp (List Bool)) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × PKEInput) ⊕ PKENetQ) (s : RealPKEState) :
    (Machine.closeEval (((pkeProtocol (sealedSkScheme skDist) κ C).handle q).run s)).map
        (fun p => (p.1, eraseRealPKEStateSk p.2)) =
      Machine.closeEval
        (((pkeProtocol (sealedSkScheme (pure [])) κ C).handle q).run (eraseRealPKEStateSk s)) := by
  rcases q with ⟨i, x⟩ | nq
  · by_cases hi : i = 0
    · subst hi
      cases x with
      | keyGen =>
        rcases s with ⟨keys, p0, r0, p1, r1⟩
        cases keys <;> cases p0 <;>
          simp only [pkeProtocol, sealedSkScheme, eraseRealPKEStateSk, ↓reduceIte, StateT.run,
            Option.map_none, Option.map_some, Option.isNone_none, Option.isNone_some,
            Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true,
            ProbOracleComp.sample_map, bind_map_left, Machine.closeEval_bind,
            Machine.closeEval_sample, Machine.closeEval_pure, PMF.pure_map, PMF.map_bind,
            PMF.bind_const, ProbComp.eval_pure, PMF.pure_bind]
      | decrypt c =>
        rcases s with ⟨keys, p0, r0, p1, r1⟩
        cases keys <;> cases p0 <;>
          simp only [pkeProtocol, sealedSkScheme, eraseRealPKEStateSk, ↓reduceIte, StateT.run,
            Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some,
            Option.isNone_none, Option.isNone_some, Bool.and_self, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, Machine.closeEval_pure, PMF.pure_map]
      | poll =>
        rcases s with ⟨keys, p0, r0, p1, r1⟩
        rcases r0 with _ | (_ | c) <;> cases keys <;>
          simp only [pkeProtocol, sealedSkScheme, eraseRealPKEStateSk, ↓reduceIte, StateT.run,
            Option.map_none, Option.map_some, Machine.closeEval_pure, PMF.pure_map]
      | encrypt _ _ =>
        simp only [pkeProtocol, ↓reduceIte, StateT.run, Machine.closeEval_pure, PMF.pure_map]
    · cases x with
      | encrypt pk' m =>
        rcases s with ⟨keys, p0, r0, p1, r1⟩
        cases p1 <;>
          simp only [pkeProtocol, sealedSkScheme, eraseRealPKEStateSk, hi, ↓reduceIte, StateT.run,
            Option.isNone_none, Option.isNone_some, Bool.and_true, Bool.false_eq_true,
            Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure,
            ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
      | poll | keyGen | decrypt _ =>
        simp only [pkeProtocol, eraseRealPKEStateSk, hi, ↓reduceIte, StateT.run,
          Machine.closeEval_pure, PMF.pure_map]
  · cases nq with
    | deliver0 =>
      rcases s with ⟨keys, p0, r0, p1, r1⟩
      rcases p0 with _ | (_ | c) <;>
        simp only [pkeProtocol, eraseRealPKEStateSk, StateT.run, Option.map_none, Option.map_some,
          Machine.closeEval_pure, PMF.pure_map]
    | deliver1 =>
      rcases s with ⟨keys, p0, r0, p1, r1⟩
      cases p1 <;>
        simp only [pkeProtocol, eraseRealPKEStateSk, StateT.run, Machine.closeEval_pure,
          PMF.pure_map]

private theorem sealedSkScheme_corruptRouter_step (skDist : ProbComp (List Bool)) (κ : ℕ)
    (C : Finset (Fin 2)) (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ)
    (s : RealPKEState) :
    (Machine.closeEval (((corruptRouter C (pkeProtocol (sealedSkScheme skDist) κ C)).handle q).run
        s)).map (fun p : _ × RealPKEState => (p.1, eraseRealPKEStateSk p.2)) =
      Machine.closeEval
        (((corruptRouter C (pkeProtocol (sealedSkScheme (pure [])) κ C)).handle q).run
          (eraseRealPKEStateSk s)) := by
  let P₁ := pkeProtocol (sealedSkScheme skDist) κ C
  let P₂ := pkeProtocol (sealedSkScheme (pure [])) κ C
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi, corruptRouter_handle_inl_of_mem C _ hi]
      exact (congrArg (PMF.map _) (Machine.closeEval_pure _)).trans
        ((PMF.pure_map _ _).trans (Machine.closeEval_pure _).symm)
    · rw [corruptRouter_handle_inl_of_notMem C _ hi, corruptRouter_handle_inl_of_notMem C _ hi]
      exact sealedSkScheme_step skDist κ C (.inl (i, x)) s
  · by_cases hi : i ∈ C
    · refine (congrArg _ (closeEval_corruptRouter_inr_inl_mem C P₁ hi x s)).trans ?_
      refine Eq.trans ?_
        (closeEval_corruptRouter_inr_inl_mem C P₂ hi x (eraseRealPKEStateSk s)).symm
      refine (PMF.map_comp _ _ _).trans ?_
      refine Eq.trans ?_ (congrArg (PMF.map _) (sealedSkScheme_step skDist κ C (.inl (i, x)) s))
      refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
      rfl
    · refine (congrArg _ (closeEval_corruptRouter_inr_inl_notMem C P₁ hi x s)).trans ?_
      exact (PMF.pure_map _ _).trans
        (closeEval_corruptRouter_inr_inl_notMem C P₂ hi x (eraseRealPKEStateSk s)).symm
  · refine (congrArg _ (closeEval_corruptRouter_inr_inr C P₁ nq s)).trans ?_
    refine Eq.trans ?_ (closeEval_corruptRouter_inr_inr C P₂ nq (eraseRealPKEStateSk s)).symm
    refine (PMF.map_comp _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (PMF.map _) (sealedSkScheme_step skDist κ C (.inr nq) s))
    refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
    rfl

private theorem eval_exec_pkeProtocol_sealedSkScheme {Q R : Type} (skDist : ProbComp (List Bool))
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R) (C : Finset (Fin 2))
    (Z : Environment 2 PKEInput PKEOutput Q R) (κ : ℕ) (aux : List Bool) :
    (exec (pkeProtocol (sealedSkScheme skDist)) A C Z κ aux).eval =
      (exec (pkeProtocol (sealedSkScheme (pure []))) A C Z κ aux).eval := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary, exec_eq_exec_dummy, exec_dummyAdversary]
  set Z' := absorbAdversary C A Z κ aux
  let o1 : (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) →
      StateT RealPKEState PMF _ := fun q s =>
    Machine.closeEval (((corruptRouter C (pkeProtocol (sealedSkScheme skDist) κ C)).handle q).run s)
  let o2 : (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) →
      StateT RealPKEState PMF _ := fun q s =>
    Machine.closeEval
      (((corruptRouter C (pkeProtocol (sealedSkScheme (pure [])) κ C)).handle q).run s)
  have hrun (d : ProbComp (List Bool)) :
      ((corruptRouter C (pkeProtocol (sealedSkScheme d) κ C)).run Z').eval =
        (ProbOracleComp.runWith
          (fun q (s : RealPKEState) =>
            Machine.closeEval
              (((corruptRouter C (pkeProtocol (sealedSkScheme d) κ C)).handle q).run s))
          Z' ⟨none, none, none, none, none⟩).map Prod.fst := by
    have hinit : (corruptRouter C (pkeProtocol (sealedSkScheme d) κ C)).init.eval =
        PMF.pure ⟨none, none, none, none, none⟩ := by
      simp only [corruptRouter, pkeProtocol, ProbComp.eval_pure]
    have hev := Cslib.Crypto.Protocols.SSP.eval_run_eq_runWith
      (corruptRouter C (pkeProtocol (sealedSkScheme d) κ C)) Z'
    rw [hev, hinit]
    exact PMF.pure_bind _ _
  rw [hrun skDist, hrun (pure [])]
  have hmap := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state o1 o2
    eraseRealPKEStateSk (sealedSkScheme_corruptRouter_step skDist κ C) Z'
    ⟨none, none, none, none, none⟩)
  simpa only [o1, o2, PMF.map_comp, Function.comp_def, eraseRealPKEStateSk, Option.map_none] using
    hmap

/-- Sealed-key boundary witness (`C = {0}`): even with the decryptor statically corrupted, every
adversary `A` and environment `Z` gets the exact same execution distribution for `sk = [false]`
and `sk = [true]`, showing `pkeProtocol` never exposes `sk` across `corruptRouter {0}`. -/
example {Q R : Type} (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (Z : Environment 2 PKEInput PKEOutput Q R) (κ : ℕ) (aux : List Bool) :
    (exec (pkeProtocol (sealedSkScheme (pure [false]))) A {0} Z κ aux).eval =
      (exec (pkeProtocol (sealedSkScheme (pure [true]))) A {0} Z κ aux).eval :=
  (eval_exec_pkeProtocol_sealedSkScheme (pure [false]) A {0} Z κ aux).trans
    (eval_exec_pkeProtocol_sealedSkScheme (pure [true]) A {0} Z κ aux).symm

/-- Sealed-key boundary witness (`C = {0, 1}`): even when both parties are statically corrupted,
drawing a random secret key `(fun b => [b]) <$> ProbComp.uniform Bool` induces the exact same real
execution distribution as fixed `sk = [false]` with zero key-generation coins. -/
example {Q R : Type} (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (Z : Environment 2 PKEInput PKEOutput Q R) (κ : ℕ) (aux : List Bool) :
    (exec (pkeProtocol (sealedSkScheme ((fun b => [b]) <$> ProbComp.uniform Bool)))
      A {0, 1} Z κ aux).eval =
      (exec (pkeProtocol (sealedSkScheme (pure [false]))) A {0, 1} Z κ aux).eval :=
  (eval_exec_pkeProtocol_sealedSkScheme ((fun b => [b]) <$> ProbComp.uniform Bool)
    A {0, 1} Z κ aux).trans
    (eval_exec_pkeProtocol_sealedSkScheme (pure [false]) A {0, 1} Z κ aux).symm

section ConcretePKE

open Cslib.Crypto.Protocols.UC Cslib.Crypto Cslib.Probability
open scoped NNReal

private def bitLenValid (κ : ℕ) (m : List Bool) : Bool :=
  decide (1 ≤ κ ∧ m.length = 1)

private def zeroMask (_ : ℕ) (_ : List Bool) : List Bool := [false]

private theorem fpkeLeaky_onInput_eq_pure (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (b : Bool) (i : Fin 2) (x : PKEChallengeInput)
    (s : PKEState) :
    ((fpkeChallenge validMsg dummy b).onInput i x).run s =
      pure (PKEState.challengeInput validMsg dummy b i x s) :=
  rfl

private def fpkeLeakyChallenge (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (b : Bool) :
    IdealFunctionality 2 PKEChallengeInput PKEOutput PKEBackQ PKEBackR where
  State := PKEState
  init := (fpkeChallenge validMsg dummy b).init
  onInput := (fpkeChallenge validMsg dummy b).onInput
  onBackdoor q s :=
    match q with
    | .readPending1 => pure (.pending1 s.pending1, s)
    | _ => (fpke validMsg dummy).onBackdoor q s

private def fpkeUncheckedDecrypt (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) :
    IdealFunctionality 2 PKEInput PKEOutput PKEBackQ PKEBackR where
  State := PKEState
  init := (fpke validMsg dummy).init
  onInput := (fpke validMsg dummy).onInput
  onBackdoor q s :=
    match q with
    | .deliverDecrypt m? =>
      match s.pending0 with
      | some (.decrypt _) =>
        pure (.ack, { s with pending0 := none, ready0 := some (.plaintext m?) })
      | _ => pure (.ack, s)
    | _ => (fpke validMsg dummy).onBackdoor q s

private def challengeMaskPollEnv : Environment 2 PKEChallengeInput PKEOutput
    (RoutedNetQ 2 PKEChallengeInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverKeyGen []))
    let _ ← queryParty 0 .poll
    let _ ← queryAdv (.inl (1, .encryptPair [] [false] [true]))
    let _ ← queryAdv (.inr (.deliverEncrypt []))
    let _ ← queryParty 0 (.decrypt [])
    let _ ← queryAdv (.inr (.deliverDecrypt (some [true])))
    let out ← queryParty 0 .poll
    return (out == some (.plaintext (some [false])))

private theorem eval_exec_challengeMaskPollEnv (b : Bool) :
    (exec (fpkeChallenge bitLenValid zeroMask b).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 PKEChallengeInput PKEBackQ)
        (RoutedNetR PKEOutput PKEBackR))
      {1} challengeMaskPollEnv 1 []).eval = PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h0not : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1mem : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  have hinit : (corruptRouter {1} ((fpkeChallenge bitLenValid zeroMask b).toProtocol 1 {1})).init =
      pure ⟨1, false, none, none, none, none, none, []⟩ := by
    simp [corruptRouter, IdealFunctionality.toProtocol, fpkeChallenge, fpke]
  rw [hinit]
  uc_norm [challengeMaskPollEnv, queryParty, queryAdv, corruptRouter, routeNet, Functor.map,
    StateT.map, ↓reduceIte, h0not, h1mem, IdealFunctionality.toProtocol, StateT.run,
    fpkeChallenge, fpke, h10, bitLenValid, zeroMask, PKEState.challengeInput]
  cases b <;> simp [zeroMask, insertTableIfAbsent, List.lookup]

example :
    (exec (fpkeChallenge bitLenValid zeroMask false).toProtocol
        (dummyAdversary 2 _ _) {1} challengeMaskPollEnv 1 []).eval = PMF.pure true ∧
      (exec (fpkeChallenge bitLenValid zeroMask true).toProtocol
        (dummyAdversary 2 _ _) {1} challengeMaskPollEnv 1 []).eval = PMF.pure true ∧
      Game.IndistinguishableWithin
        (fun Z κ => (exec (fpkeChallenge bitLenValid zeroMask false).toProtocol
          (dummyAdversary 2 _ _) {1} Z κ []).eval)
        (fun Z κ => (exec (fpkeChallenge bitLenValid zeroMask true).toProtocol
          (dummyAdversary 2 _ _) {1} Z κ []).eval)
        (Game.WithinQueries : ℕ → ℕ →
          Environment 2 PKEChallengeInput PKEOutput _ _ → Prop)
        (fun _ _ => 0) :=
  ⟨eval_exec_challengeMaskPollEnv false, eval_exec_challengeMaskPollEnv true,
    fpkeChallenge_indistinguishableWithin bitLenValid zeroMask
      (dummyAdversary 2 _ _) (by decide) _ []⟩

private def corruptDecAttack : Environment 2 PKEChallengeInput PKEOutput
    (RoutedNetQ 2 PKEChallengeInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR) :=
  fun _ _ => do
    let _ ← queryAdv (.inl (0, .keyGen))
    let _ ← queryAdv (.inr (.deliverKeyGen []))
    let _ ← queryParty 1 (.encryptPair [] [false] [true])
    let r ← queryAdv (.inr .readPending1)
    return (r == .inr (.pending1 (some ([], [true]))))

private theorem corruptDecAttack_bounded (κ : ℕ) :
    Game.WithinQueries κ 4 corruptDecAttack := by
  dsimp only [Game.WithinQueries, corruptDecAttack, queryParty, queryAdv]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by simp)

private theorem eval_exec_corruptDecAttack (b : Bool) :
    (exec (fpkeChallenge bitLenValid zeroMask b).toProtocol
      (dummyAdversary 2 _ _) {0} corruptDecAttack 1 []).eval = PMF.pure b := by
  have h0mem : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have h1not : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  have hinit : (corruptRouter {0} ((fpkeChallenge bitLenValid zeroMask b).toProtocol 1 {0})).init =
      pure ⟨1, true, none, none, none, none, none, []⟩ := by
    simp [corruptRouter, IdealFunctionality.toProtocol, fpkeChallenge, fpke]
  rw [hinit]
  uc_norm [corruptDecAttack, queryParty, queryAdv, corruptRouter, routeNet, Functor.map,
    StateT.map, ↓reduceIte, h0mem, h1not, IdealFunctionality.toProtocol, StateT.run,
    fpkeChallenge, fpke, bitLenValid, zeroMask, PKEState.challengeInput, h10]
  cases b
  · simp; rfl
  · simp

example (ε : ℝ≥0) (hε : ε < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (fun Z κ => (exec (fpkeChallenge bitLenValid zeroMask false).toProtocol
        (dummyAdversary 2 _ _) {0} Z κ []).eval)
      (fun Z κ => (exec (fpkeChallenge bitLenValid zeroMask true).toProtocol
        (dummyAdversary 2 _ _) {0} Z κ []).eval)
      (Game.WithinQueries : ℕ → ℕ →
        Environment 2 PKEChallengeInput PKEOutput _ _ → Prop)
      (fun _ _ => ε) := by
  refine Game.IndistinguishableWithin.not_of_lt 1 4 corruptDecAttack
    (corruptDecAttack_bounded 1) ?_
  rw [eval_exec_corruptDecAttack false, eval_exec_corruptDecAttack true]
  have hadv : Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
    simp [Game.advantage, Game.succProbability]
  exact hadv ▸ lt_trans hε (by norm_num)

private def pkeConfAttack : Environment 2 PKEChallengeInput PKEOutput
    (RoutedNetQ 2 PKEChallengeInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverKeyGen []))
    let _ ← queryParty 1 (.encryptPair [] [false] [true])
    let r ← queryAdv (.inr .readPending1)
    return (r == .inr (.pending1 (some ([], [true]))))

private theorem pkeConfAttack_bounded (κ : ℕ) :
    Game.WithinQueries κ 4 pkeConfAttack := by
  dsimp only [Game.WithinQueries, pkeConfAttack, queryParty, queryAdv]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by simp)

private theorem eval_exec_pkeConfAttack_leaky (κ : ℕ) (b : Bool) :
    (exec (fpkeLeakyChallenge bitLenValid zeroMask b).toProtocol
      (dummyAdversary 2 _ _) ∅ pkeConfAttack κ []).eval = PMF.pure (decide (1 ≤ κ) && b) := by
  have h0not : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by decide
  have h1not : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  have hinit : (corruptRouter ∅ ((fpkeLeakyChallenge bitLenValid zeroMask b).toProtocol κ ∅)).init =
      pure ⟨κ, false, none, none, none, none, none, []⟩ := by
    simp [corruptRouter, IdealFunctionality.toProtocol, fpkeLeakyChallenge, fpkeChallenge, fpke]
  rw [hinit]
  uc_norm [pkeConfAttack, queryParty, queryAdv, corruptRouter, routeNet, Functor.map,
    StateT.map, ↓reduceIte, h0not, h1not, IdealFunctionality.toProtocol, StateT.run,
    fpkeLeakyChallenge, fpkeChallenge, fpke, bitLenValid, zeroMask, PKEState.challengeInput, h10]
  cases κ with
  | zero => cases b <;> (simp; rfl)
  | succ n =>
    rw [decide_eq_true (Nat.succ_le_succ (Nat.zero_le n))]
    cases b
    · simp; rfl
    · simp

example (ε : ℝ≥0) (hε : ε < 1 / 2) :
    Game.advantage
        ((exec (fpkeLeakyChallenge bitLenValid zeroMask false).toProtocol
          (dummyAdversary 2 _ _) ∅ pkeConfAttack 0 []).eval)
        ((exec (fpkeLeakyChallenge bitLenValid zeroMask true).toProtocol
          (dummyAdversary 2 _ _) ∅ pkeConfAttack 0 []).eval) = 0 ∧
      ¬ Game.IndistinguishableWithin
        (fun Z κ => (exec (fpkeLeakyChallenge bitLenValid zeroMask false).toProtocol
          (dummyAdversary 2 _ _) ∅ Z κ []).eval)
        (fun Z κ => (exec (fpkeLeakyChallenge bitLenValid zeroMask true).toProtocol
          (dummyAdversary 2 _ _) ∅ Z κ []).eval)
        (Game.WithinQueries : ℕ → ℕ →
          Environment 2 PKEChallengeInput PKEOutput _ _ → Prop)
        (fun _ _ => ε) := by
  refine ⟨?_, Game.IndistinguishableWithin.not_of_lt 1 4 pkeConfAttack (pkeConfAttack_bounded 1) ?_⟩
  · rw [eval_exec_pkeConfAttack_leaky 0 false, eval_exec_pkeConfAttack_leaky 0 true]
    simp [Game.advantage]
  · rw [eval_exec_pkeConfAttack_leaky 1 false, eval_exec_pkeConfAttack_leaky 1 true]
    have hadv : Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
      simp [Game.advantage, Game.succProbability]
    exact hadv ▸ lt_trans hε (by norm_num)

private def dummyExecState {In Out BackQ BackR S : Type}
    (init : ℕ → Finset (Fin 2) → ProbComp S)
    (onInput : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBackdoor : BackQ → StateT S ProbComp BackR)
    (κ : ℕ) (C : Finset (Fin 2)) (s : S) :
    (execMachine ({ State := S, init := init, onInput := onInput, onBackdoor := onBackdoor } :
      IdealFunctionality 2 In Out BackQ BackR).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)) κ C).State :=
  ((), s)

private theorem closeEval_execMachine_dummy_queryParty {In Out BackQ BackR S : Type}
    (init : ℕ → Finset (Fin 2) → ProbComp S)
    (onInput : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBackdoor : BackQ → StateT S ProbComp BackR)
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (x : In)
    (s : S) {out : Option Out} {s' : S}
    (h : (onInput i x).run s = pure (out, s')) :
    Machine.closeEval ((execMachine
      ({ State := S, init := init, onInput := onInput, onBackdoor := onBackdoor } :
        IdealFunctionality 2 In Out BackQ BackR).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)) κ C).runFrom
      (queryParty i x) (dummyExecState init onInput onBackdoor κ C s)) =
      PMF.pure (out, dummyExecState init onInput onBackdoor κ C s') := by
  let F : IdealFunctionality 2 In Out BackQ BackR := ⟨S, init, onInput, onBackdoor⟩
  rw [queryParty, Machine.runFrom_query]
  refine (closeEval_execMachine_ideal_inl_of_notMem F (dummyAdversary 2 _ _) κ hi x
    (dummyExecState init onInput onBackdoor κ C s)).trans ?_
  dsimp only [dummyExecState, F]
  rw [h, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem closeEval_execMachine_dummy_queryAdv {In Out BackQ BackR S : Type}
    (init : ℕ → Finset (Fin 2) → ProbComp S)
    (onInput : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBackdoor : BackQ → StateT S ProbComp BackR)
    (κ : ℕ) (C : Finset (Fin 2)) (q : RoutedNetQ 2 In BackQ)
    (s : S) {res : RoutedNetR Out BackR × S}
    (h : idealNetOracle ⟨S, init, onInput, onBackdoor⟩ C q s = PMF.pure res) :
    Machine.closeEval ((execMachine
      ({ State := S, init := init, onInput := onInput, onBackdoor := onBackdoor } :
        IdealFunctionality 2 In Out BackQ BackR).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)) κ C).runFrom
      (queryAdv q) (dummyExecState init onInput onBackdoor κ C s)) =
      PMF.pure (res.1, dummyExecState init onInput onBackdoor κ C res.2) := by
  let F : IdealFunctionality 2 In Out BackQ BackR := ⟨S, init, onInput, onBackdoor⟩
  rw [queryAdv, Machine.runFrom_query]
  refine (closeEval_execMachine_ideal_inr F (dummyAdversary 2 _ _) κ C q () s).trans ?_
  have hda : ProbOracleComp.runWith (idealNetOracle F C)
      (((dummyAdversary 2 (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR) κ C).handle q).run ())
      s = PMF.pure ((res.1, ()), res.2) := by
    dsimp only [dummyAdversary, Machine.id]
    change ProbOracleComp.runWith (idealNetOracle F C)
      ((ProbOracleComp.query q).bind fun r => pure (r, ())) s = _
    rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, h,
      PMF.pure_bind, ProbOracleComp.runWith_pure]
  erw [hda, PMF.pure_map]
  rfl

private theorem closeEval_execMachine_dummy_liftNet_queryNet {In Out BackQ BackR S : Type}
    (init : ℕ → Finset (Fin 2) → ProbComp S)
    (onInput : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBackdoor : BackQ → StateT S ProbComp BackR)
    (κ : ℕ) (C : Finset (Fin 2)) (q : RoutedNetQ 2 In BackQ)
    (s : S) {res : RoutedNetR Out BackR × S}
    (h : idealNetOracle ⟨S, init, onInput, onBackdoor⟩ C q s = PMF.pure res) :
    Machine.closeEval ((execMachine
      ({ State := S, init := init, onInput := onInput, onBackdoor := onBackdoor } :
        IdealFunctionality 2 In Out BackQ BackR).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)) κ C).runFrom
      (liftNet (do let _ ← queryNet q; pure ()))
      (dummyExecState init onInput onBackdoor κ C s)) =
      PMF.pure ((), dummyExecState init onInput onBackdoor κ C res.2) := by
  let F : IdealFunctionality 2 In Out BackQ BackR := ⟨S, init, onInput, onBackdoor⟩
  change Machine.closeEval ((execMachine F.toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)) κ C).runFrom
      (liftNet (Bind.bind (queryNet q) (fun _ => pure ())))
      (dummyExecState init onInput onBackdoor κ C s)) = _
  rw [liftNet, Machine.liftRightProgram_bind, Machine.runFrom_bind, Machine.closeEval_bind,
    Machine.liftRightProgram_query]
  change (Machine.closeEval ((execMachine F.toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)) κ C).runFrom
      (queryAdv q) (dummyExecState init onInput onBackdoor κ C s))).bind (fun _ => _) = _
  rw [closeEval_execMachine_dummy_queryAdv init onInput onBackdoor κ C q s h, PMF.pure_bind,
    Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure]

example :
    let M := execMachine (fpke bitLenValid zeroMask).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)) 1 {1}
    let st₁ : M.State := ((), ⟨1, false, some [], none, some (.publicKey []),
      none, some (.ciphertext []), [([], [true])]⟩)
    let prog : ProbOracleComp (execSpec 2 PKEInput PKEOutput
        (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)) (Option PKEOutput) := do
      let _ ← queryAdv (Sum.inl (1, PKEInput.encrypt [] [false]))
      let _ ← queryAdv (Sum.inr (PKEBackQ.deliverEncrypt []))
      let _ ← queryParty 0 (.decrypt [])
      let _ ← queryAdv (Sum.inr (PKEBackQ.deliverDecrypt (some [false])))
      queryParty 0 .poll
    (∀ a st₂, (a, st₂) ∈ (Machine.closeEval (M.runFrom prog st₁)).support →
        st₂.2.table.lookup [] = some [true]) ∧
      (Machine.closeEval (M.runFrom prog st₁)).map Prod.fst =
        PMF.pure (some (.plaintext (some [true]))) := by
  intro M st₁ prog
  dsimp only [M]
  refine ⟨fun a st₂ hx => execMachine_fpke_mem_support_table_lookup bitLenValid zeroMask
    (dummyAdversary 2 _ _) 1 {1} [] [true] prog st₁ (by dsimp only [st₁]; rfl) hx, ?_⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h0not : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1mem : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  let init : ℕ → Finset (Fin 2) → ProbComp PKEState := (fpke bitLenValid zeroMask).init
  let onInput : Fin 2 → PKEInput → StateT PKEState ProbComp (Option PKEOutput) :=
    (fpke bitLenValid zeroMask).onInput
  let onBackdoor : PKEBackQ → StateT PKEState ProbComp PKEBackR :=
    (fpke bitLenValid zeroMask).onBackdoor
  change (Machine.closeEval ((execMachine (⟨PKEState, init, onInput,
      onBackdoor⟩ : IdealFunctionality 2 PKEInput PKEOutput PKEBackQ PKEBackR).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR))
      1 {1}).runFrom prog (dummyExecState init onInput onBackdoor 1 {1}
        ⟨1, false, some [], none, some (.publicKey []), none, some (.ciphertext []),
          [([], [true])]⟩))).map Prod.fst = _
  dsimp only [prog]
  rw [Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_execMachine_dummy_queryAdv init onInput onBackdoor 1 {1} _ _
      (by rw [idealNetOracle_inl]
          simp [init, onInput, onBackdoor, fpke, StateT.run, bitLenValid, h1mem, h10]; rfl),
    PMF.pure_bind,
    Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_execMachine_dummy_queryAdv init onInput onBackdoor 1 {1} _ _
      (by rw [idealNetOracle_inr]
          simp [init, onInput, onBackdoor, fpke, StateT.run, insertTableIfAbsent]; rfl),
    PMF.pure_bind,
    Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_execMachine_dummy_queryParty init onInput onBackdoor 1 h0not _ _
      (by simp only [onInput, fpke, StateT.run, Option.isSome, Option.isNone, Bool.and_true,
            ↓reduceIte]; rfl),
    PMF.pure_bind,
    Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_execMachine_dummy_queryAdv init onInput onBackdoor 1 {1} _ _
      (by rw [idealNetOracle_inr]
          simp [init, onInput, onBackdoor, fpke, StateT.run]; rfl),
    PMF.pure_bind,
    closeEval_execMachine_dummy_queryParty init onInput onBackdoor 1 h0not _ _
      (by simp only [onInput, fpke, StateT.run, List.lookup]; rfl)]
  simp

private def uncheckedDecAdv : PKECorrectAdv
    (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR) where
  deliverKeyGen _ _ := do
    let _ ← queryNet (Sum.inr (PKEBackQ.deliverKeyGen []))
    pure ()
  chooseMsg _ _ _ := pure [true]
  deliverEncrypt _ _ := do
    let _ ← queryNet (Sum.inr (PKEBackQ.deliverEncrypt []))
    pure ()
  deliverDecrypt _ _ _ := do
    let _ ← queryNet (Sum.inr (PKEBackQ.deliverDecrypt (some [false])))
    pure ()

private theorem eval_pkeDecCorrectGame_unchecked :
    pkeDecCorrectGame (fpkeUncheckedDecrypt bitLenValid zeroMask).toProtocol bitLenValid
      (dummyAdversary 2 _ _) ∅ [] uncheckedDecAdv 1 = PMF.pure true := by
  have h0not : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by decide
  have h1not : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let init : ℕ → Finset (Fin 2) → ProbComp PKEState :=
    (fpkeUncheckedDecrypt bitLenValid zeroMask).init
  let onInput : Fin 2 → PKEInput → StateT PKEState ProbComp (Option PKEOutput) :=
    (fpkeUncheckedDecrypt bitLenValid zeroMask).onInput
  let onBackdoor : PKEBackQ → StateT PKEState ProbComp PKEBackR :=
    (fpkeUncheckedDecrypt bitLenValid zeroMask).onBackdoor
  have hinit : (execMachine (⟨PKEState, init, onInput,
      onBackdoor⟩ : IdealFunctionality 2 PKEInput PKEOutput PKEBackQ PKEBackR).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)) 1
      ∅).init = pure (dummyExecState init onInput onBackdoor 1 ∅
        { secParam := 1, decryptorCorrupt := false }) := by
    simp [execMachine, Machine.comp, Machine.liftRight, corruptRouter, dummyAdversary,
      Machine.id, liftAdversary, IdealFunctionality.toProtocol, init, fpkeUncheckedDecrypt, fpke,
      dummyExecState]
  change ((execMachine (⟨PKEState, init, onInput,
      onBackdoor⟩ : IdealFunctionality 2 PKEInput PKEOutput PKEBackQ PKEBackR).toProtocol
    (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)) 1
      ∅).run (pkeDecCorrectProgram bitLenValid 1 [] uncheckedDecAdv)).eval = PMF.pure true
  rw [Machine.eval_run_eq_bind_closeEval, hinit, ProbComp.eval_pure, PMF.pure_bind]
  dsimp only [pkeDecCorrectProgram, uncheckedDecAdv]
  rw [Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_execMachine_dummy_queryParty init onInput onBackdoor 1 h0not _ _ (by
      simp only [onInput, fpkeUncheckedDecrypt, fpke, StateT.run, Option.isNone, ↓reduceIte]; rfl),
    PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_execMachine_dummy_liftNet_queryNet init onInput onBackdoor 1 ∅ _ _ (by
      rw [idealNetOracle_inr]; simp [init, onInput, onBackdoor, fpkeUncheckedDecrypt, fpke,
        StateT.run]; rfl),
    PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_execMachine_dummy_queryParty init onInput onBackdoor 1 h0not _ _ (by
      simp only [onInput, fpkeUncheckedDecrypt, fpke, StateT.run]; rfl),
    PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
    liftNet, Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure,
    PMF.pure_bind]
  dsimp only
  split_ifs with hcond
  · exact absurd hcond (by simp [bitLenValid])
  rw [Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_execMachine_dummy_queryParty init onInput onBackdoor 1 h1not _ _ (by
      simp only [onInput, fpkeUncheckedDecrypt, fpke, StateT.run, h10, ↓reduceIte,
        Option.isNone, bitLenValid]; rfl),
    PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_execMachine_dummy_liftNet_queryNet init onInput onBackdoor 1 ∅ _ _ (by
      rw [idealNetOracle_inr]; simp [init, onInput, onBackdoor, fpkeUncheckedDecrypt, fpke,
        StateT.run, insertTableIfAbsent]; rfl),
    PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_execMachine_dummy_queryParty init onInput onBackdoor 1 h1not _ _ (by
      simp only [onInput, fpkeUncheckedDecrypt, fpke, StateT.run, h10]; rfl),
    PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_execMachine_dummy_queryParty init onInput onBackdoor 1 h0not _ _ (by
      simp only [onInput, fpkeUncheckedDecrypt, fpke, StateT.run, Option.isSome, Option.isNone,
        Bool.and_true, ↓reduceIte]; rfl),
    PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_execMachine_dummy_liftNet_queryNet init onInput onBackdoor 1 ∅ _ _ (by
      rw [idealNetOracle_inr]; simp [init, onInput, onBackdoor, fpkeUncheckedDecrypt,
        StateT.run]; rfl),
    PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_execMachine_dummy_queryParty init onInput onBackdoor 1 h0not _ _ (by
      simp only [onInput, fpkeUncheckedDecrypt, fpke, StateT.run]; rfl),
    PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure]
  simp

example (ε : ℝ≥0) (hε : ε < 1 / 2) :
    let Within : ℕ → ℕ → PKECorrectAdv (RoutedNetQ 2 PKEInput PKEBackQ)
        (RoutedNetR PKEOutput PKEBackR) → Prop :=
      fun κ q a => (a.chooseMsg κ [] []).IsQueryBounded q
    Within 1 0 uncheckedDecAdv ∧
      Game.SuccWithin (pkeDecCorrectGame (fpke bitLenValid zeroMask).toProtocol bitLenValid
        (dummyAdversary 2 _ _) ∅ []) Within (fun _ _ => 0) ∧
      ¬ Game.SuccWithin (pkeDecCorrectGame (fpkeUncheckedDecrypt bitLenValid zeroMask).toProtocol
        bitLenValid (dummyAdversary 2 _ _) ∅ []) Within (fun _ _ => ε) := by
  intro Within
  have hW : Within 1 0 uncheckedDecAdv := by
    dsimp only [Within, uncheckedDecAdv]
    exact OracleComp.IsCostBounded.pure _ 0
  refine ⟨hW,
    fpke_decCorrect_succWithin bitLenValid zeroMask (dummyAdversary 2 _ _) ∅ [] Within,
    Game.SuccWithin.not_of_lt 1 0 uncheckedDecAdv hW ?_⟩
  rw [eval_pkeDecCorrectGame_unchecked]
  have hs : Game.succProbability (PMF.pure true) = 1 := by
    simp [Game.succProbability]
  exact hs ▸ lt_trans hε (by norm_num)

end ConcretePKE

end CslibFrontierTests.Crypto.UCPKE
