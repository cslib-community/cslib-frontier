/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.Functionality.KEM
import CslibFrontier.Crypto.Protocols.UC.Functionality.KEMConcrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStep

/-!
# Behavioral Tests for Ideal UC KEM Functionality (`fkem`)

Private client exercising the behavior, boundaries, and main theorems of
`CslibFrontier/Crypto/Protocols/UC/Functionality/KEM.lean`:

1. **Concrete multi-step `exec` traces across all four static corruption sets
   `C ∈ {∅, {0}, {1}, {0, 1}}`**: honest keyGen/encap/decap agreement, consuming `poll`,
   adversary-hint ignoring, colliding-handle no-op, recorded-ciphertext hiding (`decapRecorded`),
   unrecorded-ciphertext forwarding, corrupt-receiver transparency, and corrupt-sender receiver
   protection.
2. **Admission boundaries, wrong-role inputs, and dynamic backdoor timing**: drops while `pending`
   or `ready` is occupied (`decap c₂` dropped before `poll`, `encap pkB` dropped while `pkA` is
   pending), second `keyGen` after registration, `deliverDecap` while `keyGen` is pending,
   deliveries with nothing pending, wrong-role inputs, wrong-key non-recording verified by
   subsequent `decap` + `readPending0`, pre-registration `encap` non-recording, and late-binding
   recording of a pending `decap` when `deliverEncap` fires before `deliverDecap`.
3. **Non-constant two-key probabilistic trace with key-dependent XOR round-trip and deferred-lookup
   interleaving**: draws fresh keys from a two-valued uniform sampler (`[false, true]` vs.
   `[true, false]`) across two handles, interleaves an encapsulation between `deliverDecap` and
   `poll` to pin deferred `decapTable` resolution, verifies each handle decapsulates to its own
   sampled key, and verifies key-dependent XOR decryption succeeds under the recovered key and
   fails under the complement key.
4. **Uniform-key law, agreement, and single-call backdoor reply independence**: non-vacuous
   witnesses for `fkemUniform_honest_key_uniform`, `fkem_honest_encap_decap_agreement` (with a
   nontrivial intermediate program), and `fkem_onBackdoor_reply_indep_of_keys`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCKEMFunctionality

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability

/-! ### Key samplers and step-by-step evaluation helpers -/

private def constKeyGen (κ : ℕ) : ProbComp (List Bool) :=
  pure (List.replicate κ true)

private noncomputable def twoKeySampler (_ : ℕ) : ProbComp (List Bool) :=
  (fun b => [b, !b]) <$> ProbComp.uniform Bool

private def onBackdoorConst (q : KEMBackQ) (s : KEMState) : KEMBackR × KEMState :=
  match q with
  | .readPending0 =>
    match s.pending0 with
    | none => (.pending0 none, s)
    | some .keyGen => (.pending0 (some .keyGen), s)
    | some (.decap c) =>
      if !s.receiverCorrupt && (s.table.lookup c).isSome then (.pending0 (some .decapRecorded), s)
      else (.pending0 (some (.decap c)), s)
  | .readPending1 => (.pending1 s.pending1, s)
  | .deliverKeyGen pk =>
    if s.pk.isNone && s.pending0 == some .keyGen then
      (.ack, { s with pk := some pk, pending0 := none, ready0 := some (.publicKey pk) })
    else (.ack, s)
  | .deliverEncap c kAdv =>
    match s.pending1 with
    | none => (.ack, s)
    | some pk' =>
      if !s.receiverCorrupt && s.pk == some pk' then
        if (s.table.lookup c).isSome then (.ack, s)
        else
          let k := List.replicate s.secParam true
          (.ack, { s with pending1 := none, ready1 := some (c, k), table := (c, k) :: s.table })
      else (.ack, { s with pending1 := none, ready1 := some (c, kAdv) })
  | .deliverDecap k? =>
    match s.pending0 with
    | some (.decap c) =>
      let r0' :=
        if !s.receiverCorrupt && (s.table.lookup c).isSome then KEMReady0.decapTable c
        else KEMReady0.key k?
      (.ack, { s with pending0 := none, ready0 := some r0' })
    | _ => (.ack, s)

private theorem onBackdoor_constKeyGen (q : KEMBackQ) (s : KEMState) :
    s.onBackdoor constKeyGen q = pure (onBackdoorConst q s) := by
  cases q with
  | readPending0 =>
    dsimp only [KEMState.onBackdoor, onBackdoorConst]
    cases s.pending0 with
    | none => rfl
    | some p0 =>
      cases p0 with
      | keyGen => rfl
      | decap c => dsimp only; split_ifs <;> rfl
  | readPending1 => rfl
  | deliverKeyGen pk =>
    dsimp only [KEMState.onBackdoor, onBackdoorConst]; split_ifs <;> rfl
  | deliverEncap c kAdv =>
    dsimp only [KEMState.onBackdoor, onBackdoorConst]
    cases s.pending1 with
    | none => rfl
    | some pk' => dsimp only; split_ifs <;> rfl
  | deliverDecap k? =>
    dsimp only [KEMState.onBackdoor, onBackdoorConst]
    cases s.pending0 with
    | none => rfl
    | some p0 => cases p0 <;> rfl

private def routedConstStep (C : Finset (Fin 2))
    (q : (Fin 2 × KEMInput) ⊕ RoutedNetQ 2 KEMInput KEMBackQ) (s : KEMState) :
    (protocolSpec 2 KEMInput KEMOutput
      (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMOutput KEMBackR) q) × KEMState :=
  match q with
  | .inl (i, x) => if i ∈ C then (none, s) else s.onInput i x
  | .inr (.inl (i, x)) =>
    if i ∈ C then let r := s.onInput i x; (.inl r.1, r.2) else (.inl none, s)
  | .inr (.inr bq) => let r := onBackdoorConst bq s; (.inr r.1, r.2)

private theorem closeEval_handle_const (C : Finset (Fin 2))
    (q : (Fin 2 × KEMInput) ⊕ RoutedNetQ 2 KEMInput KEMBackQ) (s : KEMState) :
    Machine.closeEval
      (((corruptRouter C ((fkem constKeyGen).toProtocol 2 C)).handle q).run s) =
      PMF.pure (routedConstStep C q s) := by
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · by_cases hi : i ∈ C
    · simp only [routedConstStep, hi, ↓reduceIte]
      erw [corruptRouter_handle_inl_of_mem C _ hi, StateT.run_pure, Machine.closeEval_pure]; rfl
    · simp only [routedConstStep, hi, ↓reduceIte]
      erw [corruptRouter_handle_inl_of_notMem C _ hi]; rfl
  · by_cases hi : i ∈ C
    · simp only [routedConstStep, hi, ↓reduceIte]
      erw [closeEval_corruptRouter_inr_inl_mem C _ hi]
      change (Machine.closeEval (ProbOracleComp.sample (pure (s.onInput i x)))).map _ = _
      erw [ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
    · simp only [routedConstStep, hi, ↓reduceIte]
      exact closeEval_corruptRouter_inr_inl_notMem C ((fkem constKeyGen).toProtocol 2 C) hi x s
  · erw [closeEval_corruptRouter_inr_inr]
    change (Machine.closeEval (ProbOracleComp.sample (s.onBackdoor constKeyGen bq))).map _ = _
    erw [onBackdoor_constKeyGen, ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.pure_map]
    rfl

private theorem eval_exec_const_eq (C : Finset (Fin 2))
    (Z : Environment 2 KEMInput KEMOutput
      (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMOutput KEMBackR)) :
    (exec (fkem constKeyGen).toProtocol (dummyAdversary 2 _ _) C Z 2 []).eval =
      (Machine.closeEval ((corruptRouter C ((fkem constKeyGen).toProtocol 2 C)).runFrom (Z 2 [])
        { secParam := 2, receiverCorrupt := decide ((0 : Fin 2) ∈ C) })).map Prod.fst := by
  rw [exec_dummyAdversary]
  change Machine.closeEval ((corruptRouter C ((fkem constKeyGen).toProtocol 2 C)).link (Z 2 [])) = _
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map]
  erw [ProbComp.eval_pure, PMF.pure_bind]

private theorem step_const {α : Type} (C : Finset (Fin 2))
    (q : (Fin 2 × KEMInput) ⊕ RoutedNetQ 2 KEMInput KEMBackQ)
    (k : _ → KEMProg α) (s : KEMState) :
    Machine.closeEval ((corruptRouter C ((fkem constKeyGen).toProtocol 2 C)).runFrom
      (ProbOracleComp.query q >>= k) s) =
      let r := routedConstStep C q s
      Machine.closeEval ((corruptRouter C ((fkem constKeyGen).toProtocol 2 C)).runFrom
        (k r.1) r.2) := by
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    closeEval_handle_const C q s, PMF.pure_bind]

private def evalConstProg {α : Type} (C : Finset (Fin 2)) (p : KEMProg α) (s : KEMState) :
    Option (α × KEMState) :=
  match p with
  | .pure a => some (a, s)
  | .liftBind (.inl _) _ => none
  | .liftBind (.inr q) cont =>
    let r := routedConstStep C q s
    evalConstProg C (cont r.1) r.2

private theorem closeEval_runFrom_of_evalConstProg {α : Type} (C : Finset (Fin 2))
    (p : KEMProg α) (s : KEMState) {a : α} {s' : KEMState}
    (h : evalConstProg C p s = some (a, s')) :
    Machine.closeEval ((corruptRouter C ((fkem constKeyGen).toProtocol 2 C)).runFrom p s) =
      PMF.pure (a, s') := by
  induction p using OracleComp.induction generalizing s with
  | pure b => cases h; rfl
  | query_bind q cont ih =>
    rcases q with k | q
    · cases h
    · change Machine.closeEval
        ((corruptRouter C ((fkem constKeyGen).toProtocol 2 C)).runFrom
          (ProbOracleComp.query q >>= cont) s) = PMF.pure (a, s')
      rw [step_const C q cont s]
      exact ih _ _ h

private theorem eval_exec_const_true (C : Finset (Fin 2))
    (Z : Environment 2 KEMInput KEMOutput
      (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMOutput KEMBackR))
    (h : (evalConstProg C (Z 2 [])
      { secParam := 2, receiverCorrupt := decide ((0 : Fin 2) ∈ C) }).map Prod.fst = some true) :
    (exec (fkem constKeyGen).toProtocol (dummyAdversary 2 _ _) C Z 2 []).eval = PMF.pure true := by
  cases hev : evalConstProg C (Z 2 [])
      { secParam := 2, receiverCorrupt := decide ((0 : Fin 2) ∈ C) } with
  | none => rw [hev] at h; cases h
  | some p =>
    rw [hev] at h; simp only [Option.map_some, Option.some.injEq] at h
    rw [eval_exec_const_eq, closeEval_runFrom_of_evalConstProg C _ _ hev]
    erw [PMF.pure_map]; rw [h]

/-! ### 1. Concrete `exec` traces across all four static corruption sets -/

private def honestKEMEnv :
    Environment 2 KEMInput KEMOutput
      (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMOutput KEMBackR) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let r0a ← queryAdv (.inr .readPending0)
    let _ ← queryAdv (.inr (.deliverKeyGen [true, false]))
    let pk0 ← queryParty 0 .poll
    let pk0Again ← queryParty 0 .poll
    let _ ← queryParty 1 (.encap [true, false])
    let r1a ← queryAdv (.inr .readPending1)
    let _ ← queryAdv (.inr (.deliverEncap [false, true] [false, false]))
    let enc1 ← queryParty 1 .poll
    let _ ← queryParty 1 (.encap [true, false])
    let _ ← queryAdv (.inr (.deliverEncap [false, true] []))
    let encColl ← queryParty 1 .poll
    let _ ← queryAdv (.inr (.deliverEncap [true, true] []))
    let enc2 ← queryParty 1 .poll
    let _ ← queryParty 0 (.decap [false, true])
    let r0Rec ← queryAdv (.inr .readPending0)
    let _ ← queryAdv (.inr (.deliverDecap (some [false, false])))
    let dec1 ← queryParty 0 .poll
    let _ ← queryParty 0 (.decap [false, false])
    let r0Unk ← queryAdv (.inr .readPending0)
    let _ ← queryAdv (.inr (.deliverDecap (some [true, false])))
    let decUnk ← queryParty 0 .poll
    let _ ← queryParty 1 (.encap [false, false])
    let _ ← queryAdv (.inr (.deliverEncap [true] [false, true]))
    let encWrong ← queryParty 1 .poll
    let _ ← queryParty 0 (.decap [true])
    let r0Wrong ← queryAdv (.inr .readPending0)
    return decide (
      r0a = .inr (.pending0 (some .keyGen)) ∧
      pk0 = some (.publicKey [true, false]) ∧
      pk0Again = none ∧
      r1a = .inr (.pending1 (some [true, false])) ∧
      enc1 = some (.encapped [false, true] [true, true]) ∧
      encColl = none ∧
      enc2 = some (.encapped [true, true] [true, true]) ∧
      r0Rec = .inr (.pending0 (some .decapRecorded)) ∧
      dec1 = some (.key (some [true, true])) ∧
      r0Unk = .inr (.pending0 (some (.decap [false, false]))) ∧
      decUnk = some (.key (some [true, false])) ∧
      encWrong = some (.encapped [true] [false, true]) ∧
      r0Wrong = .inr (.pending0 (some (.decap [true]))))

example :
    (exec (fkem constKeyGen).toProtocol (dummyAdversary 2 _ _) ∅ honestKEMEnv 2 []).eval =
      PMF.pure true :=
  eval_exec_const_true ∅ honestKEMEnv (by decide)

private def corruptReceiverEnv :
    Environment 2 KEMInput KEMOutput
      (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMOutput KEMBackR) :=
  fun _ _ => do
    let _ ← queryAdv (.inl (0, .keyGen))
    let _ ← queryAdv (.inr (.deliverKeyGen [true, false]))
    let pk0 ← queryAdv (.inl (0, .poll))
    let _ ← queryParty 1 (.encap [true, false])
    let _ ← queryAdv (.inr (.deliverEncap [false, true] [false, true]))
    let enc1 ← queryParty 1 .poll
    let _ ← queryAdv (.inl (0, .decap [false, true]))
    let r0 ← queryAdv (.inr .readPending0)
    let _ ← queryAdv (.inr (.deliverDecap (some [true, false])))
    let dec0 ← queryAdv (.inl (0, .poll))
    return decide (
      pk0 = .inl (some (.publicKey [true, false])) ∧
      enc1 = some (.encapped [false, true] [false, true]) ∧
      r0 = .inr (.pending0 (some (.decap [false, true]))) ∧
      dec0 = .inl (some (.key (some [true, false]))))

example :
    (exec (fkem constKeyGen).toProtocol (dummyAdversary 2 _ _) {0} corruptReceiverEnv 2 []).eval =
      PMF.pure true :=
  eval_exec_const_true {0} corruptReceiverEnv (by decide)

private def corruptSenderEnv :
    Environment 2 KEMInput KEMOutput
      (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMOutput KEMBackR) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverKeyGen [true, false]))
    let _ ← queryParty 0 .poll
    let _ ← queryAdv (.inl (1, .encap [true, false]))
    let _ ← queryAdv (.inr (.deliverEncap [false, true] [false, false]))
    let enc1 ← queryAdv (.inl (1, .poll))
    let _ ← queryParty 0 (.decap [false, true])
    let r0 ← queryAdv (.inr .readPending0)
    let _ ← queryAdv (.inr (.deliverDecap none))
    let dec0 ← queryParty 0 .poll
    return decide (
      enc1 = .inl (some (.encapped [false, true] [true, true])) ∧
      r0 = .inr (.pending0 (some .decapRecorded)) ∧
      dec0 = some (.key (some [true, true])))

example :
    (exec (fkem constKeyGen).toProtocol (dummyAdversary 2 _ _) {1} corruptSenderEnv 2 []).eval =
      PMF.pure true :=
  eval_exec_const_true {1} corruptSenderEnv (by decide)

private def bothCorruptEnv :
    Environment 2 KEMInput KEMOutput
      (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMOutput KEMBackR) :=
  fun _ _ => do
    let blocked ← queryParty 0 .keyGen
    let _ ← queryAdv (.inl (0, .keyGen))
    let _ ← queryAdv (.inr (.deliverKeyGen [true]))
    let _ ← queryAdv (.inl (0, .poll))
    let _ ← queryAdv (.inl (1, .encap [true]))
    let _ ← queryAdv (.inr (.deliverEncap [false] [false, true]))
    let enc1 ← queryAdv (.inl (1, .poll))
    return decide (blocked = none ∧ enc1 = .inl (some (.encapped [false] [false, true])))

example :
    (exec (fkem constKeyGen).toProtocol (dummyAdversary 2 _ _) ({0, 1} : Finset (Fin 2))
      bothCorruptEnv 2 []).eval = PMF.pure true :=
  eval_exec_const_true {0, 1} bothCorruptEnv (by decide)

/-! ### 2. Admission boundaries, wrong-role inputs, and dynamic classification timing -/

private def admissionAndTimingEnv :
    Environment 2 KEMInput KEMOutput
      (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMOutput KEMBackR) :=
  fun _ _ => do
    -- Deliveries with nothing pending and wrong-role inputs are no-ops.
    let _ ← queryAdv (.inr (.deliverKeyGen [true]))
    let _ ← queryAdv (.inr (.deliverEncap [false] [true]))
    let _ ← queryAdv (.inr (.deliverDecap (some [true])))
    let w0 ← queryParty 0 (.encap [true])
    let w1a ← queryParty 1 .keyGen
    let w1b ← queryParty 1 (.decap [false])
    -- Pre-registration `encap pk` delivered before `deliverKeyGen pk` gets `kAdv`, not recorded.
    let _ ← queryParty 1 (.encap [true, false])
    let _ ← queryAdv (.inr (.deliverEncap [false, false] [false, true]))
    let preEnc ← queryParty 1 .poll
    -- `deliverDecap` while `keyGen` is pending has no effect; second `keyGen` after reg is dropped.
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverDecap (some [false])))
    let rStillKG ← queryAdv (.inr .readPending0)
    let _ ← queryAdv (.inr (.deliverKeyGen [true, false]))
    let _ ← queryParty 0 .poll
    let _ ← queryParty 0 .keyGen
    let rAfterKG ← queryAdv (.inr .readPending0)
    -- Pre-registration handle `[false, false]` is not recorded even after `pk` matches.
    let _ ← queryParty 0 (.decap [false, false])
    let rPreRec ← queryAdv (.inr .readPending0)
    let _ ← queryAdv (.inr (.deliverDecap (some [false, true])))
    -- `decap c₂` sent while `ready0` is occupied is dropped; `poll` returns `c₁`'s answer.
    let _ ← queryParty 0 (.decap [true, true])
    let pDrop1 ← queryParty 0 .poll
    let pDrop2 ← queryParty 0 .poll
    let rAfterDrop ← queryAdv (.inr .readPending0)
    -- `encap pkB` while `pending1 = some pkA` is dropped (`readPending1` stays `pkA`).
    let _ ← queryParty 1 (.encap [true, false])
    let _ ← queryParty 1 (.encap [false, false])
    let rPend1 ← queryAdv (.inr .readPending1)
    -- Late-binding timing: `decap [true]` shown in clear, then `deliverEncap [true]` records it
    -- before `deliverDecap`, flipping `readPending0` to `decapRecorded` and returning the key.
    let _ ← queryParty 0 (.decap [true])
    let rLateBefore ← queryAdv (.inr .readPending0)
    let _ ← queryAdv (.inr (.deliverEncap [true] [false, false]))
    let _ ← queryParty 1 .poll
    let rLateAfter ← queryAdv (.inr .readPending0)
    let _ ← queryAdv (.inr (.deliverDecap none))
    let pLate ← queryParty 0 .poll
    return decide (
      w0 = none ∧ w1a = none ∧ w1b = none ∧
      preEnc = some (.encapped [false, false] [false, true]) ∧
      rStillKG = .inr (.pending0 (some .keyGen)) ∧
      rAfterKG = .inr (.pending0 none) ∧
      rPreRec = .inr (.pending0 (some (.decap [false, false]))) ∧
      pDrop1 = some (.key (some [false, true])) ∧
      pDrop2 = none ∧
      rAfterDrop = .inr (.pending0 none) ∧
      rPend1 = .inr (.pending1 (some [true, false])) ∧
      rLateBefore = .inr (.pending0 (some (.decap [true]))) ∧
      rLateAfter = .inr (.pending0 (some .decapRecorded)) ∧
      pLate = some (.key (some [true, true])))

example :
    (exec (fkem constKeyGen).toProtocol (dummyAdversary 2 _ _) ∅ admissionAndTimingEnv 2 []).eval =
      PMF.pure true :=
  eval_exec_const_true ∅ admissionAndTimingEnv (by decide)

/-! ### 3. Two-key probabilistic trace with XOR round-trip and deferred-lookup interleaving -/

private theorem step_twoKey_party {α : Type} (i : Fin 2) (x : KEMInput)
    (k : Option KEMOutput → KEMProg α) (s : KEMState) :
    Machine.closeEval ((corruptRouter ∅ ((fkem twoKeySampler).toProtocol 2 ∅)).runFrom
      (queryParty i x >>= k) s) =
      Machine.closeEval ((corruptRouter ∅ ((fkem twoKeySampler).toProtocol 2 ∅)).runFrom
        (k (s.onInput i x).1) (s.onInput i x).2) := by
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty i),
    Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_bind]

private theorem step_twoKey_back_pure {α : Type} (bq : KEMBackQ)
    (k : RoutedNetR KEMOutput KEMBackR → KEMProg α) (s : KEMState) {br : KEMBackR} {s' : KEMState}
    (h : s.onBackdoor twoKeySampler bq = pure (br, s')) :
    Machine.closeEval ((corruptRouter ∅ ((fkem twoKeySampler).toProtocol 2 ∅)).runFrom
      (queryAdv (.inr bq) >>= k) s) =
      Machine.closeEval ((corruptRouter ∅ ((fkem twoKeySampler).toProtocol 2 ∅)).runFrom
        (k (.inr br)) s') := by
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    closeEval_corruptRouter_inr_inr]
  change ((Machine.closeEval (ProbOracleComp.sample (s.onBackdoor twoKeySampler bq))).map _).bind _
    = _
  erw [h, ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_bind]

private theorem step_twoKey_encap {α : Type} {pk c : List Bool} (kAdv : List Bool)
    (cont : RoutedNetR KEMOutput KEMBackR → KEMProg α) (s : KEMState)
    (hHon : s.receiverCorrupt = false) (hpk : s.pk = some pk) (hpend : s.pending1 = some pk)
    (hFresh : s.table.lookup c = none) :
    Machine.closeEval ((corruptRouter ∅ ((fkem twoKeySampler).toProtocol 2 ∅)).runFrom
      (queryAdv (.inr (.deliverEncap c kAdv)) >>= cont) s) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        Machine.closeEval ((corruptRouter ∅ ((fkem twoKeySampler).toProtocol 2 ∅)).runFrom
          (cont (.inr .ack))
          { s with
            pending1 := none, ready1 := some (c, [b, !b]), table := (c, [b, !b]) :: s.table }) := by
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    closeEval_corruptRouter_inr_inr]
  change ((Machine.closeEval
    (ProbOracleComp.sample (s.onBackdoor twoKeySampler (.deliverEncap c kAdv)))).map _).bind _ = _
  rw [Machine.closeEval_sample,
    fkem_deliverEncap_honest_eval twoKeySampler hHon hpk hpend hFresh kAdv]
  simp only [twoKeySampler, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp,
    Function.comp_def]
  erw [PMF.map_comp, PMF.bind_map]; rfl

private def twoKeyDistinguishEnv :
    Environment 2 KEMInput KEMOutput
      (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMOutput KEMBackR) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverKeyGen [true]))
    let _ ← queryParty 0 .poll
    let _ ← queryParty 1 (.encap [true])
    let _ ← queryAdv (.inr (.deliverEncap [false] [false, false]))
    let enc1 ← queryParty 1 .poll
    -- Start `decap [false]`, deliver deferred `decapTable [false]`, and interleave a second
    -- encapsulation `[true]` before polling party `0`.
    let _ ← queryParty 0 (.decap [false])
    let _ ← queryAdv (.inr (.deliverDecap none))
    let _ ← queryParty 1 (.encap [true])
    let _ ← queryAdv (.inr (.deliverEncap [true] [false, false]))
    let enc2 ← queryParty 1 .poll
    let dec1 ← queryParty 0 .poll
    let _ ← queryParty 0 (.decap [true])
    let _ ← queryAdv (.inr (.deliverDecap none))
    let dec2 ← queryParty 0 .poll
    match enc1, enc2, dec1, dec2 with
    | some (.encapped _ k₁), some (.encapped _ k₂),
      some (.key (some k₁')), some (.key (some k₂')) =>
      let msg : List Bool := [true, false]
      let ct : List Bool := List.zipWith xor k₁ msg
      let wrongKey : List Bool := k₁'.map (!·)
      return decide (
        k₁' = k₁ ∧ k₂' = k₂ ∧
        List.zipWith xor k₁' ct = msg ∧
        List.zipWith xor wrongKey ct ≠ msg)
    | _, _, _, _ => return false

example :
    (exec (fkem twoKeySampler).toProtocol (dummyAdversary 2 _ _) ∅ twoKeyDistinguishEnv 2 []).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary]
  change (Machine.closeEval ((corruptRouter ∅ ((fkem twoKeySampler).toProtocol 2 ∅)).link
    (twoKeyDistinguishEnv 2 []))) = PMF.pure true
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map]
  erw [ProbComp.eval_pure, PMF.pure_bind]
  dsimp only [twoKeyDistinguishEnv]
  rw [step_twoKey_party, step_twoKey_back_pure _ _ _ rfl, step_twoKey_party, step_twoKey_party]
  rw [step_twoKey_encap _ _ _ rfl rfl rfl rfl, PMF.map_bind]
  trans ((PMF.uniformOfFintype Bool).bind fun _ => PMF.pure true)
  · congr 1 with b₁ : 1
    rw [step_twoKey_party, step_twoKey_party, step_twoKey_back_pure _ _ _ rfl, step_twoKey_party]
    rw [step_twoKey_encap _ _ _ rfl rfl rfl rfl, PMF.map_bind]
    trans ((PMF.uniformOfFintype Bool).bind fun _ => PMF.pure true)
    · congr 1 with b₂ : 1
      rw [step_twoKey_party, step_twoKey_party, step_twoKey_party,
        step_twoKey_back_pure _ _ _ rfl, step_twoKey_party]
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      cases b₁ <;> cases b₂ <;> rfl
    · simp only [PMF.bind_const]
  · simp only [PMF.bind_const]

/-! ### 4. Uniform-key law, agreement, and single-call backdoor reply independence -/

example :
    let pk : List Bool := [true, false]
    let c : List Bool := [false, true]
    let s : KEMState :=
      { secParam := 2, receiverCorrupt := false, pk := some pk, pending1 := some pk }
    ((s.onBackdoor (fun κ => BitString.uniformBits κ) (.deliverEncap c [false, false])).eval).map
      (fun r => (r.2.onInput 1 .poll).1) =
      (BitString.uniformList 2).map (fun k => some (.encapped c k)) :=
  fkemUniform_honest_key_uniform id rfl rfl rfl rfl [false, false]

example :
    let pk : List Bool := [true, false]
    let c : List Bool := [false, true]
    let s : KEMState :=
      { secParam := 2, receiverCorrupt := false, pk := some pk, pending1 := some pk }
    let r₁ : KEMBackR × KEMState :=
      (.ack, { s with
        pending1 := none, ready1 := some (c, [false, true]), table := [(c, [false, true])] })
    ∃ k ∈ (twoKeySampler 2).eval.support,
      (r₁.2.onInput 1 .poll).1 = some (.encapped c k) ∧
      let s₁ : KEMState := r₁.2
      let sDec := ({ s₁ with ready1 := none }.onInput 0 (.decap c)).2
      (sDec.onBackdoor twoKeySampler .readPending0).eval =
        PMF.pure (.pending0 (some .decapRecorded), sDec) ∧
      (sDec.onBackdoor twoKeySampler (.deliverDecap (some [true, true]))).eval.map
        (fun r => (r.2.onInput 0 .poll).1) = PMF.pure (some (.key (some k))) := by
  have hr₁ : ((.ack,
      { secParam := 2, receiverCorrupt := false, pk := some [true, false],
        ready1 := some ([false, true], [false, true]),
        table := [([false, true], [false, true])] }) : KEMBackR × KEMState) ∈
      (({ secParam := 2, receiverCorrupt := false, pk := some [true, false],
          pending1 := some [true, false] } : KEMState).onBackdoor twoKeySampler
        (.deliverEncap [false, true] [true, true])).eval.support := by
    rw [fkem_deliverEncap_honest_eval twoKeySampler rfl rfl rfl rfl [true, true],
      PMF.mem_support_map_iff]
    refine ⟨[false, true], ?_, rfl⟩
    simp only [twoKeySampler, ProbComp.eval_map, ProbComp.eval_uniform, PMF.mem_support_map_iff]
    exact ⟨false, by simp, rfl⟩
  have hrun : ((some (.encapped [false, true] [false, true]),
      { secParam := 2, receiverCorrupt := false, pk := some [true, false],
        ready1 := none, table := [([false, true], [false, true])] }) :
      Option KEMOutput × KEMState) ∈
      (Machine.closeEval
        ((corruptRouter ∅ ((fkem twoKeySampler).toProtocol 2 ∅)).runFrom
          (queryParty 1 .poll : KEMProg (Option KEMOutput))
          { secParam := 2, receiverCorrupt := false, pk := some [true, false],
            ready1 := some ([false, true], [false, true]),
            table := [([false, true], [false, true])] })).support := by
    erw [Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty _),
      Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff]
    rfl
  exact fkem_honest_encap_decap_agreement twoKeySampler 2 ∅ rfl rfl rfl rfl [true, true] hr₁
    (queryParty 1 .poll) hrun rfl rfl (some [true, true])

example (q : KEMBackQ) :
    let s₁ : KEMState :=
      { secParam := 2, receiverCorrupt := false, pk := some [true],
        pending0 := some (.decap [false]), ready1 := some ([false], [true, false]),
        table := [([false], [true, false])] }
    let s₂ : KEMState :=
      { secParam := 2, receiverCorrupt := false, pk := some [true],
        pending0 := some (.decap [false]), ready1 := some ([false], [false, true]),
        table := [([false], [false, true])] }
    (s₁.onBackdoor (fun κ => BitString.uniformBits κ) q).eval.map Prod.fst =
      (s₂.onBackdoor (fun κ => BitString.uniformBits κ) q).eval.map Prod.fst :=
  fkem_onBackdoor_reply_indep_of_keys _
    (s₁ := {
      secParam := 2, receiverCorrupt := false, pk := some [true],
      pending0 := some (.decap [false]), ready1 := some ([false], [true, false]),
      table := [([false], [true, false])] })
    (s₂ := {
      secParam := 2, receiverCorrupt := false, pk := some [true],
      pending0 := some (.decap [false]), ready1 := some ([false], [false, true]),
      table := [([false], [false, true])] })
    rfl rfl rfl (fun c => by dsimp only; simp only [List.lookup_cons]; cases c == [false] <;> rfl) q

section ConcreteKEM

open Cslib.Crypto
open scoped NNReal

private abbrev mkIdeal {In Out BackQ BackR S : Type}
    (init : ℕ → Finset (Fin 2) → ProbComp S)
    (onIn : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBack : BackQ → StateT S ProbComp BackR) :
    IdealFunctionality 2 In Out BackQ BackR :=
  { State := S, init := init, onInput := onIn, onBackdoor := onBack }

private abbrev dummyLiftState (In Out BackQ BackR : Type) (κ : ℕ) : Type :=
  (@liftAdversary 2 In Out (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)
    (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)
    (dummyAdversary 2 (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR) κ ∅)).State

private noncomputable def dummyExecOracle {In Out BackQ BackR S : Type}
    (init : ℕ → Finset (Fin 2) → ProbComp S)
    (onIn : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBack : BackQ → StateT S ProbComp BackR) (κ : ℕ) :
    ∀ q : Fin 2 × In ⊕ RoutedNetQ 2 In BackQ, dummyLiftState In Out BackQ BackR κ × S →
      PMF (execSpec 2 In Out (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR) q ×
        (dummyLiftState In Out BackQ BackR κ × S)) :=
  fun q st =>
    Machine.closeEval (((execMachine (mkIdeal init onIn onBack).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)) κ ∅).handle q).run st)

private theorem closeEval_dummyExec_runFrom {In Out BackQ BackR S α : Type}
    (init : ℕ → Finset (Fin 2) → ProbComp S)
    (onIn : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBack : BackQ → StateT S ProbComp BackR) (κ : ℕ)
    (p : ProbOracleComp (execSpec 2 In Out (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)) α)
    (st : (execMachine (mkIdeal init onIn onBack).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)) κ ∅).State) :
    Machine.closeEval ((execMachine (mkIdeal init onIn onBack).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)) κ ∅).runFrom p st) =
      ProbOracleComp.runWith (dummyExecOracle init onIn onBack κ) p st :=
  Machine.closeEval_runFrom (execMachine (mkIdeal init onIn onBack).toProtocol
    (dummyAdversary 2 (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)) κ ∅) p st

private theorem runWith_dummyExec_party {In Out BackQ BackR S α : Type}
    (init : ℕ → Finset (Fin 2) → ProbComp S)
    (onIn : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBack : BackQ → StateT S ProbComp BackR) (κ : ℕ) (i : Fin 2) (x : In)
    (k : Option Out → ProbOracleComp
      (execSpec 2 In Out (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)) α)
    (sA : dummyLiftState In Out BackQ BackR κ) (sF : S) :
    ProbOracleComp.runWith (dummyExecOracle init onIn onBack κ) (queryParty i x >>= k) (sA, sF) =
      ((onIn i x).run sF).eval.bind fun p =>
        ProbOracleComp.runWith (dummyExecOracle init onIn onBack κ) (k p.1) (sA, p.2) := by
  let F := mkIdeal init onIn onBack
  dsimp only [queryParty]
  have h1 := ProbOracleComp.runWith_bind (dummyExecOracle init onIn onBack κ)
    (ProbOracleComp.query (.inl (i, x))) k (sA, sF)
  have h2 := ProbOracleComp.runWith_query (dummyExecOracle init onIn onBack κ)
    (.inl (i, x)) (sA, sF)
  have h3 := closeEval_execMachine_ideal_inl_of_notMem F (dummyAdversary 2 _ _) κ
    (Finset.notMem_empty i) x (sA, sF)
  exact h1.trans (Eq.trans (congrArg (PMF.bind · _) (h2.trans h3)) (PMF.bind_map _ _ _))

private theorem runWith_dummyExec_inr {In Out BackQ BackR S α : Type}
    (init : ℕ → Finset (Fin 2) → ProbComp S)
    (onIn : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBack : BackQ → StateT S ProbComp BackR) (κ : ℕ) (bq : BackQ)
    (k : RoutedNetR Out BackR → ProbOracleComp
      (execSpec 2 In Out (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)) α)
    (sA : dummyLiftState In Out BackQ BackR κ) (sF : S) :
    ProbOracleComp.runWith (dummyExecOracle init onIn onBack κ)
        (queryAdv (.inr bq) >>= k) (sA, sF) =
      ((onBack bq).run sF).eval.bind fun p =>
        ProbOracleComp.runWith (dummyExecOracle init onIn onBack κ) (k (.inr p.1)) (sA, p.2) := by
  let F := mkIdeal init onIn onBack
  dsimp only [queryAdv]
  have h1 := ProbOracleComp.runWith_bind (dummyExecOracle init onIn onBack κ)
    (ProbOracleComp.query (.inr (.inr bq))) k (sA, sF)
  have h2 := ProbOracleComp.runWith_query (dummyExecOracle init onIn onBack κ)
    (.inr (.inr bq)) (sA, sF)
  have h3 := closeEval_execMachine_ideal_inr F (dummyAdversary 2 _ _) κ ∅ (.inr bq) sA sF
  have hid : ((dummyAdversary 2 (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR) κ ∅).handle
      (.inr bq)).run sA =
      (fun a => (a, (sA : (dummyAdversary 2 (RoutedNetQ 2 In BackQ)
        (RoutedNetR Out BackR) κ ∅).State))) <$> ProbOracleComp.query (.inr bq) := rfl
  have hmap := ProbOracleComp.runWith_map (idealNetOracle F ∅)
    (fun a => (a, (sA : (dummyAdversary 2 (RoutedNetQ 2 In BackQ)
      (RoutedNetR Out BackR) κ ∅).State)))
    (ProbOracleComp.query (.inr bq)) sF
  have hq := ProbOracleComp.runWith_query (idealNetOracle F ∅) (.inr bq) sF
  have hi := idealNetOracle_inr F ∅ bq sF
  have h4 : ProbOracleComp.runWith (idealNetOracle F ∅)
      (((dummyAdversary 2 (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR) κ ∅).handle
        (.inr bq)).run sA) sF =
      ((F.onBackdoor bq).run sF).eval.map fun p => ((Sum.inr p.1, sA), p.2) :=
    (congrArg (ProbOracleComp.runWith (idealNetOracle F ∅) · sF) hid).trans
      (hmap.trans (Eq.trans (congrArg (PMF.map _) (hq.trans hi)) (PMF.map_comp _ _ _)))
  have h34 := (h3.trans (congrArg (PMF.map _) h4)).trans (PMF.map_comp _ _ _)
  exact h1.trans (Eq.trans (congrArg (PMF.bind · _) (h2.trans h34)) (PMF.bind_map _ _ _))

private noncomputable def corruptRouterOracle {In Out BackQ BackR S : Type}
    (init : ℕ → Finset (Fin 2) → ProbComp S)
    (onIn : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBack : BackQ → StateT S ProbComp BackR) (κ : ℕ) (C : Finset (Fin 2)) :
    ∀ q : Fin 2 × In ⊕ RoutedNetQ 2 In BackQ, S →
      PMF (execSpec 2 In Out (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR) q × S) :=
  fun q s =>
    Machine.closeEval (((corruptRouter C ((mkIdeal init onIn onBack).toProtocol κ C)).handle
      q).run s)

private theorem closeEval_corruptRouter_runFrom {In Out BackQ BackR S α : Type}
    (init : ℕ → Finset (Fin 2) → ProbComp S)
    (onIn : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBack : BackQ → StateT S ProbComp BackR) (κ : ℕ) (C : Finset (Fin 2))
    (p : ProbOracleComp (execSpec 2 In Out (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)) α)
    (st : (corruptRouter C ((mkIdeal init onIn onBack).toProtocol κ C)).State) :
    Machine.closeEval ((corruptRouter C ((mkIdeal init onIn onBack).toProtocol κ C)).runFrom
        p st) =
      ProbOracleComp.runWith (corruptRouterOracle init onIn onBack κ C) p st :=
  Machine.closeEval_runFrom _ p st

private theorem runWith_corruptRouter_party {In Out BackQ BackR S α : Type}
    (init : ℕ → Finset (Fin 2) → ProbComp S)
    (onIn : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBack : BackQ → StateT S ProbComp BackR) (κ : ℕ) {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : In)
    (k : Option Out →
      ProbOracleComp (execSpec 2 In Out (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)) α)
    (sF : S) :
    ProbOracleComp.runWith (corruptRouterOracle init onIn onBack κ C) (queryParty i x >>= k) sF =
      ((onIn i x).run sF).eval.bind fun p =>
        ProbOracleComp.runWith (corruptRouterOracle init onIn onBack κ C) (k p.1) p.2 := by
  let F := mkIdeal init onIn onBack
  dsimp only [queryParty]
  have h1 := ProbOracleComp.runWith_bind (corruptRouterOracle init onIn onBack κ C)
    (ProbOracleComp.query (.inl (i, x))) k sF
  have h2 := ProbOracleComp.runWith_query (corruptRouterOracle init onIn onBack κ C)
    (.inl (i, x)) sF
  have h3 : Machine.closeEval (((corruptRouter C (F.toProtocol κ C)).handle (.inl (i, x))).run sF) =
      ((F.onInput i x).run sF).eval := by
    rw [corruptRouter_handle_inl_of_notMem C (F.toProtocol κ C) hi x]
    exact closeEval_toProtocol_inl F κ C i x sF
  exact h1.trans (congrArg (PMF.bind · _) (h2.trans h3))

private theorem runWith_corruptRouter_routed {In Out BackQ BackR S α : Type}
    (init : ℕ → Finset (Fin 2) → ProbComp S)
    (onIn : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBack : BackQ → StateT S ProbComp BackR) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 In BackQ)
    (k : RoutedNetR Out BackR →
      ProbOracleComp (execSpec 2 In Out (RoutedNetQ 2 In BackQ) (RoutedNetR Out BackR)) α)
    (sF : S) :
    ProbOracleComp.runWith (corruptRouterOracle init onIn onBack κ C) (queryAdv q >>= k) sF =
      (((mkIdeal init onIn onBack).routedStep C q).run sF).eval.bind fun p =>
        ProbOracleComp.runWith (corruptRouterOracle init onIn onBack κ C) (k p.1) p.2 := by
  let F := mkIdeal init onIn onBack
  dsimp only [queryAdv]
  have h1 := ProbOracleComp.runWith_bind (corruptRouterOracle init onIn onBack κ C)
    (ProbOracleComp.query (.inr q)) k sF
  have h2 := ProbOracleComp.runWith_query (corruptRouterOracle init onIn onBack κ C)
    (.inr q) sF
  have h3 : Machine.closeEval (((corruptRouter C (F.toProtocol κ C)).handle (.inr q)).run sF) =
      ((F.routedStep C q).run sF).eval :=
    (congrArg Machine.closeEval (F.routedStep_eq_corruptRouter κ C q sF)).trans
      (Machine.closeEval_sample ((F.routedStep C q).run sF))
  exact h1.trans (congrArg (PMF.bind · _) (h2.trans h3))

private def kemTestInit : ℕ → Finset (Fin 2) → ProbComp KEMState :=
  fun κ C => pure { secParam := κ, receiverCorrupt := decide ((0 : Fin 2) ∈ C) }

private def kemTestOnIn : Fin 2 → KEMInput → StateT KEMState ProbComp (Option KEMOutput) :=
  fun i x s => pure (s.onInput i x)

private def kemHiddenTestOnIn :
    Fin 2 → KEMInput → StateT KEMState ProbComp (Option KEMHiddenOutput) :=
  fun i x s => pure ((s.onInput i x).1.map KEMOutput.mask, (s.onInput i x).2)

private def kemTestOnBack (sampleKey : ℕ → ProbComp (List Bool)) :
    KEMBackQ → StateT KEMState ProbComp KEMBackR :=
  fun q s => s.onBackdoor sampleKey q

private def kemLeakyTestOnBack (sampleKey : ℕ → ProbComp (List Bool)) :
    Option KEMBackQ → StateT KEMState ProbComp KEMBackR :=
  fun q s => match q with
    | some bq => KEMState.onBackdoor sampleKey bq s
    | none => pure (.pending1 (s.table.head?.map Prod.snd), s)

private theorem kemTestOnIn_apply (i : Fin 2) (x : KEMInput) (s : KEMState) :
    kemTestOnIn i x s = pure (s.onInput i x) := rfl

private theorem kemTestOnIn_run (i : Fin 2) (x : KEMInput) (s : KEMState) :
    (kemTestOnIn i x).run s = pure (s.onInput i x) := rfl

private theorem kemHiddenTestOnIn_run (i : Fin 2) (x : KEMInput) (s : KEMState) :
    (kemHiddenTestOnIn i x).run s =
      pure ((s.onInput i x).1.map KEMOutput.mask, (s.onInput i x).2) := rfl

private theorem kemTestOnBack_apply (sampleKey : ℕ → ProbComp (List Bool))
    (q : KEMBackQ) (s : KEMState) :
    kemTestOnBack sampleKey q s = s.onBackdoor sampleKey q := rfl

private theorem kemTestOnBack_run (sampleKey : ℕ → ProbComp (List Bool))
    (q : KEMBackQ) (s : KEMState) :
    (kemTestOnBack sampleKey q).run s = s.onBackdoor sampleKey q := rfl

private theorem pmf_bind_congr_on_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ha]

private theorem kemLeakyTestOnBack_some_run (sampleKey : ℕ → ProbComp (List Bool))
    (bq : KEMBackQ) (s : KEMState) :
    (kemLeakyTestOnBack sampleKey (some bq)).run s = s.onBackdoor sampleKey bq := rfl

private theorem kemLeakyTestOnBack_none_run (sampleKey : ℕ → ProbComp (List Bool))
    (s : KEMState) :
    (kemLeakyTestOnBack sampleKey none).run s =
      pure (.pending1 (s.table.head?.map Prod.snd), s) := rfl

private def adaptiveChallengeEnv :
    KEMChallengeEnv (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMHiddenOutput KEMBackR) where
  choose _ _ := do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverKeyGen [false]))
    let _ ← queryParty 0 .poll
    let _ ← queryParty 1 (.encap [false])
    let _ ← queryAdv (.inr (.deliverEncap [false] []))
    let out1 ← queryParty 1 .poll
    pure (if out1 == some (KEMOutput.mask (.encapped [false] [])) then [false] else [])
  distinguish _ _ kChal? := do
    let _ ← queryParty 0 (.decap [false])
    let _ ← queryAdv (.inr (.deliverDecap none))
    let out0 ← queryParty 0 .poll
    let okMask := decide (out0 == some (KEMOutput.mask (.key (some []))))
    let okLen := match kChal? with | some k => decide (k.length == 2) | none => false
    pure (okMask && okLen)

private def adaptiveChallengeState (κ : ℕ) (k : List Bool) : KEMState :=
  { secParam := κ
    receiverCorrupt := false
    pk := some [false]
    table := [([false], k)] }

private theorem adaptiveChallengeEnv_phase1 (uSample : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    let A := dummyAdversary 2 (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMHiddenOutput KEMBackR)
    let sA : dummyLiftState KEMInput KEMHiddenOutput KEMBackQ KEMBackR κ := PUnit.unit
    Machine.closeEval ((execMachine (kemHiddenFunctionality uSample).toProtocol A κ ∅).runFrom
        (adaptiveChallengeEnv.choose κ []) (sA, { secParam := κ, receiverCorrupt := false })) =
      (uSample κ).eval.map (fun k => (([false], sA, adaptiveChallengeState κ k) :
        List Bool × (execMachine (kemHiddenFunctionality uSample).toProtocol A κ ∅).State)) := by
  intro A sA
  dsimp only [adaptiveChallengeEnv, kemHiddenFunctionality, fkem]
  refine Eq.trans (closeEval_dummyExec_runFrom kemTestInit kemHiddenTestOnIn
    (kemTestOnBack uSample) κ _ (sA, { secParam := κ, receiverCorrupt := false })) ?_
  refine Eq.trans (runWith_dummyExec_party kemTestInit kemHiddenTestOnIn
    (kemTestOnBack uSample) κ 0 .keyGen _ sA { secParam := κ, receiverCorrupt := false }) ?_
  simp only [kemHiddenTestOnIn_run, ProbComp.eval_pure, PMF.pure_bind,
    KEMState.onInput, ↓reduceIte, Option.isNone_none, Bool.true_and]
  rw [runWith_dummyExec_inr]
  simp only [kemTestOnBack_run, ProbComp.eval_pure, PMF.pure_bind,
    KEMState.onBackdoor, Option.isNone_none, Bool.true_and, BEq.refl, ↓reduceIte]
  rw [runWith_dummyExec_party]
  simp only [kemHiddenTestOnIn_run, ProbComp.eval_pure, PMF.pure_bind,
    KEMState.onInput, ↓reduceIte]
  rw [runWith_dummyExec_party]
  simp only [kemHiddenTestOnIn_run, ProbComp.eval_pure, PMF.pure_bind,
    KEMState.onInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
    Option.isNone_none, Bool.true_and]
  rw [runWith_dummyExec_inr]
  simp only [kemTestOnBack_run, ProbComp.eval_bind, ProbComp.eval_pure,
    KEMState.onBackdoor, Bool.not_false, Bool.true_and, beq_self_eq_true, ↓reduceIte,
    List.lookup_nil, Option.isSome_none, Bool.false_eq_true, PMF.pure_bind, PMF.bind_bind]
  refine (congrArg (PMF.bind (uSample κ).eval) (funext fun k => ?_)).trans
    (PMF.bind_pure_comp _ _).symm
  rw [runWith_dummyExec_party]
  simp only [kemHiddenTestOnIn_run, ProbComp.eval_pure, PMF.pure_bind,
    KEMState.onInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
    Option.map_some, KEMOutput.mask, BEq.refl, ↓reduceIte, ProbOracleComp.runWith_pure,
    adaptiveChallengeState]
  rfl

example (κ : ℕ) :
    let uSample : ℕ → ProbComp (List Bool) := fun _ => BitString.uniformBits 2
    Game.succProbability
        (kemChallengeGame uSample false (dummyAdversary 2 _ _) [] adaptiveChallengeEnv κ) = 1 ∧
      Game.succProbability
        (kemChallengeGame uSample true (dummyAdversary 2 _ _) [] adaptiveChallengeEnv κ) = 1 := by
  intro uSample
  let A := dummyAdversary 2 (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMHiddenOutput KEMBackR)
  let sA : dummyLiftState KEMInput KEMHiddenOutput KEMBackQ KEMBackR κ := PUnit.unit
  have hfalse : kemChallengeGame uSample false A [] adaptiveChallengeEnv κ = PMF.pure true := by
    have h0 : ∀ f : (execMachine (kemHiddenFunctionality uSample).toProtocol A κ ∅).State →
          PMF Bool,
        ((execMachine (kemHiddenFunctionality uSample).toProtocol A κ ∅).init.eval).bind f =
          f (sA, { secParam := κ, receiverCorrupt := false }) := by
      intro f
      simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, A, sA,
        dummyAdversary, Machine.id, kemHiddenFunctionality, fkem, IdealFunctionality.toProtocol,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      exact PMF.pure_bind _ _
    dsimp only [kemChallengeGame]
    refine (h0 _).trans ?_
    rw [adaptiveChallengeEnv_phase1 uSample κ, PMF.bind_map]
    refine (pmf_bind_congr_on_support (uSample κ).eval _ (fun _ => PMF.pure true)
      fun k hk => ?_).trans (PMF.bind_const _ _)
    simp only [Function.comp_apply, adaptiveChallengeState, List.lookup_cons, beq_self_eq_true,
      ↓reduceIte, Bool.false_eq_true, PMF.pure_bind]
    dsimp only [adaptiveChallengeEnv, kemHiddenFunctionality, fkem]
    refine Eq.trans (congrArg (PMF.map (@Prod.fst Bool (dummyLiftState KEMInput KEMHiddenOutput
        KEMBackQ KEMBackR κ × KEMState)))
      (closeEval_dummyExec_runFrom kemTestInit kemHiddenTestOnIn (kemTestOnBack uSample) κ _
        (sA, adaptiveChallengeState κ k))) ?_
    refine Eq.trans (congrArg (PMF.map (@Prod.fst Bool (dummyLiftState KEMInput KEMHiddenOutput
        KEMBackQ KEMBackR κ × KEMState)))
      (runWith_dummyExec_party kemTestInit kemHiddenTestOnIn (kemTestOnBack uSample) κ 0
        (.decap [false]) _ sA (adaptiveChallengeState κ k))) ?_
    simp only [adaptiveChallengeState, kemHiddenTestOnIn_run, ProbComp.eval_pure, PMF.pure_bind,
      KEMState.onInput, ↓reduceIte, Option.isSome_some, Option.isNone_none, Bool.true_and]
    rw [runWith_dummyExec_inr]
    simp only [kemTestOnBack_run, ProbComp.eval_pure, PMF.pure_bind,
      KEMState.onBackdoor, Bool.not_false, List.lookup_cons, beq_self_eq_true, ↓reduceIte,
      Option.isSome_some, Bool.true_and]
    rw [runWith_dummyExec_party]
    simp only [kemHiddenTestOnIn_run, ProbComp.eval_pure, PMF.pure_bind,
      KEMState.onInput, ↓reduceIte, KEMReady0.resolve, List.lookup_cons, beq_self_eq_true,
      KEMOutput.mask, ProbOracleComp.runWith_pure, PMF.pure_map]
    have hlen : k.length = 2 := by
      have hk' : k ∈ (BitString.uniformList 2).support := by
        simpa [uSample, BitString.eval_uniformBits] using hk
      exact BitString.length_of_mem_support_uniformList hk'
    simp [KEMOutput.mask, hlen]
  have htrue : kemChallengeGame uSample true A [] adaptiveChallengeEnv κ = PMF.pure true := by
    rw [← kemChallengeGame_eq uSample A [] adaptiveChallengeEnv κ, hfalse]
  rw [hfalse, htrue]
  simp [Game.succProbability]

example (κ : ℕ) (G : ℕ → List Bool →
    ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput (RoutedNetQ 2 KEMInput KEMBackQ)
      (RoutedNetR KEMHiddenOutput KEMBackR)) (List Bool × List Bool)) :
    let u2 : ℕ → ProbComp (List Bool) := fun _ => BitString.uniformBits 2
    let u3 : ℕ → ProbComp (List Bool) := fun _ => BitString.uniformBits 3
    Game.succProbability (kemGuessGame u2 (dummyAdversary 2 _ _) [] G κ) ≤
      Game.succProbability (kemGuessGame u2 (dummyAdversary 2 _ _) []
        (kemConstGuessAttack [false, false]) κ) ∧
    Game.succProbability (kemGuessGame u3 (dummyAdversary 2 _ _) [] G κ) <
      Game.succProbability (kemGuessGame u2 (dummyAdversary 2 _ _) []
        (kemConstGuessAttack [false, false]) κ) := by
  intro u2 u3
  have heq : Game.succProbability (kemGuessGame u2 (dummyAdversary 2 _ _) []
      (kemConstGuessAttack [false, false]) κ) = ((2 : ℝ≥0) ^ 2)⁻¹ := by
    rw [succProbability_kemConstGuessAttack_eq, BitString.eval_uniformBits, BitString.uniformList,
      PMF.map_apply, tsum_eq_single (fun _ : Fin 2 => false)]
    · simp [PMF.uniformOfFintype_apply, ENNReal.toNNReal_ofNat]
      norm_num
    · intro v hv
      simp only [ite_eq_right_iff]
      intro hveq
      exfalso
      apply hv
      ext i
      fin_cases i <;> simp_all [List.ofFn_succ]
  have h2 : Game.succProbability (kemGuessGame u2 (dummyAdversary 2 _ _) [] G κ) ≤
      ((2 : ℝ≥0) ^ 2)⁻¹ :=
    succProbability_kemGuessGame_uniform_le (fun _ => 2) (dummyAdversary 2 _ _) [] G κ
  have h3 : Game.succProbability (kemGuessGame u3 (dummyAdversary 2 _ _) [] G κ) ≤
      ((2 : ℝ≥0) ^ 3)⁻¹ := by
    refine succProbability_kemGuessGame_le u3 (fun _ => ((2 : ℝ≥0) ^ 3)⁻¹) (fun _ k => ?_)
      (dummyAdversary 2 _ _) [] G κ
    rw [BitString.eval_uniformBits]
    exact (BitString.uniformList_apply_le 3 k).trans_eq (by norm_num)
  rw [heq]
  refine ⟨h2, lt_of_le_of_lt h3 (by norm_num)⟩

private noncomputable def concreteCorruptReceiverEnv :
    ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMOutput (RoutedNetQ 2 KEMInput KEMBackQ)
        (RoutedNetR KEMOutput KEMBackR)) Bool :=
  fun _ _ => do
    let _ ← queryAdv (.inl (0, .keyGen))
    let _ ← queryAdv (.inr (.deliverKeyGen [false]))
    let _ ← queryParty 1 (.encap [false])
    let _ ← queryAdv (.inr (.deliverEncap [false] [true, true]))
    let out1 ← queryParty 1 .poll
    pure (decide (out1 == some (.encapped [false] [true, true])))

example (κ : ℕ) :
    Game.succProbability (exec (fkemUniform 2).toProtocol (dummyAdversary 2 _ _)
      ({0} : Finset (Fin 2)) concreteCorruptReceiverEnv κ []).eval = 1 ∧
    ((2 : ℝ≥0) ^ 2)⁻¹ < Game.succProbability (exec (fkemUniform 2).toProtocol
      (dummyAdversary 2 _ _) ({0} : Finset (Fin 2)) concreteCorruptReceiverEnv κ []).eval := by
  have hex : (exec (fkemUniform 2).toProtocol (dummyAdversary 2 _ _)
      ({0} : Finset (Fin 2)) concreteCorruptReceiverEnv κ []).eval = PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    have hs0 : ((0 : Fin 2) ∈ ({0} : Finset (Fin 2))) := Finset.mem_singleton_self 0
    have hs1 : ((1 : Fin 2) ∉ ({0} : Finset (Fin 2))) := by decide
    have h0 : ∀ f : (corruptRouter ({0} : Finset (Fin 2))
          ((fkemUniform 2).toProtocol κ {0})).State → PMF Bool,
        ((corruptRouter ({0} : Finset (Fin 2))
          ((fkemUniform 2).toProtocol κ {0})).init.eval).bind f =
          f { secParam := κ, receiverCorrupt := true } := by
      intro f
      simp only [corruptRouter, fkemUniform, fkem, IdealFunctionality.toProtocol,
        ProbComp.eval_pure, hs0, decide_true]
      exact PMF.pure_bind _ _
    refine (h0 _).trans ?_
    dsimp only [concreteCorruptReceiverEnv]
    change PMF.map (@Prod.fst Bool KEMState) (Machine.closeEval ((corruptRouter {0}
      ((mkIdeal kemTestInit kemTestOnIn
        (kemTestOnBack (fun _ => BitString.uniformBits 2))).toProtocol κ {0})).runFrom _ _)) = _
    refine Eq.trans (congrArg (PMF.map (@Prod.fst Bool KEMState))
      (closeEval_corruptRouter_runFrom kemTestInit kemTestOnIn
        (kemTestOnBack (fun _ => BitString.uniformBits 2)) κ {0} _ _)) ?_
    refine Eq.trans (congrArg (PMF.map (@Prod.fst Bool KEMState))
      (runWith_corruptRouter_routed kemTestInit kemTestOnIn
        (kemTestOnBack (fun _ => BitString.uniformBits 2)) κ {0} (.inl (0, .keyGen)) _
        { secParam := κ, receiverCorrupt := true })) ?_
    rw [IdealFunctionality.routedStep, routeNet_inl]
    simp only [hs0, ↓reduceIte, Functor.map, StateT.map, StateT.run, kemTestOnIn_apply,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, KEMState.onInput, Option.isNone_none,
      Bool.true_and]
    rw [runWith_corruptRouter_routed]
    rw [IdealFunctionality.routedStep, routeNet_inr]
    simp only [Functor.map, StateT.map, StateT.run, kemTestOnBack_apply, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, KEMState.onBackdoor, Option.isNone_none, Bool.true_and,
      BEq.refl, ↓reduceIte]
    rw [runWith_corruptRouter_party _ _ _ _ hs1]
    simp only [kemTestOnIn_run, ProbComp.eval_pure, PMF.pure_bind, KEMState.onInput,
      show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, Option.isNone_none, Bool.true_and]
    rw [runWith_corruptRouter_routed]
    rw [IdealFunctionality.routedStep, routeNet_inr]
    simp only [Functor.map, StateT.map, StateT.run, kemTestOnBack_apply, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, KEMState.onBackdoor, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    rw [runWith_corruptRouter_party _ _ _ _ hs1]
    simp only [kemTestOnIn_run, ProbComp.eval_pure, PMF.pure_bind, KEMState.onInput,
      show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, ProbOracleComp.runWith_pure,
      PMF.pure_map, BEq.refl, decide_true]
  rw [hex]
  simp [Game.succProbability]
  norm_num

private noncomputable def kemHiddenWithBackdoor (sampleKey : ℕ → ProbComp (List Bool)) :
    IdealFunctionality 2 KEMInput KEMHiddenOutput (Option KEMBackQ) KEMBackR where
  State := KEMState
  init := fun κ C => pure { secParam := κ, receiverCorrupt := decide ((0 : Fin 2) ∈ C) }
  onInput := (kemHiddenFunctionality sampleKey).onInput
  onBackdoor q s := match q with
    | some bq => KEMState.onBackdoor sampleKey bq s
    | none => pure (.pending1 (s.table.head?.map Prod.snd), s)

private def kemLeakyGuessAttack :
    ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput
        (RoutedNetQ 2 KEMInput (Option KEMBackQ)) (RoutedNetR KEMHiddenOutput KEMBackR))
        (List Bool × List Bool) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (some (.deliverKeyGen [false])))
    let _ ← queryParty 1 (.encap [false])
    let _ ← queryAdv (.inr (some (.deliverEncap [false] [])))
    let leak ← queryAdv (.inr none)
    let k := match leak with | .inr (.pending1 (some k)) => k | _ => []
    pure ([false], k)

example (κ : ℕ) :
    let uSample : ℕ → ProbComp (List Bool) := fun _ => BitString.uniformBits 2
    let M := execMachine (kemHiddenWithBackdoor uSample).toProtocol
      (dummyAdversary 2 _ _) κ ∅
    let g : Game := (M.init.eval).bind fun st₀ =>
      (Machine.closeEval (M.runFrom (kemLeakyGuessAttack κ []) st₀)).map
        fun ((c, guess), (_, s₁)) => decide (s₁.table.lookup c = some guess)
    Game.succProbability g = 1 ∧ ((2 : ℝ≥0) ^ 2)⁻¹ < Game.succProbability g := by
  intro uSample M g
  let A := dummyAdversary 2 (RoutedNetQ 2 KEMInput (Option KEMBackQ))
    (RoutedNetR KEMHiddenOutput KEMBackR)
  let sA : dummyLiftState KEMInput KEMHiddenOutput (Option KEMBackQ) KEMBackR κ := PUnit.unit
  have hex : g = PMF.pure true := by
    have h0 : ∀ f : M.State → PMF Bool,
        M.init.eval.bind f = f (sA, { secParam := κ, receiverCorrupt := false }) := by
      intro f
      simp only [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, sA,
        dummyAdversary, Machine.id, kemHiddenWithBackdoor, IdealFunctionality.toProtocol,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      exact PMF.pure_bind _ _
    dsimp only [g]
    refine (h0 _).trans ?_
    dsimp only [M, kemLeakyGuessAttack]
    change PMF.map (fun (x : (List Bool × List Bool) ×
        dummyLiftState KEMInput KEMHiddenOutput (Option KEMBackQ) KEMBackR κ × KEMState) =>
      match x with | ((c, guess), _, s₁) => decide (s₁.table.lookup c = some guess))
        (Machine.closeEval ((execMachine (mkIdeal kemTestInit kemHiddenTestOnIn
          (kemLeakyTestOnBack uSample)).toProtocol (dummyAdversary 2 _ _) κ ∅).runFrom _ _)) = _
    refine Eq.trans (congrArg (PMF.map _) (closeEval_dummyExec_runFrom kemTestInit
      kemHiddenTestOnIn (kemLeakyTestOnBack uSample) κ _ _)) ?_
    refine Eq.trans (congrArg (PMF.map _) (runWith_dummyExec_party kemTestInit
      kemHiddenTestOnIn (kemLeakyTestOnBack uSample) κ 0 .keyGen _ sA
      { secParam := κ, receiverCorrupt := false })) ?_
    simp only [kemHiddenTestOnIn_run, ProbComp.eval_pure,
      PMF.pure_bind, KEMState.onInput, ↓reduceIte, Option.isNone_none, Bool.true_and]
    rw [runWith_dummyExec_inr]
    simp only [kemLeakyTestOnBack_some_run, ProbComp.eval_pure, PMF.pure_bind,
      KEMState.onBackdoor, Option.isNone_none, Bool.true_and, BEq.refl, ↓reduceIte]
    rw [runWith_dummyExec_party]
    simp only [kemHiddenTestOnIn_run, ProbComp.eval_pure,
      PMF.pure_bind, KEMState.onInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
      Option.isNone_none, Bool.true_and]
    rw [runWith_dummyExec_inr]
    simp only [kemLeakyTestOnBack_some_run, ProbComp.eval_bind, ProbComp.eval_pure,
      KEMState.onBackdoor, Bool.not_false, Bool.true_and, beq_self_eq_true, ↓reduceIte,
      List.lookup_nil, Option.isSome_none, Bool.false_eq_true, PMF.pure_bind, PMF.bind_bind]
    rw [PMF.map_bind]
    refine (pmf_bind_congr_on_support (uSample κ).eval _ (fun _ => PMF.pure true)
      fun k _ => ?_).trans (PMF.bind_const _ _)
    rw [runWith_dummyExec_inr]
    simp only [kemLeakyTestOnBack_none_run, ProbComp.eval_pure, PMF.pure_bind,
      ProbOracleComp.runWith_pure, PMF.pure_map, List.head?_cons,
      Option.map_some, List.lookup_cons, beq_self_eq_true, decide_true]
  rw [hex]
  simp [Game.succProbability]
  norm_num

end ConcreteKEM

end CslibFrontierTests.Crypto.UCKEMFunctionality
