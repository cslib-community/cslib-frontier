/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.Functionality.KEM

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
4. **Uniform-key law, agreement, single-call backdoor reply independence, invariants, and call
   budgets**:
   `eval_uniformBits`, `fkemUniform_polyBounded`, `fkem_polyBounded`,
   `fkemUniform_honest_key_uniform`, `fkem_honest_encap_decap_agreement` (with a nontrivial
   intermediate program), `fkem_onBackdoor_reply_indep_of_keys`, `KEMState.inv_init`,
   `fkem_inv_of_mem_support_runFrom`, `KEMState.Inv.poll_decapTable_isSome`,
   `fkemUniform_table_key_length`, and concrete non-vacuous step-equation checks at active pending
   states.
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

/-! ### 4. Uniform law, call budgets, agreement, backdoor reply independence, and invariants -/

example :
    (uniformBits 2).eval = BitString.uniformList 2 ∧
    [true, false] ∈ (uniformBits 2).eval.support ∧
    (fkemUniform (fun κ => κ + 1)).toProtocol.PolyBounded 1 ∧
    fkemFixedLen.toProtocol.PolyBounded 1 ∧
    (fkem constKeyGen).toProtocol.PolyBounded (Polynomial.C 0) :=
  ⟨eval_uniformBits 2,
   by rw [eval_uniformBits]; exact BitString.mem_support_uniformList_iff.mpr rfl,
   fkemUniform_polyBounded (fun κ => κ + 1),
   fkemUniform_polyBounded id,
   fkem_polyBounded (fun _ => OracleComp.IsCostBounded.pure _ 0)⟩

example :
    let pk : List Bool := [true, false]
    let c : List Bool := [false, true]
    let s : KEMState :=
      { secParam := 2, receiverCorrupt := false, pk := some pk, pending1 := some pk }
    ((s.onBackdoor (fun κ => uniformBits κ) (.deliverEncap c [false, false])).eval).map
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
    (s₁.onBackdoor (fun κ => uniformBits κ) q).eval.map Prod.fst =
      (s₂.onBackdoor (fun κ => uniformBits κ) q).eval.map Prod.fst :=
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

example :
    let sCor : KEMState :=
      { secParam := 2, receiverCorrupt := true, pk := some [true],
        pending0 := some (.decap [false]), pending1 := some [true] }
    let sRec : KEMState :=
      { secParam := 2, receiverCorrupt := false, pk := some [true],
        pending0 := some (.decap [false]), pending1 := some [true],
        table := [([false], [true, true])] }
    sCor.onBackdoor constKeyGen (.deliverEncap [false] [false, true]) =
      pure (.ack, { sCor with pending1 := none, ready1 := some ([false], [false, true]) }) ∧
    sCor.onBackdoor constKeyGen .readPending0 =
      pure (.pending0 (some (.decap [false])), sCor) ∧
    sCor.onBackdoor constKeyGen (.deliverDecap (some [true, false])) =
      pure (.ack, { sCor with pending0 := none, ready0 := some (.key (some [true, false])) }) ∧
    sRec.onBackdoor constKeyGen (.deliverEncap [false] [false, false]) = pure (.ack, sRec) ∧
    sRec.onBackdoor constKeyGen .readPending0 = pure (.pending0 (some .decapRecorded), sRec) :=
  ⟨fkem_deliverEncap_corrupt constKeyGen rfl rfl [false] [false, true],
   fkem_readPending0_decap_corrupt constKeyGen rfl rfl,
   fkem_deliverDecap_corrupt constKeyGen rfl rfl (some [true, false]),
   fkem_deliverEncap_collision_noop constKeyGen rfl rfl rfl rfl [false, false],
   fkem_readPending0_recorded constKeyGen rfl rfl rfl⟩

example (κ : ℕ) (C : Finset (Fin 2)) (prog : KEMProg Unit) (x : Unit × KEMState)
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C (fkemFixedLen.toProtocol κ C)).runFrom prog
        { secParam := κ, receiverCorrupt := decide ((0 : Fin 2) ∈ C) })).support) :
    (∀ c k, x.2.table.lookup c = some k → k.length = κ) ∧
    (∀ c, x.2.ready0 = some (.decapTable c) →
      ∃ k ∈ (uniformBits κ).eval.support, (x.2.onInput 0 .poll).1 = some (.key (some k))) := by
  have hinv := fkem_inv_of_mem_support_runFrom _ κ C prog (KEMState.inv_init _ κ C) hx
  exact ⟨fun _ _ hl => fkemUniform_table_key_length id hinv hl,
    fun _ hr => hinv.poll_decapTable_isSome hr⟩

end CslibFrontierTests.Crypto.UCKEMFunctionality
