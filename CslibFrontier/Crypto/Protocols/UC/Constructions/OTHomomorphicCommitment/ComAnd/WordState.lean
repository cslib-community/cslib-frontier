/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol.Sim
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.WordState2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Association-List Word State and Sanitized Port Dispatch for `ComAndSim`

Defines `ComAndSimWordState` mirroring `ComAndSimState`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/OTHomomorphicCommitment/ComAnd/Protocol/Sim.lean`,
#1212), reusing `HCom2WordState` and the word-port interfaces of
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTHomomorphicCommitment/ComAnd/Ports.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encSimProverState`, `simProverDecoder`, `simProverEquiv`,
  `encVerifierProofState`, `verifierProofDecoder`, `verifierProofEquiv`: phase codecs.
* `Cslib.Crypto.Protocols.UC.ComAndSimWordState`, `encComAndSimWordState`,
  `comAndSimWordStateDecoder`, `encComAndSimSlotKey`, `encComAndSimCoinsCtx`, `init`, `prover`,
  `setProver`, `verifier`, `setVerifier`, `toComAndSimState`: association-list simulator state,
  paired query-context encodings, and abstraction map.
* `Cslib.Crypto.Protocols.UC.ComAndSimWordState.syncProofProverWord`,
  `applyNetDeliverWord`, `stepFullDispatchWord`, `stepRealDispatchWord`,
  `Cslib.Crypto.Protocols.UC.sanitizeNetReply`: port-driven transitions and reply sanitization.

## Main results

* `Cslib.Crypto.Protocols.UC.ComAndSimWordState.toComAndSimState_init`,
  `toComAndSimState_setProver`, `toComAndSimState_setVerifier`: abstraction equations.
* `Cslib.Crypto.Protocols.UC.computable_comAndSimWord_prover`,
  `computable_comAndSimWord_setProver`, `computable_syncProofProverWord`,
  `computable_applyNetDeliverWord`, `computable_stepFullDispatchWord`,
  `computable_stepRealDispatchWord`, `computable_sanitizeNetReply`: polynomial-time certificates.
* `Cslib.Crypto.Protocols.UC.length_encComAndSimWordState_applyNetDeliverWord_decode_le`,
  `length_encComAndSimWordState_stepRealDispatchWord_net_decode_le`,
  `length_encComAndSimWordState_stepRealDispatchWord_hcom_le`: additive encoded-state bounds.

## Scope and guarantees

All definitions operate inside the two-party static-corruption word-port model (`WordInterface.lean`
and `PPT.lean`); no equivalence with [Canetti2020] interactive Turing machines is claimed.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Phase codecs and association-list simulator state -/

/-- Binary encoding, total decoder, and sum equivalence for `SimProverState`. -/
dec_inductive encSimProverState simProverDecoder simProverEquiv : SimProverState where
  | idle
  | committed : Decoder.nat, Decoder.nat
  | responded : Decoder.nat, Decoder.nat, Decoder.bits, Decoder.bits

/-- Binary encoding, total decoder, and sum equivalence for `VerifierProofState`. -/
dec_inductive encVerifierProofState verifierProofDecoder verifierProofEquiv :
    VerifierProofState where
  | idle
  | challenged : Decoder.nat, Decoder.nat, Decoder.bits
  | verified : Decoder.nat, Decoder.nat
  | aborted

/-- Association-list word state mirroring `ComAndSimState`. -/
structure ComAndSimWordState : Type where
  /-- Embedded word state for child `fHCom2`. -/
  simHCom : HCom2WordState
  /-- Honest-prover AND-proof phases for `sender = 0`. -/
  prover0 : List (ℕ × SimProverState) := []
  /-- Honest-prover AND-proof phases for `sender = 1`. -/
  prover1 : List (ℕ × SimProverState) := []
  /-- Honest-verifier AND-verification phases for `sender = 0`. -/
  verifier0 : List (ℕ × VerifierProofState) := []
  /-- Honest-verifier AND-verification phases for `sender = 1`. -/
  verifier1 : List (ℕ × VerifierProofState) := []
  deriving DecidableEq, Repr

/-- Framing binary encoding and total decoder for `ComAndSimWordState`. -/
dec_structure encComAndSimWordState comAndSimWordStateDecoder : ComAndSimWordState where
  simHCom : hcom2WordStateDecoder,
  prover0 : (Decoder.list (Decoder.nat.pair simProverDecoder)),
  prover1 : (Decoder.list (Decoder.nat.pair simProverDecoder)),
  verifier0 : (Decoder.list (Decoder.nat.pair verifierProofDecoder)),
  verifier1 : (Decoder.list (Decoder.nat.pair verifierProofDecoder))

/-- Initial `ComAndSimWordState` with child capacity `c`. -/
@[expose] def ComAndSimWordState.init (c : ℕ) : ComAndSimWordState :=
  { simHCom := HCom2WordState.init c }

/-- Lookup simulated prover phase for `(sender, idD)`. -/
@[expose] def ComAndSimWordState.prover (s : ComAndSimWordState) (sender : Fin 2)
    (idD : ℕ) : SimProverState :=
  ((if sender = 0 then s.prover0 else s.prover1).lookup idD).getD .idle

/-- Record simulated prover phase `st` for `(sender, idD)`. -/
@[expose] def ComAndSimWordState.setProver (s : ComAndSimWordState) (sender : Fin 2)
    (idD : ℕ) (st : SimProverState) : ComAndSimWordState :=
  if sender = 0 then { s with prover0 := (idD, st) :: s.prover0 }
  else { s with prover1 := (idD, st) :: s.prover1 }

/-- Lookup simulated verifier phase for `(sender, idD)`. -/
@[expose] def ComAndSimWordState.verifier (s : ComAndSimWordState) (sender : Fin 2)
    (idD : ℕ) : VerifierProofState :=
  ((if sender = 0 then s.verifier0 else s.verifier1).lookup idD).getD .idle

/-- Record simulated verifier phase `st` for `(sender, idD)`. -/
@[expose] def ComAndSimWordState.setVerifier (s : ComAndSimWordState) (sender : Fin 2)
    (idD : ℕ) (st : VerifierProofState) : ComAndSimWordState :=
  if sender = 0 then { s with verifier0 := (idD, st) :: s.verifier0 }
  else { s with verifier1 := (idD, st) :: s.verifier1 }

/-- Interpret `ComAndSimWordState` as `ComAndSimState`. -/
@[expose] def ComAndSimWordState.toComAndSimState (s : ComAndSimWordState) : ComAndSimState where
  simHCom := s.simHCom.toHCom2State
  simProver := s.prover
  simVerifier := s.verifier

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | _, h⟩ <;> [left; right; omega] <;> rfl

private theorem lookup_cons_getD_eq_functionUpdate {V : Type} (id : ℕ) (v d : V)
    (l : List (ℕ × V)) (k : ℕ) :
    (((id, v) :: l).lookup k).getD d = Function.update (fun x => (l.lookup x).getD d) id v k := by
  by_cases hk : k = id
  · subst hk; simp [List.lookup, Function.update]
  · simp [List.lookup, beq_false_of_ne hk, Function.update, hk]

@[simp] theorem ComAndSimWordState.toComAndSimState_init (c : ℕ) :
    (ComAndSimWordState.init c).toComAndSimState = { simHCom := HCom2State.init c } := by
  have h1 : (fun (_ : Fin 2) (_ : ℕ) => SimProverState.idle) = (ComAndSimWordState.init c).prover :=
    funext fun s => funext fun _ => by rcases fin2_eq_zero_or_one s with rfl | rfl <;> rfl
  have h2 : (fun (_ : Fin 2) (_ : ℕ) => VerifierProofState.idle) =
      (ComAndSimWordState.init c).verifier :=
    funext fun s => funext fun _ => by rcases fin2_eq_zero_or_one s with rfl | rfl <;> rfl
  simp [ComAndSimWordState.toComAndSimState, ComAndSimWordState.init, h1, h2]

theorem ComAndSimWordState.toComAndSimState_setProver (s : ComAndSimWordState)
    (sender : Fin 2) (idD : ℕ) (st : SimProverState) :
    (s.setProver sender idD st).toComAndSimState = s.toComAndSimState.setProver sender idD st := by
  have hH : (s.setProver sender idD st).simHCom = s.simHCom := by
    dsimp [ComAndSimWordState.setProver]; split_ifs <;> rfl
  have hV : (s.setProver sender idD st).verifier = s.verifier := by
    funext j k; dsimp [ComAndSimWordState.setProver, ComAndSimWordState.verifier]; split_ifs <;> rfl
  have hP : (s.setProver sender idD st).prover =
      Function.update s.prover sender (Function.update (s.prover sender) idD st) := by
    funext j k
    rcases fin2_eq_zero_or_one sender with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      simp [ComAndSimWordState.setProver, ComAndSimWordState.prover,
        lookup_cons_getD_eq_functionUpdate, Function.update]
  simp only [ComAndSimWordState.toComAndSimState, ComAndSimState.setProver, hH, hV, hP]

theorem ComAndSimWordState.toComAndSimState_setVerifier (s : ComAndSimWordState)
    (sender : Fin 2) (idD : ℕ) (st : VerifierProofState) :
    (s.setVerifier sender idD st).toComAndSimState =
      s.toComAndSimState.setVerifier sender idD st := by
  have hH : (s.setVerifier sender idD st).simHCom = s.simHCom := by
    dsimp [ComAndSimWordState.setVerifier]; split_ifs <;> rfl
  have hP : (s.setVerifier sender idD st).prover = s.prover := by
    funext j k; dsimp [ComAndSimWordState.setVerifier, ComAndSimWordState.prover]; split_ifs <;> rfl
  have hV : (s.setVerifier sender idD st).verifier =
      Function.update s.verifier sender (Function.update (s.verifier sender) idD st) := by
    funext j k
    rcases fin2_eq_zero_or_one sender with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      simp [ComAndSimWordState.setVerifier, ComAndSimWordState.verifier,
        lookup_cons_getD_eq_functionUpdate, Function.update]
  simp only [ComAndSimWordState.toComAndSimState, ComAndSimState.setVerifier, hH, hP, hV]

/-! ### Pure port-driven synchronization, dispatch, and reply sanitization -/

/-- Pure honest-prover recording step from an `fHComAnd` backdoor reply on
`comAndIdealNetPort.reply`, bounding recorded indices by `c`. -/
@[expose] def ComAndSimWordState.syncProofProverWord (C : Finset (Fin 2)) (c : ℕ)
    (sender : Fin 2) (idD : ℕ) (r : RoutedNetR HComAndOutput (Option HComAndOutput))
    (s : ComAndSimWordState) : ComAndSimWordState :=
  if sender ∈ C || s.prover sender idD ≠ .idle || !(idD < c) then s
  else match r with
    | .inr (some (.andVerified _ idA idB _)) =>
      if idA < c && idB < c then s.setProver sender idD (.committed idA idB) else s
    | .inl _ | .inr none | .inr (some (.committed _)) | .inr (some (.openedLin _ _))
    | .inr (some .aborted) => s

/-- Pure honest-prover response update on a `ComAndNetQ` query over `comAndNetPort`. -/
@[expose] def ComAndSimWordState.applyNetDeliverWord (C : Finset (Fin 2)) (c κ : ℕ)
    (q : ComAndNetQ) (tBits : List Bool) (s : ComAndSimWordState) : ComAndSimWordState :=
  if q.sender ∈ C then s
  else match q with
    | .deliverChallenge sender idD es =>
      if es.length = κ && idD < c then
        match s.prover sender idD with
        | .committed idA idB =>
          if idA < c && idB < c then
            s.setProver sender idD (.responded idA idB es (tBits.take κ))
          else s
        | .idle | .responded _ _ _ _ => s
      else s
    | .readProof _ _ | .sendChallenge _ _ _ _ | .finishVerify _ _ => s

/-- Pure full-network dispatch step over `comAndFullNetPort`. -/
@[expose] def ComAndSimWordState.stepFullDispatchWord (C : Finset (Fin 2)) (c κ : ℕ)
    (fq : ComAndFullNetQ) (tBits : List Bool) (s : ComAndSimWordState) : ComAndSimWordState :=
  match fq with
  | .inl nq => s.applyNetDeliverWord C c κ nq tBits
  | .inr (.inl (i, cmd)) =>
    if i ∈ C then { s with simHCom := (s.simHCom.stepInput i cmd).2 } else s
  | .inr (.inr bq) => { s with simHCom := (s.simHCom.stepBackdoor bq).2 }

/-- Pure routed real-network dispatch step over `comAndRealNetPort`. -/
@[expose] def ComAndSimWordState.stepRealDispatchWord (C : Finset (Fin 2)) (c κ : ℕ)
    (q : RoutedNetQ 2 HComAndInput ComAndFullNetQ) (tBits : List Bool)
    (s : ComAndSimWordState) : ComAndSimWordState :=
  match q with
  | .inl _ => s
  | .inr fq => s.stepFullDispatchWord C c κ fq tBits

/-- Sanitize a `ComAndNetR` reply by clamping challenge vectors longer than `κ` to `none`. -/
@[expose] def sanitizeNetReply (κ : ℕ) : ComAndNetR → ComAndNetR
  | .challenge (some es) => if es.length ≤ κ then .challenge (some es) else .challenge none
  | r => r

/-! ### Polynomial-time computability -/

private def commitIds? : SimProverState → Option (ℕ × ℕ)
  | .committed idA idB => some (idA, idB) | .idle | .responded _ _ _ _ => none

private def proverIsIdle : SimProverState → Bool
  | .idle => true | .committed _ _ | .responded _ _ _ _ => false

private def andVerifiedIds? : HComAndOutput → Option (ℕ × ℕ)
  | .andVerified _ idA idB _ => some (idA, idB)
  | .committed _ | .openedLin _ _ | .aborted => none

private theorem elim_simProver_unit {δ : Type} {ed : δ ↪ List Bool} {f : SimProverState → δ}
    (v0 : δ) (v1 : ℕ × ℕ → δ) (v2 : ℕ × ℕ × List Bool × List Bool → δ)
    (hv1 : ComputableInPolyTime v1 (encProd encNat encNat) ed)
    (hv2 : ComputableInPolyTime v2 (encProd encNat (encProd encNat (encProd encBits encBits))) ed)
    (heq : ∀ st, f st = match st with
      | .idle => v0 | .committed a b => v1 (a, b) | .responded a b es tb => v2 (a, b, es, tb)) :
    ComputableInPolyTime f encSimProverState ed := by
  have h0 : ComputableInPolyTime (fun _ : Unit × Unit => v0) (encProd encUnit encUnit) ed := by
    realize_ppt
  have h1 : ComputableInPolyTime (fun p : Unit × ℕ × ℕ => v1 p.2)
      (encProd encUnit (encProd encNat encNat)) ed := hv1.comp (ComputableInPolyTime.snd _ _)
  have h2 : ComputableInPolyTime (fun p : Unit × ℕ × ℕ × List Bool × List Bool => v2 p.2)
      (encProd encUnit (encProd encNat (encProd encNat (encProd encBits encBits)))) ed :=
    hv2.comp (ComputableInPolyTime.snd _ _)
  exact ((encSimProverState_elim_polyTime h0 h1 h2).comp
    ((ComputableInPolyTime.const ()).prod ComputableInPolyTime.id')).of_enc_eq fun st =>
      congrArg ed (by rw [heq st]; cases st <;> rfl)

@[local fun_prop] private theorem computable_commitIds? :
    ComputableInPolyTime commitIds? encSimProverState (encOption (encProd encNat encNat)) :=
  elim_simProver_unit none (fun p => some p) (fun _ => none) (by realize_ppt) (by realize_ppt)
    fun st => by cases st <;> rfl

@[local fun_prop] private theorem computable_proverIsIdle :
    ComputableInPolyTime proverIsIdle encSimProverState encBool :=
  elim_simProver_unit true (fun _ => false) (fun _ => false) (by realize_ppt) (by realize_ppt)
    fun st => by cases st <;> rfl

@[local fun_prop] private theorem computable_andVerifiedIds? :
    ComputableInPolyTime andVerifiedIds? encHComAndOutput (encOption (encProd encNat encNat)) := by
  have h0 : ComputableInPolyTime (fun _ : Unit × ℕ => (none : Option (ℕ × ℕ)))
      (encProd encUnit encNat) (encOption (encProd encNat encNat)) := by realize_ppt
  have h1 : ComputableInPolyTime (fun _ : Unit × List ℕ × Bool => (none : Option (ℕ × ℕ)))
      (encProd encUnit (encProd (encList encNat) encBool))
      (encOption (encProd encNat encNat)) := by realize_ppt
  have h2 : ComputableInPolyTime (fun p : Unit × Fin 2 × ℕ × ℕ × ℕ => some (p.2.2.1, p.2.2.2.1))
      (encProd encUnit (encProd (encFinEnum (Fin 2)) (encProd encNat (encProd encNat encNat))))
      (encOption (encProd encNat encNat)) := by realize_ppt
  have h3 : ComputableInPolyTime (fun _ : Unit × Unit => (none : Option (ℕ × ℕ)))
      (encProd encUnit encUnit) (encOption (encProd encNat encNat)) := by realize_ppt
  exact ((encHComAndOutput_elim_polyTime h0 h1 h2 h3).comp
    ((ComputableInPolyTime.const ()).prod ComputableInPolyTime.id')).of_enc_eq fun o =>
      congrArg (encOption (encProd encNat encNat)) (by cases o <;> rfl)

@[local fun_prop] private theorem computable_fin2_eq0 :
    ComputableInPolyTime (fun i : Fin 2 => decide (i = 0)) (encFinEnum (Fin 2)) encBool :=
  .of_finite _

/-- Encoding of a `ComAndSimWordState` paired with a `(sender, idD)` slot key. -/
abbrev encComAndSimSlotKey :
    (ComAndSimWordState × Fin 2 × ℕ) ↪ List Bool :=
  encProd encComAndSimWordState (encProd (encFinEnum (Fin 2)) encNat)

/-- Encoding of a `ComAndSimWordState` paired with a coin bit-vector. -/
abbrev encComAndSimCoinsCtx :
    (ComAndSimWordState × List Bool) ↪ List Bool :=
  encProd encComAndSimWordState encBits

/-- `ComAndSimWordState.prover` is computable in polynomial time. -/
@[fun_prop] theorem computable_comAndSimWord_prover :
    ComputableInPolyTime (fun p : ComAndSimWordState × Fin 2 × ℕ => p.1.prover p.2.1 p.2.2)
      encComAndSimSlotKey encSimProverState := by
  realize_ppt [ComAndSimWordState.prover]

/-- `ComAndSimWordState.setProver` is computable in polynomial time. -/
@[fun_prop] theorem computable_comAndSimWord_setProver :
    ComputableInPolyTime
      (fun p : (ComAndSimWordState × Fin 2 × ℕ) × SimProverState =>
        p.1.1.setProver p.1.2.1 p.1.2.2 p.2)
      (encProd encComAndSimSlotKey encSimProverState) encComAndSimWordState := by
  realize_ppt [ComAndSimWordState.setProver]

/-- `ComAndSimWordState.syncProofProverWord` is computable over `comAndIdealNetPort.reply`. -/
theorem computable_syncProofProverWord (C : Finset (Fin 2)) (c : ℕ) :
    ComputableInPolyTime
      (fun p : (ComAndSimWordState × Fin 2 × ℕ) × RoutedNetR HComAndOutput (Option HComAndOutput) =>
        p.1.1.syncProofProverWord C c p.1.2.1 p.1.2.2 p.2)
      (encProd encComAndSimSlotKey comAndIdealNetPort.reply) encComAndSimWordState := by
  let fBack : (ComAndSimWordState × Fin 2 × ℕ) → Option HComAndOutput → ComAndSimWordState :=
    fun g o =>
      if g.2.1 ∈ C || !proverIsIdle (g.1.prover g.2.1 g.2.2) || !(g.2.2 < c) then g.1
      else match o.bind andVerifiedIds? with
        | some (idA, idB) =>
          if idA < c && idB < c then g.1.setProver g.2.1 g.2.2 (.committed idA idB) else g.1
        | none => g.1
  have hMem : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  have hBack : ComputableInPolyTime
      (fun p : (ComAndSimWordState × Fin 2 × ℕ) × Option HComAndOutput => fBack p.1 p.2)
      (encProd encComAndSimSlotKey hcomAndBackPort.reply) encComAndSimWordState := by
    dsimp only [fBack]; realize_ppt
  have hAll := computable_comAndIdealNetPort_reply_elim (γ := ComAndSimWordState × Fin 2 × ℕ)
    (δ := ComAndSimWordState) (eg := encComAndSimSlotKey) (ed := encComAndSimWordState)
    (fParty := fun g _ => g.1) (fBack := fBack) (by realize_ppt) hBack
  refine hAll.of_enc_eq fun ⟨⟨s, sender, idD⟩, r⟩ => congrArg encComAndSimWordState (by
    rcases r with _ | ⟨_ | out⟩
    · simp [ComAndSimWordState.syncProofProverWord]
    · cases h : s.prover sender idD <;>
        simp [ComAndSimWordState.syncProofProverWord, fBack, proverIsIdle, h]
    · cases out <;> cases h : s.prover sender idD <;>
        simp [ComAndSimWordState.syncProofProverWord, fBack, proverIsIdle, h, andVerifiedIds?])

/-- `ComAndSimWordState.applyNetDeliverWord` is computable over `comAndNetPort.query`. -/
theorem computable_applyNetDeliverWord (C : Finset (Fin 2)) (c κ : ℕ) :
    ComputableInPolyTime
      (fun p : (ComAndSimWordState × List Bool) × ComAndNetQ =>
        p.1.1.applyNetDeliverWord C c κ p.2 p.1.2)
      (encProd encComAndSimCoinsCtx comAndNetPort.query)
      encComAndSimWordState := by
  have hSender : ComputableInPolyTime
      (fun p : (ComAndSimWordState × List Bool) × ComAndNetQ => decide (p.2.sender ∈ C))
      (encProd encComAndSimCoinsCtx comAndNetPort.query) encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 2))
      (fun s => decide (s ∈ C))).comp (by fun_prop)
  have hKeep : ComputableInPolyTime (fun p : (ComAndSimWordState × List Bool) × ComAndNetQ => p.1.1)
      (encProd encComAndSimCoinsCtx comAndNetPort.query) encComAndSimWordState := by realize_ppt
  have hBody := computable_comAndNetPort_query_elim (γ := ComAndSimWordState × List Bool)
    (δ := ComAndSimWordState) (eg := encComAndSimCoinsCtx) (ed := encComAndSimWordState)
    (fRead := fun g _ _ => g.1) (fSend := fun g _ _ _ _ => g.1)
    (fDel := fun g sender idD es =>
      if es.length = κ && idD < c then
        match commitIds? (g.1.prover sender idD) with
        | some (idA, idB) =>
          if idA < c && idB < c then g.1.setProver sender idD (.responded idA idB es (g.2.take κ))
          else g.1
        | none => g.1
      else g.1)
    (fFin := fun g _ _ => g.1) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact (hSender.ite hKeep hBody).of_enc_eq fun ⟨⟨s, tBits⟩, q⟩ =>
    congrArg encComAndSimWordState (by
    cases q
    · simp [ComAndSimWordState.applyNetDeliverWord]
    · simp [ComAndSimWordState.applyNetDeliverWord]
    · next sender idD es =>
      dsimp only [ComAndSimWordState.applyNetDeliverWord]
      simp only [decide_eq_true_eq]
      by_cases hc : (ComAndNetQ.deliverChallenge sender idD es).sender ∈ C
      · simp [eq_true hc]
      · simp only [eq_false hc, ↓reduceIte]
        split_ifs <;> cases s.prover sender idD <;> simp [commitIds?]
    · simp [ComAndSimWordState.applyNetDeliverWord])

private theorem computable_stepHComParty (C : Finset (Fin 2)) :
    ComputableInPolyTime
      (fun p : (ComAndSimWordState × List Bool) × (Fin 2 × HComInput) =>
        if p.2.1 ∈ C then { p.1.1 with simHCom := (p.1.1.simHCom.stepInput p.2.1 p.2.2).2 }
        else p.1.1)
      (encProd encComAndSimCoinsCtx hcomPartyPort.query)
      encComAndSimWordState := by
  have hmem : ComputableInPolyTime
      (fun p : (ComAndSimWordState × List Bool) × (Fin 2 × HComInput) => decide (p.2.1 ∈ C))
      (encProd encComAndSimCoinsCtx hcomPartyPort.query) encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 2))
      (fun i => decide (i ∈ C))).comp (by realize_ppt)
  have hArg : ComputableInPolyTime
      (fun p : (ComAndSimWordState × List Bool) × (Fin 2 × HComInput) => (p.2, p.1.1.simHCom))
      (encProd encComAndSimCoinsCtx hcomPartyPort.query)
      (encProd hcomPartyPort.query encHCom2WordState) := by
    realize_ppt
  have hHCom : ComputableInPolyTime
      (fun p : (ComAndSimWordState × List Bool) × (Fin 2 × HComInput) =>
        (p.1.1.simHCom.stepInput p.2.1 p.2.2).2)
      (encProd encComAndSimCoinsCtx hcomPartyPort.query) encHCom2WordState :=
    (ComputableInPolyTime.snd _ _).comp (computable_hcom2Word_stepInput.comp hArg)
  have hT : ComputableInPolyTime
      (fun p : (ComAndSimWordState × List Bool) × (Fin 2 × HComInput) =>
        { p.1.1 with simHCom := (p.1.1.simHCom.stepInput p.2.1 p.2.2).2 })
      (encProd encComAndSimCoinsCtx hcomPartyPort.query) encComAndSimWordState := by realize_ppt
  have hF : ComputableInPolyTime
      (fun p : (ComAndSimWordState × List Bool) × (Fin 2 × HComInput) => p.1.1)
      (encProd encComAndSimCoinsCtx hcomPartyPort.query) encComAndSimWordState := by realize_ppt
  exact (hmem.ite hT hF).of_enc_eq fun p => congrArg encComAndSimWordState (by
    simp only [decide_eq_true_eq])

private theorem computable_stepHComBack :
    ComputableInPolyTime
      (fun p : (ComAndSimWordState × List Bool) × HCom2Backdoor =>
        { p.1.1 with simHCom := (p.1.1.simHCom.stepBackdoor p.2).2 })
      (encProd encComAndSimCoinsCtx hcom2BackPort.query)
      encComAndSimWordState := by
  have hArg : ComputableInPolyTime
      (fun p : (ComAndSimWordState × List Bool) × HCom2Backdoor => (p.2, p.1.1.simHCom))
      (encProd encComAndSimCoinsCtx hcom2BackPort.query)
      (encProd hcom2BackPort.query encHCom2WordState) := by
    realize_ppt
  have hHCom : ComputableInPolyTime
      (fun p : (ComAndSimWordState × List Bool) × HCom2Backdoor =>
        (p.1.1.simHCom.stepBackdoor p.2).2)
      (encProd encComAndSimCoinsCtx hcom2BackPort.query) encHCom2WordState :=
    (ComputableInPolyTime.snd _ _).comp (computable_hcom2Word_stepBackdoor.comp hArg)
  realize_ppt

/-- `ComAndSimWordState.stepFullDispatchWord` is computable over `comAndFullNetPort.query`. -/
theorem computable_stepFullDispatchWord (C : Finset (Fin 2)) (c κ : ℕ) :
    ComputableInPolyTime
      (fun p : (ComAndSimWordState × List Bool) × ComAndFullNetQ =>
        p.1.1.stepFullDispatchWord C c κ p.2 p.1.2)
      (encProd encComAndSimCoinsCtx comAndFullNetPort.query)
      encComAndSimWordState :=
  (computable_comAndFullNetPort_query_elim (γ := ComAndSimWordState × List Bool)
    (δ := ComAndSimWordState) (eg := encComAndSimCoinsCtx)
    (ed := encComAndSimWordState) (fNet := fun g nq => g.1.applyNetDeliverWord C c κ nq g.2)
    (fSubParty := fun g qc =>
      if qc.1 ∈ C then { g.1 with simHCom := (g.1.simHCom.stepInput qc.1 qc.2).2 } else g.1)
    (fSubBack := fun g bq => { g.1 with simHCom := (g.1.simHCom.stepBackdoor bq).2 })
    (computable_applyNetDeliverWord C c κ) (computable_stepHComParty C)
    computable_stepHComBack).of_enc_eq fun p =>
      congrArg encComAndSimWordState (by
        rcases p with ⟨⟨s, tBits⟩, _ | ⟨i, cmd⟩ | bq⟩ <;> rfl)

/-- `ComAndSimWordState.stepRealDispatchWord` is computable over `comAndRealNetPort.query`. -/
theorem computable_stepRealDispatchWord (C : Finset (Fin 2)) (c κ : ℕ) :
    ComputableInPolyTime
      (fun p : (ComAndSimWordState × List Bool) × RoutedNetQ 2 HComAndInput ComAndFullNetQ =>
        p.1.1.stepRealDispatchWord C c κ p.2 p.1.2)
      (encProd encComAndSimCoinsCtx comAndRealNetPort.query)
      encComAndSimWordState :=
  (computable_comAndRealNetPort_query_elim (γ := ComAndSimWordState × List Bool)
    (δ := ComAndSimWordState) (eg := encComAndSimCoinsCtx)
    (ed := encComAndSimWordState) (fParty := fun g _ => g.1)
    (fNet := fun g nq => g.1.applyNetDeliverWord C c κ nq g.2)
    (fSubParty := fun g qc =>
      if qc.1 ∈ C then { g.1 with simHCom := (g.1.simHCom.stepInput qc.1 qc.2).2 } else g.1)
    (fSubBack := fun g bq => { g.1 with simHCom := (g.1.simHCom.stepBackdoor bq).2 })
    (by realize_ppt) (computable_applyNetDeliverWord C c κ) (computable_stepHComParty C)
    computable_stepHComBack).of_enc_eq fun p =>
      congrArg encComAndSimWordState (by
        rcases p with ⟨⟨s, tBits⟩, _ | nq | ⟨i, cmd⟩ | bq⟩ <;> rfl)

/-- `sanitizeNetReply κ` is computable in polynomial time over `comAndNetPort.reply`. -/
theorem computable_sanitizeNetReply (κ : ℕ) :
    ComputableInPolyTime (sanitizeNetReply κ) comAndNetPort.reply comAndNetPort.reply := by
  have h := computable_comAndNetPort_reply_elim (γ := Unit) (δ := ComAndNetR)
    (eg := encUnit) (ed := comAndNetPort.reply) (fAnn := fun _ a => .proofAnn a)
    (fChal := fun _ o => match o with
      | some es => if es.length ≤ κ then .challenge (some es) else .challenge none
      | none => .challenge none)
    (fAck := fun _ => .ack) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  refine (h.comp ((ComputableInPolyTime.const ()).prod ComputableInPolyTime.id')).of_enc_eq
    fun r => ?_
  cases r with | proofAnn _ => rfl | challenge o => cases o <;> rfl | ack => rfl

/-! ### Encoded-state length growth bounds -/

private theorem length_encNat_le {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ b := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (h.trans_lt Nat.lt_two_pow_self)

private theorem length_encComAndSimWordState_setProver_le (s : ComAndSimWordState)
    (sender : Fin 2) (idD : ℕ) (st : SimProverState) :
    (encComAndSimWordState (s.setProver sender idD st)).length ≤
      (encComAndSimWordState s).length + 8 * (encNat idD).length +
        4 * (encSimProverState st).length + 8 := by
  rcases fin2_eq_zero_or_one sender with rfl | rfl
  · simp only [ComAndSimWordState.setProver, ↓reduceIte]
    enc_len [encComAndSimWordState_apply, encComAndSimWordStateFields, encList_cons]
  · simp only [ComAndSimWordState.setProver, Fin.reduceEq, ↓reduceIte]
    enc_len [encComAndSimWordState_apply, encComAndSimWordStateFields, encList_cons]

private theorem length_encComAndSimWordState_applyNetDeliverWord_of_bound (C : Finset (Fin 2))
    (c κ : ℕ) (nq : ComAndNetQ) (tBits : List Bool) (s : ComAndSimWordState) (b : ℕ)
    (hes : ∀ sender idD es, nq = .deliverChallenge sender idD es → es.length ≤ b) :
    (encComAndSimWordState (s.applyNetDeliverWord C c κ nq tBits)).length ≤
      (encComAndSimWordState s).length + 12 * b + 24 * c + 64 := by
  dsimp only [ComAndSimWordState.applyNetDeliverWord]
  split_ifs
  · omega
  · cases nq with
    | readProof _ _ | sendChallenge _ _ _ _ | finishVerify _ _ => dsimp only; omega
    | deliverChallenge sender idD es =>
      dsimp only
      split_ifs with hlen
      · cases hprov : s.prover sender idD with
        | idle | responded _ _ _ _ => dsimp only; omega
        | committed idA idB =>
          dsimp only
          split_ifs with hbd
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen hbd
            have hb := hes sender idD es rfl
            have ht : (tBits.take κ).length ≤ b := (List.length_take_le κ tBits).trans (hlen.1 ▸ hb)
            have hidD := length_encNat_le hlen.2.le
            have hidA := length_encNat_le hbd.1.le
            have hidB := length_encNat_le hbd.2.le
            have hset := length_encComAndSimWordState_setProver_le s sender idD
              (.responded idA idB es (tBits.take κ))
            enc_len [encSimProverState_apply, encSimProverState_toSum] at hset ⊢
          · omega
      · omega

/-- Raw-word growth bound for `applyNetDeliverWord` over `comAndNetPort.queryDecoder`, using
`length_es_le_of_decode_deliverChallenge_comAndNetPort`. -/
theorem length_encComAndSimWordState_applyNetDeliverWord_decode_le (C : Finset (Fin 2))
    (c κ : ℕ) (req tBits : List Bool) (s : ComAndSimWordState) :
    let q := comAndNetPort.queryDecoder.decode req
    (encComAndSimWordState (s.applyNetDeliverWord C c κ q tBits)).length ≤
      (encComAndSimWordState s).length + 12 * req.length + 24 * c + 64 :=
  length_encComAndSimWordState_applyNetDeliverWord_of_bound C c κ _ tBits s req.length
    fun _ _ _ hq => by have := length_es_le_of_decode_deliverChallenge_comAndNetPort hq; omega

/-- Raw-word growth bound for `stepRealDispatchWord` on `.inr (.inl _)` over `comAndRealNetPort`,
using `length_es_le_of_decode_deliverChallenge_comAndRealNetPort`. -/
theorem length_encComAndSimWordState_stepRealDispatchWord_net_decode_le (C : Finset (Fin 2))
    (c κ : ℕ) (req tBits : List Bool) (s : ComAndSimWordState) (nq : ComAndNetQ)
    (hq : comAndRealNetPort.queryDecoder.decode req = .inr (.inl nq)) :
    (encComAndSimWordState (s.stepRealDispatchWord C c κ (.inr (.inl nq)) tBits)).length ≤
      (encComAndSimWordState s).length + 12 * req.length + 24 * c + 64 :=
  length_encComAndSimWordState_applyNetDeliverWord_of_bound C c κ nq tBits s req.length
    fun _ _ _ hnq => by
      subst hnq; have := length_es_le_of_decode_deliverChallenge_comAndRealNetPort hq; omega

/-- Encoded-state growth bound for child `fHCom2` dispatches of `stepRealDispatchWord`. -/
theorem length_encComAndSimWordState_stepRealDispatchWord_hcom_le (C : Finset (Fin 2))
    (c κ : ℕ) (tBits : List Bool) (s : ComAndSimWordState) :
    (∀ i cmd,
      (encComAndSimWordState
          (s.stepRealDispatchWord C c κ (.inr (.inr (.inl (i, cmd)))) tBits)).length ≤
        (encComAndSimWordState s).length + 32 * (hcomPartyPort.query (i, cmd)).length + 128) ∧
    (∀ bq,
      (encComAndSimWordState
          (s.stepRealDispatchWord C c κ (.inr (.inr (.inr bq))) tBits)).length ≤
        (encComAndSimWordState s).length + 32 * (hcom2BackPort.query bq).length + 128) := by
  refine ⟨fun i cmd => ?_, fun bq => ?_⟩
  · dsimp only [ComAndSimWordState.stepRealDispatchWord, ComAndSimWordState.stepFullDispatchWord]
    split_ifs
    · have h1 := length_encHCom2WordState_stepInput_le (i, cmd) s.simHCom
      enc_len [encComAndSimWordState_apply, encComAndSimWordStateFields] at h1 ⊢
    · omega
  · dsimp only [ComAndSimWordState.stepRealDispatchWord, ComAndSimWordState.stepFullDispatchWord]
    have h1 := length_encHCom2WordState_stepBackdoor_le bq s.simHCom
    enc_len [encComAndSimWordState_apply, encComAndSimWordStateFields] at h1 ⊢

end Cslib.Crypto.Protocols.UC

end
