/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Tactic.PPT

/-!
# The state of the joint-state signature simulator as a word

The simulator `jucSigSim m` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Defs.lean`
runs one copy of the signature functionality `fsig` behind static-corruption routing, after
[CanettiRabin2003]. This module presents the state of that copy as a binary word and shows that
the transitions which the simulator applies to it are computable in polynomial time on this
presentation, in the word model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean` (polynomial time
as in [Canetti2020], Section 3.2, but measured on word interfaces: #5293). This is the
deterministic half of the certificate in
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Certificates.lean`; the
theorems are exported because that certificate is built in another module.

## Main definitions

* `Cslib.Crypto.Protocols.UC.jucSigSimCodec`: the binary presentation of a state of `fsig`, with
  a total decoder.

## Main results

* `Cslib.Crypto.Protocols.UC.computable_sigRoutedCall`,
  `Cslib.Crypto.Protocols.UC.computable_sigRoutedNet`: an input of a party and a network query to
  the routed copy of `fsig` are computed in polynomial time.
* `Cslib.Crypto.Protocols.UC.computable_jucForward`,
  `Cslib.Crypto.Protocols.UC.computable_jucSimKey`: so are the backdoor message that the simulator
  forwards and the key that it delivers.
* `Cslib.Crypto.Protocols.UC.length_jucSigSimCodec_enc`: the exact length of a state word.
* `Cslib.Crypto.Protocols.UC.jucSigSimCodec_enc`: `jucSigSimCodec.enc` matches the framed
  slots-and-ledger tuple encoding on every state.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### The state as a word -/

/-- The encoding of a state of `fsig`: the framed slots (`encSigSlots`), then the corruption flag,
the key and the ledger. -/
private dec_structure encSigState decSigState : SigState where
  toSigSlots : sigSlotsDecoder,
  signerCorrupt : Decoder.bool,
  vk : (Decoder.option Decoder.bits),
  signedPairs : (Decoder.list (Decoder.bits.pair Decoder.bits)),
  verifyTable : (Decoder.list (Decoder.bool.pair
    (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))))

/-- Library construction (no cited definition): the state codec of the simulator `jucSigSim m`,
whose state is a state of `fsig` for every number `m` of sessions. The slots of the three
exchanges come first and are framed; the corruption flag, the registered key, the delivered
signatures and the recorded verdicts follow. A pending message is framed at least as often as an
entry of the ledger, so that recording it does not lengthen the word by more than a constant. -/
def jucSigSimCodec : WordCodec SigState := WordCodec.ofDecoder decSigState

-- Total decoding matches the former framed slots-and-ledger tuple decoder on every word.
private example (w : List Bool) :
    let slots :=
      (Decoder.pair Decoder.bool (Decoder.pair (Decoder.option Decoder.bits)
        (Decoder.pair (Decoder.option Decoder.bits) (Decoder.pair
          (Decoder.option (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)))
          (Decoder.option Decoder.bool))))).decode (undelimit w)
    let ledger :=
      (Decoder.pair Decoder.bool (Decoder.pair (Decoder.option Decoder.bits)
        (Decoder.pair (Decoder.list (Decoder.pair Decoder.bits Decoder.bits))
          (Decoder.list (Decoder.pair Decoder.bool
            (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits))))))).decode
        (dropDelimited w)
    jucSigSimCodec.decode w =
      { keyGenPending := slots.1
        pendingSign := slots.2.1
        sigOut := slots.2.2.1
        pendingVerify := slots.2.2.2.1
        verifyOut := slots.2.2.2.2
        signerCorrupt := ledger.1
        vk := ledger.2.1
        signedPairs := ledger.2.2.1
        verifyTable := ledger.2.2.2 } :=
  rfl

/-- Library infrastructure (no cited result): `jucSigSimCodec.enc` agrees with the framed
slots-and-ledger tuple encoding on every state. -/
theorem jucSigSimCodec_enc (s : SigState) :
    jucSigSimCodec.enc s =
      encProd
        (encProd encBool (encProd (encSilentOption encBits) (encProd (encSilentOption encBits)
          (encProd (encSilentOption (encProd encBits (encProd encBits encBits)))
            (encSilentOption encBool)))))
        (encProd encBool (encProd (encSilentOption encBits)
          (encProd (encList (encProd encBits encBits))
            (encList (encProd encBool (encProd encBits (encProd encBits encBits)))))))
        ((s.keyGenPending, s.pendingSign, s.sigOut, s.pendingVerify, s.verifyOut),
          (s.signerCorrupt, s.vk, s.signedPairs, s.verifyTable)) := by
  rfl

/-! ### Ledger lookups in polynomial time -/

variable {α : Type} {encIn : α ↪ List Bool}

/-- `lookupVerify` is a search for the first entry on the triple. -/
private theorem lookupVerify_eq (tbl : List (Bool × List Bool × List Bool × List Bool))
    (pk msg sig : List Bool) :
    lookupVerify tbl pk msg sig =
      (tbl.find? fun e => e.2.1 == pk && e.2.2.1 == msg && e.2.2.2 == sig).map Prod.fst := by
  induction tbl with
  | nil => rfl
  | cons e tbl ih =>
    obtain ⟨ok, pk₀, msg₀, sig₀⟩ := e
    rw [lookupVerify]
    by_cases h : pk₀ = pk ∧ msg₀ = msg ∧ sig₀ = sig
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
        List.find?_cons_of_pos (h := by simpa [and_assoc] using h)]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ih,
        List.find?_cons_of_neg (h := by simpa [and_assoc] using h)]

@[local fun_prop]
private theorem computable_lookupVerify
    {tbl : α → List (Bool × List Bool × List Bool × List Bool)} {pk msg sig : α → List Bool}
    (ht : ComputableInPolyTime tbl encIn (encList (encProd encBool encSigVerifyTriple)))
    (hpk : ComputableInPolyTime pk encIn encBits) (hmsg : ComputableInPolyTime msg encIn encBits)
    (hsig : ComputableInPolyTime sig encIn encBits) :
    ComputableInPolyTime (fun a => lookupVerify (tbl a) (pk a) (msg a) (sig a)) encIn
      (encSilentOption encBool) := by
  have hfind := ComputableInPolyTime.findWith
    (test := fun x : (List Bool × List Bool × List Bool) ×
      (Bool × List Bool × List Bool × List Bool) =>
        x.2.2.1 == x.1.1 && x.2.2.2.1 == x.1.2.1 && x.2.2.2.2 == x.1.2.2)
    (encP := encSigVerifyTriple) (by fun_prop) (hpk.prod (hmsg.prod hsig)) ht
  have hmap : ComputableInPolyTime
      (fun a => ((tbl a).find? fun e =>
        e.2.1 == pk a && e.2.2.1 == msg a && e.2.2.2 == sig a).map Prod.fst)
      encIn (encSilentOption encBool) := by fun_prop
  exact hmap.of_enc_eq fun a => by rw [lookupVerify_eq]

@[local fun_prop]
private theorem computable_hasSignedMsg {pairs : α → List (List Bool × List Bool)}
    {msg : α → List Bool}
    (hp : ComputableInPolyTime pairs encIn (encList (encProd encBits encBits)))
    (hm : ComputableInPolyTime msg encIn encBits) :
    ComputableInPolyTime (fun a => hasSignedMsg (pairs a) (msg a)) encIn encBool :=
  ComputableInPolyTime.anyWith
    (test := fun x : List Bool × (List Bool × List Bool) => x.2.2 == x.1) (by fun_prop) hm hp

@[local fun_prop]
private theorem computable_hasSignedPair {pairs : α → List (List Bool × List Bool)}
    {msg sig : α → List Bool}
    (hp : ComputableInPolyTime pairs encIn (encList (encProd encBits encBits)))
    (hm : ComputableInPolyTime msg encIn encBits) (hs : ComputableInPolyTime sig encIn encBits) :
    ComputableInPolyTime (fun a => hasSignedPair (pairs a) (msg a) (sig a)) encIn encBool :=
  ComputableInPolyTime.anyWith
    (test := fun x : (List Bool × List Bool) × (List Bool × List Bool) =>
      x.2.1 == x.1.2 && x.2.2 == x.1.1) (by fun_prop) (hm.prod hs) hp

@[local fun_prop]
private theorem computable_hasAcceptedPk
    {tbl : α → List (Bool × List Bool × List Bool × List Bool)} {pk : α → List Bool}
    (ht : ComputableInPolyTime tbl encIn (encList (encProd encBool encSigVerifyTriple)))
    (hpk : ComputableInPolyTime pk encIn encBits) :
    ComputableInPolyTime (fun a => hasAcceptedPk (tbl a) (pk a)) encIn encBool :=
  ComputableInPolyTime.anyWith
    (test := fun x : List Bool × (Bool × List Bool × List Bool × List Bool) =>
      x.2.1 && x.2.2.1 == x.1) (by fun_prop) hpk ht

/-! ### The transitions of `fsig` in polynomial time -/

/-- The party port of `fsig` for a fixed party is polynomial time on encoded states. -/
private theorem computable_fsigOnInput (i : Fin 2) :
    ComputableInPolyTime (fun p : SigState × SigInput => fsigOnInput i p.2 p.1)
      (encProd encSigState sigIOPort.query) (encProd (encSilentOption sigIOPort.reply)
        encSigState) := by
  have hs : ComputableInPolyTime (fun p : SigState × SigInput => p.1)
      (encProd encSigState sigIOPort.query) encSigState := by fun_prop
  have hx : ComputableInPolyTime (fun p : SigState × SigInput => p.2)
      (encProd encSigState sigIOPort.query) sigIOPort.query := by fun_prop
  have hslots := encSigState_toSigSlots_polyTime hs
  have hstep : ComputableInPolyTime
      (fun p : SigState × SigInput => p.1.toSigSlots.onInput p.1.vk i p.2)
      (encProd encSigState sigIOPort.query) (encProd (encSilentOption sigIOPort.reply)
        encSigSlots) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · exact computable_sigSlots_onSigner.comp ((hslots.prod (encSigState_vk_polyTime hs)).prod hx)
    · exact computable_sigSlots_onVerifier.comp (hslots.prod hx)
  exact hstep.fst'.prod
    (encSigState_mk_polyTime hstep.snd'
      (encSigState_signerCorrupt_polyTime hs)
      (encSigState_vk_polyTime hs)
      (encSigState_signedPairs_polyTime hs)
      (encSigState_verifyTable_polyTime hs))

/-- `SigState.acceptsSig` without a case distinction on the key. -/
private def acceptsSigB (s : SigState) (msg sig : List Bool) : Bool :=
  s.vk.isSome && (lookupVerify s.verifyTable (s.vk.getD []) msg sig).getD true

private theorem acceptsSig_eq (s : SigState) (msg sig : List Bool) :
    s.acceptsSig msg sig = acceptsSigB s msg sig := by
  unfold SigState.acceptsSig acceptsSigB
  cases s.vk with
  | none => rfl
  | some pk =>
    change (lookupVerify s.verifyTable pk msg sig != some false) =
      (lookupVerify s.verifyTable pk msg sig).getD true
    generalize lookupVerify s.verifyTable pk msg sig = o
    rcases o with _ | _ | _ <;> rfl

/-- The state after `SigBackQ.deliverSign sig`, without a case distinction on the request. -/
private def stepDeliverSign (s : SigState) (sig : List Bool) : SigState :=
  if s.pendingSign.isSome && acceptsSigB s (s.pendingSign.getD []) sig then
    { s with pendingSign := none, sigOut := some sig,
             signedPairs := (sig, s.pendingSign.getD []) :: s.signedPairs }
  else s

private theorem fsigOnBackdoor_deliverSign_step (sig : List Bool) (s : SigState) :
    fsigOnBackdoor (.deliverSign sig) s = (.ack, stepDeliverSign s sig) := by
  cases h : s.pendingSign <;> simp [fsigOnBackdoor, stepDeliverSign, h, acceptsSig_eq]

/-- Whether the registered key is `pk`. -/
private def keyIs (s : SigState) (pk : List Bool) : Bool := s.vk.isSome && s.vk.getD [] == pk

/-- `SigState.verdict` with Boolean conditions. -/
private def verdictB (s : SigState) (pk msg sig : List Bool) (ok : Bool) :
    Bool × List (Bool × List Bool × List Bool × List Bool) :=
  if keyIs s pk && hasSignedPair s.signedPairs msg sig then (true, s.verifyTable)
  else if keyIs s pk && !s.signerCorrupt && !hasSignedMsg s.signedPairs msg then
    (false, (false, pk, msg, sig) :: s.verifyTable)
  else if (lookupVerify s.verifyTable pk msg sig).isSome then
    ((lookupVerify s.verifyTable pk msg sig).getD false, s.verifyTable)
  else (ok, (ok, pk, msg, sig) :: s.verifyTable)

private theorem verdict_eq (s : SigState) (pk msg sig : List Bool) (ok : Bool) :
    s.verdict pk msg sig ok = verdictB s pk msg sig ok := by
  have hk : keyIs s pk = decide (s.vk = some pk) := by
    unfold keyIs
    cases s.vk with
    | none => simp
    | some v => simp [beq_eq_decide]
  unfold SigState.verdict verdictB
  rw [hk]
  cases hl : lookupVerify s.verifyTable pk msg sig <;>
    by_cases h1 : s.vk = some pk <;>
    by_cases h2 : hasSignedPair s.signedPairs msg sig = true <;>
    by_cases h3 : s.signerCorrupt = true <;>
    by_cases h4 : hasSignedMsg s.signedPairs msg = true <;>
    simp [h1, h2, h3, h4]

/-- The pending verification request, or empty words. -/
private def pendingTriple (s : SigState) : List Bool × List Bool × List Bool :=
  s.pendingVerify.getD ([], [], [])

/-- The state after `SigBackQ.deliverVerify ok`, without a case distinction on the request. -/
private def stepDeliverVerify (s : SigState) (ok : Bool) : SigState :=
  if s.pendingVerify.isSome then
    { s with
      pendingVerify := none
      verifyOut := some (verdictB s (pendingTriple s).1 (pendingTriple s).2.1
        (pendingTriple s).2.2 ok).1
      verifyTable := (verdictB s (pendingTriple s).1 (pendingTriple s).2.1
        (pendingTriple s).2.2 ok).2 }
  else s

private theorem fsigOnBackdoor_deliverVerify_step (ok : Bool) (s : SigState) :
    fsigOnBackdoor (.deliverVerify ok) s = (.ack, stepDeliverVerify s ok) := by
  cases h : s.pendingVerify with
  | none => simp [fsigOnBackdoor, stepDeliverVerify, h]
  | some t =>
    obtain ⟨pk, msg, sig⟩ := t
    simp [fsigOnBackdoor, stepDeliverVerify, pendingTriple, h, verdict_eq]

@[local fun_prop]
private theorem computable_pendingTriple {s : α → SigState}
    (hs : ComputableInPolyTime s encIn encSigState) :
    ComputableInPolyTime (fun a => pendingTriple (s a)) encIn encSigVerifyTriple := by
  unfold pendingTriple
  fun_prop

private theorem computable_verdictB_aux :
    ComputableInPolyTime
      (fun p : SigState × ((List Bool × List Bool × List Bool) × Bool) =>
        verdictB p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2)
      (encProd encSigState (encProd encSigVerifyTriple encBool))
      (encProd encBool (encList (encProd encBool encSigVerifyTriple))) := by
  polytime [verdictB, keyIs]

@[local fun_prop]
private theorem computable_verdictB {s : α → SigState} {pk msg sig : α → List Bool}
    {ok : α → Bool} (hs : ComputableInPolyTime s encIn encSigState)
    (hpk : ComputableInPolyTime pk encIn encBits) (hmsg : ComputableInPolyTime msg encIn encBits)
    (hsig : ComputableInPolyTime sig encIn encBits) (hok : ComputableInPolyTime ok encIn encBool) :
    ComputableInPolyTime (fun a => verdictB (s a) (pk a) (msg a) (sig a) (ok a)) encIn
      (encProd encBool (encList (encProd encBool encSigVerifyTriple))) :=
  computable_verdictB_aux.comp (hs.prod ((hpk.prod (hmsg.prod hsig)).prod hok))

@[local fun_prop]
private theorem computable_acceptsSigB {s : α → SigState} {msg sig : α → List Bool}
    (hs : ComputableInPolyTime s encIn encSigState) (hmsg : ComputableInPolyTime msg encIn encBits)
    (hsig : ComputableInPolyTime sig encIn encBits) :
    ComputableInPolyTime (fun a => acceptsSigB (s a) (msg a) (sig a)) encIn encBool := by
  unfold acceptsSigB
  fun_prop

private theorem computable_stepDeliverSign :
    ComputableInPolyTime (fun p : SigState × List Bool => stepDeliverSign p.1 p.2)
      (encProd encSigState encBits) encSigState := by
  have hs : ComputableInPolyTime (fun p : SigState × List Bool => p.1)
      (encProd encSigState encBits) encSigState := by fun_prop
  have hsig : ComputableInPolyTime (fun p : SigState × List Bool => p.2)
      (encProd encSigState encBits) encBits := by fun_prop
  have hslots := encSigState_toSigSlots_polyTime hs
  have hmsg : ComputableInPolyTime (fun p : SigState × List Bool => p.1.pendingSign.getD [])
      (encProd encSigState encBits) encBits :=
    (encSigSlots_pendingSign_polyTime hslots).optionGetDWithInput (ComputableInPolyTime.const [])
  have hcond : ComputableInPolyTime
      (fun p : SigState × List Bool =>
        p.1.pendingSign.isSome && acceptsSigB p.1 (p.1.pendingSign.getD []) p.2)
      (encProd encSigState encBits) encBool := by
    fun_prop
  have hnextSlots : ComputableInPolyTime
      (fun p : SigState × List Bool =>
        SigSlots.mk p.1.keyGenPending none (some p.2) p.1.pendingVerify p.1.verifyOut)
      (encProd encSigState encBits) encSigSlots :=
    encSigSlots_mk_polyTime
      (encSigSlots_keyGenPending_polyTime hslots)
      (ComputableInPolyTime.const none)
      ((ComputableInPolyTime.optionSome encBits).comp hsig)
      (encSigSlots_pendingVerify_polyTime hslots)
      (encSigSlots_verifyOut_polyTime hslots)
  have hnext : ComputableInPolyTime
      (fun p : SigState × List Bool =>
        { p.1 with pendingSign := none, sigOut := some p.2,
                   signedPairs := (p.2, p.1.pendingSign.getD []) :: p.1.signedPairs })
      (encProd encSigState encBits) encSigState :=
    encSigState_mk_polyTime hnextSlots
      (encSigState_signerCorrupt_polyTime hs)
      (encSigState_vk_polyTime hs)
      ((ComputableInPolyTime.cons (encProd encBits encBits)).comp
        ((hsig.prod hmsg).prod (encSigState_signedPairs_polyTime hs)))
      (encSigState_verifyTable_polyTime hs)
  exact ComputableInPolyTime.ite hcond hnext hs

/-- The backdoor of `fsig` is polynomial time on encoded states. -/
private theorem computable_fsigOnBackdoor :
    ComputableInPolyTime (fun p : SigState × SigBackQ => fsigOnBackdoor p.2 p.1)
      (encProd encSigState sigBackPort.query) (encProd sigBackPort.reply encSigState) := by
  change ComputableInPolyTime _ (encProd encSigState encSigBackQ) (encProd encSigBackR encSigState)
  refine (encSigBackQ_elim_polyTime
    (g0 := fun p : SigState × Unit => fsigOnBackdoor .pollKeyGen p.1)
    (g1 := fun p : SigState × List Bool => fsigOnBackdoor (.deliverKeyGen p.2) p.1)
    (g2 := fun p : SigState × Unit => fsigOnBackdoor .pollSign p.1)
    (g3 := fun p : SigState × List Bool => fsigOnBackdoor (.deliverSign p.2) p.1)
    (g4 := fun p : SigState × Unit => fsigOnBackdoor .pollVerify p.1)
    (g5 := fun p : SigState × Bool => fsigOnBackdoor (.deliverVerify p.2) p.1)
    ?_ ?_ ?_ ?_ ?_ ?_).of_enc_eq fun ⟨_, b⟩ => by cases b <;> rfl
  · simp only [fsigOnBackdoor]; polytime
  · simp only [fsigOnBackdoor, SigState.acceptsKey, ← Option.not_isSome]; polytime
  · simp only [fsigOnBackdoor]; polytime
  · simp only [fsigOnBackdoor_deliverSign_step]
    exact (ComputableInPolyTime.const SigBackR.ack).prod computable_stepDeliverSign
  · simp only [fsigOnBackdoor]; polytime
  · simp only [fsigOnBackdoor_deliverVerify_step]; polytime [stepDeliverVerify]

/-! ### Session tags -/

/-- The number of leading `true`s of a word. -/
private def leadingOnes (w : List Bool) : ℕ := w.findIdx fun b => !b

private theorem leadingOnes_cons_true (w : List Bool) :
    leadingOnes (true :: w) = leadingOnes w + 1 := by
  simp [leadingOnes, List.findIdx_cons]

private theorem splitSessionTag_eq (w : List Bool) :
    splitSessionTag w =
      if leadingOnes w < w.length then some (leadingOnes w, w.drop (leadingOnes w + 1))
      else none := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simp [splitSessionTag, leadingOnes, List.findIdx_cons]
    | true =>
      rw [splitSessionTag, ih, leadingOnes_cons_true]
      by_cases h : leadingOnes w < w.length <;> simp [h]

/-- The session of a tagged message, if the word is the tag of one of the `m` sessions on a
message. -/
private def tagIndex (m : ℕ) [NeZero m] (w : List Bool) : Option (Fin m) :=
  if (w.any fun b => !b) && decide (leadingOnes w < m) then
    some ⟨leadingOnes w % m, Nat.mod_lt _ (NeZero.pos m)⟩
  else none

private theorem untagSession_map_fst (m : ℕ) [NeZero m] (w : List Bool) :
    (untagSession (m := m) w).map Prod.fst = tagIndex m w := by
  have hany : (w.any fun b => !b) = decide (leadingOnes w < w.length) := by
    rw [Bool.eq_iff_iff]
    simp [leadingOnes, List.findIdx_lt_length]
  unfold untagSession tagIndex
  rw [splitSessionTag_eq, hany]
  by_cases h1 : leadingOnes w < w.length
  · by_cases h2 : leadingOnes w < m
    · simp [h1, h2, Nat.mod_eq_of_lt h2]
    · simp [h1, h2]
  · simp [h1]

/-- The delivery to the session named by the tag of `w`, without a case distinction. -/
private theorem map_fst_eq_ite {β : Type} (m : ℕ) [NeZero m] (w : List Bool) (f : Fin m → β) :
    (untagSession (m := m) w).map (fun p => f p.1) =
      if (tagIndex m w).isSome then some (f ((tagIndex m w).getD 0)) else none := by
  rw [← untagSession_map_fst]
  cases untagSession (m := m) w <;> rfl

private theorem computable_leadingOnes : ComputableInPolyTime leadingOnes encBits encUnary :=
  ComputableInPolyTime.findIdxWithInput (xs := fun w : List Bool => w) (pred := fun _ b => !b)
    ComputableInPolyTime.bitsToList (by fun_prop)

@[local fun_prop]
private theorem computable_tagIndex (m : ℕ) [NeZero m] {w : α → List Bool}
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => tagIndex m (w a)) encIn
      (encSilentOption (encFinEnum (Fin m))) := by
  have hl := computable_leadingOnes.comp hw
  have hfin : ComputableInPolyTime
      (fun a => (⟨leadingOnes (w a) % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m))
      encIn (encFinEnum (Fin m)) :=
    (ComputableInPolyTime.unary_finMod (NeZero.pos m) (encFinEnum (Fin m))).comp hl
  have hany : ComputableInPolyTime (fun a => (w a).any fun b => !b) encIn encBool :=
    ComputableInPolyTime.anyWithInput (test := fun _ b => !b)
      (ComputableInPolyTime.bitsToList.comp hw) (by fun_prop)
  have hlt : ComputableInPolyTime (fun a => decide (leadingOnes (w a) < m)) encIn encBool := by
    fun_prop
  unfold tagIndex
  fun_prop

/-! ### Backdoor queries -/

@[local fun_prop]
private theorem computable_subBackdoor {m : ℕ} [NeZero m] {j : α → Fin m} {b : α → SigBackQ}
    (hj : ComputableInPolyTime j encIn (encFinEnum (Fin m)))
    (hb : ComputableInPolyTime b encIn encSigBackQ) :
    ComputableInPolyTime (fun a => (⟨j a, b a⟩ : SubSessionBackdoor (Fin m) SigBackQ)) encIn
      (jucBackPort m).query :=
  (hj.prod hb).of_enc_eq fun _ => rfl

/-! ### The shared copy behind the routing, and the forwarded delivery -/

/-- A function of an index and a payload is polynomial time when it is so at each index. -/
private theorem computable_onFin {k : ℕ} {γ β δ : Type} {eg : γ ↪ List Bool}
    {eb : β ↪ List Bool} {ed : δ ↪ List Bool} {f : γ → Fin k → β → δ}
    (h : ∀ i, ComputableInPolyTime (fun p : γ × β => f p.1 i p.2) (encProd eg eb) ed) :
    ComputableInPolyTime (fun p : γ × (Fin k × β) => f p.1 p.2.1 p.2.2)
      (encProd eg (encProd (encFinEnum (Fin k)) eb)) ed := by
  have hg : ComputableInPolyTime (fun p : γ × (Fin k × β) => (p.1, p.2.2))
      (encProd eg (encProd (encFinEnum (Fin k)) eb)) (encProd eg eb) := by fun_prop
  exact ComputableInPolyTime.finite_cases (tagEncoding := encFinEnum (Fin k))
    (tag := fun p : γ × (Fin k × β) => p.2.1) (branch := fun i p => f p.1 i p.2.2)
    (by fun_prop) fun i => (h i).comp hg

/-- Library infrastructure (no cited result): a call of party `i` to the shared copy of `fsig`
behind the routing for `C` is polynomial time in the state word and the input. -/
theorem computable_sigRoutedCall (C : Finset (Fin 2)) (i : Fin 2) :
    ComputableInPolyTime (fun p : SigState × SigInput => sigRoutedCall C i p.2 p.1)
      (encProd jucSigSimCodec.enc sigIOPort.query)
      (encProd (encSilentOption sigIOPort.reply) jucSigSimCodec.enc) := by
  change ComputableInPolyTime _ (encProd encSigState sigIOPort.query)
    (encProd (encSilentOption sigIOPort.reply) encSigState)
  by_cases h : i ∈ C
  · simp only [sigRoutedCall, h, ↓reduceIte]
    fun_prop
  · simp only [sigRoutedCall, h, ↓reduceIte]
    exact computable_fsigOnInput i

/-- Library infrastructure (no cited result): a network query to the shared copy of `fsig`
behind the routing for `C` is polynomial time in the state word and the query. -/
theorem computable_sigRoutedNet (C : Finset (Fin 2)) :
    ComputableInPolyTime
      (fun p : SigState × RoutedNetQ 2 SigInput SigBackQ => sigRoutedNet C p.2 p.1)
      (encProd jucSigSimCodec.enc sigIdealNetPort.query)
      (encProd sigIdealNetPort.reply jucSigSimCodec.enc) := by
  change ComputableInPolyTime _ (encProd encSigState sigIdealNetPort.query)
    (encProd sigIdealNetPort.reply encSigState)
  have hparty : ComputableInPolyTime
      (fun p : SigState × (Fin 2 × SigInput) => sigRoutedNet C (.inl p.2) p.1)
      (encProd encSigState (encProd (encFinEnum (Fin 2)) sigIOPort.query))
      (encProd sigIdealNetPort.reply encSigState) :=
    computable_onFin (f := fun s i x => sigRoutedNet C (.inl (i, x)) s) fun i => by
      have hin := computable_fsigOnInput i
      by_cases h : i ∈ C
      · simp only [sigRoutedNet_inl, h, ↓reduceIte]
        exact ((ComputableInPolyTime.sumInl sigPartyPort.reply sigBackPort.reply).comp
          ((ComputableInPolyTime.fst (encSilentOption sigIOPort.reply) encSigState).comp hin)).prod
          ((ComputableInPolyTime.snd (encSilentOption sigIOPort.reply) encSigState).comp hin)
      · simp only [sigRoutedNet_inl, h, ↓reduceIte]
        exact (ComputableInPolyTime.const (encOut := sigIdealNetPort.reply) (Sum.inl none)).prod
          (ComputableInPolyTime.fst encSigState sigIOPort.query)
  have hback : ComputableInPolyTime
      (fun p : SigState × SigBackQ => sigRoutedNet C (.inr p.2) p.1)
      (encProd encSigState sigBackPort.query) (encProd sigIdealNetPort.reply encSigState) :=
    ((ComputableInPolyTime.sumInr sigPartyPort.reply sigBackPort.reply).comp
      ((ComputableInPolyTime.fst sigBackPort.reply encSigState).comp
        computable_fsigOnBackdoor)).prod
      ((ComputableInPolyTime.snd sigBackPort.reply encSigState).comp computable_fsigOnBackdoor)
  exact (ComputableInPolyTime.sumElimSnd
    (left := fun s (x : Fin 2 × SigInput) => sigRoutedNet C (.inl x) s)
    (right := fun s (b : SigBackQ) => sigRoutedNet C (.inr b) s) hparty hback).of_enc_eq
      fun p => by rcases p with ⟨s, _ | _⟩ <;> rfl

/-- The delivery that accompanies `SigBackQ.deliverSign sig` with an honest signer. -/
private def fwdSign (m : ℕ) [NeZero m] (e : SigState) (sig : List Bool) :
    Option (SubSessionBackdoor (Fin m) SigBackQ) :=
  if e.pendingSign.isSome && acceptsSigB e (e.pendingSign.getD []) sig &&
      (tagIndex m (e.pendingSign.getD [])).isSome then
    some ⟨(tagIndex m (e.pendingSign.getD [])).getD 0, .deliverSign sig⟩
  else none

/-- The delivery that accompanies `SigBackQ.deliverVerify ok` with an honest verifier. -/
private def fwdVerify (m : ℕ) [NeZero m] (e : SigState) (ok : Bool) :
    Option (SubSessionBackdoor (Fin m) SigBackQ) :=
  if e.pendingVerify.isSome && (tagIndex m (pendingTriple e).2.1).isSome then
    some ⟨(tagIndex m (pendingTriple e).2.1).getD 0,
      .deliverVerify (verdictB e (pendingTriple e).1 (pendingTriple e).2.1
        (pendingTriple e).2.2 ok).1⟩
  else none

private theorem jucForward_deliverSign (m : ℕ) [NeZero m] (C : Finset (Fin 2)) (e : SigState)
    (sig : List Bool) :
    jucForward (m := m) C e (.inr (.deliverSign sig)) =
      if (0 : Fin 2) ∈ C then none else fwdSign m e sig := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp [jucForward, h0]
  · simp only [jucForward, h0, ↓reduceIte, fwdSign, acceptsSig_eq]
    cases e.pendingSign with
    | none => simp
    | some w =>
      by_cases ha : acceptsSigB e w sig = true
      · simp only [ha, ↓reduceIte, Option.isSome_some, Option.getD_some, Bool.true_and]
        exact map_fst_eq_ite m w fun j =>
          (⟨j, .deliverSign sig⟩ : SubSessionBackdoor (Fin m) SigBackQ)
      · simp [ha]

private theorem jucForward_deliverVerify (m : ℕ) [NeZero m] (C : Finset (Fin 2)) (e : SigState)
    (ok : Bool) :
    jucForward (m := m) C e (.inr (.deliverVerify ok)) =
      if (1 : Fin 2) ∈ C then none else fwdVerify m e ok := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp [jucForward, h1]
  · cases hp : e.pendingVerify with
    | none => simp [jucForward, h1, fwdVerify, hp]
    | some t =>
      obtain ⟨pk, w, sig⟩ := t
      simp only [jucForward, h1, ↓reduceIte, fwdVerify, pendingTriple, verdict_eq, hp,
        Option.isSome_some, Option.getD_some, Bool.true_and]
      exact map_fst_eq_ite m w fun j =>
        (⟨j, .deliverVerify (verdictB e pk w sig ok).1⟩ : SubSessionBackdoor (Fin m) SigBackQ)

/-- Library infrastructure (no cited result): the delivery `jucForward` to the copy of a
session is polynomial time in the state word and the network query. Reading the session from
the tag of the pending message is a search for the first `false` bit. -/
theorem computable_jucForward (m : ℕ) [NeZero m] (C : Finset (Fin 2)) :
    ComputableInPolyTime
      (fun p : SigState × RoutedNetQ 2 SigInput SigBackQ => jucForward (m := m) C p.1 p.2)
      (encProd jucSigSimCodec.enc sigIdealNetPort.query)
      (encSilentOption (jucBackPort m).query) := by
  change ComputableInPolyTime _ (encProd encSigState sigIdealNetPort.query) _
  have hsign : ComputableInPolyTime
      (fun p : SigState × List Bool => jucForward (m := m) C p.1 (.inr (.deliverSign p.2)))
      (encProd encSigState encBits) (encSilentOption (jucBackPort m).query) := by
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [jucForward_deliverSign, h0, ↓reduceIte]
      exact ComputableInPolyTime.const none
    · simp only [jucForward_deliverSign, h0, ↓reduceIte]
      polytime [fwdSign]
  have hverify : ComputableInPolyTime
      (fun p : SigState × Bool => jucForward (m := m) C p.1 (.inr (.deliverVerify p.2)))
      (encProd encSigState encBool) (encSilentOption (jucBackPort m).query) := by
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [jucForward_deliverVerify, h1, ↓reduceIte]
      exact ComputableInPolyTime.const none
    · simp only [jucForward_deliverVerify, h1, ↓reduceIte]
      polytime [fwdVerify]
  have hback : ComputableInPolyTime
      (fun p : SigState × SigBackQ => jucForward (m := m) C p.1 (.inr p.2))
      (encProd encSigState encSigBackQ) (encSilentOption (jucBackPort m).query) :=
    (encSigBackQ_elim_polyTime
      (g0 := fun p : SigState × Unit => jucForward (m := m) C p.1 (.inr .pollKeyGen))
      (g1 := fun p : SigState × List Bool => jucForward (m := m) C p.1 (.inr (.deliverKeyGen p.2)))
      (g2 := fun p : SigState × Unit => jucForward (m := m) C p.1 (.inr .pollSign))
      (g3 := fun p : SigState × List Bool => jucForward (m := m) C p.1 (.inr (.deliverSign p.2)))
      (g4 := fun p : SigState × Unit => jucForward (m := m) C p.1 (.inr .pollVerify))
      (g5 := fun p : SigState × Bool => jucForward (m := m) C p.1 (.inr (.deliverVerify p.2)))
      (ComputableInPolyTime.const none) (ComputableInPolyTime.const none)
      (ComputableInPolyTime.const none) hsign (ComputableInPolyTime.const none) hverify).of_enc_eq
        fun ⟨_, b⟩ => by cases b <;> rfl
  exact (ComputableInPolyTime.sumElimSnd
    (left := fun s (x : Fin 2 × SigInput) => jucForward (m := m) C s (.inl x))
    (right := fun s (b : SigBackQ) => jucForward (m := m) C s (.inr b))
    (ComputableInPolyTime.const none) hback).of_enc_eq
      fun p => by rcases p with ⟨s, _ | _⟩ <;> rfl

/-! ### The facts that the certificate of the simulator uses -/

/-- Library infrastructure (no cited result): decoding a state word under `jucSigSimCodec` is
polynomial time, on every word. -/
theorem computable_jucSigSimCodec_decode :
    ComputableInPolyTime jucSigSimCodec.decode encBits jucSigSimCodec.enc :=
  decSigState.computableInPolyTime

/-- Library infrastructure (no cited result): the length of a state word under `jucSigSimCodec`,
by field. A pending signing request, a released signature and a pending verification request
count four times, a verdict, the key and the delivered signatures twice, and the recorded
verdicts once. -/
theorem length_jucSigSimCodec_enc (s : SigState) :
    (jucSigSimCodec.enc s).length =
      4 * (encSilentOption encBits s.pendingSign).length + 4 *
        (encSilentOption encBits s.sigOut).length +
        4 * (encSilentOption encSigVerifyTriple s.pendingVerify).length +
        2 * (encSilentOption encBool s.verifyOut).length + 2 *
          (encSilentOption encBits s.vk).length +
        2 * (encList (encProd encBits encBits) s.signedPairs).length +
        (encList (encProd encBool encSigVerifyTriple) s.verifyTable).length + 18 := by
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  simp only [jucSigSimCodec, WordCodec.ofDecoder, encSigState_apply, encSigStateFields,
    encSigSlots_apply, encSigSlotsFields, encSigVerifyTriple, length_encProd, hb]
  omega

/-- Library infrastructure (no cited result): whether party `i` has an unanswered request in
the shared copy of `fsig` is polynomial time in the state word. -/
theorem computable_unanswered_isSome (i : Fin 2) :
    ComputableInPolyTime (fun e : SigState => (e.unanswered i).isSome) jucSigSimCodec.enc
      encBool := by
  have h0 : ComputableInPolyTime (fun e : SigState => e.pendingSign.isSome) encSigState
      encBool := by fun_prop
  have h1 : ComputableInPolyTime (fun e : SigState => e.pendingVerify.isSome) encSigState
      encBool := by fun_prop
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact h0.of_enc_eq fun e => by simp [SigSlots.unanswered]
  · exact h1.of_enc_eq fun e => by simp [SigSlots.unanswered]

/-- Library infrastructure (no cited result): the key that the simulator `jucSigSim m` delivers
to the copy of a session on `JucNetQ.key`, read from the shared copy of `fsig` after the request
for a key is registered, is polynomial time in the state word. -/
theorem computable_jucSimKey (C : Finset (Fin 2)) :
    ComputableInPolyTime
      (fun e : SigState =>
        sigKeyOf (sigRoutedCall C 0 SigInput.pollKey (sigRoutedCall C 0 SigInput.keyGen e).2).1)
      jucSigSimCodec.enc (encSilentOption encBits) := by
  by_cases h : (0 : Fin 2) ∈ C
  · exact (ComputableInPolyTime.const (encIn := encSigState) (encOut := encSilentOption encBits)
      none).of_enc_eq fun e => by simp [sigRoutedCall, h, sigKeyOf]
  · have hvk : ComputableInPolyTime (fun e : SigState => e.vk) encSigState
      (encSilentOption encBits) := by
      fun_prop
    exact hvk.of_enc_eq fun e => by
      simp only [sigRoutedCall, h, ↓reduceIte, fsigOnInput_zero, SigSlots.onSigner]
      cases e.vk <;> rfl

end Cslib.Crypto.Protocols.UC
