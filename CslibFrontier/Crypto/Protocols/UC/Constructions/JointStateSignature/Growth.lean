/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Codec

/-!
# Length bounds for the joint-state signature simulator

Bounds on the lengths of the words that one activation of the simulator `jucSigSim m` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Defs.lean` produces, under
the state presentation `jucSigSimCodec` and the ports of
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Ports.lean`. A strict
polynomial-time certificate (`Cslib.Crypto.Protocols.UC.PPTCertificate`) asks that an activation
lengthen the state word by a polynomial of the parameter and of the request alone. The simulator
stores what it is sent, so each transition is bounded additively: by the request word for a
network query, and by the reply that a poll has read for a recorded request. The joint-state
construction is that of [CanettiRabin2003]; polynomial time follows [Canetti2020], Section 3.2,
measured on word interfaces (#5293).

## Main results

* `Cslib.Crypto.Protocols.UC.length_enc_sigRoutedCall_keyGen_le`,
  `Cslib.Crypto.Protocols.UC.length_enc_sigRoutedCall_tagInput_le`: key generation lengthens the
  state word by a constant, and a recorded request by a multiple of the reply that reported it
  and of the number of sessions.
* `Cslib.Crypto.Protocols.UC.length_sigRoutedNet_le`: a network query lengthens the state word by
  a multiple of the query word, and its reply is at most three bits longer than the state word.
* `Cslib.Crypto.Protocols.UC.length_reply_jucParty_le`: relaying the reply of a party adds at
  most one bit.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Lengths of replies and queries -/

private theorem length_realReply_party (m : ℕ) [NeZero m] (o : Option SigOutput) :
    ((jucRealNetPort m).reply (Sum.inl o)).length = (encOption sigIOPort.reply o).length + 1 :=
  rfl

private theorem length_realReply_net (m : ℕ) [NeZero m] (r : RoutedNetR SigOutput SigBackR) :
    ((jucRealNetPort m).reply (Sum.inr (Sum.inr r))).length =
      (sigIdealNetPort.reply r).length + 2 := rfl

private theorem length_realQuery_net (m : ℕ) [NeZero m] (q : RoutedNetQ 2 SigInput SigBackQ) :
    ((jucRealNetPort m).query (Sum.inr (Sum.inr q))).length =
      (sigIdealNetPort.query q).length + 2 := rfl

private theorem length_idealReply_party (o : Option SigOutput) :
    (sigIdealNetPort.reply (Sum.inl o)).length = (encOption sigIOPort.reply o).length + 1 := rfl

private theorem length_idealReply_back (b : SigBackR) :
    (sigIdealNetPort.reply (Sum.inr b)).length = (sigBackPort.reply b).length + 1 := rfl

private theorem length_reply_key (pk : List Bool) :
    (sigIOPort.reply (SigOutput.key pk)).length = pk.length + 1 := rfl

private theorem length_reply_signature (sig : List Bool) :
    (sigIOPort.reply (SigOutput.signature sig)).length = sig.length + 2 := rfl

private theorem length_reply_verified (b : Bool) :
    (sigIOPort.reply (SigOutput.verified b)).length = (encBool b).length + 2 := rfl

private theorem length_back_keyGenPending (b : Bool) :
    (sigBackPort.reply (SigBackR.keyGenPending b)).length = (encBool b).length + 1 := rfl

private theorem length_back_signPending (o : Option (List Bool)) :
    (sigBackPort.reply (SigBackR.signPending o)).length = (encOption encBits o).length + 2 := rfl

private theorem length_back_verifyPending (o : Option (List Bool × List Bool × List Bool)) :
    (sigBackPort.reply (SigBackR.verifyPending o)).length =
      (encOption (encPair encBits (encPair encBits encBits)) o).length + 3 := rfl

private theorem length_back_ack : (sigBackPort.reply SigBackR.ack).length = 3 := rfl

/-- The length of the words in a party input. -/
private def inSize : SigInput → ℕ
  | .sign msg => msg.length
  | .verify pk msg sig => pk.length + msg.length + sig.length
  | _ => 0

/-- The length of the word in a backdoor query. -/
private def backSize : SigBackQ → ℕ
  | .deliverKeyGen pk => pk.length
  | .deliverSign sig => sig.length
  | _ => 0

private theorem inSize_le (x : SigInput) : inSize x ≤ (sigIOPort.query x).length := by
  rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.le_add_right _ 3
  · exact Nat.zero_le _
  · have h : (sigIOPort.query (SigInput.verify pk msg sig)).length =
        (encPair encBits (encPair encBits encBits) (pk, msg, sig)).length + 5 := rfl
    have hbits : ∀ w : List Bool, encBits w = w := fun _ => rfl
    rw [h, length_encPair, length_encPair]
    simp only [inSize, hbits]
    omega
  · exact Nat.zero_le _

private theorem backSize_le (b : SigBackQ) : backSize b ≤ (sigBackPort.query b).length := by
  rcases b with _ | pk | _ | sig | _ | ok
  · exact Nat.zero_le _
  · exact Nat.le_add_right _ 2
  · exact Nat.zero_le _
  · exact Nat.le_add_right _ 4
  · exact Nat.zero_le _
  · exact Nat.zero_le _

private theorem inSize_tagInput_le {m : ℕ} (j : Fin m) (x : SigInput) :
    inSize (tagInput j x) ≤ inSize x + m := by
  have hj := j.isLt
  rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
    simp only [tagInput, inSize, tagSession, List.length_append, List.length_replicate,
      List.length_cons] <;> omega

private theorem inSize_reported_le (r : RoutedNetR SigOutput SigBackR) (x : SigInput)
    (hx : jucReported r = some x) : inSize x ≤ (sigIdealNetPort.reply r).length := by
  have hbits : ∀ w : List Bool, encBits w = w := fun _ => rfl
  rcases r with _ | (_ | (_ | msg) | (_ | ⟨pk, msg, sig⟩) | _)
  · simp [jucReported] at hx
  · simp [jucReported] at hx
  · simp [jucReported] at hx
  · obtain rfl : SigInput.sign msg = x := by simpa [jucReported] using hx
    rw [length_idealReply_back, length_back_signPending, encOption_some]
    simp only [inSize, List.length_cons, hbits]
    omega
  · simp [jucReported] at hx
  · obtain rfl : SigInput.verify pk msg sig = x := by simpa [jucReported] using hx
    rw [length_idealReply_back, length_back_verifyPending, encOption_some, List.length_cons,
      length_encPair, length_encPair]
    simp only [inSize, hbits]
    omega
  · simp [jucReported] at hx

/-! ### Transitions of the shared copy -/

private theorem fsigOnInput_zero (x : SigInput) (s : SigState) :
    fsigOnInput 0 x s = ((s.toSigSlots.onSigner s.vk x).1,
      { s with toSigSlots := (s.toSigSlots.onSigner s.vk x).2 }) := rfl

private theorem fsigOnInput_one (x : SigInput) (s : SigState) :
    fsigOnInput 1 x s = ((s.toSigSlots.onVerifier x).1,
      { s with toSigSlots := (s.toSigSlots.onVerifier x).2 }) := rfl

/-- A party input lengthens the state word by at most eight times its words. -/
private theorem length_enc_fsigOnInput_le (i : Fin 2) (x : SigInput) (e : SigState) :
    (jucSigSimCodec.enc (fsigOnInput i x e).2).length ≤
      (jucSigSimCodec.enc e).length + 8 * inSize x + 12 := by
  have hbits : ∀ w : List Bool, encBits w = w := fun _ => rfl
  rw [length_jucSigSimCodec_enc, length_jucSigSimCodec_enc]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [fsigOnInput_zero, SigSlots.onSigner, inSize] <;>
      (try split_ifs) <;>
      (try simp only [encOption_some, encOption_none, List.length_cons, List.length_nil,
        hbits]) <;>
      omega
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [fsigOnInput_one, SigSlots.onVerifier, inSize] <;>
      (try split_ifs) <;>
      (try simp only [encOption_some, encOption_none, List.length_cons, List.length_nil,
        length_encPair, hbits]) <;>
      omega

/-- The reply to a party input is not longer than the state word. -/
private theorem length_reply_fsigOnInput_le (i : Fin 2) (x : SigInput) (e : SigState) :
    (encOption sigIOPort.reply (fsigOnInput i x e).1).length ≤ (jucSigSimCodec.enc e).length := by
  have hbits : ∀ w : List Bool, encBits w = w := fun _ => rfl
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  rw [length_jucSigSimCodec_enc]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [fsigOnInput_zero, SigSlots.onSigner] <;>
      cases e.vk <;> cases e.sigOut <;>
      simp only [Option.map_some, Option.map_none, encOption_some, encOption_none,
        List.length_cons, List.length_nil, length_reply_key, length_reply_signature, hbits] <;>
      omega
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [fsigOnInput_one, SigSlots.onVerifier] <;>
      cases e.verifyOut <;>
      simp only [Option.map_some, Option.map_none, encOption_some, encOption_none,
        List.length_cons, List.length_nil, length_reply_verified, hb] <;>
      omega

private theorem length_enc_sigRoutedCall_le (C : Finset (Fin 2)) (i : Fin 2) (x : SigInput)
    (e : SigState) :
    (jucSigSimCodec.enc (sigRoutedCall C i x e).2).length ≤
      (jucSigSimCodec.enc e).length + 8 * inSize x + 12 := by
  unfold sigRoutedCall
  split_ifs
  · change (jucSigSimCodec.enc e).length ≤ _
    omega
  · exact length_enc_fsigOnInput_le i x e

private theorem length_verdict_table_le (e : SigState) (pk msg sig : List Bool) (ok : Bool) :
    (encList (encPair encBool (encPair encBits (encPair encBits encBits)))
        (e.verdict pk msg sig ok).2).length ≤
      (encList (encPair encBool (encPair encBits (encPair encBits encBits)))
        e.verifyTable).length + 4 * pk.length + 4 * msg.length + 2 * sig.length + 11 := by
  have hbits : ∀ w : List Bool, encBits w = w := fun _ => rfl
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  cases hl : lookupVerify e.verifyTable pk msg sig <;>
    simp only [SigState.verdict, hl] <;> split_ifs <;>
    simp only [encList_cons, List.length_append, length_frame, length_encPair, hbits, hb] <;>
    omega

/-- A backdoor query lengthens the state word by at most twelve times its word. -/
private theorem length_enc_fsigOnBackdoor_le (b : SigBackQ) (e : SigState) :
    (jucSigSimCodec.enc (fsigOnBackdoor b e).2).length ≤
      (jucSigSimCodec.enc e).length + 12 * backSize b + 12 := by
  have hbits : ∀ w : List Bool, encBits w = w := fun _ => rfl
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  rcases b with _ | pk | _ | sig | _ | ok
  · change (jucSigSimCodec.enc e).length ≤ _
    omega
  · rw [length_jucSigSimCodec_enc, length_jucSigSimCodec_enc]
    simp only [fsigOnBackdoor, backSize]
    split_ifs <;> (try simp only [encOption_some, List.length_cons, hbits]) <;> omega
  · change (jucSigSimCodec.enc e).length ≤ _
    omega
  · cases hp : e.pendingSign with
    | none =>
      have h : (fsigOnBackdoor (SigBackQ.deliverSign sig) e).2 = e := by
        simp only [fsigOnBackdoor, hp]
      rw [h]
      omega
    | some msg =>
      rw [length_jucSigSimCodec_enc, length_jucSigSimCodec_enc]
      simp only [fsigOnBackdoor, hp, backSize]
      split_ifs <;>
        simp only [hp, encOption_some, encOption_none, encList_cons, List.length_append,
          length_frame, length_encPair, List.length_cons, List.length_nil, hbits] <;>
        omega
  · change (jucSigSimCodec.enc e).length ≤ _
    omega
  · cases hp : e.pendingVerify with
    | none =>
      have h : (fsigOnBackdoor (SigBackQ.deliverVerify ok) e).2 = e := by
        simp only [fsigOnBackdoor, hp]
      rw [h]
      omega
    | some t =>
      obtain ⟨pk, msg, sig⟩ := t
      have hv := length_verdict_table_le e pk msg sig ok
      have hbv := hb (e.verdict pk msg sig ok).1
      rw [length_jucSigSimCodec_enc, length_jucSigSimCodec_enc]
      simp only [fsigOnBackdoor, hp, backSize, encOption_some, encOption_none, List.length_cons,
        List.length_nil, length_encPair, hbits]
      omega

/-- The reply to a backdoor query is not longer than the state word. -/
private theorem length_reply_fsigOnBackdoor_le (b : SigBackQ) (e : SigState) :
    (sigBackPort.reply (fsigOnBackdoor b e).1).length ≤ (jucSigSimCodec.enc e).length := by
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  rw [length_jucSigSimCodec_enc]
  rcases b with _ | pk | _ | sig | _ | ok <;>
    simp only [fsigOnBackdoor, length_back_keyGenPending, length_back_signPending,
      length_back_verifyPending, length_back_ack, hb] <;>
    omega

private theorem sigRoutedNet_inl (C : Finset (Fin 2)) (i : Fin 2) (x : SigInput) (e : SigState) :
    sigRoutedNet C (.inl (i, x)) e =
      if i ∈ C then (.inl (fsigOnInput i x e).1, (fsigOnInput i x e).2) else (.inl none, e) := by
  by_cases h : i ∈ C <;> simp only [sigRoutedNet, routeNet, h, ↓reduceIte] <;> rfl

private theorem sigRoutedNet_inr (C : Finset (Fin 2)) (b : SigBackQ) (e : SigState) :
    sigRoutedNet C (.inr b) e = (.inr (fsigOnBackdoor b e).1, (fsigOnBackdoor b e).2) := rfl

private theorem sigRoutedNet_bounds (C : Finset (Fin 2)) (q : RoutedNetQ 2 SigInput SigBackQ)
    (e : SigState) :
    (sigIdealNetPort.reply (sigRoutedNet C q e).1).length ≤ (jucSigSimCodec.enc e).length + 1 ∧
      (jucSigSimCodec.enc (sigRoutedNet C q e).2).length ≤
        (jucSigSimCodec.enc e).length + 12 * (sigIdealNetPort.query q).length + 12 := by
  rcases q with ⟨i, x⟩ | b
  · have hq : (sigIOPort.query x).length ≤ (sigIdealNetPort.query (Sum.inl (i, x))).length := by
      change _ ≤ (false :: encPair (encFinEnum (Fin 2)) sigIOPort.query (i, x)).length
      simp only [List.length_cons, length_encPair]
      omega
    have h1 := length_reply_fsigOnInput_le i x e
    have h2 := length_enc_fsigOnInput_le i x e
    have h3 := inSize_le x
    rw [sigRoutedNet_inl]
    split_ifs
    · refine ⟨?_, ?_⟩
      · change (sigIdealNetPort.reply (Sum.inl (fsigOnInput i x e).1)).length ≤ _
        rw [length_idealReply_party]
        omega
      · change (jucSigSimCodec.enc (fsigOnInput i x e).2).length ≤ _
        omega
    · refine ⟨?_, ?_⟩
      · change (sigIdealNetPort.reply (Sum.inl none)).length ≤ _
        rw [length_idealReply_party, encOption_none]
        simp only [List.length_nil]
        omega
      · change (jucSigSimCodec.enc e).length ≤ _
        omega
  · have h1 := length_reply_fsigOnBackdoor_le b e
    have h2 := length_enc_fsigOnBackdoor_le b e
    have h3 := backSize_le b
    have hq : (sigBackPort.query b).length ≤ (sigIdealNetPort.query (Sum.inr b)).length :=
      Nat.le_succ _
    rw [sigRoutedNet_inr]
    refine ⟨?_, ?_⟩
    · change (sigIdealNetPort.reply (Sum.inr (fsigOnBackdoor b e).1)).length ≤ _
      rw [length_idealReply_back]
      omega
    · change (jucSigSimCodec.enc (fsigOnBackdoor b e).2).length ≤ _
      omega

/-! ### The four activations of the simulator -/

/-- Library infrastructure (no cited result): the reply of `jucSigSim m` to an input of a
corrupted party is at most one bit longer than the reply of the multi-session functionality that
it passes on. -/
theorem length_reply_jucParty_le (m : ℕ) [NeZero m] (r : RoutedNetR SigOutput SigBackR) :
    ((jucRealNetPort m).reply (Sum.inl (Sum.elim id (fun _ => none) r))).length ≤
      (sigIdealNetPort.reply r).length + 1 := by
  rcases r with o | b
  · rw [length_realReply_party, length_idealReply_party]
    exact Nat.le_succ _
  · rw [length_realReply_party]
    change (encOption sigIOPort.reply none).length + 1 ≤ _
    rw [encOption_none]
    simp only [List.length_nil]
    omega

/-- Library infrastructure (no cited result): registering the request for a key in the shared
copy of `fsig` lengthens the state word under `jucSigSimCodec` by at most twelve bits. -/
theorem length_enc_sigRoutedCall_keyGen_le (C : Finset (Fin 2)) (e : SigState) :
    (jucSigSimCodec.enc (sigRoutedCall C 0 SigInput.keyGen e).2).length ≤
      (jucSigSimCodec.enc e).length + 12 := by
  have h := length_enc_sigRoutedCall_le C 0 SigInput.keyGen e
  have h0 : inSize SigInput.keyGen = 0 := rfl
  omega

/-- Library infrastructure (no cited result): passing on to the shared copy of `fsig` the request
`x` that a poll of the copy of session `j` reported in the reply `r`, tagged by the session,
lengthens the state word under `jucSigSimCodec` by at most eight times the reply word and the
number of sessions. -/
theorem length_enc_sigRoutedCall_tagInput_le {m : ℕ} (C : Finset (Fin 2)) (i : Fin 2) (j : Fin m)
    (e : SigState) (r : RoutedNetR SigOutput SigBackR) (x : SigInput)
    (hx : jucReported r = some x) :
    (jucSigSimCodec.enc (sigRoutedCall C i (tagInput j x) e).2).length ≤
      (jucSigSimCodec.enc e).length + 8 * (sigIdealNetPort.reply r).length + 8 * m + 12 := by
  have h1 := length_enc_sigRoutedCall_le C i (tagInput j x) e
  have h2 := inSize_tagInput_le j x
  have h3 := inSize_reported_le r x hx
  omega

/-- Library infrastructure (no cited result): a network query to the shared copy of `fsig`
behind the routing for `C`. The reply, as `jucSigSim m` returns it, is at most three bits longer
than the state word under `jucSigSimCodec`: a poll returns a stored word, which the codec frames
at least once. The state word grows by at most twelve times the query word: a delivered signature
is stored as the released signature and in the ledger. -/
theorem length_sigRoutedNet_le (m : ℕ) [NeZero m] (C : Finset (Fin 2))
    (q : RoutedNetQ 2 SigInput SigBackQ) (e : SigState) :
    ((jucRealNetPort m).reply (Sum.inr (Sum.inr (sigRoutedNet C q e).1))).length ≤
        (jucSigSimCodec.enc e).length + 3 ∧
      (jucSigSimCodec.enc (sigRoutedNet C q e).2).length ≤
        (jucSigSimCodec.enc e).length +
          12 * ((jucRealNetPort m).query (Sum.inr (Sum.inr q))).length + 12 := by
  obtain ⟨h1, h2⟩ := sigRoutedNet_bounds C q e
  rw [length_realReply_net, length_realQuery_net]
  exact ⟨by omega, by omega⟩

end Cslib.Crypto.Protocols.UC
