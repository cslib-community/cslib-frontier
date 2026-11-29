/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature

/-! # Tests for the joint-state signature construction -/

public section

namespace Cslib.Crypto.Protocols.UC.JointStateSignatureTests

/-! ### Tags -/

/-- A tag is the session index in unary, the separator `false`, and the message. -/
example : tagSession (1 : Fin 3) [true] = [true, false, true] := rfl

/-- A tag is read back. -/
example : untagSession (m := 3) [true, false, true] = some (1, [true]) := rfl

/-- A word that names a session beyond the number of sessions is not a tagged message. -/
example : untagSession (m := 2) [true, true, false, true] = none := rfl

/-- A word without the separator is not a tagged message. -/
example : untagSession (m := 2) [true] = none := rfl

/-- A message is tagged differently in different sessions. -/
example (msg : List Bool) : tagSession (0 : Fin 2) msg ≠ tagSession (1 : Fin 2) msg :=
  fun h => absurd (tagSession_injective h).1 (by decide)

/-! ### The shared key reaches every session

The adversary schedules the signer's key requests with `JucNetQ.key` and registers the key
`[true]` with the shared functionality. -/

/-- The signer of the first session that asks for a key obtains the key that the adversary
registers with the shared functionality. -/
example :
    (jucRealParty (m := 2) ∅ 0 ⟨0, .pollKey⟩
      (jucRealNet ∅ (.inr (.inl (.key 0)))
        (jucRealNet ∅ (.inr (.inr (.inr (.deliverKeyGen [true]))))
          (jucRealNet ∅ (.inr (.inl (.key 0)))
            (jucRealParty ∅ 0 ⟨0, .keyGen⟩
              (({} : JucState 2), { signerCorrupt := false })).2).2).2).2).1 =
      some (.key [true]) :=
  rfl

/-- A later session obtains the same key from the shared functionality, with no new key
generation: here the shared key `[true]` is registered already. -/
example :
    (jucRealParty (m := 2) ∅ 0 ⟨1, .pollKey⟩
      (jucRealNet ∅ (.inr (.inl (.key 1)))
        (jucRealParty ∅ 0 ⟨1, .keyGen⟩
          (({} : JucState 2), { signerCorrupt := false, vk := some [true] })).2).2).1 =
      some (.key [true]) :=
  rfl

/-- Until the adversary schedules the request, the session has no key. -/
example :
    (jucRealParty (m := 2) ∅ 0 ⟨1, .pollKey⟩
      (jucRealParty ∅ 0 ⟨1, .keyGen⟩
        (({} : JucState 2), { signerCorrupt := false, vk := some [true] })).2).1 = none :=
  rfl

/-- On the same scheduling query, the simulator delivers the key of its shared copy to the copy
of the session. -/
example :
    (match jucIdealNet (m := 2) ∅ (.inr (.inl (.key 1)))
        (({ signerCorrupt := false, vk := some [true] } : SigState),
          (jucMultiInput 0 ⟨1, .keyGen⟩
            ({ secParam := 0, corrupted := ∅, sessions := fun _ => none } :
              MultiSessionState 2 (Fin 2) SigState)).2) with
      | (_, _, t) => (jucMultiInput 0 ⟨1, .pollKey⟩ t).1) =
      some (.key [true]) :=
  rfl

/-! ### A signature of one session does not verify in another

The shared functionality has the key `[true]` and has delivered the signature `[false]` on the
message `[true, true]` of session `0`, that is, on `tagSession 0 [true, true]`. The verifier of a
session asks for the verification of that signature on that message, the adversary schedules the
request and proposes a verdict to the shared functionality, and the verifier polls. -/

/-- In session `0` the signature is accepted, even if the adversary proposes to reject it. -/
example :
    (jucRealParty (m := 2) ∅ 1 ⟨0, .pollVerify⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify false))))
        (jucRealNet ∅ (.inr (.inl (.submit 1 0)))
          (jucRealParty ∅ 1 ⟨0, .verify [true] [true, true] [false]⟩
            (({} : JucState 2),
              { signerCorrupt := false, vk := some [true],
                signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })).2).2).2).1 =
      some (.verified true) :=
  rfl

/-- In session `1` the same signature on the same message is rejected, even if the adversary
proposes to accept it: the signer is honest and has signed nothing in session `1`. -/
example :
    (jucRealParty (m := 2) ∅ 1 ⟨1, .pollVerify⟩
      (jucRealNet ∅ (.inr (.inr (.inr (.deliverVerify true))))
        (jucRealNet ∅ (.inr (.inl (.submit 1 1)))
          (jucRealParty ∅ 1 ⟨1, .verify [true] [true, true] [false]⟩
            (({} : JucState 2),
              { signerCorrupt := false, vk := some [true],
                signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })).2).2).2).1 =
      some (.verified false) :=
  rfl

/-- With a corrupted signer nothing is promised: the adversary's proposal decides in session
`1`. -/
example :
    (jucRealParty (m := 2) {0} 1 ⟨1, .pollVerify⟩
      (jucRealNet {0} (.inr (.inr (.inr (.deliverVerify true))))
        (jucRealNet {0} (.inr (.inl (.submit 1 1)))
          (jucRealParty {0} 1 ⟨1, .verify [true] [true, true] [false]⟩
            (({} : JucState 2),
              { signerCorrupt := true, vk := some [true],
                signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] })).2).2).2).1 =
      some (.verified true) :=
  rfl

/-- The multi-session functionality with the simulator rejects in session `1` as well: the
simulator passes the verdict of its shared copy on, and the copy of session `1`, in which nothing
was signed, rejects by its own rule. -/
example :
    (match jucIdealNet (m := 2) ∅ (.inr (.inr (.inr (.deliverVerify true))))
        (jucIdealNet ∅ (.inr (.inl (.submit 1 1)))
          (({ signerCorrupt := false, vk := some [true],
              signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] } : SigState),
            (jucMultiInput 1 ⟨1, .verify [true] [true, true] [false]⟩
              ({ secParam := 0, corrupted := ∅,
                 sessions := fun j => some
                   (if j = 0 then
                     { signerCorrupt := false, vk := some [true],
                       signedPairs := [([false], [true, true])] }
                   else { signerCorrupt := false, vk := some [true] }) } :
                MultiSessionState 2 (Fin 2) SigState)).2)).2 with
      | (_, _, t) => (jucMultiInput 1 ⟨1, .pollVerify⟩ t).1) =
      some (.verified false) :=
  rfl

/-- The multi-session functionality with the simulator accepts in session `0`, even if the
adversary proposes to reject. -/
example :
    (match jucIdealNet (m := 2) ∅ (.inr (.inr (.inr (.deliverVerify false))))
        (jucIdealNet ∅ (.inr (.inl (.submit 1 0)))
          (({ signerCorrupt := false, vk := some [true],
              signedPairs := [([false], tagSession (0 : Fin 2) [true, true])] } : SigState),
            (jucMultiInput 1 ⟨0, .verify [true] [true, true] [false]⟩
              ({ secParam := 0, corrupted := ∅,
                 sessions := fun j => some
                   (if j = 0 then
                     { signerCorrupt := false, vk := some [true],
                       signedPairs := [([false], [true, true])] }
                   else { signerCorrupt := false, vk := some [true] }) } :
                MultiSessionState 2 (Fin 2) SigState)).2)).2 with
      | (_, _, t) => (jucMultiInput 1 ⟨0, .pollVerify⟩ t).1) =
      some (.verified true) :=
  rfl

/-! ### What the simulator forwards -/

/-- The simulator passes the verdict of its shared copy on to the copy of the session named by
the tag. Here the request is for session `1` and the adversary proposes to accept; the shared
copy rejects, because the honest signer signed the message in session `0` only. -/
example :
    jucForward (m := 2) ∅
        { signerCorrupt := false, vk := some [true],
          signedPairs := [([false], tagSession (0 : Fin 2) [true, true])],
          pendingVerify := some ([true], tagSession (1 : Fin 2) [true, true], [false]) }
        (.inr (.deliverVerify true)) =
      some ⟨1, .deliverVerify false⟩ :=
  rfl

/-- A signature that the shared copy accepts for an honest signer goes to the copy of the
session named by the tag of the signed message. -/
example :
    jucForward (m := 2) ∅
        { signerCorrupt := false, vk := some [true],
          pendingSign := some (tagSession (1 : Fin 2) [true, true]) }
        (.inr (.deliverSign [false])) =
      some ⟨1, .deliverSign [false]⟩ :=
  rfl

/-- A signature that the shared copy refuses, because it rejected the same triple before, is not
forwarded. -/
example :
    jucForward (m := 2) ∅
        { signerCorrupt := false, vk := some [true],
          pendingSign := some (tagSession (1 : Fin 2) [true, true]),
          verifyTable := [(false, [true], tagSession (1 : Fin 2) [true, true], [false])] }
        (.inr (.deliverSign [false])) =
      none :=
  rfl

/-- For a corrupted signer the simulator forwards no signature: the adversary acts for the signer
in every session itself. -/
example :
    jucForward (m := 2) {0}
        { signerCorrupt := true, vk := some [true],
          pendingSign := some (tagSession (1 : Fin 2) [true, true]) }
        (.inr (.deliverSign [false])) =
      none :=
  rfl

/-! ### Honest and corrupted signer on the routed port of the shared functionality -/

/-- A corrupted signer reaches the shared functionality directly and can ask for a signature on
any word, tagged or not. -/
example :
    (match jucRealNet (m := 2) {0} (.inr (.inr (.inl (0, .sign [true]))))
        (({} : JucState 2), { signerCorrupt := true, vk := some [true] }) with
      | (_, _, e) => e.pendingSign) =
      some [true] :=
  rfl

/-- The direct input of an honest signer is refused. -/
example :
    (match jucRealNet (m := 2) ∅ (.inr (.inr (.inl (0, .sign [true]))))
        (({} : JucState 2), { signerCorrupt := false, vk := some [true] }) with
      | (_, _, e) => e.pendingSign) =
      none :=
  rfl

end Cslib.Crypto.Protocols.UC.JointStateSignatureTests
