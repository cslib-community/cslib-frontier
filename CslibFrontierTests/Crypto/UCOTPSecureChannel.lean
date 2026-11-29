/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Security

/-! # Tests for the one-time-pad secure channel -/

public section

namespace Cslib.Crypto.Protocols.UC.OTPSecureChannelTests

/-! ### The XOR pad -/

/-- Masking is the pointwise exclusive or. -/
example : PadScheme.xor.mask 3 [true, false, true] [true, true, false] = [false, true, true] :=
  rfl

/-- Unmasking under the same key gives the message back. -/
example :
    PadScheme.xor.unmask 3 [true, false, true] [false, true, true] = [true, true, false] :=
  rfl

/-- The ciphertext and the message determine the key. -/
example : PadScheme.xor.unkey 3 [false, true, true] [true, true, false] = [true, false, true] :=
  rfl

/-- The domains are the words of `κ` bits. -/
example : PadScheme.xor.msgDom 3 [true, false, true] = true ∧
    PadScheme.xor.msgDom 3 [true, false] = false :=
  ⟨rfl, rfl⟩

/-! ### Steps of the protocol with the XOR pad

The key is `[true, false]` and the message is `[true, true]`, so the ciphertext is
`[false, true]`. -/

/-- The sender records its message and asks for the key, which is not out yet. -/
example :
    padRealSender .xor 2 (.send [true, true])
        ({ auth := { secParam := 2 } },
          { secParam := 2, external := false, key := some [true, false] }) =
      (({ auth := { secParam := 2 }, pending := some [true, true] } : PadState),
        ({ secParam := 2, external := false, key := some [true, false],
           req0 := true } : KeState)) :=
  rfl

/-- With its key delivered, the sender submits the masked message. -/
example :
    padRealSender .xor 2 .recv
        ({ auth := { secParam := 2 }, pending := some [true, true] },
          { secParam := 2, external := false, key := some [true, false], req0 := true,
            out0 := true }) =
      (({ auth := { secParam := 2, slot := { msg := some [false, true] } },
          pending := some [true, true], sent := true } : PadState),
        ({ secParam := 2, external := false, key := some [true, false], req0 := true,
           out0 := true } : KeState)) :=
  rfl

/-- The adversary sees the ciphertext on the channel. -/
example :
    (padRealNet .xor 2 ∅ (.inl (.inr .leak))
        ({ auth := { secParam := 2, slot := { msg := some [false, true] } },
            pending := some [true, true], sent := true },
          { secParam := 2, external := false, key := some [true, false], req0 := true,
            out0 := true })).1 =
      .inl (.inr (some [false, true])) :=
  rfl

/-- Once the ciphertext is released and the receiver's key is delivered, the receiver outputs the
message. -/
example :
    (padRealReceiver .xor 2
        ({ auth := { secParam := 2, slot := { msg := some [false, true], released := true } },
            pending := some [true, true], sent := true },
          { secParam := 2, external := false, key := some [true, false], req0 := true,
            out0 := true, out1 := true })).1 =
      some [true, true] :=
  rfl

/-- Before the release the receiver outputs nothing. -/
example :
    (padRealReceiver .xor 2
        ({ auth := { secParam := 2, slot := { msg := some [false, true] } },
            pending := some [true, true], sent := true },
          { secParam := 2, external := false, key := some [true, false], req0 := true,
            out0 := true, out1 := true })).1 =
      none :=
  rfl

/-- The word of a corrupted sender reaches the channel through the routed port. -/
example :
    padRealNet .xor 2 {0} (.inl (.inl (0, .send [true, true])))
        ({ auth := { secParam := 2 } }, { secParam := 2, external := true, key := none }) =
      (.inl (.inl none),
        (({ auth := { secParam := 2, slot := { msg := some [true, true] } } } : PadState),
          ({ secParam := 2, external := true, key := none } : KeState))) :=
  rfl

/-- The routed port of an honest sender refuses the word. -/
example :
    padRealNet .xor 2 ∅ (.inl (.inl (0, .send [true, true])))
        ({ auth := { secParam := 2 } },
          { secParam := 2, external := false, key := some [true, false] }) =
      (.inl (.inl none),
        (({ auth := { secParam := 2 } } : PadState),
          ({ secParam := 2, external := false, key := some [true, false] } : KeState))) :=
  rfl

/-! ### Steps of the simulation with the XOR pad -/

/-- Without corruption the simulator shows the ciphertext it drew, whatever the message: here the
message is `[true, true]` and the draw is `[false, false]`. -/
example :
    (padIdealNet .xor 2 ∅ [false, false] (.inl (.inr .leak))
        ({ auth := { secParam := 2 },
           ke := { secParam := 2, external := false, key := some [], req0 := true,
                   out0 := true } },
          { secParam := 2, msg := some [true, true], armed := true, live := true })).1 =
      .inl (.inr (some [false, false])) :=
  rfl

/-- With a corrupted receiver the simulator reads the message and masks it under the key the
adversary chose. -/
example :
    (padIdealNet .xor 2 {1} [] (.inl (.inr .leak))
        ({ auth := { secParam := 2 },
           ke := { secParam := 2, external := true, key := some [true, false], req0 := true,
                   out0 := true } },
          { secParam := 2, msg := some [true, true], armed := true, live := true })).1 =
      .inl (.inr (some [false, true])) :=
  rfl

/-- When the receiver can read in the simulator's copies, the simulator has the message
delivered, and `fsmt` hands it to the receiver. -/
example :
    (match padIdealNet .xor 2 ∅ [false, false] (.inl (.inr .release))
        ({ auth := { secParam := 2 },
           ke := { secParam := 2, external := false, key := some [], req0 := true,
                   out0 := true, out1 := true } },
          { secParam := 2, msg := some [true, true], armed := true, live := true }) with
      | (_, _, f) => (SmtState.input PadScheme.xor.msgDom 1 .recv f).1) =
      some [true, true] :=
  rfl

/-! ### Realization -/

/-- The XOR pad instantiates the realization statement. -/
example :
    Realizes
      (compose (padProtocol .xor) (fke PadScheme.xor.keyGen PadScheme.xor.keyDom).toProtocol)
      (fsmt PadScheme.xor.msgDom) :=
  xorPad_realizes

/-- The output laws agree in particular when both parties are corrupted. -/
example (P : PadScheme) (Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR) (κ : ℕ)
    (z : List Bool) :
    (exec (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol) (dummyAdversary 2 _ _)
        Finset.univ Z κ z).eval =
      (exec (fsmt P.msgDom).toProtocol (padSim P) Finset.univ Z κ z).eval :=
  eval_exec_pad_eq P Finset.univ Z κ z

end Cslib.Crypto.Protocols.UC.OTPSecureChannelTests
