/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Handlers
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Ports

/-!
# Behavioral and codec tests for `UCAuthChannel` (`Defs`, `Handlers`, `Ports`)

Strict `module`-mode client exercising `UCAuthChannel` (`Defs.lean`, `Handlers.lean`, `Ports.lean`)
on the bounded-length domain `fun κ w => decide (w.length ≤ κ)`:
* full honest (`C = ∅`) end-to-end delivery through `authChanSend`, `authChanStep`,
  `AuthChanState.clean`, and `AuthChanState.output`, plus rejection/no-op boundary cases (duplicate
  send, out-of-domain send, pre-release delivery, forged signature rejection, post-accept delivery);
* corrupted receiver (`C = {1}`), corrupted sender (`C = {0}` with adversary key registration via
  `fauth D.key` and `authChanFlush`), and both-corrupted (`C = {0, 1}`) transitions;
* pure simulator steps (`authChanObserve`, `authChanFlush`, `authIdealNet`) matching the protocol
  trace;
* concrete wire-port encoding/decoding round-trips and non-codeword recovery (`authWirePort`,
  `authChanRawPort`, `authChanSubPort`, `authChannelRealNetPort`, `padRaw`) plus state codec
  layout, total non-codeword decoding, and length (`encAuthChanState`, `authChanStateDecoder`,
  `authChanSimStateDecoder`).
-/

namespace CslibFrontierTests.Crypto.UCAuthChannel

open Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

/-! ### Protocol and simulator traces at `κ = 1` -/

/-- No corruption: full delivery from the sender's input through key registration, signing, wire
delivery, and `fsig` verification to the receiver's output. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let run := fun (qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ))
        (s : AuthChanState × SigState) =>
      qs.foldl (fun s a => (authChanStep D 1 ∅ a s).2) s
    let sent := authChanSend D 1 (.send [true])
      ({ reg := { secParam := 1 } }, { signerCorrupt := false })
    let onWire := run [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
      .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender)] sent
    let accepted := run [.inl (.inl (.inr .release)), .inl (.inr (.deliver [true] [false])),
      .inr (.inr (.deliverVerify false)), .inl (.inr .tickReceiver)] onWire
    sent =
        ({ reg := { secParam := 1 }, pending := some [true] },
         { signerCorrupt := false, keyGenPending := true }) ∧
      onWire =
        ({ reg := { secParam := 1, slot := { msg := some [true] } }, pending := some [true],
           keyed := true, wire := some ([true], [false]) },
         { signerCorrupt := false, vk := some [true], sigOut := some [false],
           signedPairs := [([false], [true])] }) ∧
      (authChanStep D 1 ∅ (.inl (.inr .read)) onWire).1 =
        .inl (.inr (some ([true], [false]))) ∧
      accepted =
        ({ reg := { secParam := 1, slot := { msg := some [true], released := true } },
           pending := some [true], keyed := true, wire := some ([true], [false]),
           latched := some [true] },
         { signerCorrupt := false, vk := some [true], sigOut := some [false],
           verifyOut := some true, signedPairs := [([false], [true])] }) ∧
      (onWire.1.clean D 1).output .recv = none ∧
      (accepted.1.clean D 1).output .recv = some [true] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- No corruption rejection cases: duplicate send, out-of-domain send, pre-registration and
pre-release delivery, forged message with adversary `deliverVerify true`, and post-accept
delivery. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let run := fun (qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ))
        (s : AuthChanState × SigState) =>
      qs.foldl (fun s a => (authChanStep D 1 ∅ a s).2) s
    let init : AuthChanState × SigState :=
      ({ reg := { secParam := 1 } }, { signerCorrupt := false })
    let sent := authChanSend D 1 (.send [true]) init
    let onWire := run [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
      .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender)] sent
    let accepted := run [.inl (.inl (.inr .release)), .inl (.inr (.deliver [true] [false])),
      .inr (.inr (.deliverVerify false)), .inl (.inr .tickReceiver)] onWire
    let forged := run [.inl (.inl (.inr .release)), .inl (.inr (.deliver [false] [false])),
      .inr (.inr (.deliverVerify true)), .inl (.inr .tickReceiver)] onWire
    authChanSend D 1 (.send [false]) sent = sent ∧
      authChanSend D 1 (.send [true, true]) init = init ∧
      run [.inl (.inr (.deliver [true] [false]))] init = init ∧
      run [.inl (.inr (.deliver [true] [false]))] onWire = onWire ∧
      (forged.1.latched, forged.1.candidate, forged.2.verifyOut) = (none, none, some false) ∧
      run [.inl (.inr (.deliver [false] [false])), .inr (.inr (.deliverVerify true)),
        .inl (.inr .tickReceiver)] accepted = accepted :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Corrupted receiver (`C = {1}`): the sender still reaches the wire while receiver steps are
ignored even after key release. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let run := fun (C : Finset (Fin 2))
        (qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ))
        (s : AuthChanState × SigState) =>
      qs.foldl (fun s a => (authChanStep D 1 C a s).2) s
    let sent := authChanSend D 1 (.send [true])
      ({ reg := { secParam := 1 } }, { signerCorrupt := false })
    let toWire : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :=
      [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
        .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender)]
    let released := run {1} (toWire ++ [.inl (.inl (.inr .release))]) sent
    run {1} toWire sent = run ∅ toWire sent ∧
      run {1} [.inl (.inr (.deliver [true] [false])), .inl (.inr .tickReceiver)] released =
        released :=
  ⟨rfl, rfl⟩

/-- Corrupted sender (`C = {0}`): adversary registers `[true]` on `fauth D.key`, releases it, and
delivers `([false], [true])`; the honest receiver outputs `[false]` and `authChanFlush` submits and
releases `[false]`. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let s := List.foldl (fun s a => (authChanStep D 1 {0} a s).2)
      ({ reg := { secParam := 1 } }, { signerCorrupt := true })
      [.inl (.inl (.inl (0, .send [true]))), .inl (.inl (.inr .release)),
        .inl (.inr (.deliver [false] [true])), .inr (.inr (.deliverVerify true)),
        .inl (.inr .tickReceiver)]
    (s.1.clean D 1).output .recv = some [false] ∧
      authChanFlush {0} s = [.inl (0, .send [false]), .inr .release] :=
  ⟨rfl, rfl⟩

/-- Both parties corrupted (`C = {0, 1}`): wire queries leave the protocol, `fsig`, and ideal
`fauth` states unchanged. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let init : AuthChanState × SigState :=
      ({ reg := { secParam := 1 } }, { signerCorrupt := true })
    let f0 : AuthState := { secParam := 1 }
    List.foldl (fun st a => (authChanStep D 1 {0, 1} a st).2) init
        [.inl (.inr .tickSender), .inl (.inr (.deliver [true] [false])),
          .inl (.inr .tickReceiver)] = init ∧
      authIdealNet D 1 {0, 1} (.inl (.inr .tickSender)) (init, f0) =
        (.inl (.inr none), (init, f0)) :=
  ⟨rfl, rfl⟩

/-- Simulator pure helpers (`authChanObserve`, `authChanFlush`) and `authIdealNet` on an honest
run: `authIdealNet` releases `fauth` once the receiver's copy latches the message. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let run := fun (qs : List (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ))
        (s : AuthChanState × SigState) =>
      qs.foldl (fun s a => (authChanStep D 1 ∅ a s).2) s
    let init : AuthChanState × SigState :=
      ({ reg := { secParam := 1 } }, { signerCorrupt := false })
    let corrupt : AuthChanState × SigState :=
      ({ reg := { secParam := 1 } }, { signerCorrupt := true })
    let sent := authChanSend D 1 (.send [true]) init
    let onWire := run [.inr (.inr (.deliverKeyGen [true])), .inl (.inr .tickSender),
      .inr (.inr (.deliverSign [false])), .inl (.inr .tickSender)] sent
    let preTick := run [.inl (.inl (.inr .release)), .inl (.inr (.deliver [true] [false])),
      .inr (.inr (.deliverVerify false))] onWire
    let idealAfter := (authIdealNet D 1 ∅ (.inl (.inr .tickReceiver))
      (preTick, { secParam := 1, slot := { msg := some [true] } })).2
    authChanObserve D 1 ∅ (some [true]) init = sent ∧
      authChanObserve D 1 ∅ none sent = sent ∧
      authChanObserve D 1 {0} (some [true]) corrupt = corrupt ∧
      authChanFlush ∅ onWire = [] ∧
      authChanFlush ∅ idealAfter.1 = [.inr .release] ∧
      idealAfter.2 = { secParam := 1, slot := { msg := some [true], released := true } } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Normal form `AuthChanState.clean` normalizes `secParam` and drops out-of-domain fields. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let D : AuthChanDomains := { msg := lenDom, key := lenDom, sig := lenDom }
    let bad : AuthChanState :=
      { reg := { secParam := 7, slot := { msg := some [true, true] } },
        pending := some [true, false], keyed := true, wire := some ([true], [true, true]),
        candidate := some [true, false], latched := some [false] }
    bad.clean D 1 = { reg := { secParam := 1 }, keyed := true, latched := some [false] } :=
  rfl

/-! ### Word-port and state-codec round-trips -/

/-- `authWirePort` query/reply bit layouts, exact round-trips on all constructors, and total
decoding on concrete non-codeword bitstrings. -/
example :
    authWirePort.query .read = [false] ∧
      authWirePort.query (.deliver [true] [false]) = [true, false, true, true, false, false] ∧
      authWirePort.query .tickSender = [true, true, false] ∧
      authWirePort.query .tickReceiver = [true, true, true] ∧
      authWirePort.queryDecoder.decode [false] = .read ∧
      authWirePort.queryDecoder.decode [true, false, true, true, false, false] =
        .deliver [true] [false] ∧
      authWirePort.queryDecoder.decode [true, true, false] = .tickSender ∧
      authWirePort.queryDecoder.decode [true, true, true] = .tickReceiver ∧
      authWirePort.queryDecoder.decode [] = .read ∧
      authWirePort.queryDecoder.decode [true] = .deliver [] [] ∧
      authWirePort.queryDecoder.decode [true, true] = .tickSender ∧
      authWirePort.reply none = [] ∧
      authWirePort.reply (some ([true], [false])) = [true, true, true, false, false] ∧
      authWirePort.replyDecoder.decode [] = none ∧
      authWirePort.replyDecoder.decode [true, true, true, false, false] =
        some ([true], [false]) ∧
      authWirePort.replyDecoder.decode [false] = some ([], []) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Composite word ports (`authChanRawPort`, `authChanSubPort`, `authChannelRealNetPort`, `padRaw`)
preserve exact bit layouts and total decoding on routed codewords and truncated non-codewords. -/
example :
    authChanRawPort.query (.inr .tickSender) = [true, true, true, false] ∧
      authChanRawPort.queryDecoder.decode [true, true, true, false] = .inr .tickSender ∧
      authChanRawPort.queryDecoder.decode [] = .inl (.inl (0, .recv)) ∧
      authChanSubPort.query (.inl (.inr .tickSender)) = [false, true, true, true, false] ∧
      authChanSubPort.queryDecoder.decode [false, true, true, true, false] =
        .inl (.inr .tickSender) ∧
      authChanSubPort.queryDecoder.decode [true] = .inr (.inl (0, .keyGen)) ∧
      authChannelRealNetPort.query (.inr (.inl (.inr .tickSender))) =
        [true, false, true, true, true, false] ∧
      authChannelRealNetPort.queryDecoder.decode [true, false, true, true, true, false] =
        .inr (.inl (.inr .tickSender)) ∧
      authChannelRealNetPort.reply (.inr (.inl (.inr (some ([true], [false]))))) =
        [true, false, true, true, true, true, false, false] ∧
      authChannelRealNetPort.replyDecoder.decode
          [true, false, true, true, true, true, false, false] =
        .inr (.inl (.inr (some ([true], [false])))) ∧
      authChannelRealNetPort.replyDecoder.decode [false, false] = .inl (some []) ∧
      padRaw.query (.inr .leak) = [true, false] ∧
      padRaw.queryDecoder.decode [true, false] = .inr .leak ∧
      padRaw.queryDecoder.decode [true] = .inr .leak ∧
      padRaw.reply (.inr (some [true, false])) = [true, true, true, false] ∧
      padRaw.replyDecoder.decode [true, true, true, false] = .inr (some [true, false]) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `encAuthChanState` literal codeword, total non-codeword decoding, exact encoded length `49`,
and `AuthChanState` decoding round-trip on a non-empty state. -/
example :
    let s0 : AuthChanState := { reg := { secParam := 0 } }
    let bits0 : List Bool :=
      [true, false, true, false, true, false, false, false, true, false, false, false, false]
    let st : AuthChanState :=
      { reg := { secParam := 2, slot := { msg := some [true], released := true } },
        pending := some [true], keyed := true, wire := some ([true], [false]),
        candidate := some [false], latched := some [true] }
    encAuthChanState s0 = bits0 ∧
      authChanStateDecoder.decode bits0 = s0 ∧
      authChanStateDecoder.decode [] = s0 ∧
      authChanStateDecoder.decode [true] = s0 ∧
      authChanStateDecoder.decode [false, true, false, false] =
        { reg := { secParam := 0 }, pending := some [] } ∧
      authChanStateDecoder.decode (encAuthChanState st) = st ∧
      (encAuthChanState st).length = 49 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `authChanSimStateDecoder` decodes truncated non-codeword bitstrings to the default simulator
state. -/
example :
    let expected : AuthChanSimState := ({ reg := { secParam := 0 } }, { signerCorrupt := false })
    authChanSimStateDecoder.decode [] = expected ∧
      authChanSimStateDecoder.decode [true] = expected := by
  simp only [authChanSimStateDecoder, sigStateDecoder, Decoder.pair, Decoder.map, Decoder.list,
    frames_nil, Cslib.Encoding.undelimit_nil, Cslib.Encoding.undelimit_true_nil,
    Cslib.Encoding.dropDelimited_nil, Cslib.Encoding.dropDelimited_true_nil]
  exact ⟨rfl, rfl⟩

end CslibFrontierTests.Crypto.UCAuthChannel
