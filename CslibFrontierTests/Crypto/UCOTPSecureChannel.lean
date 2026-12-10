/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Ports
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Security

set_option linter.privateModule false

/-!
# UC one-time-pad secure channel and certificate tests
-/

/-! ## Tests for the `(fke, fauth)`-hybrid one-time-pad secure channel -/

section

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

/-- The sender records its message and asks `fke` for the key, which is not out yet. -/
example :
    padRealSender .xor 2 (.send [true, true])
        ({}, { secParam := 2 },
          { secParam := 2, external := false, key := some [true, false] }) =
      (({ pending := some [true, true] } : PadState),
        ({ secParam := 2 } : AuthState),
        ({ secParam := 2, external := false, key := some [true, false],
           req0 := true } : KeState)) :=
  rfl

/-- With its key delivered, the sender submits the masked message to `fauth`. -/
example :
    padRealSender .xor 2 .recv
        ({ pending := some [true, true] }, { secParam := 2 },
          { secParam := 2, external := false, key := some [true, false], req0 := true,
            out0 := true }) =
      (({ pending := some [true, true], sent := true } : PadState),
        ({ secParam := 2, slot := { msg := some [false, true] } } : AuthState),
        ({ secParam := 2, external := false, key := some [true, false], req0 := true,
           out0 := true } : KeState)) :=
  rfl

/-- The adversary sees the ciphertext on `fauth` (session `1`). -/
example :
    (padRealNet .xor ∅ 1 (.inr .leak)
        ({ pending := some [true, true], sent := true },
          { secParam := 2, slot := { msg := some [false, true] } },
          { secParam := 2, external := false, key := some [true, false], req0 := true,
            out0 := true })).1 =
      .inr (some [false, true]) :=
  rfl

/-- Once the ciphertext is released and the receiver's key is delivered, the receiver outputs the
message. -/
example :
    (padRealReceiver .xor 2
        ({ pending := some [true, true], sent := true },
          { secParam := 2, slot := { msg := some [false, true], released := true } },
          { secParam := 2, external := false, key := some [true, false], req0 := true,
            out0 := true, out1 := true })).1 =
      some [true, true] :=
  rfl

/-- Before the release the receiver outputs nothing. -/
example :
    (padRealReceiver .xor 2
        ({ pending := some [true, true], sent := true },
          { secParam := 2, slot := { msg := some [false, true] } },
          { secParam := 2, external := false, key := some [true, false], req0 := true,
            out0 := true, out1 := true })).1 =
      none :=
  rfl

/-- The word of a corrupted sender reaches `fauth` (session `1`) through the routed port. -/
example :
    padRealNet .xor {0} 1 (.inl (0, .send [true, true]))
        ({}, { secParam := 2 }, { secParam := 2, external := true, key := none }) =
      (.inl none,
        (({} : PadState),
          ({ secParam := 2, slot := { msg := some [true, true] } } : AuthState),
          ({ secParam := 2, external := true, key := none } : KeState))) :=
  rfl

/-- The routed port of an honest sender refuses the word. -/
example :
    padRealNet .xor ∅ 1 (.inl (0, .send [true, true]))
        ({}, { secParam := 2 },
          { secParam := 2, external := false, key := some [true, false] }) =
      (.inl none,
        (({} : PadState),
          ({ secParam := 2 } : AuthState),
          ({ secParam := 2, external := false, key := some [true, false] } : KeState))) :=
  rfl

/-! ### Steps of the simulation with the XOR pad -/

/-- Without corruption the simulator shows the ciphertext it drew, whatever the message: here the
message is `[true, true]` and the draw is `[false, false]`. -/
example :
    (padIdealNet .xor 2 ∅ [false, false] 1 (.inr .leak)
        ({ auth := { secParam := 2 },
           ke := { secParam := 2, external := false, key := some [], req0 := true,
                   out0 := true } },
          { secParam := 2, msg := some [true, true], armed := true, live := true })).1 =
      .inr (some [false, false]) :=
  rfl

/-- With a corrupted receiver the simulator reads the message and masks it under the key the
adversary chose. -/
example :
    (padIdealNet .xor 2 {1} [] 1 (.inr .leak)
        ({ auth := { secParam := 2 },
           ke := { secParam := 2, external := true, key := some [true, false], req0 := true,
                   out0 := true } },
          { secParam := 2, msg := some [true, true], armed := true, live := true })).1 =
      .inr (some [false, true]) :=
  rfl

/-- When the receiver can read in the simulator's copies, the simulator has the message
delivered, and `fsmt` hands it to the receiver. -/
example :
    (match padIdealNet .xor 2 ∅ [false, false] 1 (.inr .release)
        ({ auth := { secParam := 2 },
           ke := { secParam := 2, external := false, key := some [], req0 := true,
                   out0 := true, out1 := true } },
          { secParam := 2, msg := some [true, true], armed := true, live := true }) with
      | (_, _, f) => (SmtState.input PadScheme.xor.msgDom 1 .recv f).1) =
      some [true, true] :=
  rfl

/-- With a corrupted sender, once the receiver's key is out and the ciphertext `[false, true]` is
released, the simulator submits the unmasked message `[true, true]` to `fsmt` and has it delivered
so the honest receiver reads it. -/
example :
    (match padIdealNet .xor 2 {0} [] 1 (.inr .release)
        ({ auth := { secParam := 2, slot := { msg := some [false, true] } },
           ke := { secParam := 2, external := true, key := some [true, false],
                   out1 := true } },
          { secParam := 2 }) with
      | (_, _, f) => (SmtState.input PadScheme.xor.msgDom 1 .recv f).1) =
      some [true, true] :=
  rfl

/-- When both parties are corrupted, the simulator answers from its copies without writing to or
delivering through `fsmt`. -/
example :
    (match padIdealNet .xor 2 {0, 1} [] 1 (.inr .leak)
        ({ auth := { secParam := 2, slot := { msg := some [false, true] } },
           ke := { secParam := 2, external := true, key := some [true, false],
                   out1 := true } },
          { secParam := 2 }) with
      | (r, _, f) => (r, f.msg, f.delivered)) =
      (.inr (some [false, true]), none, false) :=
  rfl

/-- End-to-end execution regression through the `(fke, fauth)`-hybrid execution machines and
`eval_exec_pad_eq`: a concrete environment submits `[true, true]` to the honest sender, delivers
both keys on `fke` (session `0`), releases the ciphertext on `fauth` (session `1`), polls the
honest receiver, and observes `some [true, true]` with probability `1`. -/
example :
    (exec (padHybridProtocol .xor) (dummyAdversary 2 _ _) ∅
        (fun _ _ => do
          let _ ← queryParty (0 : Fin 2) (.send [true, true])
          let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 0))))
          let _ ← queryParty (0 : Fin 2) .recv
          let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 1))))
          let _ ← queryAdv (.inr (.sub 1 (.inr .release)))
          let out ← queryParty (1 : Fin 2) .recv
          pure (decide (out = some [true, true])))
        2 []).eval =
      PMF.pure true := by
  rw [eval_exec_pad_eq]
  change Machine.closeEval
      ((padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).link
        (do
          let _ ← queryParty (0 : Fin 2) (.send [true, true])
          let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 0))))
          let _ ← queryParty (0 : Fin 2) .recv
          let _ ← queryAdv (.inr (.sub 0 (.inr (.deliver 1))))
          let _ ← queryAdv (.inr (.sub 1 (.inr .release)))
          let out ← queryParty (1 : Fin 2) .recv
          pure (decide (out = some [true, true])))) =
    PMF.pure true
  have hinit : (padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).init.eval =
      PMF.pure (PadSimState.initial 2 ∅, ({ secParam := 2 } : SmtState)) := by
    change ProbComp.eval
      ((pure ({ secParam := 2 } : SmtState) : ProbComp SmtState) >>= fun sP =>
        (pure (PadSimState.initial 2 ∅) : ProbComp PadSimState) >>= fun sA =>
          pure (sA, sP)) = _
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map,
    hinit]
  erw [PMF.pure_bind]
  have stepIn : ∀ {i : Fin 2} (hi : i ∉ (∅ : Finset (Fin 2))) (x : SmtInput)
      {s : PadSimState} {f : SmtState} {k : Option (List Bool) →
        ProbOracleComp (execSpec 2 SmtInput (List Bool) PadRealQ PadRealR) Bool},
      Machine.closeEval ((padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).runFrom
        (queryParty i x >>= k) (s, f)) =
      Machine.closeEval ((padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).runFrom
        (k (SmtState.input PadScheme.xor.msgDom i x f).1)
        (s, (SmtState.input PadScheme.xor.msgDom i x f).2)) := by
    intro i hi x s f k
    erw [Machine.runFrom_bind, Machine.runFrom_query,
      padIdealMachine_handle_inl_of_notMem .xor PadScheme.xor.ctGen 2 ∅ hi x s f, pure_bind]
  have stepNet : ∀ (j : Fin 2) (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
      {s : PadSimState} {f : SmtState}
      {k : PadRealR → ProbOracleComp (execSpec 2 SmtInput (List Bool) PadRealQ PadRealR) Bool},
      Machine.closeEval ((padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).runFrom
        (queryAdv (.inr (.sub j a)) >>= k) (s, f)) =
      (if padDraws ∅ (s, f) then PadScheme.xor.ctGen 2 else pure []).eval.bind fun c =>
        Machine.closeEval ((padIdealMachine .xor PadScheme.xor.ctGen 2 ∅).runFrom
          (k (.inr (.inr ⟨j, (padIdealNet .xor 2 ∅ c j a (s, f)).1⟩)))
          (padIdealNet .xor 2 ∅ c j a (s, f)).2) := by
    intro j a s f k
    erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      padIdealMachine_handle_net .xor PadScheme.xor.ctGen 2 ∅ j a s f, PMF.bind_map]
    rfl
  have hstep1 : (PadSimState.initial 2 ∅,
      (SmtState.input PadScheme.xor.msgDom 0 (.send [true, true]) { secParam := 2 }).2) =
      (PadSimState.initial 2 ∅, { secParam := 2, msg := some [true, true] }) := rfl
  let st2 : PadSimState × SmtState :=
    ({ auth := { secParam := 2 },
       ke := { secParam := 2, external := false, key := some [], req0 := true, out0 := true } },
     { secParam := 2, msg := some [true, true], armed := true })
  have hdraw1 : padDraws ∅ (PadSimState.initial 2 ∅, { secParam := 2, msg := some [true, true] }) =
      false := rfl
  have hstep2 : (padIdealNet .xor 2 ∅ [] 0 (.inr (.deliver 0))
      (PadSimState.initial 2 ∅, { secParam := 2, msg := some [true, true] })).2 = st2 := rfl
  let st3 : PadSimState × SmtState := (st2.1, { st2.2 with live := true })
  have hstep3 : (st2.1, (SmtState.input PadScheme.xor.msgDom 0 .recv st2.2).2) = st3 := rfl
  have hdraw3 : padDraws ∅ st3 = true := rfl
  erw [stepIn (by simp), hstep1, stepNet, hdraw1]
  simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
  erw [hstep2, stepIn (by simp), hstep3, stepNet, hdraw3]
  simp only [↓reduceIte, PMF.map_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_).trans (PMF.bind_const _ _)
  have hlen : c.length = 2 := by simpa [PadScheme.xor] using PadScheme.xor.ctGen_dom 2 c hc
  let st4 : PadSimState × SmtState :=
    ({ auth := { secParam := 2, slot := { msg := some c, released := false } },
       ke := { secParam := 2, external := false, key := some [],
               req0 := true, out0 := true, out1 := true } },
     { secParam := 2, msg := some [true, true], armed := true, live := true })
  have hstep4 : (padIdealNet .xor 2 ∅ c 0 (.inr (.deliver 1)) st3).2 = st4 := by
    simp [st2, st3, st4, padIdealNet, PadSimState.observe, padFetchP, PadSimState.needsCt,
      PadSimState.materialise, PadSimState.putCt, PadSimState.stepSubP, PadSimState.flush,
      PadSimState.due, AuthSlot.submit, keRouted, smtRouted, routedPure, KeState.backdoor,
      KeState.setOut, SmtState.backdoor, PadScheme.xor, hlen]
  have hdraw4 : padDraws ∅ st4 = false := rfl
  let st5 : PadSimState × SmtState :=
    ({ auth := { secParam := 2, slot := { msg := some c, released := true } },
       ke := { secParam := 2, external := false, key := some [],
               req0 := true, out0 := true, out1 := true } },
     { secParam := 2, msg := some [true, true], armed := true, live := true, delivered := true })
  have hstep5 : (padIdealNet .xor 2 ∅ [] 1 (.inr .release) st4).2 = st5 := by
    simp [st4, st5, padIdealNet, PadSimState.observe, padFetchP, PadSimState.needsCt,
      PadSimState.materialise, PadSimState.stepSubP, PadSimState.flush, PadSimState.due,
      AuthSlot.release, authRouted, smtRouted, routedPure, AuthState.backdoor, SmtState.backdoor,
      PadScheme.xor]
  erw [hstep4, stepNet, hdraw4]
  simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
  erw [hstep5, stepIn (by simp)]
  have hstep6 : (SmtState.input PadScheme.xor.msgDom 1 .recv st5.2).1 = some [true, true] := rfl
  erw [hstep6, Machine.runFrom_pure, Machine.closeEval_pure]
  simp [PMF.pure_map]

end Cslib.Crypto.Protocols.UC.OTPSecureChannelTests

end

/-!
## Tests for `OTPSecureChannel.Ports` and `OTPSecureChannel.Certificates`

Concrete round-trip evaluations for every port equivalence and binary word decoder in
`CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Ports`, concrete state
sanitization checks on off-invariant `PadSimState` values, a running deterministic boundary test
of `padSimClean` at `κ = 1` with party `0` corrupt, and instantiations of `xorPad_efficient`,
`not_isReplyBounded_padSimWith`, `padSimCleanCertificate`, `padSimCleanWith_isReplyBounded`,
`padSimCleanWith_boundedState`, `eval_exec_padProtocol_eq_padSimClean`, and `xorPad_emulatesOn`.
After this module, every hypothesis of the one-time-pad computational emulation stack is discharged
at `PadScheme.xor` for all security parameters `κ`.
-/

section

namespace CslibFrontierTests.Crypto.UCOTPSecureChannelCertificates

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### Concrete word port decoder round-trips and off-image totality -/

example : smtIn.queryDecoder.decode (smtIn.query (.send [true, false, true])) =
    .send [true, false, true] := rfl
example : smtIn.queryDecoder.decode [] = .recv := rfl
example : smtIn.replyDecoder.decode (smtIn.reply [false, true]) = [false, true] := rfl

example : authIn.queryDecoder.decode (authIn.query (.send [false])) = .send [false] := rfl
example : authIn.queryDecoder.decode [] = .recv := rfl

example : authBack.queryDecoder.decode (authBack.query .release) = .release := rfl
example : authBack.queryDecoder.decode [] = .leak := rfl
example : authBack.replyDecoder.decode (authBack.reply (some [true, false])) =
    some [true, false] := rfl
example : authBack.replyDecoder.decode [] = none := rfl

example : smtBack.queryDecoder.decode (smtBack.query .arm) = .arm := rfl
example : smtBack.queryDecoder.decode (smtBack.query .deliver) = .deliver := rfl
example : smtBack.queryDecoder.decode [] = .status := rfl
example : smtBack.replyDecoder.decode (smtBack.reply ⟨true, true, false⟩) =
    ⟨true, true, false⟩ := rfl

example : keIn.queryDecoder.decode (keIn.query ()) = () := rfl
example : keIn.queryDecoder.decode [true, false, true] = () := rfl
example : keIn.replyDecoder.decode (keIn.reply [true]) = [true] := rfl

example : keBack.queryDecoder.decode (keBack.query (.deliver 1)) = .deliver 1 := rfl
example : keBack.queryDecoder.decode (keBack.query (.setKey [false, true])) =
    .setKey [false, true] := rfl
example : keBack.queryDecoder.decode [] = .status := rfl
example : keBack.replyDecoder.decode (keBack.reply (true, false)) = (true, false) := rfl

/-! ### Composite word port round-trips -/

example : smtParty.queryDecoder.decode (smtParty.query (1, .send [true])) =
    (1, .send [true]) := rfl
example : keParty.queryDecoder.decode (keParty.query (0, ())) = (0, ()) := rfl
example : authIdealNetPort.queryDecoder.decode
      (authIdealNetPort.query (.inl (0, .send [false, true]))) =
    .inl (0, .send [false, true]) := rfl
example : authIdealNetPort.queryDecoder.decode (authIdealNetPort.query (.inr .release)) =
    .inr .release := rfl
example : smtNet.queryDecoder.decode (smtNet.query (.inr .deliver)) = .inr .deliver := rfl
example : smtNet.replyDecoder.decode (smtNet.reply (.inr ⟨false, true, true⟩)) =
    .inr ⟨false, true, true⟩ := rfl
example : keNet.queryDecoder.decode (keNet.query (.inr (.setKey [true, false]))) =
    .inr (.setKey [true, false]) := rfl

/-! ### Concrete `PadSimState.clean` evaluation -/

example :
    let bad : PadSimState :=
      { auth := { secParam := 9, slot := { msg := some [true, false, true], released := true } }
        ke := { secParam := 7, external := true, key := some [true] } }
    bad.clean .xor 2 ∅ =
      { auth := { secParam := 2, slot := { msg := none, released := false } }
        ke := { secParam := 2, external := false, key := some [] } } := by
  simp only [PadSimState.clean, PadScheme.xor]; decide

example :
    let good : PadSimState :=
      { auth := { secParam := 9, slot := { msg := some [true, false], released := true } }
        ke := { secParam := 7, external := false, key := some [false, true] } }
    good.clean .xor 2 {0} =
      { auth := { secParam := 2, slot := { msg := some [true, false], released := true } }
        ke := { secParam := 2, external := true, key := some [false, true] } } := by
  simp only [PadSimState.clean, PadScheme.xor]; decide

/-! ### Running deterministic boundary regression test (`κ = 1`, `C = {0}`) -/

example :
    let Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR := fun _ _ => do
      let _ ← queryAdv (.inr (.sub 1 (.inl (0, .send [true, false]))))
      let r0 ← queryAdv (.inr (.sub 1 (.inr .leak)))
      let _ ← queryAdv (.inr (.sub 1 (.inl (0, .send [true]))))
      let r1 ← queryAdv (.inr (.sub 1 (.inr .leak)))
      pure (match r0, r1 with
        | .inr (.inr ⟨1, .inr none⟩), .inr (.inr ⟨1, .inr (some [true])⟩) => true
        | _, _ => false)
    (exec (fsmt PadScheme.xor.msgDom).toProtocol (padSimClean .xor) {0} Z 1 []).eval =
      PMF.pure true := by
  intro Z
  have hstep : ∀ (j : Fin 2) (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
      (x : (execMachine (fsmt PadScheme.xor.msgDom).toProtocol (padSimClean .xor) 1 {0}).State),
      Machine.closeEval (((execMachine (fsmt PadScheme.xor.msgDom).toProtocol (padSimClean .xor)
        1 {0}).handle (.inr (.inr (.sub j a)))).run x) =
        PMF.pure ((Sum.inr (Sum.inr ⟨j, (padIdealNet .xor 1 {0} [] j a
            (x.1.clean .xor 1 {0}, x.2)).1⟩) : PadRealR),
          (padIdealNet .xor 1 {0} [] j a (x.1.clean .xor 1 {0}, x.2)).2) := by
    rintro j a ⟨s, f⟩
    change PadSimState at s; change SmtState at f
    have hdraw : padDraws ({0} : Finset (Fin 2)) (s.clean .xor 1 {0}, f) = false := by
      simp only [padDraws, PadSimState.needsCt, Finset.mem_singleton, not_true_eq_false,
        decide_false, Bool.false_and]
    change Machine.closeEval (((padIdealMachine .xor PadScheme.xor.ctGen 1 {0}).handle
      (.inr (.inr (.sub j a)))).run (s.clean .xor 1 {0}, f)) = _
    rw [padIdealMachine_handle_net]
    simp only [hdraw, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]; rfl
  change Machine.closeEval ((execMachine (fsmt PadScheme.xor.msgDom).toProtocol
    (padSimClean .xor) 1 {0}).link (Z 1 [])) = PMF.pure true
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample,
    Machine.closeEval_map, Z, queryAdv, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, Machine.closeEval_pure, hstep]
  change (ProbComp.eval ((pure ({ secParam := 1 } : SmtState) : ProbComp SmtState) >>=
    fun sP => (pure (PadSimState.initial 1 {0}) : ProbComp PadSimState) >>=
      fun sA => pure (sA, sP))).bind _ = PMF.pure true
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  erw [PMF.pure_bind, PMF.pure_bind, PMF.pure_bind, PMF.pure_bind, PMF.pure_bind, PMF.pure_map]
  refine congrArg PMF.pure ?_
  simp only [padIdealNet, padFetchP, PadSimState.initial, PadSimState.clean, PadSimState.observe,
    PadSimState.needsCt, PadSimState.materialise, PadSimState.stepSubP, PadSimState.flush,
    PadSimState.due, authRouted, smtRouted, routedPure, routeNet, SmtState.backdoor,
    AuthState.input, AuthState.backdoor, AuthSlot.submit, PadScheme.xor]
  decide

end CslibFrontierTests.Crypto.UCOTPSecureChannelCertificates

end
