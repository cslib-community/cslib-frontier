/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Ports

/-!
# Tests for `OTPSecureChannel.Ports` and `OTPSecureChannel.Certificates`

Concrete round-trip evaluations for every port equivalence and binary word decoder in
`CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Ports`, concrete state
sanitization checks on off-invariant `PadSimState` values, and instantiations of
`xorPad_efficient`, `padSimCertificate`, `padSimCleanCertificate`,
`padSimCleanWith_isReplyBounded`, `padSimCleanWith_boundedState`, and `xorPad_emulatesOn`.
After this module, every hypothesis of the one-time-pad computational emulation stack is discharged
at `PadScheme.xor` for all security parameters `κ`.
-/

public section

namespace CslibFrontierTests.Crypto.UCOTPSecureChannelCertificates

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### Concrete port equivalence checks -/

example : SmtInput.equivOption .recv = none := rfl
example : SmtInput.equivOption (.send [true, false]) = some [true, false] := rfl
example : SmtInput.equivOption.symm (some [false, true]) = .send [false, true] := rfl

example : AuthInput.equivOption .recv = none := rfl
example : AuthInput.equivOption (.send [true]) = some [true] := rfl
example : AuthInput.equivOption.symm none = .recv := rfl

example : AuthBackdoor.equivBool .leak = false := rfl
example : AuthBackdoor.equivBool .release = true := rfl
example : AuthBackdoor.equivBool.symm true = .release := rfl

example : SmtBackdoor.equivOptionBool .status = none := rfl
example : SmtBackdoor.equivOptionBool .arm = some false := rfl
example : SmtBackdoor.equivOptionBool .deliver = some true := rfl
example : SmtBackdoor.equivOptionBool.symm (some true) = .deliver := rfl

example : SmtStatus.equivProd ⟨true, false, true⟩ = (true, false, true) := rfl
example : SmtStatus.equivProd.symm (false, true, false) = ⟨false, true, false⟩ := rfl

example : KeBackdoor.equivOptionSum .status = none := rfl
example : KeBackdoor.equivOptionSum (.deliver 0) = some (.inl false) := rfl
example : KeBackdoor.equivOptionSum (.deliver 1) = some (.inl true) := rfl
example : KeBackdoor.equivOptionSum (.setKey [true, true]) = some (.inr [true, true]) := rfl
example : KeBackdoor.equivOptionSum.symm (some (.inl true)) = .deliver 1 := rfl
example : KeBackdoor.equivOptionSum.symm (some (.inr [false])) = .setKey [false] := rfl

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
example : padRaw.queryDecoder.decode (padRaw.query (.inl (0, .send [false, true]))) =
    .inl (0, .send [false, true]) := rfl
example : padRaw.queryDecoder.decode (padRaw.query (.inr .release)) = .inr .release := rfl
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

/-! ### Certificates, bounds, and headline emulation at `PadScheme.xor` -/

example : PadScheme.xor.Efficient PadScheme.xor.ctGen :=
  xorPad_efficient

example :
    Nonempty (PPTCertificate (padSimWith .xor PadScheme.xor.ctGen)
      (WordInterface.net smtNet)
      (WordInterface.net (Computational.outerNetPort smtParty padRaw keParty keBack))) :=
  ⟨padSimCertificate .xor xorPad_efficient⟩

example :
    Nonempty (PPTCertificate (padSimCleanWith .xor PadScheme.xor.ctGen)
      (WordInterface.net smtNet)
      (WordInterface.net (Computational.outerNetPort smtParty padRaw keParty keBack))) :=
  ⟨padSimCleanCertificate .xor xorPad_efficient⟩

example :
    Machine.IsReplyBounded (padSimCleanWith .xor PadScheme.xor.ctGen)
      (WordInterface.net smtNet)
      (WordInterface.net (Computational.outerNetPort smtParty padRaw keParty keBack)) :=
  padSimCleanWith_isReplyBounded .xor xorPad_efficient

example :
    ∃ B : PPTParam 2 → ℕ, PolyBounded (fun p => (encPPTParam 2 p).length) B ∧
      ∀ (p : PPTParam 2) (q : PadRealQ) (s : PadSimState) (y : PadRealR × PadSimState),
        y ∈ OracleComp.support
          (ProbOracleComp.lowerWith (WordInterface.net smtNet) p.replyBound
            (((padSimCleanWith .xor PadScheme.xor.ctGen p.secParam p.corrupted).handle q).run s)) →
        (((padSimCleanCertificate .xor xorPad_efficient).codec p.secParam p.corrupted).enc
            y.2).length ≤
          max (B p) (((padSimCleanCertificate .xor xorPad_efficient).codec p.secParam
            p.corrupted).enc s).length :=
  padSimCleanWith_boundedState .xor xorPad_efficient

example {Q R : Type} (ctl : WordPort Q R) :
    Computational.EmulatesOn smtParty ctl (padSource Q R) (padTarget Q R)
      (compose (padProtocol .xor) (fke PadScheme.xor.keyGen PadScheme.xor.keyDom).toProtocol)
      (fsmt PadScheme.xor.msgDom).toProtocol :=
  xorPad_emulatesOn ctl

end CslibFrontierTests.Crypto.UCOTPSecureChannelCertificates

end
