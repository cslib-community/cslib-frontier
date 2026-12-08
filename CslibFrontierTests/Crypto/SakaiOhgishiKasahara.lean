/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.Pairing.SOK
import CslibFrontierTests.Crypto.BLSSignature

/-!
# Passive SOK key-exchange step: nonvacuity check

Concrete nonvacuity check for `CslibFrontier.Crypto.Computational.Pairing.SOK`:

* **Fixed-group `EavSecure` nonvacuity:** derives `not_sokKeyExchange_eavSecure_const` by reusing
  `CslibFrontierTests.Crypto.BLSSignature.not_decisionBDH_const` through the PPT inverse of
  `sokEavToDBDH`.
-/

namespace CslibFrontierTests.Crypto.SakaiOhgishiKasahara

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PairingGroupFamily
open Cslib.Crypto.KeyExchange
open Turing.MultiTapeTM

/-! ### Fixed-group passive eavesdropper nonvacuity via `BLSSignature.not_decisionBDH_const` -/

open scoped KeyExchange in
/-- On a constant group `d`, passive security of `sokKeyExchange` fails by reduction from
`BLSSignature.not_decisionBDH_const` through the PPT inverse of `sokEavToDBDH`. -/
public theorem not_sokKeyExchange_eavSecure_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ (P.sokKeyExchange fun _ => PMF.pure d).EavSecure
        P.encSOKTranscript P.encSOKKey fun _ => P.sokIdealKey := by
  intro hsec
  refine BLSSignature.not_decisionBDH_const P d fun D hD => ?_
  let A : Eavesdropper P.SOKTranscript P.SOKKey :=
    fun n v => D n v.transcript.groupParameters v.transcript.masterPubZero
      v.transcript.masterPubOne v.transcript.aliceShare v.transcript.bobShare v.key
  have hkey : ComputableInPolyTime
      (fun p : ℕ × View P.SOKTranscript P.SOKKey =>
        P.GT.encode p.2.transcript.groupParameters p.2.key)
      (encEavInput P.encSOKTranscript P.encSOKKey) encBits := by
    change ComputableInPolyTime
      (fun p : ℕ × View P.SOKTranscript P.SOKKey => P.encSOKKey p.2.transcript p.2.key) _ _
    fun_prop
  have hA : A.IsPPT P.encSOKTranscript P.encSOKKey :=
    IsPPTOn.preprocess (input := encEavInput P.encSOKTranscript P.encSOKKey) hD
      (prepare := fun p : ℕ × View P.SOKTranscript P.SOKKey =>
        (⟨p.1, p.2.transcript.groupParameters, p.2.transcript.masterPubZero,
          p.2.transcript.masterPubOne, p.2.transcript.aliceShare, p.2.transcript.bobShare,
          p.2.key⟩ : P.DBDHInput))
      (by fun_prop)
  have hEq : P.sokEavToDBDH A = D := rfl
  simpa only [realGame_sokKeyExchange, idealGame_sokKeyExchange, hEq] using hsec A hA

end CslibFrontierTests.Crypto.SakaiOhgishiKasahara
