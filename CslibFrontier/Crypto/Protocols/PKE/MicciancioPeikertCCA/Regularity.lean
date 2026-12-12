/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity
public import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA

/-!
# Leftover-hash-free concrete bounds for Micciancio–Peikert trapdoor CCA encryption

This module discharges the leftover-hash regularity hypothesis `hlhl` of
`Cslib.Crypto.Protocols.MP12.mp12_selTagAdvantage_le` and
`Cslib.Crypto.Protocols.MP12.mp12_cca2Advantage_le` using
`Cslib.Crypto.LWE.Trapdoor.closeTo_mul_binaryTrapdoor_uniform` and
`Cslib.Crypto.LWE.Trapdoor.closeTo_mul_sampleTrapdoorMatrix_uniform`.

For both uniform binary trapdoors (`P.trapS = sampleBinaryTrapdoor mbar n w`) and centered-binomial
trapdoors (`P.trapS = sampleTrapdoorMatrix mbar n w η` with `1 ≤ η`), `lhlReal P` is proven within
`lhlBound n mbar w = (n * w) * √(2 ^ (w * n) / 2 ^ mbar) / 2` of uniform, yielding concrete
selective-tag weak CCA and CHK IND-CCA2 bounds with no unproved regularity premise.

## Main results

* `Cslib.Crypto.Protocols.MP12.closeTo_lhlReal_of_binaryTrapdoor`: leftover-hash closeness of
  `lhlReal P` to uniform for binary trapdoors.
* `Cslib.Crypto.Protocols.MP12.closeTo_lhlReal_of_sampleTrapdoorMatrix`: leftover-hash closeness
  of `lhlReal P` to uniform for centered-binomial trapdoors with `1 ≤ η`.
* `Cslib.Crypto.Protocols.MP12.mp12_selTagAdvantage_le_of_binaryTrapdoor`,
  `Cslib.Crypto.Protocols.MP12.mp12_selTagAdvantage_le_of_sampleTrapdoorMatrix`: concrete
  selective-tag weak CCA bounds without an LHL hypothesis.
* `Cslib.Crypto.Protocols.MP12.mp12_cca2Advantage_le_of_binaryTrapdoor`,
  `Cslib.Crypto.Protocols.MP12.mp12_cca2Advantage_le_of_sampleTrapdoorMatrix`: concrete CHK
  IND-CCA2 bounds without an LHL hypothesis.

## Scope

* All bounds remain concrete at fixed parameters over `ProbComp`, `ProbOracleComp`, and
  `Experiment`, discharging the leftover-hash regularity premise (`hlhl`) of
  `MicciancioPeikertCCA.lean` while leaving `IsPPT` / efficiency certificates for `mp12Reduction`
  and asymptotic family security open (tracked in `#13172`).
-/

public section

namespace Cslib.Crypto.Protocols.MP12

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.LWE.Trapdoor Cslib.Probability
open scoped NNReal _root_.Matrix

variable {n mbar w : ℕ}

/-- Leftover-hash regularity of `lhlReal P` when `P.trapS = sampleBinaryTrapdoor mbar n w`. -/
theorem closeTo_lhlReal_of_binaryTrapdoor (P : MP12Params n mbar w)
    (htrap : P.trapS = sampleBinaryTrapdoor mbar n w) :
    CloseTo (lhlReal P)
      (PMF.uniformOfFintype
        (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
          Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
      (lhlBound n mbar w) := by
  have h := closeTo_mul_binaryTrapdoor_uniform n mbar w
  convert h using 1
  simp only [lhlReal, htrap, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rfl

/-- Leftover-hash regularity of `lhlReal P` when `P.trapS = sampleTrapdoorMatrix mbar n w η`
with `1 ≤ η`. -/
theorem closeTo_lhlReal_of_sampleTrapdoorMatrix (P : MP12Params n mbar w) {η : ℕ} (hη : 1 ≤ η)
    (htrap : P.trapS = sampleTrapdoorMatrix mbar n w η) :
    CloseTo (lhlReal P)
      (PMF.uniformOfFintype
        (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
          Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
      (lhlBound n mbar w) := by
  have h := closeTo_mul_sampleTrapdoorMatrix_uniform n mbar w hη
  convert h using 1
  simp only [lhlReal, htrap, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rfl

/-- Concrete selective-tag weak CCA bound for binary MP12 trapdoors with the leftover-hash
regularity premise discharged. -/
theorem mp12_selTagAdvantage_le_of_binaryTrapdoor (P : MP12Params n mbar w) {BR : ℕ}
    (hP : P.Valid BR) (htrap : P.trapS = sampleBinaryTrapdoor mbar n w)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) {u : Fin n → ZMod 2 // u ≠ 0}
      (CtBody n mbar w)) :
    (mp12Scheme P).selTagAdvantage A ≤
      2 * lhlBound n mbar w + smudgingBound n w mbar BR P.Be P.B1 +
        LWE.advantage (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
          (ProbComp.eval (mp12ErrS P)) (mp12Reduction P A) :=
  mp12_selTagAdvantage_le P hP A (closeTo_lhlReal_of_binaryTrapdoor P htrap)

/-- Concrete selective-tag weak CCA bound for centered-binomial MP12 trapdoors (`1 ≤ η`) with the
leftover-hash regularity premise discharged. -/
theorem mp12_selTagAdvantage_le_of_sampleTrapdoorMatrix (P : MP12Params n mbar w) {BR η : ℕ}
    (hP : P.Valid BR) (hη : 1 ≤ η) (htrap : P.trapS = sampleTrapdoorMatrix mbar n w η)
    (A : TagPKE.SelTagAdversary (PublicKey n mbar w) {u : Fin n → ZMod 2 // u ≠ 0}
      (CtBody n mbar w)) :
    (mp12Scheme P).selTagAdvantage A ≤
      2 * lhlBound n mbar w + smudgingBound n w mbar BR P.Be P.B1 +
        LWE.advantage (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
          (ProbComp.eval (mp12ErrS P)) (mp12Reduction P A) :=
  mp12_selTagAdvantage_le P hP A (closeTo_lhlReal_of_sampleTrapdoorMatrix P hη htrap)

/-- Concrete CHK IND-CCA2 bound for binary MP12 trapdoors with the leftover-hash regularity
premise discharged. -/
theorem mp12_cca2Advantage_le_of_binaryTrapdoor {VK OTSK Sig : Type}
    [DecidableEq VK] [DecidableEq Sig] [Inhabited Sig]
    (P : MP12Params n mbar w) {BR : ℕ} (hP : P.Valid BR)
    (htrap : P.trapS = sampleBinaryTrapdoor mbar n w)
    {OTS : Signature.Scheme VK OTSK (CtBody n mbar w) Sig}
    (encodeVK : VK → {u : Fin n → ZMod 2 // u ≠ 0}) (henc : Function.Injective encodeVK)
    (A : BitCCA2Adversary (PublicKey n mbar w) (CHKCiphertext VK (CtBody n mbar w) Sig)) :
    (mp12Scheme P).cca2Advantage (OTS := OTS) encodeVK A ≤
      2 * lhlBound n mbar w + smudgingBound n w mbar BR P.Be P.B1 +
        LWE.advantage (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
          (ProbComp.eval (mp12ErrS P))
          (mp12Reduction P (TagPKE.cca2ToSelTag (OTS := OTS) encodeVK A)) +
        (OTS.oneTimeSufCmaExperiment
          ((mp12Scheme P).cca2ToForger (OTS := OTS) encodeVK A)).succProbability :=
  mp12_cca2Advantage_le P hP encodeVK henc A (closeTo_lhlReal_of_binaryTrapdoor P htrap)

/-- Concrete CHK IND-CCA2 bound for centered-binomial MP12 trapdoors (`1 ≤ η`) with the
leftover-hash regularity premise discharged. -/
theorem mp12_cca2Advantage_le_of_sampleTrapdoorMatrix {VK OTSK Sig : Type}
    [DecidableEq VK] [DecidableEq Sig] [Inhabited Sig]
    (P : MP12Params n mbar w) {BR η : ℕ} (hP : P.Valid BR) (hη : 1 ≤ η)
    (htrap : P.trapS = sampleTrapdoorMatrix mbar n w η)
    {OTS : Signature.Scheme VK OTSK (CtBody n mbar w) Sig}
    (encodeVK : VK → {u : Fin n → ZMod 2 // u ≠ 0}) (henc : Function.Injective encodeVK)
    (A : BitCCA2Adversary (PublicKey n mbar w) (CHKCiphertext VK (CtBody n mbar w) Sig)) :
    (mp12Scheme P).cca2Advantage (OTS := OTS) encodeVK A ≤
      2 * lhlBound n mbar w + smudgingBound n w mbar BR P.Be P.B1 +
        LWE.advantage (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
          (ProbComp.eval (mp12ErrS P))
          (mp12Reduction P (TagPKE.cca2ToSelTag (OTS := OTS) encodeVK A)) +
        (OTS.oneTimeSufCmaExperiment
          ((mp12Scheme P).cca2ToForger (OTS := OTS) encodeVK A)).succProbability :=
  mp12_cca2Advantage_le P hP encodeVK henc A (closeTo_lhlReal_of_sampleTrapdoorMatrix P hη htrap)

end Cslib.Crypto.Protocols.MP12
