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
# Leftover-hash regularity for Micciancio–Peikert trapdoor CCA encryption

This module discharges the leftover-hash regularity hypothesis `hlhl` of
`Cslib.Crypto.Protocols.MP12.mp12_selTagAdvantage_le` and
`Cslib.Crypto.Protocols.MP12.mp12_cca2Advantage_le` using
`Cslib.Crypto.LWE.Trapdoor.closeTo_mul_binaryTrapdoor_uniform` and
`Cslib.Crypto.LWE.Trapdoor.closeTo_mul_sampleTrapdoorMatrix_uniform`.

For both uniform binary trapdoors (`P.trapS = sampleBinaryTrapdoor mbar n w`) and centered-binomial
trapdoors (`P.trapS = sampleTrapdoorMatrix mbar n w η` with `1 ≤ η`), `lhlReal P` is proven within
`lhlBound n mbar w = (n * w) * √(2 ^ (w * n) / 2 ^ mbar) / 2` of uniform, allowing callers to
invoke `mp12_selTagAdvantage_le` and `mp12_cca2Advantage_le` with no unproved regularity premise.

## Main results

* `Cslib.Crypto.Protocols.MP12.closeTo_lhlReal_of_binaryTrapdoor`: leftover-hash closeness of
  `lhlReal P` to uniform for binary trapdoors.
* `Cslib.Crypto.Protocols.MP12.closeTo_lhlReal_of_sampleTrapdoorMatrix`: leftover-hash closeness
  of `lhlReal P` to uniform for centered-binomial trapdoors with `1 ≤ η`.

## Scope

* All bounds remain concrete at fixed parameters over `ProbComp` and `PMF`, discharging the
  leftover-hash regularity premise (`hlhl`) of `MicciancioPeikertCCA.lean` while leaving `IsPPT` /
  efficiency certificates for `mp12Reduction` and asymptotic family security open (tracked in
  `#13172`).
-/

public section

namespace Cslib.Crypto.Protocols.MP12

open Cslib Cslib.Crypto Cslib.Crypto.LWE.Trapdoor Cslib.Probability
open scoped NNReal _root_.Matrix

variable {n mbar w : ℕ}

private theorem closeTo_lhlReal_of_closeTo_mul (P : MP12Params n mbar w) {ε : ℝ≥0}
    (h : CloseTo
      ((PMF.uniformOfFintype (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))).bind fun Abar =>
        (ProbComp.eval P.trapS).map fun R =>
          (Abar, Abar * R.map (Int.cast : ℤ → ZMod (2 ^ w))))
      (PMF.uniformOfFintype
        (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
          Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
      ε) :
    CloseTo (lhlReal P)
      (PMF.uniformOfFintype
        (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
          Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
      ε := by
  convert h using 1
  simp only [lhlReal, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rfl

/-- Leftover-hash regularity of `lhlReal P` when `P.trapS = sampleBinaryTrapdoor mbar n w`. -/
theorem closeTo_lhlReal_of_binaryTrapdoor (P : MP12Params n mbar w)
    (htrap : P.trapS = sampleBinaryTrapdoor mbar n w) :
    CloseTo (lhlReal P)
      (PMF.uniformOfFintype
        (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
          Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
      (lhlBound n mbar w) :=
  closeTo_lhlReal_of_closeTo_mul P (htrap ▸ closeTo_mul_binaryTrapdoor_uniform n mbar w)

/-- Leftover-hash regularity of `lhlReal P` when `P.trapS = sampleTrapdoorMatrix mbar n w η`
with `1 ≤ η`. -/
theorem closeTo_lhlReal_of_sampleTrapdoorMatrix (P : MP12Params n mbar w) {η : ℕ} (hη : 1 ≤ η)
    (htrap : P.trapS = sampleTrapdoorMatrix mbar n w η) :
    CloseTo (lhlReal P)
      (PMF.uniformOfFintype
        (Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) ×
          Matrix (Fin n) (Fin n × Fin w) (ZMod (2 ^ w))))
      (lhlBound n mbar w) :=
  closeTo_lhlReal_of_closeTo_mul P (htrap ▸ closeTo_mul_sampleTrapdoorMatrix_uniform n mbar w hη)

end Cslib.Crypto.Protocols.MP12
