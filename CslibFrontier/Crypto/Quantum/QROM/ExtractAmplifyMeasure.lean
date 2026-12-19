/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure.Core
public import CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure.SingleSidedO2H
public import CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure.TightO2H

/-!
# Extract-Amplify-Measure (`EAM-O2H`) QROM Engine

Umbrella module exporting the Extract-Amplify-Measure (`EAM`) One-Way to Hiding (`O2H`) engine
built directly over `Cslib.Crypto.QROM.QuantumOracleAlg`, `Cslib.Crypto.QROM.O2HCore`, and
`Cslib.Crypto.QROM.GamePlaying`, inspired by Ge, Yang, and Yu ([GeYangYu2026], IACR ePrint
2026/2370; metadata and abstract verified from `https://eprint.iacr.org/2026/2370`, raw PDF not
inspected locally and no internal theorem numbers or page locators attributed here):

* `CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure.Core`: finite-dimensional unitary
  rewinding (`unitaryEquiv`, `runFromEquiv`, `rewindAfter`), exact subset telescoping
  (`runAt_sub_runPunctured_eq_sum`, `runAt_sub_runAt_eq_sum`), single-sided MRM extraction weights
  (`mrmBranchExtractProb`, `mrmComplBranchExtractProb`, `mrmTotalExtractProb`), general
  Hilbert-space Brassard–Høyer–Mosca–Tapp amplitude amplification (`ampIterate`,
  `measureProb_ampIterate_pow`, `eamAmpProb`, `eamAmpProb_lower_bound`), and coherent EAM extractor
  states (`o2hCoherentState`, `mrmCoherentState`, `eamO2HProb`, `eamMRMProb`).
* `CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure.SingleSidedO2H`: pure single-sided
  `O(q · ε)` MRM-O2H (zero `√ε` loss, no `O_S`), single-sided `O(√q · ε)` `SSEAM-O2H` (zero `√ε`
  loss, no simultaneous `(G, H)` queries), and `Cslib.Crypto.Game.advantage` bridges.
* `CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure.TightO2H`: parametric and tight `O(ε)`
  `DSEAM-O2H` bounds (`advantage_dseam_o2h_tight`, `advantage_dseam_o2h_symmetric_tight`)
  eliminating both square-root loss and `q`-dependent query loss over
  `CslibFrontier.Crypto.Quantum.QROM.GamePlaying`.

## References

* [J. Ge, K. Yang, Y. Yu, *Extract-Amplify-Measure: Single-Sided and Tight O2H with Applications
  to CCA Security in the Quantum Random Oracle Model*][GeYangYu2026], IACR ePrint 2026/2370
  (metadata and abstract verified; raw PDF not inspected locally).
* [G. Brassard, P. Høyer, M. Mosca, A. Tapp, *Quantum Amplitude Amplification and
  Estimation*][BrassardHoyerMoscaTapp2002], Contemporary Mathematics 305:53–74, 2002.
* [A. Ambainis, M. Hamburg, D. Unruh, *Quantum Security Proofs Using Semi-classical
  Oracles*][AHU2019], CRYPTO 2019 (`ePrint 2018/904`, locator not verified).
-/
