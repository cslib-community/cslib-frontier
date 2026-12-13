/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.EpochPIR.Hints
public import CslibFrontier.Crypto.Protocols.PIR.Computational.EpochPIR.Core
public import CslibFrontier.Crypto.Protocols.PIR.Computational.EpochPIR.Security

/-!
# EpochPIR Single-Server Amortized-Batch Computational PIR

Root module re-exporting the EpochPIR development over `Negacyclic`:

* `CslibFrontier.Crypto.Protocols.PIR.Computational.EpochPIR.Hints`: rotated secrets (`epochSecret`,
  `mul_rotMatrix_row_eq_negacyclicRev`), bivariate negacyclic hint products and width-`w` windowed
  slicing (`hintProduct`, `hintProduct_eq_bivariateNegacyclicMul`, `hintWindowProduct`,
  `hintProduct_phase_and_noise_le`).
* `CslibFrontier.Crypto.Protocols.PIR.Computational.EpochPIR.Core`: `ZMod.modulusSwitch` hint/answer
  rounding (`roundHint`, `roundAns`, `hintRounding_error_le`), column selector `Col` (`colSelect`,
  `colSelect_phase_and_noise_le`), pluggable `RowSelector`, and concrete `cmuxRowSelector`
  (`cmuxRowSelector_correct`).
* `CslibFrontier.Crypto.Protocols.PIR.Computational.EpochPIR.Security`: concrete adaptive
  rotated-secret advantage bound with no `d`-factor loss
  (`epochPIR_rotatedSecrets_adaptive_advantage_le`), modular composition correctness
  (`epochPIR_colSelect_phase_and_noise_le`, `epochPIR_compose_correct`), the `cmuxRowSelector`
  instantiation (`epochPIR_cmux_correct`), and the concrete hybrid advantage bound for the
  composed protocol (`epochPIR_compose_adaptive_advantage_le`).

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *EpochPIR: Low Amortized Communication
  PIR at Near-Optimal Throughput*][AkhavanMahdaviPatelSeoYeo2026EpochPIR], Cryptology ePrint
  Archive, Paper 2026/3025, 2026.
* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
-/
