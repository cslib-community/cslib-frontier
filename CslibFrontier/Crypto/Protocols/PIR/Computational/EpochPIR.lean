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
* `CslibFrontier.Crypto.Protocols.PIR.Computational.EpochPIR.Security`: adaptive rotated-secret
  privacy with zero `d`-factor loss (`epochPIR_rotatedSecrets_adaptive_privacy_le`,
  `epochPIR_rotatedSecrets_adaptive_privacy_le_of_signInvariant`), modular composition correctness
  (`epochPIR_compose_correct`), 3-hybrid adaptive composition privacy
  (`epochPIR_compose_adaptive_privacy_le`), and end-to-end `cmuxRowSelector` instantiation
  (`epochPIR_cmux_instantiation_correct_and_private`).

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *EpochPIR: Low Amortized Communication
  PIR at Near-Optimal Throughput*][AkhavanMahdaviPatelSeoYeo2026EpochPIR], Cryptology ePrint
  Archive, Paper 2026/3025, 2026.
* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
-/
