/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.OPRF.FIPR.Protocol
public import CslibFrontier.Crypto.Protocols.OPRF.FIPR.DDHOT
public import CslibFrontier.Crypto.Protocols.OPRF.FIPR.PRF
public import CslibFrontier.Crypto.Protocols.OPRF.FIPR.PSI
public import CslibFrontier.Crypto.Protocols.OPRF.FIPR.NRUnitCollision
public import CslibFrontier.Crypto.Protocols.OPRF.FIPR.PSIAsymptotic
public import CslibFrontier.Crypto.Protocols.OPRF.FIPR.PSIOraclePPT

/-!
# Freedman–Ishai–Pinkas–Reingold (2005) Standard-Model Oblivious PRF

Topic hub re-exporting the standard-model semi-honest oblivious pseudorandom function (OPRF)
formalization motivated by [FreedmanIshaiPinkasReingold2005], combining the Naor–Reingold PRF
([NaorReingold2004]) with 1-out-of-2 oblivious transfer and Naor–Pinkas DDH-OT ([NaorPinkas2001]):

* `CslibFrontier.Crypto.Protocols.OPRF.FIPR.Protocol`: ideal single-query OPRF functionality
  (`oprfSpec`, `oprfFunctionality`), unit-exponent Naor–Reingold evaluation (`NRUnitKey`,
  `nrUnitEval`), batch-OT and sequential-OT FIPR OPRF protocols (`fiprOPRFBatchProtocol`,
  `fiprOPRFSeqOTProtocol`), computable `(ZMod q)ˣ`-OT bridge (`zmodUnitsToBits`, `bitsToZModUnits`,
  `zmodUnitsOTOfGroupOT`), and `otSpec G`-hybrid OPRF (`fiprOPRFGroupOTProtocol`).
* `CslibFrontier.Crypto.Protocols.OPRF.FIPR.DDHOT`: fixed-group plain-model DDH-OT composition
  (`fiprOPRFDDHOTProtocol`) and composition of exact-uniform-blinding `fiprOPRFGroupOTProtocol`
  with fair-coin `PrimeOrderGroupFamily.ddhOTProbProtocol` (`fiprOPRFDDHOTProbProtocol`), giving
  concrete four-coalition reduction bounds and unconditional statistical non-receiver
  negligibility.
* `CslibFrontier.Crypto.Protocols.OPRF.FIPR.PRF`: `NRUnitKey` ↔ full `ZMod q` Naor–Reingold
  statistical bridge (`≤ L / q`) and ideal-sampling word-level DDH PRF security
  (`negligible_nrUnitWordGame_ideal_of_DDH`).
* `CslibFrontier.Crypto.Protocols.OPRF.FIPR.PSI`: batched OPRF sequential realization, ideal PSI
  functionality (`psiFunctionality`), OPRF-PSI protocol (`oprfPSIProtocol`, `rfPSIProtocol`),
  lazy-sampling receiver simulator (`psiReceiverSim`), and group-OT / plain-model DDH-OT PSI
  compositions (`oprfPSIGroupOTProtocol`, `oprfPSIDDHOTProtocol`, `oprfPSIDDHOTProbProtocol`).
* `CslibFrontier.Crypto.Protocols.OPRF.FIPR.NRUnitCollision`: exact `2 / q` pairwise collision
  probability (`nrUnitEval_collision_prob_eq`), statistical OPRF-PSI correctness and non-receiver
  privacy (`nrUnitPSI_error_prob_le_stat`, `semiHonestAdvantage_oprfPSI_ne_receiver_le_stat`), and
  asymptotic `F.DDH`-only correctness and plain-model non-receiver PSI security
  (`negligible_nrUnitPSI_error_of_DDH`,
  `negligible_advantage_oprfPSIDDHOTProb_of_ne_receiver_of_DDH`).
* `CslibFrontier.Crypto.Protocols.OPRF.FIPR.PSIAsymptotic`: ideal-sampling,
  unrestricted-simulator non-receiver and receiver OPRF-hybrid PSI bounds in `batchOPRFWorld`
  from `F.DDH setup` and an `OraclePSITestMatch` function oracle (`#5293`, not
  `ProtocolFamily.SemiHonestSecure`; `advantage_oprfPSI_setup_ne_receiver_le`,
  `advantage_oprfPSI_setup_receiver_le`, `negligible_oprfPSI_hybrid_ideal_of_DDH_of_oracle`).
* `CslibFrontier.Crypto.Protocols.OPRF.FIPR.PSIOraclePPT`: structured `PSIWords` encoding
  (`encPSIWords`), lossless view encoding (`psiReceiverWords`), and uniform oracle PPT word
  adversary (`psiWordAdversary`) giving the ideal-sampling, unrestricted-simulator
  `batchOPRFWorld` corrupted-receiver (`I = {1}`) bound from `F.DDH setup` alone for word-level PPT
  tests (`negligible_oprfPSI_hybrid_ideal_of_DDH`, tracked under `#5293`).

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.FIPR.oprfSpec`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfFunctionality`: ideal single-query OPRF specification and
  functionality.
* `Cslib.Crypto.Protocols.OPRF.FIPR.NRUnitKey`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitEval`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFBatchProtocol`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFGroupOTProtocol`: unit-exponent Naor–Reingold and
  OT-hybrid FIPR OPRF protocols.
* `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFDDHOTProtocol`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFDDHOTProbProtocol`: plain-model DDH-OT compositions
  of the exact-uniform-blinding FIPR OPRF.
* `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitWordRealGame`: word-level ideal-sampling `NRUnitKey`
  PRF game.
* `Cslib.Crypto.Protocols.OPRF.FIPR.psiFunctionality`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSIProtocol`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSIDDHOTProtocol`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfPSIDDHOTProbProtocol`: ideal PSI functionality and
  OPRF-hybrid / plain-model DDH-OT PSI protocols.
* `Cslib.Crypto.Protocols.OPRF.FIPR.PSIReceiverView`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.OraclePSITestMatch`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.PSIWords`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.psiReceiverWords`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.psiWordAdversary`: function-oracle test matching and `PSIWords`
  receiver-view encoding.

## Main results

* `Cslib.Crypto.Protocols.OPRF.FIPR.perfectSemiHonestPrivate_fiprOPRFBatch`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.perfectSemiHonestPrivate_fiprOPRFGroupOT`: exact zero-error
  OT-hybrid semi-honest privacy of the FIPR OPRF across all four static coalitions.
* `Cslib.Crypto.Protocols.OPRF.FIPR.semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.semiHonestAdvantage_fiprOPRFDDHOT_eq_mul_ddhAdvantage`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_fiprOPRFDDHOTProb_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.negligible_advantage_fiprOPRFDDHOTProb_of_ne_receiver`:
  plain-model DDH-OT reduction steps and unconditional non-receiver statistical negligibility.
* `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_nrUnitFn_nrFn_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.negligible_nrUnitWordGame_ideal_of_DDH`: unit-key
  Naor–Reingold statistical bridge and ideal-sampling DDH PRF security.
* `Cslib.Crypto.Protocols.OPRF.FIPR.semiHonestAdvantage_rfPSI_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.semiHonestAdvantage_oprfPSI_receiver_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_oprfPSIDDHOTProb_receiver_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitEval_collision_prob_eq`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.negligible_nrUnitPSI_error_of_DDH`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.negligible_advantage_oprfPSIDDHOTProb_of_ne_receiver_of_DDH`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.negligible_oprfPSI_hybrid_ideal_of_DDH_of_oracle`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.negligible_oprfPSI_hybrid_ideal_of_DDH`:
  OPRF-PSI privacy, exact `2 / q` unit-key collisions, and `F.DDH`-only asymptotic correctness,
  non-receiver plain-model bounds, and ideal-sampling, unrestricted-simulator `batchOPRFWorld`
  receiver bounds (`#5293`).

## References

* [M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious
  Pseudorandom Functions*][FreedmanIshaiPinkasReingold2005], TCC 2005, LNCS 3378, Springer, 2005,
  pp. 303–324.
* [M. Naor and O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*][NaorReingold2004], Journal of the ACM 51(2), 2004, pp. 231–262.
* [M. Naor and B. Pinkas, *Efficient Oblivious Transfer Protocols*][NaorPinkas2001], SODA 2001,
  SIAM, 2001, pp. 448–457.
-/
