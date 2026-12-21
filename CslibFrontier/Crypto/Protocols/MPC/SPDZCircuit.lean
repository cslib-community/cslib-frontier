/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Eval
public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.MacCheck
public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Triples
public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.OnlinePrivacy

/-!
# Multi-Party SPDZ Online Arithmetic Circuit Evaluation, `MACCheck` Soundness, and Privacy

Umbrella barrel module re-exporting $m$-party SPDZ online evaluation of arbitrary arithmetic
circuits over `ZMod q` ([DamgardPastroSmartZakarias2012], online phase Fig. 1), batch `MACCheck`
completeness and static-shift soundness ([DamgardKellerLarraiaPastroSchollSmart2013], §5.1,
Lemma 1; App. D.1, Fig. 10; App. D.3), authenticated Beaver triple preprocessing, and exact
proper-coalition passive online-phase simulation:

* **`CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Eval`**: authenticated constants (`constShare`),
  authenticated Beaver triples (`AuthTriple`, `AuthTriple.Valid`), multiplication-gate indexing
  (`ProgramMulGate`, `mulLeftWire`, `mulRightWire`), multi-gate evaluation (`evalAuthProgramWith`,
  `evalAuthCircuitWith`, `evalAuthCircuit`), MAC-invariant preservation
  (`evalAuthCircuitWith_valid`, `evalAuthCircuit_valid`), and exact plaintext reconstruction
  (`evalAuthCircuit_secret`).
* **`CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.MacCheck`**: batch `MACCheck` interface
  (`circuitBatchLen`, `circuitBatchShares`, `circuitBatchOpened`, `circuitBatchError`,
  `circuitPartyCheckInput`), honest completeness `= 1`
  (`eval_snd_macCheckProtocol_circuit_eq_pure_true`), and the `2 / q` cheating bound in
  `SPDZ.macCheckSoundnessGame` under static additive shifts (`eval_macCheckSoundness_circuit_le`).
* **`CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Triples`**: ideal authenticated Beaver triple
  sampling (`sampleAuthTriple`, `sampleProgramTriples`, `sampleCircuitTriples`), corrupt-coalition
  slices (`CorruptAuthShare`, `CorruptAuthTriple`, `AuthTriple.restrict`), equivalence to
  `Beaver.beaverTripleFunctionality` (`map_toTripleShares_sampleAuthTriple`), and single-triple
  masked-opening privacy (`map_sampleAuthTriple_restrict_mask_eq_uniform`).
* **`CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.OnlinePrivacy`**: online views and traces
  (`AuthCircuitOnlineView`, `AuthCircuitOnlineTrace`, `spdzOnlineReal`, `spdzOnlineSim`,
  `spdzOnlineTraceSimWith`), exact proper-coalition simulation
  (`map_authCircuitOnlineTraceOf_eq_simWith`, `eval_spdzOnlineReal_eq_sim`), and exact uniformity
  of all opened Beaver mask pairs (`eval_openedMasks_eq_uniform`).

Companion modules `CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Active` (static-shift
single-batch simulation with abort) and `CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Concrete`
(concrete `Game.IndistinguishableWithin` / `Game.SuccWithin` bounds and sharpness attacks) import
this barrel directly.

## Source map

Locators refer to the IACR ePrint full versions: [DamgardPastroSmartZakarias2012] is ePrint
2011/535 (revision of 2012-11-05) and [DamgardKellerLarraiaPastroSchollSmart2013] is ePrint 2012/642
(revision of 2013-08-20). LNCS page and figure numbers are not verified.

## Scope

* **Prime field `ZMod q`:** Arithmetic and MACs are formalized over `ZMod q` (not general finite
  fields `𝔽_{p^k}`).
* **Standalone `MACCheck` cheating-equation game under static shifts:**
  `eval_macCheckSoundness_circuit_le` applies `SPDZ.eval_macCheckSoundnessGame_le` to the batch
  error `circuitBatchError` of `evalAuthCircuitWith` for static additive shifts `(mulShifts,
  outShifts)` fixed before `alpha` and the random weights `e` (and arbitrary `e`-dependent
  `deltaShift`). As in `SPDZ.lean`, it does not analyze an execution of `macCheckProtocol`, weight
  coin-flipping, computational commitment binding, or round-by-round adaptive tampering during the
  online phase.
* **Passive zero-shift online simulation and view boundaries:** `spdzOnlineReal` and
  `eval_spdzOnlineReal_eq_sim` cover passive, honest-opening evaluation (`mulShifts = 0`,
  `outShifts = 0`) with ideally sampled preprocessed triples (`sampleCircuitTriples`).
  `AuthCircuitOnlineView` models only corrupt triple shares (`corruptTriples`), all parties'
  multiplication-mask broadcast shares (`mulMsgs`), corrupt output shares (`corruptOutputs`), and
  summed public outputs (`publicOutputs`); it omits honest parties' output-opening shares, the
  `MACCheck` transcript, corrupt MAC key shares, and polynomial-time simulator (`PPT`) certificates.
* **Open follow-ups (`#5829`):** Offline preprocessing security, standalone triple sacrificing
  (`Cslib.Crypto.Protocols.MPC.Sacrifice`) and input-consistency checks, active/UC composition of
  the full online+`MACCheck` protocol, and `𝔽_{p^k}` generalization remain out of scope here and
  are tracked in `#5829`.

## References

* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012].
* [I. Damgård, M. Keller, E. Larraia, V. Pastro, P. Scholl, N. P. Smart, *Practical Covertly
  Secure MPC for Dishonest Majority — Or: Breaking the SPDZ
  Limits*][DamgardKellerLarraiaPastroSchollSmart2013].
-/
