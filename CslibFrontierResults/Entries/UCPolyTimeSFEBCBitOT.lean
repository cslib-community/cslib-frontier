/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFEBCBitOT

/-!
# Collected results: polynomial-time secure evaluation over explicit broadcast and bit OT
-/

open Cslib.Crypto.Protocols.UC in
register_result "uc-polytime-sfe-bc-bitot" where
  title := "Uniform polynomial-time multiparty SFE over explicit broadcast and bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_fsfePolyTime_eq_of_le_one,
    advantage_maliciousGMWCircuitFamilyOfBCBitOT_fsfePolyTime_compSim_le_of_exact,
    advantage_maliciousGMWCircuitFamilyOfBCBitOT_fsfePolyTime_compSim_le_of_empty_or_univ,
    exists_maliciousGMWOfBCBitOT_emulatesOn_fsfePolyTime_of_syncBarrier
  ]
  review := .recorded
  scope := "Original intermediate library composition (original := true, sources := []). \
    Lifts the threshold-free uniform circuit-family protocol \
    maliciousGMWCircuitFamilyProtocolOfBCBitOT directly to arbitrary deterministic \
    polynomial-time multiparty functions fsfePolyTime n wIn wOut F (unary-computable widths \
    wIn, wOut allowed to grow with kappa), compiling F once via \
    exists_circuitFamily_eval_exec_eq_fsfePolyTime before choosing the control port, adversary, \
    corruption set, environment, or sampler. \
    Covers: (1) exact ProbComp.eval equality for n <= 1 (including n = 0 and n = 1, where \
    pairCount n = 0) with no computability premise; (2) call-independent bound \
    authGMWOfBitOTBaseErr for all n : Nat when Cset is downward closed; (3) call-independent \
    committed-AND soundness bound (pairCount n * (mulExtCap (authGMWPairCap ...) kappa * \
    2^(-kappa))) for all n : Nat when Cset = {} or Cset = Finset.univ (exact simulation is not \
    claimed for n >= 2); and (4) for fixed n >= 1 ([NeZero n]), uniform polynomial-time circuit \
    codes and exact padded-output correctness of C, uniform strict PPT for both the protocol and \
    maliciousGMWCircuitFamilySimOfBCBitOT, negligibility of authGMWOfBCBitOTErr at \
    gmwCircuitFamilyCap and maliciousGMWCircuitFamilyComposeCalls under every polynomially \
    bounded call schedule, a direct dummyAdversary Computational.Witness into \
    Computational.Profile.execCut of fsfePolyTime, asymptotic Computational.EmulatesOn in both \
    maliciousGMWCircuitFamilyOfBCBitOTSource and maliciousGMWCircuitFamilyOfBCBitOTExecCutSource, \
    external-call-indexed Computational.ConcreteWitness bounds into both the uncapped \
    maliciousGMWCircuitFamilyCallTarget and the Computational.Profile.execCut call-indexed target \
    of fsfePolyTime, and steadiness-free uniform strict-PPT untruncated real and ideal output \
    laws for AdversaryRequestCostBounded adversaries and HasPolyRequestCost environments. \
    Model boundary: constant-party, single-session, static-corruption, pull-based, \
    monolithic-state, uniform strict-PPT word-port UC model with zero computational hardness \
    assumptions; retains synchronous AuthGMWNetQ.finalizeWire, Finset.Nonempty-gated \
    AuthGMWNetQ.abort, and slot-1 MultiHComNetQ.abort barriers, two separate local instances of \
    fMultiBCWord (1-bit payload caps), local bidirectional fot Bool in nested dynamic-SID \
    sessions, inline authenticated channels, and adversary-supplied challenge bit lists. \
    Does not prove Computational.Realizes, Computational.BoundedEmulation, a \
    point-to-point-channel or OT-only realization, or ITM UC [Canetti2020]."
