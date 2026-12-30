/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.TypedPush
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.TypedPushChannel

/-!
# Collected results: push-semantics (`UC.TypedPush`) DHKE and composed OTP secure channel
-/

register_result "uc-typedpush-dh-key-exchange" where
  title := "Pull-bridge-embedded UC.TypedPush realization of Diffie-Hellman key exchange from DDH \
    (with explicit fuel, query, and sampling budgets)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.closeTo_run_dh_typedPush,
    Cslib.Crypto.Protocols.UC.eval_run_dh_typedPush_eq_of_nonempty,
    Cslib.Crypto.Protocols.UC.dh_typedPush_close_of_ddh,
    Cslib.Crypto.Protocols.UC.dh_typedPush_dummy_close_of_ddh,
    Cslib.Crypto.Protocols.UC.dh_typedPush_execCut_dummy_close_of_ddh,
    Cslib.Crypto.Protocols.UC.advantage_dh_typedPush_corruptRelease_eq_one
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.dh_typedPush_none_eq_zero,
    Cslib.Crypto.Protocols.UC.isQueryBounded_run_dhReal_typedPush,
    Cslib.Crypto.Protocols.UC.isQueryBounded_run_fkeGroup_dhSim_typedPush,
    Cslib.Crypto.Protocols.UC.eval_run_fkeGroup_dhSim_corruptRelease_timeout
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) in this library's statically \
    typed single-token push runtime TypedPush.ucTypedPushSystem, quantifying exclusively over \
    pull-bridge-embedded wrappers (ucAdvComp, ucEnvComp), not arbitrary native PushComponent \
    adversaries or EnvComponent environments, with two fixed parties (Fin 2), static corruption, \
    and no claimed equivalence to Canetti's ITM UC model. Lifts single-session sampled-setup DHKE \
    (dhReal vs. fkeGroup) using the unconditional 3-external-query bound isExtQueryBounded_dhSim \
    (ideal fuel ucPullBridgeFuel bZ (3 * tA), no orderBits premise): concrete all-honest CloseTo \
    error Adv^DDH + 4 / 2^κ, exact 0-error simulation for nonempty C, asymptotic \
    Computational.Close under PrimeOrderGroupFamily.DDH (uniform strict-PPT auxiliary-input \
    samplers only, not non-uniform advice; unconditional for dummyAdversary and dhExecCutSource, \
    and inheriting DhAdversaryAdmissible plus AdversaryCap for general dhSource adversaries), and \
    an equal-fuel corrupted-sender timeout separation of advantage 1 for \
    ucPullBridgeFuel (m + 1) 1 ≤ fuel ≤ 4 + 8 * m (refuting tS = 2 at m = 2). Companion theorems \
    give zero-timeout completion and reachable-run sampling budgets (bounding F.order d only on \
    (gen κ).eval.support on both the real and ideal sides, with no uniform orderBits across \
    F.Desc); exactness of ucPullBridgeFuel k 1 = 4 * k + 1 follows from \
    TypedPush.eval_run_repeatPushProbeEnv_dummy."

register_result "uc-typedpush-dh-otp-channel" where
  title := "Pull-bridge-embedded UC.TypedPush realization of the composed Diffie-Hellman and \
    additive OTP secure channel from DDH (with explicit fuel, query, and sampling budgets)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.closeTo_run_dhOtp_typedPush,
    Cslib.Crypto.Protocols.UC.eval_run_dhOtp_typedPush_eq_of_nonempty,
    Cslib.Crypto.Protocols.UC.dhOtp_typedPush_dummy_close_of_ddh,
    Cslib.Crypto.Protocols.UC.dhOtp_typedPush_close_of_ddh,
    Cslib.Crypto.Protocols.UC.eval_run_dhOtp_typedPush_honestDeliver_eq_pure_some_true,
    Cslib.Crypto.Protocols.UC.advantage_dhOtp_typedPush_outerFuel_eq_one
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_dhOtpSim,
    Cslib.Crypto.Protocols.UC.dhOtp_typedPush_none_eq_zero,
    Cslib.Crypto.Protocols.UC.isQueryBounded_run_dhOtpProtocol_typedPush,
    Cslib.Crypto.Protocols.UC.isQueryBounded_run_fsmt_dhOtpSim_typedPush
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) in this library's statically \
    typed single-token push runtime TypedPush.ucTypedPushSystem, quantifying exclusively over \
    pull-bridge-embedded wrappers (ucAdvComp, ucEnvComp), not arbitrary native push components, \
    with two fixed parties (Fin 2), static corruption, and no claimed equivalence to Canetti's ITM \
    UC model. Composes padProtocol over PadScheme.group with adapted dhReal (slot 0) and fauth \
    (slot 1) against fsmt, restricted to a deterministic per-κ group schedule desc : ℕ → F.Desc \
    (gen := fun κ => pure (desc κ); constant desc fails DDH; polytime desc for strict-PPT results) \
    and a single fair-coin simulator dhOtpSim (sampleGroupKey via F.sampleExp) with unconditional \
    12-external-query bound isExtQueryBounded_dhOtpSim (ideal fuel ucPullBridgeFuel bZ (12 * tA)). \
    Establishes concrete all-honest CloseTo error Adv^DDH + 5 / 2^κ, exact 0-error simulation for \
    nonempty C, asymptotic Computational.Close under DDH (fun κ => PMF.pure (desc κ)) with uniform \
    strict-PPT auxiliary-input samplers (unconditional for dummyAdversary; \
    SteadyAdversaryAdmissible plus AdversaryCap at C = ∅ for general adversaries; strict-PPT \
    certificates isPPT_dhOtpSim and isPPT_dhOtpHopEnv live in OTPChannel.lean), 7-query honest-run \
    completeness at fuel ≥ 29, and an equal-fuel outer-query timeout separation of advantage 1 for \
    3 ≤ fuel ≤ 4. Companion theorems give zero-timeout completion and reachable-run sampling \
    budgets using F.order (desc κ) directly on both the real and ideal sides (no uniform \
    orderBits across F.Desc)."
