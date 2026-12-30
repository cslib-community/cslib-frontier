/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.TypedPush

/-!
# Collected results: `UC.TypedPush` pull-bridge lift of Dolev–Strong broadcast
-/

register_result "uc-typedpush-dolevstrong" where
  title := "Statically typed pull-to-push bridge lift of UC Dolev–Strong broadcast (fixed n, t)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_ucTypedPushSystem_dsProtocol_eq_ideal,
    Cslib.Crypto.Protocols.UC.DolevStrong.typedPush_dsProtocol_dummy_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.DolevStrong.typedPush_dsProtocol_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.DolevStrong.typedPush_of_realizesWithin_dolevStrong,
    Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_execCut_dummy_typedPush_close,
    Cslib.Crypto.Protocols.UC.DolevStrong.typedPush_dsProtocol_stepProbe_sharp,
    Cslib.Crypto.Protocols.UC.DolevStrong.typedPush_dsProtocol_pollProbe_sharp
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.DolevStrong.typedPush_of_realizes_dolevStrong,
    Cslib.Crypto.Protocols.UC.DolevStrong.isQueryBounded_run_ucTypedPushSystem_dsProtocol,
    Cslib.Crypto.Protocols.UC.DolevStrong.isQueryBounded_run_ucTypedPushSystem_dsSim,
    Cslib.Crypto.Protocols.UC.DolevStrong.eval_run_ucTypedPushSystem_dsProtocol_none_eq_zero,
    Cslib.Crypto.Protocols.UC.DolevStrong.eval_run_ucTypedPushSystem_dsSim_none_eq_zero,
    Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_ideal_exec_dsWord_execCut_dummy_typedPush,
    Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_real_exec_dsWord_execCut_dummy_typedPush
  ]
  review := .recorded
  scope := "Independent library-original pull-to-push bridge lifts of Dolev-Strong authenticated \
    broadcast over the ideal fsyncSig and fSyncSigWord hybrids into UC.TypedPush's statically \
    typed three-role push wrapper model (ucEnvComp, ucAdvComp, ucProtoComp only; not arbitrary \
    native PushComponent adversaries or EnvComponent environments, and not ITM UC equivalence \
    [Canetti2020]). Fixed n and t with static corruptions; omits the two-value relay cap and \
    O(n^2) communication bound of [DolevStrong1983] Theorem 3. Concrete \
    Game.IndistinguishableWithin bounds hold at error 0 for arbitrary thresholds C.card <= t or \
    C = Finset.univ and dishonest majority t = n - 1, plus dynamic multi-session composition under \
    ucWithinCalls. Word-state Profile.execCut lifts inherit SteadyAdversaryAdmissible (#5293); \
    dummy execCut lifts take a per-run query bound bZ (with isQueryBounded_of_requestCost \
    converting #10521 requestCost bounds) and need no extra adversary query bound (tight \
    real-only fuel ucPullBridgeFuel (bZ k z) 1 for the real strict-PPT law), while \
    general-adversary execCut lifts take an explicit external-query bound tA k matching \
    TypedPush.typedPush_of_close. Sharpness proves exact 4-vs-5 timeout \
    separation attaining ucPullBridgeFuel 1 1 = 5 (dsStepProbeEnv) and exact 2-vs-3 party-port \
    separation (dsPollProbeEnv) for every C (single-query dummy-adversary probes, not arbitrary \
    (bZ, tA))."
