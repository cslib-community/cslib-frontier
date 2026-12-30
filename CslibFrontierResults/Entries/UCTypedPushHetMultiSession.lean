/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.TypedPush.HetMultiSession.Defs
import CslibFrontier.Crypto.Protocols.UC.TypedPush.HetMultiSession.PullBridge
import CslibFrontier.Crypto.Protocols.UC.TypedPush.HetMultiSession

/-!
# Collected results: push-semantics heterogeneous multi-session multiplexing for `UC.TypedPush`
-/

register_result "uc-typedpush-het-multisession" where
  title := "Fixed-arity TypedPush heterogeneous multi-session multiplexing and ExecCut bridges"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_pushHetMultiSession_eq_eager,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_parHetSession_eq_pushHetMultiSession,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_parHet_portRouter_le,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_parHet_portRouter_eq,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_parHet_demux_le,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_parHet_demux_eq,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_parHet_roundtrip_eq,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_pushHetMultiSession_congr,
    Cslib.Crypto.Protocols.UC.TypedPush.advantage_plugSystem_parHetSession_le_sum,
    Cslib.Crypto.Protocols.UC.TypedPush.advantage_plugSystem_parHetSession_le_sum_absorb,
    Cslib.Crypto.Protocols.UC.TypedPush.typedPush_parHetSession_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.typedPush_parHet_burstSim_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.advantage_plugSystem_parHet_portRouter_le,
    Cslib.Crypto.Protocols.UC.TypedPush.typedPush_parHet_portRouter_indistinguishableWithin_tail,
    Cslib.Crypto.Protocols.UC.TypedPush.typedPush_parHet_portRouter_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_execSystem_pushHetMultiSession_ucProtoComp,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_pushHetMultiSession_ucHetEnvComp,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_parHetSession_eq_composeHetFamily_dummy
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.TypedPush.isBounded_pushHetMultiSession,
    Cslib.Crypto.Protocols.UC.TypedPush.isBounded_pushHetMultiSessionEager,
    Cslib.Crypto.Protocols.UC.TypedPush.support_pushHetMultiSession_handle_isolation,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_hetSlotSubCtx,
    Cslib.Crypto.Protocols.UC.TypedPush.isBounded_hetSlotHopEnv,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_hetMulti_zero,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_hetJoint_zero,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_pushHetMux_fuel_sharp,
    Cslib.Crypto.Protocols.UC.TypedPush.isExtQueryBounded_hetMultiHybridSim,
    Cslib.Crypto.Protocols.UC.TypedPush.isExtQueryBounded_singleSlotSim,
    Cslib.Crypto.Protocols.UC.TypedPush.ucTypedPushGame_composeHetFamily_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.composeHetFamily_execCut_typedPush_runtime,
    Cslib.Crypto.Protocols.UC.TypedPush.composeHetFamily_execCut_typedPush_close,
    Cslib.Crypto.Protocols.UC.TypedPush.composeHetFamily_cost_typedPush_close,
    Cslib.Crypto.Protocols.UC.TypedPush.isPPT_exec_ucTypedPushSystem_composeHetFamily,
    Cslib.Crypto.Protocols.UC.TypedPush.composeHetFamily_singleSlot_execCut_typedPush_close,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_handle_pushHetMultiSession_ucProtoComp_refused,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_ucTypedPushSystem_hetSlot0Echo_fuel_sharp,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_plugSystem_parHet_portRouter_eq,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_plugSystem_parHet_demux_eq
  ]
  review := .recorded
  scope := "Independent library-original fixed-arity (Fin m, including m = 0) heterogeneous \
    multi-session multiplexing, composition, and pull-to-push bridge theorems in UC.TypedPush \
    (motivated by Canetti 2020 Sections 3.1.2 and 6.1-6.3 and Brzuska et al. 2018; no equivalence \
    to Canetti's PPT ITM UC model or Theorem 22 is claimed). Native push theorems hold in the \
    statistical, unbounded-local-computation, call-bounded, finite-fuel, single-token push runtime \
    (depth-1, no dynamic spawning, import tokens, adaptive corruptions, or automatic adversary \
    session notifications): lazy pushHetMultiSession matches pushHetMultiSessionEager and m-node \
    parHetSessionSubSystem at every fuel, multiplexes/demultiplexes across arbitrary port \
    bijections via portRouterContext at sufficient (not minimal) factor-3 fuel (factor-5 one-sided \
    round-trip), supports factor-1 multiplexed replacement at fuel n * (3 * k_out), unconditional \
    exact-fuel Fin m hybrid telescoping into hetSlotCtx, and absorbed subSystemGame Fin m hybrid \
    composition via hetSlotHopEnv under per-slot OuterExitsWithin (budget \
    max (card Out + m) k_out * t, bounding only F2 i for i < j0 and F1 i for j0 < i). Pull-to-push \
    bridges match UC.hetSessionRouter against arbitrary native push A and Z at every fuel \
    (including corruptRouter-refused queries) and lift UC.composeHetFamily and \
    UC.PPT.HetMultiSessionExecCut (fixed n, static corruptions, uniform strict-PPT word-port \
    model, uniform strict-PPT aux samplers, embedded pull wrappers only, explicit external-query \
    and fuel bounds, tight max 1 (sup tS) simulator query bound with no m factor in fuel; \
    Profile.execCut keeps AdversaryRequestCostBounded and global IsReplyBounded, dropped in the \
    HasPolyRequestCost lift). Includes m = 0 collapse (no EntersNode premise), refused-query \
    lazy-touch vs. eager laws, exact 2*q+1 vs. 4*q+1 pushHetMux thresholds, and exact \
    ucPullBridgeFuel (k+1) 1 sharpness on UC.hetSlot0EchoEnv (not enforcing ProtocolCap)."
