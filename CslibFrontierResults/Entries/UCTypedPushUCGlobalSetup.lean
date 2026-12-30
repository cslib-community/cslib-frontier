/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.TypedPush.GlobalSetupBridge
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.TypedPush.GlobalRO
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.TypedPush.ObservableRO
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.TypedPush.ProgrammableRO

/-!
# Collected results: embedded typed-push (`UC.TypedPush`) lift of `UCGlobalSetup`
-/

open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-typedpush-uc-global-setup-bridge" where
  title := "Embedded typed-push global-setup composition-budget and k-query probe-timeout helpers"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [extQueryBounded_globalPortCompose, typedPush_compose_auth_zero,
    eval_run_gAdvPartyProbe_none, probe_fuel_sharpness_of_minExtQueries]
  review := .recorded
  scope := "Original formulation (no hardness assumption) in wrapper-only ucGTypedPushSystem (no \
    arbitrary native push components; no ITM UC/GUC equivalence). Covers GlobalPort.compose \
    external-query preservation, zero-error authenticated composition transfer, and inductive \
    2 * k + 4 probe-timeout sharpness; adversary-free equivalences live in TypedPush.PartyOnly and \
    TypedPush.GlobalSetup."

register_result "uc-typedpush-uc-global-setup-global-ro" where
  title := "Embedded typed-push (UC.TypedPush) lift of GlobalRO and plain-UC localRO executions"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [gROReaderProto_isExtQueryBounded_iff, flipROProto_isExtQueryBounded_iff,
    localROProto_typedPush_indistinguishableWithin, localROProto_typedPush_execCut_pptBudget,
    localROProto_typedPush_execCut_runtime, localROProto_typedPush_execCut,
    isPPT_real_exec_localROProto_typedPush_execCut, isPPT_ideal_exec_indepROFunc_typedPush_execCut,
    advantage_localRO_uncachedRO_typedPush_eq, not_close_execCut_localRO_uncachedRO_typedPush,
    gRO_typedPush_reader_indepRO_within_one_eq_zero, gRO_typedPush_reader_indepRO_advantage_eq,
    not_gRO_typedPush_indistinguishableWithin_reader_indepRO,
    gRO_typedPush_reader_flipRO_within_one_eq_zero, gRO_typedPush_reader_flipRO_advantage_eq_one,
    not_gRO_typedPush_indistinguishableWithin_reader_flipRO, localRO_typedPush_fuel_sharpness,
    not_localRO_typedPush_indistinguishableWithin_of_fuel_lt, gRO_typedPush_probe_fuel_sharpness,
    gRO_typedPush_mismatch_fuel_sharpness]
  review := .recorded
  scope := "Original wrapper-only embedded typed-push lift of UCGlobalSetup GlobalRO and ExecCut \
    (no hardness assumption; no native push components; no ITM UC/GUC equivalence). Covers \
    Profile.execCut, strict-PPT laws, 1-vs-2 separations, and exact fuel sharpness."

register_result "uc-typedpush-uc-global-setup-observable-ro" where
  title := "Embedded typed-push (UC.TypedPush) lift of ObservableRO constructions and separations"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [obsROReaderProto_isExtQueryBounded_iff, obsROCheckObserveProto_isExtQueryBounded_iff,
    obsROTranscriptProto_typedPush_indistinguishableWithin,
    obsROTranscriptProto_typedPush_execCut_runtime, obsROTranscriptProto_typedPush_execCut,
    isPPT_exec_obsROTranscriptProto_typedPush, isPPT_exec_obsROTranscriptFunc_typedPush,
    localObsROLogProto_typedPush_advantage_eq_one, advantage_obsROReplay_typedPush_ge,
    not_obsROReplay_typedPush_indistinguishableWithin, obsRO_typedPush_hashOnly_eq_progResource,
    obsRO_typedPush_policy_eq_of_auth, obsROCheckObserve_typedPush_eq_reader,
    obsROCheckObserve_typedPush_compose, obsRO_typedPush_checkObserve_unauth_advantage_eq_one,
    obsRO_typedPush_crossSession_selfLog_within_one_eq_zero,
    obsRO_typedPush_selfLog_false_advantage_eq_one,
    obsRO_typedPush_selfLog_nonFunc_oneQuery_advantage_eq_one, localObsRO_typedPush_fuel_sharpness,
    obsROCheckObserve_typedPush_probe_fuel_sharpness]
  review := .recorded
  scope := "Original wrapper-only embedded typed-push lift of UCGlobalSetup ObservableRO (no \
    hardness assumption; no native push components; no ITM UC/GUC equivalence). Replay refutation \
    holds for every embedded simulator S (no query bound) and every ideal fuel (real fuel >= 7); \
    adversary-free separations need no bound on A/S."

register_result "uc-typedpush-uc-global-setup-programmable-ro" where
  title := "Embedded typed-push (UC.TypedPush) lift of ProgrammableRO constructions and separations"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [progROReinstallProto_isExtQueryBounded_iff,
    localProgROProto_typedPush_indistinguishableWithin, localProgRO_typedPush_execCut_runtime,
    localProgRO_typedPush_execCut, isPPT_real_exec_localProgRO_typedPush_execCut,
    isPPT_ideal_exec_indepTypedRO_typedPush_execCut,
    localProgRO_typedPush_drift_indistinguishableWithin, localProgRO_typedPush_drift_advantage_eq,
    progROReinstall_typedPush_eq_reader, progROReinstall_typedPush_compose,
    isPPT_globalExec_progROReinstall_typedPush_of_fixedFinite,
    progRO_typedPush_auth_indep_within_one_eq_zero,
    progRO_typedPush_auth_freshProg_within_one_eq_zero,
    progRO_typedPush_auth_derangeProg_within_one_eq_zero,
    progRO_typedPush_reader_indepTypedRO_advantage_eq,
    progRO_typedPush_reader_freshProg_advantage_eq,
    progRO_typedPush_reader_derangeProg_advantage_eq,
    progROReinstall_typedPush_probe_fuel_sharpness, localProgRO_typedPush_fuel_sharpness]
  review := .recorded
  scope := "Original wrapper-only embedded typed-push lift of UCGlobalSetup ProgrammableRO (no \
    hardness assumption; no native push components; no ITM UC/GUC equivalence). Fixed finite X \
    applies to isPPT_globalExec_progROReinstall_typedPush_of_fixedFinite."
