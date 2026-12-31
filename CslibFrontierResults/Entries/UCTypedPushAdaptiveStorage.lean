/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Storage

/-!
# Collected results: write-once storage and coin-exposure separation in `UC.TypedPush.Adaptive`
-/

open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-typedpush-adaptive-storage-budgets" where
  title := "Write-once storage preservation and budgets in UC.TypedPush.Adaptive"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_adaptiveTypedPushSystem_withWriteOnce_project,
    eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing,
    eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing_eq,
    eval_run_adaptiveTypedPushSystem_withWriteOnce_noCorrupt
  ]
  corollaries := [
    support_runFrom_adaptiveProtoComp_withWriteOnce_tapePrefix,
    isBounded_withWriteOnce,
    isQueryBounded_run_adaptiveTypedPushSystem_withWriteOnce,
    eval_run_adaptiveTypedPushSystem_withWriteOnce_none_eq_zero,
    eval_exec_adaptiveTypedPushSystem_withWriteOnce_project,
    eval_exec_adaptiveTypedPushSystem_withWriteOnce_erasing,
    eval_exec_adaptiveTypedPushSystem_withWriteOnce_erasing_eq,
    eval_exec_adaptiveTypedPushSystem_withWriteOnce_noCorrupt
  ]
  review := .recorded
  scope := "Library-original independent formulation (wrapper-only) in the fixed-n-party, \
    snapshot adaptive-corruption, single-token typed-push pull-bridge model \
    (adaptiveTypedPushSystem). Per-party write-once tapes are supplied by \
    UC.AdaptiveProtocol.withWriteOnce rather than enforced on unwrapped protocols; shared init \
    draws are not attributed to per-party tapes, and under .nonErasing the outer adaptiveRouter \
    still appends global snapshot history. Tape monotonicity covers arbitrary native push \
    adversaries and environments; the remaining adaptiveTypedPushSystem theorems apply to \
    embedded pull-model wrappers (not Canetti's PPT ITM UC model)."

register_result "uc-typedpush-adaptive-storage" where
  title := "Erasing OTP emulation and non-erasing coin-exposure separation in UC.TypedPush.Adaptive"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    otpReal_withWriteOnce_erasing_pushEmulatesWithin,
    eval_run_adaptiveTypedPushSystem_otpSep_real,
    succProbability_adaptiveTypedPushSystem_otpSep_ideal_le_half,
    advantage_adaptiveTypedPushSystem_otpSep_ge_half
  ]
  corollaries := [
    eval_run_adaptiveTypedPushSystem_otpReal_eq_otpIdeal,
    eval_exec_adaptiveTypedPushSystem_otpReal_eq_otpIdeal,
    eval_run_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq,
    eval_exec_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq,
    advantage_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq_zero,
    eval_run_adaptiveTypedPushSystem_otpSep_real_none_eq_ite,
    succProbability_adaptiveTypedPushSystem_otpSep_real_eq_one,
    succProbability_adaptiveTypedPushSystem_otpSep_real_lt_eq_zero
  ]
  review := .recorded
  scope := "Library-original independent formulation (wrapper-only) in the fixed-n-party, \
    snapshot adaptive-corruption, single-token typed-push pull-bridge model \
    (adaptiveTypedPushSystem). The .erasing 0-error result yields native PushEmulatesWithin for \
    otpReal.withWriteOnce .erasing; the remaining adaptiveTypedPushSystem theorems apply to \
    embedded pull-model wrappers (not Canetti's PPT ITM UC model). The .nonErasing >= 1/2 \
    separation holds against all simulators (no query or polynomial bound) and all ideal \
    scheduler fuels, with an exact 11-step real fuel threshold on otpSepEnv."
