/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.DynStringOT.TypedPush

/-!
# Collected results: embedded `UC.TypedPush` lift of dynamic multi-session string OT
-/

section
open Cslib.Crypto.Protocols.UC

register_result "uc-typedpush-otc-dyn-string-ot-budgets" where
  title := "Tight call and completion budgets for dynamic multi-session string OT from bit OT in \
    embedded UC.TypedPush (statistical call-bounded model)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isBounded_dynMultiSession_of_pure,
    isBounded_stringOTProtocol_two,
    isBounded_dynStringOTProtocol,
    isExtQueryBounded_stringOTSim,
    isBounded_dynStringOTHybSim,
    isExtQueryBounded_dynStringOTHybSim,
    isExtQueryBounded_compSim_dynStringOTHybSim,
    isQueryBounded_absorbDynHybrid_dynMultiSession,
    isQueryBounded_run_dynStringOT_typedPush,
    eval_run_dynStringOT_typedPush_none_eq_zero
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := []; zero hardness \
    assumptions). Companion budget module for uc-typedpush-otc-dyn-string-ot \
    (OTCompleteness/AuthGMWFromHComAnd/DynStringOT/Budgets.lean): tight uniform total-call budgets \
    0 for dynMultiSessionHybrid composed with any 0-bounded pure ideal functionality, 2 for both \
    stringOTProtocol len and dynStringOTProtocol SID len (since uniformBits_isQueryBounded counts \
    each uniform bitstring sample as 1 call and fot Bool makes 0 calls), 8 total calls and 4 \
    external queries per activation for dynStringOTHybSim SID len (4 external queries for \
    stringOTSim len), zero-overhead total-call preservation under absorbDynHybrid with \
    dynMultiSessionHybrid, reachable-run sampling budgets for arbitrary fuel, and zero timeout \
    probability at ucPullBridgeFuel bZ tA (real) and ucPullBridgeFuel bZ (tA * 4) (hybrid ideal). \
    Model boundary: statistical call-bounded embedded ucTypedPushSystem only (no WordPort, IsPPT, \
    Computational.Profile.execCut, Computational.EmulatesOn, native PushComponent, or Canetti2020 \
    ITM UC equivalence is claimed)."

register_result "uc-typedpush-otc-dyn-string-ot" where
  title := "Embedded UC.TypedPush pull-bridge lift of dynamic multi-session string OT from bit OT: \
    concrete and asymptotic hybrid-hop and multi-session transfers, honest completeness, and \
    sharp fuel thresholds (statistical call-bounded model)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_dynStringOT_hyb_typedPush_of_not_corruptReceiver,
    advantage_dynStringOT_hyb_typedPush_le,
    closeTo_run_dynStringOT_hyb_typedPush_le,
    dynStringOT_hyb_typedPush_indistinguishableWithin,
    dynStringOT_hyb_typedPush_close,
    realizesWithin_dynStringOT_of_fot,
    dynMultiSession_typedPush_of_emulatesWithin,
    dynMultiSession_typedPush_of_emulates,
    dynStringOT_typedPush_of_emulatesWithin,
    dynStringOT_typedPush_of_emulates,
    eval_exec_dynStringOTHonestEnv,
    eval_run_dynStringOT_typedPush_honest_complete,
    dynStringOT_typedPush_honest_threshold,
    dynStringOT_typedPush_probe_sharpness
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := []; zero hardness \
    assumptions; Canetti2020, CanettiRabin2003, BrassardCrepeauRobert1987, and Crepeau1988 are \
    background context only). Lifts dynMultiSessionHybrid and dynStringOTProtocol SID len \
    (OTCompleteness/AuthGMWFromHComAnd/DynStringOT.lean) into the statically typed three-role \
    pull-to-push embedding ucTypedPushSystem (ucProtoComp, ucAdvComp, ucEnvComp), re-exporting \
    budgets from DynStringOT/Budgets.lean (uc-typedpush-otc-dyn-string-ot-budgets). Establishes: \
    (1) concrete and asymptotic hybrid-hop transfers against dynFixedLenOTHybrid SID len with \
    explicit simulator compSim (dynStringOTHybSim SID len): exact PMF (Option Bool) equality for \
    0 ∈ C ∨ 1 ∉ C (covering empty, {0}, and {0, 1}), concrete sampled Game.advantage and \
    pointwise CloseTo (total variation distance on PMF (Option Bool), including none) bounded by \
    (qAbs + 1) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) across all C (including C = {1}), concrete \
    Game.IndistinguishableWithin on ucTypedPushGame, and unconditional Computational.Close (no \
    IsPPT or hardness premise) at shared fuel >= ucPullBridgeFuel (pZ.eval κ) (pA.eval κ * 4); \
    (2) concrete RealizesWithin for dynStringOTProtocol SID len realizing \
    (fotFixedLen len).multiSession SID (chaining EmulatesDummyWithin.composeDyn on \
    realizesWithin_stringOT with realizesWithin_dynMultiSession_of_pure) and end-to-end \
    ucTypedPushSystem lifts of realizesWithin_dynMultiSession_of_pure, \
    realizes_dynMultiSession_of_pure, realizesWithin_dynStringOT_of_fot, and \
    realizes_dynStringOT_of_fot via TypedPush.typedPush_of_emulatesWithin and \
    TypedPush.typedPush_of_emulates (existential polynomial-call-bounded simulators because \
    dynMultiSessionSim is private in DynStringOT.lean); and (3) honest-run completeness on \
    dynStringOTHonestEnv (bZ = stringOTCount len κ + 5) with exact threshold \
    4 * N + 14 < 4 * N + 15 <= ucPullBridgeFuel (N + 5) 1 = 4 * N + 21 (PMF.pure none and \
    advantage 1 for all fuel <= 4 * N + 14, PMF.pure (some true) and advantage 0 for all \
    fuel >= 4 * N + 15 against sufficiently fueled dynFixedLenOTHybrid with \
    dynStringOTHybSim SID len), plus single-step sharpness of ucPullBridgeFuel 1 1 = 5 on \
    pushProbeEnv. Model boundary: quantifies strictly over embedded pull-model wrappers in \
    ucTypedPushSystem (not arbitrary native PushComponent or EnvComponent machines, and no \
    equivalence to Canetti2020 ITM UC or Theorem 22 is claimed). DynStringOT.lean is purely \
    statistical and call-bounded (unbounded local computation, noncomputable stringOTSim), so no \
    WordPort, IsPPT, Computational.Profile.execCut, or Computational.EmulatesOn certificate is \
    claimed here (a separate word-state computational dynamic string-OT module lives in \
    CslibFrontier/Crypto/Protocols/UC/Constructions/StringOT/DynWordRealize.lean and is not \
    lifted here). Inherits fixed two parties, depth-1 dynamic SIDs, static corruption shared \
    across sessions, and stringOTHybrid's inline authenticated 0 -> 1 ciphertext channel."

end
