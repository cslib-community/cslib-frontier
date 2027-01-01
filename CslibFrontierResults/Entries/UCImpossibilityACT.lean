/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousCreditToken.Ideal
import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousCreditToken.Real
import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousCreditToken
import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousCreditToken.TypedPush

/-!
# Collected results: plain-network UC impossibility for anonymous credit tokens (`fact`)
-/

open Cslib.Crypto.Protocols.UC.ACT in
register_result "uc-impossibility-act-ideal-unlinkability" where
  title := "Ideal-world spend unlinkability of the spend-linking environments against fact"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_fact_spendProbeEnv_swap
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving that against the \
    ideal anonymous credit token functionality fact at C = empty and every simulator, the two \
    spend-linking environments (client c1 spends vs client c2 spends after a common issuance \
    prefix that submits no spendReq and only issueReq ctx a with d <= a) have identical output \
    laws; the proof tracks an issuance-prefix invariant and reduces to the existing 0-error \
    single-spend unlinkability theorem fact_spendLR_indistinguishableWithin."

open Cslib.Crypto.Protocols.UC.ACT in
register_result "uc-impossibility-act-silence" where
  title := "Real-world traffic-analysis law, silence bound, and honest-relay witness for \
    sender-tagged plain-network ACT protocols"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_real_spendProbeEnv_right,
    deliverProb_sum_le_one_add_emitProb,
    relayPre_issueOnly,
    relayPost_avoids,
    deliverProb_relayACT,
    emitProb_relayACT
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) for PlainACTProtocol: \
    parties run local transitions on fact's party interface over private, authenticated, \
    adversarially scheduled point-to-point channels whose (src, dst) routing headers are \
    visible to the network adversary (joint initialization allowed, no anonymous-ingress \
    hybrid). Proves that the swapped-spender environment outputs false with probability 1, the \
    silence bound sum_j deliverProb (d j) <= 1 + sum_j emitProb (d j) for pairwise distinct \
    debits and follow-up schedules never activating the spending client, and exact values \
    deliverProb = emitProb = 1 for the honest-relay witness relayACT."

open Cslib.Crypto.Protocols.UC.ACT in
register_result "uc-impossibility-act" where
  title := "Plain-network UC impossibility and completeness-vs-unlinkability trade-off for \
    anonymous credit tokens (fact)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    emitProb_le_advantage_add,
    deliverProb_sum_le_one_add_advantage,
    deliverProb_sum_le_of_indistinguishableWithin,
    not_indistinguishableWithin_fact_of_lt,
    isCostBounded_spendProbeEnv,
    not_realizes_fact
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020, VOLEACT2026) in the library's static-corruption (C = empty), call-bounded, \
    statistical pull-port UC model. Against every simulator for fact, the emission probability \
    of a client's spend activation is at most the sum of the two spend-linking advantages, \
    giving sum_j deliverProb (d j) <= 1 + sum_j (adv_j + adv_j'); this refutes \
    Game.IndistinguishableWithin on ucGame whenever 1 + 2 |J| eps < sum_j deliverProb and \
    UC.Realizes whenever the summed completeness sum_j deliverProb (d j) is eventually at least \
    1 + c (c > 0). Model boundary: \
    sender-tagged networks without an anonymous channel, mix, or cover traffic from idle \
    clients; completeness is measured for follow-up schedules never re-activating the spending \
    client. Includes closed witnesses on relayACT (two-session transition example, total \
    advantage at least 1, refutation at error 1/5)."

open Cslib.Crypto.Protocols.UC.ACT in
register_result "uc-impossibility-act-typedpush" where
  title := "Statically typed pull-bridge (UC.TypedPush) lift of the plain-network UC \
    impossibility for anonymous credit tokens"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    emitProb_le_typedPush_advantage_add,
    deliverProb_sum_le_one_add_typedPush_advantage,
    not_typedPush_indistinguishableWithin_fact_of_lt,
    not_typedPush_realizes_fact
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) lifting the spend-linking \
    lower bound, the trade-off, and the impossibility into ucTypedPushSystem / ucTypedPushGame \
    for arbitrary simulators (no Machine.IsExtQueryBounded assumption) and arbitrary ideal fuels \
    fuelI, requiring only the real c1-spend fuel ucPullBridgeFuel (bPre + 5) 1; the real \
    swapped-spender run is PMF.pure false at every fuel and the ideal swap equality holds \
    unconditionally at every fuel. The asymptotic statement uses the per-(C, Z) quantifier order \
    with arbitrary per-(C, Z) simulator fuel thresholds fuel0 (for all C Z with Z.PolyBounded pZ \
    there exist negligible nu and fuel0). Covers only embedded pull components, not native \
    PushComponent participants or computational ITM UC. Includes closed relayACT witnesses at \
    real fuel 21 and arbitrary ideal fuel fuelI."
