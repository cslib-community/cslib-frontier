/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.MPC.ABY

/-!
# Collected results: ABY two-party share conversions (`A ↔ B ↔ Y`)
-/

register_result "aby-2pc-ot-conversions" where
  title := "ABY two-party Y2B, B2Y, B2A, and Y2A = B2A ∘ Y2B share conversions with output \
    correctness and exact hybrid-model semi-honest privacy (unrestricted simulators)"
  topic := "cryptography"
  sources := [
    { paper := DemmlerSchneiderZohner2015,
      theorem := "Sharing definitions and non-garbled-circuit conversions Y2B, B2Y, B2A, and \
        Y2A = B2A ∘ Y2B",
      locator := "NDSS 2015 PDF (DSZ15.pdf), Section III (pp. 5–6) and Sections IV-A, IV-B, \
        IV-E, IV-F (pp. 7–8)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.MPC.ABY.y2b_correct,
    Cslib.Crypto.Protocols.MPC.ABY.y2bProtocol_correct,
    Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_y2b,
    Cslib.Crypto.Protocols.MPC.ABY.b2yProtocol_correct,
    Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_b2y,
    Cslib.Crypto.Protocols.MPC.ABY.b2aProtocol_correct,
    Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_b2a,
    Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2AProtocol_correct,
    Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_y2aViaB2A
  ]
  corollaries := [
    Cslib.Crypto.Protocols.MPC.ABY.y2b_decodeWord_eq,
    Cslib.Crypto.Protocols.MPC.ABY.y2b_share_uniform,
    Cslib.Crypto.Protocols.MPC.ABY.b2y_correct,
    Cslib.Crypto.Protocols.MPC.ABY.b2a_correct,
    Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2A_correct
  ]
  scope := "Formalizes two-party ABY Arithmetic (AShare over ZMod (2 ^ k)), Boolean (BShare over \
    BitString k), and point-and-permute Yao (YShare with independent per-wire keys and colour \
    bits) sharings together with zero-communication Y2B (bridged to PointPermute.decodeWord), \
    OT-based B2Y, OT-based B2A (for every k : Nat), and ABY's preferred interactive \
    Y2A = B2A ∘ Y2B protocol via Protocol.mapInput. Each protocol proves output correctness and \
    exact joint view-and-output PerfectSemiHonestPrivate against every static coalition \
    I : Finset (Fin 2) in noOracleWorld (Y2B) or ideal batchOTWorld (B2Y, B2A, Y2A = B2A ∘ Y2B) \
    with unrestricted ProbComp simulators (no simulator efficiency certificates). Simplifications \
    relative to Demmler–Schneider–Zohner (NDSS 2015, DSZ15.pdf, SHA-256 \
    59962676cbd6f50a4fb5b5b9cd6325e25a21abf3900e585c2cb433bbefb71455): (1) OT-based protocols use \
    ideal batchOTWorld without OT extension or C-OT bit truncation (§IV-E); (2) Yao shares use \
    independent per-wire keys (as allowed by §III-C1, p. 6, matching Cslib.Crypto.Garbling) \
    rather than free-XOR correlated keys; (3) in §IV-E (p. 7), b2aBitOffer implements s_{i,c} = \
    (b_0[i] ⊕ c)·2^i - r_i matching the receiver formula, correcting the swapped prose definitions \
    of s_{i,0} and s_{i,1}. Garbled-circuit A2Y, A2B, and circuit-based Y2A (§§IV-C, IV-D, IV-F) \
    over CslibFrontier.Crypto.Protocols.MPC.Yao are registered separately in \
    aby-2pc-garbled-conversions."

register_result "aby-2pc-garbled-conversions" where
  title := "ABY two-party garbled-circuit A2Y, A2B, and Y2A share conversions over MPC.Yao with \
    correctness, perfect garbler privacy, and concrete PRF-bounded evaluator privacy"
  topic := "cryptography"
  sources := [
    { paper := DemmlerSchneiderZohner2015,
      theorem := "Garbled-circuit share conversions A2Y, A2B = Y2B ∘ A2Y, and circuit-based Y2A",
      locator := "NDSS 2015 PDF (DSZ15.pdf), Sections IV-C, IV-D, and IV-F (pp. 7–8)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.MPC.ABY.a2yProtocol_correct,
    Cslib.Crypto.Protocols.MPC.ABY.semiHonestAdvantage_a2y_garbler,
    Cslib.Crypto.Protocols.MPC.ABY.semiHonestAdvantage_a2y_evaluator_le,
    Cslib.Crypto.Protocols.MPC.ABY.a2bProtocol_correct,
    Cslib.Crypto.Protocols.MPC.ABY.semiHonestAdvantage_a2b_garbler,
    Cslib.Crypto.Protocols.MPC.ABY.semiHonestAdvantage_a2b_evaluator_le,
    Cslib.Crypto.Protocols.MPC.ABY.y2aGarbledProtocol_correct,
    Cslib.Crypto.Protocols.MPC.ABY.semiHonestAdvantage_y2aGarbled_garbler,
    Cslib.Crypto.Protocols.MPC.ABY.semiHonestAdvantage_y2aGarbled_evaluator_le
  ]
  corollaries := [
    Cslib.Crypto.Protocols.MPC.ABY.eval_rippleAddCircuit,
    Cslib.Crypto.Protocols.MPC.ABY.equivZModPow2_eval_rippleAddCircuit,
    Cslib.Crypto.Protocols.MPC.ABY.andGateCount_rippleAddCircuit,
    Cslib.Crypto.Protocols.MPC.ABY.eval_y2aAdderCircuit,
    Cslib.Crypto.Protocols.MPC.ABY.andGateCount_y2aAdderCircuit,
    Cslib.Crypto.Protocols.MPC.ABY.isQueryBounded_y2aGarbledReduction,
    Cslib.Crypto.Protocols.MPC.ABY.idealJoint_a2y_garbler,
    Cslib.Crypto.Protocols.MPC.ABY.idealJoint_a2b_garbler,
    Cslib.Crypto.Protocols.MPC.ABY.idealJoint_y2aGarbled_garbler
  ]
  scope := "Formalizes explicit k-bit Kolesnikov–Schneider ripple-carry adder circuits \
    (rippleAddCircuit k with 5*k + 1 gates and k AND gates; y2aAdderCircuit k with 6*k + 1 gates \
    and k AND gates) and instantiates ABY's garbled-circuit A2Y (§IV-C), A2B = Y2B ∘ A2Y (§IV-D), \
    and Y2A (§IV-F) protocols in ideal batchOTWorld k (K × Bool) over MPC.Yao.ShareOutput and \
    MPC.Yao, proving output correctness, exact zero-advantage garbler privacy against {0}, and \
    concrete fixed-k PRF-bounded semi-honest evaluator privacy against {1} (including explicit \
    per-slot query bounds). Simplifications relative to Demmler–Schneider–Zohner (NDSS 2015, \
    DSZ15.pdf, SHA-256 59962676cbd6f50a4fb5b5b9cd6325e25a21abf3900e585c2cb433bbefb71455): \
    (1) single-instance fixed-k protocols in ideal batchOTWorld without asymptotic security \
    parameter, OT extension, or PPT simulator certification; (2) independent per-wire keys with \
    point-and-permute colour bits (matching Cslib.Crypto.Garbling and §III-C1) rather than \
    Free-XOR correlated offsets; (3) k uniform 5-gate adder stages from an initial false carry \
    (k AND gates for all k : Nat, rather than k - 1 via an LSB half-adder); (4) y2aGarbledProtocol \
    computes sign-flipped (-r, x + r) over y2aAdderCircuit k and transfers P₁'s k colour bits via \
    batchOTWorld inside MPC.Yao rather than reusing existing YShare wire keys with 0 OTs on a \
    subtraction circuit (r, x - r)."
