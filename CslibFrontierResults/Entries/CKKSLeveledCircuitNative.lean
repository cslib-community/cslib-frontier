/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.CKKS.LeveledCircuitNative

/-!
# Collected results: Native polytime leveled CKKS circuit evaluator
-/

section
open Cslib.Crypto.RLWE.CKKS

register_result "ckks-leveled-circuit-native-equiv" where
  title := "Native leveled CKKS circuit evaluator (semantic and approximate-decoding bounds)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    ckksEvalGateResidues_add_eq,
    ckksEvalGateResidues_mulRescale_eq,
    ckksEvalGateResidues_rotate_eq,
    ckksEvalCircuitResidues_compile_eq,
    ckksEvalCircuitDecryptResidues_compile_eq,
    decode_ckksEvalCircuitDecryptResidues_compile_eq_decrypt,
    decode_ckksEvalCircuitDecryptResidues_compile_error_le,
    decode_ckksEncryptEvalDecryptCircuitResidues_compile_error_le
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Covers \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/LeveledCircuitNative.lean. Provides a total \
    native residue-list DAG evaluator (tags 0 = add, 1 = mulRescale, 2 = rotate via τ_5, while \
    tag ≥ 3, d = 0, qLvl ≤ 1, or qHi ≤ 1 on tag 1 fall back to \
    (List.replicate d 0, List.replicate d 0)), named key bundle CKKSCircuitKeysResidues, named \
    circuit record CKKSCircuitResidues, canonical post-order compiler ckksCompileCircuit with \
    input wire map inWire : ℕ → ℕ → ℕ, and per-gate DAG exactness theorems \
    ckksEvalGateResidues_add_eq (P.q ℓ ≠ 1 → ℓ ≤ top), ckksEvalGateResidues_mulRescale_eq \
    (P.q ℓ ≠ 1 → P.q (ℓ + 1) ≠ 1 → ℓ < top), and ckksEvalGateResidues_rotate_eq \
    (P.q ℓ ≠ 1 → ℓ ≤ top), collapsing cleanly at P.q ℓ = 1 (and P.q (ℓ + 1) = 1 for \
    mulRescale). ckksEvalCircuitResidues_compile_eq guards AllLevelsLe, AllInputsLt, and \
    wire-table agreement on P.q ℓ ≠ 1 → (plus matching P.q = 1 on an in-range .input leaf when \
    P.q ℓ = 1), while \
    ckksEvalCircuitDecryptResidues_compile_eq guards all three on P.q ℓ ≠ 1 → (returning \
    List.replicate (2 ^ m) 0 whenever keys.qs.getD outLvl 0 ≤ 1) and reduces s_int modulo \
    keys.qs.getD ℓ 0. decode_ckksEvalCircuitDecryptResidues_compile_eq_decrypt generalizes over \
    Δ : ℝ and guards level, input, and wire hypotheses on 1 ≤ m → Δ ≠ 0 → P.q ℓ ≠ 1 →. \
    decode_ckksEvalCircuitDecryptResidues_compile_error_le and \
    decode_ckksEncryptEvalDecryptCircuitResidues_compile_error_le chain through \
    CKKS.approx_eval_error_le for hm : 1 ≤ m under P.ValidKeys, fresh input/error bounds, \
    c.AllLevelsLe top, c.AllInputsLt inWire n, wire agreement, and wrap-around bound hnowrap \
    (with heterogeneous-level fresh encryption in the latter zipping \
    (((inLvls, masks), msgs), errs) pairwise, truncating to the shortest list, emitting \
    (List.replicate d 0, List.replicate d 0) whenever keys.qs.getD lvl 0 ≤ 1, and imposing no \
    level bound on unread wires beyond top). \
    CKKS.decode and CKKS.encode operate over ℂ and are noncomputable. Does not claim sampling, \
    NTT optimization, or computational security."

register_result "ckks-leveled-circuit-native-polytime" where
  title := "Native leveled CKKS circuit evaluator (centered integer decryption PPT witnesses)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    computableInPolyTime_ckksEvalGateResidues,
    computableInPolyTime_ckksEvalTraceResidues,
    computableInPolyTime_ckksEvalCircuitResidues,
    computableInPolyTime_ckksEvalCircuitDecryptResidues,
    computableInPolyTime_ckksEncryptEvalDecryptCircuitResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Covers \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/LeveledCircuitNative.lean, providing \
    unconditional uniform ComputableInPolyTime multi-tape Turing machine witnesses for all five \
    native leveled CKKS DAG/circuit evaluation and centered integer decryption operations \
    (semantic equivalences and approximate-decoding bridges registered in \
    ckks-leveled-circuit-native-equiv). On all five certificates, only ring degree d uses unary \
    encUnary, while key bundles (b, qs, ksLens, rlks, rotks), circuit records (gates, outWire), \
    gate operands (tag, lhs, rhs), level indices (level, outLvl, inLvls), signed secret key s_key, \
    masks, messages, and errors use binary encodings. Covers word-level evaluation and centered \
    integer decryption only (CKKS.decode and CKKS.encode over ℂ are noncomputable and outside the \
    computable word layer). Does not claim sampling, NTT optimization, or computational security."

end
