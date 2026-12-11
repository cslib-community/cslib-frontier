/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Encoding.PartialDecoder

/-!
# Tests for `CslibFrontier.Computability.Circuit.Encoding.PartialDecoder`

Concrete round-trip and malformed-word rejection witnesses for
`Cslib.Circuits.Circuit.partialDecoderCode`, `Cslib.Circuits.Boolean.partialDecoderOp`, and
`Cslib.Circuits.Boolean.partialDecoderCode`.
-/

namespace CslibFrontierTests.Computability.Circuit.Encoding.PartialDecoder

open Cslib.Circuits Turing.MultiTapeTM

-- `Circuit.partialDecoderCode` inverts `Circuit.encCode` on a concrete two-gate code and rejects
-- the empty word.
example :
    let code : List (Bool × List ℕ) × List ℕ :=
      ([(false, [0, 1]), (true, [2])], [2])
    let pdec : PartialDecoder (Circuit.encCode encBool) :=
      Circuit.partialDecoderCode (PartialDecoder.ofDecoder Decoder.bool)
    pdec.decode (Circuit.encCode encBool code) = some code ∧
      pdec.decode [] = none := by
  intro code pdec
  refine ⟨pdec.decode_enc code, ?_⟩
  rw [PartialDecoder.decode_eq_none_iff]
  rintro ⟨c, hc⟩
  have hlen := congrArg List.length hc
  rw [Circuit.encCode, length_encProd] at hlen
  simp only [List.length_nil] at hlen
  omega

-- `Boolean.partialDecoderOp` recovers De Morgan operations and rejects non-unary and out-of-range
-- words.
example :
    Boolean.partialDecoderOp.decode (Boolean.encOp .and) = some .and ∧
      Boolean.partialDecoderOp.decode (Boolean.encOp .or) = some .or ∧
      Boolean.partialDecoderOp.decode [false] = none ∧
      Boolean.partialDecoderOp.decode (List.replicate 5 true) = none := by
  refine ⟨Boolean.partialDecoderOp.decode_enc .and, Boolean.partialDecoderOp.decode_enc .or, ?_, ?_⟩
  · rw [PartialDecoder.decode_eq_none_iff]
    rintro ⟨op, hop⟩
    have hmem : false ∈ Boolean.encOp op := hop ▸ List.Mem.head _
    simp only [Boolean.encOp, Function.Embedding.coeFn_mk, encUnary_apply,
      List.mem_replicate] at hmem
    exact Bool.false_ne_true hmem.2
  · rw [PartialDecoder.decode_eq_none_iff]
    rintro ⟨op, hop⟩
    have hlen := congrArg List.length hop
    simp only [Boolean.encOp, Function.Embedding.coeFn_mk, encUnary_apply,
      List.length_replicate] at hlen
    cases op with
    | const b => cases b <;> (simp only [Boolean.Op.toNat] at hlen; omega)
    | _ => simp only [Boolean.Op.toNat] at hlen; omega

-- `Boolean.partialDecoderCode` inverts `Boolean.encCode` on a concrete De Morgan circuit code and
-- rejects the empty word.
example :
    let sampleCode : List (Boolean.Op × List ℕ) × List ℕ :=
      ([(.and, [0, 1]), (.not, [2])], [3])
    Boolean.partialDecoderCode.decode (Boolean.encCode sampleCode) = some sampleCode ∧
      Boolean.partialDecoderCode.decode [] = none := by
  intro sampleCode
  refine ⟨Boolean.partialDecoderCode.decode_enc sampleCode, ?_⟩
  rw [PartialDecoder.decode_eq_none_iff]
  rintro ⟨c, hc⟩
  have hlen := congrArg List.length hc
  rw [Boolean.encCode, Circuit.encCode, length_encProd] at hlen
  simp only [List.length_nil] at hlen
  omega

end CslibFrontierTests.Computability.Circuit.Encoding.PartialDecoder
