/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.ReedSolomonEncodedVerifier

/-!
# Collected results: the Ben-Sasson–Sudan additive Reed–Solomon verifier
-/

register_result "ben-sasson-sudan-additive-reed-solomon-verifier" where
  title := "Ben-Sasson–Sudan: the additive Reed–Solomon verifier at the one-eighth degree cutoff"
  topic := "probabilistically checkable proofs"
  sources := [{ paper := BenSassonSudan2008,
    theorem := "Propositions 6.9 and 6.10, and Lemma 6.11", locator := "SICOMP, pp. 590–594" }]
  theorems := [Cslib.PCP.ReedSolomonModulusInput.exists_canonicalVerifier_bounds]
  scope := "Additive domains with an ordered binary basis of rank k over the canonical power-basis \
    representation of GF(2^w), for w ≥ 2. The explicit input supplies the canonical binary modulus \
    and the ordered basis. The degree parameter is determined by the domain. At k ≥ 3 the strict \
    cutoff |L|/8 is the printed inclusive bound 2^(k-3) - 1. At smaller ranks, the cutoff is zero \
    and the code contains only the zero word. The verifier of Definition 6.7 carries ordered child \
    bases and uses tagged bit-word queries. One query reads one field symbol, decoding w bits and \
    padding short replies with zeros. The program uses at most 64 queries and \
    k + 4 * clog₂(k - 5) private bits. A single intrinsically halting multitape oracle machine has \
    a clock polynomial in w on these inputs. The proof has at most 8 * 2^k * 13^clog₂(k - 5) \
    field-symbol slots, with each proof realized by a fixed word oracle. Codewords have perfect \
    completeness. For arbitrary fixed replies, the relative symbol distance to the code is at \
    most 880^clog₂(k - 5) times the rejection probability. The degree generalization in \
    Proposition 6.14 is outside this result."
  reviewNote := "The author checked the SICOMP version, pp. 589–594, including Definition 6.7 \
    and Remark 6.8. Independent source review is pending."
