/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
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
    cutoff |L|/8 is the printed inclusive bound 2^(k-3) - 1. Lean extends the verifier to k < 3 \
    using the zero code, since the printed bound is nonintegral there and Definition 3.1 requires \
    an integer degree. The verifier of Definition 6.7 carries ordered child bases and uses tagged \
    bit-word queries. Each query reads one field symbol from the first w bits of the reply, \
    padding short replies with zeros. The program uses at most 64 queries and \
    k + 4 * clog₂(k - 5) private bits. A single intrinsically halting multitape oracle machine has \
    a clock polynomial in w on these inputs. The proof has at most 8 * 2^k * 13^clog₂(k - 5) \
    field-symbol slots, with each proof realized by a fixed function oracle. Codewords have
        perfect \
    completeness. For arbitrary fixed replies, the relative symbol distance to the code is at \
    most 880^clog₂(k - 5) times the rejection probability. The degree generalization in \
    Proposition 6.14 is outside this result."
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent codex-bss-cutoff-dec06 checked the theorem at commit \
    cf6fe818e8605f11364453fc72febdf70a55a647 against the journal version (SICOMP 38(2), 2008), \
    Definition 3.1 (pp. 560–561), Definition 6.5 (p. 588), Definition 6.7 and Remark 6.8 (p. 589), \
    Propositions 6.9 and 6.10 (p. 590), and Lemma 6.11 (pp. 591–594). See \
    https://github.com/cslib-community/cslib-frontier/pull/11353#issuecomment-7448930379."
