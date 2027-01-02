/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Algorithms.Lean.ReedMullerDecoding
import CslibFrontier.Foundations.Data.Code.MajorityLogicDecoding
import CslibFrontier.Foundations.Data.Code.ReedMullerExtension
import CslibFrontierResults.Registry

/-!
# Essential Coding Theory, Chapter 13

See `results/guruswami-rudra-sudan-2025.md` for the item-by-item map, the corrections to the
source and the open running times.
-/

register_result "grs-reed-muller-affine-decoder" where
  title := "Decoding Reed–Muller codes by random affine substitutions"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Proposition 13.1.4, Lemma 13.1.5 and Theorem 13.1.6 (correctness)",
      locator := "Section 13.1, pp. 273–277" }]
  theorems := [
    Cslib.Code.map_uniform_affine,
    Cslib.Code.map_uniform_affine_mulVec,
    Cslib.Code.probability_affine_ne_eq,
    Cslib.Code.two_thirds_le_probability_localDecodeTrial,
    Cslib.Code.two_thirds_le_probability_simpleReedMullerDecode,
    Cslib.Code.two_thirds_le_probability_simpleReedMullerDecodeWithin]
  review := .agentReviewed
  reviewNote := "Independent Claude reviewer grs13source checked the August 26, 2025 draft at \
    9344113e836a3687cd0032d5f16c00bda6b1b7ba: \
    https://github.com/cslib-community/cslib-frontier/pull/25950#issuecomment-8301190956."
  scope := "Success probability at least two thirds from q^(m-s)/3 errors, for s the ceiling of \
    (r+1)/(q-1). The trial count is explicit. Interpolation is a specification. The \
    polynomial running time of Theorem 13.1.6 is not claimed."

register_result "grs-majority-logic-decoder" where
  title := "Majority logic decoding of binary Reed–Muller codes"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Proposition 13.2.1, Lemma 13.2.5 and Theorem 13.2.6 (correctness)",
      locator := "Section 13.2, pp. 278–280" }]
  theorems := [
    Cslib.Code.sum_eval_subcubePoint,
    Cslib.Code.majorityLogicDecode_correct,
    Cslib.Code.majorityLogicDecode_correct_of_lt_minDist]
  review := .agentReviewed
  reviewNote := "Independent Claude reviewer grs13source checked the August 26, 2025 draft at \
    9344113e836a3687cd0032d5f16c00bda6b1b7ba: \
    https://github.com/cslib-community/cslib-frontier/pull/25950#issuecomment-8301190956."
  scope := "Unique decoding from fewer than half the distance in errors, for every degree. \
    The quadratic running time of Theorem 13.2.6 is not claimed."

register_result "grs-reed-solomon-based-decoder" where
  title := "Decoding Reed–Muller codes as subcodes of Reed–Solomon codes"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Proposition 13.3.4, Corollary 13.3.6, Lemma 13.3.7 and Theorem 13.3.8",
      locator := "Section 13.3, pp. 283–284" }]
  theorems := [
    Cslib.Code.extensionDegree_eq,
    Cslib.Code.reedSolomonBasedDecode_eq_some,
    Cslib.Code.reedSolomonBasedDecode_eq_some_of_lt_card,
    Cslib.Code.reedSolomonBasedDecode_eq_some_of_lt_minDist]
  review := .agentReviewed
  reviewNote := "Independent Claude reviewer grs13source checked the August 26, 2025 draft at \
    9344113e836a3687cd0032d5f16c00bda6b1b7ba: \
    https://github.com/cslib-community/cslib-frontier/pull/25950#issuecomment-8301190956."
  scope := "Berlekamp–Welch decoding over the degree-m extension, correct below half the distance \
    for every degree less than m(q-1). Lemma 13.3.7 is proved under the needed hypothesis \
    s < m. No running time is claimed."

register_result "grs-reed-muller-distance" where
  title := "Exact distance of generalized Reed–Muller codes"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercises 9.9 and 13.8",
      locator := "Chapter 9, p. 185; Chapter 13, p. 287" }]
  theorems := [
    Cslib.Code.minDist_reedMuller_eq,
    Cslib.Code.succ_mul_pow_le_minDist_reedMuller]
  review := .agentReviewed
  reviewNote := "Independent Claude reviewer grs13source checked the August 26, 2025 draft at \
    9344113e836a3687cd0032d5f16c00bda6b1b7ba: \
    https://github.com/cslib-community/cslib-frontier/pull/25950#issuecomment-8301190956."
  scope := "Distance (q-t) q^(m-s-1) for degree s(q-1)+t with s < m and t < q, by the degree of \
    the image over the extension field. Exercise 13.8 is read for codes in m variables, \
    not the printed s."
