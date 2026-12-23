/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ImplicationalCodeConditions

/-!
# Collected results: the implicational conditions of 2-codes, 2-ps-codes and intercodes
-/

register_result "implicational-conditions-two-codes-intercodes" where
  title := "Implicational conditions for 2-codes, 2-ps-codes and intercodes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 8.1, rows I_ac, I_d and I_inter_n, and the remark after \
        Proposition 8.2 on I_inter_1",
      locator := "Vol. 1, Ch. 8, §8, pp. 570–571" }
  ]
  theorems := [
    Cslib.Language.isNCode_two_iff_acCondition,
    Cslib.Language.dCondition_iff,
    Cslib.Language.isIntercode_iff_intercodeCondition
  ]
  review := .recorded
  scope := "Pointed-monoid predicates acCondition (I_ac: u, v ∈ Λ and uv = vu imply u = v), \
    dCondition (I_d: u, ux, yu ∈ Λ and ux = yu imply x = y = 1) and intercodeCondition n \
    (I_inter_n: u₁, …, uₙ₊₁, v₁, …, vₙ ∈ Λ and u₁ ⋯ uₙ₊₁ = x v₁ ⋯ vₙ y imply x = 1 ∧ y = uₙ₊₁ \
    or x = u₁ ∧ y = 1, the variables given as functions on Fin (n + 1) and Fin n). On the free \
    monoid over any alphabet X : Type, the 2-codes (IsNCode 2) are the languages without the \
    empty word satisfying I_ac, the 2-ps-codes (IsNPSCode 2) are exactly the languages \
    satisfying I_d, and the intercodes of index n (IsIntercode n, any n ≥ 0) are the languages \
    without the empty word satisfying I_inter_n. The table speaks of languages of nonempty \
    words (p. 522); with List X as ambient set, {[]} satisfies I_ac and I_inter_n but is not \
    a 2-code or intercode, hence the explicit [] ∉ L. The chapter does not claim these three \
    conditions invariant (Proposition 8.2 omits them); its remark that I_inter_1 violates \
    condition (1) of the proof of Proposition 8.2 is illustrated by an unregistered example \
    in the module, and invariance or non-invariance of the three conditions is not \
    formalized."
