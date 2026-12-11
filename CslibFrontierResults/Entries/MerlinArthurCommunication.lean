/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.MerlinArthur

/-!
# Collected results: Merlin–Arthur communication complexity lower and upper bounds
-/

register_result "klauck-merlin-arthur-disjointness-and-inner-product" where
  title := "Klauck: Ω(√n) Merlin–Arthur communication lower bounds for Disjointness and Inner \
    Product"
  topic := "communication complexity"
  sources := [
    { paper := Klauck2003, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Communication.Corrupted.ma_lower_bound,
    Cslib.Communication.Corrupted.ma_amplified_lower_bound,
    Cslib.Communication.MAProtocol.disjointness_tradeoff,
    Cslib.Communication.MAProtocol.le_mul_sq_ecomplexity_disjointness_add,
    Cslib.Communication.MAProtocol.dotProduct_tradeoff,
    Cslib.Communication.MAProtocol.le_mul_sq_ecomplexity_dotProduct_add,
    Cslib.Communication.MAProtocol.le_mul_sq_coEcomplexity_dotProduct_add,
    Cslib.Communication.exists_mul_fourWay_disjointness_separation,
    Cslib.Communication.exists_mul_ma_lt_nondeterministic_dotProduct
  ]
  review := .recorded
  reviewNote := "Recorded from paper-level module citations; primary-PDF theorem/locator \
    verification and independent statement-to-source check pending."
  scope := "Unconditional. Public-coin two-party Merlin–Arthur communication protocols \
    (`MAProtocol`, cost = proof bits + verifier communication depth, two-sided error `ε = 1 / 3` \
    for concrete bounds). Proves Klauck's general corruption-method lower bound, `m · c = Ω(n)` \
    tradeoffs and `Ω(√n)` `MA` lower bounds for `disjointness` and `dotProduct`, and the four-way \
    asymptotic separation `coMA(DISJ) ≪ MA(DISJ) ≪ R(DISJ) ≤ D(DISJ)`."

register_result "aaronson-wigderson-merlin-arthur-upper-bounds" where
  title := "Aaronson–Wigderson: O(√n log n) one-sided-error Merlin–Arthur protocols for \
    Disjointness and Inner Product"
  topic := "communication complexity"
  sources := [
    { paper := AaronsonWigderson2009, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Communication.MAProtocol.disjointness_upper_bound_tradeoff,
    Cslib.Communication.MAProtocol.ecomplexityOneSided_disjointness_le,
    Cslib.Communication.MAProtocol.ecomplexity_disjointness_le,
    Cslib.Communication.MAProtocol.dotProduct_upper_bound_tradeoff,
    Cslib.Communication.MAProtocol.ecomplexityOneSided_dotProduct_le,
    Cslib.Communication.MAProtocol.ecomplexity_dotProduct_le
  ]
  review := .recorded
  reviewNote := "Recorded from paper-level module citations; primary-PDF theorem/locator \
    verification for the MA communication protocols and independent statement-to-source check \
    pending."
  scope := "Unconditional. Explicit public-coin one-sided-error (`SolvesOneSided`) Merlin–Arthur \
    protocols over prime finite fields via low-degree univariate polynomial interpolation and \
    Schwartz–Zippel, yielding `O(√n log n)` upper bounds on `MA₁_{1/3}` and `MA_{1/3}` for both \
    `disjointness` and `dotProduct`."
