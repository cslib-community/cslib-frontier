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
    { paper := Klauck2003,
      theorem := "Theorem 1 (part 1) and Corollary 1 (MA rectangle/corruption lower bound and \
        Ω(√n) lower bound for Disjointness)",
      locator := "arXiv:cs/0208006, Section 2 Definitions 2–3 (p. 4), Theorem 1 & Corollary 1 \
        (p. 5), and Appendix D (pp. 19–21)" }
  ]
  theorems := [
    Cslib.Communication.Corrupted.ma_lower_bound,
    Cslib.Communication.Corrupted.ma_amplified_lower_bound,
    Cslib.Communication.MAProtocol.disjointness_tradeoff,
    Cslib.Communication.MAProtocol.le_mul_sq_ecomplexity_disjointness_add,
    Cslib.Communication.MAProtocol.dotProduct_tradeoff,
    Cslib.Communication.MAProtocol.le_mul_sq_ecomplexity_dotProduct_add,
    Cslib.Communication.MAProtocol.le_mul_sq_coEcomplexity_dotProduct_add
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit by reviewer-t1-1c-shard5 on 2026-12-11 at \
    commit 6234d7e3c2 (not human review). Checked all seven theorems and opened MAProtocol, \
    commCost, totalCost, Solves, ecomplexity, coEcomplexity, and Corrupted against Klauck2003 \
    arXiv:cs/0208006 (https://arxiv.org/pdf/cs/0208006.pdf, SHA-256 bdf622e4): §2 Defs 2–3 \
    (p. 4), Thm 1 part 1 & Cor. 1 (p. 5), and Appendix D (pp. 19–21). CCC 2003 IEEE pagination \
    was not inspected."
  scope := "Unconditional. Public-coin two-party Merlin–Arthur communication protocols \
    (`MAProtocol`, cost = proof bits + verifier communication depth, two-sided error `ε = 1 / 3` \
    for concrete bounds). Proves Klauck's general corruption-method lower bound, `m · c = Ω(n)` \
    tradeoffs, and `Ω(√n)` `MA` lower bounds for `disjointness` and (combining Theorem 1 part 1 \
    with uniform inner-product corruption) `dotProduct` (`MA` and `coMA`)."

register_result "aaronson-wigderson-merlin-arthur-upper-bounds" where
  title := "Aaronson–Wigderson: O(√n log n) Merlin–Arthur protocols and asymptotic separations \
    for Disjointness and Inner Product"
  topic := "communication complexity"
  sources := [
    { paper := AaronsonWigderson2009,
      theorem := "Section 7.2, Theorem 7.4 (O(√n log n) MA protocols for Disjointness and \
        Inner Product)",
      locator := "Authors' May 2008 copy (alg.pdf), Section 7.2, Theorem 7.4, pp. 37–38" },
    { paper := Klauck2003,
      theorem := "Theorem 1 (part 1) and Corollary 1 (Ω(√n) MA lower bound for Disjointness \
        separation)",
      locator := "arXiv:cs/0208006, Section 2 Definitions 2–3 (p. 4), Theorem 1 & Corollary 1 \
        (p. 5), and Appendix D (pp. 19–21)" }
  ]
  theorems := [
    Cslib.Communication.MAProtocol.disjointness_upper_bound_tradeoff,
    Cslib.Communication.MAProtocol.ecomplexityOneSided_disjointness_le,
    Cslib.Communication.MAProtocol.ecomplexity_disjointness_le,
    Cslib.Communication.MAProtocol.dotProduct_upper_bound_tradeoff,
    Cslib.Communication.MAProtocol.ecomplexityOneSided_dotProduct_le,
    Cslib.Communication.MAProtocol.ecomplexity_dotProduct_le,
    Cslib.Communication.exists_mul_fourWay_disjointness_separation,
    Cslib.Communication.exists_mul_ma_lt_nondeterministic_dotProduct
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit by reviewer-t1-1c-shard5 on 2026-12-11 at \
    commit 6234d7e3c2 (not human review). Checked all eight theorems and opened MAProtocol, \
    SolvesOneSided, ecomplexityOneSided, ecomplexity, and coEcomplexity against \
    AaronsonWigderson2009 authors' May 2008 PDF (https://www.scottaaronson.com/papers/alg.pdf, \
    SHA-256 2684e399, §7.2 Thm 7.4 pp. 37–38) and Klauck2003 arXiv:cs/0208006 \
    (https://arxiv.org/pdf/cs/0208006.pdf, SHA-256 bdf622e4, §2 Defs 2–3 p. 4, Thm 1 part 1 & \
    Cor. 1 p. 5, Appendix D pp. 19–21). ACM ToCT 1(1) and CCC 2003 paginations were not \
    inspected."
  scope := "Unconditional. Explicit public-coin one-sided-error (`SolvesOneSided`) Merlin–Arthur \
    protocols over prime finite fields via low-degree univariate polynomial interpolation and \
    Schwartz–Zippel, yielding `O(√n log n)` upper bounds on `MA₁_{1/3}` and `MA_{1/3}` for both \
    `disjointness` and Boolean mod-2 `dotProduct` (Aaronson–Wigderson Theorem 7.4 computes the \
    integer inner product `∑ x_i y_i`, proved by the same protocol). Combining these upper bounds \
    with Klauck's `Ω(√n)` `MA(DISJ)` lower bound and the library's `Ω(n)` randomized Disjointness \
    (`R(DISJ)`), nondeterministic Disjointness (`N₁(DISJ)`), and nondeterministic Inner Product \
    (`N₁(IP)`, `N₀(IP)`) lower bounds yields the asymptotic separations \
    `coMA(DISJ) ≪ MA(DISJ) ≪ R(DISJ)`, `MA(DISJ) ≪ N₁(DISJ)`, and `MA(IP) ≪ N₁(IP), N₀(IP)`."
