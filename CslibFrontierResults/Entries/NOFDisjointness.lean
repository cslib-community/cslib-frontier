/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.NOF.Disjointness

/-!
# Unconditional `Ω_k(N ^ (1 / (k + 1)))` multiparty NOF set disjointness lower bound
-/

register_result "nof-disjointness-polynomial-lower-bound" where
  title := "Unconditional Ω_k(N ^ (1 / (k + 1))) multiparty NOF set disjointness lower bound"
  topic := "communication complexity"
  sources := [
    { paper := ChattopadhyayAda2008,
      theorem := "Section 1.1, Theorem 1.1 and Corollary (k-party NOF disjointness lower bound)",
      locator := "arXiv:0801.3624 (SHA-256 892c1154), §1.1 pp. 2–3" },
    { paper := LeeShraibman2009,
      theorem := "Section 5.2 Theorem 23 (pattern-tensor approximate cylinder-intersection bound) \
        and Section 6.1 Corollary 24 (R_{1/4}(DISJ_{k,n}) = Ω((n / 2^{2^k})^{1/(k+1)}))",
      locator := "arXiv:0712.4279 (SHA-256 7421a5e1), §5.2 p. 18 & §6.1 pp. 19–20 \
        (Computational Complexity 18(2) unverified)" }
  ]
  theorems := [
    Cslib.Communication.NOF.PublicCoin.disjPattern_lower_bound,
    Cslib.Communication.NOF.PublicCoin.disjointness_lower_bound_quarter,
    Cslib.Communication.NOF.PublicCoin.disjointness_lower_bound_one_third,
    Cslib.Communication.NOF.PublicCoin.disjointness_poly_lower_bound,
    Cslib.Communication.NOF.PublicCoin.disjointness_superpolylog
  ]
  review := .recorded
  reviewNote := "Primary open-access arXiv PDFs for ChattopadhyayAda2008 (arXiv:0801.3624, \
    SHA-256 892c1154, §1.1 pp. 2–3) and LeeShraibman2009 (arXiv:0712.4279, SHA-256 7421a5e1, \
    §5.2 Theorem 23 p. 18 & §6.1 Corollary 24 pp. 19–20) inspected by author for locator \
    recording; journal pagination of LeeShraibman2009 is paywalled/unverified; awaits \
    independent non-author source check."
  scope := "For every k ≥ 2 players in the public-coin multiparty number-on-forehead (NOF) model \
    with worst-case per-input error 1/3 (and explicit 1/4-error pattern-tensor parameters), \
    proves an explicit constant B > 0 depending only on k such that every protocol of depth c \
    computing disjointness k N satisfies N ≤ B * (c + 1) ^ (k + 1), and hence \
    (Nat.log 2 N) ^ p < ecomplexityFun (1 / 3) (disjointness k N) for all sufficiently large N."
