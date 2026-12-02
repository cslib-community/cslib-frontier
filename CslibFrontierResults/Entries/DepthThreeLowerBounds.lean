/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.DepthThree.KLimit
import CslibFrontier.Logics.Propositional.DepthThree.SatisfiabilityCoding

/-! # Depth-three circuit lower bounds from sensitivity and error-correcting codes -/

register_result "meir-wigderson-depth-three-sensitivity" where
  title := "Top-down depth-three circuit lower bound from high sensitivity"
  topic := "circuit complexity"
  sources := [
    { paper := MeirWigderson2019, theorem := "Theorem 1.9",
      locator := "Section 1.1.3 and Section 4 (also ECCC TR17-149, pp. 4, 20–21)" },
    { paper := SmalTalebanfard2018, theorem := "Theorem 2",
      locator := "pp. 102–104 (deterministic case ε = 1 tightening the exponent constant)" }
  ]
  theorems := [
    Cslib.Logic.PL.DNF.div_mul_two_rpow_sqrt_div_two_le_of_all_eval_eq,
    Cslib.Logic.PL.CNF.div_mul_two_rpow_sqrt_div_two_le_of_any_eval_eq
  ]
  scope := "Proves both the top-AND (Π₃) and top-OR (Σ₃) bounds for n ≥ 1 and 0 < α ≤ 1 with \
    explicit exponent constant γ = 1 / 2 (via Smal and Talebanfard's tightened certificate \
    bound). Depth-three formulas are represented as lists of DNF (respectively CNF) formulas, \
    counting middle gates plus distinct bottom terms (respectively clauses) as sets of literals, \
    which lower-bounds total circuit size even when bottom gates are shared across middle gates."

register_result "ppsz-forcing-rate-bound" where
  title := "Quantitative convergence rate of the PPSZ forcing probability"
  topic := "satisfiability"
  sources := [
    { paper := PaturiPudlakSaksZane2005, theorem := "Lemma 8",
      locator := "Section 3, p. 351, with ε_k^(d) defined in Section 1, p. 343" }
  ]
  theorems := [Cslib.Complexity.PPSZ.mu_div_sub_qbar_le_eps]
  scope := "Proves qbar k d ≥ mu k / (k - 1) - 3 / ((d - 1) (k - 2) + 2) for all k ≥ 3 and d ≥ 1, \
    matching the exact error term ε_k^(d) of the paper, via the sharper intermediate bound \
    3 / (d (k - 1))."

register_result "ppsz-sigma-three-code-lower-bound" where
  title := "PPSZ Σ₃^k lower bound for error-correcting codes and d-isolated inputs"
  topic := "circuit complexity"
  sources := [
    { paper := PaturiPudlakSaksZane2005, theorem := "Theorem 5 and Corollary 16",
      locator := "Section 1, p. 344 and Section 5, pp. 362–363" }
  ]
  theorems := [
    Cslib.Logic.PL.IsSigmaThree.two_rpow_le_length_of_code,
    Cslib.Logic.PL.two_rpow_le_sigmaThreeSize_of_code,
    Cslib.Logic.PL.IsSigmaThree.card_isIsolated_mul_two_rpow_neg_le
  ]
  scope := "For k ≥ 3, proves Corollary 16 for all n and d ≥ 1, and Theorem 5 for all n ≥ 2 \
    (so log₂ n ≥ 1 > 0) for any code E ⊆ {0, 1}^n of minimum Hamming distance strictly greater \
    than log₂ n with at least 2 ^ (n - n / log₂ n) codewords, giving at least \
    2 ^ ((μ_k / (k - 1)) n - 4 n / log₂ n) CNF gates in any Σ₃^k formula computing E."
