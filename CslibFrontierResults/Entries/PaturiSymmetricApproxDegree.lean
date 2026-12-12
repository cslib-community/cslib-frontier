/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.PaturiSymmetric

/-! # Paturi's tight characterization of approximate degree for symmetric Boolean functions -/

register_result "paturi-symmetric-approximate-degree" where
  title := "Paturi's tight Θ(√(n(n - Γ(f)))) characterization of approximate degree for \
    symmetric Boolean functions"
  topic := "query complexity"
  sources := [
    { paper := Paturi1992,
      theorem := "Theorem 1, Theorem 3, and Theorem 4",
      locator := "§1 p. 469, §2 p. 470, §3.3 p. 472 (STOC 1992 author PDF pp. 2, 3, 5)" }
  ]
  theorems := [
    Cslib.QueryComplexity.PaturiSymmetric.exists_univariate_approx_of_isSymmetric,
    Cslib.QueryComplexity.PaturiSymmetric.approxDegree_le_of_univariate_approx,
    Cslib.QueryComplexity.PaturiSymmetric.paturi_approxDegree_lower_bound,
    Cslib.QueryComplexity.PaturiSymmetric.paturi_approxDegree_upper_bound,
    Cslib.QueryComplexity.PaturiSymmetric.paturi_approxDegree_tight,
    Cslib.QueryComplexity.PaturiSymmetric.paturi_approxDegree_third_tight,
    Cslib.QueryComplexity.PaturiSymmetric.approxDegree_threshold_tight,
    Cslib.QueryComplexity.PaturiSymmetric.approxDegree_majority_tight
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit eced5af688 by reviewer-t1-1c-wave2a (agent review, \
    not human review) against rendered pages of Paturi1992 STOC author PDF (SHA-256 4e66b869, \
    §1 Thm. 1 p. 469 / PDF p. 2, §2 Thm. 3 p. 470 / PDF p. 3, §3.3 Thm. 4 p. 472 / PDF p. 5) \
    and all 8 Lean declarations."
  scope := "Formalizes Minsky–Papert symmetrization for approximate degree and Paturi's \
    matching lower and upper bounds approxDegree ε f = Θ_ε(√(n · transitionParam n a)) for \
    every symmetric Boolean function f : BitString n → Bool with profile a and every \
    0 < ε < 1 / 2 (with explicit constants for ε = 1 / 3 and tight corollaries for threshold \
    and majority). Lean's transitionParam n a := max_{a j ≠ a (j+1)} min (j + 1) (n - j) \
    satisfies 2 * transitionParam n a - 1 = n - Γ(f) on non-constant functions (where Paturi \
    defines Γ(f) = min{|2k - n + 1| : f_k ≠ f_{k+1}}), and equals 0 on constant functions, so \
    √(n · transitionParam n a) = Θ(√(n(n - Γ(f)))) identically on non-constant symmetric \
    functions."
