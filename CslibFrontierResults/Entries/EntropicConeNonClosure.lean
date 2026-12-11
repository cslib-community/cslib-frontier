/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.EntropicConeNonClosure

/-! # Collected results: Non-closure of `EntropicRegion`, conditional Ingleton, and group density -/

open Cslib.Probability.PMF in
register_result "entropic-region-non-closure" where
  title := "Non-closure of the entropic region Γ*_n ⊂ closure(Γ*_n) for all n ≥ 3"
  topic := "probability"
  sources := [
    { paper := ZhangYeung1997, theorem := unverified, locator := unverified }
  ]
  theorems := [
    entropic_xor3_eq_logb_nat,
    entropicRegion_ssubset_almostEntropic
  ]
  review := .recorded
  scope := "Finite-alphabet random variables modeled as PMF (∀ i : Fin n, α i) over \
    Cslib.Probability.PMF. Proves that any entropic vector whose restriction to three coordinates \
    matches the pairwise-independent XOR profile (h{i} = h{j} = h{k} = c and all pairs/triple \
    have entropy 2c) must satisfy c = log₂ m for some positive integer m, and concludes that \
    (1 / 2) • h_XOR3 ∈ AlmostEntropicCone n \\ EntropicRegion n for all n ≥ 3. The paywalled \
    ZhangYeung1997 IEEE TIT PDF was not inspected locally."

open Cslib.Probability.PMF in
register_result "conditional-ingleton-not-relaxable" where
  title := "Kaced–Romashchenko essentially conditional Ingleton inequality (I5') for n ≥ 4"
  topic := "probability"
  sources := [
    { paper := KacedRomashchenko2013,
      theorem := "Section III-B, Corollary 1, (I5') (Ingleton holds on closure(Γ*_n) whenever \
        I(C;D|A) = I(A;C|D) = 0) and Section IV-A, Theorem 3 & Claim 5, eq. (9) (non-relaxability \
        by any real linear combination l₁ I(C;D|A) + l₂ I(A;C|D))",
      locator := "arXiv:1207.5742v4 (SHA-256 3f5baa37), §III-B Corollary 1 (I5') p. 8 and §IV-A \
        Theorem 3 & Claim 5 eq. (9) pp. 9, 11" }
  ]
  theorems := [
    ingleton_of_condMutualInfo_eq_zero,
    ingleton_condMutualInfo_not_relaxable
  ]
  review := .recorded
  scope := "Finite-alphabet random variables over Cslib.Probability.PMF for all n ≥ 4. Proves \
    both the positive conditional inequality (I5') on AlmostEntropicCone n (derived from \
    matusFirst_ineq_almostEntropic as s → ∞) and the full non-relaxability theorem for \
    all real multipliers l₁, l₂ ∈ ℝ via the explicit 4-atom binary distribution from Claim 5 as \
    ε → 0⁺. Other conditional inequalities in KacedRomashchenko2013 are outside the scope of this \
    PR."

open Cslib.Probability.PMF in
register_result "chan-yeung-group-density" where
  title := "Chan–Yeung density of the group-characterizable cone and linear-inequality equivalence"
  topic := "probability"
  sources := [
    { paper := ChanYeung2002,
      theorem := "Section IV, Lemma 4.1, Theorem 4.1, and Corollary 4.1 (closure(cone(Υ_n)) = \
        closure(Γ*_n)) and Section V, eqs. (21)–(25) (equivalence of linear information \
        inequalities and linear group-index inequalities)",
      locator := "MIT 6.454 PDF (SHA-256 948f6714), §IV Lemma 4.1 p. 1993, Theorem 4.1 pp. \
        1993–1994, Corollary 4.1 p. 1994, and §V eqs. (21)–(25) p. 1994" }
  ]
  theorems := [
    entropicRegion_approx_groupCharacterizable,
    closure_cone_groupCharacterizable_eq_almostEntropic,
    linear_ineq_groupCharacterizable_iff_almostEntropic,
    linear_ineq_groupCharacterizable_iff_entropic
  ]
  review := .recorded
  scope := "Finite-alphabet random variables and finite-group subgroup-index entropy vectors \
    GroupCharacterizableRegion n over Cslib.Probability.PMF for all n : ℕ. Proves \
    entropicRegion_approx_groupCharacterizable using coordinate stabilizers in Equiv.Perm (Fin N) \
    acting on empirical type classes with self-contained Method-of-Types bounds, derives \
    closure(cone(Υ_n)) = AlmostEntropicCone n, and establishes the one-to-one equivalence between \
    linear inequalities valid on GroupCharacterizableRegion n, EntropicRegion n, and \
    AlmostEntropicCone n."
