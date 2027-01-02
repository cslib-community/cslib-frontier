/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Additive.BogolyubovRuzsa

/-!
# Collected results: Sanders's Bogolyubov–Ruzsa theorems and QPFR corollaries over `𝔽₂^ι`

Registers the headline theorems and modeling/extraction endpoints from
`CslibFrontier.Foundations.Combinatorics.Additive.BogolyubovRuzsa` and
`CslibFrontier.Foundations.Combinatorics.Additive.BogolyubovRuzsa.Modeling`. All entries use
`review := .recorded` pending independent source review; locators are pinned to
`arXiv:1011.0107v2` (`Sanders2012`, with public publisher PDF pagination in `Analysis & PDE`
5(3):627–655 noted in `scope`) and open-access `gs006.pdf` (`Lovett2015`).
-/

open Cslib.Combinatorics.Additive.BogolyubovRuzsa in
register_result "linear-freiman-modeling-zmod2" where
  title := "Minimal linear Freiman t-modeling and order-8 subspace pullback over F₂^ι"
  topic := "combinatorics"
  sources := [
    { paper := Lovett2015,
      theorem := "Claim 3.2 and Section 3.2 (minimal linear Freiman t-modeling and local-to-global \
        subspace pullback in F₂^n)",
      locator := "gs006.pdf, §3.2, printed and PDF pp. 6–7" },
    { paper := Sanders2012,
      theorem := "Appendix A (order-8 Freiman modeling reduction in F₂^n)",
      locator := "arXiv:1011.0107v2, Appendix A, printed and PDF p. 25" }
  ]
  theorems := [
    exists_minimal_linear_freiman_model,
    subspace_pullback_of_linear_freiman_8_model
  ]
  corollaries := [
    LinearFreimanModel.card_pow_le,
    LinearFreimanModel.card_image,
    LinearFreimanModel.density_ge_of_doubling
  ]
  review := .recorded
  scope := "Ambient spaces are finite ZMod 2 vector spaces ι → ZMod 2 ([Fintype ι], with \
    [DecidableEq ι] for pullback). exists_minimal_linear_freiman_model proves for every nonempty \
    A ⊆ ι → ZMod 2 and every t : ℕ (including t = 0) the existence of a minimal dimension \
    dim ≤ |ι| and ZMod 2-linear map hom : (ι → ZMod 2) →ₗ[ZMod 2] (Fin dim → ZMod 2) injective on \
    t • A with ((2 * t) • A).image hom = Finset.univ (extending the order-2 projection argument of \
    Green and Ruzsa 2007, arXiv:math/0505198v2, Proposition 6.1, PDF p. 12, to arbitrary order t \
    and making Lovett2015 Claim 3.2's implicit A.Nonempty hypothesis explicit; A = ∅ fails \
    surjectivity for t ≥ 1). For t ≥ 1 and |A + A| ≤ K * |A|, \
    LinearFreimanModel.density_ge_of_doubling yields the explicit Plünnecke–Ruzsa density bound \
    K ^ (-(2 * t)) * 2 ^ dim ≤ |A.image hom|. Modeling order: \
    subspace_pullback_of_linear_freiman_8_model is a Lean refinement pulling any subspace \
    W ⊆ 4 • (A.image φ) back to a subspace V ⊆ 4 • A with V.map φ = W and equal finrank using \
    injectivity of φ on 8 • A \
    (order t = 8) without translating 0 ∈ A first (using 0 ∈ 4 • A ⊆ 8 • A in characteristic 2), \
    matching Sanders2012 Appendix A (arXiv p. 25, citing Green and Ruzsa 2007 Proposition 6.1) and \
    tightening Lovett2015 Section 3.2 (p. 7, which uses order t = 12 after translating 0 ∈ A, \
    giving density K⁻²⁴ instead of K⁻¹⁶). Torsion-free modeling (Ruzsa 1994; Sanders2012 \
    Lemma 11.2), general Abelian group modeling (Green and Ruzsa 2007), and non-linear Freiman \
    homomorphisms are not covered here. Sanders2012 locators follow arXiv:1011.0107v2 (3 Dec 2012, \
    28 pp., SHA-256 11c8c48f); in the public publisher PDF (Analysis & PDE 5(3):627–655, \
    https://msp.org/apde/2012/5-3/apde-v5-n3-p05-p.pdf), Appendix A appears on pp. 651–652."

open Cslib.Combinatorics.Additive.BogolyubovRuzsa in
register_result "sanders-bogolyubov-ruzsa-dense-zmod2" where
  title := "Sanders's dense quasi-polynomial Bogolyubov–Ruzsa theorem over F₂^ι"
  topic := "combinatorics"
  sources := [
    { paper := Sanders2012,
      theorem := "Theorem A.1 (dense Bogolyubov–Ruzsa lemma in F₂^n)",
      locator := "arXiv:1011.0107v2, Appendix A, printed and PDF pp. 25–27" },
    { paper := Lovett2015,
      theorem := "Section 5 (Fourier-analytic Bogolyubov–Ruzsa proof for dense subsets of F₂^n)",
      locator := "gs006.pdf, §5, printed and PDF pp. 10–12" }
  ]
  theorems := [
    sanders_bogolyubov_ruzsa_dense
  ]
  corollaries := [
    sanders_bogolyubov_ruzsa_bool
  ]
  review := .recorded
  scope := "Characteristic-two setting: finite ZMod 2 vector spaces ι → ZMod 2 ([Fintype ι] \
    [DecidableEq ι]) for sanders_bogolyubov_ruzsa_dense, matching Sanders2012 Theorem A.1 \
    (G = F₂^n), with BitString transport sanders_bogolyubov_ruzsa_bool to ι → Bool via \
    Cslib.BitString.toZModSpace and submoduleZModIso. Explicit quantitative constant (zero \
    asymptotic O(·) notation): for any A and α > 0 with α * 2 ^ |ι| ≤ |A|, produces a subspace \
    V with subspaceFinset V ⊆ 4 • A and codim(V) ≤ sandersBogolyubovDenseConst * \
    (Real.logb 2 (2 / α)) ^ 4 where sandersBogolyubovDenseConst = 2 ^ 22, replacing Sanders2012 \
    Theorem A.1's asymptotic O(log⁴(2 α⁻¹)) and Lovett2015 Section 5's K = α⁻¹ asymptotic \
    |V| ≥ K ^ (-O(log³ K)) * 2 ^ n. The proof specializes sanders_approximate_bogolyubov_f2 at \
    τ = 1 / 4 (combining Croot–Sisask almost-periodicity in AlmostPeriodicity.lean with Chang's \
    lemma in LargeSpectrum.lean for α ≤ 1 / 4, and exact-subspace Chang density increment in \
    Sifting.lean for 1 / 4 < α) followed by pigeonhole extraction. General finite or infinite \
    Abelian groups (Sanders2012 Theorem 1.1 and Theorem 10.1), bounded-exponent groups of \
    exponent r > 2 (Theorem 11.1), and torsion-free Abelian groups (Theorem 11.3) are not \
    covered here. Sanders2012 locators follow arXiv:1011.0107v2 (3 Dec 2012, 28 pp., \
    SHA-256 11c8c48f); in the public publisher PDF (Analysis & PDE 5(3):627–655, \
    https://msp.org/apde/2012/5-3/apde-v5-n3-p05-p.pdf), Appendix A appears on pp. 651–652."

open Cslib.Combinatorics.Additive.BogolyubovRuzsa in
register_result "sanders-approximate-bogolyubov-zmod2" where
  title := "Explicit-constant approximate Bogolyubov–Ruzsa invariance lemma over F₂^ι"
  topic := "combinatorics"
  original := true
  sources := [
    { paper := Sanders2012,
      theorem := "Theorem 10.1 and Appendix A Theorem A.1 (background: general-group \
        coset-progression invariance and dense F₂^n Bogolyubov–Ruzsa proof)",
      locator := "arXiv:1011.0107v2, §10 p. 17 and Appendix A pp. 25–27" },
    { paper := Lovett2015,
      theorem := "Section 5 (background: dense F₂^n Fourier smoothing at fixed error 0.2)",
      locator := "gs006.pdf, §5, printed and PDF pp. 10–12" }
  ]
  theorems := [
    sanders_approximate_bogolyubov_f2
  ]
  corollaries := [
    sanders_approximate_bogolyubov_f2_of_lt
  ]
  review := .recorded
  scope := "Independent explicit-constant characteristic-two formulation over finite ZMod 2 vector \
    spaces ι → ZMod 2 ([Fintype ι] [DecidableEq ι]): for any A with α * 2 ^ |ι| ≤ |A| (α > 0) \
    and any error parameter τ > 0, produces a subspace V and shift b with \
    codim(V) ≤ sandersApproxBogolyubovConst * τ⁻¹ ^ 2 * (Real.logb 2 (2 / α)) ^ 4 \
    (sandersApproxBogolyubovConst = 2 ^ 18, zero O(·) notation) and \
    |(b +ᵥ V) ∩ (A + A)| ≥ (1 - τ) * |V|. Handles all three τ > 0 regimes: trivial V = ⊤, b = 0 \
    for τ > 1; Croot–Sisask lovett_near_invariant_set plus Chang's lemma for α ≤ τ ≤ 1 \
    (generalizing Lovett2015 Section 5's fixed 0.8 density step and paralleling Kelley and Meka \
    2023 Theorem 1.11, p. 4, arXiv:2302.05537v6); and exact-subspace Chang density increment \
    (sanders_approximate_bogolyubov_f2_of_lt, yielding unshifted b = 0) for 0 < τ < α. \
    Distinguished from Sanders2012 Theorem 10.1 (p. 17), which treats general finite Abelian \
    groups and two sets A, S using Bohr sets and proper coset progressions of dimension \
    O(ε⁻² log⁶(2 ε⁻¹ K)); general Abelian groups and two-set asymmetric statements are not \
    covered here. Sanders2012 locators follow arXiv:1011.0107v2 (3 Dec 2012, 28 pp., \
    SHA-256 11c8c48f); in the public publisher PDF (Analysis & PDE 5(3):627–655, \
    https://msp.org/apde/2012/5-3/apde-v5-n3-p05-p.pdf), §10 begins on p. 643 and Appendix A \
    appears on pp. 651–652."

open Cslib.Combinatorics.Additive.BogolyubovRuzsa in
register_result "sanders-bogolyubov-ruzsa-doubling-zmod2" where
  title := "Sanders's small-doubling quasi-polynomial Bogolyubov–Ruzsa theorem over F₂^ι"
  topic := "combinatorics"
  sources := [
    { paper := Sanders2012,
      theorem := "Corollary A.2 and Theorem 11.1 (exponent-2, S = A specialization in F₂^n)",
      locator := "arXiv:1011.0107v2, §11 p. 23 and Appendix A printed and PDF pp. 25–26" },
    { paper := Lovett2015,
      theorem := "Theorem 1.4 (quasi-polynomial Bogolyubov–Ruzsa theorem in F₂^n)",
      locator := "gs006.pdf, §1, printed and PDF p. 3" }
  ]
  theorems := [
    sanders_bogolyubov_ruzsa_doubling
  ]
  review := .recorded
  scope := "Characteristic-two setting: finite ZMod 2 vector spaces ι → ZMod 2 ([Fintype ι] \
    [DecidableEq ι]) and nonempty A with |A + A| ≤ K * |A| (which implies 1 ≤ K via \
    Cslib.one_le_of_card_add_le). Explicit quantitative constant (zero O(·)): produces a \
    subspace V \
    with subspaceFinset V ⊆ 4 • A and \
    |V| ≥ 2 ^ (-(sandersBogolyubovDoublingConst * (Real.logb 2 (2 * K)) ^ 4)) * |A|, where \
    sandersBogolyubovDoublingConst = 2 ^ 38. Lean uses the uniform Real.logb 2 (2 * K) bound of \
    Sanders2012 Corollary A.2 (exp(-O(log⁴ 2K)), compared with Lovett2015 Theorem 1.4's \
    K ^ (-O(log³ K)), whose displayed bound at K = 1 is |V| ≥ |A|, consistent with a doubling-one \
    coset). Sanders2012 Theorem 11.1 is covered only in the finite exponent-two, S = A, \
    asymptotically equivalent form (|A| vs |A + A|, with the factor ≤ K absorbed into the log⁴ \
    exponent). Modeling order: reduces to sanders_bogolyubov_ruzsa_dense via minimal order-8 \
    linear Freiman modeling (exists_minimal_linear_freiman_model hA 8, ambient density α = K⁻¹⁶) \
    and subspace_pullback_of_linear_freiman_8_model, matching Sanders2012 Appendix A (arXiv p. 25, \
    extending the order-2 projection argument of Green and Ruzsa 2007, arXiv:math/0505198v2, \
    Proposition 6.1, PDF p. 12) and tightening Lovett2015 Section 3.2 (p. 7, order t = 12 and \
    density K⁻²⁴ under 0 ∈ A). Unformalized generalizations: Sanders2012 Theorem 11.1 for general \
    bounded exponent r > 2 or two distinct sets A, S, Theorem 1.1 (general Abelian groups), and \
    Theorem 11.3 (torsion-free Abelian groups) are not covered here. Sanders2012 locators follow \
    arXiv:1011.0107v2 (3 Dec 2012, 28 pp., SHA-256 11c8c48f); in the public publisher PDF \
    (Analysis & PDE 5(3):627–655, https://msp.org/apde/2012/5-3/apde-v5-n3-p05-p.pdf), \
    Theorem 11.1 appears on p. 649 and Appendix A appears on pp. 651–652."

open Cslib.Combinatorics.Additive.BogolyubovRuzsa in
register_result "sanders-lovett-qpfr-zmod2" where
  title := "Sanders–Lovett quasi-polynomial Freiman–Ruzsa coset cover and shifted-span theorem \
    over F₂^ι"
  topic := "combinatorics"
  sources := [
    { paper := Lovett2015,
      theorem := "Theorem 1.3 and Section 3.1 (quasi-polynomial Freiman–Ruzsa theorem and \
        coset-cover reduction in F₂^n)",
      locator := "gs006.pdf, §1 p. 3 and §3.1 p. 6 (printed and PDF)" },
    { paper := Sanders2012,
      theorem := "Corollary A.2 (underlying small-doubling F₂^n subspace in 4A)",
      locator := "arXiv:1011.0107v2, Appendix A, printed and PDF p. 26" }
  ]
  theorems := [
    sanders_qpfr_coset_cover,
    sanders_qpfr_subset_span,
    exists_sanders_qpfr_cover_and_span
  ]
  corollaries := [
    exists_subspace_le_card_le,
    exists_coset_cover_and_small_span_of_subspace_in_four_nsmul
  ]
  review := .recorded
  scope := "Characteristic-two setting: finite ZMod 2 vector spaces ι → ZMod 2 ([Fintype ι] \
    [DecidableEq ι]) and nonempty A with |A + A| ≤ K * |A|. Explicit quantitative constant \
    (zero O(·), valid down to K = 1): with sandersQPFRConst = 2 ^ 39, sanders_qpfr_coset_cover \
    covers A ⊆ T + V by |T| ≤ 2 ^ (sandersQPFRConst * (Real.logb 2 (2 * K)) ^ 4) translates of \
    a subspace V with |V| ≤ |A|; sanders_qpfr_subset_span yields A₀ ⊆ A of size \
    |A₀| ≥ 2 ^ (-(sandersQPFRConst * (Real.logb 2 (2 * K)) ^ 4)) * |A| and a shift s with \
    |Span(s +ᵥ A₀)| ≤ |A|; exists_sanders_qpfr_cover_and_span bundles both with T ⊆ A and \
    Span(s +ᵥ A₀) ≤ V' (and exists_coset_cover_and_small_span_of_subspace_in_four_nsmul retains \
    V' ≤ V). Two \
    refinements over Lovett2015: (1) Lovett Theorem 1.3 (p. 3) states |Span(A₀)| ≤ |A|, whereas \
    Lovett Section 3.1 (p. 6) only proves |Span(A₀)| ≤ 2 |V| ≤ 2 K⁵ |A₀| because V ⊆ 4 • A can \
    have |V| > |A|; here exists_subspace_le_card_le shrinks V to V' ≤ V with \
    min |V| (|A| / 2) ≤ |V'| ≤ |A| before Ruzsa covering. (2) Literal unshifted \
    |Span(A₀)| ≤ |A| fails for singletons with 0 ∉ A (e.g. A = {e₀}, |A| = 1, K = 1, where \
    A₀ = {e₀} has |Span({e₀})| = 2 > 1, witnessed inline in BogolyubovRuzsa.lean with forced \
    nonzero shift s = e₀); stating shifted |Span(s +ᵥ A₀)| ≤ |A| (equivalently A₀ lies in an \
    affine subspace s + V' of size ≤ |A|) handles all nonempty A without translating 0 ∈ A first \
    and yields unshifted |Span(A₀)| ≤ 2 * |A| (or ≤ |A| when 0 ∈ A₀). Sanders2012 Corollary A.2 \
    states only V ⊆ 4A; the coset-cover and subset-span forms follow Lovett2015. General Abelian \
    group variants (Lovett Conjecture 1.6) are not covered here. Sanders2012 locator follows \
    arXiv:1011.0107v2 (3 Dec 2012, 28 pp., SHA-256 11c8c48f); in the public publisher PDF \
    (Analysis & PDE 5(3):627–655, https://msp.org/apde/2012/5-3/apde-v5-n3-p05-p.pdf), \
    Appendix A appears on pp. 651–652."

open Cslib.Combinatorics.Additive.BogolyubovRuzsa in
register_result "bsg-sanders-high-add-energy-subspace-zmod2" where
  title := "High-additive-energy subspace extraction in 4A over F₂^ι via BSG and Sanders's theorem"
  topic := "combinatorics"
  original := true
  sources := [
    { paper := Sanders2012,
      theorem := "Corollary A.2 (background: small-doubling F₂^n Bogolyubov–Ruzsa composed with \
        explicit Balog–Szemerédi–Gowers)",
      locator := "arXiv:1011.0107v2, Appendix A, printed and PDF p. 26" }
  ]
  theorems := [
    exists_subspace_of_high_addEnergy
  ]
  review := .recorded
  scope := "Independent explicit-constant composition over finite ZMod 2 vector spaces \
    ι → ZMod 2 ([Fintype ι] [DecidableEq ι]): for nonempty A with \
    ξ * |A| ^ 3 ≤ Finset.addEnergy A A (ξ > 0, which implies ξ ≤ 1 via \
    Cslib.Combinatorics.Additive.addEnergy_le_card_mul_card_mul_min), composes \
    Cslib.balog_szemeredi_gowers_explicit (BalogSzemerediGowers.lean, extracting A' ⊆ A with \
    |A'| ≥ ξ * |A| / 4 and |A' + A'| ≤ 16384 * ξ⁻¹ ^ 4 * |A'|) with \
    sanders_bogolyubov_ruzsa_doubling to produce a subspace V with subspaceFinset V ⊆ 4 • A and \
    |V| ≥ 2 ^ (-(sandersBSGConst * (Real.logb 2 (2 / ξ)) ^ 4)) * |A| for the explicit constant \
    sandersBSGConst = 2 ^ 54 (zero O(·)). Restricted to finite ZMod 2 vector spaces; general \
    Abelian groups are not covered here. Sanders2012 locator follows arXiv:1011.0107v2 \
    (3 Dec 2012, 28 pp., SHA-256 11c8c48f); in the public publisher PDF (Analysis & PDE \
    5(3):627–655, https://msp.org/apde/2012/5-3/apde-v5-n3-p05-p.pdf), Appendix A appears on \
    pp. 651–652."
