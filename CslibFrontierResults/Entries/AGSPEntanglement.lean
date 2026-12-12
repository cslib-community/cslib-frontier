/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Quantum.AGSPEntanglement

/-!
# Collected results: AGSP product-state overlap bootstrap
-/

register_result "agsp-entanglement-bootstrap" where
  title := "Arad–Landau–Vazirani AGSP product-state overlap bootstrap and Eckart–Young \
    Schmidt-tail inequality"
  topic := "quantum complexity"
  sources := [
    { paper := AradLandauVazirani2012,
      theorem := "Fact II.1, Fact II.2, Definition III.1, Lemma III.2 (AGSP product-state \
        overlap bootstrap), and Appendix proof of Lemma III.3 (Schmidt-tail decay step)",
      locator := "arXiv:1111.2970v2 (SHA-256 387e2860), §II.B Fact II.1–II.2 p. 4, §III \
        Definition III.1 and Lemma III.2 p. 6, and Appendix proof of Lemma III.3 p. 13" },
    { paper := AnshuAradVidick2016,
      theorem := "Lemma 2 (Sharp Detectability Lemma)",
      locator := "arXiv:1602.01210v2 (SHA-256 706249c4), Lemma 2 p. 4" }
  ]
  theorems := [
    Cslib.Quantum.agsp_exists_product_state_overlap_ge,
    Cslib.Quantum.agsp_top_schmidt_ge,
    Cslib.Quantum.norm_inner_sq_le_one_sub_schmidtTail
  ]
  corollaries := [
    Cslib.Quantum.agsp_schmidtTail_le,
    Cslib.Quantum.agsp_exists_rank_le_overlap,
    Cslib.Quantum.agsp_schmidtTail_pow_le,
    Cslib.Quantum.agsp_schmidtTail_pow_succ_le,
    Cslib.Quantum.detectability_power_is_agsp_of_width,
    Cslib.Quantum.detectability_power_is_agsp
  ]
  review := .recorded
  reviewNote := "Primary sources AradLandauVazirani2012 arXiv:1111.2970v2 (SHA-256 387e2860, \
    §II.B Fact II.1–II.2 p. 4, §III Definition III.1 and Lemma III.2 p. 6, Appendix proof of \
    Lemma III.3 p. 13) and AnshuAradVidick2016 arXiv:1602.01210v2 (SHA-256 706249c4, Lemma 2 \
    p. 4) inspected for locator recording; awaits independent non-author six-point source check."
  scope := "For any finite-dimensional bipartite Hilbert space on α × β and unit ground state Ω, \
    IsAGSP K Ω D Δ matches Definition III.1 directly (ground-space invariance K Ω = Ω, \
    orthogonal-complement preservation K(Ωᗮ) ⊆ Ωᗮ, shrinking ‖K φ‖ ≤ Δ ‖φ‖ on Ωᗮ, and state \
    Schmidt-rank multiplication SR(K φ) ≤ D · SR(φ)), parameterized by unsquared norm shrinking \
    factor Δ ≥ 0 so Δ² corresponds to the source's squared shrinking parameter Δ. \
    agsp_exists_product_state_overlap_ge states Lemma III.2 verbatim (D · Δ² ≤ 1/2 yields a unit \
    product state with overlap ≥ 1 / √(2 D)), and agsp_top_schmidt_ge proves the sharper bound \
    1 / D - Δ² ≤ λ₀. The corollaries record original single-step rank-D tail/overlap consequences \
    (agsp_schmidtTail_le, agsp_exists_rank_le_overlap), the exponential Schmidt-tail decay step \
    from the Appendix proof of Lemma III.3 (agsp_schmidtTail_pow_le, \
    agsp_schmidtTail_pow_succ_le), and the detectability-power AGSP instantiation \
    (detectability_power_is_agsp_of_width, detectability_power_is_agsp) combining \
    AnshuAradVidick2016 Lemma 2 (arXiv:1602.01210v2, p. 4) with Fact II.1; Lemma III.3's full \
    entanglement-entropy bound and the 1D area law (Theorem I.1) are not formalized here."
