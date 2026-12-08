/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Quantum.LiebRobinson

/-!
# Collected results: Lieb–Robinson commutator bounds and BHV local-evolution truncation
-/

register_result "lieb-robinson-commutator-bound" where
  title := "Finite-range Lieb–Robinson commutator bound for local qudit Hamiltonians on \
    bounded-degree graphs"
  topic := "quantum information"
  sources := [
    { paper := NachtergaeleSims2006,
      theorem := "Theorem 1 and Eq. (6)",
      locator := "arXiv:math-ph/0506030v3 (SHA-256 c6af8d70), Section 2 Theorem 1 pp. 2–3, \
        Eqs. (2)–(6), and Section 3.1 pp. 5–6" },
    { paper := BravyiHastingsVerstraete2006,
      theorem := "Lieb–Robinson commutator bound and Endnote [11]",
      locator := "arXiv:quant-ph/0603121v1 (SHA-256 06a2512c), p. 2 and Endnote [11] p. 4" }
  ]
  theorems := [
    Cslib.Quantum.lieb_robinson_commutator_bound,
    Cslib.Quantum.lieb_robinson_commutator_bound_right
  ]
  review := .recorded
  reviewNote := "Primary-source locators verified by authoring pass against \
    NachtergaeleSims2006 arXiv:math-ph/0506030v3 (SHA-256 c6af8d70) and \
    BravyiHastingsVerstraete2006 arXiv:quant-ph/0603121v1 (SHA-256 06a2512c); CMP 265(1), \
    PRL 97(5), and historical origin LiebRobinson1972 (CMP 28(3):251–257) were not inspected \
    locally. Independent non-author 6-point statement-and-definition check by agent \
    up-rev-12180-r3 (not human review; primary-source PDFs not inspected in that pass) at \
    https://github.com/cslib-community/cslib-frontier/pull/12180#issuecomment-7494562124; \
    awaiting independent non-author verification of the pinned PDF locators."
  scope := "Continuous-time Heisenberg evolution τ_t(A) = e^{i t H} A e^{-i t H} (heisenbergEvol) \
    under a finite-range Hermitian LocalInteraction G q r J N_site on n q-level qudits over a \
    finite simple graph G : SimpleGraph (Fin n) of maximum degree at most Δ, with operator norm \
    l2OpNorm. For observables A supported on X and B supported on Y with L ≤ setEdist G X Y, \
    decay rate μ ≥ 0, and arbitrary real time t (positive or negative), proves \
    ‖[τ_t(A), B]‖ ≤ 2 ‖A‖ ‖B‖ |X| exp(v_LR |t| - μ L) (lieb_robinson_commutator_bound) and the \
    symmetric |Y|-factor bound (lieb_robinson_commutator_bound_right) with explicit velocity \
    v_LR = 2 J (Δ + 1)^r N_site e^{μ r} (historically crediting LiebRobinson1972, paywalled). \
    Specialized to time-independent finite-range graph interactions rather than general \
    exponentially decaying infinite-volume B_λ interactions (NachtergaeleSims2006) or \
    time-dependent Hamiltonians (BravyiHastingsVerstraete2006)."

register_result "bhv-local-evolution-truncation" where
  title := "Bravyi–Hastings–Verstraete local-evolution truncation bound for Heisenberg dynamics"
  topic := "quantum information"
  sources := [
    { paper := BravyiHastingsVerstraete2006,
      theorem := "Eq. (2) (local light-cone approximation of time-evolved observables)",
      locator := "arXiv:quant-ph/0603121v1 (SHA-256 06a2512c), pp. 2–3, Eq. (2)" }
  ]
  theorems := [
    Cslib.Quantum.bhv_local_evolution_truncation
  ]
  review := .recorded
  reviewNote := "Primary-source locator verified by authoring pass against \
    BravyiHastingsVerstraete2006 arXiv:quant-ph/0603121v1 (SHA-256 06a2512c, pp. 2–3 Eq. (2)); \
    PRL 97(5) journal pagination was not inspected locally. Independent non-author 6-point \
    statement-and-definition check by agent up-rev-12180-r3 (not human review; primary-source \
    PDFs not inspected in that pass) at \
    https://github.com/cslib-community/cslib-frontier/pull/12180#issuecomment-7494562124; \
    awaiting independent non-author verification of the pinned PDF locator."
  scope := "For any finite-range Hermitian LocalInteraction G q r J N_site on a finite simple \
    graph G of maximum degree at most Δ, observable A supported on X, ball radius ℓ : ℕ, \
    decay rate μ ≥ 0, and real time t, proves ‖τ_t(A) - τ_t^{loc}(A)‖ ≤ \
    ‖A‖ |X| exp(v_BHV |t| - μ ℓ), where τ_t^{loc} evolves under the restricted interaction \
    H.restrict (graphBall G X ℓ) and v_BHV = 2 J (Δ + 1)^r N_site e^{μ r} (1 + e^{μ r}). \
    Approximates τ_t(A) directly by truncated-Hamiltonian Heisenberg evolution via Duhamel \
    interpolation rather than by Haar-averaging / partial trace outside distance ℓ as in \
    BravyiHastingsVerstraete2006 Eq. (2)."
