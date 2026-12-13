/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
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
      theorem := "Section 2, Eq. (6) (explicit Lieb–Robinson commutator norm bound, derived from \
        Theorem 1)",
      locator := "arXiv:math-ph/0506030v3 (2 Sep 2005, SHA-256 c6af8d70), §2 Eq. (6), p. 3" },
    { paper := BravyiHastingsVerstraete2006,
      theorem := "Lieb–Robinson commutator bound and Endnote [11]",
      locator := "arXiv:quant-ph/0603121v1 (14 Mar 2006, SHA-256 06a2512c), p. 2 and Endnote [11] \
        p. 4" }
  ]
  theorems := [
    Cslib.Quantum.lieb_robinson_commutator_bound,
    Cslib.Quantum.lieb_robinson_commutator_bound_right
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 6234d7e3c2 (not human review). Checked LocalInteraction, heisenbergEvol, \
    IsSupportedOn, setEdist, lrVelocity, lieb_robinson_commutator_bound, and \
    lieb_robinson_commutator_bound_right against NachtergaeleSims2006 arXiv:math-ph/0506030v3 \
    (2 Sep 2005, https://arxiv.org/pdf/math-ph/0506030, 12 pp., SHA-256 c6af8d70, §2 Eq. (6) \
    p. 3) and BravyiHastingsVerstraete2006 \
    arXiv:quant-ph/0603121v1 (14 Mar 2006, https://arxiv.org/pdf/quant-ph/0603121, 5 pp., \
    SHA-256 06a2512c, p. 2 & Endnote [11] p. 4); extends prior PR #12180 statement check \
    (https://github.com/cslib-community/cslib-frontier/pull/12180#issuecomment-7494562124). \
    Publisher CMP 265(1), PRL 97(5), and historical origin LiebRobinson1972 (CMP 28(3)) were not \
    inspected."
  scope := "Continuous-time Heisenberg evolution τ_t(A) = e^{i t H} A e^{-i t H} (heisenbergEvol) \
    under a finite-range Hermitian LocalInteraction G q r J N_site on n q-level qudits over a \
    finite simple graph G : SimpleGraph (Fin n) of maximum degree at most Δ, with operator norm \
    l2OpNorm. For observables A supported on X and B supported on Y with L ≤ setEdist G X Y, \
    decay rate μ ≥ 0, and arbitrary real time t (positive or negative), proves \
    ‖[τ_t(A), B]‖ ≤ 2 ‖A‖ ‖B‖ |X| exp(v_LR |t| - μ L) (lieb_robinson_commutator_bound) and the \
    symmetric |Y|-factor bound (lieb_robinson_commutator_bound_right) with explicit velocity \
    v_LR = 2 J (Δ + 1)^r N_site e^{μ r} (historically crediting LiebRobinson1972, paywalled). \
    Specialized to time-independent finite-range graph interactions rather than general \
    exponentially decaying infinite-volume B_λ interactions or the supremum-form Theorem 1 / \
    Eqs. (4)–(5) of NachtergaeleSims2006, or time-dependent Hamiltonians \
    (BravyiHastingsVerstraete2006)."

register_result "bhv-local-evolution-truncation" where
  title := "Bravyi–Hastings–Verstraete local-evolution truncation bound for Heisenberg dynamics"
  topic := "quantum information"
  sources := [
    { paper := BravyiHastingsVerstraete2006,
      theorem := "Eq. (2) (local light-cone approximation of time-evolved observables)",
      locator := "arXiv:quant-ph/0603121v1 (14 Mar 2006, SHA-256 06a2512c), pp. 2–3, Eq. (2)" }
  ]
  theorems := [
    Cslib.Quantum.bhv_local_evolution_truncation
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 6234d7e3c2 (not human review). Checked LocalInteraction.restrict, \
    graphBall, bhvVelocity, and bhv_local_evolution_truncation against \
    BravyiHastingsVerstraete2006 arXiv:quant-ph/0603121v1 (14 Mar 2006, \
    https://arxiv.org/pdf/quant-ph/0603121, 5 pp., SHA-256 06a2512c, pp. 2–3 Eq. (2)); extends \
    prior PR #12180 statement check \
    (https://github.com/cslib-community/cslib-frontier/pull/12180#issuecomment-7494562124). PRL \
    97(5) journal pagination not inspected."
  scope := "For any finite-range Hermitian LocalInteraction G q r J N_site on a finite simple \
    graph G of maximum degree at most Δ, observable A supported on X, ball radius ℓ : ℕ, \
    decay rate μ ≥ 0, and real time t, proves ‖τ_t(A) - τ_t^{loc}(A)‖ ≤ \
    ‖A‖ |X| exp(v_BHV |t| - μ ℓ), where τ_t^{loc} evolves under the restricted interaction \
    H.restrict (graphBall G X ℓ) and v_BHV = 2 J (Δ + 1)^(2 r) N_site e^{μ r}. \
    Approximates τ_t(A) directly by truncated-Hamiltonian Heisenberg evolution via Duhamel \
    interpolation rather than by Haar-averaging / partial trace outside distance ℓ as in \
    BravyiHastingsVerstraete2006 Eq. (2)."
