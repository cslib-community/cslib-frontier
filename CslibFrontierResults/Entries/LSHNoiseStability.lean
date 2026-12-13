/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.LocalitySensitiveHash.NoiseStability

/-! # Multi-bucket noise-stability inequalities for locality-sensitive hashing -/

register_result "lsh-multibucket-noise-stability-log-convexity" where
  title := "Log-convexity of multi-bucket noise stability for locality-sensitive hashing"
  topic := "probability"
  sources := [
    { paper := ODonnellWuZhou2014,
      theorem := "§3.1 Propositions 3.3–3.4 and §3.2 Theorem 3.5 / Corollary 3.6",
      locator := "arXiv:0912.0250v1 (preprint), pp. 3–5" }
  ]
  theorems := [
    Cslib.Probability.correlatedCollisionProb_le_rpow,
    Cslib.Probability.avgCorrelatedCollisionProb_le_rpow
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a (not human \
    review). Verified open-access preprint arXiv:0912.0250v1 for ODonnellWuZhou2014 (SHA-256 \
    5876064f, §3.1 Defs. 4–7 & Props. 3.3–3.4 pp. 3–4, §3.2 Thm. 3.5 & Cor. 3.6 p. 5). \
    Paywalled ACM ToCT 6(1):5:1–5:13 (2014) is unverified. Non-vacuity and tightness witnesses \
    verified in CslibFrontierTests/Probability/LocalitySensitiveHash/NoiseStability.lean."
  scope := "For any deterministic hash h : (ι → Bool) → Y and any randomized keyed hash family \
    (seed : PMF κ, hash : κ → (ι → Bool) → Y) over the Boolean hypercube ι → Bool, and any \
    0 < ρ₂ < 1 with ρ₂ ≤ ρ₁ ≤ 1, proves avgCorrelatedCollisionProb seed hash ρ₁ ≤ \
    (avgCorrelatedCollisionProb seed hash ρ₂) ^ (log ρ₁ / log ρ₂) (and the deterministic \
    version) via Fourier expansion and concavity of t ↦ t ^ θ."

register_result "lsh-multibucket-hypercontractive-collision-bound" where
  title := "Hypercontractive multi-bucket LSH collision bound at ρ₂ = 0"
  topic := "probability"
  sources := [
    { paper := MotwaniNaorPanigrahy2007,
      theorem := "§2 Eq. (3), Lemma 2.4, and Proposition 2.1 (hypercontractive multi-bucket \
        bound)",
      locator := "arXiv:cs/0510088v2 (preprint), pp. 3–5" },
    { paper := ODonnellWuZhou2014,
      theorem := "§3.1 Definitions 4–6 and Propositions 3.3–3.4 (noise-operator bucket \
        formulation)",
      locator := "arXiv:0912.0250v1 (preprint), pp. 3–4" },
    { paper := ODonnell2014,
      theorem := "(p, 2)-Hypercontractivity Theorem (Stab_ρ[f] ≤ ‖f‖_{1+ρ}²)",
      locator := "arXiv:2105.10386v1 (May 2021 edition), §9.1 p. 248" }
  ]
  theorems := [
    Cslib.Probability.correlatedCollisionProb_le_zero_rpow,
    Cslib.Probability.avgCorrelatedCollisionProb_le_zero_rpow
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a (not human \
    review). Verified open-access sources: arXiv:cs/0510088v2 for MotwaniNaorPanigrahy2007 \
    (SHA-256 d18dcd9d, §2 pp. 3–5), arXiv:0912.0250v1 for ODonnellWuZhou2014 (SHA-256 \
    5876064f, §3.1 pp. 3–4), and arXiv:2105.10386v1 for ODonnell2014 (SHA-256 624b3357, §9.1 \
    p. 248). Paywalled SIDMA 21(4):930–935, ACM ToCT 6(1):5:1–5:13, and CUP 2014 pagination are \
    unverified. Non-vacuity witnesses verified in \
    CslibFrontierTests/Probability/LocalitySensitiveHash/NoiseStability.lean."
  scope := "For any deterministic hash h : (ι → Bool) → Y and any randomized keyed hash family \
    (seed : PMF κ, hash : κ → (ι → Bool) → Y) over the Boolean hypercube ι → Bool, and any \
    0 ≤ ρ ≤ 1, proves avgCorrelatedCollisionProb seed hash ρ ≤ \
    (avgCorrelatedCollisionProb seed hash 0) ^ ((1 - ρ) / (1 + ρ)) (and the deterministic \
    version) via (1 + ρ, 2)-hypercontractivity on each bucket indicator and concavity of \
    t ↦ t ^ θ (adapted from Motwani–Naor–Panigrahy's odd-step Hamming random walks to the \
    ρ-correlated noise operator T_ρ)."
