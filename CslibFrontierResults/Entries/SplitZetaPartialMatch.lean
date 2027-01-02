/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch

/-!
# Collected results: Yates `#OV` and split-ternary-zeta `#PartialMatch` on the word RAM
-/

register_result "sharp-ov-yates-wordram" where
  title := "Subquadratic #OV for d ≤ c log₂ N (c < 2) via binary Yates zeta transform on the \
    word RAM"
  topic := "fine-grained complexity"
  sources := [
    { paper := BjorklundHusfeldtKaskiKoivisto2007,
      theorem := "Section 2.2, eqs. (5) and (7) (O(n 2^n) fast Möbius/zeta transform on the \
        subset lattice applied here to #OV)",
      locator := "arXiv:cs/0611101v1 (21 Nov 2006, SHA-256 13ce0933), §1.3 p. 3 and §2.2 p. 4" }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpOV_zeta_program,
    Cslib.Algorithms.WordRAM.OrthogonalVectors.sharpOV_zeta_time_le_rpow
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 29f78f06d8 (not human review; re-verified after #14522 OVInstance/encOV \
    and #14252 submodule split). Checked sharpOV, OVFitsWidth, ovInputFits, \
    exists_sharpOV_zeta_program, and sharpOV_zeta_time_le_rpow against \
    BjorklundHusfeldtKaskiKoivisto2007 arXiv:cs/0611101v1 (21 Nov 2006, \
    https://arxiv.org/pdf/cs/0611101, 12 pp., SHA-256 13ce0933, §1.3 p. 3 & §2.2 eqs. (5),(7) \
    p. 4). Methodological RAM dynamic-programming attribution Williams2014 (§4.1 Lemma 4.2 \
    Proof 1, https://people.csail.mit.edu/rrw/acc-lbs.pdf, 32 pp., SHA-256 e37dffc3, pp. 14–15; \
    Lemma 4.2 itself is SYM+ circuit evaluation and is not proved here) is cited in scope rather \
    than sources. STOC 2007 publisher pagination not inspected."
  scope := "Width-blind deterministic Basis.standard Word-RAM solver (¬ReadsWidth, IsRandFree) \
    for per-query orthogonal-vector counting (#OV), reusing the binary Yates subset-zeta \
    butterfly from CslibFrontier.Algorithms.WordRAM.Yates (pow2Prog, natZetaAtProg). On \
    p : OVInstance with A = p.left, B = p.right, and d = OV.dim p, sharpOV outputs the list of \
    per-query counts (List ℕ of length |B|, each ≤ |A|, counted with list multiplicity in A) \
    rather than a single total pair count. BjorklundHusfeldtKaskiKoivisto2007 §2.2 eqs. (5) and \
    (7) (with Williams2014 §4.1 Lemma 4.2 Proof 1 for RAM-model bookkeeping) supply the \
    O(d 2 ^ d) subset-lattice fast Möbius/zeta transform rather than a #OV algorithm directly; \
    this module applies that engine to #OV via frequency scatter, subset-zeta, and complement \
    lookup. Runs in O((|A| + |B| + 2 ^ d) * (d + 1)) instructions on encodeOVFlat under \
    OVFitsWidth; setting N = |A| + |B| + 2, sharpOV_zeta_time_le_rpow gives \
    O((d + 1) * N ^ max 1 c) (valid at d = 0) whenever d ≤ c * log₂ N, which is strictly \
    subquadratic for c < 2."

register_result "split-ternary-zeta-partial-match-wordram" where
  title := "Split-ternary-zeta subquadratic #PartialMatch for d ≤ c log₂ N (c < log₃ 6) on the \
    word RAM"
  topic := "fine-grained complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Algorithms.WordRAM.OrthogonalVectors.sharpPartialMatch_eq_sharpOV_pmToOV,
    Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_computableInO_pmToOV,
    Cslib.Algorithms.WordRAM.OrthogonalVectors.splitZeta_optimal_time_le_rpow,
    Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpPartialMatch_splitZeta_program,
    Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpPartialMatch_subquad_program
  ]
  corollaries := [
    Cslib.Algorithms.WordRAM.OrthogonalVectors.splitZeta_exponent_lt_two
  ]
  review := .agentReviewed
  reviewNote := "Independent agent statement and definition audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 29f78f06d8 (not human review; re-verified after #14522 OVInstance/encOV \
    and #14252 submodule split). Library-original entry (original := true, sources := []); \
    verified MatchesWildcard, sharpPartialMatch, pmToOV, optimalSplitDim, AutoFitsWidth, \
    autoInputFits, all five primary theorems, and corollary splitZeta_exponent_lt_two in \
    SplitZetaPartialMatch/{Basic,Program}.lean for soundness, non-vacuity, and scope honesty."
  scope := "Elementary meet-in-the-middle / split-ternary-zeta extension of binary Yates \
    (not the Chan-Williams polynomial method) computing per-query wildcard match counts \
    sharpPartialMatch (returning List ℕ of length |queries|, each ≤ |db|, counted with list \
    multiplicity in I.db). Using effective dimension d = pmEffectiveDim I = max I.dim \
    (pmDataDim I), it splits coordinates into d₁ ternary-zeta dimensions (caller-chosen \
    min splitDim d on encodeFlat under FitsWidth, or autonomous d₁ = I.optimalSplitDim = \
    min d ⌊log₃ (max 1 |queries|)⌋ on encodeAutoFlat under AutoFitsWidth) and d₂ = d - d₁ \
    query-expansion dimensions on a width-blind deterministic Basis.standard Word-RAM \
    (¬ReadsWidth, IsRandFree), achieving strictly subquadratic time \
    O((d + 2) * N ^ max 1 (1 + c - log₃ 2)) whenever d ≤ c * log₂ N with c < log₃ 6 ≈ 1.6309 \
    (where N = |db| + |queries| + 2). Also proves exactness \
    (sharpPartialMatch_eq_sharpOV_pmToOV) and a MultiTapeTM (ComputableInOWithOutput) complexity \
    bound (exists_computableInO_pmToOV) for the 2 * pmDataDim I-coordinate #PartialMatch-to-#OV \
    reduction pmToOV on encPartialMatchInstance → encOV in time and output-inclusive space \
    O(|encPartialMatchInstance I| + (|db| + |queries| + 1) * (pmDataDim I + 1) ^ e) for some \
    e : ℕ (polynomial in pmDataDim I, not linear-time and not a Word-RAM reduction)."
