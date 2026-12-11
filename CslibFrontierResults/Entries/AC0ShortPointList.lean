/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.Decomposition
import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.LowerBound
import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.MassTransfer
import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.TrilinearHardness

/-! # Short point lists for CNFs and super-parity AC⁰ circuit lower bounds -/

register_result "li-zhong-cnf-short-point-list-partition" where
  title := "Short point-list partition of bounded-width CNFs"
  topic := "circuit complexity"
  sources := [
    { paper := LiZhong2026,
      theorem := "Section 1.2 Theorem 1.4 and Section 2 Theorem 2.1 (quantitative point-list \
        partition)",
      locator := "arXiv:2610.27127v1 (19 Oct 2026, SHA-256 16643c0c), §1.2 Theorem 1.4 printed \
        p. 4 (PDF p. 6) and §2 Theorem 2.1 printed pp. 6–7 (PDF pp. 8–9)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.AC0ShortPointList.exists_pointList_partition,
    Cslib.Circuits.Boolean.AC0ShortPointList.exists_pointList_partition_eps
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 6234d7e3c2 (not human review). Checked widthClosure, \
    exists_pointList_partition, and exists_pointList_partition_eps against LiZhong2026 \
    arXiv:2610.27127v1 (19 Oct 2026, https://arxiv.org/pdf/2610.27127, 29 pp., \
    SHA-256 16643c0c): §1.2 Theorem 1.4 (printed p. 4 / PDF p. 6) and §2 Theorem 2.1 (printed \
    pp. 6–7 / PDF pp. 8–9); ECCC TR26-261 pagination not inspected separately."
  scope := "For every natural m, b, integer C ≥ 1, and width-b CNF H on Fin m, the satisfying \
    assignments of H partition into at most ∑_{j ≤ ⌊m / C⌋} C(m, j) · 2^j pairwise-disjoint \
    width-b closures widthClosure b (A i), where each list A i consists of satisfying \
    assignments of H with 1 ≤ |A i| ≤ 2^(C * b) * (b * (Nat.log 2 (2 * m + 1) + 1) + 1) \
    (matching the explicit binomial-sum leaf bound in the proof of Theorem 2.1, printed p. 6 / \
    PDF p. 8, with Nat.log 2 in place of ln). In the ε-parameterized corollary matching \
    Theorem 1.4, for every ε > 0 there exists K > 0 such that for all m ≥ 1 and b, every \
    width-b CNF partitions into at most 2^(ε * m) closures with \
    |A i| ≤ 2^(K * b) * Real.log (m + 2)."

register_result "chukhin-li-mihajlin-zhong-cnf-mass-transfer" where
  title := "Expected bounded-width CNF mass under random restrictions"
  topic := "circuit complexity"
  sources := [
    { paper := LiZhong2026,
      theorem := "Section 3, Lemma 3.1 (expected bounded-width CNF mass under random restrictions, \
        crediting Chukhin)",
      locator := "arXiv:2610.27127v1 (19 Oct 2026, SHA-256 16643c0c), §3 Lemma 3.1 printed \
        pp. 7–8 (PDF pp. 9–10)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.AC0ShortPointList.expect_cnfMass_restrict_le_one,
    Cslib.Circuits.Boolean.AC0ShortPointList.expect_cnfMass_restrict_le_one_of_le
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 652fafb887 (not human review). Checked cnfInd, cnfMass (ℝ≥0∞ infimum \
    after #14293, returning ⊤ when unrepresentable and finite under 1 ≤ b), \
    expect_cnfMass_restrict_le_one, and expect_cnfMass_restrict_le_one_of_le against LiZhong2026 \
    arXiv:2610.27127v1 (19 Oct 2026, https://arxiv.org/pdf/2610.27127, 29 pp., SHA-256 16643c0c), \
    §3 Lemma 3.1 (printed pp. 7–8 / PDF pp. 9–10). Original ECCC report Chukhin2026 (TR26-248) \
    was unreachable in this pass and is credited in scope rather than sources."
  scope := "For every width-k CNF H on Fin m, b ≥ 1, and p ∈ [0, 1) satisfying \
    ∑_{b < j ≤ k} C(k, j) · (2p / (1 - p))^j ≤ 1 (in particular, 1 ≤ b ≤ k and \
    p ≤ b / (64 * k)), the expected ℝ≥0∞-valued signed width-b CNF mass cnfMass b of the \
    restricted indicator cnfInd (H.restrictBy ρ) under the product distribution rpWeight p is at \
    most 1, with no dependence on the number of clauses in H (originating in Chukhin2026 ECCC \
    TR26-248, reproved verbatim in LiZhong2026 §3 Lemma 3.1)."

register_result "li-zhong-goldreich-tal-trilinear-cnf-correlation" where
  title := "Simultaneous bounded-width CNF correlation bound for the Goldreich–Tal trilinear form"
  topic := "circuit complexity"
  sources := [
    { paper := LiZhong2026,
      theorem := "Appendix D.1, simultaneous width-b CNF correlation step in proof of \
        Proposition D.1",
      locator := "arXiv:2610.27127v1 (19 Oct 2026, SHA-256 16643c0c), Appendix D.1 eqs. \
        (D.1)–(D.2) printed p. 23 (PDF p. 25) and Proposition D.1 printed p. 24 (PDF p. 26)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.AC0ShortPointList.exists_bad_z_widthCNF_le
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 6234d7e3c2 (not human review). Checked trilinearSum, diffMult, freeX, \
    freeY, trilinearCorr, and exists_bad_z_widthCNF_le against LiZhong2026 arXiv:2610.27127v1 \
    (19 Oct 2026, https://arxiv.org/pdf/2610.27127, 29 pp., SHA-256 16643c0c), Appendix D.1 \
    eqs. (D.1)–(D.2) (printed p. 23 / PDF p. 25) and Proposition D.1 (printed p. 24 / PDF \
    p. 26). GoldreichTal2018 (paywalled/unreachable; origin of the Toeplitz trilinear form) is \
    credited in scope rather than sources."
  scope := "Fixed-restriction simultaneous union-bound correlation step of LiZhong2026 Appendix \
    D.1 Proposition D.1 for the 𝔽₂-trilinear form T_a(x, y, z) = ∑_{i, j < a} z_{i + j} x_i y_j \
    (mod 2) (historically GoldreichTal2018): under any restriction ρ on Fin (2 * a) leaving free \
    sets freeX ρ and freeY ρ of size at least r ≥ 16 with |ρ.free| ≤ 6 * r, 1 ≤ t, 4 * t ≤ r, \
    and difference multiplicity diffMult (freeY ρ) Δ ≤ D with t * D ≤ |freeY ρ|, all z outside a \
    bad subset of fraction at most 2^(mFree * L) * (t + 1) * 2^(-t * r / 8) satisfy \
    |trilinearCorr ρ z (cnfInd (H.restrictBy ρ))| ≤ 2^(-r / 30) simultaneously for every \
    width-b CNF H on Fin (2 * a) (using C = 1000 and threshold 2^(-r / 30) in place of Appendix \
    D.1's sumset condition |B + T_y| ≥ |B||T_y| / 2, C = 2048, and 2^(-m / 32))."

register_result "li-zhong-ac0-goldreich-tal-lower-bound" where
  title := "Super-parity AC⁰ size lower bound for the Goldreich–Tal trilinear form"
  topic := "circuit complexity"
  sources := [
    { paper := LiZhong2026,
      theorem := "Section 1.1 Theorem 1.1(2) (2^(Ω_d((n log n)^(1/(d-1)))) AC⁰ lower bound for \
        the Goldreich–Tal trilinear function)",
      locator := "arXiv:2610.27127v1 (19 Oct 2026, SHA-256 16643c0c), §1.1 Theorem 1.1(2) printed \
        p. 2 (PDF p. 4) and proof in Appendix D.1 printed pp. 23–24 (PDF pp. 25–26)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.AC0ShortPointList.exists_two_rpow_le_size_goldreichTal_depthWith,
    Cslib.Circuits.Boolean.AC0ShortPointList.exists_two_rpow_le_size_goldreichTal_depth,
    Cslib.Circuits.Boolean.AC0ShortPointList.goldreichTal_notMem_AC0
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 6234d7e3c2 (not human review). Checked goldreichTal, \
    exists_two_rpow_le_size_goldreichTal_depthWith, exists_two_rpow_le_size_goldreichTal_depth, \
    and goldreichTal_notMem_AC0 against LiZhong2026 arXiv:2610.27127v1 (19 Oct 2026, \
    https://arxiv.org/pdf/2610.27127, 29 pp., SHA-256 16643c0c), §1.1 Theorem 1.1(2) (printed \
    p. 2 / PDF p. 4) and Appendix D.1 (printed pp. 23–24 / PDF pp. 25–26). Chukhin2026 (ECCC \
    TR26-248, unreachable) and GoldreichTal2018 (paywalled/unreachable) are credited in scope."
  scope := "For every constant depth d ≥ 3, there exists c > 0 such that for all sufficiently \
    large n, every unbounded fan-in Boolean circuit over Unbounded.signature of AND/OR-depth \
    depthWith Unbounded.andOrCost ≤ d (negations free) or standard depth ≤ d computing the \
    explicit Goldreich–Tal trilinear function goldreichTal n has size at least \
    2^(c * (n * log n)^(1 / (d - 1))), beating Håstad's 2^(Ω(n^(1 / (d - 1)))) parity lower \
    bound and placing Language.ofSlices goldreichTal outside AC0 (parallel breakthrough \
    Chukhin2026; trilinear form GoldreichTal2018). LiZhong2026 Theorem 1.1(2) packs T_a(x, y, z) \
    on 4a - 1 input bits (z_{i+j} for i + j ≤ 2a - 2), whereas goldreichTal n sets a = n / 4 and \
    slices 4a bits with z : BitString (2 * a) (ignoring z_{2a-1} and n % 4 trailing padding bits, \
    equivalent up to fixing unused coordinates)."
