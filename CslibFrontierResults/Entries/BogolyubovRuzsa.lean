/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Additive.BogolyubovRuzsa.AlmostPeriodicity
import CslibFrontier.Foundations.Combinatorics.Additive.BogolyubovRuzsa.LargeSpectrum
import CslibFrontier.Foundations.Combinatorics.Additive.BogolyubovRuzsa.Sifting

/-!
# Collected results: Bogolyubov-Ruzsa foundations (Croot-Sisask, Chang, and sifting)

Registers the four foundational additive-combinatorics results from `AlmostPeriodicity`,
`LargeSpectrum`, and `Sifting` (complementing the six modeling, Bogolyubov-Ruzsa, QPFR, and BSG
entries already registered in `CslibFrontierResults.Entries.BogolyubovRuzsaSanders`):

* Local/global `L^(2q)` and `L^2` Croot-Sisask almost-periodicity of convolutions in finite groups
  ([Sanders][Sanders2012], Lemmas 4.3 and A.3; [Lovett][Lovett2015], Lemma 4.2; historical credit
  to [Croot-Sisask][CrootSisask2010], Propositions 1.1, 1.3, 3.3 and Corollary 1.4);
* Sanders's iterated `k`-fold almost-periodicity and Lovett's near-invariant set lemma
  ([Sanders][Sanders2012], Propositions 4.1-4.2; [Lovett][Lovett2015], Lemma 4.1);
* Sharp characteristic-2 Chang large-spectrum dimension and annihilator codimension bounds
  ([Sanders][Sanders2012], Lemma A.4; [Lovett][Lovett2015], Theorem 5.1; originally Chang 2002);
* Weighted pigeonhole principle, exact counting sifting lemma in arbitrary abelian groups, and
  characteristic-2 exact-subspace density-increment corollaries (independent formulation crediting
  Kelley and Meka 2023, `arXiv:2302.05537v6`, Proposition 4.1, Lemma 4.2, and Remark 4.3).

All four entries use `review := .recorded` pending independent source review.

## References

* [E. Croot and O. Sisask, *A Probabilistic Technique for Finding Almost-Periods of Convolutions*,
  Geom. Funct. Anal. 20(6):1367-1396 (2010), arXiv:1003.2978v2][CrootSisask2010] (historical and
  background credit; paywalled journal edition not directly inspected).
* [T. Sanders, *On the Bogolyubov-Ruzsa lemma*, Analysis & PDE 5(3):627-655 (2012),
  arXiv:1011.0107v2][Sanders2012]
* [S. Lovett, *An Exposition of Sanders' Quasi-Polynomial Freiman-Ruzsa Theorem*, Theory of
  Computing, Graduate Surveys 6:1-14 (2015), gs006.pdf][Lovett2015]
* M.-C. Chang, *A polynomial bound in Freiman's theorem*, Duke Math. J. 113(3):399-419 (2002)
  (paywalled journal edition not directly inspected).
* Z. Kelley and R. Meka, *Strong Bounds for 3-Progressions*, Proc. 64th IEEE FOCS (2023),
  pp. 933-973, arXiv:2302.05537v6 (paywalled proceedings edition not directly inspected).
* Uses `CslibFrontierResults.Registry` (Christian Reitwiessner and Samuel Schlesinger) and
  registers theorems from `AlmostPeriodicity`, `LargeSpectrum`, and `Sifting` (Samuel
  Schlesinger), which transitively reuse `LpNorm` and `Expect` (Samuel Schlesinger and Vincent
  Liew), `PiFinset` (Anthropic, PBC, Aviv Bar Natan, and Samuel Schlesinger), `DiffRep` (Edward
  Lockhart and Samuel Schlesinger), `BalogSzemerediGowers` (Edward Lockhart), `Subspace` and
  `LevelWeight` (Vincent Liew), and `ZModSpace` / `DotProductOrthogonal` (Christian Reitwiessner
  and Samuel Schlesinger).
-/

open Cslib.Combinatorics.Additive

register_result "croot-sisask-lp-almost-periodicity" where
  title := "Croot-Sisask L^(2q) and L^2 almost-periodicity of convolutions in finite groups"
  topic := "combinatorics"
  sources := [
    { paper := Sanders2012,
      theorem := "Lemma 4.3 (Croot-Sisask) and Lemma A.3 (global F_2^n specialization)",
      locator := "arXiv:1011.0107v2 (SHA-256 11c8c48f), Section 4 Lemma 4.3 pp. 5-7 and \
        Appendix A Lemma A.3 p. 26" },
    { paper := Lovett2015,
      theorem := "Lemma 4.2 (global L^p almost-periodicity in F_2^n)",
      locator := "ToC GS 6 gs006.pdf (SHA-256 c5db04d1), Section 4 Lemma 4.2 pp. 8-10" }
  ]
  theorems := [
    BogolyubovRuzsa.croot_sisask_lp_almost_periodicity,
    BogolyubovRuzsa.croot_sisask_lp_almost_periodicity_global,
    BogolyubovRuzsa.croot_sisask_l2_almost_periodicity
  ]
  corollaries := [
    BogolyubovRuzsa.expect_piFinset_empConv_sub_convProb_pow_le,
    BogolyubovRuzsa.IsAlmostPeriodSet.lpNorm_nsmul_sub_le,
    BogolyubovRuzsa.IsAlmostPeriodSet.expect_abs_nsmul_sub_le
  ]
  review := .recorded
  scope := "Formalized over any finite (possibly non-abelian) additive group [AddGroup G] \
    [Fintype G] [DecidableEq G] for arbitrary real functions f : G -> R, even integer exponents \
    p = 2 * q (1 <= q), and any 0 < eps (without requiring eps < 1), using probability-normalized \
    Cslib.lpNorm and right convolution convProb S f y = E_{s in S} f (y - s). Following \
    Sanders2012 Lemma 4.3 via Rademacher symmetrization and Khintchine's inequality \
    (expect_piFinset_empConv_sub_convProb_pow_le), for nonempty S, T with #(S + T) <= K * #S the \
    local theorem produces a symmetric set 0 in X subset T - T of size \
    #X >= (1/2) * K^(-ceil(64 * q / eps^2)) * #T (explicit constant 64 replacing O(.) in \
    Sanders2012 Lemma 4.3) satisfying lpNorm (2*q) (convProb S f (. + x) - convProb S f) <= \
    eps * lpNorm (2*q) f for all x in X; croot_sisask_lp_almost_periodicity_global specializes \
    T = univ with density alpha > 0 (generalizing Lovett2015 Lemma 4.2's [0, 1]-valued f on \
    F_2^n to arbitrary f : G -> R, with explicit prefactor 1/2 including at alpha = 1 matching \
    Lovett2015 eq. (4.10) p. 10), croot_sisask_l2_almost_periodicity sets q = 1, and \
    IsAlmostPeriodSet.lpNorm_nsmul_sub_le / expect_abs_nsmul_sub_le telescope across m • X in \
    L^p and L^1. Deviations from cited sources: (1) Lean exposes symmetric 0 in X subset T - T \
    (retaining T_0 subset T with X = T_0 - T_0 internally in the proof) rather than Sanders2012 \
    Lemma 4.3's non-symmetric single right-translate containment exists t in T, X subset T t^-1; \
    (2) non-even real exponents p >= 1 (including 1 <= p < 2 in Lovett2015 Lemma 4.2 as well as \
    non-even p > 2) are not directly parameterized (for [0, 1]-valued f, 1 <= p < 2 is implied \
    by q = 1 and L^p monotonicity); (3) infinite discrete groups are out of scope. Historical \
    credit (kept out of sources): E. Croot and O. Sisask (CrootSisask2010, arXiv:1003.2978v2 \
    SHA-256 9f853746, Sec. 1.2 Prop. 1.1 & Prop. 1.3 p. 3, Cor. 1.4 p. 4, Sec. 3 Prop. 3.3 \
    pp. 12-13; paywalled GAFA 20(6):1367-1396 edition not directly inspected): Lean formalizes \
    Sanders's general-function quadratic-1/eps^2 Marcinkiewicz-Zygmund bound \
    (K^(-ceil(64 * q / eps^2)), giving ceil(64 / eps^2) at q = 1 with X subset T - T) rather \
    than CrootSisask2010's tighter explicit L^2 constant 9/eps^2 with exposed T_0 subset S \
    (T_0 T_0^-1) in Prop. 1.1 or linear-1/eps (50m/eps) hypergeometric indicator bounds in \
    Prop. 1.3, Cor. 1.4, and left-translate Prop. 3.3. Sanders2012 locators follow \
    arXiv:1011.0107v2 (public publisher PDF Analysis & PDE 5(3):627-655, SHA-256 6b8ad6d1: \
    Lemma 4.3 pp. 631-633, Lemma A.3 p. 651)."

register_result "sanders-iterated-almost-periodicity" where
  title := "Sanders iterated k-fold almost-periodicity and Lovett near-invariant sets"
  topic := "combinatorics"
  sources := [
    { paper := Sanders2012,
      theorem := "Proposition 4.1 and Proposition 4.2 (iterated k-fold almost-periodicity)",
      locator := "arXiv:1011.0107v2 (SHA-256 11c8c48f), Section 4 Props. 4.1-4.2 p. 5 and \
        proofs p. 7" },
    { paper := Lovett2015,
      theorem := "Lemma 4.1 (near-invariant set in F_2^n)",
      locator := "ToC GS 6 gs006.pdf (SHA-256 c5db04d1), Section 4 Lemma 4.1 pp. 7-9" }
  ]
  theorems := [
    BogolyubovRuzsa.sanders_iterated_almost_periodicity,
    BogolyubovRuzsa.sanders_prop_4_1,
    BogolyubovRuzsa.lovett_near_invariant_set
  ]
  corollaries := [
    BogolyubovRuzsa.IsNearInvariantSet.nsmul_subset_quad
  ]
  review := .recorded
  scope := "sanders_iterated_almost_periodicity and sanders_prop_4_1 hold over any finite \
    (possibly non-abelian) additive group [AddGroup G] [Finite G] [DecidableEq G] for all k : Nat \
    and 0 < eps (without requiring eps <= 1), using additive notation (-A) + A + S + (-S) for \
    Sanders's A^-1 A S S^-1. Explicit constants replace O(.): given #(A + S) <= K * #A and \
    #(T + S) <= L * #S, X subset (-T) + T satisfies #X >= (1/2) * \
    L^(-ceil(256 * max 1 ceil(log K) * k^2 / eps^2)) * #T, and sanders_prop_4_1 yields \
    k • X subset (-A) + A + S + (-S) with #X >= (1/2) * \
    K^(-(1024 * max 1 ceil(log K) * k^2 + 1)) * #(A + S). lovett_near_invariant_set holds over \
    any finite abelian group [AddCommGroup H] [Fintype H] [DecidableEq H] (generalizing \
    Lovett2015's F_2^n) for density alpha > 0, arbitrary t : Nat, and 0 < eta. Infinite discrete \
    groups are out of scope. Sanders2012 locators follow arXiv:1011.0107v2 (public publisher PDF \
    Analysis & PDE 5(3):627-655, SHA-256 6b8ad6d1: Props. 4.1-4.2 stated p. 631, proved p. 633)."

register_result "chang-large-spectrum-f2" where
  title := "Sharp Chang large-spectrum dimension and annihilator codimension bounds over F_2^n"
  topic := "combinatorics"
  sources := [
    { paper := Sanders2012,
      theorem := "Lemma A.4 (Chang's theorem in F_2^n)",
      locator := "arXiv:1011.0107v2 (SHA-256 11c8c48f), Appendix A Lemma A.4 p. 26" },
    { paper := Lovett2015,
      theorem := "Theorem 5.1 (Chang's theorem in F_2^n)",
      locator := "ToC GS 6 gs006.pdf (SHA-256 c5db04d1), Section 5 Theorem 5.1 p. 11" }
  ]
  theorems := [
    BogolyubovRuzsa.chang_finrank_span_largeSpec_le,
    BogolyubovRuzsa.chang_codim_orthogonal_largeSpec_le,
    BogolyubovRuzsa.chang_finrank_span_largeSpecBool_le
  ]
  corollaries := [
    BogolyubovRuzsa.chang_finrank_span_signed_le,
    BogolyubovRuzsa.sum_fourierCoeffZMod2_sq_le_of_linearIndependent_Icc,
    BogolyubovRuzsa.sum_fourierCoeffZMod2_sq_le_of_linearIndependent_abs_le_one,
    BogolyubovRuzsa.chang_subspace_rel_codim_le
  ]
  review := .recorded
  scope := "Specialized to finite characteristic-2 vector spaces (iota -> ZMod 2 and iota -> Bool \
    for [Fintype iota] [DecidableEq iota]); general finite abelian groups are out of scope. \
    largeSpecZMod2 A gamma is defined division-free and coincides with \
    {r | gamma <= |E_{a in A} (-1)^(r . a)|} for nonempty A. For every nonempty A of density \
    alpha = |A| / 2^|iota| and every gamma > 0, chang_finrank_span_largeSpec_le, \
    chang_codim_orthogonal_largeSpec_le, and chang_finrank_span_largeSpecBool_le prove \
    finrank(span(largeSpecZMod2 A gamma)) = codim(largeSpecZMod2 A gamma^perp) <= \
    2 * Real.log (alpha^-1) / gamma^2 (natural logarithm, strictly tighter for alpha < 1 than \
    Lovett2015 Theorem 5.1's base-2 8 * log_2(1/alpha) / gamma^2, with equality 0 = 0 at \
    alpha = 1, and removing O(.) in Sanders2012 Lemma A.4); \
    chang_finrank_span_signed_le extends to [-1, 1]-valued functions with bound \
    2 * Real.log (2 / E |f|) / gamma^2, and chang_subspace_rel_codim_le gives the sharp relative \
    subspace codimension bound 2 * Real.log (densSubspace W T)^-1 / eta^2. Sanders2012 locator \
    follows arXiv:1011.0107v2 (public publisher PDF Analysis & PDE 5(3):627-655, SHA-256 6b8ad6d1: \
    Lemma A.4 p. 652). Historical credit: M.-C. Chang, Duke Math. J. 113(3):399-419 (2002) \
    (paywalled journal edition not directly inspected)."

register_result "kelley-meka-counting-sifting" where
  title := "Weighted pigeonhole principle and counting sifting lemma in abelian groups"
  topic := "combinatorics"
  original := true
  sources := []
  theorems := [
    BogolyubovRuzsa.weighted_pigeonhole_le,
    BogolyubovRuzsa.weighted_pigeonhole_sq_pair,
    BogolyubovRuzsa.kelley_meka_sifting_counting
  ]
  corollaries := [
    BogolyubovRuzsa.sum_siftedSet_diffRep,
    BogolyubovRuzsa.sifting_extract_dense_heavy_subspace,
    BogolyubovRuzsa.subspace_density_increment_of_large_fourier_mass,
    BogolyubovRuzsa.exists_subspace_density_increment_or_property
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := [] because no \
    KelleyMeka2023 bibliography key is present in references.bib / bib/bogolyubov-ruzsa.bib) \
    crediting Z. Kelley and R. Meka, Strong Bounds for 3-Progressions, Proc. 64th IEEE FOCS \
    (2023), pp. 933-973, arXiv:2302.05537v6 (SHA-256 9379ea85; Section 4.1 Prop. 4.1 p. 18, \
    Lemma 4.2 pp. 18-20, Remark 4.3 pp. 20-21; paywalled FOCS 2023 proceedings edition not \
    directly inspected). weighted_pigeonhole_le formalizes Proposition 4.1(i) (nonnegative \
    weights w with positive sum yield s with 0 < w s and f s <= (sum w * f) / (sum w)), and \
    weighted_pigeonhole_sq_pair packages the tau = 1/2 quadratic two-condition consequence of \
    Proposition 4.1(iii) used in Lemma 4.2's proof (p. 20); general Proposition 4.1(ii)-(iii) \
    are not separately stated. kelley_meka_sifting_counting holds in any abelian group \
    [AddCommGroup G] [DecidableEq G] (not necessarily finite) for any nonempty finite \
    A : Finset G, any m : Nat (k = m + 1 >= 1, generalizing k >= 2 to include k = 1), and any \
    f : G -> R nonnegative on A - A, producing s : Fin m -> G with s i in A - A and \
    A' = siftedSet A s nonempty satisfying \
    |A'| >= (1/2) * (sum_{x in A - A} R_A^-(x)^(m+1)) / |A|^(m+1) and \
    E_{a, b in A'} f (a - b) <= 2 * (sum R_A^-(x)^(m+1) * f x) / (sum R_A^-(x)^(m+1)). \
    The F_2^iota corollaries (sifting_extract_dense_heavy_subspace, \
    subspace_density_increment_of_large_fourier_mass, \
    exists_subspace_density_increment_or_property) are library-native characteristic-2 \
    exact-subspace engines rather than Kelley-Meka's general Bohr-set sifting."
