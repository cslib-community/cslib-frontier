/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.AlgebraicGeometry.SmoothLogResidue
import CslibFrontier.Foundations.RingTheory.KaehlerForms.Basic
import CslibFrontier.Foundations.RingTheory.KaehlerForms.CompositeValuation
import CslibFrontier.Foundations.RingTheory.KaehlerForms.Logarithmic
import CslibFrontier.Foundations.RingTheory.KaehlerForms.LogPoles
import CslibFrontier.Foundations.RingTheory.KaehlerForms.PoincareResidue

/-!
# Collected results: logarithmic differentials, Poincare residues, and composite valuations

Registers the Track B algebraic-geometry and commutative-algebra foundations under
`CslibFrontier.Foundations.RingTheory.KaehlerForms` and
`CslibFrontier.Foundations.AlgebraicGeometry.SmoothLogResidue` (citing
`bib/logarithmic-differentials.bib` and `references.bib`), building on `ExteriorPower/Contraction`
and `ExteriorPower/Determinant` (Abdulrahman Diaa, with additions by Samuel Schlesinger) and
`AlgebraicIndependent/Jacobian` (Samuel Schlesinger).

Stacks Project Lemma 10.157.6 (Tag 031T) (`height_eq_one_of_isAssociatedPrime_quotient_span` and
`bot_eq_iInf_height_one_localization`) is already registered in
`CslibFrontierResults/Entries/SmoothLogResidue.lean` and is omitted from the primary theorem lists
below to avoid duplicates.
-/

open Cslib.ForMathlib.KaehlerForms

register_result "kaehler-forms-localization" where
  title := "Exterior Kahler forms: localization compatibility"
  topic := "algebraic complexity"
  sources := [
    { paper := StacksProject,
      theorem := "Lemma 10.131.8 (Tag 00RT), second part (extended to d-th exterior powers)",
      locator := "Algebra, Section 10.131, Tag 00RT \
        (https://stacks.math.columbia.edu/tag/00RT)" }
  ]
  theorems := [
    DiffForm.isLocalizedModule_mapLinear
  ]
  review := .recorded
  reviewNote := "Recorded from Stacks Project Tag 00RT inspected 2026-12-30; awaits independent \
    six-point primary-source check (not human-reviewed)."
  scope := "Over any commutative algebra A / R and multiplicative submonoid S : Submonoid A with \
    [IsLocalization S B], proves IsLocalizedModule S (DiffForm.mapLinear R A B d) for every \
    d : Nat, i.e., S^{-1} (exteriorPower A d Omega[A/R]) ~= exteriorPower B d Omega[B/R]. At \
    d = 1 this recovers the second statement of Stacks Project Lemma 10.131.8 (Tag 00RT) \
    (S^{-1} Omega_{A/R} = Omega_{S^{-1}A/R}, with Stacks's A -> B and S subset B written R -> A \
    and S subset A); for general d it extends Tag 00RT to d-th exterior powers via \
    exteriorPower.baseChangeEquiv and formal etaleness of localizations. Does not formalize the \
    first statement of Lemma 10.131.8 (localizing the base ring R at a submonoid mapping to units \
    in A). Printed monograph background Hartshorne1977 Prop. II.8.2A is uninspected locally."

register_result "kaehler-forms-jacobian-and-transcendence" where
  title := "Exterior Kahler forms: Jacobian-minor bridge and char-0 transcendence criteria"
  topic := "algebraic complexity"
  original := true
  sources := [
    { paper := StacksProject,
      theorem := "Lemma 10.131.14 (Tag 00RX; degree-1 polynomial basis, background) and \
        Section 10.158 (Tags 031U, 0320-0322; formal smoothness/separability of fields, \
        background)",
      locator := "Algebra, Sections 10.131 and 10.158, Tags 00RX, 031U, and 0320-0322 \
        (https://stacks.math.columbia.edu)" }
  ]
  theorems := [
    DiffForm.mvPolynomialBasis_repr_wedgeD_eq_jacobianMinor,
    DiffForm.wedgeD_ne_zero_iff_exists_jacobian_minor_ne_zero,
    DiffForm.wedgeD_fractionRing_ne_zero_iff_exists_jacobian_minor_ne_zero,
    algebraicIndependent_iff_linearIndependent_D,
    isTranscendenceBasis_iff_linearIndependent_and_span_D,
    DiffForm.algebraicIndependent_iff_wedgeD_ne_zero,
    DiffForm.algebraicIndependent_iff_wedgeD_ne_zero_mvPolynomial
  ]
  review := .recorded
  reviewNote := "Recorded as a derived exterior-power and transcendence-basis formulation with \
    Stacks Project Tags 00RX, 031U, and 0320-0322 as background ingredients; awaits independent \
    six-point primary-source check (not human-reviewed)."
  scope := "Derived exterior-power and transcendence-basis formulation (not a direct endpoint of \
    the cited Stacks Project tags: Lemma 10.131.14 / Tag 00RX gives only the degree-1 free basis \
    {dX_i} of Omega_{R[X]/R}, Lemma 10.131.8 / Tag 00RT gives localization, and Section 10.158 / \
    Tags 031U and 0320-0322 establish formal smoothness and separability of field extensions). \
    Over any commutative ring R, identifies the mvPolynomialBasis coordinates of \
    DiffForm.wedgeD R (MvPolynomial (Fin n) R) f with the d x d minors of jacobianMatrix f and \
    proves wedgeD != 0 in MvPolynomial (Fin n) R (and in its total FractionRing) iff some d x d \
    Jacobian minor is nonzero. Over any characteristic-zero field extension K / F (arbitrary, \
    possibly infinite transcendence degree), characterizes AlgebraicIndependent F f via K-linear \
    independence of KaehlerDifferential.D F K (f i), IsTranscendenceBasis F f via linear \
    independence and spanning of KaehlerDifferential.D F K (f i), and (for finite tuples \
    f : Fin d -> K or MvPolynomial sigma F) AlgebraicIndependent F f <-> DiffForm.wedgeD != 0. \
    Finitely generated textbook statements in Eisenbud1995 (Cor. 16.17) and Hartshorne1977 \
    (Thm. II.8.6A) are paywalled/uninspected printed background only."

register_result "logarithmic-differentials-gl-and-algebraic-independence" where
  title := "Logarithmic differentials, GL_d(Z) determinant identity, and char-0 independence"
  topic := "algebraic complexity"
  original := true
  sources := [
    { paper := Deligne1970,
      theorem := "Chapter II, Section 3 (classical origin of logarithmic differentials; \
        background)",
      locator := unverified }
  ]
  theorems := [
    Cslib.ForMathlib.KaehlerForms.dlogWedgeUnits_matrix_zpow,
    Cslib.ForMathlib.KaehlerForms.dlogWedge_matrix_zpow,
    Cslib.ForMathlib.KaehlerForms.dlogWedge_gl_ne_zero_iff,
    Cslib.ForMathlib.KaehlerForms.algebraicIndependent_matrix_zpow_iff_of_gl,
    Cslib.ForMathlib.KaehlerForms.algebraicIndependent_iff_dlogWedge_ne_zero
  ]
  review := .recorded
  reviewNote := "Recorded as an independent formulation with classical background credit; awaits \
    independent six-point source check (not human-reviewed)."
  scope := "Proves the integer-matrix monomial change-of-variables determinant identity \
    dlogWedge (fun j => prod_i f_i ^ (M i j)) = (M.det : K) • dlogWedge f on units and over \
    arbitrary fields, arbitrary-characteristic GL_d(Z) invariance of dlogWedge != 0 and \
    AlgebraicIndependent F f, and the characteristic-zero criterion AlgebraicIndependent F f <-> \
    dlogWedge F K f != 0. Classical origin Deligne1970 Ch. II Sec. 3 is paywalled and uninspected \
    locally; unrefereed AI-assisted preprint Guo2026DepthFourPIT (ECCC TR26-377) is motivating \
    API-alignment context only, not a peer-reviewed source endpoint."

register_result "dvr-logarithmic-pole-forms-and-regularity" where
  title := "DVR Kahler freeness, logarithmic-pole differential forms, and regularity criterion"
  topic := "algebraic complexity"
  original := true
  sources := [
    { paper := StacksProject,
      theorem := "Section 50.15 and Definition 50.15.1 (Tags 0FMU, 0FMV; scheme-level log-pole \
        availability definition, background)",
      locator := "Section 50.15, Tags 0FMU and 0FMV \
        (https://stacks.math.columbia.edu/tag/0FMV)" },
    { paper := Deligne1970,
      theorem := "Chapter II, Section 3 (logarithmic-pole differentials; paywalled background)",
      locator := unverified }
  ]
  theorems := [
    Cslib.ForMathlib.KaehlerForms.free_kaehlerDifferential_of_dvr,
    Cslib.ForMathlib.KaehlerForms.free_diffForm_of_dvr,
    Cslib.ForMathlib.KaehlerForms.mapLinear_injective_of_dvr,
    Cslib.ForMathlib.KaehlerForms.logDiffFormsWith_eq_of_irreducible,
    Cslib.ForMathlib.KaehlerForms.dlog_wedge_mem_regDiffForms_iff
  ]
  review := .recorded
  reviewNote := "Recorded as a derived local DVR formulation using Stacks Project Tags 0FMU and \
    0FMV as definition background; Deligne1970 is paywalled/uninspected; awaits independent \
    six-point source check (not human-reviewed)."
  scope := "Derived local DVR formulation (not a direct source correspondence with Stacks Project \
    Definition 50.15.1 / Tag 0FMV, which is a scheme-level definition specifying when the de Rham \
    complex of log poles along an effective Cartier divisor is defined via split-injectivity of \
    g |-> g df and f-torsion-freeness of Omega^p; Tags 0FMU/0FMV and paywalled Deligne1970 Ch. II \
    Sec. 3 are definition and motivation background only, and no de Rham exterior differential or \
    cochain complex is constructed). Distinguishing the local definition used (HasLogPoleBasis F \
    R: every uniformizer u has an R-linear retraction of g |-> g du and DiffForm.mapLinear F R \
    (FractionRing R) d is injective for all d) from the derived conclusions proved: (1) over any \
    characteristic-zero field F and DVR R / F with [Module.Finite R Omega[R/F]] (including every \
    essentially finite-type DVR), proves freeness of Omega[R/F] and DiffForm F R d and injectivity \
    of DiffForm.mapLinear F R K d into any fraction field K (yielding \
    HasLogPoleBasis.of_finite_kaehlerDifferential, complemented by HasLogPoleBasis.powerSeries \
    for F[[X]] over any field F); (2) over any commutative ring F and DVR R with fraction field K \
    (unconditionally, without CharZero or HasLogPoleBasis), proves uniformizer-independence of \
    the logarithmic-pole R-submodule logDiffFormsWith F R K u d; and (3) conditional on \
    [HasLogPoleBasis F R], proves the exact wedge-regularity criterion dlog u ^ theta in \
    regDiffForms F R K (d + 1) <-> reduceModMax F R d theta = 0."

register_result "dvr-poincare-residue-exact-sequence-and-wedge-formula" where
  title := "Degreewise DVR Poincare residue sequence, log-wedge formula, and Laurent bridge"
  topic := "algebraic complexity"
  original := true
  sources := [
    { paper := StacksProject,
      theorem := "Lemma 50.15.2 (Tag 0FMW; complexes-level scheme background)",
      locator := "Section 50.15, Tag 0FMW (https://stacks.math.columbia.edu/tag/0FMW)" },
    { paper := Deligne1970,
      theorem := "Chapter II, Section 3.7 (Poincare residue; paywalled background)",
      locator := unverified }
  ]
  theorems := [
    Cslib.ForMathlib.KaehlerForms.poincareResidueWith_eq_of_irreducible,
    Cslib.ForMathlib.KaehlerForms.regToLogDiffForms_injective,
    Cslib.ForMathlib.KaehlerForms.poincareResidue_surjective,
    Cslib.ForMathlib.KaehlerForms.poincareResidue_eq_zero_iff_mem_regDiffForms,
    Cslib.ForMathlib.KaehlerForms.ker_poincareResidue,
    Cslib.ForMathlib.KaehlerForms.exact_regToLogDiffForms_poincareResidue,
    Cslib.ForMathlib.KaehlerForms.dlogWedge_mem_logDiffForms,
    Cslib.ForMathlib.KaehlerForms.poincareResidue_dlogWedge_mul_zpow,
    Cslib.ForMathlib.KaehlerForms.poincareResidue_dlogWedge,
    Cslib.ForMathlib.KaehlerForms.poincareResidue_dlogWedge_one,
    Cslib.ForMathlib.KaehlerForms.poincareResidue_dlogWedge_single_pole,
    Cslib.ForMathlib.KaehlerForms.poincareResidue_dlogWedge_units,
    Cslib.ForMathlib.KaehlerForms.laurentDiffOne_mem_logDiffForms_iff,
    Cslib.ForMathlib.KaehlerForms.poincareResidue_laurentDiffOne_eq_coeff_neg_one,
    Cslib.ForMathlib.KaehlerForms.poincareResidue_dlogWedge_laurentSeries_eq_order
  ]
  review := .recorded
  reviewNote := "Recorded as an independent degreewise algebraic DVR formulation with classical \
    background credit; Deligne1970 is paywalled/uninspected; awaits independent six-point source \
    check (not human-reviewed)."
  scope := "Independent local algebraic degreewise DVR formulation under HasLogPoleBasis F R: \
    proves uniformizer-independence and degreewise R-linear short exactness of 0 -> DiffForm F R \
    (d + 1) -> logDiffForms F R K (d + 1) -> DiffForm F (ResidueField R) d -> 0 (no de Rham \
    exterior differential, cochain complex, or scheme-level sequence of complexes is constructed \
    or claimed; Stacks Project Tag 0FMW and Deligne1970 Ch. II Sec. 3.7 are background credit \
    only), the unconditional multivariate logarithmic wedge residue formula and its three \
    corollaries (degree-1 order, single-pole, unit vanishing), and on F[[X]] subset F((X)) \
    compatibility with classical coeff (-1) Laurent-series residues (background: Tate, Ann. Sci. \
    ENS (4) 1(1):149-159, 1968, and LaurentSeries/Cartier.lean)."

register_result "composite-lex-valuations-and-iterated-poincare-residues" where
  title := "Composite Z^d-valuations, DVR chains, and iterated Poincare residue determinant"
  topic := "algebraic complexity"
  original := true
  sources := [
    { paper := StacksProject,
      theorem := "Lemma 50.15.2 (Tag 0FMW; DVR Poincare residue step, background)",
      locator := "Section 50.15, Tag 0FMW (https://stacks.math.columbia.edu/tag/0FMW)" }
  ]
  theorems := [
    LexValuation.algebraicIndependent_of_linearIndependent_val,
    LexValuation.algebraicIndependent_of_linearIndependent_rat_val,
    LexValuation.algebraicIndependent_of_det_valMatrix_ne_zero,
    LexValuation.comp_uniformizer_change,
    LexValuation.det_valMatrix_comp_eq_of_irreducible,
    DVRChain.iteratedPoincareResidue_dlogWedge_eq_det,
    DVRChain.iteratedPoincareResidue_dlogWedge_matrix_zpow,
    DVRChain.iteratedPoincareResidue_dlogWedge_of_lowerTriangular,
    DVRChain.algebraicIndependent_of_iteratedPoincareResidue_dlogWedge_ne_zero
  ]
  review := .recorded
  reviewNote := "Recorded as an independent formulation crediting Zariski-Samuel Vol. II Ch. VI \
    Sec. 10 in scope; awaits independent six-point source check (not human-reviewed)."
  scope := "Characteristic-free Z^d-valued lexicographic valuations LexValuation F K d and \
    composite valuations LexValuation.comp (classical theory in O. Zariski and P. Samuel, \
    Commutative Algebra, Vol. II, D. Van Nostrand 1960 / reprinted Springer GTM 29 1975, \
    Chapter VI Section 10; not yet in repository BibTeX shards). Proves Z-linear, Q-linear, and \
    determinant valuation-to-algebraic-independence criteria, lower-triangular unimodular \
    GL_{d+1}(Z) uniformizer-change invariance, and the unconditional DVRChain iterated Poincare \
    residue determinant identity Res_{R_{d-1}} o ... o Res_{R_0}(dlogWedge f) = det(valMatrix f) \
    with unimodular scaling and sequential unit-reduction corollaries. Unrefereed AI-assisted \
    preprint Guo2026DepthFourPIT (ECCC TR26-377) is motivating context only."

register_result "algebraic-hartogs-normal-domains-and-smooth-forms" where
  title := "Height-1 DVR localization, elementwise Hartogs, and regular differential d-forms"
  topic := "algebraic complexity"
  original := true
  sources := [
    { paper := StacksProject,
      theorem := "Lemma 10.157.6 (Tag 031T; codimension-1 intersection background)",
      locator := "Algebra, Section 10.157, Tag 031T (https://stacks.math.columbia.edu/tag/031T)" }
  ]
  theorems := [
    isDiscreteValuationRing_of_isLocalization_atPrime_of_height_eq_one,
    algebraic_hartogs,
    mem_regDiffForms_of_forall_height_one_of_free,
    mem_regDiffForms_of_forall_height_one_of_free_kaehler,
    mem_regDiffForms_of_forall_height_one_of_locallyFree
  ]
  review := .recorded
  reviewNote := "Recorded as derived codimension-1 regularity applications atop Stacks Project \
    Tag 031T; awaits independent six-point source check (not human-reviewed)."
  scope := "Characteristic-free height-1 prime DVR localization and elementwise Algebraic Hartogs \
    for every Noetherian integrally closed domain A (the associated-prime height-1 and subalgebra \
    intersection statements height_eq_one_of_isAssociatedPrime_quotient_span and \
    bot_eq_iInf_height_one_localization of Stacks Project Tag 031T are registered in \
    CslibFrontierResults/Entries/SmoothLogResidue.lean), together with derived codimension-1 \
    regularity criteria for an individual differential d-form in regDiffForms F B K d whenever \
    DiffForm F B d or Omega[B/F] is free, or Omega[B_m/F] is free at every maximal ideal m of B \
    (derived applications of Tag 031T rather than a direct formalization of the scheme-level \
    reflexive-sheaf equivalence in Stacks Project Tag 0AY6)."

register_result "smooth-projective-global-nonzero-residue-and-euclidean-reduction" where
  title := "Global nonzero logarithmic residue on smooth projective models and Euclidean reduction"
  topic := "algebraic complexity"
  original := true
  sources := [
    { paper := StacksProject,
      theorem := "Tags 031T, 02G1, and 0FMW (Hartogs, smooth Kahler rank, and residue background)",
      locator := "Tags 031T, 02G1, and 0FMW (https://stacks.math.columbia.edu)" }
  ]
  theorems := [
    Cslib.ForMathlib.KaehlerForms.exists_dominating_dvr_poincareResidue_ne_zero,
    Cslib.ForMathlib.KaehlerForms.exists_chart_height_one_poincareResidue_ne_zero,
    Cslib.ForMathlib.KaehlerForms.exists_gl_dvrOrder_reduce,
    Cslib.ForMathlib.KaehlerForms.euclidean_valuation_reduction_step,
    Cslib.ForMathlib.KaehlerForms.exists_dvrStep_of_algebraicIndependent_one,
    Cslib.ForMathlib.KaehlerForms.exists_dvrChain_of_algebraicIndependent_of_smoothModels
  ]
  review := .recorded
  reviewNote := "Recorded as an independent formulation over scheme-free SmoothProjectiveModel \
    hierarchies; awaits independent six-point source check (not human-reviewed)."
  scope := "Over characteristic-zero fields F, proves the Global Nonzero-Residue Theorem for any \
    finitely generated F-subalgebra A subset K with Frac(A) = K and on any scheme-free \
    SmoothProjectiveModel F K (instantiated by projectiveSpaceModel F r for P^r_F), \
    characteristic-free Euclidean GL_{d+1}(Z) vector reduction, the char-0 valuation-reduction \
    step preserving algebraic independence into the residue field, the d = 1 converse valuation \
    theorem (exists_dvrStep_of_algebraicIndependent_one, taking a supplied \
    SmoothProjectiveModel F K and AlgebraicIndependent F f in characteristic zero, dispensing \
    with the full HasSmoothModelHierarchy needed by \
    exists_dvrChain_of_algebraicIndependent_of_smoothModels), and the iterated DVRChain converse \
    under HasSmoothModelHierarchy F d K (explicit smooth models at each step, avoiding Hironaka \
    resolution). Motivating unrefereed AI-assisted preprint Guo2026DepthFourPIT (ECCC TR26-377, \
    Dec. 16, 2026) is cited honestly as API-alignment context rather than a peer-reviewed source \
    endpoint; Deligne1970, Hartshorne1977 (II.4, II.8), and Stacks Tag 0AY6 are background only."
