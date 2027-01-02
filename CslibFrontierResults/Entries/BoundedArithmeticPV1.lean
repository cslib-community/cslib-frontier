/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Logics.BoundedArithmetic.SingleSorted.PV1
import CslibFrontier.Logics.BoundedArithmetic.SingleSorted.PV1Witnessing

/-!
# Collected results: single-sorted `PV₁(O)`, Herbrand/KPT witnessing, and `Σ^b_0(PV)` induction
-/

register_result "pv1-basic-embedding" where
  title := "Single-sorted universal theory PV₁(O), Cobham combinators, and axiomatized BASIC reduct"
  topic := "proof complexity"
  sources := [
    { paper := Buss1986,
      theorem := "§6.1 PV and PV₁ (Cobham functions and universal axiomatization)",
      locator := "Author OCR PDF, §6.1, printed pp. 104-106 (PDF pp. 110-112)" },
    { paper := Jerabek2007,
      theorem := "§1 purely universal PV₁ and relativized PV₁(α)",
      locator := "Author PDF, §1, pp. 3-4" }
  ]
  theorems := [
    Cslib.Logic.BoundedArithmetic.SingleSorted.nat_models_pv1RelTheory,
    Cslib.Logic.BoundedArithmetic.SingleSorted.pv1Rel_models_basicTheory
  ]
  corollaries := [
    Cslib.Logic.BoundedArithmetic.SingleSorted.nat_models_pv1Theory,
    Cslib.Logic.BoundedArithmetic.SingleSorted.natEvalPV_pvSuccF,
    Cslib.Logic.BoundedArithmetic.SingleSorted.natEvalPV_pvLenF,
    Cslib.Logic.BoundedArithmetic.SingleSorted.natEvalPV_pvShiftRF,
    Cslib.Logic.BoundedArithmetic.SingleSorted.natEvalPV_pvAddF,
    Cslib.Logic.BoundedArithmetic.SingleSorted.natEvalPV_pvMulF,
    Cslib.Logic.BoundedArithmetic.SingleSorted.natEvalPV_pindWitF,
    Cslib.Logic.BoundedArithmetic.SingleSorted.pv1_openPind_func
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check (0 human reviews) by \
    codex-edemaine-fallback-fidelity-1041 (via @edemaine) on 2027-01-02 at \
    80044ca907a1e491e32b5ac1a2ad3cc19bc04210 \
    (https://github.com/cslib-community/cslib-frontier/pull/26047#issuecomment-8305019720; \
    separate pass at #issuecomment-8305036796) against Buss1986 §6.1 (printed pp. 104-106) and \
    Jerabek2007 §1 (pp. 3-4)."
  scope := "Formalizes Cook's single-sorted function vocabulary PVFuncRel O, the purely \
    universal first-order theory pv1RelTheory O (syntactic universality witnessed by the \
    instance isUniversal_pv1RelTheory), standard ℕ soundness (nat_models_pv1RelTheory, \
    nat_models_pv1Theory, and Cobham combinators pvSuccF, pvLenF, pvShiftRF, pvAddF, pvMulF, \
    pindWitF), the L_{S_2} reduct projection pv1Rel_models_basicTheory across all models \
    M : Type*, and functional open-PIND (pv1_openPind_func). Scope qualifications: \
    (1) (ls2ToPVRelLHom O).onSentence '' basicTheory is included directly among the axioms of \
    pv1RelTheory O (and pv1BaseAxiom O has no standalone axioms for smash or ≤), so \
    pv1Rel_models_basicTheory is a direct axiom-membership projection; deriving Buss's 32 BASIC \
    axioms solely from Cobham's defining equations and open-PIND as in Buss (1986) §6.1 \
    (printed p. 105 / PDF p. 111) remains open. (2) PVFuncRel O and pv1RelTheory O adjoin \
    unbounded function oracles O : ℕ → Type with no {0, 1}-range or polynomial output-length \
    bounding axioms (and nat_models_pv1RelTheory quantifies over arbitrary oInterp), so the \
    polynomial-time / polynomial-growth correspondence with Jeřábek's PV₁(α) (Jeřábek 2007 §1, \
    p. 4) holds for empty O (pv1Theory) or polynomially length-bounded oracle interpretations."

register_result "pv1-herbrand-witnessing" where
  title := "Single-sorted PV₁(O) quantifier-free single-term Herbrand witnessing"
  topic := "proof complexity"
  original := true
  sources := [
    { paper := CookNguyen2010,
      theorem := "§8B Theorem 8.20 and Corollary 8.21 (two-sorted analogues; background)",
      locator := "Sept. 3, 2008 draft, §8B, printed pp. 201-202 (PDF pp. 210-211)" }
  ]
  theorems := [
    Cslib.Logic.BoundedArithmetic.SingleSorted.pv1Rel_herbrand_multivar_single_term_iff,
    Cslib.Logic.BoundedArithmetic.SingleSorted.pv1Rel_herbrand_single_term_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check (0 human reviews) by \
    codex-edemaine-fallback-fidelity-1041 (via @edemaine) on 2027-01-02 at \
    80044ca907a1e491e32b5ac1a2ad3cc19bc04210 \
    (https://github.com/cslib-community/cslib-frontier/pull/26047#issuecomment-8305019720; \
    separate pass at #issuecomment-8305036796) against CookNguyen2010 Sept. 3, 2008 draft §8B \
    (printed pp. 201-202) and Jerabek2007 §1 (p. 4)."
  scope := "Independent single-sorted formulation (original := true) establishing quantifier-free \
    semantic equivalences over Type 0 models of pv1RelTheory O \
    (Theory.ModelsBoundedFormula.{0, 0, 0}): a ∀∃ sentence with quantifier-free matrix φ holds \
    in every Type 0 model of pv1RelTheory O if and only if there is a single L_{PV}(O) \
    witnessing term (or finite tuple of terms in the multi-variable version) whose substitution \
    holds in every Type 0 model of pv1RelTheory O, instantiating Cslib.Logic.FO \
    herbrand_multivar_single_term_iff / herbrand_single_term_iff via pv1RelHasBooleanCondBasis \
    and pv1RelHasCaseSplit. Because PVFuncRel O and pv1RelTheory O use unbounded function \
    oracles O : ℕ → Type with no {0, 1}-range or polynomial output-length bounding axioms, the \
    polynomial-time / polynomial-growth correspondence with Jeřábek's PV₁(α) (Jeřábek 2007 §1, \
    p. 4) holds for empty O or polynomially length-bounded oracle interpretations. Cook and \
    Nguyen (Sept. 3, 2008 draft, §8B) is cited strictly as a two-sorted background analogue: \
    Theorem 8.20 (printed p. 201 / PDF p. 210) applies to any universal polynomial-bounded \
    two-sorted theory T extending V^0 with bit-comprehension functions F_{φ(z), t}, while the \
    VPV specialization is Corollary 8.21 (printed pp. 201-202 / PDF pp. 210-211); both \
    two-sorted Cook-Nguyen endpoints remain open."

register_result "pv1-kpt-witnessing" where
  title := "Single-sorted PV₁(O) quantifier-free KPT and Student-Teacher witnessing"
  topic := "proof complexity"
  original := true
  sources := [
    { paper := CookNguyen2010,
      theorem := "§8F Theorem 8.80 (two-sorted KPT witnessing analogue; background)",
      locator := "Sept. 3, 2008 draft, §8F, printed pp. 226-227 (PDF pp. 235-236)" }
  ]
  theorems := [
    Cslib.Logic.BoundedArithmetic.SingleSorted.pv1Rel_kpt_witnessing_iff,
    Cslib.Logic.BoundedArithmetic.SingleSorted.pv1Rel_kpt_studentTeacher_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check (0 human reviews) by \
    codex-edemaine-fallback-fidelity-1041 (via @edemaine) on 2027-01-02 at \
    80044ca907a1e491e32b5ac1a2ad3cc19bc04210 \
    (https://github.com/cslib-community/cslib-frontier/pull/26047#issuecomment-8305019720; \
    separate pass at #issuecomment-8305036796) against CookNguyen2010 Sept. 3, 2008 draft §8F \
    Theorem 8.80 (printed pp. 226-227) and Jerabek2007 §1 (p. 4)."
  scope := "Independent single-sorted formulation (original := true) establishing quantifier-free \
    semantic equivalences over Type 0 models of pv1RelTheory O \
    (Theory.ModelsBoundedFormula.{0, 0, 0}) for ∀ x ∃ y ∀ z φ(x, y, z) (φ.IsQF): semantic \
    consequence from pv1RelTheory O is equivalent both to semantic consequence of a finite \
    k-term KPT disjunction (kptDisjunction φ ts) and to the existence of a winning k-round \
    deterministic Student-Teacher strategy (StudentTeacherStrategy.WinsOverTheory). Because \
    PVFuncRel O and pv1RelTheory O use unbounded function oracles O : ℕ → Type with no \
    {0, 1}-range or polynomial output-length bounding axioms, the polynomial-time / \
    polynomial-growth correspondence with Jeřábek's PV₁(α) (Jeřábek 2007 §1, p. 4) holds for \
    empty O or polynomially length-bounded oracle interpretations. Cook and Nguyen (Sept. 3, \
    2008 draft, §8F Theorem 8.80, printed pp. 226-227 / PDF pp. 235-236) is cited strictly as a \
    two-sorted forward string-witnessing analogue; that two-sorted Cook-Nguyen endpoint remains \
    open."

register_result "pv1-sigma0b-induction" where
  title := "Sharply bounded quantifier elimination and Σ^b_0(PV)-PIND / IND in PV₁(O)"
  topic := "proof complexity"
  sources := [
    { paper := Buss1986,
      theorem := "§6.1 sharply bounded quantifier PV-function definition",
      locator := "Author OCR PDF, §6.1, printed p. 106 (PDF p. 112)" },
    { paper := Jerabek2007,
      theorem := "§1 Σ^b_0(PV)-PIND and Σ^b_0(PV)-IND in PV₁(α)",
      locator := "Author PDF, §1, pp. 3-4" },
    { paper := CookNguyen2010,
      theorem := "§8B Lemmas 8.19 and 8.23 (two-sorted VPV; Lemma 8.23 proves \
        Σ^B_0(L_{FP})-COMP/IND/MIN/MAX, not PIND)",
      locator := "Sept. 3, 2008 draft, §8B, printed pp. 201-202 (PDF pp. 210-211)" }
  ]
  theorems := [
    Cslib.Logic.BoundedArithmetic.SingleSorted.pv1Rel_sigma0B_charTerm,
    Cslib.Logic.BoundedArithmetic.SingleSorted.pv1Rel_sigma0B_pind,
    Cslib.Logic.BoundedArithmetic.SingleSorted.pv1Rel_sigma0B_ind,
    Cslib.Logic.BoundedArithmetic.SingleSorted.pv1Rel_models_pvPindAxiom,
    Cslib.Logic.BoundedArithmetic.SingleSorted.pv1Rel_models_pvIndAxiom
  ]
  corollaries := [
    Cslib.Logic.BoundedArithmetic.SingleSorted.pv1Rel_open_pind,
    Cslib.Logic.BoundedArithmetic.SingleSorted.pv1Rel_open_ind
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check (0 human reviews) by \
    codex-edemaine-fallback-fidelity-1041 (via @edemaine) on 2027-01-02 at \
    80044ca907a1e491e32b5ac1a2ad3cc19bc04210 \
    (https://github.com/cslib-community/cslib-frontier/pull/26047#issuecomment-8305019720; \
    separate pass at #issuecomment-8305036796) against Buss1986 §6.1 (printed p. 106), \
    Jerabek2007 §1 (pp. 3-4), and CookNguyen2010 Sept. 3, 2008 draft §8B Lemmas 8.19 and 8.23."
  scope := "Derives quantifier-free open-PIND (pv1Rel_open_pind), binary-search open-IND \
    (pv1Rel_open_ind), characteristic-term elimination for all sharply bounded Σ^b_0(PV) \
    formulas (pv1Rel_sigma0B_charTerm), and the Σ^b_0(PV)-PIND and Σ^b_0(PV)-IND schemes both \
    pointwise (pv1Rel_sigma0B_pind, pv1Rel_sigma0B_ind) and as first-order sentences \
    (pv1Rel_models_pvPindAxiom, pv1Rel_models_pvIndAxiom) across all Type 0 models \
    M : (pv1RelTheory O).ModelType.{0, 0, 0} (inheriting the Type 0 universe restriction from \
    HasBooleanCondBasis.realize_charTerm and relying on the basicTheory axioms included \
    directly in pv1RelTheory O). Because PVFuncRel O and pv1RelTheory O use unbounded function \
    oracles O : ℕ → Type with no {0, 1}-range or polynomial output-length bounding axioms, the \
    polynomial-time / polynomial-growth correspondence with Jeřábek's PV₁(α) (Jeřábek 2007 §1, \
    pp. 3-4: Σ^b_0(PV) induction on p. 3 and relativization PV₁(α) on p. 4) holds for empty O \
    or polynomially length-bounded oracle interpretations. In Buss (1986) §6.1, the sharply \
    bounded quantifier PV-function definition is on printed p. 106 (PDF p. 112), while printed \
    p. 107 (PDF p. 113) states Proposition 1 and begins §6.2. Contrasts with Cook and Nguyen \
    (Sept. 3, 2008 draft, §8B): Lemma 8.19 (printed p. 201 / PDF p. 210) treats Σ^B_0(L_{FP}) \
    characteristic functions in VPV, and Lemma 8.23 (printed p. 202 / PDF p. 211) proves \
    Σ^B_0(L_{FP})-COMP/IND/MIN/MAX (not PIND)."
