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
  title := "Single-sorted universal theory PV₁(O), Cobham combinators, and BASIC embedding"
  topic := "proof complexity"
  sources := [
    { paper := Buss1986,
      theorem := "§6.1 PV and PV₁ (Cobham functions and BASIC provability)",
      locator := "Author OCR PDF, §6.1, PDF pp. 110-112" },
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
  review := .recorded
  scope := "Formalizes Cook's single-sorted polynomial-time function vocabulary PVFuncRel O, \
    the purely universal first-order theory pv1RelTheory O (syntactic universality witnessed by \
    the instance isUniversal_pv1RelTheory), standard ℕ soundness for all oracle interpretations \
    (nat_models_pv1RelTheory and Cobham combinators pvSuccF, pvLenF, pvShiftRF, pvAddF, pvMulF, \
    pindWitF), and the semantic embedding of BASIC via ls2ToPVRelLHom O across all models \
    M : Type* (pv1Rel_models_basicTheory), together with functional open-PIND (pv1_openPind_func)."

register_result "pv1-herbrand-witnessing" where
  title := "Single-sorted PV₁(O) quantifier-free single-term Herbrand witnessing"
  topic := "proof complexity"
  sources := [
    { paper := CookNguyen2010,
      theorem := "§8B Theorem 8.20 (two-sorted VPV analogue)",
      locator := "Sept. 3, 2008 draft, §8B, printed p. 201 (PDF p. 210)" }
  ]
  theorems := [
    Cslib.Logic.BoundedArithmetic.SingleSorted.pv1Rel_herbrand_multivar_single_term_iff,
    Cslib.Logic.BoundedArithmetic.SingleSorted.pv1Rel_herbrand_single_term_iff
  ]
  review := .recorded
  scope := "Establishes one-sorted PV₁(O) quantifier-free semantic equivalences over Type 0 \
    models (Theory.ModelsBoundedFormula.{0, 0, 0}): a ∀∃ sentence with quantifier-free matrix φ \
    holds in every Type 0 model of pv1RelTheory O if and only if there is a single L_{PV}(O) \
    witnessing term (or finite tuple of terms in the multi-variable version) whose substitution \
    holds in every Type 0 model of pv1RelTheory O. Instantiates Cslib.Logic.FO \
    herbrand_multivar_single_term_iff / herbrand_single_term_iff via pv1RelHasBooleanCondBasis \
    and pv1RelHasCaseSplit. Contrasts with Cook and Nguyen §8B Theorem 8.20, which states a \
    forward syntactic string-witnessing implication for two-sorted VPV."

register_result "pv1-kpt-witnessing" where
  title := "Single-sorted PV₁(O) quantifier-free KPT and Student-Teacher witnessing"
  topic := "proof complexity"
  sources := [
    { paper := CookNguyen2010,
      theorem := "§8F Theorem 8.80 (two-sorted KPT witnessing analogue)",
      locator := "Sept. 3, 2008 draft, §8F, printed pp. 226-227 (PDF pp. 235-236)" }
  ]
  theorems := [
    Cslib.Logic.BoundedArithmetic.SingleSorted.pv1Rel_kpt_witnessing_iff,
    Cslib.Logic.BoundedArithmetic.SingleSorted.pv1Rel_kpt_studentTeacher_iff
  ]
  review := .recorded
  scope := "Establishes one-sorted PV₁(O) quantifier-free semantic equivalences over Type 0 \
    models (Theory.ModelsBoundedFormula.{0, 0, 0}) for ∀ x ∃ y ∀ z φ(x, y, z) (φ.IsQF): \
    semantic consequence from pv1RelTheory O is equivalent both to semantic consequence of a \
    finite k-term KPT disjunction (kptDisjunction φ ts) and to the existence of a winning \
    k-round deterministic Student-Teacher strategy (StudentTeacherStrategy.WinsOverTheory). \
    Contrasts with Cook and Nguyen §8F Theorem 8.80, which states a forward syntactic \
    string-witnessing implication for universal two-sorted theories."

register_result "pv1-sigma0b-induction" where
  title := "Sharply bounded quantifier elimination and Σ^b_0(PV)-PIND / IND in PV₁(O)"
  topic := "proof complexity"
  sources := [
    { paper := Buss1986,
      theorem := "§6.1 sharply bounded quantifier elimination in PV",
      locator := "Author OCR PDF, §6.1, PDF pp. 112-113" },
    { paper := Jerabek2007,
      theorem := "§1 Σ^b_0(PV)-PIND and Σ^b_0(PV)-IND in PV₁(α)",
      locator := "Author PDF, §1, p. 3" },
    { paper := CookNguyen2010,
      theorem := "§8B Lemmas 8.19 and 8.23 (two-sorted VPV analogues)",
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
  review := .recorded
  scope := "Derives quantifier-free open-PIND (pv1Rel_open_pind), binary-search open-IND \
    (pv1Rel_open_ind), characteristic-term elimination for all sharply bounded Σ^b_0(PV) \
    formulas (pv1Rel_sigma0B_charTerm), and the Σ^b_0(PV)-PIND and Σ^b_0(PV)-IND schemes both \
    pointwise (pv1Rel_sigma0B_pind, pv1Rel_sigma0B_ind) and as first-order sentences \
    (pv1Rel_models_pvPindAxiom, pv1Rel_models_pvIndAxiom) across all Type 0 models \
    M : (pv1RelTheory O).ModelType.{0, 0, 0} (inheriting the Type 0 universe restriction from \
    HasBooleanCondBasis.realize_charTerm). Contrasts with the two-sorted VPV analogues in Cook \
    and Nguyen §8B Lemmas 8.19 and 8.23."
