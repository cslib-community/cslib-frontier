/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: local-only (monotone OR/AND forest decomposition for sparse two-corner circuits)

public import CslibFrontier.Computability.MCSP.MonotoneForest.Segments

/-!
# Monotone OR/AND forest decomposition for sparse two-corner circuits

Builds isolated monotone `.or` and `.and` trees (`ORRoot`, `ANDRoot`, `ORMember`, `ANDMember`,
`orInputs`, `andInputs`) above `CslibFrontier.Computability.MCSP.MonotoneForest.Segments`,
proving disjointness, root/stop-input sparsity budgets (`card_stopInputs_and_roots_le_ports`),
perturbation invariance (`cutInputs_perturbation_invariant`, `structured_perturbation_invariant`),
and `clean_case2_structure`.

To our knowledge, the isolated monotone OR/AND tree decomposition, port-level stop-input and root
budgets, and structured perturbation invariance formalized here are original to this development.

## Main definitions

* `Cslib.MCSP.MonotoneForest.Dropped1`, `Cslib.MCSP.MonotoneForest.Dropped0`,
  `Cslib.MCSP.MonotoneForest.CleanNode1`, `Cslib.MCSP.MonotoneForest.CleanNode0`:
  dropped single-corner inputs and clean gates.
* `Cslib.MCSP.MonotoneForest.ORGate`, `Cslib.MCSP.MonotoneForest.ANDGate`,
  `Cslib.MCSP.MonotoneForest.stopTargets`, `Cslib.MCSP.MonotoneForest.stopInputs`,
  `Cslib.MCSP.MonotoneForest.stopPorts`:
  stop-gate targets, inputs, and ports.
* `Cslib.MCSP.MonotoneForest.ORRoot`, `Cslib.MCSP.MonotoneForest.ANDRoot`,
  `Cslib.MCSP.MonotoneForest.ORMember`, `Cslib.MCSP.MonotoneForest.ANDMember`,
  `Cslib.MCSP.MonotoneForest.orInputs`, `Cslib.MCSP.MonotoneForest.andInputs`,
  `Cslib.MCSP.MonotoneForest.structuredInputs`:
  isolated monotone forest components and covered inputs.

## Main results

* `Cslib.MCSP.MonotoneForest.stopTargets_eq_image_ports`,
  `Cslib.MCSP.MonotoneForest.card_stopInputs_and_roots_le_ports`,
  `Cslib.MCSP.MonotoneForest.card_orRoot_add_andRoot_le`,
  `Cslib.MCSP.MonotoneForest.card_structuredInputs_ge`:
  port-level budgets on stop inputs, roots, and structured inputs.
* `Cslib.MCSP.MonotoneForest.cutInputs_perturbation_invariant`,
  `Cslib.MCSP.MonotoneForest.structured_perturbation_invariant`,
  `Cslib.MCSP.MonotoneForest.clean_case2_structure`:
  full Case-2 monotone forest perturbation invariance.
-/

public section

namespace Cslib.MCSP.MonotoneForest

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions Cslib.MCSP.Restrictions.CornerCertificates
open Cslib.MCSP.TwoCornerStructure


variable {n g : ℕ}

/-! ### Part 2: `Dropped1`/`0`, leaf bounds, `segTopOR`/`segTopAND`, and monotone OR/AND forest -/
private theorem selectedPins_false_child_true (op : Op)
    (v : Fin (signature.Arity op) → Bool) (a : Fin (signature.Arity op))
    (ha : a ∈ selectedPins op v) (hEval : interpretation op v = false) (hVa : v a = true) :
    op = .not := by
  cases op with
  | const _ => simp [selectedPins] at ha
  | not => rfl
  | and =>
    fin_cases a <;>
      cases hv0 : v 0 <;> cases hv1 : v 1 <;> simp_all [selectedPins, interpretation]
  | or =>
    fin_cases a <;>
      cases hv0 : v 0 <;> cases hv1 : v 1 <;> simp_all [selectedPins, interpretation]
private theorem selectedPins_true_child_false (op : Op)
    (v : Fin (signature.Arity op) → Bool) (a : Fin (signature.Arity op))
    (ha : a ∈ selectedPins op v) (hEval : interpretation op v = true) (hVa : v a = false) :
    op = .not := by
  cases op with
  | const _ => simp [selectedPins] at ha
  | not => rfl
  | and =>
    fin_cases a <;>
      cases hv0 : v 0 <;> cases hv1 : v 1 <;> simp_all [selectedPins, interpretation]
  | or =>
    fin_cases a <;>
      cases hv0 : v 0 <;> cases hv1 : v 1 <;> simp_all [selectedPins, interpretation]
private theorem det_refTrans_total {α : Type*} (R : α → α → Prop)
    (hDet : ∀ {u v1 v2}, R u v1 → R u v2 → v1 = v2)
    {s w1 w2 : α} (h1 : Relation.ReflTransGen R s w1) (h2 : Relation.ReflTransGen R s w2) :
    Relation.ReflTransGen R w1 w2 ∨ Relation.ReflTransGen R w2 w1 := by
  induction h1 using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl h2
  | @head a b hStep hTail ih =>
    rcases Relation.ReflTransGen.cases_head h2 with rfl | ⟨c, hStep2, hTail2⟩
    · exact Or.inr (Relation.ReflTransGen.head hStep hTail)
    · have hEq : b = c := hDet hStep hStep2
      subst hEq
      exact ih hTail2
open scoped Classical in
private theorem exists_segTopOR_of_goodDual {p : Program signature n g} {root : Wire n g} :
    ∀ d : ℕ, ∀ k : Fin g, g - k.val ≤ d →
      k ∈ goodDual p root → (p.lines k).op = .or → ¬ CutNode p root k →
      ∃ t ∈ segTopOR p root, SegAnc p root t k := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k hk hkG hOp hkC
    by_cases hPar : ∃ u, segEdge p root u k
    · obtain ⟨u, huk⟩ := hPar
      have huNb := (not_s0_s1_of_not_badFlip
        (not_badFlip_of_not_otherBad (goodDual_iff.mp huk.1).2)).1
      have hPre := dualChild_precedes (p := p) (k := u) (not_bad_structure p root huNb).1
      rw [huk.2.2.2.2.2] at hPre
      have hLt : k.val < u.val := by
        simpa only [Wire.toNat_gate, Nat.add_lt_add_iff_left] using hPre
      have hGu : u.val < g := u.isLt
      obtain ⟨t, htMem, htAnc⟩ := ih (g - u.val) (by omega) u (le_rfl)
        huk.1 (huk.2.2.2.2.1.trans hOp) huk.2.2.1
      exact ⟨t, htMem, Relation.ReflTransGen.tail htAnc huk⟩
    · refine ⟨k, Finset.mem_filter.mpr ⟨hkG, hOp, hkC, hPar⟩, Relation.ReflTransGen.refl⟩
open scoped Classical in
private theorem exists_segTopAND_of_goodDual {p : Program signature n g} {root : Wire n g} :
    ∀ d : ℕ, ∀ k : Fin g, g - k.val ≤ d →
      k ∈ goodDual p root → (p.lines k).op = .and → ¬ CutNode p root k →
      ∃ t ∈ segTopAND p root, SegAnc p root t k := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k hk hkG hOp hkC
    by_cases hPar : ∃ u, segEdge p root u k
    · obtain ⟨u, huk⟩ := hPar
      have huNb := (not_s0_s1_of_not_badFlip
        (not_badFlip_of_not_otherBad (goodDual_iff.mp huk.1).2)).1
      have hPre := dualChild_precedes (p := p) (k := u) (not_bad_structure p root huNb).1
      rw [huk.2.2.2.2.2] at hPre
      have hLt : k.val < u.val := by
        simpa only [Wire.toNat_gate, Nat.add_lt_add_iff_left] using hPre
      have hGu : u.val < g := u.isLt
      obtain ⟨t, htMem, htAnc⟩ := ih (g - u.val) (by omega) u (le_rfl)
        huk.1 (huk.2.2.2.2.1.trans hOp) huk.2.2.1
      exact ⟨t, htMem, Relation.ReflTransGen.tail htAnc huk⟩
    · refine ⟨k, Finset.mem_filter.mpr ⟨hkG, hOp, hkC, hPar⟩, Relation.ReflTransGen.refl⟩
private theorem segAnc_dualChild_input_eq {p : Program signature n g} {root : Wire n g}
    (_h0 : cornerValue p false root = true) (_h1 : cornerValue p true root = true) :
    ∀ m : ℕ, ∀ u k1 k2 : Fin g, ∀ i1 i2 : Fin n, u.val ≤ m →
      SegAnc p root u k1 → SegAnc p root u k2 →
      dualChild p k1 = .input i1 → dualChild p k2 = .input i2 → k1 = k2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u k1 k2 i1 i2 hu h1A h2A hd1 hd2
    rcases Relation.ReflTransGen.cases_head h1A with rfl | ⟨v1, huv1, hv1⟩ <;>
      rcases Relation.ReflTransGen.cases_head h2A with heq2 | ⟨v2, huv2, hv2⟩
    · exact heq2
    · rw [huv2.2.2.2.2.2] at hd1; cases hd1
    · rw [← heq2, huv1.2.2.2.2.2] at hd2; cases hd2
    · have hvEq : v1 = v2 := by
        have := huv1.2.2.2.2.2.symm.trans huv2.2.2.2.2.2
        cases this
        rfl
      subst hvEq
      have huNb := (not_s0_s1_of_not_badFlip
        (not_badFlip_of_not_otherBad (goodDual_iff.mp huv1.1).2)).1
      have hPre := dualChild_precedes (p := p) (k := u) (not_bad_structure p root huNb).1
      rw [huv1.2.2.2.2.2] at hPre
      have hLt : v1.val < u.val := by
        simpa only [Wire.toNat_gate, Nat.add_lt_add_iff_left] using hPre
      exact ih v1.val (by omega) v1 k1 k2 i1 i2 le_rfl hv1 hv2 hd1 hd2
/-! #### Clean 1-corner leaves and `segTopOR` bound -/
open scoped Classical in
/-- Inputs outside `altNeed1Inputs p root (segTopOR p root \ PureH0Bad p root)`. -/
@[expose] noncomputable def Dropped1 (p : Program signature n g) (root : Wire n g) :
    Finset (Fin n) :=
  Finset.univ \ altNeed1Inputs p root (segTopOR p root \ PureH0Bad p root)
open scoped Classical in
/-- Inputs outside `altNeed0Inputs p root (segTopAND p root \ PureH1Bad p root)`. -/
@[expose] noncomputable def Dropped0 (p : Program signature n g) (root : Wire n g) :
    Finset (Fin n) :=
  Finset.univ \ altNeed0Inputs p root (segTopAND p root \ PureH1Bad p root)
open scoped Classical in
/-- Clean `true`-corner gate outside `AltNeed1` and `CutNode`. -/
@[expose] def CleanNode1 (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  NeedCorner p root true (.gate k, true) ∧
  ¬ AltNeed1 p root (segTopOR p root \ PureH0Bad p root) (.gate k) ∧
  ¬ CutNode p root k
open scoped Classical in
/-- Clean `false`-corner gate outside `AltNeed0` and `CutNode`. -/
@[expose] def CleanNode0 (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  NeedCorner p root false (.gate k, false) ∧
  ¬ AltNeed0 p root (segTopAND p root \ PureH1Bad p root) (.gate k) ∧
  ¬ CutNode p root k
private noncomputable def cleanChild1 (p : Program signature n g) (root : Wire n g) (k : Fin g) :
    Finset (Wire n g) :=
  (reqCorner p root true k).image Prod.fst
private noncomputable def cleanChild0 (p : Program signature n g) (root : Wire n g) (k : Fin g) :
    Finset (Wire n g) :=
  (reqCorner p root false k).image Prod.fst
open scoped Classical in
private def PureStep1 (p : Program signature n g) (root : Wire n g) (u v : Wire n g) : Prop :=
  let S := segTopOR p root \ PureH0Bad p root
  ∃ j : Fin g, u = .gate j ∧ AltNeed1 p root S (.gate j) ∧
    ¬ NeedCorner p root true (.gate j, cornerValue p true (.gate j)) ∧
    cornerValue p true (.gate j) = true ∧ (p.lines j).op = .or ∧ j ∉ S ∧
    ∃ a ∈ selectedPins (p.lines j).op (fun s => cornerValue p true ((p.lines j).wires s)),
      (p.lines j).wires a = v
private def PureReach1 (p : Program signature n g) (root : Wire n g) (u v : Wire n g) : Prop :=
  Relation.ReflTransGen (PureStep1 p root) u v
open scoped Classical in
private def PureStep0 (p : Program signature n g) (root : Wire n g) (u v : Wire n g) : Prop :=
  let S := segTopAND p root \ PureH1Bad p root
  ∃ j : Fin g, u = .gate j ∧ AltNeed0 p root S (.gate j) ∧
    ¬ NeedCorner p root false (.gate j, cornerValue p false (.gate j)) ∧
    cornerValue p false (.gate j) = false ∧ (p.lines j).op = .and ∧ j ∉ S ∧
    ∃ a ∈ selectedPins (p.lines j).op (fun s => cornerValue p false ((p.lines j).wires s)),
      (p.lines j).wires a = v
private def PureReach0 (p : Program signature n g) (root : Wire n g) (u v : Wire n g) : Prop :=
  Relation.ReflTransGen (PureStep0 p root) u v
open scoped Classical in
private noncomputable def altEntry1 (p : Program signature n g) (root : Wire n g) :
    Finset (Wire n g) :=
  let S := segTopOR p root \ PureH0Bad p root
  Finset.univ.filter fun w =>
    AltNeed1 p root S w ∧
      ∃ k : Fin g, ¬ CutNode p root k ∧ ¬ AltNeed1 p root S (.gate k) ∧
        (w, true) ∈ reqCorner p root true k
open scoped Classical in
private noncomputable def altEntry0 (p : Program signature n g) (root : Wire n g) :
    Finset (Wire n g) :=
  let S := segTopAND p root \ PureH1Bad p root
  Finset.univ.filter fun w =>
    AltNeed0 p root S w ∧
      ∃ k : Fin g, ¬ CutNode p root k ∧ ¬ AltNeed0 p root S (.gate k) ∧
        (w, false) ∈ reqCorner p root false k
open scoped Classical in
private noncomputable def subtreeLeaves1 (p : Program signature n g) (root : Wire n g) :
    Finset (Wire n g) :=
  (Dropped1 p root).image Wire.input ∪
    (cornerCutNodes p root true).image Wire.gate ∪
    altEntry1 p root
open scoped Classical in
private noncomputable def subtreeLeaves0 (p : Program signature n g) (root : Wire n g) :
    Finset (Wire n g) :=
  (Dropped0 p root).image Wire.input ∪
    (cornerCutNodes p root false).image Wire.gate ∪
    altEntry0 p root
private theorem selectedPins_card_le_one_of_op (op : Op) (v : Fin (signature.Arity op) → Bool)
    (h : (op = .and ∧ interpretation op v = false) ∨ (op = .or ∧ interpretation op v = true)) :
    (selectedPins op v).card ≤ 1 := by
  refine op_selectedPins_card_le_one op v ?_
  rcases h with ⟨rfl, hf⟩ | ⟨rfl, ht⟩
  · simp [hf]
  · simp [ht]
private theorem pureStep1_det {p : Program signature n g} {root u v1 v2 : Wire n g}
    (h1 : PureStep1 p root u v1) (h2 : PureStep1 p root u v2) : v1 = v2 := by
  rcases h1 with ⟨j1, hEq1, _, _, hVal1, hOp1, _, a1, ha1, rfl⟩
  rcases h2 with ⟨j2, hEq2, _, _, _, _, _, a2, ha2, rfl⟩
  have hj : j1 = j2 := by cases hEq1.symm.trans hEq2; rfl
  subst hj
  have hCard : (selectedPins (p.lines j1).op
      (fun s => cornerValue p true ((p.lines j1).wires s))).card ≤ 1 := by
    have hEval : interpretation (p.lines j1).op
        (fun s => cornerValue p true ((p.lines j1).wires s)) = true := by
      simpa [cornerValue_gate] using hVal1
    exact selectedPins_card_le_one_of_op (p.lines j1).op _ (Or.inr ⟨hOp1, hEval⟩)
  have haEq : a1 = a2 := Finset.card_le_one.mp hCard a1 ha1 a2 ha2
  rw [haEq]
private theorem pureStep0_det {p : Program signature n g} {root u v1 v2 : Wire n g}
    (h1 : PureStep0 p root u v1) (h2 : PureStep0 p root u v2) : v1 = v2 := by
  rcases h1 with ⟨j1, hEq1, _, _, hVal1, hOp1, _, a1, ha1, rfl⟩
  rcases h2 with ⟨j2, hEq2, _, _, _, _, _, a2, ha2, rfl⟩
  have hj : j1 = j2 := by cases hEq1.symm.trans hEq2; rfl
  subst hj
  have hCard : (selectedPins (p.lines j1).op
      (fun s => cornerValue p false ((p.lines j1).wires s))).card ≤ 1 := by
    have hEval : interpretation (p.lines j1).op
        (fun s => cornerValue p false ((p.lines j1).wires s)) = false := by
      simpa [cornerValue_gate] using hVal1
    exact selectedPins_card_le_one_of_op (p.lines j1).op _ (Or.inl ⟨hOp1, hEval⟩)
  have haEq : a1 = a2 := Finset.card_le_one.mp hCard a1 ha1 a2 ha2
  rw [haEq]
open scoped Classical in
private theorem altNeed1_pureReach {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {u : Wire n g}
    (hu : AltNeed1 p root (segTopOR p root \ PureH0Bad p root) u) :
    ¬ NeedCorner p root true (u, cornerValue p true u) →
      ∃ r ∈ (segTopOR p root \ PureH0Bad p root).filter
          (fun t => AltNeed1 p root (segTopOR p root \ PureH0Bad p root) (.gate t)),
        PureReach1 p root (sideChild p r) u ∧ cornerValue p true u = true := by
  let S := segTopOR p root \ PureH0Bad p root
  let sHit := S.filter fun t => AltNeed1 p root S (.gate t)
  induction hu with
  | output =>
    intro hNotN
    exact (hNotN (h1.symm ▸ NeedCorner.output)).elim
  | @branchS r hr hrS =>
    intro _
    have hrG := segTopOR_goodDual (Finset.mem_sdiff.mp hrS).1
    exact ⟨r, Finset.mem_filter.mpr ⟨hrS, hr⟩, Relation.ReflTransGen.refl,
      ((goodDual_sideChild_val h0 h1 hrG.1).1 hrG.2.1).2⟩
  | @branchRest j hj hjS a ha ih =>
    intro hNotNu
    have hNotNj : ¬ NeedCorner p root true (.gate j, cornerValue p true (.gate j)) := by
      intro hjN
      exact hNotNu (needCorner_child_of_reqCorner (corner_arg_mem_reqCorner hjN ha))
    obtain ⟨r, hrMem, hReach, hValj⟩ := ih hNotNj
    have hNotReach : ¬ ReachesCut1 p root (.gate j) := h1_disjoint_cutGate h1 hj hNotNj
    have hjNotCut : j ∉ CutGate p root := fun hjC => hNotReach (ReachesCut1.hit hjC)
    have hbf := not_badFlip_of_not_cutGate hjNotCut
    have hjPure : IsPureOR0 p root j := by
      rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
      · exact (hNotNj ((needCorner_eq_cornerValue h1 hDA.2.2).symm ▸ hDA.2.2)).elim
      · exact (hNotNj ((needCorner_eq_cornerValue h1 hDO.2.2).symm ▸ hDO.2.2)).elim
      · exact (hNotNj ((needCorner_eq_cornerValue h1 hPA.2.2).symm ▸ hPA.2.2)).elim
      · exact hPO
    have hEval : interpretation (p.lines j).op
        (fun s => cornerValue p true ((p.lines j).wires s)) = true := by
      simpa [cornerValue_gate] using hValj
    have hValChild : cornerValue p true ((p.lines j).wires a) = true := by
      by_contra hFalse
      have hF := Bool.eq_false_iff.mpr hFalse
      have hNot := selectedPins_true_child_false (p.lines j).op
        (fun s => cornerValue p true ((p.lines j).wires s)) a ha hEval hF
      rw [hjPure.1] at hNot; cases hNot
    have hStep : PureStep1 p root (.gate j) ((p.lines j).wires a) :=
      ⟨j, rfl, hj, hNotNj, hValj, hjPure.1, hjS, a, ha, rfl⟩
    exact ⟨r, hrMem, Relation.ReflTransGen.tail hReach hStep, hValChild⟩
open scoped Classical in
private theorem altNeed0_pureReach {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {u : Wire n g}
    (hu : AltNeed0 p root (segTopAND p root \ PureH1Bad p root) u) :
    ¬ NeedCorner p root false (u, cornerValue p false u) →
      ∃ r ∈ (segTopAND p root \ PureH1Bad p root).filter
          (fun t => AltNeed0 p root (segTopAND p root \ PureH1Bad p root) (.gate t)),
        PureReach0 p root (sideChild p r) u ∧ cornerValue p false u = false := by
  let S := segTopAND p root \ PureH1Bad p root
  induction hu with
  | output =>
    intro hNotN
    exact (hNotN (h0.symm ▸ NeedCorner.output)).elim
  | @branchS r hr hrS =>
    intro _
    have hrG := segTopAND_goodDual (Finset.mem_sdiff.mp hrS).1
    exact ⟨r, Finset.mem_filter.mpr ⟨hrS, hr⟩, Relation.ReflTransGen.refl,
      ((goodDual_sideChild_val h0 h1 hrG.1).2 hrG.2.1).1⟩
  | @branchRest j hj hjS a ha ih =>
    intro hNotNu
    have hNotNj : ¬ NeedCorner p root false (.gate j, cornerValue p false (.gate j)) := by
      intro hjN
      exact hNotNu (needCorner_child_of_reqCorner (corner_arg_mem_reqCorner hjN ha))
    obtain ⟨r, hrMem, hReach, hValj⟩ := ih hNotNj
    have hNotReach : ¬ ReachesCut0 p root (.gate j) := h0_disjoint_cutGate h0 hj hNotNj
    have hjNotCut : j ∉ CutGate p root := fun hjC => hNotReach (ReachesCut0.hit hjC)
    have hbf := not_badFlip_of_not_cutGate hjNotCut
    have hjPure : IsPureAND1 p root j := by
      rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
      · exact (hNotNj ((needCorner_eq_cornerValue h0 hDA.2.1).symm ▸ hDA.2.1)).elim
      · exact (hNotNj ((needCorner_eq_cornerValue h0 hDO.2.1).symm ▸ hDO.2.1)).elim
      · exact hPA
      · exact (hNotNj ((needCorner_eq_cornerValue h0 hPO.2.1).symm ▸ hPO.2.1)).elim
    have hEval : interpretation (p.lines j).op
        (fun s => cornerValue p false ((p.lines j).wires s)) = false := by
      simpa [cornerValue_gate] using hValj
    have hValChild : cornerValue p false ((p.lines j).wires a) = false := by
      by_contra hTrue
      have hT := Bool.eq_true_of_not_eq_false hTrue
      have hNot := selectedPins_false_child_true (p.lines j).op
        (fun s => cornerValue p false ((p.lines j).wires s)) a ha hEval hT
      rw [hjPure.1] at hNot; cases hNot
    have hStep : PureStep0 p root (.gate j) ((p.lines j).wires a) :=
      ⟨j, rfl, hj, hNotNj, hValj, hjPure.1, hjS, a, ha, rfl⟩
    exact ⟨r, hrMem, Relation.ReflTransGen.tail hReach hStep, hValChild⟩
open scoped Classical in
private theorem card_altEntry1_le_sHit {f : BooleanFunction n}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    let p := c.program
    let root := c.outputs 0
    let S := segTopOR p root \ PureH0Bad p root
    let sHit := S.filter fun t => AltNeed1 p root S (.gate t)
    (altEntry1 p root).card ≤ sHit.card + (badNot p root).card := by
  classical
  intro p root S sHit
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  let badNotWires : Finset (Wire n c.size) :=
    (badNot p root).biUnion fun k => Finset.univ.image (p.lines k).wires
  let fromPure := (altEntry1 p root).filter fun w =>
    ∃ r ∈ sHit, PureReach1 p root (sideChild p r) w
  have hSub : altEntry1 p root ⊆ fromPure ∪ badNotWires := by
    intro w hw
    obtain ⟨hwAlt, k, hkNotC, hkNotAlt, hkReq⟩ := (Finset.mem_filter.mp hw).2
    have hwN : NeedCorner p root true (w, true) := needCorner_child_of_reqCorner hkReq
    have hwVal : cornerValue p true w = true := (needCorner_eq_cornerValue h1 hwN).symm
    cases hwAlt with
    | output =>
      exact (root_notMem_allArgs p root
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, reqCorner_subset_req_right hkReq⟩)).elim
    | @branchS r hr hrS =>
      apply Finset.mem_union_left
      exact Finset.mem_filter.mpr
        ⟨hw, r, Finset.mem_filter.mpr ⟨hrS, hr⟩, Relation.ReflTransGen.refl⟩
    | @branchRest k1 hk1 hk1S a ha =>
      by_cases hNk1 : NeedCorner p root true (.gate k1, cornerValue p true (.gate k1))
      · by_cases hVk1 : cornerValue p true (.gate k1) = true
        · have hk1Req : ((p.lines k1).wires a, true) ∈ reqCorner p root true k1 := by
            simpa [hVk1, hwVal] using corner_arg_mem_reqCorner hNk1 ha
          have hkEq : k = k1 :=
            req_unique_parent (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hkNotC))
            (reqCorner_subset_req_right hkReq) (reqCorner_subset_req_right hk1Req)
          exact (hkNotAlt (hkEq ▸ hk1)).elim
        · have hFk1 : cornerValue p true (.gate k1) = false := Bool.eq_false_iff.mpr hVk1
          have hEval : interpretation (p.lines k1).op
              (fun s => cornerValue p true ((p.lines k1).wires s)) = false := by
            simpa [cornerValue_gate] using hFk1
          have hOpNot := selectedPins_false_child_true (p.lines k1).op
            (fun s => cornerValue p true ((p.lines k1).wires s)) a ha hEval hwVal
          have hk1Bad : k1 ∈ badGates p root := by
            by_contra hnb
            rcases (not_bad_structure p root hnb).1 with hOp | hOp <;>
              (rw [hOpNot] at hOp; cases hOp)
          apply Finset.mem_union_right
          exact Finset.mem_biUnion.mpr ⟨k1, Finset.mem_filter.mpr ⟨hk1Bad, hOpNot⟩,
            Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
      · obtain ⟨r, hrMem, hReach, _⟩ := altNeed1_pureReach h0 h1 hk1 hNk1
        have hEval : interpretation (p.lines k1).op
            (fun s => cornerValue p true ((p.lines k1).wires s)) = true := by
          have hNotReach := h1_disjoint_cutGate h1 hk1 hNk1
          have hk1NotCut : k1 ∉ CutGate p root := fun hkC => hNotReach (ReachesCut1.hit hkC)
          have hbf := not_badFlip_of_not_cutGate hk1NotCut
          have hjPure : IsPureOR0 p root k1 := by
            rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
            · exact (hNk1 ((needCorner_eq_cornerValue h1 hDA.2.2).symm ▸ hDA.2.2)).elim
            · exact (hNk1 ((needCorner_eq_cornerValue h1 hDO.2.2).symm ▸ hDO.2.2)).elim
            · exact (hNk1 ((needCorner_eq_cornerValue h1 hPA.2.2).symm ▸ hPA.2.2)).elim
            · exact hPO
          by_contra hF
          have hF' := Bool.eq_false_iff.mpr hF
          have hOpNot := selectedPins_false_child_true (p.lines k1).op _ a ha hF' hwVal
          rw [hjPure.1] at hOpNot; cases hOpNot
        have hVk1T : cornerValue p true (.gate k1) = true := by
          rw [cornerValue_gate]; exact hEval
        have hNotReach := h1_disjoint_cutGate h1 hk1 hNk1
        have hk1NotCut : k1 ∉ CutGate p root := fun hkC => hNotReach (ReachesCut1.hit hkC)
        have hbf := not_badFlip_of_not_cutGate hk1NotCut
        have hjPure : IsPureOR0 p root k1 := by
          rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
          · exact (hNk1 ((needCorner_eq_cornerValue h1 hDA.2.2).symm ▸ hDA.2.2)).elim
          · exact (hNk1 ((needCorner_eq_cornerValue h1 hDO.2.2).symm ▸ hDO.2.2)).elim
          · exact (hNk1 ((needCorner_eq_cornerValue h1 hPA.2.2).symm ▸ hPA.2.2)).elim
          · exact hPO
        have hStep : PureStep1 p root (.gate k1) ((p.lines k1).wires a) :=
          ⟨k1, rfl, hk1, hNk1, hVk1T, hjPure.1, hk1S, a, ha, rfl⟩
        apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hw, r, hrMem, Relation.ReflTransGen.tail hReach hStep⟩
  have hExPure : ∀ w ∈ fromPure, ∃ r ∈ sHit, PureReach1 p root (sideChild p r) w :=
    fun _ hw => (Finset.mem_filter.mp hw).2
  choose rOf hrProp using fun w (hw : w ∈ fromPure) => hExPure w hw
  have hFromPureLe : fromPure.card ≤ sHit.card := by
    by_cases hEmpty : fromPure = ∅
    · simp [hEmpty]
    · obtain ⟨w0, hw0⟩ := Finset.ne_empty_iff_nonempty.mp hEmpty
      let rDef : Fin c.size := rOf w0 hw0
      let rFun (w : Wire n c.size) : Fin c.size := if hw : w ∈ fromPure then rOf w hw else rDef
      have hrFun {w} (hw : w ∈ fromPure) : rFun w = rOf w hw := by
        simp only [rFun]; split_ifs; rfl
      refine Finset.card_le_card_of_injOn rFun
        (fun w hw => by rw [hrFun hw]; exact (hrProp w hw).1) ?_
      intro w1 hw1 w2 hw2 hEq
      have hEq' : rOf w1 hw1 = rOf w2 hw2 := by rwa [hrFun hw1, hrFun hw2] at hEq
      have hR1 := (hrProp w1 hw1).2
      have hR2 := (hrProp w2 hw2).2
      rw [← hEq'] at hR2
      have hN1 : NeedCorner p root true (w1, cornerValue p true w1) := by
        obtain ⟨k1, _, _, _, hkReq1⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1).1).2
        have hNW1 := needCorner_child_of_reqCorner hkReq1
        rwa [← needCorner_eq_cornerValue h1 hNW1]
      have hN2 : NeedCorner p root true (w2, cornerValue p true w2) := by
        obtain ⟨k2, _, _, _, hkReq2⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2).1).2
        have hNW2 := needCorner_child_of_reqCorner hkReq2
        rwa [← needCorner_eq_cornerValue h1 hNW2]
      have hNoOut : ∀ {u v}, NeedCorner p root true (u, cornerValue p true u) →
          ¬ PureStep1 p root u v := by
        intro u v hNu hStep
        rcases hStep with ⟨j, rfl, _, hNotN, _, _, _, _, _, _⟩
        exact hNotN hNu
      rcases det_refTrans_total (PureStep1 p root) pureStep1_det hR1 hR2 with h12 | h21
      · rcases Relation.ReflTransGen.cases_head h12 with rfl | ⟨v, hStep, _⟩
        · rfl
        · exact (hNoOut hN1 hStep).elim
      · rcases Relation.ReflTransGen.cases_head h21 with hEqW | ⟨v, hStep, _⟩
        · exact hEqW.symm
        · exact (hNoOut hN2 hStep).elim
  have hBadNotLe : badNotWires.card ≤ (badNot p root).card := by
    calc
      badNotWires.card ≤ ∑ k ∈ badNot p root, (Finset.univ.image (p.lines k).wires).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ badNot p root, 1 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hOp : (p.lines k).op = .not := (Finset.mem_filter.mp hk).2
        refine Finset.card_image_le.trans ?_
        simp [hOp]
      _ = (badNot p root).card := by simp
  have hSubLe := (Finset.card_le_card hSub).trans (Finset.card_union_le ..)
  dsimp only [p, root, S, sHit] at hSubLe hFromPureLe hBadNotLe ⊢
  omega
open scoped Classical in
private theorem card_altEntry1_le {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    (altEntry1 c.program (c.outputs 0)).card ≤ B + 114 * slack c.program (c.outputs 0) := by
  have hAE := card_altEntry1_le_sHit c hc hf0 hf1
  have hSHit := card_sHit1_le c hc hSparse hf0 hf1
  have hBadNot : (badNot c.program (c.outputs 0)).card ≤ (badGates c.program (c.outputs 0)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hBG := card_badGates_le_slack c.program (c.outputs 0)
  dsimp only at hAE hSHit
  omega
open scoped Classical in
private theorem card_altEntry0_le_sHit {f : BooleanFunction n}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    let p := c.program
    let root := c.outputs 0
    let S := segTopAND p root \ PureH1Bad p root
    let sHit := S.filter fun t => AltNeed0 p root S (.gate t)
    (altEntry0 p root).card ≤ sHit.card + (badNot p root).card := by
  classical
  intro p root S sHit
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  let badNotWires : Finset (Wire n c.size) :=
    (badNot p root).biUnion fun k => Finset.univ.image (p.lines k).wires
  let fromPure := (altEntry0 p root).filter fun w =>
    ∃ r ∈ sHit, PureReach0 p root (sideChild p r) w
  have hSub : altEntry0 p root ⊆ fromPure ∪ badNotWires := by
    intro w hw
    obtain ⟨hwAlt, k, hkNotC, hkNotAlt, hkReq⟩ := (Finset.mem_filter.mp hw).2
    have hwN : NeedCorner p root false (w, false) := needCorner_child_of_reqCorner hkReq
    have hwVal : cornerValue p false w = false := (needCorner_eq_cornerValue h0 hwN).symm
    cases hwAlt with
    | output =>
      rw [h0] at hwVal
      cases hwVal
    | @branchS r hr hrS =>
      apply Finset.mem_union_left
      exact Finset.mem_filter.mpr
        ⟨hw, r, Finset.mem_filter.mpr ⟨hrS, hr⟩, Relation.ReflTransGen.refl⟩
    | @branchRest k1 hk1 hk1S a ha =>
      by_cases hNk1 : NeedCorner p root false (.gate k1, cornerValue p false (.gate k1))
      · by_cases hVk1 : cornerValue p false (.gate k1) = false
        · have hk1Req : ((p.lines k1).wires a, false) ∈ reqCorner p root false k1 := by
            simpa [hVk1, hwVal] using corner_arg_mem_reqCorner hNk1 ha
          have hkEq : k = k1 :=
            req_unique_parent (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hkNotC))
            (reqCorner_subset_req_left hkReq) (reqCorner_subset_req_left hk1Req)
          exact (hkNotAlt (hkEq ▸ hk1)).elim
        · have hTk1 : cornerValue p false (.gate k1) = true := Bool.eq_true_of_not_eq_false hVk1
          have hEval : interpretation (p.lines k1).op
              (fun s => cornerValue p false ((p.lines k1).wires s)) = true := by
            simpa [cornerValue_gate] using hTk1
          have hOpNot := selectedPins_true_child_false (p.lines k1).op
            (fun s => cornerValue p false ((p.lines k1).wires s)) a ha hEval hwVal
          have hk1Bad : k1 ∈ badGates p root := by
            by_contra hnb
            rcases (not_bad_structure p root hnb).1 with hOp | hOp <;>
              (rw [hOpNot] at hOp; cases hOp)
          apply Finset.mem_union_right
          exact Finset.mem_biUnion.mpr ⟨k1, Finset.mem_filter.mpr ⟨hk1Bad, hOpNot⟩,
            Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
      · obtain ⟨r, hrMem, hReach, _⟩ := altNeed0_pureReach h0 h1 hk1 hNk1
        have hEval : interpretation (p.lines k1).op
            (fun s => cornerValue p false ((p.lines k1).wires s)) = false := by
          have hNotReach := h0_disjoint_cutGate h0 hk1 hNk1
          have hk1NotCut : k1 ∉ CutGate p root := fun hkC => hNotReach (ReachesCut0.hit hkC)
          have hbf := not_badFlip_of_not_cutGate hk1NotCut
          have hjPure : IsPureAND1 p root k1 := by
            rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
            · exact (hNk1 ((needCorner_eq_cornerValue h0 hDA.2.1).symm ▸ hDA.2.1)).elim
            · exact (hNk1 ((needCorner_eq_cornerValue h0 hDO.2.1).symm ▸ hDO.2.1)).elim
            · exact hPA
            · exact (hNk1 ((needCorner_eq_cornerValue h0 hPO.2.1).symm ▸ hPO.2.1)).elim
          by_contra hT
          have hT' := Bool.eq_true_of_not_eq_false hT
          have hOpNot := selectedPins_true_child_false (p.lines k1).op _ a ha hT' hwVal
          rw [hjPure.1] at hOpNot; cases hOpNot
        have hVk1F : cornerValue p false (.gate k1) = false := by
          rw [cornerValue_gate]; exact hEval
        have hNotReach := h0_disjoint_cutGate h0 hk1 hNk1
        have hk1NotCut : k1 ∉ CutGate p root := fun hkC => hNotReach (ReachesCut0.hit hkC)
        have hbf := not_badFlip_of_not_cutGate hk1NotCut
        have hjPure : IsPureAND1 p root k1 := by
          rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
          · exact (hNk1 ((needCorner_eq_cornerValue h0 hDA.2.1).symm ▸ hDA.2.1)).elim
          · exact (hNk1 ((needCorner_eq_cornerValue h0 hDO.2.1).symm ▸ hDO.2.1)).elim
          · exact hPA
          · exact (hNk1 ((needCorner_eq_cornerValue h0 hPO.2.1).symm ▸ hPO.2.1)).elim
        have hStep : PureStep0 p root (.gate k1) ((p.lines k1).wires a) :=
          ⟨k1, rfl, hk1, hNk1, hVk1F, hjPure.1, hk1S, a, ha, rfl⟩
        apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hw, r, hrMem, Relation.ReflTransGen.tail hReach hStep⟩
  have hExPure : ∀ w ∈ fromPure, ∃ r ∈ sHit, PureReach0 p root (sideChild p r) w :=
    fun _ hw => (Finset.mem_filter.mp hw).2
  choose rOf hrProp using fun w (hw : w ∈ fromPure) => hExPure w hw
  have hFromPureLe : fromPure.card ≤ sHit.card := by
    by_cases hEmpty : fromPure = ∅
    · simp [hEmpty]
    · obtain ⟨w0, hw0⟩ := Finset.ne_empty_iff_nonempty.mp hEmpty
      let rDef : Fin c.size := rOf w0 hw0
      let rFun (w : Wire n c.size) : Fin c.size := if hw : w ∈ fromPure then rOf w hw else rDef
      have hrFun {w} (hw : w ∈ fromPure) : rFun w = rOf w hw := by
        simp only [rFun]; split_ifs; rfl
      refine Finset.card_le_card_of_injOn rFun
        (fun w hw => by rw [hrFun hw]; exact (hrProp w hw).1) ?_
      intro w1 hw1 w2 hw2 hEq
      have hEq' : rOf w1 hw1 = rOf w2 hw2 := by rwa [hrFun hw1, hrFun hw2] at hEq
      have hR1 := (hrProp w1 hw1).2
      have hR2 := (hrProp w2 hw2).2
      rw [← hEq'] at hR2
      have hN1 : NeedCorner p root false (w1, cornerValue p false w1) := by
        obtain ⟨k1, _, _, _, hkReq1⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1).1).2
        have hNW1 := needCorner_child_of_reqCorner hkReq1
        rwa [← needCorner_eq_cornerValue h0 hNW1]
      have hN2 : NeedCorner p root false (w2, cornerValue p false w2) := by
        obtain ⟨k2, _, _, _, hkReq2⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2).1).2
        have hNW2 := needCorner_child_of_reqCorner hkReq2
        rwa [← needCorner_eq_cornerValue h0 hNW2]
      have hNoOut : ∀ {u v}, NeedCorner p root false (u, cornerValue p false u) →
          ¬ PureStep0 p root u v := by
        intro u v hNu hStep
        rcases hStep with ⟨j, rfl, _, hNotN, _, _, _, _, _, _⟩
        exact hNotN hNu
      rcases det_refTrans_total (PureStep0 p root) pureStep0_det hR1 hR2 with h12 | h21
      · rcases Relation.ReflTransGen.cases_head h12 with rfl | ⟨v, hStep, _⟩
        · rfl
        · exact (hNoOut hN1 hStep).elim
      · rcases Relation.ReflTransGen.cases_head h21 with hEqW | ⟨v, hStep, _⟩
        · exact hEqW.symm
        · exact (hNoOut hN2 hStep).elim
  have hBadNotLe : badNotWires.card ≤ (badNot p root).card := by
    calc
      badNotWires.card ≤ ∑ k ∈ badNot p root, (Finset.univ.image (p.lines k).wires).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ badNot p root, 1 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hOp : (p.lines k).op = .not := (Finset.mem_filter.mp hk).2
        refine Finset.card_image_le.trans ?_
        simp [hOp]
      _ = (badNot p root).card := by simp
  have hSubLe := (Finset.card_le_card hSub).trans (Finset.card_union_le ..)
  dsimp only [p, root, S, sHit] at hSubLe hFromPureLe hBadNotLe ⊢
  omega
open scoped Classical in
private theorem card_altEntry0_le {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    (altEntry0 c.program (c.outputs 0)).card ≤ B + 114 * slack c.program (c.outputs 0) := by
  have hAE := card_altEntry0_le_sHit c hc hf0 hf1
  have hSHit := card_sHit0_le c hc hSparse hf0 hf1
  have hBadNot : (badNot c.program (c.outputs 0)).card ≤ (badGates c.program (c.outputs 0)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hBG := card_badGates_le_slack c.program (c.outputs 0)
  dsimp only at hAE hSHit
  omega
open scoped Classical in
private theorem cleanNode1_props {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : CleanNode1 p root k) :
    (k ∉ badGates p root ∧ k ∉ badFlip p root ∧ ¬ HasRepeat p root k) ∧
      ((p.lines k).op = .and → (cleanChild1 p root k).card = 2) ∧
      ((p.lines k).op = .or → k ∈ goodDual p root ∧
        (cleanChild1 p root k).card = 1 ∧ dualChild p k ∈ cleanChild1 p root k) := by
  have hkNotC := not_cutGate_of_not_cutNode hk.2.2
  have hbf := not_badFlip_of_not_cutGate hkNotC
  have hnb := (not_s0_s1_of_not_badFlip hbf).1
  have hhr := cutGate_not_hasRepeat hkNotC
  refine ⟨⟨hnb, hbf, hhr⟩, ?_, ?_⟩
  · intro hOp
    have hVal : cornerValue p true (.gate k) = true := (needCorner_eq_cornerValue h1 hk.1).symm
    have hg : NeedCorner p root true (.gate k, cornerValue p true (.gate k)) := hVal.symm ▸ hk.1
    have hEval : interpretation (p.lines k).op
        (fun s => cornerValue p true ((p.lines k).wires s)) = true := by
      simpa [cornerValue_gate] using hVal
    have hEqSet : cleanChild1 p root k = Finset.univ.image (p.lines k).wires := by
      ext w
      simp only [cleanChild1, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨w0, v0⟩, hbReq, rfl⟩
        simp only [reqCorner, hg, ite_true, cornerArguments] at hbReq
        obtain ⟨a, _, hEq⟩ := Finset.mem_image.mp hbReq
        exact ⟨a, congrArg Prod.fst hEq⟩
      · rintro ⟨a, rfl⟩
        have hPin : a ∈ selectedPins (p.lines k).op
            (fun s => cornerValue p true ((p.lines k).wires s)) := by
          have hMem : ∀ (op : Op) (v : Fin (signature.Arity op) → Bool)
              (_ : op = .and) (_ : interpretation op v = true)
              (s : Fin (signature.Arity op)), s ∈ selectedPins op v := by
            intro op v hop hv s
            subst hop
            cases hv0 : v 0 <;> cases hv1 : v 1 <;> simp_all [selectedPins, interpretation]
          exact hMem _ _ hOp hEval a
        refine ⟨((p.lines k).wires a, cornerValue p true ((p.lines k).wires a)), ?_, rfl⟩
        simp only [reqCorner, hg, ite_true, cornerArguments]
        exact Finset.mem_image.mpr ⟨a, hPin, rfl⟩
    have hInj : Function.Injective (p.lines k).wires := by
      intro a0 a1 hEq
      by_contra hne
      exact (not_bad_structure p root hnb).2.2.2 a0 a1 hne hEq
    rw [hEqSet, Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin, hOp]
  · intro hOp
    have hDOR : IsDualOR p root k := by
      rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
      · exfalso; rw [hDA.1] at hOp; cases hOp
      · exact hDO
      · exfalso; rw [hPA.1] at hOp; cases hOp
      · exact (hPO.2.2 hk.1).elim
    have hkG : k ∈ goodDual p root := goodDual_iff.mpr ⟨Or.inr hDOR, cutGate_not_otherBad hkNotC⟩
    have hDualMem : (dualChild p k, true) ∈ reqCorner p root true k :=
      (segEdge_req_dualChild h0 h1 hkG).2
    have hInClean : dualChild p k ∈ cleanChild1 p root k :=
      Finset.mem_image.mpr ⟨(dualChild p k, true), hDualMem, rfl⟩
    have hVal : cornerValue p true (.gate k) = true := (needCorner_eq_cornerValue h1 hk.1).symm
    have hg : NeedCorner p root true (.gate k, cornerValue p true (.gate k)) := hVal.symm ▸ hk.1
    have hEval : interpretation (p.lines k).op
        (fun s => cornerValue p true ((p.lines k).wires s)) = true := by
      simpa [cornerValue_gate] using hVal
    have hCardLeOne : (cleanChild1 p root k).card ≤ 1 := by
      refine Finset.card_image_le.trans ?_
      simp only [reqCorner, hg, ite_true, cornerArguments]
      refine Finset.card_image_le.trans
        (selectedPins_card_le_one_of_op (p.lines k).op _ (Or.inr ⟨hOp, hEval⟩))
    have hCardPos : 1 ≤ (cleanChild1 p root k).card := Finset.card_pos.mpr ⟨_, hInClean⟩
    exact ⟨hkG, by omega, hInClean⟩
open scoped Classical in
private theorem cleanNode0_props {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : CleanNode0 p root k) :
    (k ∉ badGates p root ∧ k ∉ badFlip p root ∧ ¬ HasRepeat p root k) ∧
      ((p.lines k).op = .or → (cleanChild0 p root k).card = 2) ∧
      ((p.lines k).op = .and → k ∈ goodDual p root ∧
        (cleanChild0 p root k).card = 1 ∧ dualChild p k ∈ cleanChild0 p root k) := by
  have hkNotC := not_cutGate_of_not_cutNode hk.2.2
  have hbf := not_badFlip_of_not_cutGate hkNotC
  have hnb := (not_s0_s1_of_not_badFlip hbf).1
  have hhr := cutGate_not_hasRepeat hkNotC
  refine ⟨⟨hnb, hbf, hhr⟩, ?_, ?_⟩
  · intro hOp
    have hVal : cornerValue p false (.gate k) = false := (needCorner_eq_cornerValue h0 hk.1).symm
    have hg : NeedCorner p root false (.gate k, cornerValue p false (.gate k)) := hVal.symm ▸ hk.1
    have hEval : interpretation (p.lines k).op
        (fun s => cornerValue p false ((p.lines k).wires s)) = false := by
      simpa [cornerValue_gate] using hVal
    have hEqSet : cleanChild0 p root k = Finset.univ.image (p.lines k).wires := by
      ext w
      simp only [cleanChild0, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨w0, v0⟩, hbReq, rfl⟩
        simp only [reqCorner, hg, ite_true, cornerArguments] at hbReq
        obtain ⟨a, _, hEq⟩ := Finset.mem_image.mp hbReq
        exact ⟨a, congrArg Prod.fst hEq⟩
      · rintro ⟨a, rfl⟩
        have hPin : a ∈ selectedPins (p.lines k).op
            (fun s => cornerValue p false ((p.lines k).wires s)) := by
          have hMem : ∀ (op : Op) (v : Fin (signature.Arity op) → Bool)
              (_ : op = .or) (_ : interpretation op v = false)
              (s : Fin (signature.Arity op)), s ∈ selectedPins op v := by
            intro op v hop hv s
            subst hop
            cases hv0 : v 0 <;> cases hv1 : v 1 <;> simp_all [selectedPins, interpretation]
          exact hMem _ _ hOp hEval a
        refine ⟨((p.lines k).wires a, cornerValue p false ((p.lines k).wires a)), ?_, rfl⟩
        simp only [reqCorner, hg, ite_true, cornerArguments]
        exact Finset.mem_image.mpr ⟨a, hPin, rfl⟩
    have hInj : Function.Injective (p.lines k).wires := by
      intro a0 a1 hEq
      by_contra hne
      exact (not_bad_structure p root hnb).2.2.2 a0 a1 hne hEq
    rw [hEqSet, Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin, hOp]
  · intro hOp
    have hDA : IsDualAND p root k := by
      rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
      · exact hDA
      · exfalso; rw [hDO.1] at hOp; cases hOp
      · exact (hPA.2.1 hk.1).elim
      · exfalso; rw [hPO.1] at hOp; cases hOp
    have hkG : k ∈ goodDual p root := goodDual_iff.mpr ⟨Or.inl hDA, cutGate_not_otherBad hkNotC⟩
    have hDualMem : (dualChild p k, false) ∈ reqCorner p root false k :=
      (segEdge_req_dualChild h0 h1 hkG).1
    have hInClean : dualChild p k ∈ cleanChild0 p root k :=
      Finset.mem_image.mpr ⟨(dualChild p k, false), hDualMem, rfl⟩
    have hVal : cornerValue p false (.gate k) = false := (needCorner_eq_cornerValue h0 hk.1).symm
    have hg : NeedCorner p root false (.gate k, cornerValue p false (.gate k)) := hVal.symm ▸ hk.1
    have hEval : interpretation (p.lines k).op
        (fun s => cornerValue p false ((p.lines k).wires s)) = false := by
      simpa [cornerValue_gate] using hVal
    have hCardLeOne : (cleanChild0 p root k).card ≤ 1 := by
      refine Finset.card_image_le.trans ?_
      simp only [reqCorner, hg, ite_true, cornerArguments]
      refine Finset.card_image_le.trans
        (selectedPins_card_le_one_of_op (p.lines k).op _ (Or.inl ⟨hOp, hEval⟩))
    have hCardPos : 1 ≤ (cleanChild0 p root k).card := Finset.card_pos.mpr ⟨_, hInClean⟩
    exact ⟨hkG, by omega, hInClean⟩
open scoped Classical in
private theorem cleanNode1_req_true {p : Program signature n g} {root : Wire n g}
    (h1 : cornerValue p true root = true) {k : Fin g} (hk : CleanNode1 p root k)
    {key : Wire n g × Bool} (hKey : key ∈ reqCorner p root true k) : key.2 = true := by
  have hnb := (not_s0_s1_of_not_badFlip
    (not_badFlip_of_not_cutGate (not_cutGate_of_not_cutNode hk.2.2))).1
  have hVal : cornerValue p true (.gate k) = true := (needCorner_eq_cornerValue h1 hk.1).symm
  have hg : NeedCorner p root true (.gate k, cornerValue p true (.gate k)) := hVal.symm ▸ hk.1
  simp only [reqCorner, hg, ite_true, cornerArguments] at hKey
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hKey
  have hEval : interpretation (p.lines k).op
      (fun s => cornerValue p true ((p.lines k).wires s)) = true := by
    simpa [cornerValue_gate] using hVal
  rcases (not_bad_structure p root hnb).1 with hOp | hOp
  · by_contra hF
    have hF' : cornerValue p true ((p.lines k).wires a) = false := Bool.eq_false_iff.mpr hF
    have hAll : ∀ (op : Op) (v : Fin (signature.Arity op) → Bool)
        (_ : op = .and) (_ : interpretation op v = true)
        (s : Fin (signature.Arity op)), v s = true := by
      intro op v hop hv s; subst hop
      fin_cases s <;> cases hv0 : v 0 <;> cases hv1 : v 1 <;> simp_all [interpretation]
    rw [hAll _ _ hOp hEval a] at hF'; cases hF'
  · by_contra hF
    have hF' : cornerValue p true ((p.lines k).wires a) = false := Bool.eq_false_iff.mpr hF
    have hNot := selectedPins_true_child_false (p.lines k).op _ a ha hEval hF'
    rw [hOp] at hNot; cases hNot
open scoped Classical in
private theorem cleanNode0_req_false {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) {k : Fin g} (hk : CleanNode0 p root k)
    {key : Wire n g × Bool} (hKey : key ∈ reqCorner p root false k) : key.2 = false := by
  have hnb := (not_s0_s1_of_not_badFlip
    (not_badFlip_of_not_cutGate (not_cutGate_of_not_cutNode hk.2.2))).1
  have hVal : cornerValue p false (.gate k) = false := (needCorner_eq_cornerValue h0 hk.1).symm
  have hg : NeedCorner p root false (.gate k, cornerValue p false (.gate k)) := hVal.symm ▸ hk.1
  simp only [reqCorner, hg, ite_true, cornerArguments] at hKey
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hKey
  have hEval : interpretation (p.lines k).op
      (fun s => cornerValue p false ((p.lines k).wires s)) = false := by
    simpa [cornerValue_gate] using hVal
  rcases (not_bad_structure p root hnb).1 with hOp | hOp
  · by_contra hT
    have hT' : cornerValue p false ((p.lines k).wires a) = true := Bool.eq_true_of_not_eq_false hT
    have hNot := selectedPins_false_child_true (p.lines k).op _ a ha hEval hT'
    rw [hOp] at hNot; cases hNot
  · by_contra hT
    have hT' : cornerValue p false ((p.lines k).wires a) = true := Bool.eq_true_of_not_eq_false hT
    have hAll : ∀ (op : Op) (v : Fin (signature.Arity op) → Bool)
        (_ : op = .or) (_ : interpretation op v = false)
        (s : Fin (signature.Arity op)), v s = false := by
      intro op v hop hv s; subst hop
      fin_cases s <;> cases hv0 : v 0 <;> cases hv1 : v 1 <;> simp_all [interpretation]
    rw [hAll _ _ hOp hEval a] at hT'; cases hT'
open scoped Classical in
private theorem card_segTopOR_exact {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    (segTopOR c.program (c.outputs 0)).card ≤
      (PureH0Bad c.program (c.outputs 0)).card + 3 * B +
        2 * (cornerCutNodes c.program (c.outputs 0) true).card +
        (dualCutNodes c.program (c.outputs 0)).card +
        2 * (badNot c.program (c.outputs 0)).card := by
  classical
  let p := c.program
  let root := c.outputs 0
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  let S1 := segTopOR p root \ PureH0Bad p root
  let sHit1 := S1.filter fun t => AltNeed1 p root S1 (.gate t)
  let A1 := Finset.univ.filter fun k : Fin c.size => CleanNode1 p root k ∧ (p.lines k).op = .and
  let O1 := Finset.univ.filter fun k : Fin c.size => CleanNode1 p root k ∧ (p.lines k).op = .or
  let leaves := subtreeLeaves1 p root
  let edges : Finset (Fin c.size × Wire n c.size) :=
    (A1 ∪ O1).biUnion fun k => (cleanChild1 p root k).image fun w => (k, w)
  have hCleanReq : ∀ k w, CleanNode1 p root k → w ∈ cleanChild1 p root k →
      (w, true) ∈ reqCorner p root true k := by
    intro k w hk hw
    obtain ⟨⟨w0, v0⟩, hbReq, hEq⟩ := Finset.mem_image.mp hw
    have hv : v0 = true := cleanNode1_req_true h1 hk hbReq
    dsimp only at hEq
    subst hEq; subst hv
    exact hbReq
  have hDisjAO : Disjoint A1 O1 := by
    rw [Finset.disjoint_left]
    intro k hA hO
    have h1A := (Finset.mem_filter.mp hA).2.2
    have h1O := (Finset.mem_filter.mp hO).2.2
    rw [h1A] at h1O; cases h1O
  have hDisjEdges : ∀ k1 ∈ A1 ∪ O1, ∀ k2 ∈ A1 ∪ O1, k1 ≠ k2 →
      Disjoint ((cleanChild1 p root k1).image fun w => (k1, w))
        ((cleanChild1 p root k2).image fun w => (k2, w)) := by
    intro k1 _ k2 _ hne
    rw [Finset.disjoint_left]
    intro kw h1' h2'
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2'
    exact hne (congrArg Prod.fst hEq).symm
  have hEdgesLhs : edges.card = 2 * A1.card + O1.card := by
    dsimp only [edges]
    rw [Finset.card_biUnion (fun k1 hk1 k2 hk2 hne => hDisjEdges k1 hk1 k2 hk2 hne),
      Finset.sum_union hDisjAO]
    have hSumA : ∑ k ∈ A1, ((cleanChild1 p root k).image fun w => (k, w)).card = 2 * A1.card := by
      calc
        _ = ∑ _k ∈ A1, 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
          exact (cleanNode1_props h0 h1 (Finset.mem_filter.mp hk).2.1).2.1
            (Finset.mem_filter.mp hk).2.2
        _ = 2 * A1.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
    have hSumO : ∑ k ∈ O1, ((cleanChild1 p root k).image fun w => (k, w)).card = O1.card := by
      calc
        _ = ∑ _k ∈ O1, 1 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
          exact ((cleanNode1_props h0 h1 (Finset.mem_filter.mp hk).2.1).2.2
            (Finset.mem_filter.mp hk).2.2).2.1
        _ = O1.card := by simp
    rw [hSumA, hSumO]
  have hEdgesInj : Set.InjOn Prod.snd (edges : Set (Fin c.size × Wire n c.size)) := by
    intro kw1 h1' kw2 h2' hEq
    obtain ⟨k1', hk1AO, hM1⟩ := Finset.mem_biUnion.mp h1'
    obtain ⟨w1', hw1C, rfl⟩ := Finset.mem_image.mp hM1
    obtain ⟨k2', hk2AO, hM2⟩ := Finset.mem_biUnion.mp h2'
    obtain ⟨w2', hw2C, rfl⟩ := Finset.mem_image.mp hM2
    dsimp only at hEq
    rcases hEq with rfl
    have hk1Clean : CleanNode1 p root k1' := by
      rcases Finset.mem_union.mp hk1AO with hA | hO
      · exact (Finset.mem_filter.mp hA).2.1
      · exact (Finset.mem_filter.mp hO).2.1
    have hk2Clean : CleanNode1 p root k2' := by
      rcases Finset.mem_union.mp hk2AO with hA | hO
      · exact (Finset.mem_filter.mp hA).2.1
      · exact (Finset.mem_filter.mp hO).2.1
    have hReq1 := hCleanReq k1' w1' hk1Clean hw1C
    have hReq2 := hCleanReq k2' w1' hk2Clean hw2C
    have hk1Eq :=
      req_unique_parent (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hk1Clean.2.2))
      (reqCorner_subset_req_right hReq1) (reqCorner_subset_req_right hReq2)
    subst hk1Eq
    rfl
  have hEdgesMaps : ∀ kw ∈ edges, kw.2 ∈ (A1 ∪ O1).image Wire.gate ∪ leaves := by
    intro kw hkw
    obtain ⟨k', hkAO, hM⟩ := Finset.mem_biUnion.mp hkw
    obtain ⟨w', hwC, rfl⟩ := Finset.mem_image.mp hM
    have hkClean : CleanNode1 p root k' := by
      rcases Finset.mem_union.mp hkAO with hA | hO
      · exact (Finset.mem_filter.mp hA).2.1
      · exact (Finset.mem_filter.mp hO).2.1
    have hwReq := hCleanReq k' w' hkClean hwC
    have hwN := needCorner_child_of_reqCorner hwReq
    cases w' with
    | input i =>
      apply Finset.mem_union_right
      by_cases hiA : i ∈ altNeed1Inputs p root S1
      · apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hiA).2, k', hkClean.2.2, hkClean.2.1, hwReq⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiA⟩, rfl⟩
    | gate j =>
      by_cases hjC : CutNode p root j
      · apply Finset.mem_union_right
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC,
          (needCorner_eq_cornerValue h1 hwN).symm⟩, rfl⟩
      · by_cases hjAlt : AltNeed1 p root S1 (.gate j)
        · apply Finset.mem_union_right
          apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hjAlt, k', hkClean.2.2, hkClean.2.1, hwReq⟩
        · have hjClean : CleanNode1 p root j := ⟨hwN, hjAlt, hjC⟩
          have hjNb := (cleanNode1_props h0 h1 hjClean).1.1
          apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
          rcases (not_bad_structure p root hjNb).1 with hjAnd | hjOr
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjClean, hjAnd⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjClean, hjOr⟩)
  let hitWires : Finset (Wire n c.size) := sHit1.image (dualChild p)
  have hHitWiresCard : hitWires.card = sHit1.card := by
    refine Finset.card_image_of_injOn fun t1 ht1 t2 ht2 hEq => ?_
    have ht1G := segTopOR_goodDual (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht1).1).1
    have ht2G := segTopOR_goodDual (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht2).1).1
    have hReq1 := (segEdge_req_dualChild h0 h1 ht1G.1).2
    have hReq2 := (segEdge_req_dualChild h0 h1 ht2G.1).2
    rw [hEq] at hReq1
    exact req_unique_parent (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode ht1G.2.2.1))
      (reqCorner_subset_req_right hReq1) (reqCorner_subset_req_right hReq2)
  have hHitMaps : hitWires ⊆ (A1 ∪ O1).image Wire.gate ∪ leaves := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    have htS1 : t ∈ S1 := (Finset.mem_filter.mp ht).1
    have htG := segTopOR_goodDual (Finset.mem_sdiff.mp htS1).1
    have hSSub : ∀ r ∈ S1, r ∈ segTopOR p root := fun r hr => (Finset.mem_sdiff.mp hr).1
    have hNotAlt : ¬ AltNeed1 p root S1 (dualChild p t) := fun hA =>
      altNeed1_avoids_belowDualChain h0 h1 hSSub hA (BelowDualChain.direct htS1)
    have hwReq := (segEdge_req_dualChild h0 h1 htG.1).2
    have hwN := needCorner_child_of_reqCorner hwReq
    cases hChild : dualChild p t with
    | input i =>
      apply Finset.mem_union_right
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiA => ?_⟩, rfl⟩
      exact hNotAlt (hChild ▸ (Finset.mem_filter.mp hiA).2)
    | gate j =>
      by_cases hjC : CutNode p root j
      · apply Finset.mem_union_right
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC,
          (needCorner_eq_cornerValue h1 (hChild ▸ hwN)).symm⟩, rfl⟩
      · have hjClean : CleanNode1 p root j :=
          ⟨hChild ▸ hwN, fun hjAlt => hNotAlt (hChild ▸ hjAlt), hjC⟩
        have hjNb := (cleanNode1_props h0 h1 hjClean).1.1
        apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
        rcases (not_bad_structure p root hjNb).1 with hjAnd | hjOr
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjClean, hjAnd⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjClean, hjOr⟩)
  have hEdgesDisjHit : Disjoint (edges.image Prod.snd) hitWires := by
    rw [Finset.disjoint_left]
    intro w hwE hwH
    obtain ⟨kw, hkw, rfl⟩ := Finset.mem_image.mp hwE
    obtain ⟨k', hkAO, hM⟩ := Finset.mem_biUnion.mp hkw
    obtain ⟨w', hwC, rfl⟩ := Finset.mem_image.mp hM
    obtain ⟨t, ht, hEq⟩ := Finset.mem_image.mp hwH
    have hkClean : CleanNode1 p root k' := by
      rcases Finset.mem_union.mp hkAO with hA | hO
      · exact (Finset.mem_filter.mp hA).2.1
      · exact (Finset.mem_filter.mp hO).2.1
    have htG := segTopOR_goodDual (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1
    have hReqK := hCleanReq k' w' hkClean hwC
    have hReqT := hEq ▸ (segEdge_req_dualChild h0 h1 htG.1).2
    have hkEq : k' = t := req_unique_parent
      (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hkClean.2.2))
      (reqCorner_subset_req_right hReqK) (reqCorner_subset_req_right hReqT)
    subst hkEq
    exact hkClean.2.1 (Finset.mem_filter.mp ht).2
  have hEdgesImgCard : (edges.image Prod.snd).card = edges.card :=
    Finset.card_image_of_injOn hEdgesInj
  have hSubAll : edges.image Prod.snd ∪ hitWires ⊆ (A1 ∪ O1).image Wire.gate ∪ leaves := by
    refine Finset.union_subset (fun w hw => ?_) hHitMaps
    obtain ⟨kw, hkw, rfl⟩ := Finset.mem_image.mp hw
    exact hEdgesMaps kw hkw
  have hJointEdges : edges.card + sHit1.card ≤ A1.card + O1.card + leaves.card := by
    have h1' := Finset.card_le_card hSubAll
    rw [Finset.card_union_of_disjoint hEdgesDisjHit, hEdgesImgCard, hHitWiresCard] at h1'
    have h2' : ((A1 ∪ O1).image (Wire.gate : Fin c.size → Wire n c.size) ∪ leaves).card ≤
        ((A1 ∪ O1).image (Wire.gate : Fin c.size → Wire n c.size)).card + leaves.card :=
      Finset.card_union_le ..
    have h3' : ((A1 ∪ O1).image (Wire.gate : Fin c.size → Wire n c.size)).card ≤ (A1 ∪ O1).card :=
      Finset.card_image_le
    have h4' : (A1 ∪ O1).card ≤ A1.card + O1.card := Finset.card_union_le ..
    omega
  have hAHitLe : A1.card + sHit1.card ≤ leaves.card := by omega
  have hSegOpOR : ∀ {u v : Fin c.size}, (p.lines u).op = .or →
      SegAnc p root u v → (p.lines v).op = .or := by
    intro u v hu hA
    induction hA with
    | refl => exact hu
    | @tail a b _ hab ih => exact (ih.symm.trans hab.2.2.2.2.1).symm
  have hExBot : ∀ t ∈ S1, ∃ k : Fin c.size,
      SegAnc p root t k ∧ k ∈ goodDual p root ∧ ¬ CutNode p root k ∧ (p.lines k).op = .or ∧
        dualChild p k ∈ A1.image Wire.gate ∪ leaves := by
    intro t htS1
    have htG := segTopOR_goodDual (Finset.mem_sdiff.mp htS1).1
    let segSet := Finset.univ.filter fun k : Fin c.size =>
      SegAnc p root t k ∧ (k = t ∨ CleanNode1 p root k)
    have htSeg : t ∈ segSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl, Or.inl rfl⟩
    obtain ⟨k, hkSeg, hkMin⟩ := Finset.exists_min_image segSet Fin.val ⟨t, htSeg⟩
    obtain ⟨hkAnc, hkState⟩ := (Finset.mem_filter.mp hkSeg).2
    have hkOp : (p.lines k).op = .or := hSegOpOR htG.2.1.1 hkAnc
    have hkG : k ∈ goodDual p root := by
      rcases hkState with rfl | hkClean
      · exact htG.1
      · exact ((cleanNode1_props h0 h1 hkClean).2.2 hkOp).1
    have hkNotC : ¬ CutNode p root k := by
      rcases hkState with rfl | hkClean
      · exact htG.2.2.1
      · exact hkClean.2.2
    have hkNotAltOfNe : k ≠ t → ¬ AltNeed1 p root S1 (.gate k) := by
      intro hne
      rcases hkState with rfl | hkClean
      · exact (hne rfl).elim
      · exact hkClean.2.1
    have hwReq : (dualChild p k, true) ∈ reqCorner p root true k :=
      (segEdge_req_dualChild h0 h1 hkG).2
    have hwN := needCorner_child_of_reqCorner hwReq
    have hNotCleanIfAlt (hAlt : AltNeed1 p root S1 (dualChild p k)) : CleanNode1 p root k := by
      rcases hkState with rfl | hkClean
      · exfalso
        have hSSub : ∀ r ∈ S1, r ∈ segTopOR p root := fun r hr => (Finset.mem_sdiff.mp hr).1
        exact altNeed1_avoids_belowDualChain h0 h1 hSSub hAlt (BelowDualChain.direct htS1)
      · exact hkClean
    refine ⟨k, hkAnc, hkG, hkNotC, hkOp, ?_⟩
    cases hChild : dualChild p k with
    | input i =>
      apply Finset.mem_union_right
      by_cases hiA : i ∈ altNeed1Inputs p root S1
      · have hkClean := hNotCleanIfAlt (hChild ▸ (Finset.mem_filter.mp hiA).2)
        apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hiA).2, k, hkNotC, hkClean.2.1, hChild ▸ hwReq⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiA⟩, rfl⟩
    | gate j =>
      by_cases hjC : CutNode p root j
      · apply Finset.mem_union_right
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC,
          (needCorner_eq_cornerValue h1 (hChild ▸ hwN)).symm⟩, rfl⟩
      · by_cases hjAlt : AltNeed1 p root S1 (.gate j)
        · have hkClean := hNotCleanIfAlt (hChild ▸ hjAlt)
          apply Finset.mem_union_right
          apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hjAlt, k, hkNotC, hkClean.2.1, hChild ▸ hwReq⟩
        · have hjClean : CleanNode1 p root j := ⟨hChild ▸ hwN, hjAlt, hjC⟩
          have hjProps := cleanNode1_props h0 h1 hjClean
          rcases (not_bad_structure p root hjProps.1.1).1 with hjAnd | hjOr
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjClean, hjAnd⟩, rfl⟩)
          · exfalso
            have hjG := (hjProps.2.2 hjOr).1
            have hkSegEdge : segEdge p root k j :=
              ⟨hkG, hjG, hkNotC, hjC, hkOp.trans hjOr.symm, hChild⟩
            have hjMem : j ∈ segSet := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Relation.ReflTransGen.tail hkAnc hkSegEdge, Or.inr hjClean⟩
            have hLe := hkMin j hjMem
            have hkNb := (not_s0_s1_of_not_badFlip
              (not_badFlip_of_not_otherBad (goodDual_iff.mp hkG).2)).1
            have hPre := dualChild_precedes (p := p) (k := k) (not_bad_structure p root hkNb).1
            rw [hChild] at hPre
            have hLt : j.val < k.val := by
              simpa only [Wire.toNat_gate, Nat.add_lt_add_iff_left] using hPre
            omega
  choose botOf hBotProp using fun t (ht : t ∈ S1) => hExBot t ht
  have hS1Le : S1.card ≤ (A1.image Wire.gate ∪ leaves).card := by
    by_cases hEmpty : S1 = ∅
    · simp [hEmpty]
    · obtain ⟨t0, ht0⟩ := Finset.ne_empty_iff_nonempty.mp hEmpty
      let fDef := dualChild p (botOf t0 ht0)
      let fBot (t : Fin c.size) : Wire n c.size :=
        if ht : t ∈ S1 then dualChild p (botOf t ht) else fDef
      have hfBot {t} (ht : t ∈ S1) : fBot t = dualChild p (botOf t ht) := by
        simp only [fBot]; split_ifs; rfl
      refine Finset.card_le_card_of_injOn fBot
        (fun t ht => by rw [hfBot ht]; exact (hBotProp t ht).2.2.2.2) ?_
      intro t1 ht1 t2 ht2 hEq
      have hEq' : dualChild p (botOf t1 ht1) = dualChild p (botOf t2 ht2) := by
        rwa [hfBot ht1, hfBot ht2] at hEq
      obtain ⟨hAnc1, hkG1, hkNotC1, _, _⟩ := hBotProp t1 ht1
      obtain ⟨hAnc2, hkG2, _, _, _⟩ := hBotProp t2 ht2
      have hReq1 := (segEdge_req_dualChild h0 h1 hkG1).2
      have hReq2 := (segEdge_req_dualChild h0 h1 hkG2).2
      rw [hEq'] at hReq1
      have hBotEq : botOf t1 ht1 = botOf t2 ht2 :=
        req_unique_parent (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hkNotC1))
          (reqCorner_subset_req_right hReq1) (reqCorner_subset_req_right hReq2)
      rw [hBotEq] at hAnc1
      exact segTop_anc_unique h0 h1
        (Or.inl (Finset.mem_sdiff.mp ht1).1)
        (Or.inl (Finset.mem_sdiff.mp ht2).1)
        hAnc1 hAnc2
  have hLeavesCard : leaves.card ≤ B + (cornerCutNodes p root true).card +
      sHit1.card + (badNot p root).card := by
    have hD1 : (Dropped1 p root).card ≤ B := by
      simpa [Dropped1, p, root] using
        card_altNeed1_compl_le_of_sparse c hc hSparse hf0 hf1 S1
          (fun t ht => by
            have hg := segTopOR_goodDual (Finset.mem_sdiff.mp ht).1; exact ⟨hg.1, hg.2.1.1⟩)
    have hAE := card_altEntry1_le_sHit c hc hf0 hf1
    let d1W : Finset (Wire n c.size) := (Dropped1 p root).image Wire.input
    let cnW : Finset (Wire n c.size) := (cornerCutNodes p root true).image Wire.gate
    have hU1 : leaves.card ≤ (d1W ∪ cnW).card + (altEntry1 p root).card :=
      Finset.card_union_le (d1W ∪ cnW) (altEntry1 p root)
    have hU2 : (d1W ∪ cnW).card ≤ d1W.card + cnW.card := Finset.card_union_le d1W cnW
    have hI1 : d1W.card ≤ (Dropped1 p root).card := Finset.card_image_le
    have hI2 : cnW.card ≤ (cornerCutNodes p root true).card := Finset.card_image_le
    dsimp only [p, root, S1, sHit1] at hAE hU1 hI2 ⊢
    omega
  have hAUL : (A1.image Wire.gate ∪ leaves).card ≤ A1.card + leaves.card :=
    (Finset.card_union_le ..).trans (add_le_add Finset.card_image_le le_rfl)
  have hHit : sHit1.card ≤ B + (dualCutNodes p root).card :=
    card_sHit1_le_dualCutNodes c hc hSparse hf0 hf1
  have hSplitSeg : (segTopOR p root).card ≤ (PureH0Bad p root).card + S1.card := by
    have hSub : segTopOR p root ⊆ PureH0Bad p root ∪ S1 := fun k hk => by
      by_cases hP : k ∈ PureH0Bad p root
      · exact Finset.mem_union_left _ hP
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk, hP⟩)
    exact (Finset.card_le_card hSub).trans (Finset.card_union_le ..)
  dsimp only [p, root, S1, sHit1] at hAHitLe hS1Le hLeavesCard hHit hSplitSeg ⊢
  omega
open scoped Classical in
private theorem card_segTopOR_tight {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    (segTopOR c.program (c.outputs 0)).card ≤ 5 * B + 623 * slack c.program (c.outputs 0) := by
  let p := c.program
  let root := c.outputs 0
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  have hEx := card_segTopOR_exact c hc hSparse hf0 hf1
  have hPure := (card_pureH0Bad_le p root h0 h1).trans (card_cutGate_le_slack p root h0 h1)
  have hCut := card_cutNode_le_slack p root h0 h1
  have hCorner := Finset.card_le_card (cornerCutNodes_subset p root true)
  have hDual := Finset.card_le_card (dualCutNodes_subset p root)
  have hBadNot : (badNot p root).card ≤ slack p root :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_badGates_le_slack p root)
  dsimp only [p, root] at hEx hPure hCut hCorner hDual hBadNot ⊢
  omega
/-- Monotone-forest declaration `card_segTopOR_le`. -/
theorem card_segTopOR_le {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    (segTopOR c.program (c.outputs 0)).card ≤ 5 * B + 663 * slack c.program (c.outputs 0) :=
  (card_segTopOR_tight c hc hSparse hf0 hf1).trans (by omega)
open scoped Classical in
private theorem card_segTopAND_exact {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    (segTopAND c.program (c.outputs 0)).card ≤
      (PureH1Bad c.program (c.outputs 0)).card + 3 * B +
        2 * (cornerCutNodes c.program (c.outputs 0) false).card +
        (dualCutNodes c.program (c.outputs 0)).card +
        2 * (badNot c.program (c.outputs 0)).card := by
  classical
  let p := c.program
  let root := c.outputs 0
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  let S0 := segTopAND p root \ PureH1Bad p root
  let sHit0 := S0.filter fun t => AltNeed0 p root S0 (.gate t)
  let A0 := Finset.univ.filter fun k : Fin c.size => CleanNode0 p root k ∧ (p.lines k).op = .or
  let O0 := Finset.univ.filter fun k : Fin c.size => CleanNode0 p root k ∧ (p.lines k).op = .and
  let leaves := subtreeLeaves0 p root
  let edges : Finset (Fin c.size × Wire n c.size) :=
    (A0 ∪ O0).biUnion fun k => (cleanChild0 p root k).image fun w => (k, w)
  have hCleanReq : ∀ k w, CleanNode0 p root k → w ∈ cleanChild0 p root k →
      (w, false) ∈ reqCorner p root false k := by
    intro k w hk hw
    obtain ⟨⟨w0, v0⟩, hbReq, hEq⟩ := Finset.mem_image.mp hw
    have hv : v0 = false := cleanNode0_req_false h0 hk hbReq
    dsimp only at hEq
    subst hEq; subst hv
    exact hbReq
  have hDisjAO : Disjoint A0 O0 := by
    rw [Finset.disjoint_left]
    intro k hA hO
    have h1A := (Finset.mem_filter.mp hA).2.2
    have h1O := (Finset.mem_filter.mp hO).2.2
    rw [h1A] at h1O; cases h1O
  have hDisjEdges : ∀ k1 ∈ A0 ∪ O0, ∀ k2 ∈ A0 ∪ O0, k1 ≠ k2 →
      Disjoint ((cleanChild0 p root k1).image fun w => (k1, w))
        ((cleanChild0 p root k2).image fun w => (k2, w)) := by
    intro k1 _ k2 _ hne
    rw [Finset.disjoint_left]
    intro kw h1' h2'
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2'
    exact hne (congrArg Prod.fst hEq).symm
  have hEdgesLhs : edges.card = 2 * A0.card + O0.card := by
    dsimp only [edges]
    rw [Finset.card_biUnion (fun k1 hk1 k2 hk2 hne => hDisjEdges k1 hk1 k2 hk2 hne),
      Finset.sum_union hDisjAO]
    have hSumA : ∑ k ∈ A0, ((cleanChild0 p root k).image fun w => (k, w)).card = 2 * A0.card := by
      calc
        _ = ∑ _k ∈ A0, 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
          exact (cleanNode0_props h0 h1 (Finset.mem_filter.mp hk).2.1).2.1
            (Finset.mem_filter.mp hk).2.2
        _ = 2 * A0.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
    have hSumO : ∑ k ∈ O0, ((cleanChild0 p root k).image fun w => (k, w)).card = O0.card := by
      calc
        _ = ∑ _k ∈ O0, 1 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
          exact ((cleanNode0_props h0 h1 (Finset.mem_filter.mp hk).2.1).2.2
            (Finset.mem_filter.mp hk).2.2).2.1
        _ = O0.card := by simp
    rw [hSumA, hSumO]
  have hEdgesInj : Set.InjOn Prod.snd (edges : Set (Fin c.size × Wire n c.size)) := by
    intro kw1 h1' kw2 h2' hEq
    obtain ⟨k1', hk1AO, hM1⟩ := Finset.mem_biUnion.mp h1'
    obtain ⟨w1', hw1C, rfl⟩ := Finset.mem_image.mp hM1
    obtain ⟨k2', hk2AO, hM2⟩ := Finset.mem_biUnion.mp h2'
    obtain ⟨w2', hw2C, rfl⟩ := Finset.mem_image.mp hM2
    dsimp only at hEq
    rcases hEq with rfl
    have hk1Clean : CleanNode0 p root k1' := by
      rcases Finset.mem_union.mp hk1AO with hA | hO
      · exact (Finset.mem_filter.mp hA).2.1
      · exact (Finset.mem_filter.mp hO).2.1
    have hk2Clean : CleanNode0 p root k2' := by
      rcases Finset.mem_union.mp hk2AO with hA | hO
      · exact (Finset.mem_filter.mp hA).2.1
      · exact (Finset.mem_filter.mp hO).2.1
    have hReq1 := hCleanReq k1' w1' hk1Clean hw1C
    have hReq2 := hCleanReq k2' w1' hk2Clean hw2C
    have hk1Eq :=
      req_unique_parent (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hk1Clean.2.2))
      (reqCorner_subset_req_left hReq1) (reqCorner_subset_req_left hReq2)
    subst hk1Eq
    rfl
  have hEdgesMaps : ∀ kw ∈ edges, kw.2 ∈ (A0 ∪ O0).image Wire.gate ∪ leaves := by
    intro kw hkw
    obtain ⟨k', hkAO, hM⟩ := Finset.mem_biUnion.mp hkw
    obtain ⟨w', hwC, rfl⟩ := Finset.mem_image.mp hM
    have hkClean : CleanNode0 p root k' := by
      rcases Finset.mem_union.mp hkAO with hA | hO
      · exact (Finset.mem_filter.mp hA).2.1
      · exact (Finset.mem_filter.mp hO).2.1
    have hwReq := hCleanReq k' w' hkClean hwC
    have hwN := needCorner_child_of_reqCorner hwReq
    cases w' with
    | input i =>
      apply Finset.mem_union_right
      by_cases hiA : i ∈ altNeed0Inputs p root S0
      · apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hiA).2, k', hkClean.2.2, hkClean.2.1, hwReq⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiA⟩, rfl⟩
    | gate j =>
      by_cases hjC : CutNode p root j
      · apply Finset.mem_union_right
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC,
          (needCorner_eq_cornerValue h0 hwN).symm⟩, rfl⟩
      · by_cases hjAlt : AltNeed0 p root S0 (.gate j)
        · apply Finset.mem_union_right
          apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hjAlt, k', hkClean.2.2, hkClean.2.1, hwReq⟩
        · have hjClean : CleanNode0 p root j := ⟨hwN, hjAlt, hjC⟩
          have hjNb := (cleanNode0_props h0 h1 hjClean).1.1
          apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
          rcases (not_bad_structure p root hjNb).1 with hjAnd | hjOr
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjClean, hjAnd⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjClean, hjOr⟩)
  let hitWires : Finset (Wire n c.size) := sHit0.image (dualChild p)
  have hHitWiresCard : hitWires.card = sHit0.card := by
    refine Finset.card_image_of_injOn fun t1 ht1 t2 ht2 hEq => ?_
    have ht1G := segTopAND_goodDual (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht1).1).1
    have ht2G := segTopAND_goodDual (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht2).1).1
    have hReq1 := (segEdge_req_dualChild h0 h1 ht1G.1).1
    have hReq2 := (segEdge_req_dualChild h0 h1 ht2G.1).1
    rw [hEq] at hReq1
    exact req_unique_parent (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode ht1G.2.2.1))
      (reqCorner_subset_req_left hReq1) (reqCorner_subset_req_left hReq2)
  have hHitMaps : hitWires ⊆ (A0 ∪ O0).image Wire.gate ∪ leaves := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    have htS0 : t ∈ S0 := (Finset.mem_filter.mp ht).1
    have htG := segTopAND_goodDual (Finset.mem_sdiff.mp htS0).1
    have hSSub : ∀ r ∈ S0, r ∈ segTopAND p root := fun r hr => (Finset.mem_sdiff.mp hr).1
    have hNotAlt : ¬ AltNeed0 p root S0 (dualChild p t) := fun hA =>
      altNeed0_avoids_belowDualChain h0 h1 hSSub hA (BelowDualChain.direct htS0)
    have hwReq := (segEdge_req_dualChild h0 h1 htG.1).1
    have hwN := needCorner_child_of_reqCorner hwReq
    cases hChild : dualChild p t with
    | input i =>
      apply Finset.mem_union_right
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiA => ?_⟩, rfl⟩
      exact hNotAlt (hChild ▸ (Finset.mem_filter.mp hiA).2)
    | gate j =>
      by_cases hjC : CutNode p root j
      · apply Finset.mem_union_right
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC,
          (needCorner_eq_cornerValue h0 (hChild ▸ hwN)).symm⟩, rfl⟩
      · have hjClean : CleanNode0 p root j :=
          ⟨hChild ▸ hwN, fun hjAlt => hNotAlt (hChild ▸ hjAlt), hjC⟩
        have hjNb := (cleanNode0_props h0 h1 hjClean).1.1
        apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
        rcases (not_bad_structure p root hjNb).1 with hjAnd | hjOr
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjClean, hjAnd⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjClean, hjOr⟩)
  have hEdgesDisjHit : Disjoint (edges.image Prod.snd) hitWires := by
    rw [Finset.disjoint_left]
    intro w hwE hwH
    obtain ⟨kw, hkw, rfl⟩ := Finset.mem_image.mp hwE
    obtain ⟨k', hkAO, hM⟩ := Finset.mem_biUnion.mp hkw
    obtain ⟨w', hwC, rfl⟩ := Finset.mem_image.mp hM
    obtain ⟨t, ht, hEq⟩ := Finset.mem_image.mp hwH
    have hkClean : CleanNode0 p root k' := by
      rcases Finset.mem_union.mp hkAO with hA | hO
      · exact (Finset.mem_filter.mp hA).2.1
      · exact (Finset.mem_filter.mp hO).2.1
    have htG := segTopAND_goodDual (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1
    have hReqK := hCleanReq k' w' hkClean hwC
    have hReqT := hEq ▸ (segEdge_req_dualChild h0 h1 htG.1).1
    have hkEq : k' = t := req_unique_parent
      (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hkClean.2.2))
      (reqCorner_subset_req_left hReqK) (reqCorner_subset_req_left hReqT)
    subst hkEq
    exact hkClean.2.1 (Finset.mem_filter.mp ht).2
  have hEdgesImgCard : (edges.image Prod.snd).card = edges.card :=
    Finset.card_image_of_injOn hEdgesInj
  have hSubAll : edges.image Prod.snd ∪ hitWires ⊆ (A0 ∪ O0).image Wire.gate ∪ leaves := by
    refine Finset.union_subset (fun w hw => ?_) hHitMaps
    obtain ⟨kw, hkw, rfl⟩ := Finset.mem_image.mp hw
    exact hEdgesMaps kw hkw
  have hJointEdges : edges.card + sHit0.card ≤ A0.card + O0.card + leaves.card := by
    have h1' := Finset.card_le_card hSubAll
    rw [Finset.card_union_of_disjoint hEdgesDisjHit, hEdgesImgCard, hHitWiresCard] at h1'
    have h2' : ((A0 ∪ O0).image (Wire.gate : Fin c.size → Wire n c.size) ∪ leaves).card ≤
        ((A0 ∪ O0).image (Wire.gate : Fin c.size → Wire n c.size)).card + leaves.card :=
      Finset.card_union_le ..
    have h3' : ((A0 ∪ O0).image (Wire.gate : Fin c.size → Wire n c.size)).card ≤ (A0 ∪ O0).card :=
      Finset.card_image_le
    have h4' : (A0 ∪ O0).card ≤ A0.card + O0.card := Finset.card_union_le ..
    omega
  have hAHitLe : A0.card + sHit0.card ≤ leaves.card := by omega
  have hSegOpAND : ∀ {u v : Fin c.size}, (p.lines u).op = .and →
      SegAnc p root u v → (p.lines v).op = .and := by
    intro u v hu hA
    induction hA with
    | refl => exact hu
    | @tail a b _ hab ih => exact (ih.symm.trans hab.2.2.2.2.1).symm
  have hExBot : ∀ t ∈ S0, ∃ k : Fin c.size,
      SegAnc p root t k ∧ k ∈ goodDual p root ∧ ¬ CutNode p root k ∧ (p.lines k).op = .and ∧
        dualChild p k ∈ A0.image Wire.gate ∪ leaves := by
    intro t htS0
    have htG := segTopAND_goodDual (Finset.mem_sdiff.mp htS0).1
    let segSet := Finset.univ.filter fun k : Fin c.size =>
      SegAnc p root t k ∧ (k = t ∨ CleanNode0 p root k)
    have htSeg : t ∈ segSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl, Or.inl rfl⟩
    obtain ⟨k, hkSeg, hkMin⟩ := Finset.exists_min_image segSet Fin.val ⟨t, htSeg⟩
    obtain ⟨hkAnc, hkState⟩ := (Finset.mem_filter.mp hkSeg).2
    have hkOp : (p.lines k).op = .and := hSegOpAND htG.2.1.1 hkAnc
    have hkG : k ∈ goodDual p root := by
      rcases hkState with rfl | hkClean
      · exact htG.1
      · exact ((cleanNode0_props h0 h1 hkClean).2.2 hkOp).1
    have hkNotC : ¬ CutNode p root k := by
      rcases hkState with rfl | hkClean
      · exact htG.2.2.1
      · exact hkClean.2.2
    have hwReq : (dualChild p k, false) ∈ reqCorner p root false k :=
      (segEdge_req_dualChild h0 h1 hkG).1
    have hwN := needCorner_child_of_reqCorner hwReq
    have hNotCleanIfAlt (hAlt : AltNeed0 p root S0 (dualChild p k)) : CleanNode0 p root k := by
      rcases hkState with rfl | hkClean
      · exfalso
        have hSSub : ∀ r ∈ S0, r ∈ segTopAND p root := fun r hr => (Finset.mem_sdiff.mp hr).1
        exact altNeed0_avoids_belowDualChain h0 h1 hSSub hAlt (BelowDualChain.direct htS0)
      · exact hkClean
    refine ⟨k, hkAnc, hkG, hkNotC, hkOp, ?_⟩
    cases hChild : dualChild p k with
    | input i =>
      apply Finset.mem_union_right
      by_cases hiA : i ∈ altNeed0Inputs p root S0
      · have hkClean := hNotCleanIfAlt (hChild ▸ (Finset.mem_filter.mp hiA).2)
        apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hiA).2, k, hkNotC, hkClean.2.1, hChild ▸ hwReq⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiA⟩, rfl⟩
    | gate j =>
      by_cases hjC : CutNode p root j
      · apply Finset.mem_union_right
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC,
          (needCorner_eq_cornerValue h0 (hChild ▸ hwN)).symm⟩, rfl⟩
      · by_cases hjAlt : AltNeed0 p root S0 (.gate j)
        · have hkClean := hNotCleanIfAlt (hChild ▸ hjAlt)
          apply Finset.mem_union_right
          apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hjAlt, k, hkNotC, hkClean.2.1, hChild ▸ hwReq⟩
        · have hjClean : CleanNode0 p root j := ⟨hChild ▸ hwN, hjAlt, hjC⟩
          have hjProps := cleanNode0_props h0 h1 hjClean
          rcases (not_bad_structure p root hjProps.1.1).1 with hjAnd | hjOr
          · exfalso
            have hjG := (hjProps.2.2 hjAnd).1
            have hkSegEdge : segEdge p root k j :=
              ⟨hkG, hjG, hkNotC, hjC, hkOp.trans hjAnd.symm, hChild⟩
            have hjMem : j ∈ segSet := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Relation.ReflTransGen.tail hkAnc hkSegEdge, Or.inr hjClean⟩
            have hLe := hkMin j hjMem
            have hkNb := (not_s0_s1_of_not_badFlip
              (not_badFlip_of_not_otherBad (goodDual_iff.mp hkG).2)).1
            have hPre := dualChild_precedes (p := p) (k := k) (not_bad_structure p root hkNb).1
            rw [hChild] at hPre
            have hLt : j.val < k.val := by
              simpa only [Wire.toNat_gate, Nat.add_lt_add_iff_left] using hPre
            omega
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjClean, hjOr⟩, rfl⟩)
  choose botOf hBotProp using fun t (ht : t ∈ S0) => hExBot t ht
  have hS0Le : S0.card ≤ (A0.image Wire.gate ∪ leaves).card := by
    by_cases hEmpty : S0 = ∅
    · simp [hEmpty]
    · obtain ⟨t0, ht0⟩ := Finset.ne_empty_iff_nonempty.mp hEmpty
      let fDef := dualChild p (botOf t0 ht0)
      let fBot (t : Fin c.size) : Wire n c.size :=
        if ht : t ∈ S0 then dualChild p (botOf t ht) else fDef
      have hfBot {t} (ht : t ∈ S0) : fBot t = dualChild p (botOf t ht) := by
        simp only [fBot]; split_ifs; rfl
      refine Finset.card_le_card_of_injOn fBot
        (fun t ht => by rw [hfBot ht]; exact (hBotProp t ht).2.2.2.2) ?_
      intro t1 ht1 t2 ht2 hEq
      have hEq' : dualChild p (botOf t1 ht1) = dualChild p (botOf t2 ht2) := by
        rwa [hfBot ht1, hfBot ht2] at hEq
      obtain ⟨hAnc1, hkG1, hkNotC1, _, _⟩ := hBotProp t1 ht1
      obtain ⟨hAnc2, hkG2, _, _, _⟩ := hBotProp t2 ht2
      have hReq1 := (segEdge_req_dualChild h0 h1 hkG1).1
      have hReq2 := (segEdge_req_dualChild h0 h1 hkG2).1
      rw [hEq'] at hReq1
      have hBotEq : botOf t1 ht1 = botOf t2 ht2 :=
        req_unique_parent (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hkNotC1))
          (reqCorner_subset_req_left hReq1) (reqCorner_subset_req_left hReq2)
      rw [hBotEq] at hAnc1
      exact segTop_anc_unique h0 h1
        (Or.inr (Finset.mem_sdiff.mp ht1).1)
        (Or.inr (Finset.mem_sdiff.mp ht2).1)
        hAnc1 hAnc2
  have hLeavesCard : leaves.card ≤ B + (cornerCutNodes p root false).card +
      sHit0.card + (badNot p root).card := by
    have hD0 : (Dropped0 p root).card ≤ B := by
      simpa [Dropped0, p, root] using
        card_altNeed0_compl_le_of_sparse c hc hSparse hf0 hf1 S0
          (fun t ht => by
            have hg := segTopAND_goodDual (Finset.mem_sdiff.mp ht).1; exact ⟨hg.1, hg.2.1.1⟩)
    have hAE := card_altEntry0_le_sHit c hc hf0 hf1
    let d0W : Finset (Wire n c.size) := (Dropped0 p root).image Wire.input
    let cnW : Finset (Wire n c.size) := (cornerCutNodes p root false).image Wire.gate
    have hU1 : leaves.card ≤ (d0W ∪ cnW).card + (altEntry0 p root).card :=
      Finset.card_union_le (d0W ∪ cnW) (altEntry0 p root)
    have hU2 : (d0W ∪ cnW).card ≤ d0W.card + cnW.card := Finset.card_union_le d0W cnW
    have hI1 : d0W.card ≤ (Dropped0 p root).card := Finset.card_image_le
    have hI2 : cnW.card ≤ (cornerCutNodes p root false).card := Finset.card_image_le
    dsimp only [p, root, S0, sHit0] at hAE hU1 hI2 ⊢
    omega
  have hAUL : (A0.image Wire.gate ∪ leaves).card ≤ A0.card + leaves.card :=
    (Finset.card_union_le ..).trans (add_le_add Finset.card_image_le le_rfl)
  have hHit : sHit0.card ≤ B + (dualCutNodes p root).card :=
    card_sHit0_le_dualCutNodes c hc hSparse hf0 hf1
  have hSplitSeg : (segTopAND p root).card ≤ (PureH1Bad p root).card + S0.card := by
    have hSub : segTopAND p root ⊆ PureH1Bad p root ∪ S0 := fun k hk => by
      by_cases hP : k ∈ PureH1Bad p root
      · exact Finset.mem_union_left _ hP
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk, hP⟩)
    exact (Finset.card_le_card hSub).trans (Finset.card_union_le ..)
  dsimp only [p, root, S0, sHit0] at hAHitLe hS0Le hLeavesCard hHit hSplitSeg ⊢
  omega
open scoped Classical in
private theorem card_segTopAND_tight {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    (segTopAND c.program (c.outputs 0)).card ≤ 5 * B + 623 * slack c.program (c.outputs 0) := by
  let p := c.program
  let root := c.outputs 0
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  have hEx := card_segTopAND_exact c hc hSparse hf0 hf1
  have hPure := (card_pureH1Bad_le p root h0 h1).trans (card_cutGate_le_slack p root h0 h1)
  have hCut := card_cutNode_le_slack p root h0 h1
  have hCorner := Finset.card_le_card (cornerCutNodes_subset p root false)
  have hDual := Finset.card_le_card (dualCutNodes_subset p root)
  have hBadNot : (badNot p root).card ≤ slack p root :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_badGates_le_slack p root)
  dsimp only [p, root] at hEx hPure hCut hCorner hDual hBadNot ⊢
  omega
/-- Monotone-forest declaration `card_segTopAND_le`. -/
theorem card_segTopAND_le {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    (segTopAND c.program (c.outputs 0)).card ≤ 5 * B + 663 * slack c.program (c.outputs 0) :=
  (card_segTopAND_tight c hc hSparse hf0 hf1).trans (by omega)
/-! #### Monotone `.or` / `.and` forest -/
open scoped Classical in
/-- Clean `.or` gate outside `StopGate` needed as `false` at corner `0`. -/
@[expose] def ORGate (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  k ∉ StopGate p root ∧ (p.lines k).op = .or ∧ NeedCorner p root false (.gate k, false)
open scoped Classical in
/-- Clean `.and` gate outside `StopGate` needed as `true` at corner `1`. -/
@[expose] def ANDGate (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  k ∉ StopGate p root ∧ (p.lines k).op = .and ∧ NeedCorner p root true (.gate k, true)
open scoped Classical in
/-- Wires directly referenced by `StopGate`. -/
@[expose] noncomputable def stopTargets (p : Program signature n g) (root : Wire n g) :
    Finset (Wire n g) :=
  (StopGate p root).biUnion fun k => Finset.univ.image (p.lines k).wires
open scoped Classical in
/-- Raw inputs directly read by a stop gate. -/
@[expose] noncomputable def stopInputs (p : Program signature n g) (root : Wire n g) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => (.input i : Wire n g) ∈ stopTargets p root
open scoped Classical in
theorem stopInput_mem_of_wire {p : Program signature n g} {root : Wire n g}
    {k : Fin g} (hk : k ∈ StopGate p root) (a : Fin (signature.Arity (p.lines k).op))
    {i : Fin n} (ha : (p.lines k).wires a = .input i) : i ∈ stopInputs p root :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr
    ⟨k, hk, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩⟩⟩
open scoped Classical in
/-- Monotone-forest declaration `stopInputs_subset_cutInputs`. -/
theorem stopInputs_subset_cutInputs (p : Program signature n g) (root : Wire n g) :
    stopInputs p root ⊆ cutInputs p root := by
  intro i hi
  obtain ⟨k, hk, hw⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hi).2
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨k, hk, a, ha⟩)⟩
open scoped Classical in
/-- Actual argument ports of stop gates, indexed by gate and argument. -/
@[expose] noncomputable def stopPorts (p : Program signature n g) (root : Wire n g) :
    Finset (Σ k : Fin g, Fin (signature.Arity (p.lines k).op)) :=
  (StopGate p root).sigma fun _ => Finset.univ
open scoped Classical in
theorem stopTargets_eq_image_ports (p : Program signature n g) (root : Wire n g) :
    stopTargets p root = (stopPorts p root).image (fun a => (p.lines a.1).wires a.2) := by
  ext w
  constructor
  · intro hw
    obtain ⟨k,hk,hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨⟨k,a⟩, Finset.mem_sigma.mpr ⟨hk,ha⟩, he⟩
  · intro hw
    obtain ⟨⟨k,a⟩,ha,he⟩ := Finset.mem_image.mp hw
    obtain ⟨hk,ha⟩ := Finset.mem_sigma.mp ha
    exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_image.mpr ⟨a,ha,he⟩⟩
open scoped Classical in
/-- Monotone-forest declaration `card_stopTargets_le_twice_stopGate`. -/
theorem card_stopTargets_le_twice_stopGate (p : Program signature n g) (root : Wire n g) :
    (stopTargets p root).card ≤ 2 * (StopGate p root).card := by
  rw [stopTargets_eq_image_ports]
  refine Finset.card_image_le.trans ?_
  rw [stopPorts,Finset.card_sigma]
  calc
    _ ≤ ∑ _k ∈ StopGate p root, 2 := Finset.sum_le_sum fun k _ => by
      simpa using (Program.fanInAtMost_iff.mp p.fanInAtMost_two k)
    _ = _ := by simp [Nat.mul_comm]
open scoped Classical in
/-- Monotone-forest declaration `card_stopTargets_le`. -/
theorem card_stopTargets_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (stopTargets p root).card ≤ 116 * slack p root := by
  have h := card_stopTargets_le_twice_stopGate p root
  have hSG := card_stopGate_le_slack p root h0 h1
  omega
open scoped Classical in
/-- Roots of the maximal clean monotone `.or` trees. -/
@[expose] noncomputable def ORRoot (p : Program signature n g) (root : Wire n g) : Finset (Fin g) :=
  segTopOR p root ∪
    (Finset.univ.filter fun k => EnteredByOtherBad p root k ∧ ORGate p root k) ∪
    (Finset.univ.filter fun k => ORGate p root k ∧ (.gate k : Wire n g) ∈ stopTargets p root)
open scoped Classical in
/-- Roots of the maximal clean monotone `.and` trees. -/
@[expose] noncomputable def ANDRoot (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  segTopAND p root ∪
    (Finset.univ.filter fun k => EnteredByOtherBad p root k ∧ ANDGate p root k) ∪
    (Finset.univ.filter fun k => ANDGate p root k ∧ (.gate k : Wire n g) ∈ stopTargets p root)
open scoped Classical in
private theorem orRoot_is_orGate {p : Program signature n g} {root : Wire n g} {r : Fin g}
    (hr : r ∈ ORRoot p root) : ORGate p root r := by
  rcases Finset.mem_union.mp hr with hL | hStop
  · rcases Finset.mem_union.mp hL with hSeg | hEnt
    · have hG := segTopOR_goodDual hSeg
      exact ⟨not_stopGate_of_not_cutNode hG.2.2.1, hG.2.1.1, hG.2.1.2.1⟩
    · exact (Finset.mem_filter.mp hEnt).2.2
  · exact (Finset.mem_filter.mp hStop).2.1
open scoped Classical in
private theorem andRoot_is_andGate {p : Program signature n g} {root : Wire n g} {r : Fin g}
    (hr : r ∈ ANDRoot p root) : ANDGate p root r := by
  rcases Finset.mem_union.mp hr with hL | hStop
  · rcases Finset.mem_union.mp hL with hSeg | hEnt
    · have hG := segTopAND_goodDual hSeg
      exact ⟨not_stopGate_of_not_cutNode hG.2.2.1, hG.2.1.1, hG.2.1.2.2⟩
    · exact (Finset.mem_filter.mp hEnt).2.2
  · exact (Finset.mem_filter.mp hStop).2.1
open scoped Classical in
private theorem root_budgets {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    ((ORRoot c.program (c.outputs 0)).card + (ANDRoot c.program (c.outputs 0)).card ≤
      10 * B + 1442 * slack c.program (c.outputs 0)) ∧
    ((stopInputs c.program (c.outputs 0)).card +
        (ORRoot c.program (c.outputs 0)).card + (ANDRoot c.program (c.outputs 0)).card ≤
      10 * B + 1326 * slack c.program (c.outputs 0) + 2 * (StopGate c.program (c.outputs 0)).card) ∧
    ((stopInputs c.program (c.outputs 0)).card +
        (ORRoot c.program (c.outputs 0)).card + (ANDRoot c.program (c.outputs 0)).card ≤
      6 * B + 84 * slack c.program (c.outputs 0)) := by
  let p := c.program
  let root := c.outputs 0
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  let eOR := Finset.univ.filter fun k : Fin c.size => EnteredByOtherBad p root k ∧ ORGate p root k
  let eAND := Finset.univ.filter fun k : Fin c.size => EnteredByOtherBad p root k ∧ ANDGate p root k
  let sOR := Finset.univ.filter fun k : Fin c.size =>
    ORGate p root k ∧ (.gate k : Wire n c.size) ∈ stopTargets p root
  let sAND := Finset.univ.filter fun k : Fin c.size =>
    ANDGate p root k ∧ (.gate k : Wire n c.size) ∈ stopTargets p root
  have hEO : (eOR ∪ eAND).card ≤ (Finset.univ.filter (EnteredByOtherBad p root)).card :=
    Finset.card_le_card fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rcases Finset.mem_union.mp hk with h1' | h2'
      · exact (Finset.mem_filter.mp h1').2.1
      · exact (Finset.mem_filter.mp h2').2.1⟩
  have hDisjE : Disjoint eOR eAND := by
    rw [Finset.disjoint_left]
    intro k h1' h2'
    have ho := (Finset.mem_filter.mp h1').2.2.2.1
    have ha := (Finset.mem_filter.mp h2').2.2.2.1
    rw [ho] at ha; cases ha
  have hSumE_card :
      eOR.card + eAND.card ≤ (Finset.univ.filter (EnteredByOtherBad p root)).card := by
    rw [← Finset.card_union_of_disjoint hDisjE]
    exact hEO
  have hSumE : eOR.card + eAND.card ≤ 55 * slack p root := by
    have h1' := card_enteredByOtherBad_le p root h0 h1
    have h2' := card_otherBad_le_slack p root h0 h1
    have hSh : shared p root ≤ slack p root := by unfold slack; omega
    omega
  have hDisjS : Disjoint sOR sAND := by
    rw [Finset.disjoint_left]
    intro k h1' h2'
    have ho := (Finset.mem_filter.mp h1').2.1.2.1
    have ha := (Finset.mem_filter.mp h2').2.1.2.1
    rw [ho] at ha; cases ha
  let rootWires := (sOR ∪ sAND).image (fun k => (.gate k : Wire n c.size))
  let inputWires := (stopInputs p root).image (fun i => (.input i : Wire n c.size))
  have hDisjWires : Disjoint inputWires rootWires := by
    apply Finset.disjoint_left.mpr
    intro w hi hg
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hg
    cases hk
  have hTargets : inputWires ∪ rootWires ⊆ stopTargets p root := by
    intro w hw
    rcases Finset.mem_union.mp hw with hi | hg
    · obtain ⟨i, hiInput, rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hiInput).2
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hg
      rcases Finset.mem_union.mp hk with ho | ha
      · exact (Finset.mem_filter.mp ho).2.2
      · exact (Finset.mem_filter.mp ha).2.2
  have hJoint := Finset.card_le_card hTargets
  rw [Finset.card_union_of_disjoint hDisjWires] at hJoint
  have hInjI : Function.Injective (fun i => (.input i : Wire n c.size)) :=
    fun _ _ h => by cases h; rfl
  have hInjG : Function.Injective (fun k => (.gate k : Wire n c.size)) :=
    fun _ _ h => by cases h; rfl
  dsimp only [inputWires, rootWires] at hJoint
  rw [Finset.card_image_of_injective _ hInjI, Finset.card_image_of_injective _ hInjG,
    Finset.card_union_of_disjoint hDisjS] at hJoint
  have hStop := card_stopTargets_le_twice_stopGate p root
  have hStopSlack := card_stopGate_le_slack p root h0 h1
  have hORU : (ORRoot p root).card ≤ (segTopOR p root).card + eOR.card + sOR.card := by
    have h1' := Finset.card_union_le (segTopOR p root ∪ eOR) sOR
    have h2' := Finset.card_union_le (segTopOR p root) eOR
    change (segTopOR p root ∪ eOR ∪ sOR).card ≤ _
    omega
  have hANDU : (ANDRoot p root).card ≤ (segTopAND p root).card + eAND.card + sAND.card := by
    have h1' := Finset.card_union_le (segTopAND p root ∪ eAND) sAND
    have h2' := Finset.card_union_le (segTopAND p root) eAND
    change (segTopAND p root ∪ eAND ∪ sAND).card ≤ _
    omega
  have hSegOR := card_segTopOR_tight c hc hSparse hf0 hf1
  have hSegAND := card_segTopAND_tight c hc hSparse hf0 hf1
  have hExOR := card_segTopOR_exact c hc hSparse hf0 hf1
  have hExAND := card_segTopAND_exact c hc hSparse hf0 hf1
  have hPureBoth := card_pureH0Bad_add_pureH1Bad_le_tight p root h0 h1
  have hCutBoth := card_cutNode_add_badNot_le_tight p root h0 h1
  have hEBTight := card_enteredByOtherBad_le_tight p root h0 h1
  have hDualCut := card_dualCutNodes_le p root h0 h1
  have hCornerCut := card_cornerCutNodes_add p root
  have hSGTight := card_stopGate_add_badNot_le_tight p root h0 h1
  have hBadUnused := card_badGates_le p root
  have hBadAddSh : (badGates p root).card + shared p root ≤ slack p root := by
    unfold slack; omega
  dsimp only [p, root] at hORU hANDU hSumE_card hSumE hJoint hStop hStopSlack hExOR hExAND
  dsimp only [p, root] at hPureBoth hCutBoth hEBTight hDualCut hCornerCut hSGTight hBadAddSh
  exact ⟨by omega, by omega, by omega⟩
open scoped Classical in
/-- Monotone-forest declaration `card_orRoot_add_andRoot_le`. -/
theorem card_orRoot_add_andRoot_le {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    (ORRoot c.program (c.outputs 0)).card + (ANDRoot c.program (c.outputs 0)).card ≤
      10 * B + 1442 * slack c.program (c.outputs 0) :=
  (root_budgets c hc hSparse hf0 hf1).1
open scoped Classical in
/-- Raw inputs and forest-root wires entering stop gates share one fan-in budget. -/
theorem card_stopInputs_and_roots_le {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    (stopInputs c.program (c.outputs 0)).card +
        (ORRoot c.program (c.outputs 0)).card + (ANDRoot c.program (c.outputs 0)).card ≤
      10 * B + 1326 * slack c.program (c.outputs 0) + 2 * (StopGate c.program (c.outputs 0)).card :=
  (root_budgets c hc hSparse hf0 hf1).2.1
open scoped Classical in
/-- The forest boundary pays for each physical port once. Across corner
certificates only endpoints carrying both corner values need both allowances. -/
theorem card_stopInputs_and_roots_le_ports {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    (stopInputs c.program (c.outputs 0)).card +
        (ORRoot c.program (c.outputs 0)).card + (ANDRoot c.program (c.outputs 0)).card ≤
      6 * B + 84 * slack c.program (c.outputs 0) :=
  (root_budgets c hc hSparse hf0 hf1).2.2
open scoped Classical in
/-- The combined forest boundary budget with its original coefficient. -/
theorem card_stopInputs_and_roots_le_tight {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    (stopInputs c.program (c.outputs 0)).card +
        (ORRoot c.program (c.outputs 0)).card + (ANDRoot c.program (c.outputs 0)).card ≤
      6 * B + 112 * slack c.program (c.outputs 0) :=
  (card_stopInputs_and_roots_le_ports c hc hSparse hf0 hf1).trans (by omega)
/-- Gate membership inside the clean monotone `.or` tree rooted at `r`. -/
inductive ORMember (p : Program signature n g) (root : Wire n g) (r : Fin g) : Fin g → Prop where
  | self (hr : r ∈ ORRoot p root) : ORMember p root r r
  | child {k j : Fin g} (hk : ORMember p root r k) (hj : ORGate p root j)
      (hjNotRoot : j ∉ ORRoot p root) (hWire : ∃ a, (p.lines k).wires a = .gate j) :
      ORMember p root r j
/-- Gate membership inside the clean monotone `.and` tree rooted at `r`. -/
inductive ANDMember (p : Program signature n g) (root : Wire n g) (r : Fin g) : Fin g → Prop where
  | self (hr : r ∈ ANDRoot p root) : ANDMember p root r r
  | child {k j : Fin g} (hk : ANDMember p root r k) (hj : ANDGate p root j)
      (hjNotRoot : j ∉ ANDRoot p root) (hWire : ∃ a, (p.lines k).wires a = .gate j) :
      ANDMember p root r j
open scoped Classical in
/-- Input coordinates directly entering the clean `.or` tree rooted at `r`. -/
@[expose] noncomputable def orInputs (p : Program signature n g) (root : Wire n g) (r : Fin g) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ k, ORMember p root r k ∧ ∃ a, (p.lines k).wires a = .input i
open scoped Classical in
/-- Input coordinates directly entering the clean `.and` tree rooted at `r`. -/
@[expose] noncomputable def andInputs (p : Program signature n g) (root : Wire n g) (r : Fin g) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ k, ANDMember p root r k ∧ ∃ a, (p.lines k).wires a = .input i
private theorem orMember_is_orGate {p : Program signature n g} {root : Wire n g} {r k : Fin g}
    (hk : ORMember p root r k) : ORGate p root k := by
  induction hk with
  | self hr => exact orRoot_is_orGate hr
  | child _ hj _ _ => exact hj
private theorem andMember_is_andGate {p : Program signature n g} {root : Wire n g} {r k : Fin g}
    (hk : ANDMember p root r k) : ANDGate p root k := by
  induction hk with
  | self hr => exact andRoot_is_andGate hr
  | child _ hj _ _ => exact hj
open scoped Classical in
/-- A stop gate belongs to neither of the clean monotone forests. -/
theorem stopGate_outside_forest {p : Program signature n g} {root : Wire n g}
    {k : Fin g} (hk : k ∈ StopGate p root) :
    (∀ r, ¬ ORMember p root r k) ∧ (∀ r, ¬ ANDMember p root r k) :=
  ⟨fun _ h => (orMember_is_orGate h).1 hk, fun _ h => (andMember_is_andGate h).1 hk⟩
private theorem orMember_le {p : Program signature n g} {root : Wire n g} {r k : Fin g}
    (hk : ORMember p root r k) : k.val ≤ r.val ∧ (k ≠ r → k.val < r.val) := by
  induction hk with
  | self _ => exact ⟨le_rfl, fun h => (h rfl).elim⟩
  | @child k j _ _ _ hWire ih =>
    obtain ⟨a, ha⟩ := hWire
    have hLt := p.lt_of_lines_wires_eq_gate k a j ha
    exact ⟨le_trans hLt.le ih.1, fun _ => Nat.lt_of_lt_of_le hLt ih.1⟩
private theorem andMember_le {p : Program signature n g} {root : Wire n g} {r k : Fin g}
    (hk : ANDMember p root r k) : k.val ≤ r.val ∧ (k ≠ r → k.val < r.val) := by
  induction hk with
  | self _ => exact ⟨le_rfl, fun h => (h rfl).elim⟩
  | @child k j _ _ _ hWire ih =>
    obtain ⟨a, ha⟩ := hWire
    have hLt := p.lt_of_lines_wires_eq_gate k a j ha
    exact ⟨le_trans hLt.le ih.1, fun _ => Nat.lt_of_lt_of_le hLt ih.1⟩
private theorem orGate_req_wires {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) {k : Fin g} (hk : ORGate p root k)
    (a : Fin (signature.Arity (p.lines k).op)) :
    ((p.lines k).wires a, false) ∈ reqCorner p root false k := by
  have hVal : cornerValue p false (.gate k) = false := (needCorner_eq_cornerValue h0 hk.2.2).symm
  have hg : NeedCorner p root false (.gate k, cornerValue p false (.gate k)) := hVal.symm ▸ hk.2.2
  have hEval : interpretation (p.lines k).op
      (fun s => cornerValue p false ((p.lines k).wires s)) = false := by
    simpa [cornerValue_gate] using hVal
  have hMem : ∀ (op : Op) (v : Fin (signature.Arity op) → Bool)
      (_ : op = .or) (_ : interpretation op v = false)
      (s : Fin (signature.Arity op)), s ∈ selectedPins op v ∧ v s = false := by
    intro op v hop hv s; subst hop
    fin_cases s <;> cases hv0 : v 0 <;> cases hv1 : v 1 <;> simp_all [selectedPins, interpretation]
  obtain ⟨haPin, haVal⟩ := hMem _ _ hk.2.1 hEval a
  simp only [reqCorner, hg, ite_true, cornerArguments]
  exact Finset.mem_image.mpr ⟨a, haPin, Prod.ext rfl haVal⟩
private theorem andGate_req_wires {p : Program signature n g} {root : Wire n g}
    (h1 : cornerValue p true root = true) {k : Fin g} (hk : ANDGate p root k)
    (a : Fin (signature.Arity (p.lines k).op)) :
    ((p.lines k).wires a, true) ∈ reqCorner p root true k := by
  have hVal : cornerValue p true (.gate k) = true := (needCorner_eq_cornerValue h1 hk.2.2).symm
  have hg : NeedCorner p root true (.gate k, cornerValue p true (.gate k)) := hVal.symm ▸ hk.2.2
  have hEval : interpretation (p.lines k).op
      (fun s => cornerValue p true ((p.lines k).wires s)) = true := by
    simpa [cornerValue_gate] using hVal
  have hMem : ∀ (op : Op) (v : Fin (signature.Arity op) → Bool)
      (_ : op = .and) (_ : interpretation op v = true)
      (s : Fin (signature.Arity op)), s ∈ selectedPins op v ∧ v s = true := by
    intro op v hop hv s; subst hop
    fin_cases s <;> cases hv0 : v 0 <;> cases hv1 : v 1 <;> simp_all [selectedPins, interpretation]
  obtain ⟨haPin, haVal⟩ := hMem _ _ hk.2.1 hEval a
  simp only [reqCorner, hg, ite_true, cornerArguments]
  exact Finset.mem_image.mpr ⟨a, haPin, Prod.ext rfl haVal⟩
/-- Monotone-forest declaration `orMember_sound`. -/
theorem orMember_sound {p : Program signature n g} {root : Wire n g} {r k : Fin g}
    (hk : ORMember p root r k) (y : BitString n)
    (hy : p.trace interpretation y (.gate k) = true) :
    p.trace interpretation y (.gate r) = true := by
  induction hk with
  | self _ => exact hy
  | @child k j hkPar hj _ hWire ih =>
    obtain ⟨a, ha⟩ := hWire
    apply ih
    have hkOp := (orMember_is_orGate hkPar).2.1
    have hChild : p.trace interpretation y ((p.lines k).wires a) = true := by
      rw [ha]; exact hy
    exact (p.trace_gate interpretation y k).trans
      (op_or_eq_true (p.lines k).op hkOp (p.lines k).wires _ hChild)
open scoped Classical in
/-- Monotone-forest declaration `orInputs_sound`. -/
theorem orInputs_sound {p : Program signature n g} {root : Wire n g} {r : Fin g} {i : Fin n}
    (hi : i ∈ orInputs p root r) (y : BitString n) (hy : y i = true) :
    p.trace interpretation y (.gate r) = true := by
  obtain ⟨k, hkMem, a, ha⟩ := (Finset.mem_filter.mp hi).2
  apply orMember_sound hkMem y
  have hkOp := (orMember_is_orGate hkMem).2.1
  have hChild : p.trace interpretation y ((p.lines k).wires a) = true := by
    rw [ha]; simpa using hy
  exact (p.trace_gate interpretation y k).trans
    (op_or_eq_true (p.lines k).op hkOp (p.lines k).wires _ hChild)
/-- Monotone-forest declaration `andMember_sound`. -/
theorem andMember_sound {p : Program signature n g} {root : Wire n g} {r k : Fin g}
    (hk : ANDMember p root r k) (y : BitString n)
    (hy : p.trace interpretation y (.gate k) = false) :
    p.trace interpretation y (.gate r) = false := by
  induction hk with
  | self _ => exact hy
  | @child k j hkPar hj _ hWire ih =>
    obtain ⟨a, ha⟩ := hWire
    apply ih
    have hkOp := (andMember_is_andGate hkPar).2.1
    have hChild : p.trace interpretation y ((p.lines k).wires a) = false := by
      rw [ha]; exact hy
    exact (p.trace_gate interpretation y k).trans
      (op_and_eq_false (p.lines k).op hkOp (p.lines k).wires _ hChild)
open scoped Classical in
/-- Monotone-forest declaration `andInputs_sound`. -/
theorem andInputs_sound {p : Program signature n g} {root : Wire n g} {r : Fin g} {i : Fin n}
    (hi : i ∈ andInputs p root r) (y : BitString n) (hy : y i = false) :
    p.trace interpretation y (.gate r) = false := by
  obtain ⟨k, hkMem, a, ha⟩ := (Finset.mem_filter.mp hi).2
  apply andMember_sound hkMem y
  have hkOp := (andMember_is_andGate hkMem).2.1
  have hChild : p.trace interpretation y ((p.lines k).wires a) = false := by
    rw [ha]; simpa using hy
  exact (p.trace_gate interpretation y k).trans
    (op_and_eq_false (p.lines k).op hkOp (p.lines k).wires _ hChild)
open scoped Classical in
private theorem strictOR_only_from_same_root {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {r j : Fin g} (hjMem : ORMember p root r j) (hne : j ≠ r)
    {k_other : Fin g} {a : Fin (signature.Arity (p.lines k_other).op)}
    (hWire : (p.lines k_other).wires a = .gate j) :
    ORMember p root r k_other := by
  cases hjMem with
  | self => exact (hne rfl).elim
  | @child k_par _ hkPar hj hjNotRoot hWirePar =>
    obtain ⟨b, hb⟩ := hWirePar
    have hkOtherNotStop : k_other ∉ StopGate p root := fun hkS =>
      hjNotRoot (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hj, Finset.mem_biUnion.mpr ⟨k_other, hkS, Finset.mem_image.mpr
          ⟨a, Finset.mem_univ _, hWire⟩⟩⟩))
    have hkOtherNotBG := not_badGates_of_not_cutGate
      (fun hc => hkOtherNotStop (cutGate_subset_stopGate _ _ hc))
    obtain ⟨v, hvReq⟩ := wire_in_req_of_not_badGates hkOtherNotBG a
    rw [hWire] at hvReq
    have hkParOR := orMember_is_orGate hkPar
    have hParReq : ((.gate j : Wire n g), false) ∈ req p root k_par :=
      hb ▸ reqCorner_subset_req_left (orGate_req_wires h0 hkParOR b)
    have hkParNoRep := stopGate_not_hasRepeat hkParOR.1
    cases v with
    | false =>
      have hEq : k_par = k_other := req_unique_parent hkParNoRep hParReq hvReq
      rwa [← hEq]
    | true =>
      have hjN1 : NeedCorner p root true (.gate j, true) :=
        needCorner_child_of_reqCorner (Finset.mem_union.mp hvReq |>.elim
          (fun hL => by
            exfalso
            have hValF : cornerValue p false (.gate j) = false :=
              (needCorner_eq_cornerValue h0 hj.2.2).symm
            have hVal : cornerValue p false (.gate j) = true := by
              have hNW := needCorner_child_of_reqCorner hL
              exact (needCorner_eq_cornerValue h0 hNW).symm
            rw [hValF] at hVal; cases hVal)
          id)
      have hjGood : j ∈ goodDual p root := by
        have hbf := not_badFlip_of_not_cutGate (fun hc => hj.1 (cutGate_subset_stopGate _ _ hc))
        have hDO : IsDualOR p root j := ⟨hj.2.1, hj.2.2, hjN1⟩
        exact goodDual_iff.mpr ⟨Or.inr hDO, stopGate_not_otherBad hj.1⟩
      have hjNotCut : ¬ CutNode p root j := by
        rintro (hS | hE)
        · exact hj.1 hS
        · exact hjNotRoot (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE, hj⟩)))
      have hjNotSegTop : j ∉ segTopOR p root := fun hS =>
        hjNotRoot (Finset.mem_union_left _ (Finset.mem_union_left _ hS))
      have hParU : ∃ u, segEdge p root u j := by
        by_contra hNoPar
        exact hjNotSegTop (Finset.mem_filter.mpr ⟨hjGood, hj.2.1, hjNotCut, hNoPar⟩)
      obtain ⟨u, huEdge⟩ := hParU
      have huNoRep := cutGate_not_hasRepeat (not_cutGate_of_not_cutNode huEdge.2.2.1)
      have huReqF : ((.gate j : Wire n g), false) ∈ req p root u :=
        huEdge.2.2.2.2.2 ▸ reqCorner_subset_req_left (segEdge_req_dualChild h0 h1 huEdge.1).1
      have huReqT : ((.gate j : Wire n g), true) ∈ req p root u :=
        huEdge.2.2.2.2.2 ▸ reqCorner_subset_req_right (segEdge_req_dualChild h0 h1 huEdge.1).2
      have hEq1 : k_par = u := req_unique_parent hkParNoRep hParReq huReqF
      have hEq2 : u = k_other := req_unique_parent huNoRep huReqT hvReq
      rwa [← hEq2, ← hEq1]
open scoped Classical in
private theorem strictAND_only_from_same_root {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {r j : Fin g} (hjMem : ANDMember p root r j) (hne : j ≠ r)
    {k_other : Fin g} {a : Fin (signature.Arity (p.lines k_other).op)}
    (hWire : (p.lines k_other).wires a = .gate j) :
    ANDMember p root r k_other := by
  cases hjMem with
  | self => exact (hne rfl).elim
  | @child k_par _ hkPar hj hjNotRoot hWirePar =>
    obtain ⟨b, hb⟩ := hWirePar
    have hkOtherNotStop : k_other ∉ StopGate p root := fun hkS =>
      hjNotRoot (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hj, Finset.mem_biUnion.mpr ⟨k_other, hkS, Finset.mem_image.mpr
          ⟨a, Finset.mem_univ _, hWire⟩⟩⟩))
    have hkOtherNotBG := not_badGates_of_not_cutGate
      (fun hc => hkOtherNotStop (cutGate_subset_stopGate _ _ hc))
    obtain ⟨v, hvReq⟩ := wire_in_req_of_not_badGates hkOtherNotBG a
    rw [hWire] at hvReq
    have hkParAND := andMember_is_andGate hkPar
    have hParReq : ((.gate j : Wire n g), true) ∈ req p root k_par :=
      hb ▸ reqCorner_subset_req_right (andGate_req_wires h1 hkParAND b)
    have hkParNoRep := stopGate_not_hasRepeat hkParAND.1
    cases v with
    | true =>
      have hEq : k_par = k_other := req_unique_parent hkParNoRep hParReq hvReq
      rwa [← hEq]
    | false =>
      have hjN0 : NeedCorner p root false (.gate j, false) :=
        needCorner_child_of_reqCorner (Finset.mem_union.mp hvReq |>.elim
          id
          (fun hR => by
            exfalso
            have hValT : cornerValue p true (.gate j) = true :=
              (needCorner_eq_cornerValue h1 hj.2.2).symm
            have hVal : cornerValue p true (.gate j) = false := by
              have hNW := needCorner_child_of_reqCorner hR
              exact (needCorner_eq_cornerValue h1 hNW).symm
            rw [hValT] at hVal; cases hVal))
      have hjGood : j ∈ goodDual p root := by
        have hDA : IsDualAND p root j := ⟨hj.2.1, hjN0, hj.2.2⟩
        exact goodDual_iff.mpr ⟨Or.inl hDA, stopGate_not_otherBad hj.1⟩
      have hjNotCut : ¬ CutNode p root j := by
        rintro (hS | hE)
        · exact hj.1 hS
        · exact hjNotRoot (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE, hj⟩)))
      have hjNotSegTop : j ∉ segTopAND p root := fun hS =>
        hjNotRoot (Finset.mem_union_left _ (Finset.mem_union_left _ hS))
      have hParU : ∃ u, segEdge p root u j := by
        by_contra hNoPar
        exact hjNotSegTop (Finset.mem_filter.mpr ⟨hjGood, hj.2.1, hjNotCut, hNoPar⟩)
      obtain ⟨u, huEdge⟩ := hParU
      have huNoRep := cutGate_not_hasRepeat (not_cutGate_of_not_cutNode huEdge.2.2.1)
      have huReqF : ((.gate j : Wire n g), false) ∈ req p root u :=
        huEdge.2.2.2.2.2 ▸ reqCorner_subset_req_left (segEdge_req_dualChild h0 h1 huEdge.1).1
      have huReqT : ((.gate j : Wire n g), true) ∈ req p root u :=
        huEdge.2.2.2.2.2 ▸ reqCorner_subset_req_right (segEdge_req_dualChild h0 h1 huEdge.1).2
      have hEq1 : k_par = u := req_unique_parent hkParNoRep hParReq huReqT
      have hEq2 : u = k_other := req_unique_parent huNoRep huReqF hvReq
      rwa [← hEq2, ← hEq1]
/-- Monotone-forest declaration `orMember_unique_root`. -/
theorem orMember_unique_root {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) {r1 r2 k : Fin g}
    (h1' : ORMember p root r1 k) (h2' : ORMember p root r2 k) : r1 = r2 := by
  induction h1' with
  | self hr1 =>
    cases h2' with
    | self => rfl
    | child _ _ hNotR _ => exact (hNotR hr1).elim
  | @child k1 j1 hk1Par _ hj1NotR hWire1 ih1 =>
    cases h2' with
    | self hr2 => exact (hj1NotR hr2).elim
    | @child k2 _ hk2Par _ _ hWire2 =>
      obtain ⟨a1, ha1⟩ := hWire1
      obtain ⟨a2, ha2⟩ := hWire2
      have hReq1 : ((.gate j1 : Wire n g), false) ∈ req p root k1 :=
        ha1 ▸ reqCorner_subset_req_left (orGate_req_wires h0 (orMember_is_orGate hk1Par) a1)
      have hReq2 : ((.gate j1 : Wire n g), false) ∈ req p root k2 :=
        ha2 ▸ reqCorner_subset_req_left (orGate_req_wires h0 (orMember_is_orGate hk2Par) a2)
      have hEq : k1 = k2 :=
        req_unique_parent (stopGate_not_hasRepeat (orMember_is_orGate hk1Par).1) hReq1 hReq2
      subst hEq
      exact ih1 hk2Par
/-- Monotone-forest declaration `andMember_unique_root`. -/
theorem andMember_unique_root {p : Program signature n g} {root : Wire n g}
    (h1 : cornerValue p true root = true) {r1 r2 k : Fin g}
    (h1' : ANDMember p root r1 k) (h2' : ANDMember p root r2 k) : r1 = r2 := by
  induction h1' with
  | self hr1 =>
    cases h2' with
    | self => rfl
    | child _ _ hNotR _ => exact (hNotR hr1).elim
  | @child k1 j1 hk1Par _ hj1NotR hWire1 ih1 =>
    cases h2' with
    | self hr2 => exact (hj1NotR hr2).elim
    | @child k2 _ hk2Par _ _ hWire2 =>
      obtain ⟨a1, ha1⟩ := hWire1
      obtain ⟨a2, ha2⟩ := hWire2
      have hReq1 : ((.gate j1 : Wire n g), true) ∈ req p root k1 :=
        ha1 ▸ reqCorner_subset_req_right (andGate_req_wires h1 (andMember_is_andGate hk1Par) a1)
      have hReq2 : ((.gate j1 : Wire n g), true) ∈ req p root k2 :=
        ha2 ▸ reqCorner_subset_req_right (andGate_req_wires h1 (andMember_is_andGate hk2Par) a2)
      have hEq : k1 = k2 :=
        req_unique_parent (stopGate_not_hasRepeat (andMember_is_andGate hk1Par).1) hReq1 hReq2
      subst hEq
      exact ih1 hk2Par
open scoped Classical in
/-- Monotone-forest declaration `orInputs_disjoint`. -/
theorem orInputs_disjoint {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) {r1 r2 : Fin g}
    (hne : r1 ≠ r2) : Disjoint (orInputs p root r1) (orInputs p root r2) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  obtain ⟨k1, hk1, a1, ha1⟩ := (Finset.mem_filter.mp hi1).2
  obtain ⟨k2, hk2, a2, ha2⟩ := (Finset.mem_filter.mp hi2).2
  have hReq1 : ((.input i : Wire n g), false) ∈ req p root k1 :=
    ha1 ▸ reqCorner_subset_req_left (orGate_req_wires h0 (orMember_is_orGate hk1) a1)
  have hReq2 : ((.input i : Wire n g), false) ∈ req p root k2 :=
    ha2 ▸ reqCorner_subset_req_left (orGate_req_wires h0 (orMember_is_orGate hk2) a2)
  have hEq : k1 = k2 :=
    req_unique_parent (stopGate_not_hasRepeat (orMember_is_orGate hk1).1) hReq1 hReq2
  subst hEq
  exact hne (orMember_unique_root h0 hk1 hk2)
open scoped Classical in
/-- Monotone-forest declaration `andInputs_disjoint`. -/
theorem andInputs_disjoint {p : Program signature n g} {root : Wire n g}
    (h1 : cornerValue p true root = true) {r1 r2 : Fin g}
    (hne : r1 ≠ r2) : Disjoint (andInputs p root r1) (andInputs p root r2) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  obtain ⟨k1, hk1, a1, ha1⟩ := (Finset.mem_filter.mp hi1).2
  obtain ⟨k2, hk2, a2, ha2⟩ := (Finset.mem_filter.mp hi2).2
  have hReq1 : ((.input i : Wire n g), true) ∈ req p root k1 :=
    ha1 ▸ reqCorner_subset_req_right (andGate_req_wires h1 (andMember_is_andGate hk1) a1)
  have hReq2 : ((.input i : Wire n g), true) ∈ req p root k2 :=
    ha2 ▸ reqCorner_subset_req_right (andGate_req_wires h1 (andMember_is_andGate hk2) a2)
  have hEq : k1 = k2 :=
    req_unique_parent (stopGate_not_hasRepeat (andMember_is_andGate hk1).1) hReq1 hReq2
  subst hEq
  exact hne (andMember_unique_root h1 hk1 hk2)
/-- The operation labels and the reader constraints needed to replace a forest component. -/
theorem orMember_rebuild_data {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {r j : Fin g} (hj : ORMember p root r j) :
    (p.lines j).op = .or ∧ j.val ≤ r.val ∧
    (j ≠ r → ∃ t, ORMember p root r t ∧ ∃ a, (p.lines t).wires a = .gate j) ∧
    (∀ t (a : Fin (signature.Arity (p.lines t).op)), j ≠ r →
      (p.lines t).wires a = .gate j → ORMember p root r t) := by
  refine ⟨(orMember_is_orGate hj).2.1, (orMember_le hj).1, ?_, ?_⟩
  · intro hne
    cases hj with
    | self => exact (hne rfl).elim
    | child hp _ _ ha => exact ⟨_, hp, ha⟩
  · intro t a hne hWire
    exact strictOR_only_from_same_root h0 h1 hj hne hWire
/-- The operation labels and the reader constraints needed to replace a forest component. -/
theorem andMember_rebuild_data {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {r j : Fin g} (hj : ANDMember p root r j) :
    (p.lines j).op = .and ∧ j.val ≤ r.val ∧
    (j ≠ r → ∃ t, ANDMember p root r t ∧ ∃ a, (p.lines t).wires a = .gate j) ∧
    (∀ t (a : Fin (signature.Arity (p.lines t).op)), j ≠ r →
      (p.lines t).wires a = .gate j → ANDMember p root r t) := by
  refine ⟨(andMember_is_andGate hj).2.1, (andMember_le hj).1, ?_, ?_⟩
  · intro hne
    cases hj with
    | self => exact (hne rfl).elim
    | child hp _ _ ha => exact ⟨_, hp, ha⟩
  · intro t a hne hWire
    exact strictAND_only_from_same_root h0 h1 hj hne hWire
open scoped Classical in
/-- Monotone-forest declaration `orMember_root_precedes_output`. -/
theorem orMember_root_precedes_output {p : Program signature n g} {root : Wire n g} {r : Fin g}
    (hr : r ∈ ORRoot p root) : (Wire.gate r : Wire n g).toNat ≤ root.toNat :=
  needCorner_precedes_root (orRoot_is_orGate hr).2.2
open scoped Classical in
/-- Monotone-forest declaration `andMember_root_precedes_output`. -/
theorem andMember_root_precedes_output {p : Program signature n g} {root : Wire n g} {r : Fin g}
    (hr : r ∈ ANDRoot p root) : (Wire.gate r : Wire n g).toNat ≤ root.toNat :=
  needCorner_precedes_root (andRoot_is_andGate hr).2.2
private theorem needCorner_parent_of_ne_pair {p : Program signature n g} {root : Wire n g}
    {b : Bool}
    {key : Wire n g × Bool} (h : NeedCorner p root b key) (hNe : key ≠ (root, true)) :
    ∃ k : Fin g, NeedCorner p root b (.gate k, cornerValue p b (.gate k)) ∧
      key ∈ reqCorner p root b k := by
  cases h with
  | output => exact (hNe rfl).elim
  | argument hg ha => exact ⟨_, hg, by simp [reqCorner, hg, ha]⟩
open scoped Classical in
private theorem orGate_mem_orMember {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    ∀ d : ℕ, ∀ k : Fin g, g - k.val ≤ d → ORGate p root k →
      ∃ r ∈ ORRoot p root, ORMember p root r k := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k hk hkOR
    by_cases hkR : k ∈ ORRoot p root
    · exact ⟨k, hkR, ORMember.self hkR⟩
    · have hNotRootWire : (.gate k : Wire n g) ≠ root := by
        intro hEq
        have hVal := hEq ▸ h0
        have hValK : cornerValue p false (.gate k) = false :=
          (needCorner_eq_cornerValue h0 hkOR.2.2).symm
        rw [hValK] at hVal; cases hVal
      obtain ⟨p0, hp0N, hp0Req⟩ :=
        needCorner_parent_of_ne_pair hkOR.2.2 (fun h => hNotRootWire (congrArg Prod.fst h))
      have hp0NotStop : p0 ∉ StopGate p root := by
        intro hp0S
        simp only [reqCorner, hp0N, ite_true, cornerArguments] at hp0Req
        obtain ⟨a, _, hEqW⟩ := Finset.mem_image.mp hp0Req
        exact hkR (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hkOR, Finset.mem_biUnion.mpr ⟨p0, hp0S, Finset.mem_image.mpr
            ⟨a, Finset.mem_univ _, congrArg Prod.fst hEqW⟩⟩⟩))
      have hbfP0 :=
        not_badFlip_of_not_cutGate (fun hc => hp0NotStop (cutGate_subset_stopGate _ _ hc))
      have hp0ValF : cornerValue p false (.gate p0) = false := by
        by_contra hV
        have hVT : cornerValue p false (.gate p0) = true := Bool.eq_true_of_not_eq_false hV
        exact (not_s0_s1_of_not_badFlip hbfP0).2.1 (by simpa [hVT] using hp0N)
      have hp0N0 : NeedCorner p root false (.gate p0, false) := by simpa [hp0ValF] using hp0N
      rcases four_way_of_not_badFlip h0 h1 hbfP0 with hDA | hDO | hPA | hPO
      · exfalso
        have hp0G := goodDual_iff.mpr ⟨Or.inl hDA, stopGate_not_otherBad hp0NotStop⟩
        have hCardOne : (reqCorner p root false p0).card ≤ 1 := by
          simp only [reqCorner, hp0N, ite_true, cornerArguments]
          have hEval : interpretation (p.lines p0).op
              (fun s => cornerValue p false ((p.lines p0).wires s)) = false := by
            simpa [cornerValue_gate] using hp0ValF
          exact Finset.card_image_le.trans
            (selectedPins_card_le_one_of_op (p.lines p0).op _ (Or.inl ⟨hDA.1, hEval⟩))
        have hDualMem : (dualChild p p0, false) ∈ reqCorner p root false p0 :=
          (segEdge_req_dualChild h0 h1 hp0G).1
        have hEqDual : (.gate k : Wire n g) = dualChild p p0 :=
          Prod.ext_iff.mp (Finset.card_le_one.mp hCardOne _ hp0Req _ hDualMem) |>.1
        have hkN1 : NeedCorner p root true (.gate k, true) :=
          needCorner_child_of_reqCorner (hEqDual.symm ▸ (segEdge_req_dualChild h0 h1 hp0G).2)
        have hkGood :=
          goodDual_iff.mpr ⟨Or.inr ⟨hkOR.2.1, hkOR.2.2, hkN1⟩, stopGate_not_otherBad hkOR.1⟩
        have hkNotC : ¬ CutNode p root k := by
          rintro (hS | hE)
          · exact hkOR.1 hS
          · exact hkR (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE, hkOR⟩)))
        have hkNoPar : ¬ ∃ u, segEdge p root u k := by
          rintro ⟨u, huEdge⟩
          have huNoRep := cutGate_not_hasRepeat (not_cutGate_of_not_cutNode huEdge.2.2.1)
          have huReq := huEdge.2.2.2.2.2 ▸ reqCorner_subset_req_left
            (segEdge_req_dualChild h0 h1 huEdge.1).1
          have hEqU := req_unique_parent huNoRep huReq (reqCorner_subset_req_left hp0Req)
          have hOpU := huEdge.2.2.2.2.1.trans hkOR.2.1
          rw [hEqU, hDA.1] at hOpU; cases hOpU
        exact hkR (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hkGood, hkOR.2.1, hkNotC, hkNoPar⟩)))
      · have hp0OR : ORGate p root p0 := ⟨hp0NotStop, hDO.1, hp0N0⟩
        have hWire : ∃ a, (p.lines p0).wires a = .gate k := by
          simp only [reqCorner, hp0N, ite_true, cornerArguments] at hp0Req
          obtain ⟨a, _, hEqW⟩ := Finset.mem_image.mp hp0Req
          exact ⟨a, congrArg Prod.fst hEqW⟩
        obtain ⟨a, ha⟩ := hWire
        have hLt := p.lt_of_lines_wires_eq_gate p0 a k ha
        have hGp0 : p0.val < g := p0.isLt
        obtain ⟨r, hrR, hrMem⟩ := ih (g - p0.val) (by omega) p0 le_rfl hp0OR
        exact ⟨r, hrR, ORMember.child hrMem hkOR hkR ⟨a, ha⟩⟩
      · exact (hPA.2.1 hp0N0).elim
      · have hp0OR : ORGate p root p0 := ⟨hp0NotStop, hPO.1, hp0N0⟩
        have hWire : ∃ a, (p.lines p0).wires a = .gate k := by
          simp only [reqCorner, hp0N, ite_true, cornerArguments] at hp0Req
          obtain ⟨a, _, hEqW⟩ := Finset.mem_image.mp hp0Req
          exact ⟨a, congrArg Prod.fst hEqW⟩
        obtain ⟨a, ha⟩ := hWire
        have hLt := p.lt_of_lines_wires_eq_gate p0 a k ha
        have hGp0 : p0.val < g := p0.isLt
        obtain ⟨r, hrR, hrMem⟩ := ih (g - p0.val) (by omega) p0 le_rfl hp0OR
        exact ⟨r, hrR, ORMember.child hrMem hkOR hkR ⟨a, ha⟩⟩
open scoped Classical in
private theorem andGate_mem_andMember {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    ∀ d : ℕ, ∀ k : Fin g, g - k.val ≤ d → ANDGate p root k →
      ∃ r ∈ ANDRoot p root, ANDMember p root r k := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k hk hkAND
    by_cases hkR : k ∈ ANDRoot p root
    · exact ⟨k, hkR, ANDMember.self hkR⟩
    · have hNotRootWire : (.gate k : Wire n g) ≠ root := by
        intro hEq
        have hbf := not_badFlip_of_not_cutGate (fun hc => hkAND.1 (cutGate_subset_stopGate _ _ hc))
        exact (not_s0_s1_of_not_badFlip hbf).2.1
          (Eq.ndrec (motive := fun w => NeedCorner p root false (w, true))
            NeedCorner.output hEq.symm)
      obtain ⟨p0, hp0N, hp0Req⟩ :=
        needCorner_parent_of_ne_pair hkAND.2.2 (fun h => hNotRootWire (congrArg Prod.fst h))
      have hp0NotStop : p0 ∉ StopGate p root := by
        intro hp0S
        simp only [reqCorner, hp0N, ite_true, cornerArguments] at hp0Req
        obtain ⟨a, _, hEqW⟩ := Finset.mem_image.mp hp0Req
        exact hkR (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hkAND, Finset.mem_biUnion.mpr ⟨p0, hp0S, Finset.mem_image.mpr
            ⟨a, Finset.mem_univ _, congrArg Prod.fst hEqW⟩⟩⟩))
      have hbfP0 :=
        not_badFlip_of_not_cutGate (fun hc => hp0NotStop (cutGate_subset_stopGate _ _ hc))
      have hp0ValT : cornerValue p true (.gate p0) = true := by
        by_contra hV
        have hVF : cornerValue p true (.gate p0) = false := Bool.eq_false_iff.mpr hV
        exact (not_s0_s1_of_not_badFlip hbfP0).2.2 (by simpa [hVF] using hp0N)
      have hp0N1 : NeedCorner p root true (.gate p0, true) := by simpa [hp0ValT] using hp0N
      rcases four_way_of_not_badFlip h0 h1 hbfP0 with hDA | hDO | hPA | hPO
      · have hp0AND : ANDGate p root p0 := ⟨hp0NotStop, hDA.1, hp0N1⟩
        have hWire : ∃ a, (p.lines p0).wires a = .gate k := by
          simp only [reqCorner, hp0N, ite_true, cornerArguments] at hp0Req
          obtain ⟨a, _, hEqW⟩ := Finset.mem_image.mp hp0Req
          exact ⟨a, congrArg Prod.fst hEqW⟩
        obtain ⟨a, ha⟩ := hWire
        have hLt := p.lt_of_lines_wires_eq_gate p0 a k ha
        have hGp0 : p0.val < g := p0.isLt
        obtain ⟨r, hrR, hrMem⟩ := ih (g - p0.val) (by omega) p0 le_rfl hp0AND
        exact ⟨r, hrR, ANDMember.child hrMem hkAND hkR ⟨a, ha⟩⟩
      · exfalso
        have hp0G := goodDual_iff.mpr ⟨Or.inr hDO, stopGate_not_otherBad hp0NotStop⟩
        have hCardOne : (reqCorner p root true p0).card ≤ 1 := by
          simp only [reqCorner, hp0N, ite_true, cornerArguments]
          have hEval : interpretation (p.lines p0).op
              (fun s => cornerValue p true ((p.lines p0).wires s)) = true := by
            simpa [cornerValue_gate] using hp0ValT
          exact Finset.card_image_le.trans
            (selectedPins_card_le_one_of_op (p.lines p0).op _ (Or.inr ⟨hDO.1, hEval⟩))
        have hDualMem : (dualChild p p0, true) ∈ reqCorner p root true p0 :=
          (segEdge_req_dualChild h0 h1 hp0G).2
        have hEqDual : (.gate k : Wire n g) = dualChild p p0 :=
          Prod.ext_iff.mp (Finset.card_le_one.mp hCardOne _ hp0Req _ hDualMem) |>.1
        have hkN0 : NeedCorner p root false (.gate k, false) :=
          needCorner_child_of_reqCorner (hEqDual.symm ▸ (segEdge_req_dualChild h0 h1 hp0G).1)
        have hkGood :=
          goodDual_iff.mpr ⟨Or.inl ⟨hkAND.2.1, hkN0, hkAND.2.2⟩, stopGate_not_otherBad hkAND.1⟩
        have hkNotC : ¬ CutNode p root k := by
          rintro (hS | hE)
          · exact hkAND.1 hS
          · exact hkR (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE, hkAND⟩)))
        have hkNoPar : ¬ ∃ u, segEdge p root u k := by
          rintro ⟨u, huEdge⟩
          have huNoRep := cutGate_not_hasRepeat (not_cutGate_of_not_cutNode huEdge.2.2.1)
          have huReq := huEdge.2.2.2.2.2 ▸ reqCorner_subset_req_right
            (segEdge_req_dualChild h0 h1 huEdge.1).2
          have hEqU := req_unique_parent huNoRep huReq (reqCorner_subset_req_right hp0Req)
          have hOpU := huEdge.2.2.2.2.1.trans hkAND.2.1
          rw [hEqU, hDO.1] at hOpU; cases hOpU
        exact hkR (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hkGood, hkAND.2.1, hkNotC, hkNoPar⟩)))
      · have hp0AND : ANDGate p root p0 := ⟨hp0NotStop, hPA.1, hp0N1⟩
        have hWire : ∃ a, (p.lines p0).wires a = .gate k := by
          simp only [reqCorner, hp0N, ite_true, cornerArguments] at hp0Req
          obtain ⟨a, _, hEqW⟩ := Finset.mem_image.mp hp0Req
          exact ⟨a, congrArg Prod.fst hEqW⟩
        obtain ⟨a, ha⟩ := hWire
        have hLt := p.lt_of_lines_wires_eq_gate p0 a k ha
        have hGp0 : p0.val < g := p0.isLt
        obtain ⟨r, hrR, hrMem⟩ := ih (g - p0.val) (by omega) p0 le_rfl hp0AND
        exact ⟨r, hrR, ANDMember.child hrMem hkAND hkR ⟨a, ha⟩⟩
      · exact (hPO.2.2 hp0N1).elim
open scoped Classical in
/-- Every non-stop gate belongs to a clean monotone component. -/
theorem non_stop_mem_forest {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : k ∉ StopGate p root) :
    (∃ r ∈ ORRoot p root, ORMember p root r k) ∨
      (∃ r ∈ ANDRoot p root, ANDMember p root r k) := by
  have hFlip := not_badFlip_of_not_cutGate (fun h => hk (cutGate_subset_stopGate _ _ h))
  have hClass : ORGate p root k ∨ ANDGate p root k := by
    rcases four_way_of_not_badFlip h0 h1 hFlip with hDA | hDO | hPA | hPO
    · exact Or.inr ⟨hk, hDA.1, hDA.2.2⟩
    · exact Or.inl ⟨hk, hDO.1, hDO.2.1⟩
    · exact Or.inr ⟨hk, hPA.1, hPA.2.2⟩
    · exact Or.inl ⟨hk, hPO.1, hPO.2.1⟩
  exact hClass.imp (orGate_mem_orMember h0 h1 g k (by omega))
    (andGate_mem_andMember h0 h1 g k (by omega))
open scoped Classical in
/-- Monotone-forest declaration `need_input_in_stop_or_forest`. -/
theorem need_input_in_stop_or_forest {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {i : Fin n} (hi : i ∈ needInputs p root false) :
    i ∈ stopInputs p root ∨ (∃ r ∈ ORRoot p root, i ∈ orInputs p root r) ∨
      (∃ r ∈ ANDRoot p root, i ∈ andInputs p root r) := by
  have hiNeed := (Finset.mem_filter.mp hi).2
  obtain ⟨k, hkNeed, hkReq⟩ := needCorner_parent_of_ne_pair hiNeed (by intro h; cases h)
  simp only [reqCorner, hkNeed, ite_true, cornerArguments] at hkReq
  obtain ⟨a, _, he⟩ := Finset.mem_image.mp hkReq
  have ha : (p.lines k).wires a = .input i := congrArg Prod.fst he
  by_cases hk : k ∈ StopGate p root
  · exact Or.inl (stopInput_mem_of_wire hk a ha)
  rcases non_stop_mem_forest h0 h1 hk with ⟨r, hr, hm⟩ | ⟨r, hr, hm⟩
  · exact Or.inr (Or.inl ⟨r, hr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hm, a, ha⟩⟩)
  · exact Or.inr (Or.inr ⟨r, hr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hm, a, ha⟩⟩)
/-! #### Structured input coverage, perturbation invariance, and `clean_case2_structure` -/
open scoped Classical in
/-- Well-behaved input coordinates isolated inside both `ORRoot` and `ANDRoot`. -/
@[expose] noncomputable def structuredInputs (p : Program signature n g) (root : Wire n g) :
    Finset (Fin n) :=
  Finset.univ.filter fun i =>
    i ∉ cutInputs p root ∧
      (∃ r ∈ ORRoot p root, i ∈ orInputs p root r) ∧
      (∃ r' ∈ ANDRoot p root, i ∈ andInputs p root r')
open scoped Classical in
theorem structuredInputs_not_cut {p : Program signature n g} {root : Wire n g} {i : Fin n}
    (hi : i ∈ structuredInputs p root) : i ∉ cutInputs p root :=
  (Finset.mem_filter.mp hi).2.1
open scoped Classical in
/-- Monotone-forest declaration `structuredInputs_mem_orInputs`. -/
theorem structuredInputs_mem_orInputs {p : Program signature n g} {root : Wire n g} {i : Fin n}
    (hi : i ∈ structuredInputs p root) : ∃ r ∈ ORRoot p root, i ∈ orInputs p root r :=
  (Finset.mem_filter.mp hi).2.2.1
open scoped Classical in
/-- Monotone-forest declaration `structuredInputs_mem_andInputs`. -/
theorem structuredInputs_mem_andInputs {p : Program signature n g} {root : Wire n g} {i : Fin n}
    (hi : i ∈ structuredInputs p root) : ∃ r ∈ ANDRoot p root, i ∈ andInputs p root r :=
  (Finset.mem_filter.mp hi).2.2.2
open scoped Classical in
/-- Monotone-forest declaration `card_structuredInputs_ge`. -/
theorem card_structuredInputs_ge {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    n ≤ (structuredInputs c.program (c.outputs 0)).card + 14 * B +
      1671 * slack c.program (c.outputs 0) := by
  classical
  let p := c.program
  let root := c.outputs 0
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  let drop0 := Finset.univ \ needInputs p root false
  let drop1 := Finset.univ \ needInputs p root true
  let miss0 := (needInputs p root false \ cutInputs p root).filter fun i =>
    ¬ ∃ r ∈ ORRoot p root, i ∈ orInputs p root r
  let miss1 := (needInputs p root true \ cutInputs p root).filter fun i =>
    ¬ ∃ r' ∈ ANDRoot p root, i ∈ andInputs p root r'
  have hCover : (Finset.univ : Finset (Fin n)) ⊆
      cutInputs p root ∪ drop0 ∪ drop1 ∪ miss0 ∪ miss1 ∪ structuredInputs p root := by
    intro i _
    by_cases hiC : i ∈ cutInputs p root
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ hiC))))
    · by_cases hi0 : i ∈ needInputs p root false
      · by_cases hi1 : i ∈ needInputs p root true
        · by_cases hiOR : ∃ r ∈ ORRoot p root, i ∈ orInputs p root r
          · by_cases hiAND : ∃ r' ∈ ANDRoot p root, i ∈ andInputs p root r'
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hiC, hiOR, hiAND⟩)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi1, hiC⟩, hiAND⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi0, hiC⟩, hiOR⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi1⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi0⟩)))))
  have hDrop0 : drop0.card ≤ B := by
    have hNI := card_needInputs_ge_of_sparse c hc hSparse false hf0
    have hSub : needInputs p root false ⊆ Finset.univ := Finset.subset_univ _
    have hEq := Finset.card_sdiff_add_card_eq_card hSub
    dsimp only [drop0, p, root] at hEq ⊢
    simp only [Finset.card_univ, Fintype.card_fin] at hEq
    omega
  have hDrop1 : drop1.card ≤ B := by
    have hNI := card_needInputs_ge_of_sparse c hc hSparse true hf1
    have hSub : needInputs p root true ⊆ Finset.univ := Finset.subset_univ _
    have hEq := Finset.card_sdiff_add_card_eq_card hSub
    dsimp only [drop1, p, root] at hEq ⊢
    simp only [Finset.card_univ, Fintype.card_fin] at hEq
    omega
  have hExMiss0 : ∀ i ∈ miss0, ∃ u ∈ segTopAND p root, ∃ k0 : Fin c.size,
      SegAnc p root u k0 ∧ dualChild p k0 = .input i := by
    intro i hi
    obtain ⟨hi0C, hiNoOR⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi0, hiNC⟩ := Finset.mem_sdiff.mp hi0C
    have hNi : NeedCorner p root false (.input i, false) := (Finset.mem_filter.mp hi0).2
    have hNotRoot : (.input i : Wire n c.size) ≠ root := by
      intro hEq
      have hV := hEq ▸ h0
      simp [cornerValue_input] at hV
    obtain ⟨k0, hk0N, hk0Req⟩ :=
      needCorner_parent_of_ne_pair hNi (fun h => hNotRoot (congrArg Prod.fst h))
    have hk0NotStop : k0 ∉ StopGate p root := by
      intro hk0S
      simp only [reqCorner, hk0N, ite_true, cornerArguments] at hk0Req
      obtain ⟨a, _, hEqW⟩ := Finset.mem_image.mp hk0Req
      exact hiNC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Or.inr (Or.inr ⟨k0, hk0S, a, congrArg Prod.fst hEqW⟩)⟩)
    have hbf := not_badFlip_of_not_cutGate (fun hc => hk0NotStop (cutGate_subset_stopGate _ _ hc))
    have hk0ValF : cornerValue p false (.gate k0) = false := by
      by_contra hV
      have hVT : cornerValue p false (.gate k0) = true := Bool.eq_true_of_not_eq_false hV
      exact (not_s0_s1_of_not_badFlip hbf).2.1 (by simpa [hVT] using hk0N)
    have hk0N0 : NeedCorner p root false (.gate k0, false) := by simpa [hk0ValF] using hk0N
    have hk0Dual : IsDualAND p root k0 := by
      rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
      · exact hDA
      · exfalso
        have hk0OR : ORGate p root k0 := ⟨hk0NotStop, hDO.1, hk0N0⟩
        obtain ⟨r, hrR, hrMem⟩ := orGate_mem_orMember h0 h1 c.size k0 (by omega) hk0OR
        simp only [reqCorner, hk0N, ite_true, cornerArguments] at hk0Req
        obtain ⟨a, _, hEqW⟩ := Finset.mem_image.mp hk0Req
        exact hiNoOR ⟨r, hrR, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, k0, hrMem, a, congrArg Prod.fst hEqW⟩⟩
      · exact (hPA.2.1 hk0N0).elim
      · exfalso
        have hk0OR : ORGate p root k0 := ⟨hk0NotStop, hPO.1, hk0N0⟩
        obtain ⟨r, hrR, hrMem⟩ := orGate_mem_orMember h0 h1 c.size k0 (by omega) hk0OR
        simp only [reqCorner, hk0N, ite_true, cornerArguments] at hk0Req
        obtain ⟨a, _, hEqW⟩ := Finset.mem_image.mp hk0Req
        exact hiNoOR ⟨r, hrR, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, k0, hrMem, a, congrArg Prod.fst hEqW⟩⟩
    have hk0G := goodDual_iff.mpr ⟨Or.inl hk0Dual, stopGate_not_otherBad hk0NotStop⟩
    have hDualMem : (dualChild p k0, false) ∈ reqCorner p root false k0 :=
      (segEdge_req_dualChild h0 h1 hk0G).1
    have hCardOne : (reqCorner p root false k0).card ≤ 1 := by
      simp only [reqCorner, hk0N, ite_true, cornerArguments]
      have hEval : interpretation (p.lines k0).op
          (fun s => cornerValue p false ((p.lines k0).wires s)) = false := by
        simpa [cornerValue_gate] using hk0ValF
      exact Finset.card_image_le.trans
        (selectedPins_card_le_one_of_op (p.lines k0).op _ (Or.inl ⟨hk0Dual.1, hEval⟩))
    have hDualEq : dualChild p k0 = .input i :=
      (Prod.ext_iff.mp (Finset.card_le_one.mp hCardOne _ hk0Req _ hDualMem) |>.1).symm
    have hk0NotC : ¬ CutNode p root k0 := by
      rintro (hS | hE)
      · exact hk0NotStop hS
      · obtain ⟨_, j, _, hjD⟩ := hE
        rw [hDualEq] at hjD; cases hjD
    obtain ⟨u, huMem, huAnc⟩ :=
      exists_segTopAND_of_goodDual c.size k0 (by omega) hk0G hk0Dual.1 hk0NotC
    exact ⟨u, huMem, k0, huAnc, hDualEq⟩
  choose uOf0 huProp0 using fun i (hi : i ∈ miss0) => hExMiss0 i hi
  have hMiss0Le : miss0.card ≤ (segTopAND p root).card := by
    by_cases hEmpty : miss0 = ∅
    · simp [hEmpty]
    · obtain ⟨i0, hi0⟩ := Finset.ne_empty_iff_nonempty.mp hEmpty
      let fDef := uOf0 i0 hi0
      let fMap (i : Fin n) : Fin c.size := if hi : i ∈ miss0 then uOf0 i hi else fDef
      have hfMap {i} (hi : i ∈ miss0) : fMap i = uOf0 i hi := by
        simp only [fMap]; split_ifs; rfl
      refine Finset.card_le_card_of_injOn fMap
        (fun i hi => by rw [hfMap hi]; exact (huProp0 i hi).1) ?_
      intro i1 hi1 i2 hi2 hEq
      have hEq' : uOf0 i1 hi1 = uOf0 i2 hi2 := by rwa [hfMap hi1, hfMap hi2] at hEq
      obtain ⟨_, k1, hk1Anc, hk1D⟩ := huProp0 i1 hi1
      obtain ⟨hu2, k2, hk2Anc, hk2D⟩ := huProp0 i2 hi2
      rw [← hEq'] at hk2Anc
      have hkEq := segAnc_dualChild_input_eq h0 h1 c.size (uOf0 i1 hi1) k1 k2 i1 i2
        (Nat.le_of_lt (uOf0 i1 hi1).isLt) hk1Anc hk2Anc hk1D hk2D
      rw [hkEq] at hk1D
      have hInEq := hk1D.symm.trans hk2D
      cases hInEq
      rfl
  have hExMiss1 : ∀ i ∈ miss1, ∃ u ∈ segTopOR p root, ∃ k1 : Fin c.size,
      SegAnc p root u k1 ∧ dualChild p k1 = .input i := by
    intro i hi
    obtain ⟨hi1C, hiNoAND⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi1, hiNC⟩ := Finset.mem_sdiff.mp hi1C
    have hNi : NeedCorner p root true (.input i, true) := (Finset.mem_filter.mp hi1).2
    have hNotRoot : (.input i : Wire n c.size) ≠ root := by
      intro hEq
      have hV := hEq ▸ h0
      simp [cornerValue_input] at hV
    obtain ⟨k1, hk1N, hk1Req⟩ :=
      needCorner_parent_of_ne_pair hNi (fun h => hNotRoot (congrArg Prod.fst h))
    have hk1NotStop : k1 ∉ StopGate p root := by
      intro hk1S
      simp only [reqCorner, hk1N, ite_true, cornerArguments] at hk1Req
      obtain ⟨a, _, hEqW⟩ := Finset.mem_image.mp hk1Req
      exact hiNC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Or.inr (Or.inr ⟨k1, hk1S, a, congrArg Prod.fst hEqW⟩)⟩)
    have hbf := not_badFlip_of_not_cutGate (fun hc => hk1NotStop (cutGate_subset_stopGate _ _ hc))
    have hk1ValT : cornerValue p true (.gate k1) = true := by
      by_contra hV
      have hVF : cornerValue p true (.gate k1) = false := Bool.eq_false_iff.mpr hV
      exact (not_s0_s1_of_not_badFlip hbf).2.2 (by simpa [hVF] using hk1N)
    have hk1N1 : NeedCorner p root true (.gate k1, true) := by simpa [hk1ValT] using hk1N
    have hk1Dual : IsDualOR p root k1 := by
      rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
      · exfalso
        have hk1AND : ANDGate p root k1 := ⟨hk1NotStop, hDA.1, hk1N1⟩
        obtain ⟨r, hrR, hrMem⟩ := andGate_mem_andMember h0 h1 c.size k1 (by omega) hk1AND
        simp only [reqCorner, hk1N, ite_true, cornerArguments] at hk1Req
        obtain ⟨a, _, hEqW⟩ := Finset.mem_image.mp hk1Req
        exact hiNoAND ⟨r, hrR, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, k1, hrMem, a, congrArg Prod.fst hEqW⟩⟩
      · exact hDO
      · exfalso
        have hk1AND : ANDGate p root k1 := ⟨hk1NotStop, hPA.1, hk1N1⟩
        obtain ⟨r, hrR, hrMem⟩ := andGate_mem_andMember h0 h1 c.size k1 (by omega) hk1AND
        simp only [reqCorner, hk1N, ite_true, cornerArguments] at hk1Req
        obtain ⟨a, _, hEqW⟩ := Finset.mem_image.mp hk1Req
        exact hiNoAND ⟨r, hrR, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, k1, hrMem, a, congrArg Prod.fst hEqW⟩⟩
      · exact (hPO.2.2 hk1N1).elim
    have hk1G := goodDual_iff.mpr ⟨Or.inr hk1Dual, stopGate_not_otherBad hk1NotStop⟩
    have hDualMem : (dualChild p k1, true) ∈ reqCorner p root true k1 :=
      (segEdge_req_dualChild h0 h1 hk1G).2
    have hCardOne : (reqCorner p root true k1).card ≤ 1 := by
      simp only [reqCorner, hk1N, ite_true, cornerArguments]
      have hEval : interpretation (p.lines k1).op
          (fun s => cornerValue p true ((p.lines k1).wires s)) = true := by
        simpa [cornerValue_gate] using hk1ValT
      exact Finset.card_image_le.trans
        (selectedPins_card_le_one_of_op (p.lines k1).op _ (Or.inr ⟨hk1Dual.1, hEval⟩))
    have hDualEq : dualChild p k1 = .input i :=
      (Prod.ext_iff.mp (Finset.card_le_one.mp hCardOne _ hk1Req _ hDualMem) |>.1).symm
    have hk1NotC : ¬ CutNode p root k1 := by
      rintro (hS | hE)
      · exact hk1NotStop hS
      · obtain ⟨_, j, _, hjD⟩ := hE
        rw [hDualEq] at hjD; cases hjD
    obtain ⟨u, huMem, huAnc⟩ :=
      exists_segTopOR_of_goodDual c.size k1 (by omega) hk1G hk1Dual.1 hk1NotC
    exact ⟨u, huMem, k1, huAnc, hDualEq⟩
  choose uOf1 huProp1 using fun i (hi : i ∈ miss1) => hExMiss1 i hi
  have hMiss1Le : miss1.card ≤ (segTopOR p root).card := by
    by_cases hEmpty : miss1 = ∅
    · simp [hEmpty]
    · obtain ⟨i0, hi0⟩ := Finset.ne_empty_iff_nonempty.mp hEmpty
      let fDef := uOf1 i0 hi0
      let fMap (i : Fin n) : Fin c.size := if hi : i ∈ miss1 then uOf1 i hi else fDef
      have hfMap {i} (hi : i ∈ miss1) : fMap i = uOf1 i hi := by
        simp only [fMap]; split_ifs; rfl
      refine Finset.card_le_card_of_injOn fMap
        (fun i hi => by rw [hfMap hi]; exact (huProp1 i hi).1) ?_
      intro i1 hi1 i2 hi2 hEq
      have hEq' : uOf1 i1 hi1 = uOf1 i2 hi2 := by rwa [hfMap hi1, hfMap hi2] at hEq
      obtain ⟨_, k1, hk1Anc, hk1D⟩ := huProp1 i1 hi1
      obtain ⟨hu2, k2, hk2Anc, hk2D⟩ := huProp1 i2 hi2
      rw [← hEq'] at hk2Anc
      have hkEq := segAnc_dualChild_input_eq h0 h1 c.size (uOf1 i1 hi1) k1 k2 i1 i2
        (Nat.le_of_lt (uOf1 i1 hi1).isLt) hk1Anc hk2Anc hk1D hk2D
      rw [hkEq] at hk1D
      have hInEq := hk1D.symm.trans hk2D
      cases hInEq
      rfl
  have hCardCov := Finset.card_le_card hCover
  have hU1 := Finset.card_union_le (cutInputs p root ∪ drop0 ∪ drop1 ∪ miss0 ∪ miss1)
    (structuredInputs p root)
  have hU2 := Finset.card_union_le (cutInputs p root ∪ drop0 ∪ drop1 ∪ miss0) miss1
  have hU3 := Finset.card_union_le (cutInputs p root ∪ drop0 ∪ drop1) miss0
  have hU4 := Finset.card_union_le (cutInputs p root ∪ drop0) drop1
  have hU5 := Finset.card_union_le (cutInputs p root) drop0
  have hCut := card_cutInputs_le_slack p root h0 h1
  have hSegAND := card_segTopAND_tight c hc hSparse hf0 hf1
  have hSegOR := card_segTopOR_tight c hc hSparse hf0 hf1
  simp only [Finset.card_univ, Fintype.card_fin] at hCardCov
  dsimp only [p, root] at hCardCov hU1 hU2 hU3 hU4 hU5 hCut hMiss0Le hMiss1Le hDrop0 hDrop1 ⊢
  omega
open scoped Classical in
/-- Two-Corner Bottleneck Ledger Theorem (inspired by Schlesinger's `Frontier/Ledger/LowerBound`):
    The circuit output is completely determined by `cutInputs p root` (at most `116 * slack` bits),
    the 1-bit traces at `ORRoot p root`, and the 1-bit traces at `ANDRoot p root`. -/
theorem eval_eq_of_cutInputs_and_roots {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (x y : BitString n)
    (hCut : ∀ i ∈ cutInputs p root, y i = x i)
    (hOR : ∀ r ∈ ORRoot p root,
      p.trace interpretation y (.gate r) = p.trace interpretation x (.gate r))
    (hAND : ∀ r' ∈ ANDRoot p root,
      p.trace interpretation y (.gate r') = p.trace interpretation x (.gate r')) :
    p.trace interpretation y root = p.trace interpretation x root := by
  let StrictOR (k : Fin g) : Prop := ∃ r ∈ ORRoot p root, ORMember p root r k ∧ k ≠ r
  let StrictAND (k : Fin g) : Prop := ∃ r' ∈ ANDRoot p root, ANDMember p root r' k ∧ k ≠ r'
  have hMain : ∀ m : ℕ, ∀ k : Fin g, k.val ≤ m → ¬ StrictOR k → ¬ StrictAND k →
      p.trace interpretation y (.gate k) = p.trace interpretation x (.gate k) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hk hNotSOR hNotSAND
      by_cases hkOR : k ∈ ORRoot p root
      · exact hOR k hkOR
      · by_cases hkAND : k ∈ ANDRoot p root
        · exact hAND k hkAND
        · have hkStop : k ∈ StopGate p root := by
            by_contra hkNotS
            have hbf :=
              not_badFlip_of_not_cutGate (fun hc => hkNotS (cutGate_subset_stopGate _ _ hc))
            rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
            · have hkANDGate : ANDGate p root k := ⟨hkNotS, hDA.1, hDA.2.2⟩
              obtain ⟨r, hrR, hrMem⟩ := andGate_mem_andMember h0 h1 g k (by omega) hkANDGate
              by_cases hEq : k = r
              · subst hEq; exact hkAND hrR
              · exact hNotSAND ⟨r, hrR, hrMem, hEq⟩
            · have hkORGate : ORGate p root k := ⟨hkNotS, hDO.1, hDO.2.1⟩
              obtain ⟨r, hrR, hrMem⟩ := orGate_mem_orMember h0 h1 g k (by omega) hkORGate
              by_cases hEq : k = r
              · subst hEq; exact hkOR hrR
              · exact hNotSOR ⟨r, hrR, hrMem, hEq⟩
            · have hkANDGate : ANDGate p root k := ⟨hkNotS, hPA.1, hPA.2.2⟩
              obtain ⟨r, hrR, hrMem⟩ := andGate_mem_andMember h0 h1 g k (by omega) hkANDGate
              by_cases hEq : k = r
              · subst hEq; exact hkAND hrR
              · exact hNotSAND ⟨r, hrR, hrMem, hEq⟩
            · have hkORGate : ORGate p root k := ⟨hkNotS, hPO.1, hPO.2.1⟩
              obtain ⟨r, hrR, hrMem⟩ := orGate_mem_orMember h0 h1 g k (by omega) hkORGate
              by_cases hEq : k = r
              · subst hEq; exact hkOR hrR
              · exact hNotSOR ⟨r, hrR, hrMem, hEq⟩
          rw [p.trace_gate, p.trace_gate]
          congr 1
          funext a
          cases hWire : (p.lines k).wires a with
          | input i =>
            have hiCut : i ∈ cutInputs p root := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨k, hkStop, a, hWire⟩)⟩
            simpa using hCut i hiCut
          | gate u =>
            have huLt := p.lt_of_lines_wires_eq_gate k a u hWire
            have huNotSOR : ¬ StrictOR u := by
              rintro ⟨r, hrR, huMem, hne⟩
              have hkMem := strictOR_only_from_same_root h0 h1 huMem hne hWire
              by_cases hEq : k = r
              · subst hEq; exact hkOR hrR
              · exact hNotSOR ⟨r, hrR, hkMem, hEq⟩
            have huNotSAND : ¬ StrictAND u := by
              rintro ⟨r', hrR', huMem', hne'⟩
              have hkMem' := strictAND_only_from_same_root h0 h1 huMem' hne' hWire
              by_cases hEq : k = r'
              · subst hEq; exact hkAND hrR'
              · exact hNotSAND ⟨r', hrR', hkMem', hEq⟩
            exact ih u.val (by omega) u le_rfl huNotSOR huNotSAND
  cases hRoot : root with
  | input i =>
    exfalso
    have hV := hRoot ▸ h0
    simp [cornerValue_input] at hV
  | gate k0 =>
    have hk0NotSOR : ¬ StrictOR k0 := by
      rintro ⟨r, hr, hMem, hne⟩
      have hLt := (orMember_le hMem).2 hne
      have hPre := needCorner_precedes_root ((orRoot_is_orGate hr).2.2)
      rw [hRoot] at hPre
      simp only [Wire.toNat_gate, Nat.add_le_add_iff_left] at hPre
      omega
    have hk0NotSAND : ¬ StrictAND k0 := by
      rintro ⟨r', hr', hMem', hne'⟩
      have hLt := (andMember_le hMem').2 hne'
      have hPre := needCorner_precedes_root ((andRoot_is_andGate hr').2.2)
      rw [hRoot] at hPre
      simp only [Wire.toNat_gate, Nat.add_le_add_iff_left] at hPre
      omega
    exact hMain k0.val k0 le_rfl hk0NotSOR hk0NotSAND
open scoped Classical in
/-- At a stop gate, agreement on raw input arguments can be replaced by
agreement on the actual gate output. -/
theorem stopReaders_perturbation_invariant {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (x y : BitString n)
    (hStop : ∀ k ∈ StopGate p root,
      (∀ a i, (p.lines k).wires a = .input i → y i = x i) ∨
      p.trace interpretation y (.gate k) = p.trace interpretation x (.gate k))
    (hOR : ∀ r ∈ ORRoot p root,
      (∃ w ∈ orInputs p root r, x w = true ∧ y w = true) ∨
      (∀ i ∈ orInputs p root r, y i = x i))
    (hAND : ∀ r' ∈ ANDRoot p root,
      (∃ u ∈ andInputs p root r', x u = false ∧ y u = false) ∨
      (∀ i ∈ andInputs p root r', y i = x i)) :
    p.trace interpretation y root = p.trace interpretation x root := by
  let StrictOR (k : Fin g) : Prop := ∃ r ∈ ORRoot p root, ORMember p root r k ∧ k ≠ r
  let StrictAND (k : Fin g) : Prop := ∃ r' ∈ ANDRoot p root, ANDMember p root r' k ∧ k ≠ r'
  have hMain : ∀ m : ℕ, ∀ k : Fin g, k.val ≤ m → ¬ StrictOR k → ¬ StrictAND k →
      p.trace interpretation y (.gate k) = p.trace interpretation x (.gate k) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hk hNotSOR hNotSAND
      by_cases hkOR : k ∈ ORRoot p root
      · rcases hOR k hkOR with ⟨w, hwIn, hwx, hwy⟩ | hAgree
        · rw [orInputs_sound hwIn x hwx, orInputs_sound hwIn y hwy]
        · have hInner : ∀ m2 : ℕ, ∀ j : Fin g, j.val ≤ m2 → j.val ≤ k.val →
              ORMember p root k j →
                p.trace interpretation y (.gate j) = p.trace interpretation x (.gate j) := by
            intro m2
            induction m2 using Nat.strong_induction_on with
            | ind m2 ih2 =>
              intro j hj hjLeK hjMem
              rw [p.trace_gate, p.trace_gate]
              congr 1
              funext a
              cases hWire : (p.lines j).wires a with
              | input i =>
                simpa using hAgree i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hjMem, a, hWire⟩)
              | gate u =>
                have huLt := p.lt_of_lines_wires_eq_gate j a u hWire
                by_cases huSub : ORGate p root u ∧ u ∉ ORRoot p root
                · have huMem : ORMember p root k u :=
                    ORMember.child hjMem huSub.1 huSub.2 ⟨a, hWire⟩
                  exact ih2 u.val (by omega) u le_rfl (by omega) huMem
                · have huNotSOR : ¬ StrictOR u := by
                    rintro ⟨r1, _, huMem1, hne1⟩
                    have huOR := orMember_is_orGate huMem1
                    have huNotRoot : u ∉ ORRoot p root := by
                      intro huR
                      cases huMem1 with
                      | self => exact hne1 rfl
                      | child _ _ hNR _ => exact hNR huR
                    exact huSub ⟨huOR, huNotRoot⟩
                  have huNotSAND : ¬ StrictAND u := by
                    rintro ⟨r', _, huMem', hne'⟩
                    have hjAND := strictAND_only_from_same_root h0 h1 huMem' hne' hWire
                    have hjOp1 := (andMember_is_andGate hjAND).2.1
                    have hjOp2 := (orMember_is_orGate hjMem).2.1
                    rw [hjOp1] at hjOp2; cases hjOp2
                  exact ih u.val (by omega) u le_rfl huNotSOR huNotSAND
          exact hInner k.val k le_rfl le_rfl (ORMember.self hkOR)
      · by_cases hkAND : k ∈ ANDRoot p root
        · rcases hAND k hkAND with ⟨u, huIn, hux, huy⟩ | hAgree
          · rw [andInputs_sound huIn x hux, andInputs_sound huIn y huy]
          · have hInner : ∀ m2 : ℕ, ∀ j : Fin g, j.val ≤ m2 → j.val ≤ k.val →
                ANDMember p root k j →
                  p.trace interpretation y (.gate j) = p.trace interpretation x (.gate j) := by
              intro m2
              induction m2 using Nat.strong_induction_on with
              | ind m2 ih2 =>
                intro j hj hjLeK hjMem
                rw [p.trace_gate, p.trace_gate]
                congr 1
                funext a
                cases hWire : (p.lines j).wires a with
                | input i =>
                  simpa using
                    hAgree i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hjMem, a, hWire⟩)
                | gate u =>
                  have huLt := p.lt_of_lines_wires_eq_gate j a u hWire
                  by_cases huSub : ANDGate p root u ∧ u ∉ ANDRoot p root
                  · have huMem : ANDMember p root k u :=
                      ANDMember.child hjMem huSub.1 huSub.2 ⟨a, hWire⟩
                    exact ih2 u.val (by omega) u le_rfl (by omega) huMem
                  · have huNotSAND : ¬ StrictAND u := by
                      rintro ⟨r1, _, huMem1, hne1⟩
                      have huAND := andMember_is_andGate huMem1
                      have huNotRoot : u ∉ ANDRoot p root := by
                        intro huR
                        cases huMem1 with
                        | self => exact hne1 rfl
                        | child _ _ hNR _ => exact hNR huR
                      exact huSub ⟨huAND, huNotRoot⟩
                    have huNotSOR : ¬ StrictOR u := by
                      rintro ⟨r, _, huMem, hne⟩
                      have hjOR := strictOR_only_from_same_root h0 h1 huMem hne hWire
                      have hjOp1 := (orMember_is_orGate hjOR).2.1
                      have hjOp2 := (andMember_is_andGate hjMem).2.1
                      rw [hjOp1] at hjOp2; cases hjOp2
                    exact ih u.val (by omega) u le_rfl huNotSOR huNotSAND
            exact hInner k.val k le_rfl le_rfl (ANDMember.self hkAND)
        · have hkStop : k ∈ StopGate p root := by
            by_contra hkNotS
            have hbf :=
              not_badFlip_of_not_cutGate (fun hc => hkNotS (cutGate_subset_stopGate _ _ hc))
            rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
            · have hkANDGate : ANDGate p root k := ⟨hkNotS, hDA.1, hDA.2.2⟩
              obtain ⟨r, hrR, hrMem⟩ := andGate_mem_andMember h0 h1 g k (by omega) hkANDGate
              by_cases hEq : k = r
              · subst hEq; exact hkAND hrR
              · exact hNotSAND ⟨r, hrR, hrMem, hEq⟩
            · have hkORGate : ORGate p root k := ⟨hkNotS, hDO.1, hDO.2.1⟩
              obtain ⟨r, hrR, hrMem⟩ := orGate_mem_orMember h0 h1 g k (by omega) hkORGate
              by_cases hEq : k = r
              · subst hEq; exact hkOR hrR
              · exact hNotSOR ⟨r, hrR, hrMem, hEq⟩
            · have hkANDGate : ANDGate p root k := ⟨hkNotS, hPA.1, hPA.2.2⟩
              obtain ⟨r, hrR, hrMem⟩ := andGate_mem_andMember h0 h1 g k (by omega) hkANDGate
              by_cases hEq : k = r
              · subst hEq; exact hkAND hrR
              · exact hNotSAND ⟨r, hrR, hrMem, hEq⟩
            · have hkORGate : ORGate p root k := ⟨hkNotS, hPO.1, hPO.2.1⟩
              obtain ⟨r, hrR, hrMem⟩ := orGate_mem_orMember h0 h1 g k (by omega) hkORGate
              by_cases hEq : k = r
              · subst hEq; exact hkOR hrR
              · exact hNotSOR ⟨r, hrR, hrMem, hEq⟩
          rcases hStop k hkStop with hArgs | hEq
          · rw [p.trace_gate, p.trace_gate]
            congr 1
            funext a
            cases hWire : (p.lines k).wires a with
            | input i =>
              simpa using hArgs a i hWire
            | gate u =>
              have huLt := p.lt_of_lines_wires_eq_gate k a u hWire
              have huNotSOR : ¬ StrictOR u := by
                rintro ⟨r, hrR, huMem, hne⟩
                have hkMem := strictOR_only_from_same_root h0 h1 huMem hne hWire
                by_cases hEq : k = r
                · subst hEq; exact hkOR hrR
                · exact hNotSOR ⟨r, hrR, hkMem, hEq⟩
              have huNotSAND : ¬ StrictAND u := by
                rintro ⟨r', hrR', huMem', hne'⟩
                have hkMem' := strictAND_only_from_same_root h0 h1 huMem' hne' hWire
                by_cases hEq : k = r'
                · subst hEq; exact hkAND hrR'
                · exact hNotSAND ⟨r', hrR', hkMem', hEq⟩
              exact ih u.val (by omega) u le_rfl huNotSOR huNotSAND
          · exact hEq
  cases hRoot : root with
  | input i =>
    exfalso
    have hV := hRoot ▸ h0
    simp [cornerValue_input] at hV
  | gate k0 =>
    have hk0NotSOR : ¬ StrictOR k0 := by
      rintro ⟨r, hr, hMem, hne⟩
      have hLt := (orMember_le hMem).2 hne
      have hPre := needCorner_precedes_root ((orRoot_is_orGate hr).2.2)
      rw [hRoot] at hPre
      simp only [Wire.toNat_gate, Nat.add_le_add_iff_left] at hPre
      omega
    have hk0NotSAND : ¬ StrictAND k0 := by
      rintro ⟨r', hr', hMem', hne'⟩
      have hLt := (andMember_le hMem').2 hne'
      have hPre := needCorner_precedes_root ((andRoot_is_andGate hr').2.2)
      rw [hRoot] at hPre
      simp only [Wire.toNat_gate, Nat.add_le_add_iff_left] at hPre
      omega
    exact hMain k0.val k0 le_rfl hk0NotSOR hk0NotSAND
open scoped Classical in
/-- Monotone-forest declaration `stopInputs_perturbation_invariant`. -/
theorem stopInputs_perturbation_invariant {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (x y : BitString n)
    (hCut : ∀ i ∈ stopInputs p root, y i = x i)
    (hOR : ∀ r ∈ ORRoot p root,
      (∃ w ∈ orInputs p root r, x w = true ∧ y w = true) ∨
      (∀ i ∈ orInputs p root r, y i = x i))
    (hAND : ∀ r' ∈ ANDRoot p root,
      (∃ u ∈ andInputs p root r', x u = false ∧ y u = false) ∨
      (∀ i ∈ andInputs p root r', y i = x i)) :
    p.trace interpretation y root = p.trace interpretation x root :=
  stopReaders_perturbation_invariant h0 h1 x y
    (fun _ hk => Or.inl fun a i ha => hCut i (stopInput_mem_of_wire hk a ha)) hOR hAND
open scoped Classical in
/-- Monotone-forest declaration `cutInputs_perturbation_invariant`. -/
theorem cutInputs_perturbation_invariant {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (x y : BitString n)
    (hCut : ∀ i ∈ cutInputs p root, y i = x i)
    (hOR : ∀ r ∈ ORRoot p root,
      (∃ w ∈ orInputs p root r, x w = true ∧ y w = true) ∨
      (∀ i ∈ orInputs p root r, y i = x i))
    (hAND : ∀ r' ∈ ANDRoot p root,
      (∃ u ∈ andInputs p root r', x u = false ∧ y u = false) ∨
      (∀ i ∈ andInputs p root r', y i = x i)) :
    p.trace interpretation y root = p.trace interpretation x root :=
  stopInputs_perturbation_invariant h0 h1 x y
    (fun i hi => hCut i (stopInputs_subset_cutInputs p root hi)) hOR hAND
open scoped Classical in
/-- Monotone-forest declaration `structured_perturbation_invariant`. -/
theorem structured_perturbation_invariant {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (x y : BitString n)
    (hOut : ∀ i ∉ structuredInputs p root, y i = x i)
    (hOR : ∀ r ∈ ORRoot p root,
      (∃ w ∈ orInputs p root r, x w = true ∧ y w = true) ∨
      (∀ i ∈ orInputs p root r, y i = x i))
    (hAND : ∀ r' ∈ ANDRoot p root,
      (∃ u ∈ andInputs p root r', x u = false ∧ y u = false) ∨
      (∀ i ∈ andInputs p root r', y i = x i)) :
    p.trace interpretation y root = p.trace interpretation x root :=
  cutInputs_perturbation_invariant h0 h1 x y
    (fun i hiCut => hOut i (fun hiS => structuredInputs_not_cut hiS hiCut)) hOR hAND
open scoped Classical in
/-- Complete Case-2 monotone forest decomposition theorem for sparse two-corner circuits. -/
theorem clean_case2_structure {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    ∃ (T_OR T_AND : Finset (Fin c.size)) (S_in : Finset (Fin n)),
      T_OR.card + T_AND.card ≤ 10 * B + 1442 * slack c.program (c.outputs 0) ∧
      n ≤ S_in.card + 14 * B + 1671 * slack c.program (c.outputs 0) ∧
      (∀ r1 ∈ T_OR, ∀ r2 ∈ T_OR, r1 ≠ r2 →
        Disjoint (orInputs c.program (c.outputs 0) r1) (orInputs c.program (c.outputs 0) r2)) ∧
      (∀ r1 ∈ T_AND, ∀ r2 ∈ T_AND, r1 ≠ r2 →
        Disjoint (andInputs c.program (c.outputs 0) r1) (andInputs c.program (c.outputs 0) r2)) ∧
      (∀ i ∈ S_in, (∃ r ∈ T_OR, i ∈ orInputs c.program (c.outputs 0) r) ∧
        (∃ r' ∈ T_AND, i ∈ andInputs c.program (c.outputs 0) r')) ∧
      (∀ x y : BitString n,
        (∀ i ∉ S_in, y i = x i) →
        (∀ r ∈ T_OR,
          (∃ w ∈ orInputs c.program (c.outputs 0) r, x w = true ∧ y w = true) ∨
          (∀ i ∈ orInputs c.program (c.outputs 0) r, y i = x i)) →
        (∀ r' ∈ T_AND,
          (∃ u ∈ andInputs c.program (c.outputs 0) r', x u = false ∧ y u = false) ∨
          (∀ i ∈ andInputs c.program (c.outputs 0) r', y i = x i)) →
        c.eval interpretation y 0 = c.eval interpretation x 0) := by
  let p := c.program
  let root := c.outputs 0
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  refine ⟨ORRoot p root, ANDRoot p root, structuredInputs p root,
    card_orRoot_add_andRoot_le c hc hSparse hf0 hf1,
    card_structuredInputs_ge c hc hSparse hf0 hf1,
    fun _ _ _ _ hne => orInputs_disjoint h0 hne,
    fun _ _ _ _ hne => andInputs_disjoint h1 hne,
    fun i hi => ⟨structuredInputs_mem_orInputs hi, structuredInputs_mem_andInputs hi⟩,
    fun x y hOut hOR hAND => structured_perturbation_invariant h0 h1 x y hOut hOR hAND⟩

end Cslib.MCSP.MonotoneForest
