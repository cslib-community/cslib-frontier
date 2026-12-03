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

/-! ### Part 2: Segment leaf bounds and monotone OR/AND forests -/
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
private theorem exists_segTop_of_goodDual {p : Program signature n g} {root : Wire n g} (op : Op) :
    ∀ d : ℕ, ∀ k : Fin g, g - k.val ≤ d →
      k ∈ goodDual p root → (p.lines k).op = op → ¬ CutNode p root k →
      ∃ t ∈ (goodDual p root).filter (fun t =>
        (p.lines t).op = op ∧ ¬ CutNode p root t ∧ ¬ ∃ u, segEdge p root u t),
      SegAnc p root t k := by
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
private def segmentOp (b : Bool) : Op := bif b then .or else .and

private def branchOp (b : Bool) : Op := bif b then .and else .or

private noncomputable def segmentTops (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  bif b then segTopOR p root else segTopAND p root

private noncomputable def rejectedTops (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  bif b then PureH0Bad p root else PureH1Bad p root

private noncomputable def segmentStarts (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  segmentTops p root b \ rejectedTops p root b

private noncomputable def segmentHits (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  open scoped Classical in
  (segmentStarts p root b).filter fun t => AltNeed p root (segmentStarts p root b) b (.gate t)

private def cleanAt (p : Program signature n g) (root : Wire n g) (b : Bool) (k : Fin g) : Prop :=
  NeedCorner p root b (.gate k, b) ∧
  ¬ AltNeed p root (segmentStarts p root b) b (.gate k) ∧ ¬ CutNode p root k

private noncomputable def cleanChildren (p : Program signature n g) (root : Wire n g)
    (b : Bool) (k : Fin g) : Finset (Wire n g) :=
  (reqCorner p root b k).image Prod.fst

private noncomputable def branchingNodes (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  open scoped Classical in
  Finset.univ.filter fun k => cleanAt p root b k ∧ (p.lines k).op = branchOp b

private noncomputable def linearNodes (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  open scoped Classical in
  Finset.univ.filter fun k => cleanAt p root b k ∧ (p.lines k).op = segmentOp b

private noncomputable def droppedAt (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  Finset.univ \ altNeedInputs p root (segmentStarts p root b) b

private noncomputable def entryAt (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  open scoped Classical in
  Finset.univ.filter fun w =>
    AltNeed p root (segmentStarts p root b) b w ∧
      ∃ k : Fin g, ¬ CutNode p root k ∧ ¬ AltNeed p root (segmentStarts p root b) b (.gate k) ∧
        (w, b) ∈ reqCorner p root b k

private noncomputable def segmentLeaves (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  (droppedAt p root b).image Wire.input ∪
    (cornerCutNodes p root b).image Wire.gate ∪ entryAt p root b

private theorem segmentTop_shape {p : Program signature n g} {root : Wire n g} {b : Bool}
    {k : Fin g} (hk : k ∈ segmentTops p root b) :
    k ∈ goodDual p root ∧ (p.lines k).op = segmentOp b ∧ ¬ CutNode p root k := by
  cases b
  · have h := segTopAND_goodDual hk
    exact ⟨h.1, h.2.1.1, h.2.2.1⟩
  · have h := segTopOR_goodDual hk
    exact ⟨h.1, h.2.1.1, h.2.2.1⟩

private theorem segmentTop_mem_either {p : Program signature n g} {root : Wire n g} {b : Bool}
    {k : Fin g} (hk : k ∈ segmentTops p root b) : k ∈ segTopOR p root ∨ k ∈ segTopAND p root := by
  cases b
  · exact Or.inr hk
  · exact Or.inl hk

private theorem cleanAt_ops {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ badGates p root) (b : Bool) :
    (p.lines k).op = branchOp b ∨ (p.lines k).op = segmentOp b := by
  cases b
  · exact (not_bad_structure p root hk).1.symm
  · exact (not_bad_structure p root hk).1

private theorem selectedPins_card_le_one_of_op (op : Op) (v : Fin (signature.Arity op) → Bool)
    (h : (op = .and ∧ interpretation op v = false) ∨ (op = .or ∧ interpretation op v = true)) :
    (selectedPins op v).card ≤ 1 := by
  refine op_selectedPins_card_le_one op v ?_
  rcases h with ⟨rfl, hf⟩ | ⟨rfl, ht⟩
  · simp [hf]
  · simp [ht]
open scoped Classical in
private def PureStep (p : Program signature n g) (root : Wire n g) (b : Bool)
    (u v : Wire n g) : Prop :=
  let S := segmentStarts p root b
  ∃ k : Fin g, u = .gate k ∧ AltNeed p root S b (.gate k) ∧
    ¬ NeedCorner p root b (.gate k, cornerValue p b (.gate k)) ∧
    cornerValue p b (.gate k) = b ∧ (p.lines k).op = segmentOp b ∧ k ∉ S ∧
    ∃ a ∈ selectedPins (p.lines k).op (fun s => cornerValue p b ((p.lines k).wires s)),
      (p.lines k).wires a = v

private theorem pureStep_det {p : Program signature n g} {root u v₁ v₂ : Wire n g} {b : Bool}
    (h₁ : PureStep p root b u v₁) (h₂ : PureStep p root b u v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨k₁, hEq₁, _, _, hVal, hOp, _, a₁, ha₁, rfl⟩
  rcases h₂ with ⟨k₂, hEq₂, _, _, _, _, _, a₂, ha₂, rfl⟩
  have hk : k₁ = k₂ := by cases hEq₁.symm.trans hEq₂; rfl
  subst hk
  let values := fun s => cornerValue p b ((p.lines k₁).wires s)
  have hEval : interpretation (p.lines k₁).op values = b := by
    simpa [values, cornerValue_gate] using hVal
  have hCard : (selectedPins (p.lines k₁).op values).card ≤ 1 := by
    apply selectedPins_card_le_one_of_op
    cases b
    · exact Or.inl ⟨hOp, hEval⟩
    · exact Or.inr ⟨hOp, hEval⟩
  rw [Finset.card_le_one.mp hCard a₁ ha₁ a₂ ha₂]

private theorem segment_side_value {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : k ∈ segmentStarts p root b) : cornerValue p b (sideChild p k) = b := by
  cases b
  · have hg := segTopAND_goodDual (Finset.mem_sdiff.mp hk).1
    exact ((goodDual_sideChild_val h0 h1 hg.1).2 hg.2.1).1
  · have hg := segTopOR_goodDual (Finset.mem_sdiff.mp hk).1
    exact ((goodDual_sideChild_val h0 h1 hg.1).1 hg.2.1).2

private theorem alt_gate_op_of_not_needed {p : Program signature n g} {root : Wire n g}
    {b : Bool} (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : AltNeed p root (segmentStarts p root b) b (.gate k))
    (hNot : ¬ NeedCorner p root b (.gate k, cornerValue p b (.gate k))) :
    (p.lines k).op = segmentOp b := by
  cases b
  · have hCut : k ∉ CutGate p root := fun h => h0_disjoint_cutGate h0 hk hNot (ReachesCut.hit h)
    rcases four_way_of_not_badFlip h0 h1 (not_badFlip_of_not_cutGate hCut) with hDA | hDO | hPA
      | hPO
    · exact (hNot ((needCorner_eq_cornerValue h0 hDA.2.1).symm ▸ hDA.2.1)).elim
    · exact (hNot ((needCorner_eq_cornerValue h0 hDO.2.1).symm ▸ hDO.2.1)).elim
    · exact hPA.1
    · exact (hNot ((needCorner_eq_cornerValue h0 hPO.2.1).symm ▸ hPO.2.1)).elim
  · have hCut : k ∉ CutGate p root := fun h => h1_disjoint_cutGate h1 hk hNot (ReachesCut.hit h)
    rcases four_way_of_not_badFlip h0 h1 (not_badFlip_of_not_cutGate hCut) with hDA | hDO | hPA
      | hPO
    · exact (hNot ((needCorner_eq_cornerValue h1 hDA.2.2).symm ▸ hDA.2.2)).elim
    · exact (hNot ((needCorner_eq_cornerValue h1 hDO.2.2).symm ▸ hDO.2.2)).elim
    · exact (hNot ((needCorner_eq_cornerValue h1 hPA.2.2).symm ▸ hPA.2.2)).elim
    · exact hPO.1

private theorem selected_pin_mismatch (op : Op) (v : Fin (signature.Arity op) → Bool)
    (a : Fin (signature.Arity op)) (ha : a ∈ selectedPins op v)
    (h : v a ≠ interpretation op v) : op = .not := by
  cases hv : v a <;> cases he : interpretation op v
  · exact (h (hv.trans he.symm)).elim
  · exact selectedPins_true_child_false op v a ha he hv
  · exact selectedPins_false_child_true op v a ha he hv
  · exact (h (hv.trans he.symm)).elim

private theorem selected_wire_mismatch {p : Program signature n g} {b : Bool}
    {k : Fin g} {a : Fin (signature.Arity (p.lines k).op)}
    (ha : a ∈ selectedPins (p.lines k).op (fun s => cornerValue p b ((p.lines k).wires s)))
    (h : cornerValue p b ((p.lines k).wires a) ≠ cornerValue p b (.gate k)) :
    (p.lines k).op = .not :=
  selected_pin_mismatch _ _ _ ha (by simpa only [← cornerValue_gate] using h)

private theorem segmentOp_ne_not (b : Bool) : segmentOp b ≠ .not := by
  cases b <;> decide

open scoped Classical in
private theorem altNeed_pureReach {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hb : cornerValue p b root = true)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {u : Wire n g} (hu : AltNeed p root (segmentStarts p root b) b u) :
    ¬ NeedCorner p root b (u, cornerValue p b u) →
      ∃ r ∈ segmentHits p root b,
        Relation.ReflTransGen (PureStep p root b) (sideChild p r) u ∧ cornerValue p b u = b := by
  induction hu with
  | output =>
    intro hNot
    exact (hNot (hb.symm ▸ NeedCorner.output)).elim
  | @branchS r hr hrS =>
    intro _
    exact ⟨r, Finset.mem_filter.mpr ⟨hrS, hr⟩, Relation.ReflTransGen.refl,
      segment_side_value h0 h1 hrS⟩
  | @branchRest k hk hkS a ha ih =>
    intro hNot
    have hkNot : ¬ NeedCorner p root b (.gate k, cornerValue p b (.gate k)) :=
      fun h => hNot (needCorner_child_of_reqCorner (corner_arg_mem_reqCorner h ha))
    obtain ⟨r, hr, hReach, hVal⟩ := ih hkNot
    have hOp := alt_gate_op_of_not_needed h0 h1 hk hkNot
    have hw : cornerValue p b ((p.lines k).wires a) = b := by
      by_contra hNe
      have hDiff : cornerValue p b ((p.lines k).wires a) ≠ cornerValue p b (.gate k) :=
        fun he => hNe (he.trans hVal)
      exact segmentOp_ne_not b (hOp.symm.trans (selected_wire_mismatch ha hDiff))
    have hStep : PureStep p root b (.gate k) ((p.lines k).wires a) :=
      ⟨k, rfl, hk, hkNot, hVal, hOp, hkS, a, ha, rfl⟩
    exact ⟨r, hr, hReach.tail hStep, hw⟩

private theorem card_le_of_dependent_injection {α β : Type*} (source : Finset α)
    (target : Finset β) (toTarget : ∀ a ∈ source, β)
    (hMem : ∀ a ha, toTarget a ha ∈ target)
    (hInj : ∀ a ha b hb, toTarget a ha = toTarget b hb → a = b) :
    source.card ≤ target.card := by
  classical
  by_cases h : source.Nonempty
  · obtain ⟨a₀, ha₀⟩ := h
    let f (a : α) := if ha : a ∈ source then toTarget a ha else toTarget a₀ ha₀
    have hf {a} (ha : a ∈ source) : f a = toTarget a ha := by
      simp only [f]
      split_ifs
      rfl
    refine Finset.card_le_card_of_injOn f (fun a ha => ?_) (fun a ha b hb he => ?_)
    · rw [hf ha]
      exact hMem a ha
    · exact hInj a ha b hb (by rwa [hf ha, hf hb] at he)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private noncomputable def badNotWires (p : Program signature n g) (root : Wire n g) :
    Finset (Wire n g) :=
  (badNot p root).biUnion fun k => Finset.univ.image (p.lines k).wires

private theorem card_badNotWires_le (p : Program signature n g) (root : Wire n g) :
    (badNotWires p root).card ≤ (badNot p root).card := by
  calc
    _ ≤ ∑ k ∈ badNot p root, (Finset.univ.image (p.lines k).wires).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ badNot p root, 1 := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hOp : (p.lines k).op = .not := (Finset.mem_filter.mp hk).2
      refine Finset.card_image_le.trans ?_
      simp [hOp]
    _ = _ := by simp

private theorem reqCorner_subset_req_at {p : Program signature n g} {root : Wire n g}
    {b : Bool} {k : Fin g} : reqCorner p root b k ⊆ req p root k := by
  cases b
  · exact reqCorner_subset_req_left
  · exact reqCorner_subset_req_right

private theorem entry_routes_to_hit_or_badNot {p : Program signature n g} {root : Wire n g}
    {b : Bool} (hb : cornerValue p b root = true)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {w : Wire n g} (hw : w ∈ entryAt p root b) :
    (∃ r ∈ segmentHits p root b, Relation.ReflTransGen (PureStep p root b) (sideChild p r) w) ∨
      w ∈ badNotWires p root := by
  classical
  obtain ⟨hwAlt, k, hkNotC, hkNotAlt, hkReq⟩ := (Finset.mem_filter.mp hw).2
  have hwVal := (needCorner_eq_cornerValue hb (needCorner_child_of_reqCorner hkReq)).symm
  cases hwAlt with
  | output =>
    have hbTrue : b = true := hwVal.symm.trans hb
    subst b
    exact (root_notMem_allArgs p root
      (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, reqCorner_subset_req_at hkReq⟩)).elim
  | @branchS r hr hrS =>
    exact Or.inl ⟨r, Finset.mem_filter.mpr ⟨hrS, hr⟩, Relation.ReflTransGen.refl⟩
  | @branchRest j hj hjS a ha =>
    by_cases hNj : NeedCorner p root b (.gate j, cornerValue p b (.gate j))
    · by_cases hVal : cornerValue p b (.gate j) = b
      · have hjReq : ((p.lines j).wires a, b) ∈ reqCorner p root b j := by
          simpa [hVal, hwVal] using corner_arg_mem_reqCorner hNj ha
        have hEq := req_unique_parent (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hkNotC))
          (reqCorner_subset_req_at hkReq) (reqCorner_subset_req_at hjReq)
        exact (hkNotAlt (hEq ▸ hj)).elim
      · have hOp := selected_wire_mismatch ha (by simpa only [hwVal] using Ne.symm hVal)
        have hjBad : j ∈ badGates p root := by
          by_contra hnb
          rcases (not_bad_structure p root hnb).1 with h | h <;> (rw [hOp] at h; cases h)
        exact Or.inr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hjBad, hOp⟩,
          Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
    · obtain ⟨r, hr, hReach, hVal⟩ := altNeed_pureReach hb h0 h1 hj hNj
      have hOp := alt_gate_op_of_not_needed h0 h1 hj hNj
      have hStep : PureStep p root b (.gate j) ((p.lines j).wires a) :=
        ⟨j, rfl, hj, hNj, hVal, hOp, hjS, a, ha, rfl⟩
      exact Or.inl ⟨r, hr, hReach.tail hStep⟩

private theorem entry_terminal {p : Program signature n g} {root w : Wire n g} {b : Bool}
    (hb : cornerValue p b root = true) (hw : w ∈ entryAt p root b)
    {v : Wire n g} (hStep : PureStep p root b w v) : False := by
  classical
  obtain ⟨_, _, _, _, hReq⟩ := (Finset.mem_filter.mp hw).2
  have hN := needCorner_child_of_reqCorner hReq
  have hNeeded : NeedCorner p root b (w, cornerValue p b w) :=
    (needCorner_eq_cornerValue hb hN) ▸ hN
  obtain ⟨j, rfl, _, hNot, _, _, _, _, _, _⟩ := hStep
  exact hNot hNeeded

private theorem card_altEntry_le_hits {p : Program signature n g} {root : Wire n g} (b : Bool)
    (hb : cornerValue p b root = true)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (entryAt p root b).card ≤ (segmentHits p root b).card + (badNot p root).card := by
  classical
  let entries := entryAt p root b
  let hits := segmentHits p root b
  let fromPure := entries.filter fun w =>
    ∃ r ∈ hits, Relation.ReflTransGen (PureStep p root b) (sideChild p r) w
  have hSub : entries ⊆ fromPure ∪ badNotWires p root := by
    intro w hw
    rcases entry_routes_to_hit_or_badNot hb h0 h1 hw with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h⟩)
    · exact Finset.mem_union_right _ h
  have hEx : ∀ w ∈ fromPure,
      ∃ r ∈ hits, Relation.ReflTransGen (PureStep p root b) (sideChild p r) w :=
    fun _ hw => (Finset.mem_filter.mp hw).2
  choose rOf hrProp using hEx
  have hCount : fromPure.card ≤ hits.card := by
    refine card_le_of_dependent_injection fromPure hits rOf (fun w hw => (hrProp w hw).1) ?_
    intro w₁ hw₁ w₂ hw₂ hEq
    have h₁ := (hrProp w₁ hw₁).2
    have h₂ := (hrProp w₂ hw₂).2
    rw [← hEq] at h₂
    rcases det_refTrans_total (PureStep p root b) pureStep_det h₁ h₂ with h₁₂ | h₂₁
    · rcases Relation.ReflTransGen.cases_head h₁₂ with rfl | ⟨_, hStep, _⟩
      · rfl
      · exact (entry_terminal hb (Finset.mem_filter.mp hw₁).1 hStep).elim
    · rcases Relation.ReflTransGen.cases_head h₂₁ with h | ⟨_, hStep, _⟩
      · exact h.symm
      · exact (entry_terminal hb (Finset.mem_filter.mp hw₂).1 hStep).elim
  exact ((Finset.card_le_card hSub).trans (Finset.card_union_le ..)).trans
    (add_le_add hCount (card_badNotWires_le p root))

private theorem gate_req_wires {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hb : cornerValue p b root = true) {k : Fin g}
    (hOp : (p.lines k).op = branchOp b) (hNeed : NeedCorner p root b (.gate k, b))
    (a : Fin (signature.Arity (p.lines k).op)) :
    ((p.lines k).wires a, b) ∈ reqCorner p root b k := by
  have hVal := (needCorner_eq_cornerValue hb hNeed).symm
  have hg : NeedCorner p root b (.gate k, cornerValue p b (.gate k)) := by
    simpa only [hVal] using hNeed
  have hEval : interpretation (p.lines k).op
      (fun s => cornerValue p b ((p.lines k).wires s)) = b := by
    simpa only [cornerValue_gate] using hVal
  have hMem {op : Op} {v : Fin (signature.Arity op) → Bool} (hop : op = branchOp b)
      (hv : interpretation op v = b) (s : Fin (signature.Arity op)) :
      s ∈ selectedPins op v ∧ v s = b := by
    cases b <;> (first | change op = .or at hop | change op = .and at hop) <;> subst op <;>
      fin_cases s <;> cases hv0 : v 0 <;> cases hv1 : v 1 <;> simp_all [selectedPins,
        interpretation]
  obtain ⟨haPin, haVal⟩ := hMem hOp hEval a
  simp only [reqCorner, hg, ite_true, cornerArguments]
  exact Finset.mem_image.mpr ⟨a, haPin, Prod.ext rfl haVal⟩

private theorem dual_gate_of_segment_op {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hFlip : k ∉ badFlip p root) (hNeed : NeedCorner p root b (.gate k, b))
    (hWrongOp : (p.lines k).op ≠ branchOp b) :
    (IsDualAND p root k ∨ IsDualOR p root k) ∧ (p.lines k).op = segmentOp b := by
  cases b
  · rcases four_way_of_not_badFlip h0 h1 hFlip with hDA | hDO | hPA | hPO
    · exact ⟨Or.inl hDA, hDA.1⟩
    · exact (hWrongOp hDO.1).elim
    · exact (hPA.2.1 hNeed).elim
    · exact (hWrongOp hPO.1).elim
  · rcases four_way_of_not_badFlip h0 h1 hFlip with hDA | hDO | hPA | hPO
    · exact (hWrongOp hDA.1).elim
    · exact ⟨Or.inr hDO, hDO.1⟩
    · exact (hWrongOp hPA.1).elim
    · exact (hPO.2.2 hNeed).elim

private theorem reqCorner_wire {p : Program signature n g} {root : Wire n g} {b : Bool}
    {k : Fin g} {key : Wire n g × Bool}
    (h : NeedCorner p root b (.gate k, cornerValue p b (.gate k)))
    (hReq : key ∈ reqCorner p root b k) :
    ∃ a : Fin (signature.Arity (p.lines k).op), (p.lines k).wires a = key.1 := by
  simp only [reqCorner, h, ite_true, cornerArguments] at hReq
  obtain ⟨a, _, he⟩ := Finset.mem_image.mp hReq
  exact ⟨a, congrArg Prod.fst he⟩

private theorem card_reqCorner_le_one {p : Program signature n g} {root : Wire n g} {b : Bool}
    {k : Fin g} (h : NeedCorner p root b (.gate k, cornerValue p b (.gate k)))
    (hVal : cornerValue p b (.gate k) = b) (hOp : (p.lines k).op = segmentOp b) :
    (reqCorner p root b k).card ≤ 1 := by
  simp only [reqCorner, h, ite_true, cornerArguments]
  have hEval : interpretation (p.lines k).op
      (fun s => cornerValue p b ((p.lines k).wires s)) = b := by
    simpa only [cornerValue_gate] using hVal
  apply Finset.card_image_le.trans (selectedPins_card_le_one_of_op _ _ ?_)
  cases b
  · exact Or.inl ⟨hOp, hEval⟩
  · exact Or.inr ⟨hOp, hEval⟩

private theorem dualChild_req_at {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : k ∈ goodDual p root) : (dualChild p k, b) ∈ reqCorner p root b k := by
  cases b
  · exact (segEdge_req_dualChild h0 h1 hk).1
  · exact (segEdge_req_dualChild h0 h1 hk).2

private theorem op_not_segment_and_branch (b : Bool) : segmentOp b ≠ branchOp b := by
  cases b <;> decide

private theorem cleanAt_props {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : cleanAt p root b k) :
    (k ∉ badGates p root ∧ k ∉ badFlip p root ∧ ¬ HasRepeat p root k) ∧
      ((p.lines k).op = branchOp b → (cleanChildren p root b k).card = 2) ∧
      ((p.lines k).op = segmentOp b → k ∈ goodDual p root ∧
        (cleanChildren p root b k).card = 1 ∧ dualChild p k ∈ cleanChildren p root b k) := by
  classical
  have hkNotC := not_cutGate_of_not_cutNode hk.2.2
  have hbf := not_badFlip_of_not_cutGate hkNotC
  have hnb := (not_s0_s1_of_not_badFlip hbf).1
  have hb : cornerValue p b root = true := by cases b <;> assumption
  have hVal := (needCorner_eq_cornerValue hb hk.1).symm
  have hg : NeedCorner p root b (.gate k, cornerValue p b (.gate k)) := by
    simpa only [hVal] using hk.1
  refine ⟨⟨hnb, hbf, cutGate_not_hasRepeat hkNotC⟩, ?_, ?_⟩
  · intro hOp
    have hSet : cleanChildren p root b k = Finset.univ.image (p.lines k).wires := by
      ext w
      constructor
      · intro hw
        obtain ⟨⟨z, v⟩, hr, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨a, ha⟩ := reqCorner_wire hg hr
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
      · intro hw
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_image.mpr ⟨_, gate_req_wires hb hOp hk.1 a, rfl⟩
    have hInj : Function.Injective (p.lines k).wires := by
      intro a₁ a₂ he
      by_contra hNe
      exact (not_bad_structure p root hnb).2.2.2 a₁ a₂ hNe he
    rw [hSet, Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin, hOp]
    cases b <;> rfl
  · intro hOp
    have hNe : (p.lines k).op ≠ branchOp b :=
      fun he => op_not_segment_and_branch b (hOp.symm.trans he)
    have hDual := (dual_gate_of_segment_op h0 h1 hbf hk.1 hNe).1
    have hGood := goodDual_iff.mpr ⟨hDual, cutGate_not_otherBad hkNotC⟩
    have hReq := dualChild_req_at (b := b) h0 h1 hGood
    have hMem : dualChild p k ∈ cleanChildren p root b k :=
      Finset.mem_image.mpr ⟨(dualChild p k, b), hReq, rfl⟩
    have hBound : (cleanChildren p root b k).card ≤ 1 :=
      Finset.card_image_le.trans (card_reqCorner_le_one hg hVal hOp)
    exact ⟨hGood, Nat.le_antisymm hBound (Finset.card_pos.mpr ⟨_, hMem⟩), hMem⟩

private theorem cleanAt_req_value {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hb : cornerValue p b root = true) {k : Fin g} (hk : cleanAt p root b k)
    {key : Wire n g × Bool} (hKey : key ∈ reqCorner p root b k) : key.2 = b := by
  have hnb := (not_s0_s1_of_not_badFlip
    (not_badFlip_of_not_cutGate (not_cutGate_of_not_cutNode hk.2.2))).1
  have hVal := (needCorner_eq_cornerValue hb hk.1).symm
  have hg : NeedCorner p root b (.gate k, cornerValue p b (.gate k)) := by
    simpa only [hVal] using hk.1
  simp only [reqCorner, hg, ite_true, cornerArguments] at hKey
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hKey
  by_contra hNe
  have hOp := selected_wire_mismatch ha (fun he => hNe (he.trans hVal))
  rcases (not_bad_structure p root hnb).1 with h | h <;> (rw [hOp] at h; cases h)

private theorem altNeed_avoids_segment_chain {p : Program signature n g} {root : Wire n g} {b :
  Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {w : Wire n g} (hw : AltNeed p root (segmentStarts p root b) b w) :
    ¬ BelowDualChain p root (segmentStarts p root b) w := by
  cases b
  · exact altNeed0_avoids_belowDualChain h0 h1 hw
  · exact altNeed1_avoids_belowDualChain h0 h1 hw

private theorem cleanChild_req_at {p : Program signature n g} {root : Wire n g}
    {b : Bool} (hb : cornerValue p b root = true)
    {k : Fin g} {w : Wire n g} (hk : cleanAt p root b k)
    (hw : w ∈ cleanChildren p root b k) : (w, b) ∈ reqCorner p root b k := by
  obtain ⟨⟨w₀, v⟩, hReq, hEq⟩ := Finset.mem_image.mp hw
  have hv : v = b := cleanAt_req_value hb hk hReq
  dsimp only at hEq
  subst hEq; subst hv
  exact hReq

private theorem requested_segment_wire {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hb : cornerValue p b root = true) {k : Fin g} {w : Wire n g}
    (hkCut : ¬ CutNode p root k) (hReq : (w, b) ∈ reqCorner p root b k)
    (hAltSource : AltNeed p root (segmentStarts p root b) b w →
      ¬ AltNeed p root (segmentStarts p root b) b (.gate k)) :
    w ∈ segmentLeaves p root b ∨ ∃ j : Fin g, w = .gate j ∧ cleanAt p root b j := by
  classical
  by_cases hAlt : AltNeed p root (segmentStarts p root b) b w
  · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hAlt, k, hkCut, hAltSource hAlt, hReq⟩))
  · have hNeed := needCorner_child_of_reqCorner hReq
    cases w with
    | input i =>
      apply Or.inl
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hi => hAlt (Finset.mem_filter.mp hi).2⟩,
          rfl⟩
    | gate j =>
      by_cases hj : CutNode p root j
      · apply Or.inl
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hj, (needCorner_eq_cornerValue hb hNeed).symm⟩, rfl⟩
      · exact Or.inr ⟨j, rfl, hNeed, hAlt, hj⟩

private theorem segment_wire_mem_union {p : Program signature n g} {root : Wire n g} {b : Bool}
    {w : Wire n g} (hw : w ∈ segmentLeaves p root b ∨ ∃ j : Fin g, w = .gate j ∧ cleanAt p root
      b j) :
    w ∈ (branchingNodes p root b ∪ linearNodes p root b).image Wire.gate ∪ segmentLeaves p root
      b := by
  classical
  rcases hw with hw | ⟨j, rfl, hj⟩
  · exact Finset.mem_union_right _ hw
  · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, ?_, rfl⟩)
    have hnb := (not_s0_s1_of_not_badFlip
      (not_badFlip_of_not_cutGate (not_cutGate_of_not_cutNode hj.2.2))).1
    rcases cleanAt_ops hnb b with ha | ho
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, ha⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, ho⟩)

private theorem clean_of_mem_source_nodes {p : Program signature n g} {root : Wire n g}
    {b : Bool} {k : Fin g} (hk : k ∈ branchingNodes p root b ∪ linearNodes p root b) :
    cleanAt p root b k := by
  classical
  rcases Finset.mem_union.mp hk with hA | hO
  · exact (Finset.mem_filter.mp hA).2.1
  · exact (Finset.mem_filter.mp hO).2.1

private theorem segmentHit_shape {p : Program signature n g} {root : Wire n g} {b : Bool}
    {t : Fin g} (ht : t ∈ segmentHits p root b) :
    t ∈ goodDual p root ∧ ¬ CutNode p root t ∧
      AltNeed p root (segmentStarts p root b) b (.gate t) := by
  classical
  have h := Finset.mem_filter.mp ht
  have htG := segmentTop_shape (Finset.mem_sdiff.mp h.1).1
  exact ⟨htG.1, htG.2.2, h.2⟩

private theorem card_segment_graph {p : Program signature n g} {root : Wire n g}
    (b : Bool) (hb : cornerValue p b root = true)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (branchingNodes p root b).card + (segmentHits p root b).card ≤
      (segmentLeaves p root b).card := by
  classical
  let A := branchingNodes p root b
  let O := linearNodes p root b
  let hits := segmentHits p root b
  let leaves := segmentLeaves p root b
  let edges := (A ∪ O).sigma (cleanChildren p root b)
  let hitWires := hits.image (dualChild p)
  let target := (A ∪ O).image Wire.gate ∪ leaves
  have hAO : Disjoint A O := by
    refine Finset.disjoint_left.mpr fun k ha ho => ?_
    have hEq := (Finset.mem_filter.mp ha).2.2.symm.trans (Finset.mem_filter.mp ho).2.2
    cases b <;> cases hEq
  have hEdgesCard : edges.card = 2 * A.card + O.card := by
    change ((A ∪ O).sigma (cleanChildren p root b)).card = _
    rw [Finset.card_sigma, Finset.sum_union hAO]
    have hA : ∑ k ∈ A, (cleanChildren p root b k).card = 2 * A.card := by
      calc
        _ = ∑ _k ∈ A, 2 := Finset.sum_congr rfl fun k hk =>
          (cleanAt_props h0 h1 (Finset.mem_filter.mp hk).2.1).2.1
            (Finset.mem_filter.mp hk).2.2
        _ = _ := by simp [Nat.mul_comm]
    have hO : ∑ k ∈ O, (cleanChildren p root b k).card = O.card := by
      calc
        _ = ∑ _k ∈ O, 1 := Finset.sum_congr rfl fun k hk =>
          ((cleanAt_props h0 h1 (Finset.mem_filter.mp hk).2.1).2.2
            (Finset.mem_filter.mp hk).2.2).2.1
        _ = _ := by simp
    rw [hA, hO]
  have hUnique {k j : Fin g} {w : Wire n g} (hk : ¬ CutNode p root k)
      (hkReq : (w, b) ∈ reqCorner p root b k) (hjReq : (w, b) ∈ reqCorner p root b j) : k = j :=
    req_unique_parent (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hk))
      (reqCorner_subset_req_at hkReq) (reqCorner_subset_req_at hjReq)
  have hEdgeInj : Set.InjOn (fun e => e.2) (edges : Set (Σ _ : Fin g, Wire n g)) := by
    rintro ⟨k, w⟩ hx ⟨j, u⟩ hy he
    obtain ⟨hk, hw⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hj, hu⟩ := Finset.mem_sigma.mp hy
    change w = u at he
    subst u
    have hc := clean_of_mem_source_nodes hk
    have hjc := clean_of_mem_source_nodes hj
    have hEq := hUnique hc.2.2 (cleanChild_req_at hb hc hw) (cleanChild_req_at hb hjc hu)
    change k = j at hEq
    subst j
    rfl
  have hHitCard : hitWires.card = hits.card := by
    refine Finset.card_image_of_injOn fun k hk j hj he => ?_
    have hK := segmentHit_shape hk
    have hJ := segmentHit_shape hj
    exact hUnique hK.2.1 (dualChild_req_at h0 h1 hK.1) (he.symm ▸ dualChild_req_at h0 h1 hJ.1)
  have hDisjoint : Disjoint (edges.image fun e => e.2) hitWires := by
    refine Finset.disjoint_left.mpr fun w hE hH => ?_
    obtain ⟨⟨k, v⟩, he, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hk, hv⟩ := Finset.mem_sigma.mp he
    obtain ⟨t, ht, hEq⟩ := Finset.mem_image.mp hH
    have hc := clean_of_mem_source_nodes hk
    have hT := segmentHit_shape ht
    have hkt := hUnique hc.2.2 (cleanChild_req_at hb hc hv) (hEq ▸ dualChild_req_at h0 h1 hT.1)
    subst t
    exact hc.2.1 hT.2.2
  have hCover : edges.image (fun e => e.2) ∪ hitWires ⊆ target := by
    intro w hw
    rcases Finset.mem_union.mp hw with he | hh
    · obtain ⟨⟨k, v⟩, heMem, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hk, hv⟩ := Finset.mem_sigma.mp heMem
      have hc := clean_of_mem_source_nodes hk
      exact segment_wire_mem_union
        (requested_segment_wire hb hc.2.2 (cleanChild_req_at hb hc hv) (fun _ => hc.2.1))
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hh
      have hT := segmentHit_shape ht
      have htStart := (Finset.mem_filter.mp ht).1
      exact segment_wire_mem_union
        (requested_segment_wire hb hT.2.1 (dualChild_req_at h0 h1 hT.1) fun hAlt =>
          (altNeed_avoids_segment_chain h0 h1 hAlt (BelowDualChain.direct htStart)).elim)
  have hSum := Finset.card_le_card hCover
  rw [Finset.card_union_of_disjoint hDisjoint, Finset.card_image_of_injOn hEdgeInj,
    hEdgesCard, hHitCard] at hSum
  have hTarget : target.card ≤ A.card + O.card + leaves.card :=
    (Finset.card_union_le ..).trans
      (add_le_add (Finset.card_image_le.trans (Finset.card_union_le ..)) le_rfl)
  change A.card + hits.card ≤ leaves.card
  omega

open scoped Classical in
private theorem exists_segment_bottom {p : Program signature n g} {root : Wire n g}
    (b : Bool) (hb : cornerValue p b root = true)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    let S1 := segmentStarts p root b
    let A1 := branchingNodes p root b
    let leaves := segmentLeaves p root b
    ∀ t ∈ S1, ∃ k : Fin g,
      SegAnc p root t k ∧ k ∈ goodDual p root ∧ ¬ CutNode p root k ∧
        (p.lines k).op = segmentOp b ∧ dualChild p k ∈ A1.image Wire.gate ∪ leaves := by
  classical
  intro S1 A1 leaves
  have hSegOpOR : ∀ {u v : Fin g}, (p.lines u).op = segmentOp b →
      SegAnc p root u v → (p.lines v).op = segmentOp b := by
    intro u v hu hA
    induction hA with
    | refl => exact hu
    | @tail a b _ hab ih => exact (ih.symm.trans hab.2.2.2.2.1).symm
  intro t htS1
  have hExBot : ∃ k : Fin g,
      SegAnc p root t k ∧ k ∈ goodDual p root ∧ ¬ CutNode p root k ∧ (p.lines k).op = segmentOp b ∧
        dualChild p k ∈ A1.image Wire.gate ∪ leaves := by
    have htG := segmentTop_shape (Finset.mem_sdiff.mp htS1).1
    let segSet := Finset.univ.filter fun k : Fin g =>
      SegAnc p root t k ∧ (k = t ∨ cleanAt p root b k)
    have htSeg : t ∈ segSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl, Or.inl rfl⟩
    obtain ⟨k, hkSeg, hkMin⟩ := Finset.exists_min_image segSet Fin.val ⟨t, htSeg⟩
    obtain ⟨hkAnc, hkState⟩ := (Finset.mem_filter.mp hkSeg).2
    have hkOp : (p.lines k).op = segmentOp b := hSegOpOR htG.2.1 hkAnc
    have hkG : k ∈ goodDual p root := by
      rcases hkState with rfl | hkClean
      · exact htG.1
      · exact ((cleanAt_props h0 h1 hkClean).2.2 hkOp).1
    have hkNotC : ¬ CutNode p root k := by
      rcases hkState with rfl | hkClean
      · exact htG.2.2
      · exact hkClean.2.2
    have hwReq : (dualChild p k, b) ∈ reqCorner p root b k :=
      dualChild_req_at (b := b) h0 h1 hkG
    have hNotCleanIfAlt (hAlt : AltNeed p root S1 b (dualChild p k)) : cleanAt p root b k := by
      rcases hkState with rfl | hkClean
      · exfalso
        exact altNeed_avoids_segment_chain h0 h1 hAlt (BelowDualChain.direct htS1)
      · exact hkClean
    refine ⟨k, hkAnc, hkG, hkNotC, hkOp, ?_⟩
    rcases requested_segment_wire hb hkNotC hwReq
        (fun hAlt => (hNotCleanIfAlt hAlt).2.1) with hw | ⟨j, hChild, hjClean⟩
    · exact Finset.mem_union_right _ hw
    · rw [hChild]
      have hjProps := cleanAt_props h0 h1 hjClean
      rcases cleanAt_ops hjProps.1.1 b with hjBranch | hjSeg
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjClean, hjBranch⟩, rfl⟩)
      · exfalso
        have hjG := (hjProps.2.2 hjSeg).1
        have hkSegEdge : segEdge p root k j :=
          ⟨hkG, hjG, hkNotC, hjClean.2.2, hkOp.trans hjSeg.symm, hChild⟩
        have hjMem : j ∈ segSet := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Relation.ReflTransGen.tail hkAnc hkSegEdge, Or.inr hjClean⟩
        have hLe := hkMin j hjMem
        have hkNb := (not_s0_s1_of_not_badFlip
          (not_badFlip_of_not_otherBad (goodDual_iff.mp hkG).2)).1
        have hPre := dualChild_precedes (p := p) (k := k) (not_bad_structure p root hkNb).1
        rw [hChild] at hPre
        simp only [Wire.toNat_gate, Nat.add_lt_add_iff_left] at hPre
        omega
  exact hExBot

private theorem card_segment_starts {p : Program signature n g} {root : Wire n g}
    (b : Bool) (hb : cornerValue p b root = true)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (segmentStarts p root b).card ≤
      ((branchingNodes p root b).image Wire.gate ∪ segmentLeaves p root b).card := by
  classical
  let S1 := segmentStarts p root b
  let A1 := branchingNodes p root b
  let leaves := segmentLeaves p root b
  have hExBot := exists_segment_bottom b hb h0 h1 (p := p) (root := root)
  choose botOf hBotProp using fun t (ht : t ∈ S1) => hExBot t ht
  have hS1Le : S1.card ≤ (A1.image Wire.gate ∪ leaves).card := by
    by_cases hEmpty : S1 = ∅
    · simp [hEmpty]
    · obtain ⟨t0, ht0⟩ := Finset.ne_empty_iff_nonempty.mp hEmpty
      let fDef := dualChild p (botOf t0 ht0)
      let fBot (t : Fin g) : Wire n g :=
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
      have hReq1 := dualChild_req_at (b := b) h0 h1 hkG1
      have hReq2 := dualChild_req_at (b := b) h0 h1 hkG2
      rw [hEq'] at hReq1
      have hBotEq : botOf t1 ht1 = botOf t2 ht2 :=
        req_unique_parent (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hkNotC1))
          (reqCorner_subset_req_at hReq1) (reqCorner_subset_req_at hReq2)
      rw [hBotEq] at hAnc1
      exact segTop_anc_unique h0 h1
        (segmentTop_mem_either (Finset.mem_sdiff.mp ht1).1)
        (segmentTop_mem_either (Finset.mem_sdiff.mp ht2).1)
        hAnc1 hAnc2
  exact hS1Le

open scoped Classical in
private theorem card_segment_tops_exact {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) (b : Bool) :
    let p := c.program
    let root := c.outputs 0
    (segmentTops p root b).card ≤ (rejectedTops p root b).card + 3 * B +
      2 * (cornerCutNodes p root b).card + (dualCutNodes p root).card + 2 * (badNot p root).card
        := by
  classical
  intro p root
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  have hb : cornerValue p b root = true := by cases b <;> assumption
  have hGraph := card_segment_graph b hb h0 h1
  have hStarts := card_segment_starts b hb h0 h1
  have hStartBound :
      ((branchingNodes p root b).image Wire.gate ∪ segmentLeaves p root b).card ≤
        (branchingNodes p root b).card + (segmentLeaves p root b).card :=
    (Finset.card_union_le ..).trans (add_le_add Finset.card_image_le le_rfl)
  have hDrop : (droppedAt p root b).card ≤ B := by
    cases b
    · exact card_altNeed0_compl_le_of_sparse c hc hSparse hf0 hf1 _
        (fun _ ht => let h := segmentTop_shape (b := false) (Finset.mem_sdiff.mp ht).1; ⟨h.1,
          h.2.1⟩)
    · exact card_altNeed1_compl_le_of_sparse c hc hSparse hf0 hf1 _
        (fun _ ht => let h := segmentTop_shape (b := true) (Finset.mem_sdiff.mp ht).1; ⟨h.1, h.2.1⟩)
  have hEntry := card_altEntry_le_hits b hb h0 h1
  have hHit : (segmentHits p root b).card ≤ B + (dualCutNodes p root).card := by
    cases b
    · exact card_sHit0_le_dualCutNodes c hc hSparse hf0 hf1
    · exact card_sHit1_le_dualCutNodes c hc hSparse hf0 hf1
  have hLeaves : (segmentLeaves p root b).card ≤ B + (cornerCutNodes p root b).card +
      (segmentHits p root b).card + (badNot p root).card := by
    have hu := Finset.card_union_le ((droppedAt p root b).image (Wire.input : Fin n → Wire n
      c.size) ∪
      (cornerCutNodes p root b).image Wire.gate) (entryAt p root b)
    have hv := Finset.card_union_le ((droppedAt p root b).image (Wire.input : Fin n → Wire n
      c.size))
      ((cornerCutNodes p root b).image Wire.gate)
    have hd : ((droppedAt p root b).image (Wire.input : Fin n → Wire n c.size)).card ≤
        (droppedAt p root b).card := Finset.card_image_le
    have hg : ((cornerCutNodes p root b).image (Wire.gate : Fin c.size → Wire n c.size)).card ≤
        (cornerCutNodes p root b).card := Finset.card_image_le
    change (segmentLeaves p root b).card ≤ _
    change (segmentLeaves p root b).card ≤ _ at hu
    omega
  have hSplit : (segmentTops p root b).card ≤
      (rejectedTops p root b).card + (segmentStarts p root b).card := by
    have hSub : segmentTops p root b ⊆ rejectedTops p root b ∪ segmentStarts p root b := by
      intro k hk
      by_cases hP : k ∈ rejectedTops p root b
      · exact Finset.mem_union_left _ hP
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk, hP⟩)
    exact (Finset.card_le_card hSub).trans (Finset.card_union_le ..)
  omega

open scoped Classical in
private theorem card_segTopOR_exact {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    (segTopOR c.program (c.outputs 0)).card ≤
      (PureH0Bad c.program (c.outputs 0)).card + 3 * B +
        2 * (cornerCutNodes c.program (c.outputs 0) true).card +
        (dualCutNodes c.program (c.outputs 0)).card +
        2 * (badNot c.program (c.outputs 0)).card :=
  card_segment_tops_exact c hc hSparse hf0 hf1 true

open scoped Classical in
private theorem card_segTopAND_exact {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    (segTopAND c.program (c.outputs 0)).card ≤
      (PureH1Bad c.program (c.outputs 0)).card + 3 * B +
        2 * (cornerCutNodes c.program (c.outputs 0) false).card +
        (dualCutNodes c.program (c.outputs 0)).card +
        2 * (badNot c.program (c.outputs 0)).card :=
  card_segment_tops_exact c hc hSparse hf0 hf1 false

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
private theorem stopInputs_subset_cutInputs (p : Program signature n g) (root : Wire n g) :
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
/-- Each stop gate contributes at most two distinct target wires. -/
private theorem card_stopTargets_le_twice_stopGate (p : Program signature n g) (root : Wire n g) :
    (stopTargets p root).card ≤ 2 * (StopGate p root).card := by
  rw [stopTargets_eq_image_ports]
  refine Finset.card_image_le.trans ?_
  rw [stopPorts,Finset.card_sigma]
  calc
    _ ≤ ∑ _k ∈ StopGate p root, 2 := Finset.sum_le_sum fun k _ => by
      simpa using (Program.fanInAtMost_iff.mp p.fanInAtMost_two k)
    _ = _ := by simp [Nat.mul_comm]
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
  exact ⟨by omega, by omega⟩
open scoped Classical in
/-- Total number of roots in the clean OR and AND forests. -/
theorem card_orRoot_add_andRoot_le {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    (ORRoot c.program (c.outputs 0)).card + (ANDRoot c.program (c.outputs 0)).card ≤
      10 * B + 1442 * slack c.program (c.outputs 0) :=
  (root_budgets c hc hSparse hf0 hf1).1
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
  (root_budgets c hc hSparse hf0 hf1).2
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
    ((p.lines k).wires a, false) ∈ reqCorner p root false k :=
  gate_req_wires h0 hk.2.1 hk.2.2 a

private theorem andGate_req_wires {p : Program signature n g} {root : Wire n g}
    (h1 : cornerValue p true root = true) {k : Fin g} (hk : ANDGate p root k)
    (a : Fin (signature.Arity (p.lines k).op)) :
    ((p.lines k).wires a, true) ∈ reqCorner p root true k :=
  gate_req_wires h1 hk.2.1 hk.2.2 a
private theorem orMember_sound {p : Program signature n g} {root : Wire n g} {r k : Fin g}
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
private theorem orInputs_sound {p : Program signature n g} {root : Wire n g} {r : Fin g} {i : Fin n}
    (hi : i ∈ orInputs p root r) (y : BitString n) (hy : y i = true) :
    p.trace interpretation y (.gate r) = true := by
  obtain ⟨k, hkMem, a, ha⟩ := (Finset.mem_filter.mp hi).2
  apply orMember_sound hkMem y
  have hkOp := (orMember_is_orGate hkMem).2.1
  have hChild : p.trace interpretation y ((p.lines k).wires a) = true := by
    rw [ha]; simpa using hy
  exact (p.trace_gate interpretation y k).trans
    (op_or_eq_true (p.lines k).op hkOp (p.lines k).wires _ hChild)
private theorem andMember_sound {p : Program signature n g} {root : Wire n g} {r k : Fin g}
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
private theorem andInputs_sound {p : Program signature n g} {root : Wire n g} {r : Fin g} {i :
  Fin n}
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
private theorem orMember_unique_root {p : Program signature n g} {root : Wire n g}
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
private theorem andMember_unique_root {p : Program signature n g} {root : Wire n g}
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
/-- Distinct OR components have disjoint direct input sets. -/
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
/-- Distinct AND components have disjoint direct input sets. -/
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
private theorem needCorner_parent_of_ne_pair {p : Program signature n g} {root : Wire n g}
    {b : Bool}
    {key : Wire n g × Bool} (h : NeedCorner p root b key) (hNe : key ≠ (root, true)) :
    ∃ k : Fin g, NeedCorner p root b (.gate k, cornerValue p b (.gate k)) ∧
      key ∈ reqCorner p root b k := by
  cases h with
  | output => exact (hNe rfl).elim
  | argument hg ha => exact ⟨_, hg, by simp [reqCorner, hg, ha]⟩
private noncomputable def forestRoots (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  bif b then ANDRoot p root else ORRoot p root

private noncomputable def forestInputs (p : Program signature n g) (root : Wire n g)
    (b : Bool) (r : Fin g) :=
  bif b then andInputs p root r else orInputs p root r

private def forestMember (p : Program signature n g) (root : Wire n g)
    (b : Bool) (r k : Fin g) : Prop :=
  bif b then ANDMember p root r k else ORMember p root r k

private def forestGate (p : Program signature n g) (root : Wire n g) (b : Bool) (k : Fin g) :
  Prop :=
  k ∉ StopGate p root ∧ (p.lines k).op = branchOp b ∧ NeedCorner p root b (.gate k, b)

private theorem forest_member_child {p : Program signature n g} {root : Wire n g} {b : Bool}
    {r k u : Fin g} (hk : forestMember p root b r k) (hu : forestGate p root b u)
    (huRoot : u ∉ forestRoots p root b) {a : Fin (signature.Arity (p.lines k).op)}
    (ha : (p.lines k).wires a = .gate u) : forestMember p root b r u := by
  cases b
  · exact ORMember.child hk hu huRoot ⟨a, ha⟩
  · exact ANDMember.child hk hu huRoot ⟨a, ha⟩

private theorem forest_self {p : Program signature n g} {root : Wire n g} {b : Bool}
    {r : Fin g} (hr : r ∈ forestRoots p root b) : forestMember p root b r r := by
  cases b
  · exact ORMember.self hr
  · exact ANDMember.self hr

private theorem needed_gate_corner_value {p : Program signature n g} {root : Wire n g}
    {b : Bool} {k : Fin g} (hFlip : k ∉ badFlip p root)
    (hNeed : NeedCorner p root b (.gate k, cornerValue p b (.gate k))) :
    cornerValue p b (.gate k) = b := by
  cases b
  · by_contra hNe
    have hVal := Bool.eq_true_of_not_eq_false hNe
    exact (not_s0_s1_of_not_badFlip hFlip).2.1 (by simpa [hVal] using hNeed)
  · by_contra hNe
    have hVal := Bool.eq_false_iff.mpr hNe
    exact (not_s0_s1_of_not_badFlip hFlip).2.2 (by simpa [hVal] using hNeed)

private theorem forest_gate_not_root_wire {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) {k : Fin g} (hk : forestGate p root b k) :
    (.gate k : Wire n g) ≠ root := by
  intro he
  cases b
  · have hVal := (needCorner_eq_cornerValue h0 hk.2.2).symm
    have hRootVal := he ▸ hVal
    rw [h0] at hRootVal
    cases hRootVal
  · have hFlip := not_badFlip_of_not_cutGate (fun h => hk.1 (cutGate_subset_stopGate _ _ h))
    exact (not_s0_s1_of_not_badFlip hFlip).2.1
      (Eq.ndrec (motive := fun w => NeedCorner p root false (w, true)) NeedCorner.output he.symm)

private theorem forest_root_of_stop_target {p : Program signature n g} {root : Wire n g}
    {b : Bool} {k : Fin g} (hk : forestGate p root b k)
    (ht : (.gate k : Wire n g) ∈ stopTargets p root) : k ∈ forestRoots p root b := by
  classical
  cases b <;> exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, ht⟩)

private theorem forest_root_of_dual_top {p : Program signature n g} {root : Wire n g}
    {b : Bool} {k : Fin g} (hk : forestGate p root b k) (hg : k ∈ goodDual p root)
    (hCut : ¬ CutNode p root k) (hPred : ¬∃ j, segEdge p root j k) : k ∈ forestRoots p root b := by
  classical
  cases b <;> exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨hg, hk.2.1, hCut, hPred⟩))

private theorem forest_nonroot_not_cut {p : Program signature n g} {root : Wire n g}
    {b : Bool} {k : Fin g} (hk : forestGate p root b k) (hRoot : k ∉ forestRoots p root b) :
    ¬ CutNode p root k := by
  classical
  rintro (hStop | hEntered)
  · exact hk.1 hStop
  · apply hRoot
    cases b <;> exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEntered, hk⟩))

private theorem forest_root_of_segment_parent {p : Program signature n g} {root : Wire n g}
    {b : Bool} (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k j : Fin g} (hk : forestGate p root b k) (hRoot : k ∉ forestRoots p root b)
    (hjG : j ∈ goodDual p root) (hjOp : (p.lines j).op = segmentOp b)
    (hjReq : (.gate k, b) ∈ reqCorner p root b j)
    (hjCount : (reqCorner p root b j).card ≤ 1) : False := by
  have he : (.gate k : Wire n g) = dualChild p j :=
    congrArg Prod.fst (Finset.card_le_one.mp hjCount _ hjReq _ (dualChild_req_at h0 h1 hjG))
  have hOppReq := dualChild_req_at (b := !b) h0 h1 hjG
  rw [← he] at hOppReq
  have hOpp := needCorner_child_of_reqCorner hOppReq
  have hkGood : k ∈ goodDual p root := by
    apply goodDual_iff.mpr
    refine ⟨?_, stopGate_not_otherBad hk.1⟩
    cases b
    · exact Or.inr ⟨hk.2.1, hk.2.2, hOpp⟩
    · exact Or.inl ⟨hk.2.1, hOpp, hk.2.2⟩
  apply hRoot
  refine forest_root_of_dual_top hk hkGood (forest_nonroot_not_cut hk hRoot) ?_
  rintro ⟨u, hEdge⟩
  have huNoRep := cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hEdge.2.2.1)
  have huReq := dualChild_req_at (b := b) h0 h1 hEdge.1
  rw [hEdge.2.2.2.2.2] at huReq
  have hEq := req_unique_parent huNoRep (reqCorner_subset_req_at huReq)
    (reqCorner_subset_req_at hjReq)
  have hOps := hEdge.2.2.2.2.1.trans hk.2.1
  rw [hEq, hjOp] at hOps
  cases b <;> cases hOps

open scoped Classical in
private theorem forestGate_has_root {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    ∀ d : ℕ, ∀ k : Fin g, g - k.val ≤ d → forestGate p root b k →
      ∃ r ∈ forestRoots p root b, forestMember p root b r k := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k hk hkGate
    by_cases hRoot : k ∈ forestRoots p root b
    · exact ⟨k, hRoot, forest_self hRoot⟩
    · obtain ⟨j, hjNeed, hjReq⟩ := needCorner_parent_of_ne_pair hkGate.2.2
        (fun h => forest_gate_not_root_wire h0 hkGate (congrArg Prod.fst h))
      obtain ⟨a, ha⟩ := reqCorner_wire hjNeed hjReq
      have hjNotStop : j ∉ StopGate p root := fun h =>
        hRoot (forest_root_of_stop_target hkGate (Finset.mem_biUnion.mpr
          ⟨j, h, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩⟩))
      have hFlip := not_badFlip_of_not_cutGate (fun h => hjNotStop (cutGate_subset_stopGate _ _ h))
      have hjVal := needed_gate_corner_value hFlip hjNeed
      have hjN : NeedCorner p root b (.gate j, b) := by simpa only [hjVal] using hjNeed
      by_cases hjOp : (p.lines j).op = branchOp b
      · have hkLt := p.lt_of_lines_wires_eq_gate j a k ha
        obtain ⟨r, hr, hMem⟩ := ih (g - j.val) (by have := j.isLt; omega) j le_rfl
          ⟨hjNotStop, hjOp, hjN⟩
        exact ⟨r, hr, forest_member_child hMem hkGate hRoot ha⟩
      · obtain ⟨hDual, hOp⟩ := dual_gate_of_segment_op h0 h1 hFlip hjN hjOp
        have hGood := goodDual_iff.mpr ⟨hDual, stopGate_not_otherBad hjNotStop⟩
        exact (forest_root_of_segment_parent h0 h1 hkGate hRoot hGood hOp hjReq
          (card_reqCorner_le_one hjNeed hjVal hOp)).elim

private theorem orGate_mem_orMember {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    ∀ d : ℕ, ∀ k : Fin g, g - k.val ≤ d → ORGate p root k →
      ∃ r ∈ ORRoot p root, ORMember p root r k :=
  forestGate_has_root (b := false) h0 h1

private theorem andGate_mem_andMember {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    ∀ d : ℕ, ∀ k : Fin g, g - k.val ≤ d → ANDGate p root k →
      ∃ r ∈ ANDRoot p root, ANDMember p root r k :=
  forestGate_has_root (b := true) h0 h1

open scoped Classical in
/-- Every non-stop gate belongs to a clean monotone component. -/
private theorem non_stop_mem_forest {p : Program signature n g} {root : Wire n g}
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
private theorem structuredInputs_not_cut {p : Program signature n g} {root : Wire n g} {i : Fin n}
    (hi : i ∈ structuredInputs p root) : i ∉ cutInputs p root :=
  (Finset.mem_filter.mp hi).2.1
open scoped Classical in
private theorem structuredInputs_mem_orInputs {p : Program signature n g} {root : Wire n g} {i :
  Fin n}
    (hi : i ∈ structuredInputs p root) : ∃ r ∈ ORRoot p root, i ∈ orInputs p root r :=
  (Finset.mem_filter.mp hi).2.2.1
open scoped Classical in
private theorem structuredInputs_mem_andInputs {p : Program signature n g} {root : Wire n g} {i
  : Fin n}
    (hi : i ∈ structuredInputs p root) : ∃ r ∈ ANDRoot p root, i ∈ andInputs p root r :=
  (Finset.mem_filter.mp hi).2.2.2
private theorem exists_forest_member {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : forestGate p root b k) :
    ∃ r ∈ forestRoots p root b, forestMember p root b r k := by
  cases b
  · exact orGate_mem_orMember h0 h1 g k (by omega) hk
  · exact andGate_mem_andMember h0 h1 g k (by omega) hk

private theorem forest_input_of_member {p : Program signature n g} {root : Wire n g} {b : Bool}
    {r k : Fin g} (hk : forestMember p root b r k)
    {a : Fin (signature.Arity (p.lines k).op)} {i : Fin n}
    (ha : (p.lines k).wires a = .input i) : i ∈ forestInputs p root b r := by
  classical
  cases b
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, a, ha⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, a, ha⟩

private theorem exists_segment_top {p : Program signature n g} {root : Wire n g} {b : Bool}
    {k : Fin g} (hGood : k ∈ goodDual p root) (hOp : (p.lines k).op = segmentOp b)
    (hCut : ¬ CutNode p root k) :
    ∃ r ∈ segmentTops p root b, SegAnc p root r k := by
  cases b
  · exact exists_segTop_of_goodDual .and g k (by omega) hGood hOp hCut
  · exact exists_segTop_of_goodDual .or g k (by omega) hGood hOp hCut

private theorem missing_input_segment {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {i : Fin n} (hi : i ∈ needInputs p root b) (hiCut : i ∉ cutInputs p root)
    (hiForest : ¬ ∃ r ∈ forestRoots p root b, i ∈ forestInputs p root b r) :
    ∃ u ∈ segmentTops p root b, ∃ k : Fin g,
      SegAnc p root u k ∧ dualChild p k = .input i := by
  classical
  have hNi : NeedCorner p root b (.input i, b) := (Finset.mem_filter.mp hi).2
  have hNotRoot : (.input i : Wire n g) ≠ root := by
    intro he
    have hv := he ▸ h0
    simp [cornerValue_input] at hv
  obtain ⟨k, hkN, hkReq⟩ :=
    needCorner_parent_of_ne_pair hNi (fun h => hNotRoot (congrArg Prod.fst h))
  have hkWire := reqCorner_wire hkN hkReq
  have hkNotStop : k ∉ StopGate p root := by
    intro hkStop
    obtain ⟨a, ha⟩ := hkWire
    exact hiCut (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨k, hkStop, a, ha⟩)⟩)
  have hbf := not_badFlip_of_not_cutGate (fun h => hkNotStop (cutGate_subset_stopGate _ _ h))
  have hkVal := needed_gate_corner_value hbf hkN
  have hkNeed : NeedCorner p root b (.gate k, b) := by simpa only [hkVal] using hkN
  have hWrongOp : (p.lines k).op ≠ branchOp b := by
    intro hOp
    obtain ⟨r, hr, hMem⟩ := exists_forest_member h0 h1 ⟨hkNotStop, hOp, hkNeed⟩
    obtain ⟨a, ha⟩ := hkWire
    exact hiForest ⟨r, hr, forest_input_of_member hMem ha⟩
  obtain ⟨hDual, hOp⟩ := dual_gate_of_segment_op h0 h1 hbf hkNeed hWrongOp
  have hkG := goodDual_iff.mpr ⟨hDual, stopGate_not_otherBad hkNotStop⟩
  have hDualMem := dualChild_req_at (b := b) h0 h1 hkG
  have hCardOne := card_reqCorner_le_one hkN hkVal hOp
  have hDualEq : dualChild p k = .input i :=
    (congrArg Prod.fst (Finset.card_le_one.mp hCardOne _ hkReq _ hDualMem)).symm
  have hkNotC : ¬ CutNode p root k := by
    rintro (hStop | hEntered)
    · exact hkNotStop hStop
    · obtain ⟨_, j, _, hj⟩ := hEntered
      rw [hDualEq] at hj
      cases hj
  obtain ⟨u, hu, hAnc⟩ := exists_segment_top hkG hOp hkNotC
  exact ⟨u, hu, k, hAnc, hDualEq⟩

private noncomputable def missingInputs (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  open scoped Classical in
  (needInputs p root b \ cutInputs p root).filter fun i =>
    ¬ ∃ r ∈ forestRoots p root b, i ∈ forestInputs p root b r

private theorem card_missingInputs_le {p : Program signature n g} {root : Wire n g} (b : Bool)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (missingInputs p root b).card ≤ (segmentTops p root b).card := by
  classical
  have hEx : ∀ i ∈ missingInputs p root b, ∃ u ∈ segmentTops p root b, ∃ k : Fin g,
      SegAnc p root u k ∧ dualChild p k = .input i := by
    intro i hi
    obtain ⟨hiBase, hiForest⟩ := Finset.mem_filter.mp hi
    obtain ⟨hiN, hiC⟩ := Finset.mem_sdiff.mp hiBase
    exact missing_input_segment h0 h1 hiN hiC hiForest
  choose uOf hu using hEx
  refine card_le_of_dependent_injection _ _ uOf (fun i hi => (hu i hi).1) ?_
  intro i₁ hi₁ i₂ hi₂ hEq
  obtain ⟨_, k₁, hAnc₁, hDual₁⟩ := hu i₁ hi₁
  obtain ⟨_, k₂, hAnc₂, hDual₂⟩ := hu i₂ hi₂
  rw [← hEq] at hAnc₂
  have hk := segAnc_dualChild_input_eq h0 h1 g (uOf i₁ hi₁) k₁ k₂ i₁ i₂
    (uOf i₁ hi₁).isLt.le hAnc₁ hAnc₂ hDual₁ hDual₂
  rw [hk] at hDual₁
  have h := hDual₁.symm.trans hDual₂
  cases h
  rfl

private theorem card_needInputs_compl_le {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B) (b : Bool) (hb : f (fun _ => b) = true) :
    (Finset.univ \ needInputs c.program (c.outputs 0) b).card ≤ B := by
  have hNI := card_needInputs_ge_of_sparse c hc hSparse b hb
  have hEq := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ
    (needInputs c.program (c.outputs 0) b))
  simp only [Finset.card_univ, Fintype.card_fin] at hEq
  omega

open scoped Classical in
/-- Sparsity and certificate slack bound the number of inputs outside both forests. -/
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
  let miss0 := missingInputs p root false
  let miss1 := missingInputs p root true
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
  have hDrop0 : drop0.card ≤ B := card_needInputs_compl_le c hc hSparse false hf0
  have hDrop1 : drop1.card ≤ B := card_needInputs_compl_le c hc hSparse true hf1
  have hMiss0Le : miss0.card ≤ (segTopAND p root).card := card_missingInputs_le false h0 h1
  have hMiss1Le : miss1.card ≤ (segTopOR p root).card := card_missingInputs_le true h0 h1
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
private def Interior (p : Program signature n g) (root : Wire n g) (b : Bool) (k : Fin g) : Prop :=
  ∃ r ∈ forestRoots p root b, forestMember p root b r k ∧ k ≠ r

private def OutsideInteriors (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  ∀ b, ¬ Interior p root b k

private abbrev GateTraceEq (p : Program signature n g) (x y : BitString n) (k : Fin g) :=
  p.trace interpretation y (.gate k) = p.trace interpretation x (.gate k)

private theorem forest_member_gate {p : Program signature n g} {root : Wire n g} {b : Bool}
    {r k : Fin g} (h : forestMember p root b r k) : forestGate p root b k := by
  cases b
  · exact orMember_is_orGate h
  · exact andMember_is_andGate h

private theorem forest_member_not_root {p : Program signature n g} {root : Wire n g} {b : Bool}
    {r k : Fin g} (hk : forestMember p root b r k) (hne : k ≠ r) : k ∉ forestRoots p root b := by
  cases b
  · change ORMember p root r k at hk
    cases hk with
    | self => exact (hne rfl).elim
    | child _ _ hNot _ => exact hNot
  · change ANDMember p root r k at hk
    cases hk with
    | self => exact (hne rfl).elim
    | child _ _ hNot _ => exact hNot

private theorem interior_parent {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {r k u : Fin g} (hu : forestMember p root b r u) (hne : u ≠ r)
    {a : Fin (signature.Arity (p.lines k).op)} (ha : (p.lines k).wires a = .gate u) :
    forestMember p root b r k := by
  cases b
  · exact strictOR_only_from_same_root h0 h1 hu hne ha
  · exact strictAND_only_from_same_root h0 h1 hu hne ha

private theorem root_outside_interiors {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hRoot : root = .gate k) : OutsideInteriors p root k := by
  intro b hInt
  obtain ⟨r, hr, hMem, hne⟩ := hInt
  cases b
  · have hLt := (orMember_le hMem).2 hne
    have hPre := needCorner_precedes_root ((orRoot_is_orGate hr).2.2)
    rw [hRoot] at hPre
    simp only [Wire.toNat_gate, Nat.add_le_add_iff_left] at hPre
    omega
  · have hLt := (andMember_le hMem).2 hne
    have hPre := needCorner_precedes_root ((andRoot_is_andGate hr).2.2)
    rw [hRoot] at hPre
    simp only [Wire.toNat_gate, Nat.add_le_add_iff_left] at hPre
    omega

private theorem outside_gate_is_stop {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : OutsideInteriors p root k) (hNoRoot : ∀ b, k ∉ forestRoots p root b) :
    k ∈ StopGate p root := by
  by_contra hNot
  have hFlip := not_badFlip_of_not_cutGate (fun h => hNot (cutGate_subset_stopGate _ _ h))
  have hMem : ∃ b, forestGate p root b k := by
    rcases four_way_of_not_badFlip h0 h1 hFlip with hDA | hDO | hPA | hPO
    · exact ⟨true, hNot, hDA.1, hDA.2.2⟩
    · exact ⟨false, hNot, hDO.1, hDO.2.1⟩
    · exact ⟨true, hNot, hPA.1, hPA.2.2⟩
    · exact ⟨false, hNot, hPO.1, hPO.2.1⟩
  obtain ⟨b, hb⟩ := hMem
  obtain ⟨r, hr, hkMem⟩ := exists_forest_member h0 h1 hb
  by_cases he : k = r
  · exact hNoRoot b (he.symm ▸ hr)
  · exact hk b ⟨r, hr, hkMem, he⟩

private theorem outside_of_child {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k u : Fin g} (hk : OutsideInteriors p root k) (hnr : ∀ b, k ∉ forestRoots p root b)
    {a : Fin (signature.Arity (p.lines k).op)} (ha : (p.lines k).wires a = .gate u) :
    OutsideInteriors p root u := by
  intro b hu
  obtain ⟨r, hr, hMem, hNe⟩ := hu
  have hPar := interior_parent h0 h1 hMem hNe ha
  by_cases he : k = r
  · exact hnr b (he.symm ▸ hr)
  · exact hk b ⟨r, hr, hPar, he⟩

private theorem trace_eq_of_forest_rules {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (x y : BitString n)
    (hStop : ∀ k ∈ StopGate p root,
      (∀ a i, (p.lines k).wires a = .input i → y i = x i) ∨ GateTraceEq p x y k)
    (hRoots : ∀ b k, k ∈ forestRoots p root b →
      (∀ j : Fin g, j.val < k.val → OutsideInteriors p root j → GateTraceEq p x y j) →
      GateTraceEq p x y k) :
    p.trace interpretation y root = p.trace interpretation x root := by
  classical
  have hMain : ∀ m : ℕ, ∀ k : Fin g, k.val ≤ m → OutsideInteriors p root k →
      GateTraceEq p x y k := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hk hOut
      have hPrev (u : Fin g) (hu : u.val < k.val) (huOut : OutsideInteriors p root u) :
          GateTraceEq p x y u := ih u.val (by omega) u le_rfl huOut
      by_cases hRoot : ∃ b, k ∈ forestRoots p root b
      · obtain ⟨b, hr⟩ := hRoot
        exact hRoots b k hr hPrev
      · have hkNoRoot : ∀ b, k ∉ forestRoots p root b := fun b h => hRoot ⟨b, h⟩
        rcases hStop k (outside_gate_is_stop h0 h1 hOut hkNoRoot) with hArgs | hEq
        · change p.trace interpretation y (.gate k) = p.trace interpretation x (.gate k)
          rw [p.trace_gate, p.trace_gate]
          congr 1
          funext a
          cases hWire : (p.lines k).wires a with
          | input i => simpa using hArgs a i hWire
          | gate u =>
            exact hPrev u (p.lt_of_lines_wires_eq_gate k a u hWire)
              (outside_of_child h0 h1 hOut hkNoRoot hWire)
        · exact hEq
  cases hRoot : root with
  | input i =>
    have hVal := hRoot ▸ h0
    simp [cornerValue_input] at hVal
  | gate k => exact hMain k.val k le_rfl (root_outside_interiors hRoot)

private theorem forest_trace_eq_of_input_agreement {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (x y : BitString n) {b : Bool} {r : Fin g} (hr : r ∈ forestRoots p root b)
    (hAgree : ∀ i ∈ forestInputs p root b r, y i = x i)
    (hPrev : ∀ j : Fin g, j.val < r.val → OutsideInteriors p root j → GateTraceEq p x y j) :
    GateTraceEq p x y r := by
  classical
  have hInner : ∀ m : ℕ, ∀ j : Fin g, j.val ≤ m → j.val ≤ r.val →
      forestMember p root b r j → GateTraceEq p x y j := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro j hj hjR hjMem
      change p.trace interpretation y (.gate j) = p.trace interpretation x (.gate j)
      rw [p.trace_gate, p.trace_gate]
      congr 1
      funext a
      cases hWire : (p.lines j).wires a with
      | input i => simpa using hAgree i (forest_input_of_member hjMem hWire)
      | gate u =>
        have huLt := p.lt_of_lines_wires_eq_gate j a u hWire
        by_cases huForest : forestGate p root b u ∧ u ∉ forestRoots p root b
        · exact ih u.val (by omega) u le_rfl (by omega)
            (forest_member_child hjMem huForest.1 huForest.2 hWire)
        · apply hPrev u (by omega)
          intro b' hInt
          obtain ⟨r', _, hMem, hne⟩ := hInt
          by_cases hSame : b' = b
          · subst b'
            exact huForest ⟨forest_member_gate hMem, forest_member_not_root hMem hne⟩
          · have hOther := interior_parent h0 h1 hMem hne hWire
            have hOp₁ := (forest_member_gate hjMem).2.1
            have hOp₂ := (forest_member_gate hOther).2.1
            have he := hOp₁.symm.trans hOp₂
            cases b <;> cases b' <;> first | exact hSame rfl | cases he
  exact hInner r.val r le_rfl le_rfl (forest_self hr)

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
  refine trace_eq_of_forest_rules h0 h1 x y ?_ ?_
  · intro k hk
    exact Or.inl fun a i ha => hCut i (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨k, hk, a, ha⟩)⟩)
  · intro b k hk _
    cases b
    · exact hOR k hk
    · exact hAND k hk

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
  apply trace_eq_of_forest_rules h0 h1 x y hStop
  intro b k hk hPrev
  cases b
  · rcases hOR k hk with ⟨w, hw, hx, hy⟩ | hAgree
    · exact (orInputs_sound hw y hy).trans (orInputs_sound hw x hx).symm
    · exact forest_trace_eq_of_input_agreement h0 h1 x y hk hAgree hPrev
  · rcases hAND k hk with ⟨w, hw, hx, hy⟩ | hAgree
    · exact (andInputs_sound hw y hy).trans (andInputs_sound hw x hx).symm
    · exact forest_trace_eq_of_input_agreement h0 h1 x y hk hAgree hPrev

open scoped Classical in
private theorem stopInputs_perturbation_invariant {p : Program signature n g} {root : Wire n g}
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
/-- Preserving the cut inputs and the forest conditions preserves the circuit output. -/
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
/-- Perturbing only structured inputs preserves the output under the forest conditions. -/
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
