/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: local-only (monotone OR/AND forest decomposition for sparse two-corner circuits)

public import CslibFrontier.Computability.MCSP.MonotoneForest.Segments

/-!
# Monotone forests for sparse two-corner circuits

The corner demands divide the clean gates into OR forests at the false corner and AND
forests at the true corner. The roots and the raw inputs read by stop gates share one
port budget. Agreement on those inputs and the forest conditions preserves the output.

The forest decomposition and port budget are original to this development.
-/

public section

namespace Cslib.MCSP.MonotoneForest

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions Cslib.MCSP.Restrictions.CornerCertificates
open Cslib.MCSP.TwoCornerStructure


variable {n g : ℕ}

/-! ### Segment leaf bounds -/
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
open scoped Classical in
/-- Monotone forest operation for a corner demand. -/
abbrev branchOp (b : Bool) : Op := segmentOp (!b)


private noncomputable def segmentHits (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  open scoped Classical in
  (bypassStarts p root b).filter fun t => AltNeed p root (bypassStarts p root b) b (.gate t)

private def cleanAt (p : Program signature n g) (root : Wire n g) (b : Bool) (k : Fin g) : Prop :=
  NeedCorner p root b (.gate k, b) ∧
  ¬ AltNeed p root (bypassStarts p root b) b (.gate k) ∧ ¬ CutNode p root k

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
  Finset.univ \ altNeedInputs p root (bypassStarts p root b) b

private noncomputable def entryAt (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  open scoped Classical in
  Finset.univ.filter fun w =>
    AltNeed p root (bypassStarts p root b) b w ∧
      ∃ k : Fin g, ¬ CutNode p root k ∧ ¬ AltNeed p root (bypassStarts p root b) b (.gate k) ∧
        (w, b) ∈ reqCorner p root b k

private noncomputable def segmentLeaves (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  (droppedAt p root b).image Wire.input ∪
    (cornerCutNodes p root b).image Wire.gate ∪ entryAt p root b

private theorem segmentTop_shape {p : Program signature n g} {root : Wire n g} {b : Bool}
    {k : Fin g} (hk : k ∈ topsAt p root b) :
    k ∈ goodDual p root ∧ (p.lines k).op = segmentOp b ∧ ¬ CutNode p root k := by
  cases b
  · have h := segTopAND_goodDual hk
    exact ⟨h.1, h.2.1.1, h.2.2.1⟩
  · have h := segTopOR_goodDual hk
    exact ⟨h.1, h.2.1.1, h.2.2.1⟩

private theorem segmentTop_mem_either {p : Program signature n g} {root : Wire n g} {b : Bool}
    {k : Fin g} (hk : k ∈ topsAt p root b) : k ∈ segTopOR p root ∨ k ∈ segTopAND p root := by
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
  let S := bypassStarts p root b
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
    {k : Fin g} (hk : k ∈ bypassStarts p root b) : cornerValue p b (sideChild p k) = b := by
  cases b
  · have hg := segTopAND_goodDual (Finset.mem_sdiff.mp hk).1
    exact ((goodDual_sideChild_val h0 h1 hg.1).2 hg.2.1).1
  · have hg := segTopOR_goodDual (Finset.mem_sdiff.mp hk).1
    exact ((goodDual_sideChild_val h0 h1 hg.1).1 hg.2.1).2

private theorem alt_gate_op_of_not_needed {p : Program signature n g} {root : Wire n g}
    {b : Bool} (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : AltNeed p root (bypassStarts p root b) b (.gate k))
    (hNot : ¬ NeedCorner p root b (.gate k, cornerValue p b (.gate k))) :
    (p.lines k).op = segmentOp b := by
  cases b
  · have hCut : k ∉ CutGate p root := fun h => altNeed_disjoint_cut h0 hk hNot (ReachesCut.hit h)
    rcases four_way_of_not_badFlip h0 h1 (not_badFlip_of_not_cutGate hCut) with hDA | hDO | hPA
      | hPO
    · exact (hNot ((needCorner_eq_cornerValue h0 hDA.2.1).symm ▸ hDA.2.1)).elim
    · exact (hNot ((needCorner_eq_cornerValue h0 hDO.2.1).symm ▸ hDO.2.1)).elim
    · exact hPA.1
    · exact (hNot ((needCorner_eq_cornerValue h0 hPO.2.1).symm ▸ hPO.2.1)).elim
  · have hCut : k ∉ CutGate p root := fun h => altNeed_disjoint_cut h1 hk hNot (ReachesCut.hit h)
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
    {u : Wire n g} (hu : AltNeed p root (bypassStarts p root b) b u) :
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
      (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, reqCorner_subset_req hkReq⟩)).elim
  | @branchS r hr hrS =>
    exact Or.inl ⟨r, Finset.mem_filter.mpr ⟨hrS, hr⟩, Relation.ReflTransGen.refl⟩
  | @branchRest j hj hjS a ha =>
    by_cases hNj : NeedCorner p root b (.gate j, cornerValue p b (.gate j))
    · by_cases hVal : cornerValue p b (.gate j) = b
      · have hjReq : ((p.lines j).wires a, b) ∈ reqCorner p root b j := by
          simpa [hVal, hwVal] using corner_arg_mem_reqCorner hNj ha
        have hEq := req_unique_parent (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hkNotC))
          (reqCorner_subset_req hkReq) (reqCorner_subset_req hjReq)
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
    refine Finset.card_le_card_of_injective
      (f := fun w => ⟨rOf w w.property, (hrProp w w.property).1⟩) ?_
    intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
    apply Subtype.ext
    have hEq : rOf w₁ hw₁ = rOf w₂ hw₂ := congrArg Subtype.val h
    have h₁ := (hrProp w₁ hw₁).2
    have h₂ := (hrProp w₂ hw₂).2
    rw [← hEq] at h₂
    have hDet : Relator.RightUnique (PureStep p root b) := fun {_ _ _} hA hB => pureStep_det hA hB
    rcases Relation.ReflTransGen.total_of_right_unique hDet h₁ h₂ with h₁₂ | h₂₁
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
    (hAltSource : AltNeed p root (bypassStarts p root b) b w →
      ¬ AltNeed p root (bypassStarts p root b) b (.gate k)) :
    w ∈ segmentLeaves p root b ∨ ∃ j : Fin g, w = .gate j ∧ cleanAt p root b j := by
  classical
  by_cases hAlt : AltNeed p root (bypassStarts p root b) b w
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
      AltNeed p root (bypassStarts p root b) b (.gate t) := by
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
      (reqCorner_subset_req hkReq) (reqCorner_subset_req hjReq)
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
          (altNeed_avoids_chain h0 h1 hAlt (BelowDualChain.direct htStart)).elim)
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
    let S1 := bypassStarts p root b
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
        exact altNeed_avoids_chain h0 h1 hAlt (BelowDualChain.direct htS1)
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
    (bypassStarts p root b).card ≤
      ((branchingNodes p root b).image Wire.gate ∪ segmentLeaves p root b).card := by
  classical
  let S1 := bypassStarts p root b
  let A1 := branchingNodes p root b
  let leaves := segmentLeaves p root b
  have hExBot := exists_segment_bottom b hb h0 h1 (p := p) (root := root)
  choose botOf hBotProp using fun t (ht : t ∈ S1) => hExBot t ht
  refine Finset.card_le_card_of_injective
    (f := fun t => ⟨dualChild p (botOf t t.property), (hBotProp t t.property).2.2.2.2⟩) ?_
  intro ⟨t1, ht1⟩ ⟨t2, ht2⟩ he
  apply Subtype.ext
  have hEq' : dualChild p (botOf t1 ht1) = dualChild p (botOf t2 ht2) :=
    congrArg Subtype.val he
  obtain ⟨hAnc1, hkG1, hkNotC1, _, _⟩ := hBotProp t1 ht1
  obtain ⟨hAnc2, hkG2, _, _, _⟩ := hBotProp t2 ht2
  have hReq1 := dualChild_req_at (b := b) h0 h1 hkG1
  have hReq2 := dualChild_req_at (b := b) h0 h1 hkG2
  rw [hEq'] at hReq1
  have hBotEq : botOf t1 ht1 = botOf t2 ht2 :=
    req_unique_parent (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hkNotC1))
      (reqCorner_subset_req hReq1) (reqCorner_subset_req hReq2)
  rw [hBotEq] at hAnc1
  exact segTop_anc_unique h0 h1
    (segmentTop_mem_either (Finset.mem_sdiff.mp ht1).1)
    (segmentTop_mem_either (Finset.mem_sdiff.mp ht2).1)
    hAnc1 hAnc2

open scoped Classical in
private theorem card_segment_tops_exact {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) (b : Bool) :
    let p := c.program
    let root := c.outputs 0
    (topsAt p root b).card ≤ (badTopsAt p root b).card + 3 * B +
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
  have hDrop : (droppedAt p root b).card ≤ B :=
    card_altNeed_compl_le_of_sparse c hc hSparse hf0 hf1 _ b (fun _ ht => by
      obtain ⟨hGood, hOp, _⟩ := segmentTop_shape (Finset.mem_sdiff.mp ht).1
      exact ⟨hGood, hOp⟩)
  have hEntry := card_altEntry_le_hits b hb h0 h1
  have hHit : (segmentHits p root b).card ≤ B + (dualCutNodes p root).card :=
    card_segment_hits c hc hSparse hf0 hf1 b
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
  have hSplit : (topsAt p root b).card ≤
      (badTopsAt p root b).card + (bypassStarts p root b).card := by
    have hSub : topsAt p root b ⊆ badTopsAt p root b ∪ bypassStarts p root b := by
      intro k hk
      by_cases hP : k ∈ badTopsAt p root b
      · exact Finset.mem_union_left _ hP
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk, hP⟩)
    exact (Finset.card_le_card hSub).trans (Finset.card_union_le ..)
  omega

/-! ### Monotone forests -/

/-- A clean monotone gate demanded at the given corner. -/
@[expose] def forestGate (p : Program signature n g) (root : Wire n g) (b : Bool)
    (k : Fin g) : Prop :=
  k ∉ StopGate p root ∧ (p.lines k).op = branchOp b ∧ NeedCorner p root b (.gate k, b)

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
private noncomputable def enteredRoots (p : Program signature n g) (root : Wire n g) (b : Bool) :
    Finset (Fin g) :=
  Finset.univ.filter fun k => EnteredByOtherBad p root k ∧ forestGate p root b k

open scoped Classical in
private noncomputable def stopRoots (p : Program signature n g) (root : Wire n g) (b : Bool) :
    Finset (Fin g) :=
  Finset.univ.filter fun k => forestGate p root b k ∧ (.gate k : Wire n g) ∈ stopTargets p root

/-- Roots of the clean monotone components demanded at the given corner. -/
noncomputable def forestRoots (p : Program signature n g) (root : Wire n g)
    (b : Bool) : Finset (Fin g) :=
  topsAt p root (!b) ∪ enteredRoots p root b ∪ stopRoots p root b

/-- Roots of the clean disjunction components. -/
noncomputable abbrev ORRoot (p : Program signature n g) (root : Wire n g) :=
  forestRoots p root false

/-- Roots of the clean conjunction components. -/
noncomputable abbrev ANDRoot (p : Program signature n g) (root : Wire n g) :=
  forestRoots p root true

private theorem forestRoot_is_gate {p : Program signature n g} {root : Wire n g} {b : Bool}
    {r : Fin g} (hr : r ∈ forestRoots p root b) : forestGate p root b r := by
  classical
  rcases Finset.mem_union.mp hr with hL | hStop
  · rcases Finset.mem_union.mp hL with hSeg | hEnt
    · cases b
      · obtain ⟨_, hDual, hCut, _⟩ := segTopOR_goodDual hSeg
        exact ⟨not_stopGate_of_not_cutNode hCut, hDual.1, hDual.2.1⟩
      · obtain ⟨_, hDual, hCut, _⟩ := segTopAND_goodDual hSeg
        exact ⟨not_stopGate_of_not_cutNode hCut, hDual.1, hDual.2.2⟩
    · exact (Finset.mem_filter.mp hEnt).2.2
  · exact (Finset.mem_filter.mp hStop).2.1

private theorem forestGate_incompatible {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (h0 : forestGate p root false k) (h1 : forestGate p root true k) : False := by
  have he := h0.2.1.symm.trans h1.2.1
  cases he

open scoped Classical in
/-- The number of stop inputs and forest roots together is at most 6B plus 84 times the slack. -/
theorem card_stopInputs_and_roots_le_ports {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    (stopInputs c.program (c.outputs 0)).card +
      (ORRoot c.program (c.outputs 0)).card + (ANDRoot c.program (c.outputs 0)).card ≤
        6 * B + 84 * slack c.program (c.outputs 0) := by
  let p := c.program
  let root := c.outputs 0
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  have hEnteredDisjoint : Disjoint (enteredRoots p root false) (enteredRoots p root true) :=
    Finset.disjoint_left.mpr fun _ hF hT =>
      forestGate_incompatible (Finset.mem_filter.mp hF).2.2 (Finset.mem_filter.mp hT).2.2
  have hEntered :
      (enteredRoots p root false).card + (enteredRoots p root true).card ≤
        (Finset.univ.filter (EnteredByOtherBad p root)).card := by
    rw [← Finset.card_union_of_disjoint hEnteredDisjoint]
    apply Finset.card_le_card
    intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (Finset.mem_union.mp hk).elim (fun h => (Finset.mem_filter.mp h).2.1)
      (fun h => (Finset.mem_filter.mp h).2.1)
  have hStopDisjoint : Disjoint (stopRoots p root false) (stopRoots p root true) :=
    Finset.disjoint_left.mpr fun _ hF hT =>
      forestGate_incompatible (Finset.mem_filter.mp hF).2.1 (Finset.mem_filter.mp hT).2.1
  let rootWires := (stopRoots p root false ∪ stopRoots p root true).image
    (fun k => (.gate k : Wire n c.size))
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
      exact (Finset.mem_union.mp hk).elim (fun h => (Finset.mem_filter.mp h).2.2)
        (fun h => (Finset.mem_filter.mp h).2.2)
  have hJoint := Finset.card_le_card hTargets
  rw [Finset.card_union_of_disjoint hDisjWires] at hJoint
  have hInjI : Function.Injective (fun i => (.input i : Wire n c.size)) := by
    intro _ _ h
    cases h
    rfl
  have hInjG : Function.Injective (fun k => (.gate k : Wire n c.size)) := by
    intro _ _ h
    cases h
    rfl
  dsimp only [inputWires, rootWires] at hJoint
  rw [Finset.card_image_of_injective _ hInjI, Finset.card_image_of_injective _ hInjG,
    Finset.card_union_of_disjoint hStopDisjoint] at hJoint
  have hRoot (b : Bool) : (forestRoots p root b).card ≤
      (topsAt p root (!b)).card + (enteredRoots p root b).card + (stopRoots p root b).card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _)
  have hStop := card_stopTargets_le_twice_stopGate p root
  have hExOR := card_segment_tops_exact c hc hSparse hf0 hf1 true
  have hExAND := card_segment_tops_exact c hc hSparse hf0 hf1 false
  have hPureBoth := card_pureH0Bad_add_pureH1Bad_le_tight p root h0 h1
  have hCutBoth := card_cutNode_add_badNot_le_tight p root h0 h1
  have hEBTight := card_enteredByOtherBad_le_tight p root h0 h1
  have hDualCut := card_dualCutNodes_le p root h0 h1
  have hCornerCut := card_cornerCutNodes_add p root
  have hSGTight := card_stopGate_add_badNot_le_tight p root h0 h1
  have hBadAddSh : (badGates p root).card + shared p root ≤ slack p root := by
    simpa only [slack, Nat.add_comm] using
      Nat.add_le_add_right (card_badGates_le p root) (shared p root)
  have hRoot0 := hRoot false
  have hRoot1 := hRoot true
  change (ORRoot p root).card ≤ (segTopOR p root).card +
    (enteredRoots p root false).card + (stopRoots p root false).card at hRoot0
  change (ANDRoot p root).card ≤ (segTopAND p root).card +
    (enteredRoots p root true).card + (stopRoots p root true).card at hRoot1
  dsimp only [p, root] at hRoot0 hRoot1 hEntered hJoint hStop
  simp only [topsAt, badTopsAt, Bool.cond_true, Bool.cond_false] at hExOR hExAND
  dsimp only [p, root] at hPureBoth hCutBoth hEBTight hDualCut hCornerCut hSGTight hBadAddSh
  omega

/-- Gate membership in the monotone component rooted at r for the given corner. -/
inductive ForestMember (p : Program signature n g) (root : Wire n g)
    (b : Bool) (r : Fin g) : Fin g → Prop where
  | self (hr : r ∈ forestRoots p root b) : ForestMember p root b r r
  | child {k j : Fin g} (hk : ForestMember p root b r k) (hj : forestGate p root b j)
      (hjNotRoot : j ∉ forestRoots p root b) (hWire : ∃ a, (p.lines k).wires a = .gate j) :
      ForestMember p root b r j

open scoped Classical in
/-- Raw input coordinates read within a monotone component. -/
@[expose] noncomputable def forestInputs (p : Program signature n g) (root : Wire n g)
    (b : Bool) (r : Fin g) : Finset (Fin n) :=
  Finset.univ.filter fun i =>
    ∃ k, ForestMember p root b r k ∧ ∃ a, (p.lines k).wires a = .input i

/-- Raw inputs of a clean disjunction component. -/
noncomputable abbrev orInputs (p : Program signature n g) (root : Wire n g) (r : Fin g) :=
  forestInputs p root false r

/-- Raw inputs of a clean conjunction component. -/
noncomputable abbrev andInputs (p : Program signature n g) (root : Wire n g) (r : Fin g) :=
  forestInputs p root true r

private theorem forest_member_gate {p : Program signature n g} {root : Wire n g} {b : Bool}
    {r k : Fin g} (hk : ForestMember p root b r k) : forestGate p root b k := by
  cases hk with
  | self hr => exact forestRoot_is_gate hr
  | child _ hj _ _ => exact hj

private theorem ForestMember_le {p : Program signature n g} {root : Wire n g} {b : Bool}
    {r k : Fin g} (hk : ForestMember p root b r k) : k.val ≤ r.val ∧ (k ≠ r → k.val < r.val) := by
  induction hk with
  | self _ => exact ⟨le_rfl, fun h => (h rfl).elim⟩
  | @child k j _ _ _ hWire ih =>
    obtain ⟨a, ha⟩ := hWire
    have hLt := p.lt_of_lines_wires_eq_gate k a j ha
    exact ⟨le_trans hLt.le ih.1, fun _ => Nat.lt_of_lt_of_le hLt ih.1⟩

private theorem forestGate_req_wires {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hb : cornerValue p b root = true) {k : Fin g} (hk : forestGate p root b k)
    (a : Fin (signature.Arity (p.lines k).op)) :
    ((p.lines k).wires a, b) ∈ reqCorner p root b k :=
  gate_req_wires hb hk.2.1 hk.2.2 a

private theorem forestGate_absorbs {p : Program signature n g} {root : Wire n g} {b : Bool}
    {k : Fin g} (hk : forestGate p root b k) (y : BitString n)
    {a : Fin (signature.Arity (p.lines k).op)}
    (hy : p.trace interpretation y ((p.lines k).wires a) = !b) :
    p.trace interpretation y (.gate k) = !b :=
  (p.trace_gate interpretation y k).trans (segmentOp_eval_of_arg_eq hk.2.1 _ hy)

private theorem ForestMember_sound {p : Program signature n g} {root : Wire n g} {b : Bool}
    {r k : Fin g} (hk : ForestMember p root b r k) (y : BitString n)
    (hy : p.trace interpretation y (.gate k) = !b) :
    p.trace interpretation y (.gate r) = !b := by
  induction hk with
  | self _ => exact hy
  | @child k j hkPar _ _ hWire ih =>
    obtain ⟨a, ha⟩ := hWire
    apply ih
    apply forestGate_absorbs (forest_member_gate hkPar) y (a := a)
    rwa [ha]

open scoped Classical in
private theorem forestInputs_sound {p : Program signature n g} {root : Wire n g} {b : Bool}
    {r : Fin g} {i : Fin n} (hi : i ∈ forestInputs p root b r)
    (y : BitString n) (hy : y i = !b) : p.trace interpretation y (.gate r) = !b := by
  obtain ⟨k, hk, a, ha⟩ := (Finset.mem_filter.mp hi).2
  apply ForestMember_sound hk y
  apply forestGate_absorbs (forest_member_gate hk) y (a := a)
  rw [ha]
  simpa using hy

open scoped Classical in
private theorem interior_parent {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {r j : Fin g} (hjMem : ForestMember p root b r j) (hne : j ≠ r)
    {k : Fin g} {a : Fin (signature.Arity (p.lines k).op)}
    (hWire : (p.lines k).wires a = .gate j) : ForestMember p root b r k := by
  have hb : cornerValue p b root = true := by cases b <;> assumption
  cases hjMem with
  | self => exact (hne rfl).elim
  | @child parent _ hParent hj hjNotRoot hParentWire =>
    obtain ⟨port, hPort⟩ := hParentWire
    have hkNotStop : k ∉ StopGate p root := fun hkS =>
      hjNotRoot (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hj, Finset.mem_biUnion.mpr ⟨k, hkS, Finset.mem_image.mpr
          ⟨a, Finset.mem_univ _, hWire⟩⟩⟩))
    have hkNotBad := not_badGates_of_not_cutGate
      (fun hc => hkNotStop (cutGate_subset_stopGate _ _ hc))
    obtain ⟨v, hReq⟩ := wire_in_req_of_not_badGates hkNotBad a
    rw [hWire] at hReq
    have hParentGate := forest_member_gate hParent
    have hParentReq : ((.gate j : Wire n g), b) ∈ req p root parent :=
      hPort ▸ reqCorner_subset_req (forestGate_req_wires hb hParentGate port)
    have hParentNoRep := stopGate_not_hasRepeat hParentGate.1
    by_cases hv : v = b
    · subst v
      have hEq : parent = k := req_unique_parent hParentNoRep hParentReq hReq
      rwa [← hEq]
    · have hOpp : v = !b := by cases b <;> cases v <;> simp_all
      subst v
      have hNo (h : NeedCorner p root b (.gate j, !b)) : False := by
        have hSame := needCorner_eq_cornerValue hb hj.2.2
        have hDifferent := needCorner_eq_cornerValue hb h
        cases b <;> simp_all
      have hjOpp : NeedCorner p root (!b) (.gate j, !b) := by
        cases b
        · rcases Finset.mem_union.mp hReq with hF | hT
          · exact (hNo (needCorner_child_of_reqCorner hF)).elim
          · exact needCorner_child_of_reqCorner hT
        · rcases Finset.mem_union.mp hReq with hF | hT
          · exact needCorner_child_of_reqCorner hF
          · exact (hNo (needCorner_child_of_reqCorner hT)).elim
      have hjGood : j ∈ goodDual p root := by
        apply goodDual_iff.mpr
        refine ⟨?_, stopGate_not_otherBad hj.1⟩
        cases b
        · exact Or.inr ⟨hj.2.1, hj.2.2, hjOpp⟩
        · exact Or.inl ⟨hj.2.1, hjOpp, hj.2.2⟩
      have hjNotCut : ¬ CutNode p root j := by
        rintro (hStop | hEntered)
        · exact hj.1 hStop
        · exact hjNotRoot (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEntered, hj⟩)))
      have hjNotTop : j ∉ topsAt p root (!b) :=
        fun h => hjNotRoot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      obtain ⟨u, hEdge⟩ : ∃ u, segEdge p root u j := by
        by_contra hNoParent
        apply hjNotTop
        cases b <;> exact Finset.mem_filter.mpr ⟨hjGood, hj.2.1, hjNotCut, hNoParent⟩
      obtain ⟨huGood, _, huNotCut, _, _, hDualChild⟩ := hEdge
      have huNoRep := cutGate_not_hasRepeat (not_cutGate_of_not_cutNode huNotCut)
      have huReq : ((.gate j : Wire n g), b) ∈ req p root u :=
        hDualChild ▸ reqCorner_subset_req (dualChild_req_at (b := b) h0 h1 huGood)
      have huOpp : ((.gate j : Wire n g), !b) ∈ req p root u :=
        hDualChild ▸ reqCorner_subset_req (dualChild_req_at (b := !b) h0 h1 huGood)
      have hEqParent : parent = u := req_unique_parent hParentNoRep hParentReq huReq
      have hEqOther : u = k := req_unique_parent huNoRep huOpp hReq
      rwa [← hEqOther, ← hEqParent]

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
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, ht⟩)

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
    exact Finset.mem_union_left _ (Finset.mem_union_right _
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
  have hEq := req_unique_parent huNoRep (reqCorner_subset_req huReq)
    (reqCorner_subset_req hjReq)
  have hOps := hEdge.2.2.2.2.1.trans hk.2.1
  rw [hEq, hjOp] at hOps
  cases b <;> cases hOps

open scoped Classical in
private theorem forestGate_has_root {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    ∀ d : ℕ, ∀ k : Fin g, g - k.val ≤ d → forestGate p root b k →
      ∃ r ∈ forestRoots p root b, ForestMember p root b r k := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k hk hkGate
    by_cases hRoot : k ∈ forestRoots p root b
    · exact ⟨k, hRoot, ForestMember.self hRoot⟩
    · obtain ⟨j, hjNeed, hjReq⟩ := needCorner_parent_of_ne hkGate.2.2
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
        exact ⟨r, hr, ForestMember.child hMem hkGate hRoot ⟨a, ha⟩⟩
      · obtain ⟨hDual, hOp⟩ := dual_gate_of_segment_op h0 h1 hFlip hjN hjOp
        have hGood := goodDual_iff.mpr ⟨hDual, stopGate_not_otherBad hjNotStop⟩
        exact (forest_root_of_segment_parent h0 h1 hkGate hRoot hGood hOp hjReq
          (card_reqCorner_le_one hjNeed hjVal hOp)).elim

private theorem exists_forest_member {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : forestGate p root b k) :
    ∃ r ∈ forestRoots p root b, ForestMember p root b r k :=
  forestGate_has_root h0 h1 g k (Nat.sub_le ..) hk

private theorem forest_input_of_member {p : Program signature n g} {root : Wire n g} {b : Bool}
    {r k : Fin g} (hk : ForestMember p root b r k)
    {a : Fin (signature.Arity (p.lines k).op)} {i : Fin n}
    (ha : (p.lines k).wires a = .input i) : i ∈ forestInputs p root b r := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, a, ha⟩

private def Interior (p : Program signature n g) (root : Wire n g) (b : Bool) (k : Fin g) : Prop :=
  ∃ r ∈ forestRoots p root b, ForestMember p root b r k ∧ k ≠ r

private def OutsideInteriors (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  ∀ b, ¬ Interior p root b k

private abbrev GateTraceEq (p : Program signature n g) (x y : BitString n) (k : Fin g) :=
  p.trace interpretation y (.gate k) = p.trace interpretation x (.gate k)

private theorem forest_member_not_root {p : Program signature n g} {root : Wire n g} {b : Bool}
    {r k : Fin g} (hk : ForestMember p root b r k) (hne : k ≠ r) : k ∉ forestRoots p root b := by
  cases hk with
  | self => exact (hne rfl).elim
  | child _ _ hNot _ => exact hNot

private theorem root_outside_interiors {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hRoot : root = .gate k) : OutsideInteriors p root k := by
  intro b hInt
  obtain ⟨r, hr, hMem, hne⟩ := hInt
  have hLt := (ForestMember_le hMem).2 hne
  have hPre := needCorner_precedes_root (forestRoot_is_gate hr).2.2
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
      ForestMember p root b r j → GateTraceEq p x y j := by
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
            (ForestMember.child hjMem huForest.1 huForest.2 ⟨a, hWire⟩)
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
  exact hInner r.val r le_rfl le_rfl (ForestMember.self hr)
open scoped Classical in
/-- Agreement at the stop gates and absorbing inputs of the forests preserves the output. -/
theorem stopReaders_perturbation_invariant {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (x y : BitString n)
    (hStop : ∀ k ∈ StopGate p root,
      (∀ a i, (p.lines k).wires a = .input i → y i = x i) ∨
      p.trace interpretation y (.gate k) = p.trace interpretation x (.gate k))
    (hForest : ∀ b r, r ∈ forestRoots p root b →
      (∃ i ∈ forestInputs p root b r, x i = !b ∧ y i = !b) ∨
      (∀ i ∈ forestInputs p root b r, y i = x i)) :
    p.trace interpretation y root = p.trace interpretation x root := by
  apply trace_eq_of_forest_rules h0 h1 x y hStop
  intro b r hr hPrev
  rcases hForest b r hr with ⟨i, hi, hx, hy⟩ | hAgree
  · exact (forestInputs_sound hi y hy).trans (forestInputs_sound hi x hx).symm
  · exact forest_trace_eq_of_input_agreement h0 h1 x y hr hAgree hPrev

end Cslib.MCSP.MonotoneForest
