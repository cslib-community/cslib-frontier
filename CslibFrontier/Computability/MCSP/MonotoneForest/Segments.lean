/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: local-only (anomaly cut sets and monochromatic dual segments for sparse MCSP circuits)

public import CslibFrontier.Computability.MCSP.TwoCornerStructure

/-!
# Cleanliness cut sets and monochromatic dual segments

Isolates anomalous gates (`CutNode`, `cutInputs`), monochromatic `dualChild` chains (`segEdge`,
`SegAnc`, `segTopOR`, `segTopAND`), and corner-bypassing demand traces (`AltNeed1`, `AltNeed0`,
`H1`, `H0`, `PureH0Bad`, `PureH1Bad`) for `Cslib.MCSP.MonotoneForest`.

To our knowledge, the cleanliness cut decomposition, monochromatic segment extraction, and
alternate-demand leaf bounds are original to this development, building on
`CslibFrontier.Computability.MCSP.TwoCornerStructure`.

## Main definitions

* `Cslib.MCSP.MonotoneForest.CutGate`, `Cslib.MCSP.MonotoneForest.StopGate`,
  `Cslib.MCSP.MonotoneForest.CutNode`, `Cslib.MCSP.MonotoneForest.cutInputs`:
  local anomaly cut gates and inputs.
* `Cslib.MCSP.MonotoneForest.segEdge`, `Cslib.MCSP.MonotoneForest.SegAnc`,
  `Cslib.MCSP.MonotoneForest.segTopOR`, `Cslib.MCSP.MonotoneForest.segTopAND`:
  monochromatic `dualChild` chains and segment tops.
* `Cslib.MCSP.MonotoneForest.AltNeed1`, `Cslib.MCSP.MonotoneForest.AltNeed0`,
  `Cslib.MCSP.MonotoneForest.H1`, `Cslib.MCSP.MonotoneForest.H0`,
  `Cslib.MCSP.MonotoneForest.PureH0Bad`, `Cslib.MCSP.MonotoneForest.PureH1Bad`:
  corner-bypassing demands and reachable bad sets.

## Main results

* `Cslib.MCSP.MonotoneForest.card_dualCutNodes_le`,
  `Cslib.MCSP.MonotoneForest.card_stopGate_add_badNot_le_tight`:
  tight slack bounds on `dualCutNodes`, `StopGate`, and `badNot`.
* `Cslib.MCSP.MonotoneForest.card_sHit1_le`, `Cslib.MCSP.MonotoneForest.card_sHit0_le`:
  sparsity bounds on active monochromatic segment hits.
-/

public section

namespace Cslib.MCSP.MonotoneForest

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions Cslib.MCSP.Restrictions.CornerCertificates
open Cslib.MCSP.TwoCornerStructure


variable {n g : ℕ}

variable {n g : ℕ}
/-! ### Helper lemmas on `Op`, arities, and `selectedPins` -/
private theorem op_card_wires_le (op : Op) (wires : Fin (signature.Arity op) → Wire n g) :
    (Finset.univ.image wires).card ≤ 2 := by
  have h1 : (Finset.univ.image wires).card ≤
      (Finset.univ : Finset (Fin (signature.Arity op))).card := Finset.card_image_le
  have h2 : (Finset.univ : Finset (Fin (signature.Arity op))).card = signature.Arity op := by
    simp
  have h3 : signature.Arity op ≤ 2 := by
    cases op <;> simp
  omega
private theorem op_selectedPins_card_le (op : Op) (v : Fin (signature.Arity op) → Bool) :
    (selectedPins op v).card ≤ 2 := by
  have h1 : (selectedPins op v).card ≤
      (Finset.univ : Finset (Fin (signature.Arity op))).card := Finset.card_le_univ _
  have h2 : (Finset.univ : Finset (Fin (signature.Arity op))).card = signature.Arity op := by
    simp
  have h3 : signature.Arity op ≤ 2 := by
    cases op <;> simp
  omega
/-- Monotone-forest declaration `op_selectedPins_card_le_one`. -/
theorem op_selectedPins_card_le_one (op : Op) (v : Fin (signature.Arity op) → Bool)
    (h : ¬ (op = .and ∧ interpretation op v = true) ∧
      ¬ (op = .or ∧ interpretation op v = false)) :
    (selectedPins op v).card ≤ 1 := by
  cases op with
  | const b => simp [selectedPins]
  | not =>
    have h1 : (selectedPins .not v).card ≤
        (Finset.univ : Finset (Fin (signature.Arity .not))).card := Finset.card_le_univ _
    simpa [signature] using h1
  | and =>
    have hF : interpretation .and v = false :=
      Bool.eq_false_iff.mpr fun hT => h.1 ⟨rfl, hT⟩
    cases h0 : v 0 with
    | false => simp [selectedPins, h0]
    | true =>
      have h1 : v 1 = false := by
        cases h1' : v 1 <;> simp_all [interpretation]
      simp [selectedPins, h0, h1]
  | or =>
    have hT : interpretation .or v = true :=
      Bool.eq_true_of_not_eq_false fun hF => h.2 ⟨rfl, hF⟩
    cases h0 : v 0 with
    | true => simp [selectedPins, h0]
    | false =>
      have h1 : v 1 = true := by
        cases h1' : v 1 <;> simp_all [interpretation]
      simp [selectedPins, h0, h1]
private theorem op_selectedPins_nonempty (op : Op) (hOp : op = .and ∨ op = .or)
    (v : Fin (signature.Arity op) → Bool) :
    (selectedPins op v).Nonempty := by
  rcases hOp with rfl | rfl
  · cases h0 : v 0 <;> cases h1 : v 1 <;> simp [selectedPins, h0, h1]
  · cases h0 : v 0 <;> cases h1 : v 1 <;> simp [selectedPins, h0, h1]
private theorem op_argStates_snd_eq (op : Op) (hOp : op = .and ∨ op = .or)
    (wires : Fin (signature.Arity op) → Wire n g) (v : Fin (signature.Arity op) → Bool)
    {key : Wire n g × Bool}
    (hKey : key ∈ argumentStates op wires v) :
    key.2 = interpretation op v := by
  rcases hOp with rfl | rfl
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hKey
    cases hv0 : v 0 <;> cases hv1 : v 1 <;> fin_cases a <;>
      simp [selectedPins, interpretation, hv0, hv1] at ha ⊢
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hKey
    cases hv0 : v 0 <;> cases hv1 : v 1 <;> fin_cases a <;>
      simp [selectedPins, interpretation, hv0, hv1] at ha ⊢
/-- Monotone-forest declaration `op_and_eq_false`. -/
theorem op_and_eq_false (op : Op) (hOp : op = .and)
    (wires : Fin (signature.Arity op) → Wire n g) (y : Wire n g → Bool)
    {a : Fin (signature.Arity op)} (hy : y (wires a) = false) :
    interpretation op (fun s => y (wires s)) = false := by
  subst hOp
  fin_cases a <;> simp_all [interpretation]
/-- Monotone-forest declaration `op_or_eq_true`. -/
theorem op_or_eq_true (op : Op) (hOp : op = .or)
    (wires : Fin (signature.Arity op) → Wire n g) (y : Wire n g → Bool)
    {a : Fin (signature.Arity op)} (hy : y (wires a) = true) :
    interpretation op (fun s => y (wires s)) = true := by
  subst hOp
  fin_cases a <;> simp_all [interpretation]
open scoped Classical in
/-- Monotone-forest declaration `wire_in_req_of_not_badGates`. -/
theorem wire_in_req_of_not_badGates {p : Program signature n g} {root : Wire n g}
    {k : Fin g} (hnb : k ∉ badGates p root) (a : Fin (signature.Arity (p.lines k).op)) :
    ∃ v : Bool, ((p.lines k).wires a, v) ∈ req p root k := by
  classical
  have hS := not_bad_structure p root hnb
  have hInj : Function.Injective (p.lines k).wires := by
    intro x y hxy
    by_contra hne
    exact hS.2.2.2 x y hne hxy
  have hCardWires : (Finset.univ.image (p.lines k).wires).card = 2 := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
    rcases hS.1 with hOp | hOp <;> rw [hOp]
  have hSubWires : (req p root k).image Prod.fst ⊆ Finset.univ.image (p.lines k).wires := by
    intro w hw
    obtain ⟨key, hKey, rfl⟩ := Finset.mem_image.mp hw
    rcases Finset.mem_union.mp hKey with hL | hR
    · by_cases hg : NeedCorner p root false (.gate k, cornerValue p false (.gate k))
      · simp only [reqCorner, hg, ite_true, cornerArguments] at hL
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hL
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
      · simp [reqCorner, hg] at hL
    · by_cases hg : NeedCorner p root true (.gate k, cornerValue p true (.gate k))
      · simp only [reqCorner, hg, ite_true, cornerArguments] at hR
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hR
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
      · simp [reqCorner, hg] at hR
  have hSndVal : ∀ key ∈ req p root k, key.2 ∈ valSet p root k := by
    intro key hKey
    have hVal : Need p root (.gate k, key.2) := by
      rcases Finset.mem_union.mp hKey with hL | hR
      · by_cases hg : NeedCorner p root false (.gate k, cornerValue p false (.gate k))
        · simp only [reqCorner, hg, ite_true, cornerArguments] at hL
          have hEq := op_argStates_snd_eq (p.lines k).op hS.1 (p.lines k).wires
            (fun s => cornerValue p false ((p.lines k).wires s)) hL
          rw [← cornerValue_gate] at hEq
          exact Or.inl (hEq ▸ hg)
        · simp [reqCorner, hg] at hL
      · by_cases hg : NeedCorner p root true (.gate k, cornerValue p true (.gate k))
        · simp only [reqCorner, hg, ite_true, cornerArguments] at hR
          have hEq := op_argStates_snd_eq (p.lines k).op hS.1 (p.lines k).wires
            (fun s => cornerValue p true ((p.lines k).wires s)) hR
          rw [← cornerValue_gate] at hEq
          exact Or.inr (hEq ▸ hg)
        · simp [reqCorner, hg] at hR
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVal⟩
  have hFstGe2 : 2 ≤ ((req p root k).image Prod.fst).card := by
    by_contra hLt
    have hLe1 : ((req p root k).image Prod.fst).card ≤ 1 := by omega
    have hProd : req p root k ⊆ ((req p root k).image Prod.fst) ×ˢ (valSet p root k) := by
      intro key hKey
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨key, hKey, rfl⟩, hSndVal key hKey⟩
    have hCardLe := (Finset.card_le_card hProd).trans_eq (Finset.card_product _ _)
    have hMul : ((req p root k).image Prod.fst).card * (valSet p root k).card ≤
        1 * (valSet p root k).card := Nat.mul_le_mul_right _ hLe1
    omega
  have hEq : (req p root k).image Prod.fst = Finset.univ.image (p.lines k).wires :=
    Finset.eq_of_subset_of_card_le hSubWires (by rw [hCardWires]; exact hFstGe2)
  have hMem : (p.lines k).wires a ∈ (req p root k).image Prod.fst := by
    rw [hEq]; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  obtain ⟨key, hKey, hFst⟩ := Finset.mem_image.mp hMem
  exact ⟨key.2, hFst ▸ by cases key; exact hKey⟩
/-- Monotone-forest declaration `corner_arg_mem_reqCorner`. -/
theorem corner_arg_mem_reqCorner {p : Program signature n g} {root : Wire n g} {b : Bool}
    {k : Fin g} (hk : NeedCorner p root b (.gate k, cornerValue p b (.gate k)))
    {a : Fin (signature.Arity (p.lines k).op)}
    (ha : a ∈ selectedPins (p.lines k).op (fun s => cornerValue p b ((p.lines k).wires s))) :
    ((p.lines k).wires a, cornerValue p b ((p.lines k).wires a)) ∈ reqCorner p root b k := by
  classical
  simp only [reqCorner, hk, ite_true, cornerArguments, argumentStates]
  exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
open scoped Classical in
/-- Monotone-forest declaration `needCorner_child_of_reqCorner`. -/
theorem needCorner_child_of_reqCorner {p : Program signature n g} {root : Wire n g}
    {b : Bool}
    {k : Fin g} {w : Wire n g} {v : Bool} (hMem : (w, v) ∈ reqCorner p root b k) :
    NeedCorner p root b (w, v) := by
  by_cases hg : NeedCorner p root b (.gate k, cornerValue p b (.gate k))
  · simp only [reqCorner, hg, ite_true] at hMem
    exact NeedCorner.argument hg hMem
  · simp [reqCorner, hg] at hMem
private theorem needCorner_parent_of_ne_root {p : Program signature n g} {root : Wire n g}
    {b : Bool}
    {key : Wire n g × Bool} (h : NeedCorner p root b key) (hNe : key ≠ (root, true)) :
    ∃ p' : Fin g, key ∈ reqCorner p root b p' := by
  cases h with
  | output => exact (hNe rfl).elim
  | @argument p' hp' _ ha' =>
    exact ⟨p', by simp only [reqCorner, hp', ite_true]; exact ha'⟩
/-- Monotone-forest declaration `reqCorner_subset_req_left`. -/
theorem reqCorner_subset_req_left {p : Program signature n g} {root : Wire n g}
    {k : Fin g} :
    reqCorner p root false k ⊆ req p root k := Finset.subset_union_left
/-- Monotone-forest declaration `reqCorner_subset_req_right`. -/
theorem reqCorner_subset_req_right {p : Program signature n g} {root : Wire n g}
    {k : Fin g} :
    reqCorner p root true k ⊆ req p root k := Finset.subset_union_right
open scoped Classical in
private theorem card_selectedPins_of_not_badFlip {p : Program signature n g} {root : Wire n g}
    {k : Fin g} (hk : k ∉ badFlip p root) :
    (NeedCorner p root true (.gate k, cornerValue p true (.gate k)) →
      (selectedPins (p.lines k).op (fun s => cornerValue p true ((p.lines k).wires s))).Nonempty) ∧
    (NeedCorner p root false (.gate k, cornerValue p false (.gate k)) →
      (selectedPins (p.lines k).op
        (fun s => cornerValue p false ((p.lines k).wires s))).Nonempty) := by
  have hnb := (not_s0_s1_of_not_badFlip hk).1
  have hOp := (not_bad_structure p root hnb).1
  exact ⟨fun _ => op_selectedPins_nonempty (p.lines k).op hOp _,
    fun _ => op_selectedPins_nonempty (p.lines k).op hOp _⟩
/-! ### Cleanliness cut sets: `HasRepeat`, `EnteredByOtherBad`, `CutNode`, `cutInputs` -/
/-- Wire–value states requested at two or more distinct gates. -/
noncomputable def repeatStates (p : Program signature n g) (root : Wire n g) :
    Finset (Wire n g × Bool) := open scoped Classical in
  (allArgs p root).filter fun key =>
    2 ≤ (Finset.univ.filter fun k : Fin g => key ∈ req p root k).card
/-- Membership criterion for `repeatStates`: requested by two distinct gates `k1 ≠ k2`. -/
private theorem mem_repeatStates_of_ne {p : Program signature n g} {root : Wire n g}
    {k1 k2 : Fin g} (hne : k1 ≠ k2) {key : Wire n g × Bool}
    (h1 : key ∈ req p root k1) (h2 : key ∈ req p root k2) :
    key ∈ repeatStates p root := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨k1, Finset.mem_univ _, h1⟩, ?_⟩
  have hSub : ({k1, k2} : Finset (Fin g)) ⊆ Finset.univ.filter fun k => key ∈ req p root k := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
  simpa [hne] using Finset.card_le_card hSub
/-- Every repeated state contributes at least once to `shared p root`. -/
private theorem card_repeatStates_le_shared (p : Program signature n g) (root : Wire n g) :
    (repeatStates p root).card ≤ shared p root := by
  classical
  let count (key : Wire n g × Bool) := (Finset.univ.filter fun k : Fin g => key ∈ req p root k).card
  have hSum : ∑ key ∈ allArgs p root, count key = ∑ k : Fin g, (req p root k).card := by
    have h1 : ∑ key ∈ allArgs p root, count key =
        ∑ key ∈ allArgs p root, ∑ k : Fin g, if key ∈ req p root k then 1 else 0 := by
      refine Finset.sum_congr rfl fun key _ => ?_
      dsimp only [count]
      rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hSub : req p root k ⊆ allArgs p root :=
      Finset.subset_biUnion_of_mem _ (Finset.mem_univ k)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSub]
  have hOne : ∀ key ∈ allArgs p root, 1 ≤ count key := by
    intro key hKey
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hKey
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  have hTwo : ∀ key ∈ repeatStates p root, 2 ≤ count key :=
    fun key hKey => (Finset.mem_filter.mp hKey).2
  have hSub : repeatStates p root ⊆ allArgs p root := Finset.filter_subset _ _
  have hSplit := Finset.sum_sdiff hSub (f := count)
  have hRest : (allArgs p root \ repeatStates p root).card ≤
      ∑ key ∈ allArgs p root \ repeatStates p root, count key := by
    calc
      _ = ∑ _key ∈ allArgs p root \ repeatStates p root, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun key hKey => hOne key (Finset.mem_sdiff.mp hKey).1
  have hRep : 2 * (repeatStates p root).card ≤ ∑ key ∈ repeatStates p root, count key := by
    calc
      2 * (repeatStates p root).card = ∑ _key ∈ repeatStates p root, 2 := by
        simp [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hTwo
  have hAllCard : (repeatStates p root).card + (allArgs p root \ repeatStates p root).card =
      (allArgs p root).card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hSub
  unfold shared
  omega

open scoped Classical in
/-- Gate `k` requests a state belonging to `repeatStates p root`. -/
@[expose] def HasRepeat (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  ∃ s ∈ req p root k, s ∈ repeatStates p root
open scoped Classical in
/-- Clean dual gate `k` whose `dualChild` is a gate in `otherBad p root`. -/
@[expose] def EnteredByOtherBad (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  k ∈ goodDual p root ∧ ∃ j ∈ otherBad p root, dualChild p k = .gate j
open scoped Classical in
/-- Direct wires of `badGates p root` (the only gates allowed to omit wires from `req`). -/
@[expose] noncomputable def badGatesTargets (p : Program signature n g) (root : Wire n g) :
    Finset (Wire n g) := open scoped Classical in
  (badGates p root).biUnion fun m => Finset.univ.image (p.lines m).wires
open scoped Classical in
/-- Unused gates with opcode `.not` (arity 1, saving 1 target wire per gate). -/
@[expose] noncomputable def badNot (p : Program signature n g) (root : Wire n g) : Finset (Fin g) :=
  open scoped Classical in (badGates p root).filter fun m => (p.lines m).op = .not
open scoped Classical in
/-- Base local-anomaly gates: `otherBad` or requesting a repeated state. -/
@[expose] noncomputable def CutGate (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  otherBad p root ∪ Finset.univ.filter (HasRepeat p root)
open scoped Classical in
/-- Stop gates: `CutGate` plus gates whose wires are targeted by `badGates`. -/
@[expose] noncomputable def StopGate (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  CutGate p root ∪ Finset.univ.filter fun k => (.gate k : Wire n g) ∈ badGatesTargets p root
open scoped Classical in
/-- Full local cut condition blocking segment membership. -/
@[expose] def CutNode (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  k ∈ StopGate p root ∨ EnteredByOtherBad p root k
open scoped Classical in
/-- Cut endpoints carrying the value requested by the indicated corner. -/
@[expose] noncomputable def cornerCutNodes (p : Program signature n g) (root : Wire n g) (b :
    Bool) :
    Finset (Fin g) :=
  Finset.univ.filter fun k => CutNode p root k ∧ cornerValue p b (.gate k) = b
open scoped Classical in
/-- These are the only cut endpoints that can be used with both corner values. -/
@[expose] noncomputable def dualCutNodes (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  cornerCutNodes p root false ∩ cornerCutNodes p root true
open scoped Classical in
theorem cornerCutNodes_subset (p : Program signature n g) (root : Wire n g) (b : Bool) :
    cornerCutNodes p root b ⊆ Finset.univ.filter (CutNode p root) :=
  fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
open scoped Classical in
/-- Monotone-forest declaration `dualCutNodes_subset`. -/
theorem dualCutNodes_subset (p : Program signature n g) (root : Wire n g) :
    dualCutNodes p root ⊆ Finset.univ.filter (CutNode p root) :=
  Finset.inter_subset_left.trans (cornerCutNodes_subset p root false)
open scoped Classical in
/-- Monotone-forest declaration `card_cornerCutNodes_add`. -/
theorem card_cornerCutNodes_add (p : Program signature n g) (root : Wire n g) :
    (cornerCutNodes p root false).card + (cornerCutNodes p root true).card ≤
      (Finset.univ.filter (CutNode p root)).card + (dualCutNodes p root).card := by
  rw [← Finset.card_union_add_card_inter]
  exact Nat.add_le_add_right (Finset.card_le_card
    (Finset.union_subset (cornerCutNodes_subset p root false)
      (cornerCutNodes_subset p root true))) _
open scoped Classical in
/-- Input coordinates touched by `repeatStates` or `StopGate` wires. -/
@[expose] noncomputable def cutInputs (p : Program signature n g) (root : Wire n g) :
    Finset (Fin n) :=
  Finset.univ.filter fun i =>
    ((.input i : Wire n g), false) ∈ repeatStates p root ∨
    ((.input i : Wire n g), true) ∈ repeatStates p root ∨
    ∃ k ∈ StopGate p root, ∃ a, (p.lines k).wires a = .input i
open scoped Classical in
/-- Monotone-forest declaration `card_hasRepeat_le`. -/
theorem card_hasRepeat_le (p : Program signature n g) (root : Wire n g) :
    (Finset.univ.filter (HasRepeat p root)).card ≤ 2 * shared p root := by
  classical
  let V := Finset.univ.filter (HasRepeat p root)
  have hInter : ∀ k ∈ V, 1 ≤ (req p root k ∩ repeatStates p root).card := by
    intro k hk
    obtain ⟨s, hs1, hs2⟩ := (Finset.mem_filter.mp hk).2
    exact Finset.card_pos.mpr ⟨s, Finset.mem_inter.mpr ⟨hs1, hs2⟩⟩
  have hMul := mul_card_le_of_inter_req p root V (repeatStates p root) 1 hInter
  have hRep := card_repeatStates_le_shared p root
  rw [one_mul] at hMul
  dsimp only [V] at hMul
  omega
open scoped Classical in
/-- Monotone-forest declaration `card_enteredByOtherBad_le`. -/
theorem card_enteredByOtherBad_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (Finset.univ.filter (EnteredByOtherBad p root)).card ≤
      (otherBad p root).card + shared p root := by
  classical
  let V := Finset.univ.filter (EnteredByOtherBad p root)
  let S := (otherBad p root).image fun j : Fin g => ((.gate j : Wire n g), true)
  have hS : S.card ≤ (otherBad p root).card := Finset.card_image_le
  have hInter : ∀ k ∈ V, 1 ≤ (req p root k ∩ S).card := by
    intro k hk
    obtain ⟨hkG, j, hjB, hjD⟩ := (Finset.mem_filter.mp hk).2
    have hnb : k ∉ badGates p root :=
      (not_s0_s1_of_not_badFlip (not_badFlip_of_not_otherBad (goodDual_iff.mp hkG).2)).1
    have hDual := (goodDual_iff.mp hkG).1
    have hMem : (dualChild p k, true) ∈ req p root k := by
      rcases hDual with hDA | hDO
      · exact (dualAND_children h0 h1 hnb hDA).2.2.2.1
      · exact (dualOR_children h0 h1 hnb hDO).2.2.1
    rw [hjD] at hMem
    exact Finset.card_pos.mpr ⟨(.gate j, true),
      Finset.mem_inter.mpr ⟨hMem, Finset.mem_image.mpr ⟨j, hjB, rfl⟩⟩⟩
  have hMul := mul_card_le_of_inter_req p root V S 1 hInter
  rw [one_mul] at hMul
  dsimp only [V] at hMul
  omega
open scoped Classical in
/-- Monotone-forest declaration `card_badGatesTargets_le`. -/
theorem card_badGatesTargets_le (p : Program signature n g) (root : Wire n g) :
    (badGatesTargets p root).card ≤ 2 * (badGates p root).card := by
  classical
  calc
    (badGatesTargets p root).card ≤
        ∑ m ∈ badGates p root, (Finset.univ.image (p.lines m).wires).card := Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ badGates p root, 2 := Finset.sum_le_sum fun m _ => op_card_wires_le _ _
    _ = 2 * (badGates p root).card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
open scoped Classical in
/-- Monotone-forest declaration `card_cutGate_le_slack`. -/
theorem card_cutGate_le_slack (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (CutGate p root).card ≤ 56 * slack p root := by
  have h1' : (CutGate p root).card ≤ (otherBad p root).card +
      (Finset.univ.filter (HasRepeat p root)).card := Finset.card_union_le ..
  have hOB := card_otherBad_le_slack p root h0 h1
  have hHR := card_hasRepeat_le p root
  have hSh : shared p root ≤ slack p root := by unfold slack; omega
  omega
open scoped Classical in
/-- Monotone-forest declaration `card_stopGate_le_unused_and_shared`. -/
theorem card_stopGate_le_unused_and_shared (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (StopGate p root).card ≤ 47 * (∑ k : Fin g, unused p root k) + 56 * shared p root := by
  classical
  let gateTargets := Finset.univ.filter fun k : Fin g =>
    (.gate k : Wire n g) ∈ badGatesTargets p root
  have hInj : Function.Injective (fun k : Fin g => (.gate k : Wire n g)) :=
    fun _ _ h => by cases h; rfl
  have hSub :
      gateTargets.image (fun k : Fin g => (.gate k : Wire n g)) ⊆ badGatesTargets p root := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_filter.mp hk).2
  have hGT : gateTargets.card ≤ (badGatesTargets p root).card := by
    rw [← Finset.card_image_of_injective gateTargets hInj]
    exact Finset.card_le_card hSub
  have hU : (StopGate p root).card ≤ (CutGate p root).card + gateTargets.card :=
    Finset.card_union_le ..
  have hCG : (CutGate p root).card ≤ (otherBad p root).card +
      (Finset.univ.filter (HasRepeat p root)).card := Finset.card_union_le ..
  have hOther := card_otherBad_le_tight p root h0 h1
  have hRepeat := card_hasRepeat_le p root
  have hBT := card_badGatesTargets_le p root
  have hBG := card_badGates_le p root
  omega
open scoped Classical in
/-- Monotone-forest declaration `card_stopGate_le_56_slack`. -/
theorem card_stopGate_le_56_slack (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (StopGate p root).card ≤ 56 * slack p root := by
  have h := card_stopGate_le_unused_and_shared p root h0 h1
  unfold slack
  omega
open scoped Classical in
/-- Monotone-forest declaration `card_stopGate_le_slack`. -/
theorem card_stopGate_le_slack (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (StopGate p root).card ≤ 58 * slack p root :=
  (card_stopGate_le_56_slack p root h0 h1).trans (by omega)
open scoped Classical in
/-- Monotone-forest declaration `card_cutNode_le_slack`. -/
theorem card_cutNode_le_slack (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (Finset.univ.filter (CutNode p root)).card ≤ 113 * slack p root := by
  classical
  have hSub : Finset.univ.filter (CutNode p root) ⊆
      StopGate p root ∪ Finset.univ.filter (EnteredByOtherBad p root) := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with hS | hE
    · exact Finset.mem_union_left _ hS
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩)
  have hU := (Finset.card_le_card hSub).trans (Finset.card_union_le ..)
  have hSG := card_stopGate_le_slack p root h0 h1
  have hEB := card_enteredByOtherBad_le p root h0 h1
  have hOB := card_otherBad_le_slack p root h0 h1
  have hSh : shared p root ≤ slack p root := by unfold slack; omega
  omega
open scoped Classical in
/-- Monotone-forest declaration `card_badGatesTargets_add_badNot_le`. -/
theorem card_badGatesTargets_add_badNot_le (p : Program signature n g) (root : Wire n g) :
    (badGatesTargets p root).card + (badNot p root).card ≤ 2 * (badGates p root).card := by
  classical
  have hNotSub : badNot p root ⊆ badGates p root := Finset.filter_subset _ _
  have hSplit : (badNot p root).card + (badGates p root \ badNot p root).card =
      (badGates p root).card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hNotSub
  have hBound (m : Fin g) : (Finset.univ.image (p.lines m).wires).card ≤
      if m ∈ badNot p root then 1 else 2 := by
    by_cases hm : m ∈ badNot p root
    · simp only [hm, ite_true]
      have hOp : (p.lines m).op = .not := (Finset.mem_filter.mp hm).2
      refine Finset.card_image_le.trans ?_
      simp [hOp]
    · simp only [hm, ite_false]
      exact op_card_wires_le _ _
  have hSplitSum : (∑ m ∈ badGates p root, if m ∈ badNot p root then 1 else 2) =
      (∑ _m ∈ badNot p root, 1) + ∑ _m ∈ badGates p root \ badNot p root, 2 := by
    rw [← Finset.sum_sdiff hNotSub (f := fun m => if m ∈ badNot p root then 1 else 2), add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun m hm => by simp [hm]
    · exact Finset.sum_congr rfl fun m hm => by simp [(Finset.mem_sdiff.mp hm).2]
  have hCalc : (badGatesTargets p root).card + (badNot p root).card ≤
      ((∑ _m ∈ badNot p root, 1) + ∑ _m ∈ badGates p root \ badNot p root, 2) +
        (badNot p root).card := by
    calc
      (badGatesTargets p root).card + (badNot p root).card ≤
          (∑ m ∈ badGates p root, (Finset.univ.image (p.lines m).wires).card) +
            (badNot p root).card := add_le_add Finset.card_biUnion_le le_rfl
      _ ≤ (∑ m ∈ badGates p root, if m ∈ badNot p root then 1 else 2) + (badNot p root).card :=
        add_le_add (Finset.sum_le_sum fun m _ => hBound m) le_rfl
      _ = _ := by rw [hSplitSum]
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hCalc
  omega
open scoped Classical in
/-- Monotone-forest declaration `card_enteredByOtherBad_le_tight`. -/
theorem card_enteredByOtherBad_le_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    2 * (Finset.univ.filter (EnteredByOtherBad p root)).card ≤
      4 * (badGates p root).card + 5 * shared p root := by
  classical
  let V := Finset.univ.filter (EnteredByOtherBad p root)
  let ST := (dualOtherBad p root).image fun j : Fin g => ((.gate j : Wire n g), true)
  let SF := (dualOtherBad p root).image fun j : Fin g => ((.gate j : Wire n g), false)
  have hST : ST.card ≤ (dualOtherBad p root).card := Finset.card_image_le
  have hSF : SF.card ≤ (dualOtherBad p root).card := Finset.card_image_le
  have hST_bool : ∀ s ∈ ST, s.2 = true := fun s hs => by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs; rfl
  have hSF_bool : ∀ s ∈ SF, s.2 = false := fun s hs => by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs; rfl
  have hMemBoth : ∀ k ∈ V,
      1 ≤ (req p root k ∩ ST).card ∧ 1 ≤ (req p root k ∩ SF).card := by
    intro k hk
    obtain ⟨hkG, j, hjB, hjD⟩ := (Finset.mem_filter.mp hk).2
    have hnb : k ∉ badGates p root :=
      (not_s0_s1_of_not_badFlip (not_badFlip_of_not_otherBad (goodDual_iff.mp hkG).2)).1
    have hDual := (goodDual_iff.mp hkG).1
    have hMemT : (dualChild p k, true) ∈ req p root k := by
      rcases hDual with hDA | hDO
      · exact (dualAND_children h0 h1 hnb hDA).2.2.2.1
      · exact (dualOR_children h0 h1 hnb hDO).2.2.1
    have hMemF : (dualChild p k, false) ∈ req p root k := by
      rcases hDual with hDA | hDO
      · exact (dualAND_children h0 h1 hnb hDA).2.2.1
      · exact (dualOR_children h0 h1 hnb hDO).2.2.2.1
    have hjV0 : cornerValue p false (.gate j) = false := by
      rw [← hjD]
      rcases hDual with hDA | hDO
      · exact (dualAND_children h0 h1 hnb hDA).2.2.2.2.2.2.2.2.1
      · exact (dualOR_children h0 h1 hnb hDO).2.2.2.2.2.2.2.2.2.1
    have hjV1 : cornerValue p true (.gate j) = true := by
      rw [← hjD]
      rcases hDual with hDA | hDO
      · exact (dualAND_children h0 h1 hnb hDA).2.2.2.2.2.2.2.2.2.1
      · exact (dualOR_children h0 h1 hnb hDO).2.2.2.2.2.2.2.2.1
    have hjDualOB : j ∈ dualOtherBad p root := Finset.mem_filter.mpr ⟨hjB, hjV0, hjV1⟩
    rw [hjD] at hMemT hMemF
    exact ⟨Finset.card_pos.mpr ⟨(.gate j, true),
        Finset.mem_inter.mpr ⟨hMemT, Finset.mem_image.mpr ⟨j, hjDualOB, rfl⟩⟩⟩,
      Finset.card_pos.mpr ⟨(.gate j, false),
        Finset.mem_inter.mpr ⟨hMemF, Finset.mem_image.mpr ⟨j, hjDualOB, rfl⟩⟩⟩⟩
  have hSumT := sum_card_inter_req_le_bool p root true V ST hST_bool
  have hSumF := sum_card_inter_req_le_bool p root false V SF hSF_bool
  have hV_leT : V.card ≤ ∑ k ∈ V, (req p root k ∩ ST).card := by
    calc
      V.card = ∑ _k ∈ V, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun k hk => (hMemBoth k hk).1
  have hV_leF : V.card ≤ ∑ k ∈ V, (req p root k ∩ SF).card := by
    calc
      V.card = ∑ _k ∈ V, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun k hk => (hMemBoth k hk).2
  have hShAdd := sharedBool_add p root
  have hDualOB := card_dualOtherBad_le_tight p root h0 h1
  dsimp only [V] at hV_leT hV_leF hSumT hSumF
  omega
open scoped Classical in
/-- Monotone-forest declaration `card_stopGate_add_badNot_le_tight`. -/
theorem card_stopGate_add_badNot_le_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (StopGate p root).card + (badNot p root).card ≤
      11 * (badGates p root).card + 7 * shared p root := by
  classical
  let gateTargets := Finset.univ.filter fun k : Fin g =>
    (.gate k : Wire n g) ∈ badGatesTargets p root
  have hInj : Function.Injective (fun k : Fin g => (.gate k : Wire n g)) :=
    fun _ _ h => by cases h; rfl
  have hSub :
      gateTargets.image (fun k : Fin g => (.gate k : Wire n g)) ⊆ badGatesTargets p root := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_filter.mp hk).2
  have hGT : gateTargets.card ≤ (badGatesTargets p root).card := by
    rw [← Finset.card_image_of_injective gateTargets hInj]
    exact Finset.card_le_card hSub
  have hU : (StopGate p root).card ≤ (CutGate p root).card + gateTargets.card :=
    Finset.card_union_le ..
  have hCG : (CutGate p root).card ≤ (otherBad p root).card +
      (Finset.univ.filter (HasRepeat p root)).card := Finset.card_union_le ..
  have hOther := card_otherBad_le_tight p root h0 h1
  have hRepeat := card_hasRepeat_le p root
  have hBT := card_badGatesTargets_add_badNot_le p root
  omega
open scoped Classical in
/-- Monotone-forest declaration `card_cutNode_add_badNot_le_tight`. -/
theorem card_cutNode_add_badNot_le_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    2 * (Finset.univ.filter (CutNode p root)).card + 2 * (badNot p root).card ≤
      26 * (badGates p root).card + 19 * shared p root := by
  classical
  have hSub : Finset.univ.filter (CutNode p root) ⊆
      StopGate p root ∪ Finset.univ.filter (EnteredByOtherBad p root) := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with hS | hE
    · exact Finset.mem_union_left _ hS
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩)
  have hU := (Finset.card_le_card hSub).trans (Finset.card_union_le ..)
  have hSG := card_stopGate_add_badNot_le_tight p root h0 h1
  have hEB := card_enteredByOtherBad_le_tight p root h0 h1
  omega
open scoped Classical in
/-- A cut endpoint carrying both corner values is a dual anomaly, a repeat
reader, a target of a bad gate, or a good dual reader of an anomaly. -/
theorem card_dualCutNodes_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    2 * (dualCutNodes p root).card ≤
      12 * (badGates p root).card + 13 * shared p root := by
  let repeatedReaders := Finset.univ.filter (HasRepeat p root)
  let targets := Finset.univ.filter fun k : Fin g => (.gate k : Wire n g) ∈ badGatesTargets p root
  let entered := Finset.univ.filter (EnteredByOtherBad p root)
  have hSub : dualCutNodes p root ⊆ dualOtherBad p root ∪ repeatedReaders ∪ targets ∪ entered := by
    intro k hk
    obtain ⟨hf,ht⟩ := Finset.mem_inter.mp hk
    obtain ⟨hc,hf⟩ := (Finset.mem_filter.mp hf).2
    have ht := (Finset.mem_filter.mp ht).2.2
    rcases hc with hStop | hE
    · rcases Finset.mem_union.mp hStop with hCut | hT
      · rcases Finset.mem_union.mp hCut with hOther | hR
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hOther,hf,ht⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hR))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hT)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hE⟩)
  have hTargets : targets.card ≤ (badGatesTargets p root).card := by
    rw [← Finset.card_image_of_injective targets (f := (Wire.gate : Fin g → Wire n g))
      (fun _ _ h => Wire.gate.inj h)]
    exact Finset.card_le_card (by
      rintro _ hw
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hk).2)
  have hBound : (dualCutNodes p root).card ≤
      (dualOtherBad p root).card + repeatedReaders.card + targets.card + entered.card := by
    calc
      _ ≤ (dualOtherBad p root ∪ repeatedReaders ∪ targets ∪ entered).card :=
        Finset.card_le_card hSub
      _ ≤ _ := by
        have h1' := Finset.card_union_le (dualOtherBad p root ∪ repeatedReaders ∪ targets) entered
        have h2' := Finset.card_union_le (dualOtherBad p root ∪ repeatedReaders) targets
        have h3' := Finset.card_union_le (dualOtherBad p root) repeatedReaders
        omega
  have hDual := card_dualOtherBad_le_tight p root h0 h1
  have hRepeat : repeatedReaders.card ≤ 2 * shared p root := card_hasRepeat_le p root
  have hBadTargets := card_badGatesTargets_le p root
  have hEntered : 2 * entered.card ≤ 4 * (badGates p root).card + 5 * shared p root :=
    card_enteredByOtherBad_le_tight p root h0 h1
  omega
open scoped Classical in
/-- Monotone-forest declaration `card_cutInputs_le_slack`. -/
theorem card_cutInputs_le_slack (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (cutInputs p root).card ≤ 117 * slack p root := by
  classical
  let repIn : Finset (Fin n) := (repeatStates p root).biUnion fun s =>
    match s.1 with | .input i => {i} | .gate _ => ∅
  let stopIn : Finset (Fin n) := (StopGate p root).biUnion fun k =>
    (Finset.univ.biUnion fun a =>
      match (p.lines k).wires a with | .input i => {i} | .gate _ => ∅)
  have hSub : cutInputs p root ⊆ repIn ∪ stopIn := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with hF | hT | ⟨k, hk, a, ha⟩
    · exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨((.input i : Wire n g), false), hF, by simp⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨((.input i : Wire n g), true), hT, by simp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨k, hk, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp [ha]⟩⟩)
  have hRep : repIn.card ≤ (repeatStates p root).card := by
    calc
      repIn.card ≤ ∑ s ∈ repeatStates p root,
          (match s.1 with | .input i => ({i} : Finset (Fin n)) | .gate _ => ∅).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ repeatStates p root, 1 := by
        refine Finset.sum_le_sum fun s _ => ?_
        cases s.1 <;> simp
      _ = (repeatStates p root).card := by simp
  have hStop : stopIn.card ≤ 2 * (StopGate p root).card := by
    have hK (k : Fin g) : (Finset.univ.biUnion fun a =>
        match (p.lines k).wires a with
        | .input i => ({i} : Finset (Fin n))
        | .gate _ => ∅).card ≤ 2 := by
      calc
        _ ≤ ∑ _a : Fin (signature.Arity (p.lines k).op), 1 := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => ?_)
          cases (p.lines k).wires a <;> simp
        _ ≤ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          cases (p.lines k).op <;> simp
    calc
      stopIn.card ≤ ∑ k ∈ StopGate p root, _ := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ StopGate p root, 2 := Finset.sum_le_sum fun k _ => hK k
      _ = 2 * (StopGate p root).card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
  have hU := (Finset.card_le_card hSub).trans (Finset.card_union_le ..)
  have hRS := card_repeatStates_le_shared p root
  have hSh : shared p root ≤ slack p root := by unfold slack; omega
  have hSG := card_stopGate_le_slack p root h0 h1
  omega
open scoped Classical in
/-- Monotone-forest declaration `stopGate_not_otherBad`. -/
theorem stopGate_not_otherBad {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ StopGate p root) : k ∉ otherBad p root :=
  fun h => hk (Finset.mem_union_left _ (Finset.mem_union_left _ h))
open scoped Classical in
/-- Monotone-forest declaration `stopGate_not_hasRepeat`. -/
theorem stopGate_not_hasRepeat {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ StopGate p root) : ¬ HasRepeat p root k :=
  fun h => hk (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
open scoped Classical in
/-- Monotone-forest declaration `cutGate_not_otherBad`. -/
theorem cutGate_not_otherBad {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ CutGate p root) : k ∉ otherBad p root :=
  fun h => hk (Finset.mem_union_left _ h)
open scoped Classical in
/-- Monotone-forest declaration `cutGate_not_hasRepeat`. -/
theorem cutGate_not_hasRepeat {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ CutGate p root) : ¬ HasRepeat p root k :=
  fun h => hk (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
open scoped Classical in
/-- Monotone-forest declaration `cutGate_subset_stopGate`. -/
theorem cutGate_subset_stopGate (p : Program signature n g) (root : Wire n g) :
    CutGate p root ⊆ StopGate p root := Finset.subset_union_left
open scoped Classical in
/-- Monotone-forest declaration `not_badFlip_of_not_cutGate`. -/
theorem not_badFlip_of_not_cutGate {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ CutGate p root) : k ∉ badFlip p root :=
  not_badFlip_of_not_otherBad (cutGate_not_otherBad hk)
open scoped Classical in
/-- Monotone-forest declaration `not_badGates_of_not_cutGate`. -/
theorem not_badGates_of_not_cutGate {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ CutGate p root) : k ∉ badGates p root :=
  (not_s0_s1_of_not_badFlip (not_badFlip_of_not_cutGate hk)).1
open scoped Classical in
/-- Monotone-forest declaration `not_mem_badGatesTargets_of_not_stopGate`. -/
theorem not_mem_badGatesTargets_of_not_stopGate {p : Program signature n g} {root : Wire n g}
    {k : Fin g} (hk : k ∉ StopGate p root) : (.gate k : Wire n g) ∉ badGatesTargets p root := by
  classical
  intro hMem
  exact hk (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMem⟩))
open scoped Classical in
/-- Monotone-forest declaration `not_cutGate_of_not_cutNode`. -/
theorem not_cutGate_of_not_cutNode {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : ¬ CutNode p root k) : k ∉ CutGate p root :=
  fun h => hk (Or.inl (cutGate_subset_stopGate p root h))
open scoped Classical in
/-- Monotone-forest declaration `not_stopGate_of_not_cutNode`. -/
theorem not_stopGate_of_not_cutNode {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : ¬ CutNode p root k) : k ∉ StopGate p root :=
  fun h => hk (Or.inl h)
open scoped Classical in
/-- Monotone-forest declaration `req_unique_parent`. -/
theorem req_unique_parent {p : Program signature n g} {root : Wire n g}
    {k1 k2 : Fin g} (h1 : ¬ HasRepeat p root k1) {key : Wire n g × Bool}
    (hm1 : key ∈ req p root k1) (hm2 : key ∈ req p root k2) : k1 = k2 := by
  by_contra hne
  exact h1 ⟨key, hm1, mem_repeatStates_of_ne hne hm1 hm2⟩
/-! ### Monochromatic dual segments: `segEdge`, `SegAnc`, `segTopOR`, `segTopAND` -/
open scoped Classical in
/-- Clean monochromatic `dualChild` step inside `goodDual` avoiding `CutNode`. -/
@[expose] def segEdge (p : Program signature n g) (root : Wire n g) (k j : Fin g) : Prop :=
  k ∈ goodDual p root ∧ j ∈ goodDual p root ∧
  ¬ CutNode p root k ∧ ¬ CutNode p root j ∧
  (p.lines k).op = (p.lines j).op ∧ dualChild p k = .gate j
/-- Reflexive-transitive closure of `segEdge`. -/
@[expose] def SegAnc (p : Program signature n g) (root : Wire n g) (t k : Fin g) : Prop :=
  Relation.ReflTransGen (segEdge p root) t k
open scoped Classical in
/-- Top gates of clean monochromatic `DualOR` segments. -/
@[expose] noncomputable def segTopOR (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  (goodDual p root).filter fun k =>
    (p.lines k).op = .or ∧ ¬ CutNode p root k ∧ ¬ ∃ u, segEdge p root u k
open scoped Classical in
/-- Top gates of clean monochromatic `DualAND` segments. -/
@[expose] noncomputable def segTopAND (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  (goodDual p root).filter fun k =>
    (p.lines k).op = .and ∧ ¬ CutNode p root k ∧ ¬ ∃ u, segEdge p root u k
/-- Monotone-forest declaration `segEdge_lt`. -/
theorem segEdge_lt {p : Program signature n g} {root : Wire n g} {k j : Fin g}
    (h : segEdge p root k j) : j.val < k.val := by
  have hnb := (not_s0_s1_of_not_badFlip (not_badFlip_of_not_otherBad (goodDual_iff.mp h.1).2)).1
  have hOp : (p.lines k).op = .and ∨ (p.lines k).op = .or := (not_bad_structure p root hnb).1
  have hPre := dualChild_precedes (p := p) (k := k) hOp
  rw [h.2.2.2.2.2] at hPre
  simpa only [Wire.toNat_gate, Nat.add_lt_add_iff_left] using hPre
/-- Monotone-forest declaration `dualAND_reqCorner_sideChild`. -/
theorem dualAND_reqCorner_sideChild {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hnb : k ∉ badGates p root) (hDA : IsDualAND p root k) :
    (sideChild p k, true) ∈ reqCorner p root true k := by
  have hC := dualAND_children h0 h1 hnb hDA
  rcases Finset.mem_union.mp hC.2.2.2.2.1 with hF | hT
  · rw [hC.2.1, Finset.mem_singleton] at hF
    exact False.elim (by cases congrArg Prod.snd hF)
  · exact hT
/-- Monotone-forest declaration `dualOR_reqCorner_sideChild`. -/
theorem dualOR_reqCorner_sideChild {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hnb : k ∉ badGates p root) (hDO : IsDualOR p root k) :
    (sideChild p k, false) ∈ reqCorner p root false k := by
  have hC := dualOR_children h0 h1 hnb hDO
  rcases Finset.mem_union.mp hC.2.2.2.2.1 with hF | hT
  · exact hF
  · rw [hC.2.1, Finset.mem_singleton] at hT
    exact False.elim (by cases congrArg Prod.snd hT)
/-- Monotone-forest declaration `segEdge_req_dualChild`. -/
theorem segEdge_req_dualChild {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : k ∈ goodDual p root) :
    (dualChild p k, false) ∈ reqCorner p root false k ∧
      (dualChild p k, true) ∈ reqCorner p root true k := by
  have hnb := (not_s0_s1_of_not_badFlip (not_badFlip_of_not_otherBad (goodDual_iff.mp hk).2)).1
  rcases (goodDual_iff.mp hk).1 with hDA | hDO
  · have hC := dualAND_children h0 h1 hnb hDA
    have hM0 : (dualChild p k, false) ∈ reqCorner p root false k := by
      rw [hC.2.1]; exact Finset.mem_singleton_self _
    have hM1 : (dualChild p k, true) ∈ reqCorner p root true k := by
      rcases Finset.mem_union.mp hC.2.2.2.1 with hF | hT
      · rw [hC.2.1, Finset.mem_singleton] at hF
        exact False.elim (by cases congrArg Prod.snd hF)
      · exact hT
    exact ⟨hM0, hM1⟩
  · have hC := dualOR_children h0 h1 hnb hDO
    have hM1 : (dualChild p k, true) ∈ reqCorner p root true k := by
      rw [hC.2.1]; exact Finset.mem_singleton_self _
    have hM0 : (dualChild p k, false) ∈ reqCorner p root false k := by
      rcases Finset.mem_union.mp hC.2.2.2.1 with hF | hT
      · exact hF
      · rw [hC.2.1, Finset.mem_singleton] at hT
        exact False.elim (by cases congrArg Prod.snd hT)
    exact ⟨hM0, hM1⟩
/-- Monotone-forest declaration `segEdge_unique_parent`. -/
theorem segEdge_unique_parent {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k1 k2 j : Fin g} (h1E : segEdge p root k1 j) (h2E : segEdge p root k2 j) : k1 = k2 := by
  have hMem1 : ((.gate j : Wire n g), true) ∈ req p root k1 :=
    Finset.mem_union_right _ (h1E.2.2.2.2.2 ▸ (segEdge_req_dualChild h0 h1 h1E.1).2)
  have hMem2 : ((.gate j : Wire n g), true) ∈ req p root k2 :=
    Finset.mem_union_right _ (h2E.2.2.2.2.2 ▸ (segEdge_req_dualChild h0 h1 h2E.1).2)
  exact req_unique_parent (stopGate_not_hasRepeat (not_stopGate_of_not_cutNode h1E.2.2.1))
    hMem1 hMem2
/-- Monotone-forest declaration `segAnc_lt_or_eq`. -/
theorem segAnc_lt_or_eq {p : Program signature n g} {root : Wire n g} {t k : Fin g}
    (h : SegAnc p root t k) : k.val ≤ t.val := by
  induction h with
  | refl => exact le_rfl
  | tail _ hEdge ih => exact (segEdge_lt hEdge).le.trans ih
open scoped Classical in
/-- Monotone-forest declaration `segAnc_goodDual`. -/
theorem segAnc_goodDual {p : Program signature n g} {root : Wire n g} {t k : Fin g}
    (hT : t ∈ goodDual p root ∧ ¬ CutNode p root t) (h : SegAnc p root t k) :
    k ∈ goodDual p root ∧ ¬ CutNode p root k ∧ (p.lines t).op = (p.lines k).op := by
  induction h with
  | refl => exact ⟨hT.1, hT.2, rfl⟩
  | tail _ hEdge ih => exact ⟨hEdge.2.1, hEdge.2.2.2.1, ih.2.2.trans hEdge.2.2.2.2.1⟩
open scoped Classical in
private theorem exists_segTop_anc_aux (p : Program signature n g) (root : Wire n g) :
    ∀ d : ℕ, ∀ k : Fin g, g - k.val ≤ d → k ∈ goodDual p root → ¬ CutNode p root k →
      ∃ t : Fin g, (t ∈ segTopOR p root ∨ t ∈ segTopAND p root) ∧ SegAnc p root t k := by
  intro d
  induction d with
  | zero =>
    intro k hk _ _
    have : k.val < g := k.isLt
    omega
  | succ d ih =>
    intro k hk hkG hkC
    classical
    by_cases hParent : ∃ u, segEdge p root u k
    · obtain ⟨u, hu⟩ := hParent
      have hLt := segEdge_lt hu
      have huDist : g - u.val ≤ d := by
        have hltg : u.val < g := u.isLt
        omega
      obtain ⟨t, htMem, htAnc⟩ := ih u huDist hu.1 hu.2.2.1
      exact ⟨t, htMem, Relation.ReflTransGen.tail htAnc hu⟩
    · refine ⟨k, ?_, Relation.ReflTransGen.refl⟩
      have hnb := (not_s0_s1_of_not_badFlip (not_badFlip_of_not_otherBad (goodDual_iff.mp hkG).2)).1
      rcases (not_bad_structure p root hnb).1 with hOp | hOp
      · exact Or.inr (Finset.mem_filter.mpr ⟨hkG, hOp, hkC, hParent⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hkG, hOp, hkC, hParent⟩)
open scoped Classical in
/-- Monotone-forest declaration `exists_segTop_anc`. -/
theorem exists_segTop_anc {p : Program signature n g} {root : Wire n g}
    {k : Fin g} (hkG : k ∈ goodDual p root) (hkC : ¬ CutNode p root k) :
    ∃ t : Fin g, (t ∈ segTopOR p root ∨ t ∈ segTopAND p root) ∧ SegAnc p root t k :=
  exists_segTop_anc_aux p root (g - k.val) k le_rfl hkG hkC
/-- Monotone-forest declaration `segTop_anc_unique`. -/
theorem segTop_anc_unique {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {t1 t2 k : Fin g}
    (ht1 : t1 ∈ segTopOR p root ∨ t1 ∈ segTopAND p root)
    (ht2 : t2 ∈ segTopOR p root ∨ t2 ∈ segTopAND p root)
    (h1A : SegAnc p root t1 k) (h2A : SegAnc p root t2 k) : t1 = t2 := by
  classical
  have hNoPar : ∀ t, t ∈ segTopOR p root ∨ t ∈ segTopAND p root → ¬ ∃ u, segEdge p root u t := by
    intro t ht
    rcases ht with hO | hA
    · exact (Finset.mem_filter.mp hO).2.2.2
    · exact (Finset.mem_filter.mp hA).2.2.2
  have h : ∀ a k, SegAnc p root a k → ∀ b, SegAnc p root b k →
      (¬ ∃ u, segEdge p root u a) → (¬ ∃ u, segEdge p root u b) → a = b := by
    intro a k ha
    induction ha with
    | refl =>
      intro b hb hna _
      rcases Relation.ReflTransGen.cases_tail hb with rfl | ⟨c, _, hc⟩
      · rfl
      · exact (hna ⟨c, hc⟩).elim
    | @tail u v _ huv ih =>
      intro b hb hna hnb
      rcases Relation.ReflTransGen.cases_tail hb with rfl | ⟨u2, hu2b, hu2v⟩
      · exact (hnb ⟨u, huv⟩).elim
      · have hEq : u = u2 := segEdge_unique_parent h0 h1 huv hu2v
        subst hEq
        exact ih b hu2b hna hnb
  exact h t1 k h1A t2 h2A (hNoPar t1 ht1) (hNoPar t2 ht2)
open scoped Classical in
/-- Monotone-forest declaration `segTopOR_goodDual`. -/
theorem segTopOR_goodDual {p : Program signature n g} {root : Wire n g} {t : Fin g}
    (ht : t ∈ segTopOR p root) :
    t ∈ goodDual p root ∧ IsDualOR p root t ∧ ¬ CutNode p root t ∧ ¬ ∃ u, segEdge p root u t := by
  classical
  obtain ⟨htG, hOp, hC, hN⟩ := Finset.mem_filter.mp ht
  have hD : IsDualOR p root t := by
    rcases (goodDual_iff.mp htG).1 with hA | hO
    · exfalso; rw [hA.1] at hOp; cases hOp
    · exact hO
  exact ⟨htG, hD, hC, hN⟩
open scoped Classical in
/-- Monotone-forest declaration `segTopAND_goodDual`. -/
theorem segTopAND_goodDual {p : Program signature n g} {root : Wire n g} {t : Fin g}
    (ht : t ∈ segTopAND p root) :
    t ∈ goodDual p root ∧ IsDualAND p root t ∧ ¬ CutNode p root t ∧ ¬ ∃ u, segEdge p root u t := by
  classical
  obtain ⟨htG, hOp, hC, hN⟩ := Finset.mem_filter.mp ht
  have hD : IsDualAND p root t := by
    rcases (goodDual_iff.mp htG).1 with hA | hO
    · exact hA
    · exfalso; rw [hO.1] at hOp; cases hOp
  exact ⟨htG, hD, hC, hN⟩
/-! ### Corner-bypassing demand predicates `AltNeed1` and `AltNeed0` -/
/-- Alternate `1`-corner demand replacing `DualOR` children in `S` with `sideChild`. -/
inductive AltNeed1 (p : Program signature n g) (root : Wire n g) (S : Finset (Fin g)) :
    Wire n g → Prop where
  | output : AltNeed1 p root S root
  | branchS {k : Fin g} (hk : AltNeed1 p root S (.gate k)) (hkS : k ∈ S) :
      AltNeed1 p root S (sideChild p k)
  | branchRest {k : Fin g} (hk : AltNeed1 p root S (.gate k)) (hkS : k ∉ S)
      {a : Fin (signature.Arity (p.lines k).op)}
      (ha : a ∈ selectedPins (p.lines k).op (fun s => cornerValue p true ((p.lines k).wires s))) :
      AltNeed1 p root S ((p.lines k).wires a)
/-- Alternate `0`-corner demand replacing `DualAND` children in `S` with `sideChild`. -/
inductive AltNeed0 (p : Program signature n g) (root : Wire n g) (S : Finset (Fin g)) :
    Wire n g → Prop where
  | output : AltNeed0 p root S root
  | branchS {k : Fin g} (hk : AltNeed0 p root S (.gate k)) (hkS : k ∈ S) :
      AltNeed0 p root S (sideChild p k)
  | branchRest {k : Fin g} (hk : AltNeed0 p root S (.gate k)) (hkS : k ∉ S)
      {a : Fin (signature.Arity (p.lines k).op)}
      (ha : a ∈ selectedPins (p.lines k).op (fun s => cornerValue p false ((p.lines k).wires s))) :
      AltNeed0 p root S ((p.lines k).wires a)
open scoped Classical in
/-- Inputs forced to `true` along `AltNeed1 p root S`. -/
@[expose] noncomputable def altNeed1Inputs (p : Program signature n g) (root : Wire n g)
    (S : Finset (Fin g)) :
    Finset (Fin n) := open scoped Classical in
  Finset.univ.filter fun i => AltNeed1 p root S (.input i)
open scoped Classical in
/-- Inputs forced to `false` along `AltNeed0 p root S`. -/
@[expose] noncomputable def altNeed0Inputs (p : Program signature n g) (root : Wire n g)
    (S : Finset (Fin g)) :
    Finset (Fin n) := open scoped Classical in
  Finset.univ.filter fun i => AltNeed0 p root S (.input i)
open scoped Classical in
/-- Monotone-forest declaration `altNeed1_sound`. -/
theorem altNeed1_sound (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (S : Finset (Fin g)) (hS : ∀ k ∈ S, k ∈ goodDual p root ∧ (p.lines k).op = .or)
    (y : BitString n) (hAgree : ∀ i ∈ altNeed1Inputs p root S, y i = true) :
    p.trace interpretation y root = true := by
  classical
  have hTrace : ∀ w, AltNeed1 p root S w → p.trace interpretation y w = cornerValue p true w := by
    intro w
    refine p.wire_induction (P := fun w => AltNeed1 p root S w →
      p.trace interpretation y w = cornerValue p true w) ?_ ?_ w
    · intro i hi
      rw [cornerValue_input]
      exact hAgree i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    · intro k ih hk
      by_cases hkS : k ∈ S
      · obtain ⟨hkG, hOp⟩ := hS k hkS
        have hDOR : IsDualOR p root k := by
          rcases (goodDual_iff.mp hkG).1 with hA | hO
          · exfalso; rw [hA.1] at hOp; cases hOp
          · exact hO
        have hSideT : cornerValue p true (sideChild p k) = true :=
          ((goodDual_sideChild_val h0 h1 hkG).1 hDOR).2
        have hGateT : cornerValue p true (.gate k) = true :=
          (needCorner_eq_cornerValue h1 hDOR.2.2).symm
        obtain ⟨a, ha⟩ := sideChild_is_wire (p := p) (k := k) (Or.inr hOp)
        have hChildAlt : AltNeed1 p root S ((p.lines k).wires a) := by
          rw [ha]; exact AltNeed1.branchS hk hkS
        have hChildVal : p.trace interpretation y ((p.lines k).wires a) = true := by
          rw [ih a hChildAlt, ha, hSideT]
        rw [p.trace_gate, hGateT]
        exact op_or_eq_true (p.lines k).op hOp (p.lines k).wires _ hChildVal
      · rw [p.trace_gate, cornerValue_gate]
        apply agrees_of_selectedPins
        intro a ha
        exact ih a (AltNeed1.branchRest hk hkS ha)
  exact (hTrace root AltNeed1.output).trans h1
open scoped Classical in
/-- Monotone-forest declaration `altNeed0_sound`. -/
theorem altNeed0_sound (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (S : Finset (Fin g)) (hS : ∀ k ∈ S, k ∈ goodDual p root ∧ (p.lines k).op = .and)
    (y : BitString n) (hAgree : ∀ i ∈ altNeed0Inputs p root S, y i = false) :
    p.trace interpretation y root = true := by
  classical
  have hTrace : ∀ w, AltNeed0 p root S w → p.trace interpretation y w = cornerValue p false w := by
    intro w
    refine p.wire_induction (P := fun w => AltNeed0 p root S w →
      p.trace interpretation y w = cornerValue p false w) ?_ ?_ w
    · intro i hi
      rw [cornerValue_input]
      exact hAgree i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    · intro k ih hk
      by_cases hkS : k ∈ S
      · obtain ⟨hkG, hOp⟩ := hS k hkS
        have hDAND : IsDualAND p root k := by
          rcases (goodDual_iff.mp hkG).1 with hA | hO
          · exact hA
          · exfalso; rw [hO.1] at hOp; cases hOp
        have hSideF : cornerValue p false (sideChild p k) = false :=
          ((goodDual_sideChild_val h0 h1 hkG).2 hDAND).1
        have hGateF : cornerValue p false (.gate k) = false :=
          (needCorner_eq_cornerValue h0 hDAND.2.1).symm
        obtain ⟨a, ha⟩ := sideChild_is_wire (p := p) (k := k) (Or.inl hOp)
        have hChildAlt : AltNeed0 p root S ((p.lines k).wires a) := by
          rw [ha]; exact AltNeed0.branchS hk hkS
        have hChildVal : p.trace interpretation y ((p.lines k).wires a) = false := by
          rw [ih a hChildAlt, ha, hSideF]
        rw [p.trace_gate, hGateF]
        exact op_and_eq_false (p.lines k).op hOp (p.lines k).wires _ hChildVal
      · rw [p.trace_gate, cornerValue_gate]
        apply agrees_of_selectedPins
        intro a ha
        exact ih a (AltNeed0.branchRest hk hkS ha)
  exact (hTrace root AltNeed0.output).trans h0
open scoped Classical in
/-- Outside-`NeedCorner 1` gates visited by `AltNeed1`. -/
@[expose] noncomputable def H1 (p : Program signature n g) (root : Wire n g) (S : Finset (Fin g)) :
    Finset (Fin g) := open scoped Classical in
  Finset.univ.filter fun k =>
    AltNeed1 p root S (.gate k) ∧ ¬ NeedCorner p root true (.gate k, cornerValue p true (.gate k))
open scoped Classical in
/-- Outside-`NeedCorner 0` gates visited by `AltNeed0`. -/
@[expose] noncomputable def H0 (p : Program signature n g) (root : Wire n g) (S : Finset (Fin g)) :
    Finset (Fin g) := open scoped Classical in
  Finset.univ.filter fun k =>
    AltNeed0 p root S (.gate k) ∧ ¬ NeedCorner p root false (.gate k, cornerValue p false (.gate k))
open scoped Classical in
/-- Frontier wires where `AltNeed1` re-enters `NeedCorner 1` from `S` or `H1`. -/
@[expose] noncomputable def Boundary1 (p : Program signature n g) (root : Wire n g) (S :
    Finset (Fin g)) :
    Finset (Wire n g) := open scoped Classical in
  Finset.univ.filter fun w =>
    NeedCorner p root true (w, cornerValue p true w) ∧
      ((∃ t ∈ S, AltNeed1 p root S (.gate t) ∧ sideChild p t = w) ∨
       ∃ k ∈ H1 p root S, k ∉ S ∧
         ∃ a ∈ selectedPins (p.lines k).op (fun s => cornerValue p true ((p.lines k).wires s)),
           (p.lines k).wires a = w)
open scoped Classical in
/-- Frontier wires where `AltNeed0` re-enters `NeedCorner 0` from `S` or `H0`. -/
@[expose] noncomputable def Boundary0 (p : Program signature n g) (root : Wire n g) (S :
    Finset (Fin g)) :
    Finset (Wire n g) := open scoped Classical in
  Finset.univ.filter fun w =>
    NeedCorner p root false (w, cornerValue p false w) ∧
      ((∃ t ∈ S, AltNeed0 p root S (.gate t) ∧ sideChild p t = w) ∨
       ∃ k ∈ H0 p root S, k ∉ S ∧
         ∃ a ∈ selectedPins (p.lines k).op (fun s => cornerValue p false ((p.lines k).wires s)),
           (p.lines k).wires a = w)
open scoped Classical in
private theorem h1_branch_in_badFlip_or_Z1 {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {S : Finset (Fin g)} {k : Fin g} (hk : k ∈ H1 p root S)
    (hDeg : ¬ (¬ ((p.lines k).op = .and ∧ cornerValue p true (.gate k) = true) ∧
      ¬ ((p.lines k).op = .or ∧ cornerValue p true (.gate k) = false))) :
    k ∈ badFlip p root ∪ Z1 p root := by
  classical
  have hNotN1 : ¬ NeedCorner p root true (.gate k, cornerValue p true (.gate k)) :=
    (Finset.mem_filter.mp hk).2.2
  by_cases hbf : k ∈ badFlip p root
  · exact Finset.mem_union_left _ hbf
  · apply Finset.mem_union_right
    rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
    · exact (hNotN1 ((needCorner_eq_cornerValue h1 hDA.2.2).symm ▸ hDA.2.2)).elim
    · exact (hNotN1 ((needCorner_eq_cornerValue h1 hDO.2.2).symm ▸ hDO.2.2)).elim
    · exact (hNotN1 ((needCorner_eq_cornerValue h1 hPA.2.2).symm ▸ hPA.2.2)).elim
    · have hV : cornerValue p true (.gate k) = false := by
        by_contra hNotF
        have hT : cornerValue p true (.gate k) = true := Bool.eq_true_of_not_eq_false hNotF
        apply hDeg
        refine ⟨?_, ?_⟩
        · intro hC; rw [hPO.1] at hC; cases hC.1
        · intro hC; rw [hT] at hC; cases hC.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPO.2.1, hV⟩
open scoped Classical in
private theorem h0_branch_in_badFlip_or_Z0 {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {S : Finset (Fin g)} {k : Fin g} (hk : k ∈ H0 p root S)
    (hDeg : ¬ (¬ ((p.lines k).op = .and ∧ cornerValue p false (.gate k) = true) ∧
      ¬ ((p.lines k).op = .or ∧ cornerValue p false (.gate k) = false))) :
    k ∈ badFlip p root ∪ Z0 p root := by
  classical
  have hNotN0 : ¬ NeedCorner p root false (.gate k, cornerValue p false (.gate k)) :=
    (Finset.mem_filter.mp hk).2.2
  by_cases hbf : k ∈ badFlip p root
  · exact Finset.mem_union_left _ hbf
  · apply Finset.mem_union_right
    rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
    · exact (hNotN0 ((needCorner_eq_cornerValue h0 hDA.2.1).symm ▸ hDA.2.1)).elim
    · exact (hNotN0 ((needCorner_eq_cornerValue h0 hDO.2.1).symm ▸ hDO.2.1)).elim
    · have hV : cornerValue p false (.gate k) = true := by
        by_contra hNotT
        have hF : cornerValue p false (.gate k) = false := Bool.eq_false_iff.mpr hNotT
        apply hDeg
        refine ⟨?_, ?_⟩
        · intro hC; rw [hF] at hC; cases hC.2
        · intro hC; rw [hPA.1] at hC; cases hC.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPA.2.2, hV⟩
    · exact (hNotN0 ((needCorner_eq_cornerValue h0 hPO.2.1).symm ▸ hPO.2.1)).elim
open scoped Classical in
/-- Monotone-forest declaration `altNeed1_leaf_and_boundary_card`. -/
theorem altNeed1_leaf_and_boundary_card (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (S : Finset (Fin g)) :
    (altNeed1Inputs p root S \ needInputs p root true).card + (Boundary1 p root S).card ≤
      (S.filter fun t => AltNeed1 p root S (.gate t)).card +
        (H1 p root S ∩ (badFlip p root ∪ Z1 p root)).card := by
  classical
  let sHit := S.filter fun t => AltNeed1 p root S (.gate t)
  let leafExtra := altNeed1Inputs p root S \ needInputs p root true
  let outS : Finset (Wire n g) := sHit.image (sideChild p)
  let outH (k : Fin g) : Finset (Wire n g) :=
    if k ∈ S then {sideChild p k}
    else (selectedPins (p.lines k).op (fun s => cornerValue p true ((p.lines k).wires s))).image
      (p.lines k).wires
  let target : Finset (Wire n g) :=
    (H1 p root S).image Wire.gate ∪ Boundary1 p root S ∪ leafExtra.image Wire.input
  have hSub : target ⊆ outS ∪ (H1 p root S).biUnion outH := by
    intro w hw
    have hEntry : ∀ u : Wire n g, AltNeed1 p root S u →
        ¬ NeedCorner p root true (u, cornerValue p true u) →
          u ∈ outS ∪ (H1 p root S).biUnion outH := by
      intro u hu hnu
      cases hu with
      | output => exact (hnu (h1.symm ▸ NeedCorner.output)).elim
      | @branchS t ht htS =>
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨htS, ht⟩, rfl⟩)
      | @branchRest k hk hkS a ha =>
        have hkNotNeed1 : ¬ NeedCorner p root true (.gate k, cornerValue p true (.gate k)) := by
          intro hkN1
          exact hnu (needCorner_child_of_reqCorner (corner_arg_mem_reqCorner hkN1 ha))
        have hkH1 : k ∈ H1 p root S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hkNotNeed1⟩
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨k, hkH1, by
            simp only [outH, hkS, ↓reduceIte, Finset.mem_image]
            exact ⟨a, ha, rfl⟩⟩)
    rcases Finset.mem_union.mp hw with hL | hLeaf
    · rcases Finset.mem_union.mp hL with hGate | hBnd
      · obtain ⟨k, hkH1, rfl⟩ := Finset.mem_image.mp hGate
        obtain ⟨_, hkAlt, hkNN1⟩ := Finset.mem_filter.mp hkH1
        exact hEntry (.gate k) hkAlt hkNN1
      · obtain ⟨hN1, hDisj⟩ := (Finset.mem_filter.mp hBnd).2
        rcases hDisj with ⟨t, htS, htAlt, rfl⟩ | ⟨k, hkH1, hkNS, a, ha, rfl⟩
        · exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨htS, htAlt⟩, rfl⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨k, hkH1, by
            simp only [outH, hkNS, ↓reduceIte, Finset.mem_image]
            exact ⟨a, ha, rfl⟩⟩)
    · obtain ⟨i, hiEx, rfl⟩ := Finset.mem_image.mp hLeaf
      obtain ⟨hiAlt, hiNN⟩ := Finset.mem_sdiff.mp hiEx
      have hiA : AltNeed1 p root S (.input i) := (Finset.mem_filter.mp hiAlt).2
      have hiN1 : ¬ NeedCorner p root true (.input i, true) :=
        fun hN => hiNN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩)
      exact hEntry (.input i) hiA hiN1
  have hDisj1 : Disjoint ((H1 p root S).image Wire.gate) (Boundary1 p root S) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw1
    exact (Finset.mem_filter.mp hk).2.2 (Finset.mem_filter.mp hw2).2.1
  have hDisj2 : Disjoint ((H1 p root S).image Wire.gate ∪ Boundary1 p root S)
      (leafExtra.image Wire.input) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨i, hiEx, rfl⟩ := Finset.mem_image.mp hw2
    rcases Finset.mem_union.mp hw1 with hG | hB
    · obtain ⟨k, _, hEq⟩ := Finset.mem_image.mp hG; cases hEq
    · have hN1 := (Finset.mem_filter.mp hB).2.1
      rw [cornerValue_input] at hN1
      exact (Finset.mem_sdiff.mp hiEx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN1⟩)
  have hTargetCard :
      target.card = (H1 p root S).card + (Boundary1 p root S).card + leafExtra.card := by
    dsimp only [target]
    rw [Finset.card_union_of_disjoint hDisj2, Finset.card_union_of_disjoint hDisj1,
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
  have hOutHCard (k : Fin g) (hk : k ∈ H1 p root S) :
      (outH k).card ≤ 1 + if k ∈ badFlip p root ∪ Z1 p root then 1 else 0 := by
    dsimp only [outH]
    by_cases hkS : k ∈ S
    · simp [hkS]
    · simp only [hkS, ite_false]
      have hImgLe : ((selectedPins (p.lines k).op _).image (p.lines k).wires).card ≤
          (selectedPins (p.lines k).op (fun s => cornerValue p true ((p.lines k).wires s))).card :=
        Finset.card_image_le
      by_cases hDeg : ¬ ((p.lines k).op = .and ∧ cornerValue p true (.gate k) = true) ∧
          ¬ ((p.lines k).op = .or ∧ cornerValue p true (.gate k) = false)
      · have hDeg' : ¬ ((p.lines k).op = .and ∧
              interpretation (p.lines k).op
                (fun s => cornerValue p true ((p.lines k).wires s)) = true) ∧
            ¬ ((p.lines k).op = .or ∧
              interpretation (p.lines k).op
                (fun s => cornerValue p true ((p.lines k).wires s)) = false) := by
          simpa [← cornerValue_gate] using hDeg
        have hLe1 := op_selectedPins_card_le_one (p.lines k).op _ hDeg'
        exact hImgLe.trans (hLe1.trans (Nat.le_add_right 1 _))
      · have hkBZ := h1_branch_in_badFlip_or_Z1 h0 h1 hk hDeg
        have hLe2 := op_selectedPins_card_le (p.lines k).op
          (fun s => cornerValue p true ((p.lines k).wires s))
        split_ifs
        exact hImgLe.trans hLe2
  have hRhsCard : (outS ∪ (H1 p root S).biUnion outH).card ≤
      sHit.card + (H1 p root S).card + (H1 p root S ∩ (badFlip p root ∪ Z1 p root)).card := by
    have hU := Finset.card_union_le outS ((H1 p root S).biUnion outH)
    have hS1 : outS.card ≤ sHit.card := Finset.card_image_le
    have hB1 : ((H1 p root S).biUnion outH).card ≤ ∑ k ∈ H1 p root S, (outH k).card :=
      Finset.card_biUnion_le
    have hSum : ∑ k ∈ H1 p root S, (outH k).card ≤
        (H1 p root S).card + (H1 p root S ∩ (badFlip p root ∪ Z1 p root)).card := by
      calc
        ∑ k ∈ H1 p root S, (outH k).card ≤
            ∑ k ∈ H1 p root S, (1 + if k ∈ badFlip p root ∪ Z1 p root then 1 else 0) :=
          Finset.sum_le_sum hOutHCard
        _ = (∑ _k ∈ H1 p root S, 1) +
            ∑ k ∈ H1 p root S, (if k ∈ badFlip p root ∪ Z1 p root then 1 else 0) :=
          Finset.sum_add_distrib
        _ = (H1 p root S).card + (H1 p root S ∩ (badFlip p root ∪ Z1 p root)).card := by
          congr 1
          · simp
          · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.filter_mem_eq_inter]
    omega
  have hLe := (Finset.card_le_card hSub).trans hRhsCard
  rw [hTargetCard] at hLe
  dsimp only [sHit, leafExtra] at hLe
  omega
open scoped Classical in
/-- Monotone-forest declaration `altNeed0_leaf_and_boundary_card`. -/
theorem altNeed0_leaf_and_boundary_card (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (S : Finset (Fin g)) :
    (altNeed0Inputs p root S \ needInputs p root false).card + (Boundary0 p root S).card ≤
      (S.filter fun t => AltNeed0 p root S (.gate t)).card +
        (H0 p root S ∩ (badFlip p root ∪ Z0 p root)).card := by
  classical
  let sHit := S.filter fun t => AltNeed0 p root S (.gate t)
  let leafExtra := altNeed0Inputs p root S \ needInputs p root false
  let outS : Finset (Wire n g) := sHit.image (sideChild p)
  let outH (k : Fin g) : Finset (Wire n g) :=
    if k ∈ S then {sideChild p k}
    else (selectedPins (p.lines k).op (fun s => cornerValue p false ((p.lines k).wires s))).image
      (p.lines k).wires
  let target : Finset (Wire n g) :=
    (H0 p root S).image Wire.gate ∪ Boundary0 p root S ∪ leafExtra.image Wire.input
  have hSub : target ⊆ outS ∪ (H0 p root S).biUnion outH := by
    intro w hw
    have hEntry : ∀ u : Wire n g, AltNeed0 p root S u →
        ¬ NeedCorner p root false (u, cornerValue p false u) →
          u ∈ outS ∪ (H0 p root S).biUnion outH := by
      intro u hu hnu
      cases hu with
      | output => exact (hnu (h0.symm ▸ NeedCorner.output)).elim
      | @branchS t ht htS =>
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨htS, ht⟩, rfl⟩)
      | @branchRest k hk hkS a ha =>
        have hkNotNeed0 : ¬ NeedCorner p root false (.gate k, cornerValue p false (.gate k)) := by
          intro hkN0
          exact hnu (needCorner_child_of_reqCorner (corner_arg_mem_reqCorner hkN0 ha))
        have hkH0 : k ∈ H0 p root S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hkNotNeed0⟩
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨k, hkH0, by
            simp only [outH, hkS, ↓reduceIte, Finset.mem_image]
            exact ⟨a, ha, rfl⟩⟩)
    rcases Finset.mem_union.mp hw with hL | hLeaf
    · rcases Finset.mem_union.mp hL with hGate | hBnd
      · obtain ⟨k, hkH0, rfl⟩ := Finset.mem_image.mp hGate
        obtain ⟨_, hkAlt, hkNN0⟩ := Finset.mem_filter.mp hkH0
        exact hEntry (.gate k) hkAlt hkNN0
      · obtain ⟨hN0, hDisj⟩ := (Finset.mem_filter.mp hBnd).2
        rcases hDisj with ⟨t, htS, htAlt, rfl⟩ | ⟨k, hkH0, hkNS, a, ha, rfl⟩
        · exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨htS, htAlt⟩, rfl⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨k, hkH0, by
            simp only [outH, hkNS, ↓reduceIte, Finset.mem_image]
            exact ⟨a, ha, rfl⟩⟩)
    · obtain ⟨i, hiEx, rfl⟩ := Finset.mem_image.mp hLeaf
      obtain ⟨hiAlt, hiNN⟩ := Finset.mem_sdiff.mp hiEx
      have hiA : AltNeed0 p root S (.input i) := (Finset.mem_filter.mp hiAlt).2
      have hiN0 : ¬ NeedCorner p root false (.input i, false) :=
        fun hN => hiNN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩)
      exact hEntry (.input i) hiA hiN0
  have hDisj1 : Disjoint ((H0 p root S).image Wire.gate) (Boundary0 p root S) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw1
    exact (Finset.mem_filter.mp hk).2.2 (Finset.mem_filter.mp hw2).2.1
  have hDisj2 : Disjoint ((H0 p root S).image Wire.gate ∪ Boundary0 p root S)
      (leafExtra.image Wire.input) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨i, hiEx, rfl⟩ := Finset.mem_image.mp hw2
    rcases Finset.mem_union.mp hw1 with hG | hB
    · obtain ⟨k, _, hEq⟩ := Finset.mem_image.mp hG; cases hEq
    · have hN0 := (Finset.mem_filter.mp hB).2.1
      rw [cornerValue_input] at hN0
      exact (Finset.mem_sdiff.mp hiEx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN0⟩)
  have hTargetCard :
      target.card = (H0 p root S).card + (Boundary0 p root S).card + leafExtra.card := by
    dsimp only [target]
    rw [Finset.card_union_of_disjoint hDisj2, Finset.card_union_of_disjoint hDisj1,
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
  have hOutHCard (k : Fin g) (hk : k ∈ H0 p root S) :
      (outH k).card ≤ 1 + if k ∈ badFlip p root ∪ Z0 p root then 1 else 0 := by
    dsimp only [outH]
    by_cases hkS : k ∈ S
    · simp [hkS]
    · simp only [hkS, ite_false]
      have hImgLe : ((selectedPins (p.lines k).op _).image (p.lines k).wires).card ≤
          (selectedPins (p.lines k).op (fun s => cornerValue p false ((p.lines k).wires s))).card :=
        Finset.card_image_le
      by_cases hDeg : ¬ ((p.lines k).op = .and ∧ cornerValue p false (.gate k) = true) ∧
          ¬ ((p.lines k).op = .or ∧ cornerValue p false (.gate k) = false)
      · have hDeg' : ¬ ((p.lines k).op = .and ∧
              interpretation (p.lines k).op
                (fun s => cornerValue p false ((p.lines k).wires s)) = true) ∧
            ¬ ((p.lines k).op = .or ∧
              interpretation (p.lines k).op
                (fun s => cornerValue p false ((p.lines k).wires s)) = false) := by
          simpa [← cornerValue_gate] using hDeg
        have hLe1 := op_selectedPins_card_le_one (p.lines k).op _ hDeg'
        exact hImgLe.trans (hLe1.trans (Nat.le_add_right 1 _))
      · have hkBZ := h0_branch_in_badFlip_or_Z0 h0 h1 hk hDeg
        have hLe2 := op_selectedPins_card_le (p.lines k).op
          (fun s => cornerValue p false ((p.lines k).wires s))
        split_ifs
        exact hImgLe.trans hLe2
  have hRhsCard : (outS ∪ (H0 p root S).biUnion outH).card ≤
      sHit.card + (H0 p root S).card + (H0 p root S ∩ (badFlip p root ∪ Z0 p root)).card := by
    have hU := Finset.card_union_le outS ((H0 p root S).biUnion outH)
    have hS1 : outS.card ≤ sHit.card := Finset.card_image_le
    have hB1 : ((H0 p root S).biUnion outH).card ≤ ∑ k ∈ H0 p root S, (outH k).card :=
      Finset.card_biUnion_le
    have hSum : ∑ k ∈ H0 p root S, (outH k).card ≤
        (H0 p root S).card + (H0 p root S ∩ (badFlip p root ∪ Z0 p root)).card := by
      calc
        ∑ k ∈ H0 p root S, (outH k).card ≤
            ∑ k ∈ H0 p root S, (1 + if k ∈ badFlip p root ∪ Z0 p root then 1 else 0) :=
          Finset.sum_le_sum hOutHCard
        _ = (∑ _k ∈ H0 p root S, 1) +
            ∑ k ∈ H0 p root S, (if k ∈ badFlip p root ∪ Z0 p root then 1 else 0) :=
          Finset.sum_add_distrib
        _ = (H0 p root S).card + (H0 p root S ∩ (badFlip p root ∪ Z0 p root)).card := by
          congr 1
          · simp
          · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.filter_mem_eq_inter]
    omega
  have hLe := (Finset.card_le_card hSub).trans hRhsCard
  rw [hTargetCard] at hLe
  dsimp only [sHit, leafExtra] at hLe
  omega
open scoped Classical in
/-- Monotone-forest declaration `altNeed1_extra_inputs_card`. -/
theorem altNeed1_extra_inputs_card (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (S : Finset (Fin g)) :
    (altNeed1Inputs p root S \ needInputs p root true).card ≤
      S.card + 3 * (badFlip p root).card + shared p root := by
  have h := altNeed1_leaf_and_boundary_card p root h0 h1 S
  have hS : (S.filter fun t => AltNeed1 p root S (.gate t)).card ≤ S.card :=
    Finset.card_filter_le _ _
  have hI : (H1 p root S ∩ (badFlip p root ∪ Z1 p root)).card ≤ (badFlip p root ∪ Z1 p root).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hU : (badFlip p root ∪ Z1 p root).card ≤ (badFlip p root).card + (Z1 p root).card :=
    Finset.card_union_le ..
  have hZ := card_Z1_le p root h0 h1
  omega
open scoped Classical in
/-- Monotone-forest declaration `altNeed0_extra_inputs_card`. -/
theorem altNeed0_extra_inputs_card (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (S : Finset (Fin g)) :
    (altNeed0Inputs p root S \ needInputs p root false).card ≤
      S.card + 3 * (badFlip p root).card + shared p root := by
  have h := altNeed0_leaf_and_boundary_card p root h0 h1 S
  have hS : (S.filter fun t => AltNeed0 p root S (.gate t)).card ≤ S.card :=
    Finset.card_filter_le _ _
  have hI : (H0 p root S ∩ (badFlip p root ∪ Z0 p root)).card ≤ (badFlip p root ∪ Z0 p root).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hU : (badFlip p root ∪ Z0 p root).card ≤ (badFlip p root).card + (Z0 p root).card :=
    Finset.card_union_le ..
  have hZ := card_Z0_le p root h0 h1
  omega
/-! ### ReachesCut sets (`PureH0Bad`, `PureH1Bad`) and dual-chain bounds -/
/-- Wire reaches a `CutGate` along unselected `true`-corner edges. -/
inductive ReachesCut1 (p : Program signature n g) (root : Wire n g) : Wire n g → Prop where
  | hit {k : Fin g} (hk : k ∈ CutGate p root) : ReachesCut1 p root (.gate k)
  | step {k : Fin g} (hNotNeed1 : ¬ NeedCorner p root true (.gate k, cornerValue p true (.gate k)))
      (hNotCut : k ∉ CutGate p root)
      {a : Fin (signature.Arity (p.lines k).op)}
      (ha : a ∈ selectedPins (p.lines k).op (fun s => cornerValue p true ((p.lines k).wires s)))
      (hChild : ReachesCut1 p root ((p.lines k).wires a)) : ReachesCut1 p root (.gate k)
/-- Wire reaches a `CutGate` along unselected `false`-corner edges. -/
inductive ReachesCut0 (p : Program signature n g) (root : Wire n g) : Wire n g → Prop where
  | hit {k : Fin g} (hk : k ∈ CutGate p root) : ReachesCut0 p root (.gate k)
  | step {k : Fin g}
      (hNotNeed0 : ¬ NeedCorner p root false (.gate k, cornerValue p false (.gate k)))
      (hNotCut : k ∉ CutGate p root)
      {a : Fin (signature.Arity (p.lines k).op)}
      (ha : a ∈ selectedPins (p.lines k).op (fun s => cornerValue p false ((p.lines k).wires s)))
      (hChild : ReachesCut0 p root ((p.lines k).wires a)) : ReachesCut0 p root (.gate k)
/-- Unique monotone dual-zero path from cut gate `m` of length `d`. -/
inductive CleanZeroPath (p : Program signature n g) (root : Wire n g) (m : Fin g) :
    ℕ → Wire n g → Prop where
  | base (hm : m ∈ CutGate p root) : CleanZeroPath p root m 0 (.gate m)
  | step {d : ℕ} {k : Fin g} {w : Wire n g}
      (hNotNeed1 : ¬ NeedCorner p root true (.gate k, cornerValue p true (.gate k)))
      (hNotCut : k ∉ CutGate p root)
      (hMem0 : (w, false) ∈ reqCorner p root false k)
      (hPrev : CleanZeroPath p root m d w) : CleanZeroPath p root m (d + 1) (.gate k)
/-- Unique monotone dual-one path from cut gate `m` of length `d`. -/
inductive CleanOnePath (p : Program signature n g) (root : Wire n g) (m : Fin g) :
    ℕ → Wire n g → Prop where
  | base (hm : m ∈ CutGate p root) : CleanOnePath p root m 0 (.gate m)
  | step {d : ℕ} {k : Fin g} {w : Wire n g}
      (hNotNeed0 : ¬ NeedCorner p root false (.gate k, cornerValue p false (.gate k)))
      (hNotCut : k ∉ CutGate p root)
      (hMem1 : (w, true) ∈ reqCorner p root true k)
      (hPrev : CleanOnePath p root m d w) : CleanOnePath p root m (d + 1) (.gate k)
private theorem reachesCut1_to_cleanZeroPath {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {w : Wire n g} (h : ReachesCut1 p root w) :
    ∃ m d, CleanZeroPath p root m d w := by
  induction h with
  | @hit k hk => exact ⟨k, 0, CleanZeroPath.base hk⟩
  | @step k hNotN1 hNotC a _ _ ih =>
    obtain ⟨m, d, hd⟩ := ih
    have hbf := not_badFlip_of_not_cutGate hNotC
    have hPure : IsPureOR0 p root k := by
      rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
      · exact (hNotN1 ((needCorner_eq_cornerValue h1 hDA.2.2).symm ▸ hDA.2.2)).elim
      · exact (hNotN1 ((needCorner_eq_cornerValue h1 hDO.2.2).symm ▸ hDO.2.2)).elim
      · exact (hNotN1 ((needCorner_eq_cornerValue h1 hPA.2.2).symm ▸ hPA.2.2)).elim
      · exact hPO
    have hnb := (not_s0_s1_of_not_badFlip hbf).1
    have hMem0 : ((p.lines k).wires a, false) ∈ reqCorner p root false k :=
      (pureOR0_children h0 hnb hPure a).1
    exact ⟨m, d + 1, CleanZeroPath.step hNotN1 hNotC hMem0 hd⟩
private theorem reachesCut0_to_cleanOnePath {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {w : Wire n g} (h : ReachesCut0 p root w) :
    ∃ m d, CleanOnePath p root m d w := by
  induction h with
  | @hit k hk => exact ⟨k, 0, CleanOnePath.base hk⟩
  | @step k hNotN0 hNotC a _ _ ih =>
    obtain ⟨m, d, hd⟩ := ih
    have hbf := not_badFlip_of_not_cutGate hNotC
    have hPure : IsPureAND1 p root k := by
      rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
      · exact (hNotN0 ((needCorner_eq_cornerValue h0 hDA.2.1).symm ▸ hDA.2.1)).elim
      · exact (hNotN0 ((needCorner_eq_cornerValue h0 hDO.2.1).symm ▸ hDO.2.1)).elim
      · exact hPA
      · exact (hNotN0 ((needCorner_eq_cornerValue h0 hPO.2.1).symm ▸ hPO.2.1)).elim
    have hnb := (not_s0_s1_of_not_badFlip hbf).1
    have hMem1 : ((p.lines k).wires a, true) ∈ reqCorner p root true k :=
      (pureAND1_children h1 hnb hPure a).1
    exact ⟨m, d + 1, CleanOnePath.step hNotN0 hNotC hMem1 hd⟩
private theorem cleanZeroPath_unique {p : Program signature n g} {root : Wire n g} {m : Fin g} :
    ∀ d {w1 w2}, CleanZeroPath p root m d w1 → CleanZeroPath p root m d w2 → w1 = w2 := by
  intro d
  induction d with
  | zero =>
    intro w1 w2 h1 h2
    cases h1; cases h2; rfl
  | succ d ih =>
    intro w1 w2 h1 h2
    cases h1 with
    | @step _ k1 u1 _ hk1 hr1 hp1 =>
      cases h2 with
      | @step _ k2 u2 _ _ hr2 hp2 =>
        have hu : u1 = u2 := ih hp1 hp2
        subst hu
        have hEq : k1 = k2 := req_unique_parent (cutGate_not_hasRepeat hk1)
          (Finset.mem_union_left _ hr1) (Finset.mem_union_left _ hr2)
        subst hEq; rfl
private theorem cleanOnePath_unique {p : Program signature n g} {root : Wire n g} {m : Fin g} :
    ∀ d {w1 w2}, CleanOnePath p root m d w1 → CleanOnePath p root m d w2 → w1 = w2 := by
  intro d
  induction d with
  | zero =>
    intro w1 w2 h1 h2
    cases h1; cases h2; rfl
  | succ d ih =>
    intro w1 w2 h1 h2
    cases h1 with
    | @step _ k1 u1 _ hk1 hr1 hp1 =>
      cases h2 with
      | @step _ k2 u2 _ _ hr2 hp2 =>
        have hu : u1 = u2 := ih hp1 hp2
        subst hu
        have hEq : k1 = k2 := req_unique_parent (cutGate_not_hasRepeat hk1)
          (Finset.mem_union_right _ hr1) (Finset.mem_union_right _ hr2)
        subst hEq; rfl
open scoped Classical in
/-- Segment-top `.or` gates whose side child reaches `CutGate` on corner `1`. -/
@[expose] noncomputable def PureH0Bad (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  (segTopOR p root).filter fun t => ReachesCut1 p root (sideChild p t)
open scoped Classical in
/-- Segment-top `.and` gates whose side child reaches `CutGate` on corner `0`. -/
@[expose] noncomputable def PureH1Bad (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  (segTopAND p root).filter fun t => ReachesCut0 p root (sideChild p t)
private theorem cleanZeroPath_base_need {p : Program signature n g} {root : Wire n g}
    {m : Fin g} : ∀ {d : ℕ} {w : Wire n g},
    CleanZeroPath p root m d w → NeedCorner p root false (w, false) →
    NeedCorner p root false (.gate m, false)
  | _, _, .base _, hw => hw
  | _, _, .step _ _ hMem0 hPrev, _ =>
    cleanZeroPath_base_need hPrev (needCorner_child_of_reqCorner hMem0)
private theorem cleanOnePath_base_need {p : Program signature n g} {root : Wire n g}
    {m : Fin g} : ∀ {d : ℕ} {w : Wire n g},
    CleanOnePath p root m d w → NeedCorner p root true (w, true) →
    NeedCorner p root true (.gate m, true)
  | _, _, .base _, hw => hw
  | _, _, .step _ _ hMem1 hPrev, _ =>
    cleanOnePath_base_need hPrev (needCorner_child_of_reqCorner hMem1)
open scoped Classical in
/-- Monotone-forest declaration `card_pureH0Bad_le_sdiff_S0`. -/
theorem card_pureH0Bad_le_sdiff_S0 (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (PureH0Bad p root).card ≤ (CutGate p root \ S0 p root).card := by
  classical
  have hEx : ∀ t ∈ PureH0Bad p root,
      ∃ m d, m ∈ CutGate p root \ S0 p root ∧ CleanZeroPath p root m d (sideChild p t) := by
    intro t ht
    obtain ⟨m, d, hd⟩ := reachesCut1_to_cleanZeroPath h0 h1 (Finset.mem_filter.mp ht).2
    have hCutMem : ∀ {d0} {w0}, CleanZeroPath p root m d0 w0 → m ∈ CutGate p root := by
      intro d0 w0 hw0
      induction hw0 with
      | base h => exact h
      | step _ _ _ _ ih => exact ih
    have htG := segTopOR_goodDual (Finset.mem_filter.mp ht).1
    have hnb := (not_s0_s1_of_not_badFlip
      (not_badFlip_of_not_otherBad (goodDual_iff.mp htG.1).2)).1
    have hmNeed : NeedCorner p root false (.gate m, false) :=
      cleanZeroPath_base_need hd (dualOR_children h0 h1 hnb htG.2.1).2.2.2.2.2.2.2.1
    have hmNotS0 : m ∉ S0 p root := fun hmS0 => by
      have hF := (needCorner_eq_cornerValue h0 hmNeed).symm
      have hT := (needCorner_eq_cornerValue h0 (Finset.mem_filter.mp hmS0).2).symm
      rw [hF] at hT; cases hT
    exact ⟨m, d, Finset.mem_sdiff.mpr ⟨hCutMem hd, hmNotS0⟩, hd⟩
  choose mOf hmProp using fun t (ht : t ∈ PureH0Bad p root) => hEx t ht
  let mFun (t : Fin g) : Fin g := if ht : t ∈ PureH0Bad p root then mOf t ht else t
  have hmFun {t} (ht : t ∈ PureH0Bad p root) : mFun t = mOf t ht := by
    simp only [mFun]
    split_ifs
    rfl
  refine Finset.card_le_card_of_injOn mFun
    (fun t ht => by rw [hmFun ht]; obtain ⟨_, hm, _⟩ := hmProp t ht; exact hm) ?_
  intro t1 ht1 t2 ht2 hEq
  have hEq' : mOf t1 ht1 = mOf t2 ht2 := by
    rwa [hmFun ht1, hmFun ht2] at hEq
  obtain ⟨d1, _, hd1⟩ := hmProp t1 ht1
  obtain ⟨d2, _, hd2⟩ := hmProp t2 ht2
  rw [← hEq'] at hd2
  have hMain : ∀ dA dB (a b : Fin g), a ∈ segTopOR p root → b ∈ segTopOR p root →
      CleanZeroPath p root (mOf t1 ht1) dA (sideChild p a) →
      CleanZeroPath p root (mOf t1 ht1) dB (sideChild p b) →
      dA ≤ dB → a = b := by
    intro dA dB a b ha hb hPA hPB hle
    have haG := segTopOR_goodDual ha
    have hbG := segTopOR_goodDual hb
    have haNotC : a ∉ CutGate p root := not_cutGate_of_not_cutNode haG.2.2.1
    have haSide : (sideChild p a, false) ∈ reqCorner p root false a := by
      have hnb :=
        (not_s0_s1_of_not_badFlip (not_badFlip_of_not_otherBad (goodDual_iff.mp haG.1).2)).1
      exact dualOR_reqCorner_sideChild h0 h1 hnb haG.2.1
    have hbSide : (sideChild p b, false) ∈ reqCorner p root false b := by
      have hnb :=
        (not_s0_s1_of_not_badFlip (not_badFlip_of_not_otherBad (goodDual_iff.mp hbG.1).2)).1
      exact dualOR_reqCorner_sideChild h0 h1 hnb hbG.2.1
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exfalso
      have hStep : ∀ {m dSub} {z : Wire n g}, CleanZeroPath p root m dSub z →
          ∀ dTarget, dTarget < dSub →
          ∃ k w, ¬ NeedCorner p root true (.gate k, cornerValue p true (.gate k)) ∧
            (w, false) ∈ reqCorner p root false k ∧ CleanZeroPath p root m dTarget w := by
        intro m dSub z hz
        induction hz with
        | base _ => intro _ hLt; omega
        | @step d k w hkN _ hkR hkP ih =>
          intro dTarget hLt
          by_cases hEqD : dTarget = d
          · subst hEqD; exact ⟨k, w, hkN, hkR, hkP⟩
          · exact ih dTarget (by omega)
      obtain ⟨k, w, hkN, hkR, hwP⟩ := hStep hPB dA hlt
      have hwEq : w = sideChild p a := cleanZeroPath_unique dA hwP hPA
      rw [hwEq] at hkR
      have hEqKa : a = k := req_unique_parent (cutGate_not_hasRepeat haNotC)
        (reqCorner_subset_req_left haSide) (reqCorner_subset_req_left hkR)
      subst hEqKa
      have hVal := (needCorner_eq_cornerValue h1 haG.2.1.2.2).symm
      exact hkN (hVal.symm ▸ haG.2.1.2.2)
    · subst heq
      have hwEq : sideChild p a = sideChild p b := cleanZeroPath_unique dA hPA hPB
      rw [hwEq] at haSide
      exact req_unique_parent (cutGate_not_hasRepeat haNotC)
        (reqCorner_subset_req_left haSide) (reqCorner_subset_req_left hbSide)
  by_cases hle : d1 ≤ d2
  · exact hMain d1 d2 t1 t2 (Finset.mem_filter.mp ht1).1 (Finset.mem_filter.mp ht2).1 hd1 hd2 hle
  · exact (hMain d2 d1 t2 t1 (Finset.mem_filter.mp ht2).1 (Finset.mem_filter.mp ht1).1
      hd2 hd1 (Nat.le_of_not_ge hle)).symm
open scoped Classical in
/-- Monotone-forest declaration `card_pureH0Bad_le`. -/
theorem card_pureH0Bad_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (PureH0Bad p root).card ≤ (CutGate p root).card :=
  (card_pureH0Bad_le_sdiff_S0 p root h0 h1).trans (Finset.card_le_card Finset.sdiff_subset)
open scoped Classical in
/-- Monotone-forest declaration `card_pureH1Bad_le_sdiff_S1`. -/
theorem card_pureH1Bad_le_sdiff_S1 (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (PureH1Bad p root).card ≤ (CutGate p root \ S1 p root).card := by
  classical
  have hEx : ∀ t ∈ PureH1Bad p root,
      ∃ m d, m ∈ CutGate p root \ S1 p root ∧ CleanOnePath p root m d (sideChild p t) := by
    intro t ht
    obtain ⟨m, d, hd⟩ := reachesCut0_to_cleanOnePath h0 h1 (Finset.mem_filter.mp ht).2
    have hCutMem : ∀ {d0} {w0}, CleanOnePath p root m d0 w0 → m ∈ CutGate p root := by
      intro d0 w0 hw0
      induction hw0 with
      | base h => exact h
      | step _ _ _ _ ih => exact ih
    have htG := segTopAND_goodDual (Finset.mem_filter.mp ht).1
    have hnb := (not_s0_s1_of_not_badFlip
      (not_badFlip_of_not_otherBad (goodDual_iff.mp htG.1).2)).1
    have hmNeed : NeedCorner p root true (.gate m, true) :=
      cleanOnePath_base_need hd (dualAND_children h0 h1 hnb htG.2.1).2.2.2.2.2.2.2.1
    have hmNotS1 : m ∉ S1 p root := fun hmS1 => by
      have hT := (needCorner_eq_cornerValue h1 hmNeed).symm
      have hF := (needCorner_eq_cornerValue h1 (Finset.mem_filter.mp hmS1).2).symm
      rw [hT] at hF; cases hF
    exact ⟨m, d, Finset.mem_sdiff.mpr ⟨hCutMem hd, hmNotS1⟩, hd⟩
  choose mOf hmProp using fun t (ht : t ∈ PureH1Bad p root) => hEx t ht
  let mFun (t : Fin g) : Fin g := if ht : t ∈ PureH1Bad p root then mOf t ht else t
  have hmFun {t} (ht : t ∈ PureH1Bad p root) : mFun t = mOf t ht := by
    simp only [mFun]
    split_ifs
    rfl
  refine Finset.card_le_card_of_injOn mFun
    (fun t ht => by rw [hmFun ht]; obtain ⟨_, hm, _⟩ := hmProp t ht; exact hm) ?_
  intro t1 ht1 t2 ht2 hEq
  have hEq' : mOf t1 ht1 = mOf t2 ht2 := by
    rwa [hmFun ht1, hmFun ht2] at hEq
  obtain ⟨d1, _, hd1⟩ := hmProp t1 ht1
  obtain ⟨d2, _, hd2⟩ := hmProp t2 ht2
  rw [← hEq'] at hd2
  have hMain : ∀ dA dB (a b : Fin g), a ∈ segTopAND p root → b ∈ segTopAND p root →
      CleanOnePath p root (mOf t1 ht1) dA (sideChild p a) →
      CleanOnePath p root (mOf t1 ht1) dB (sideChild p b) →
      dA ≤ dB → a = b := by
    intro dA dB a b ha hb hPA hPB hle
    have haG := segTopAND_goodDual ha
    have hbG := segTopAND_goodDual hb
    have haNotC : a ∉ CutGate p root := not_cutGate_of_not_cutNode haG.2.2.1
    have haSide : (sideChild p a, true) ∈ reqCorner p root true a := by
      have hnb :=
        (not_s0_s1_of_not_badFlip (not_badFlip_of_not_otherBad (goodDual_iff.mp haG.1).2)).1
      exact dualAND_reqCorner_sideChild h0 h1 hnb haG.2.1
    have hbSide : (sideChild p b, true) ∈ reqCorner p root true b := by
      have hnb :=
        (not_s0_s1_of_not_badFlip (not_badFlip_of_not_otherBad (goodDual_iff.mp hbG.1).2)).1
      exact dualAND_reqCorner_sideChild h0 h1 hnb hbG.2.1
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exfalso
      have hStep : ∀ {m dSub} {z : Wire n g}, CleanOnePath p root m dSub z →
          ∀ dTarget, dTarget < dSub →
          ∃ k w, ¬ NeedCorner p root false (.gate k, cornerValue p false (.gate k)) ∧
            (w, true) ∈ reqCorner p root true k ∧ CleanOnePath p root m dTarget w := by
        intro m dSub z hz
        induction hz with
        | base _ => intro _ hLt; omega
        | @step d k w hkN _ hkR hkP ih =>
          intro dTarget hLt
          by_cases hEqD : dTarget = d
          · subst hEqD; exact ⟨k, w, hkN, hkR, hkP⟩
          · exact ih dTarget (by omega)
      obtain ⟨k, w, hkN, hkR, hwP⟩ := hStep hPB dA hlt
      have hwEq : w = sideChild p a := cleanOnePath_unique dA hwP hPA
      rw [hwEq] at hkR
      have hEqKa : a = k := req_unique_parent (cutGate_not_hasRepeat haNotC)
        (reqCorner_subset_req_right haSide) (reqCorner_subset_req_right hkR)
      subst hEqKa
      have hVal := (needCorner_eq_cornerValue h0 haG.2.1.2.1).symm
      exact hkN (hVal.symm ▸ haG.2.1.2.1)
    · subst heq
      have hwEq : sideChild p a = sideChild p b := cleanOnePath_unique dA hPA hPB
      rw [hwEq] at haSide
      exact req_unique_parent (cutGate_not_hasRepeat haNotC)
        (reqCorner_subset_req_right haSide) (reqCorner_subset_req_right hbSide)
  by_cases hle : d1 ≤ d2
  · exact hMain d1 d2 t1 t2 (Finset.mem_filter.mp ht1).1 (Finset.mem_filter.mp ht2).1 hd1 hd2 hle
  · exact (hMain d2 d1 t2 t1 (Finset.mem_filter.mp ht2).1 (Finset.mem_filter.mp ht1).1
      hd2 hd1 (Nat.le_of_not_ge hle)).symm
open scoped Classical in
/-- Monotone-forest declaration `card_pureH1Bad_le`. -/
theorem card_pureH1Bad_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (PureH1Bad p root).card ≤ (CutGate p root).card :=
  (card_pureH1Bad_le_sdiff_S1 p root h0 h1).trans (Finset.card_le_card Finset.sdiff_subset)
open scoped Classical in
/-- Monotone-forest declaration `card_pureH0Bad_add_pureH1Bad_le_tight`. -/
theorem card_pureH0Bad_add_pureH1Bad_le_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (PureH0Bad p root).card + (PureH1Bad p root).card ≤
      10 * (badGates p root).card + 11 * shared p root := by
  classical
  have hSub0 : CutGate p root \ S0 p root ⊆
      (otherBad p root \ S0 p root) ∪ Finset.univ.filter (HasRepeat p root) := by
    intro k hk
    obtain ⟨hkC, hns0⟩ := Finset.mem_sdiff.mp hk
    rcases Finset.mem_union.mp hkC with hOB | hR
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hOB, hns0⟩)
    · exact Finset.mem_union_right _ hR
  have hSub1 : CutGate p root \ S1 p root ⊆
      (otherBad p root \ S1 p root) ∪ Finset.univ.filter (HasRepeat p root) := by
    intro k hk
    obtain ⟨hkC, hns1⟩ := Finset.mem_sdiff.mp hk
    rcases Finset.mem_union.mp hkC with hOB | hR
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hOB, hns1⟩)
    · exact Finset.mem_union_right _ hR
  have hP0 := (card_pureH0Bad_le_sdiff_S0 p root h0 h1).trans
    ((Finset.card_le_card hSub0).trans (Finset.card_union_le ..))
  have hP1 := (card_pureH1Bad_le_sdiff_S1 p root h0 h1).trans
    ((Finset.card_le_card hSub1).trans (Finset.card_union_le ..))
  have hOB := card_otherBad_sdiff_S0_add_S1_le_tight p root h0 h1
  have hHR := card_hasRepeat_le p root
  omega
open scoped Classical in
/-- Monotone-forest declaration `h1_disjoint_cutGate`. -/
theorem h1_disjoint_cutGate {p : Program signature n g} {root : Wire n g}
    (h1 : cornerValue p true root = true) :
    ∀ {w}, AltNeed1 p root (segTopOR p root \ PureH0Bad p root) w →
      ¬ NeedCorner p root true (w, cornerValue p true w) → ¬ ReachesCut1 p root w := by
  intro w hw hNotN1 hReach
  induction hw with
  | output => exact hNotN1 (h1.symm ▸ NeedCorner.output)
  | @branchS k _ hkS =>
    have hkNotBad := (Finset.mem_sdiff.mp hkS).2
    exact hkNotBad (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hkS).1, hReach⟩)
  | @branchRest k _ _ a ha ih =>
    have hkNotN1 : ¬ NeedCorner p root true (.gate k, cornerValue p true (.gate k)) := by
      intro hkN1
      exact hNotN1 (needCorner_child_of_reqCorner (corner_arg_mem_reqCorner hkN1 ha))
    have hkNotCut : k ∉ CutGate p root :=
      fun hkC => (ih hkNotN1) (ReachesCut1.hit hkC)
    exact (ih hkNotN1) (ReachesCut1.step hkNotN1 hkNotCut ha hReach)
open scoped Classical in
/-- Monotone-forest declaration `h0_disjoint_cutGate`. -/
theorem h0_disjoint_cutGate {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) :
    ∀ {w}, AltNeed0 p root (segTopAND p root \ PureH1Bad p root) w →
      ¬ NeedCorner p root false (w, cornerValue p false w) → ¬ ReachesCut0 p root w := by
  intro w hw hNotN0 hReach
  induction hw with
  | output => exact hNotN0 (h0.symm ▸ NeedCorner.output)
  | @branchS k _ hkS =>
    have hkNotBad := (Finset.mem_sdiff.mp hkS).2
    exact hkNotBad (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hkS).1, hReach⟩)
  | @branchRest k _ _ a ha ih =>
    have hkNotN0 : ¬ NeedCorner p root false (.gate k, cornerValue p false (.gate k)) := by
      intro hkN0
      exact hNotN0 (needCorner_child_of_reqCorner (corner_arg_mem_reqCorner hkN0 ha))
    have hkNotCut : k ∉ CutGate p root :=
      fun hkC => (ih hkNotN0) (ReachesCut0.hit hkC)
    exact (ih hkNotN0) (ReachesCut0.step hkNotN0 hkNotCut ha hReach)
/-- Strictly below `S` along clean `goodDual` `dualChild` edges. -/
inductive BelowDualChain (p : Program signature n g) (root : Wire n g) (S : Finset (Fin g)) :
    Wire n g → Prop where
  | direct {t : Fin g} (ht : t ∈ S) : BelowDualChain p root S (dualChild p t)
  | step {k : Fin g} (hkPrev : BelowDualChain p root S (.gate k))
      (hkG : k ∈ goodDual p root) (hkC : ¬ CutNode p root k) :
      BelowDualChain p root S (dualChild p k)
open scoped Classical in
/-- Monotone-forest declaration `altNeed1_avoids_belowDualChain`. -/
theorem altNeed1_avoids_belowDualChain {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (hS : ∀ t ∈ segTopOR p root \ PureH0Bad p root, t ∈ segTopOR p root)
    {w : Wire n g} (hw : AltNeed1 p root (segTopOR p root \ PureH0Bad p root) w) :
    ¬ BelowDualChain p root (segTopOR p root \ PureH0Bad p root) w := by
  let S := segTopOR p root \ PureH0Bad p root
  have hParent : ∀ u, BelowDualChain p root S u →
      ∃ g0 : Fin g, g0 ∈ goodDual p root ∧ ¬ CutNode p root g0 ∧
        dualChild p g0 = u ∧ (g0 ∈ S ∨ BelowDualChain p root S (.gate g0)) := by
    intro u hu
    cases hu with
    | @direct t ht =>
      have htG := segTopOR_goodDual (hS t ht)
      exact ⟨t, htG.1, htG.2.2.1, rfl, Or.inl ht⟩
    | @step k hkPrev hkG hkC =>
      exact ⟨k, hkG, hkC, rfl, Or.inr hkPrev⟩
  have hDualVals : ∀ u, BelowDualChain p root S u →
      NeedCorner p root false (u, false) ∧ NeedCorner p root true (u, true) ∧
      cornerValue p false u = false ∧ cornerValue p true u = true := by
    intro u hu
    obtain ⟨g0, hgG, _, rfl, _⟩ := hParent u hu
    have hnb := (not_s0_s1_of_not_badFlip (not_badFlip_of_not_otherBad (goodDual_iff.mp hgG).2)).1
    rcases (goodDual_iff.mp hgG).1 with hDA | hDO
    · have hC := dualAND_children h0 h1 hnb hDA
      exact ⟨hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.1⟩
    · have hC := dualOR_children h0 h1 hnb hDO
      exact ⟨hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1⟩
  induction hw with
  | output =>
    intro hB
    have hF := (hDualVals root hB).2.2.1
    rw [h0] at hF
    cases hF
  | @branchS k _ hkS ih =>
    intro hB
    obtain ⟨g0, hgG, _, hEq, hgKind⟩ := hParent (sideChild p k) hB
    have hkG' := segTopOR_goodDual (hS k hkS)
    have hnb :=
      (not_s0_s1_of_not_badFlip (not_badFlip_of_not_otherBad (goodDual_iff.mp hkG'.1).2)).1
    have hkSide : (sideChild p k, false) ∈ reqCorner p root false k :=
      dualOR_reqCorner_sideChild h0 h1 hnb hkG'.2.1
    have hkNotR : ¬ HasRepeat p root k :=
      stopGate_not_hasRepeat (not_stopGate_of_not_cutNode hkG'.2.2.1)
    have hgReq := hEq ▸ (segEdge_req_dualChild h0 h1 hgG).1
    have hEqKg : k = g0 := req_unique_parent hkNotR
      (reqCorner_subset_req_left hkSide) (reqCorner_subset_req_left hgReq)
    subst hEqKg
    rcases hgKind with _ | hPrev
    · exact (dualChild_ne_sideChild hnb) hEq
    · exact ih hPrev
  | @branchRest k hk hkS a ha ih =>
    intro hB
    obtain ⟨g0, hgG, hgC, hEq, hgKind⟩ := hParent ((p.lines k).wires a) hB
    have hgNotR : ¬ HasRepeat p root g0 :=
      stopGate_not_hasRepeat (not_stopGate_of_not_cutNode hgC)
    by_cases hkN1 : NeedCorner p root true (.gate k, cornerValue p true (.gate k))
    · have hkR1 := corner_arg_mem_reqCorner hkN1 ha
      have hv : cornerValue p true ((p.lines k).wires a) = true := (hDualVals _ hB).2.2.2
      rw [hv] at hkR1
      have hgR1 := hEq ▸ (segEdge_req_dualChild h0 h1 hgG).2
      have hEqKg : g0 = k := req_unique_parent hgNotR
        (reqCorner_subset_req_right hgR1) (reqCorner_subset_req_right hkR1)
      subst hEqKg
      rcases hgKind with hkInS | hPrev
      · exact hkS hkInS
      · exact ih hPrev
    · have hkNotCut : k ∉ CutGate p root := fun hkC =>
        h1_disjoint_cutGate h1 hk hkN1 (ReachesCut1.hit hkC)
      have hkPure : IsPureOR0 p root k := by
        rcases four_way_of_not_badFlip h0 h1 (not_badFlip_of_not_cutGate hkNotCut) with
          hDA | hDO | hPA | hPO
        · exact (hkN1 ((needCorner_eq_cornerValue h1 hDA.2.2).symm ▸ hDA.2.2)).elim
        · exact (hkN1 ((needCorner_eq_cornerValue h1 hDO.2.2).symm ▸ hDO.2.2)).elim
        · exact (hkN1 ((needCorner_eq_cornerValue h1 hPA.2.2).symm ▸ hPA.2.2)).elim
        · exact hPO
      have hnb := (not_s0_s1_of_not_badFlip (not_badFlip_of_not_cutGate hkNotCut)).1
      have hkR0 : ((p.lines k).wires a, false) ∈ reqCorner p root false k :=
        (pureOR0_children h0 hnb hkPure a).1
      have hgR0 := hEq ▸ (segEdge_req_dualChild h0 h1 hgG).1
      have hEqKg : g0 = k := req_unique_parent hgNotR
        (reqCorner_subset_req_left hgR0) (reqCorner_subset_req_left hkR0)
      subst hEqKg
      rcases (goodDual_iff.mp hgG).1 with hDA | hDO
      · exact hkN1 ((needCorner_eq_cornerValue h1 hDA.2.2).symm ▸ hDA.2.2)
      · exact hkN1 ((needCorner_eq_cornerValue h1 hDO.2.2).symm ▸ hDO.2.2)
open scoped Classical in
/-- Monotone-forest declaration `altNeed0_avoids_belowDualChain`. -/
theorem altNeed0_avoids_belowDualChain {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (hS : ∀ t ∈ segTopAND p root \ PureH1Bad p root, t ∈ segTopAND p root)
    {w : Wire n g} (hw : AltNeed0 p root (segTopAND p root \ PureH1Bad p root) w) :
    ¬ BelowDualChain p root (segTopAND p root \ PureH1Bad p root) w := by
  let S := segTopAND p root \ PureH1Bad p root
  have hParent : ∀ u, BelowDualChain p root S u →
      ∃ g0 : Fin g, g0 ∈ goodDual p root ∧ ¬ CutNode p root g0 ∧
        dualChild p g0 = u ∧ (g0 ∈ S ∨ BelowDualChain p root S (.gate g0)) := by
    intro u hu
    cases hu with
    | @direct t ht =>
      have htG := segTopAND_goodDual (hS t ht)
      exact ⟨t, htG.1, htG.2.2.1, rfl, Or.inl ht⟩
    | @step k hkPrev hkG hkC =>
      exact ⟨k, hkG, hkC, rfl, Or.inr hkPrev⟩
  have hDualVals : ∀ u, BelowDualChain p root S u →
      NeedCorner p root false (u, false) ∧ NeedCorner p root true (u, true) ∧
      cornerValue p false u = false ∧ cornerValue p true u = true := by
    intro u hu
    obtain ⟨g0, hgG, _, rfl, _⟩ := hParent u hu
    have hnb := (not_s0_s1_of_not_badFlip (not_badFlip_of_not_otherBad (goodDual_iff.mp hgG).2)).1
    rcases (goodDual_iff.mp hgG).1 with hDA | hDO
    · have hC := dualAND_children h0 h1 hnb hDA
      exact ⟨hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.1⟩
    · have hC := dualOR_children h0 h1 hnb hDO
      exact ⟨hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1⟩
  induction hw with
  | output =>
    intro hB
    have hF := (hDualVals root hB).2.2.1
    rw [h0] at hF
    cases hF
  | @branchS k _ hkS ih =>
    intro hB
    obtain ⟨g0, hgG, _, hEq, hgKind⟩ := hParent (sideChild p k) hB
    have hkG' := segTopAND_goodDual (hS k hkS)
    have hnb :=
      (not_s0_s1_of_not_badFlip (not_badFlip_of_not_otherBad (goodDual_iff.mp hkG'.1).2)).1
    have hkSide : (sideChild p k, true) ∈ reqCorner p root true k :=
      dualAND_reqCorner_sideChild h0 h1 hnb hkG'.2.1
    have hkNotR : ¬ HasRepeat p root k :=
      stopGate_not_hasRepeat (not_stopGate_of_not_cutNode hkG'.2.2.1)
    have hgReq := hEq ▸ (segEdge_req_dualChild h0 h1 hgG).2
    have hEqKg : k = g0 := req_unique_parent hkNotR
      (reqCorner_subset_req_right hkSide) (reqCorner_subset_req_right hgReq)
    subst hEqKg
    rcases hgKind with _ | hPrev
    · exact (dualChild_ne_sideChild hnb) hEq
    · exact ih hPrev
  | @branchRest k hk hkS a ha ih =>
    intro hB
    obtain ⟨g0, hgG, hgC, hEq, hgKind⟩ := hParent ((p.lines k).wires a) hB
    have hgNotR : ¬ HasRepeat p root g0 :=
      stopGate_not_hasRepeat (not_stopGate_of_not_cutNode hgC)
    by_cases hkN0 : NeedCorner p root false (.gate k, cornerValue p false (.gate k))
    · have hkR0 := corner_arg_mem_reqCorner hkN0 ha
      have hv : cornerValue p false ((p.lines k).wires a) = false := (hDualVals _ hB).2.2.1
      rw [hv] at hkR0
      have hgR0 := hEq ▸ (segEdge_req_dualChild h0 h1 hgG).1
      have hEqKg : g0 = k := req_unique_parent hgNotR
        (reqCorner_subset_req_left hgR0) (reqCorner_subset_req_left hkR0)
      subst hEqKg
      rcases hgKind with hkInS | hPrev
      · exact hkS hkInS
      · exact ih hPrev
    · have hkNotCut : k ∉ CutGate p root := fun hkC =>
        h0_disjoint_cutGate h0 hk hkN0 (ReachesCut0.hit hkC)
      have hkPure : IsPureAND1 p root k := by
        rcases four_way_of_not_badFlip h0 h1 (not_badFlip_of_not_cutGate hkNotCut) with
          hDA | hDO | hPA | hPO
        · exact (hkN0 ((needCorner_eq_cornerValue h0 hDA.2.1).symm ▸ hDA.2.1)).elim
        · exact (hkN0 ((needCorner_eq_cornerValue h0 hDO.2.1).symm ▸ hDO.2.1)).elim
        · exact hPA
        · exact (hkN0 ((needCorner_eq_cornerValue h0 hPO.2.1).symm ▸ hPO.2.1)).elim
      have hnb := (not_s0_s1_of_not_badFlip (not_badFlip_of_not_cutGate hkNotCut)).1
      have hkR1 : ((p.lines k).wires a, true) ∈ reqCorner p root true k :=
        (pureAND1_children h1 hnb hkPure a).1
      have hgR1 := hEq ▸ (segEdge_req_dualChild h0 h1 hgG).2
      have hEqKg : g0 = k := req_unique_parent hgNotR
        (reqCorner_subset_req_right hgR1) (reqCorner_subset_req_right hkR1)
      subst hEqKg
      rcases (goodDual_iff.mp hgG).1 with hDA | hDO
      · exact hkN0 ((needCorner_eq_cornerValue h0 hDA.2.1).symm ▸ hDA.2.1)
      · exact hkN0 ((needCorner_eq_cornerValue h0 hDO.2.1).symm ▸ hDO.2.1)
/-- Multi-step clean `dualChild` chain inside `goodDual \ CutNode` ending at `z`. -/
inductive DualSteps (p : Program signature n g) (root : Wire n g) :
    ℕ → Fin g → Wire n g → Prop where
  | zero {k : Fin g} {z : Wire n g} (hkG : k ∈ goodDual p root) (hkC : ¬ CutNode p root k)
      (hChild : dualChild p k = z) : DualSteps p root 0 k z
  | succ {d : ℕ} {k j : Fin g} {z : Wire n g}
      (hkG : k ∈ goodDual p root) (hkC : ¬ CutNode p root k)
      (hChild : dualChild p k = .gate j) (hNext : DualSteps p root d j z) :
      DualSteps p root (d + 1) k z
private theorem dualSteps_unique {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) {z : Wire n g} :
    ∀ d {k1 k2 : Fin g}, DualSteps p root d k1 z → DualSteps p root d k2 z → k1 = k2 := by
  intro d
  induction d with
  | zero =>
    intro k1 k2 h1s h2s
    cases h1s with
    | zero hk1G hk1C hc1 =>
      cases h2s with
      | zero hk2G _ hc2 =>
        have hM1 : (z, true) ∈ req p root k1 :=
          Finset.mem_union_right _ (hc1 ▸ (segEdge_req_dualChild h0 h1 hk1G).2)
        have hM2 : (z, true) ∈ req p root k2 :=
          Finset.mem_union_right _ (hc2 ▸ (segEdge_req_dualChild h0 h1 hk2G).2)
        exact req_unique_parent (stopGate_not_hasRepeat (not_stopGate_of_not_cutNode hk1C)) hM1 hM2
  | succ d ih =>
    intro k1 k2 h1s h2s
    cases h1s with
    | @succ _ _ j1 _ hk1G hk1C hc1 hn1 =>
      cases h2s with
      | @succ _ _ j2 _ hk2G _ hc2 hn2 =>
        have hj : j1 = j2 := ih hn1 hn2
        subst hj
        have hM1 : ((.gate j1 : Wire n g), true) ∈ req p root k1 :=
          Finset.mem_union_right _ (hc1 ▸ (segEdge_req_dualChild h0 h1 hk1G).2)
        have hM2 : ((.gate j1 : Wire n g), true) ∈ req p root k2 :=
          Finset.mem_union_right _ (hc2 ▸ (segEdge_req_dualChild h0 h1 hk2G).2)
        exact req_unique_parent (stopGate_not_hasRepeat (not_stopGate_of_not_cutNode hk1C)) hM1 hM2
private theorem dualSteps_to_belowDualChain {p : Program signature n g} {root : Wire n g}
    {S : Finset (Fin g)} {d : ℕ} {k : Fin g} {z : Wire n g}
    (hkS : k ∈ S) (h : DualSteps p root d k z) : BelowDualChain p root S z := by
  induction d generalizing k with
  | zero =>
    cases h with
    | zero _ _ hc => rw [← hc]; exact BelowDualChain.direct hkS
  | succ d _ =>
    cases h with
    | @succ _ _ j _ _ _ hc hn =>
      have hMid : ∀ (d0 : ℕ) {a : Fin g} {z0 : Wire n g},
          DualSteps p root d0 a z0 → BelowDualChain p root S (.gate a) →
            BelowDualChain p root S z0 := by
        intro d0
        induction d0 with
        | zero =>
          intro a z0 ha hBa
          cases ha with
          | zero haG haC hca => rw [← hca]; exact BelowDualChain.step hBa haG haC
        | succ d0 ih0 =>
          intro a z0 ha hBa
          cases ha with
          | @succ _ _ b _ haG haC hcb hnb =>
            exact ih0 hnb (hcb ▸ BelowDualChain.step hBa haG haC)
      exact hMid d hn (hc ▸ BelowDualChain.direct hkS)
open scoped Classical in
private theorem exists_dualSteps_leaf {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    ∀ m : ℕ, ∀ k : Fin g, k.val ≤ m → k ∈ goodDual p root → ¬ CutNode p root k →
      ∃ d z, DualSteps p root d k z ∧
        ((∃ i, z = .input i) ∨ ∃ c, CutNode p root c ∧ z = .gate c) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k hk hkG hkC
    cases hChild : dualChild p k with
    | input i =>
      exact ⟨0, .input i, DualSteps.zero hkG hkC hChild, Or.inl ⟨i, rfl⟩⟩
    | gate j =>
      by_cases hjC : CutNode p root j
      · exact ⟨0, .gate j, DualSteps.zero hkG hkC hChild, Or.inr ⟨j, hjC, rfl⟩⟩
      · have hjG : j ∈ goodDual p root := by
          have hjReq := segEdge_req_dualChild h0 h1 hkG
          have hN0 := needCorner_child_of_reqCorner hjReq.1
          have hN1 := needCorner_child_of_reqCorner hjReq.2
          rw [hChild] at hN0 hN1
          have hjNotOB : j ∉ otherBad p root :=
            fun hOB => hkC (Or.inr ⟨hkG, j, hOB, hChild⟩)
          rcases not_otherBad_decomp h0 h1 hjNotOB with hGD | hPA | hPO
          · exact hGD.2
          · exact (hPA.2.1 hN0).elim
          · exact (hPO.2.2 hN1).elim
        have hjLt : j.val < k.val := by
          have hnb := (not_s0_s1_of_not_badFlip
            (not_badFlip_of_not_otherBad (goodDual_iff.mp hkG).2)).1
          have hPre := dualChild_precedes (p := p) (k := k) (not_bad_structure p root hnb).1
          rw [hChild] at hPre
          simpa only [Wire.toNat_gate, Nat.add_lt_add_iff_left] using hPre
        obtain ⟨d, z, hds, hz⟩ := ih j.val (by omega) j le_rfl hjG hjC
        exact ⟨d + 1, z, DualSteps.succ hkG hkC hChild hds, hz⟩
private theorem dualSteps_needCorner {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    ∀ {d k z}, DualSteps p root d k z →
      NeedCorner p root false (z, false) ∧ NeedCorner p root true (z, true) := by
  intro d k z h
  induction h with
  | zero hkG _ hc =>
    rw [← hc]
    have hr := segEdge_req_dualChild h0 h1 hkG
    exact ⟨needCorner_child_of_reqCorner hr.1, needCorner_child_of_reqCorner hr.2⟩
  | succ _ _ _ _ ih => exact ih
private theorem belowDualChain_mono {p : Program signature n g} {root : Wire n g}
    {S1 S2 : Finset (Fin g)} (hSub : S1 ⊆ S2) {w : Wire n g}
    (h : BelowDualChain p root S1 w) : BelowDualChain p root S2 w := by
  induction h with
  | direct ht => exact BelowDualChain.direct (hSub ht)
  | step _ hkG hkC ih => exact BelowDualChain.step ih hkG hkC
open scoped Classical in
private theorem dualSteps_below_of_lt {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {z : Wire n g} :
    ∀ dB dA (a b : Fin g), dA < dB → DualSteps p root dA a z → DualSteps p root dB b z →
      BelowDualChain p root {b} (.gate a) := by
  intro dB
  induction dB with
  | zero => intro _ _ _ hLt; omega
  | succ d' ih =>
    intro dA a b hLt hA hB
    cases hB with
    | @succ _ _ j _ hbG hbC hbc hnj =>
      have hjG : j ∈ goodDual p root := by cases hnj <;> assumption
      have hjC : ¬ CutNode p root j := by cases hnj <;> assumption
      have hLift : ∀ u, BelowDualChain p root {j} u → BelowDualChain p root {b} u := by
        intro u hu
        induction hu with
        | direct hjMem =>
          rw [Finset.mem_singleton] at hjMem
          subst hjMem
          exact BelowDualChain.step
            (hbc ▸ BelowDualChain.direct (Finset.mem_singleton_self b)) hjG hjC
        | step _ hmG hmC ihU => exact BelowDualChain.step ihU hmG hmC
      by_cases hEq : dA = d'
      · subst hEq
        have haEqJ : a = j := dualSteps_unique h0 h1 dA hA hnj
        subst haEqJ
        exact hbc ▸ BelowDualChain.direct (Finset.mem_singleton_self b)
      · exact hLift _ (ih dA a j (by omega) hA hnj)
open scoped Classical in
/-- Monotone-forest declaration `card_altNeed1_compl_le_of_sparse`. -/
theorem card_altNeed1_compl_le_of_sparse {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true)
    (S : Finset (Fin c.size)) (hS : ∀ k ∈ S, k ∈ goodDual c.program (c.outputs 0) ∧
      (c.program.lines k).op = .or) :
    (Finset.univ \ altNeed1Inputs c.program (c.outputs 0) S).card ≤ B := by
  classical
  let p := c.program
  let root := c.outputs 0
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  let fixed := altNeed1Inputs p root S
  let free := Finset.univ \ fixed
  let embed (u : free → Bool) (i : Fin n) : Bool :=
    if hi : i ∈ free then u ⟨i, hi⟩ else true
  have hAcc (u : free → Bool) : embed u ∈ acceptingTables f := by
    rw [mem_acceptingTables]
    have hTrace := altNeed1_sound p root h0 h1 S hS (embed u) fun i hi => by
      have hNot : i ∉ free := fun h => (Finset.mem_sdiff.mp h).2 hi
      simp [embed, hNot]
    change c.eval interpretation (embed u) 0 = true at hTrace
    rw [hc] at hTrace
    exact hTrace
  let into (u : free → Bool) : acceptingTables f := ⟨embed u, hAcc u⟩
  have hInj : Function.Injective into := by
    intro u v huv
    funext i
    simpa [into, embed, i.property] using congrFun (congrArg Subtype.val huv) i.val
  have hCard : Fintype.card (free → Bool) ≤ (acceptingTables f).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective into hInj
  have hCard' : Fintype.card (free → Bool) ≤ 2 ^ B := hCard.trans hSparse
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool] at hCard'
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hCard'
open scoped Classical in
/-- Monotone-forest declaration `card_altNeed0_compl_le_of_sparse`. -/
theorem card_altNeed0_compl_le_of_sparse {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true)
    (S : Finset (Fin c.size)) (hS : ∀ k ∈ S, k ∈ goodDual c.program (c.outputs 0) ∧
      (c.program.lines k).op = .and) :
    (Finset.univ \ altNeed0Inputs c.program (c.outputs 0) S).card ≤ B := by
  classical
  let p := c.program
  let root := c.outputs 0
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  let fixed := altNeed0Inputs p root S
  let free := Finset.univ \ fixed
  let embed (u : free → Bool) (i : Fin n) : Bool :=
    if hi : i ∈ free then u ⟨i, hi⟩ else false
  have hAcc (u : free → Bool) : embed u ∈ acceptingTables f := by
    rw [mem_acceptingTables]
    have hTrace := altNeed0_sound p root h0 h1 S hS (embed u) fun i hi => by
      have hNot : i ∉ free := fun h => (Finset.mem_sdiff.mp h).2 hi
      simp [embed, hNot]
    change c.eval interpretation (embed u) 0 = true at hTrace
    rw [hc] at hTrace
    exact hTrace
  let into (u : free → Bool) : acceptingTables f := ⟨embed u, hAcc u⟩
  have hInj : Function.Injective into := by
    intro u v huv
    funext i
    simpa [into, embed, i.property] using congrFun (congrArg Subtype.val huv) i.val
  have hCard : Fintype.card (free → Bool) ≤ (acceptingTables f).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective into hInj
  have hCard' : Fintype.card (free → Bool) ≤ 2 ^ B := hCard.trans hSparse
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool] at hCard'
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hCard'
private theorem dualSteps_endpoint_values {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {d : ℕ} {k : Fin g} {w : Wire n g} (h : DualSteps p root d k w) :
    cornerValue p false w = false ∧ cornerValue p true w = true := by
  induction h with
  | zero hk _ hw =>
    obtain ⟨hf,ht⟩ := segEdge_req_dualChild h0 h1 hk
    rw [hw] at hf ht
    exact ⟨(needCorner_eq_cornerValue h0 (needCorner_child_of_reqCorner hf)).symm,
      (needCorner_eq_cornerValue h1 (needCorner_child_of_reqCorner ht)).symm⟩
  | succ _ _ _ _ ih => exact ih
open scoped Classical in
/-- Monotone-forest declaration `card_sHit1_le_dualCutNodes`. -/
theorem card_sHit1_le_dualCutNodes {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    let p := c.program
    let root := c.outputs 0
    let S := segTopOR p root \ PureH0Bad p root
    (S.filter fun t => AltNeed1 p root S (.gate t)).card ≤
      B + (dualCutNodes p root).card := by
  classical
  intro p root S
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  let sHit := S.filter fun t => AltNeed1 p root S (.gate t)
  have hS : ∀ t ∈ S, t ∈ goodDual p root ∧ (p.lines t).op = .or := by
    intro t ht
    have htG := segTopOR_goodDual (Finset.mem_sdiff.mp ht).1
    exact ⟨htG.1, htG.2.1.1⟩
  have hSSub : ∀ t ∈ S, t ∈ segTopOR p root := fun t ht => (Finset.mem_sdiff.mp ht).1
  have hEx : ∀ t ∈ sHit, ∃ d z, DualSteps p root d t z ∧
      ((∃ i, z = .input i) ∨ ∃ c0, CutNode p root c0 ∧ z = .gate c0) := by
    intro t ht
    have htG := segTopOR_goodDual ((Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1)
    exact exists_dualSteps_leaf h0 h1 t.val t le_rfl htG.1 htG.2.2.1
  choose dOf zOf hDZ using fun t (ht : t ∈ sHit) => hEx t ht
  let zFun (t : Fin c.size) : Wire n c.size := if ht : t ∈ sHit then zOf t ht else root
  have hzFun {t} (ht : t ∈ sHit) : zFun t = zOf t ht := by
    simp only [zFun]
    split_ifs
    rfl
  let cutSet := dualCutNodes p root
  let dropped := Finset.univ \ altNeed1Inputs p root S
  let targ := dropped.image Wire.input ∪ cutSet.image Wire.gate
  have hMaps : ∀ t ∈ sHit, zFun t ∈ targ := by
    intro t ht
    rw [hzFun ht]
    obtain ⟨hds, hLeaf⟩ := hDZ t ht
    have hBelow := dualSteps_to_belowDualChain (Finset.mem_filter.mp ht).1 hds
    have hNotAlt := fun hA => altNeed1_avoids_belowDualChain h0 h1 hSSub hA hBelow
    rcases hLeaf with ⟨i, hi⟩ | ⟨c0, hc0, hEqc⟩
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨i, ?_, hi.symm⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiAlt =>
        hNotAlt (hi ▸ (Finset.mem_filter.mp hiAlt).2)⟩
    · apply Finset.mem_union_right
      obtain ⟨hf,ht⟩ := dualSteps_endpoint_values h0 h1 hds
      rw [hEqc] at hf ht
      exact Finset.mem_image.mpr ⟨c0, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc0,hf⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc0,ht⟩⟩, hEqc.symm⟩
  have hInj : Set.InjOn zFun sHit := by
    intro t1 ht1 t2 ht2 hEq
    have hEq' : zOf t1 ht1 = zOf t2 ht2 := by
      rwa [hzFun ht1, hzFun ht2] at hEq
    obtain ⟨hds1, _⟩ := hDZ t1 ht1
    obtain ⟨hds2, _⟩ := hDZ t2 ht2
    rw [← hEq'] at hds2
    rcases lt_trichotomy (dOf t1 ht1) (dOf t2 ht2) with hlt | heq | hgt
    · have hB := belowDualChain_mono (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp ht2).1)
        (dualSteps_below_of_lt h0 h1 _ _ t1 t2 hlt hds1 hds2)
      exact False.elim (altNeed1_avoids_belowDualChain h0 h1 hSSub (Finset.mem_filter.mp ht1).2 hB)
    · exact dualSteps_unique h0 h1 (dOf t1 ht1) hds1 (heq ▸ hds2)
    · have hB := belowDualChain_mono (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp ht1).1)
        (dualSteps_below_of_lt h0 h1 _ _ t2 t1 hgt hds2 hds1)
      exact False.elim (altNeed1_avoids_belowDualChain h0 h1 hSSub (Finset.mem_filter.mp ht2).2 hB)
  have hCardLe := Finset.card_le_card_of_injOn zFun hMaps hInj
  have hTargLe : targ.card ≤ dropped.card + cutSet.card :=
    (Finset.card_union_le ..).trans (add_le_add Finset.card_image_le Finset.card_image_le)
  have hDropLe := card_altNeed1_compl_le_of_sparse c hc hSparse hf0 hf1 S hS
  dsimp only [sHit, cutSet, dropped, p, root] at hCardLe hTargLe ⊢
  omega
open scoped Classical in
/-- Monotone-forest declaration `card_sHit1_le`. -/
theorem card_sHit1_le {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    let p := c.program
    let root := c.outputs 0
    let S := segTopOR p root \ PureH0Bad p root
    (S.filter fun t => AltNeed1 p root S (.gate t)).card ≤ B + 113 * slack p root := by
  intro p root _
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  exact (card_sHit1_le_dualCutNodes c hc hSparse hf0 hf1).trans (add_le_add le_rfl
    ((Finset.card_le_card (dualCutNodes_subset p root)).trans (card_cutNode_le_slack p root h0 h1)))
open scoped Classical in
/-- Monotone-forest declaration `card_sHit0_le_dualCutNodes`. -/
theorem card_sHit0_le_dualCutNodes {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    let p := c.program
    let root := c.outputs 0
    let S := segTopAND p root \ PureH1Bad p root
    (S.filter fun t => AltNeed0 p root S (.gate t)).card ≤
      B + (dualCutNodes p root).card := by
  classical
  intro p root S
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  let sHit := S.filter fun t => AltNeed0 p root S (.gate t)
  have hS : ∀ t ∈ S, t ∈ goodDual p root ∧ (p.lines t).op = .and := by
    intro t ht
    have htG := segTopAND_goodDual (Finset.mem_sdiff.mp ht).1
    exact ⟨htG.1, htG.2.1.1⟩
  have hSSub : ∀ t ∈ S, t ∈ segTopAND p root := fun t ht => (Finset.mem_sdiff.mp ht).1
  have hEx : ∀ t ∈ sHit, ∃ d z, DualSteps p root d t z ∧
      ((∃ i, z = .input i) ∨ ∃ c0, CutNode p root c0 ∧ z = .gate c0) := by
    intro t ht
    have htG := segTopAND_goodDual ((Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1)
    exact exists_dualSteps_leaf h0 h1 t.val t le_rfl htG.1 htG.2.2.1
  choose dOf zOf hDZ using fun t (ht : t ∈ sHit) => hEx t ht
  let zFun (t : Fin c.size) : Wire n c.size := if ht : t ∈ sHit then zOf t ht else root
  have hzFun {t} (ht : t ∈ sHit) : zFun t = zOf t ht := by
    simp only [zFun]
    split_ifs
    rfl
  let cutSet := dualCutNodes p root
  let dropped := Finset.univ \ altNeed0Inputs p root S
  let targ := dropped.image Wire.input ∪ cutSet.image Wire.gate
  have hMaps : ∀ t ∈ sHit, zFun t ∈ targ := by
    intro t ht
    rw [hzFun ht]
    obtain ⟨hds, hLeaf⟩ := hDZ t ht
    have hBelow := dualSteps_to_belowDualChain (Finset.mem_filter.mp ht).1 hds
    have hNotAlt := fun hA => altNeed0_avoids_belowDualChain h0 h1 hSSub hA hBelow
    rcases hLeaf with ⟨i, hi⟩ | ⟨c0, hc0, hEqc⟩
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨i, ?_, hi.symm⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiAlt =>
        hNotAlt (hi ▸ (Finset.mem_filter.mp hiAlt).2)⟩
    · apply Finset.mem_union_right
      obtain ⟨hf,ht⟩ := dualSteps_endpoint_values h0 h1 hds
      rw [hEqc] at hf ht
      exact Finset.mem_image.mpr ⟨c0, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc0,hf⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc0,ht⟩⟩, hEqc.symm⟩
  have hInj : Set.InjOn zFun sHit := by
    intro t1 ht1 t2 ht2 hEq
    have hEq' : zOf t1 ht1 = zOf t2 ht2 := by
      rwa [hzFun ht1, hzFun ht2] at hEq
    obtain ⟨hds1, _⟩ := hDZ t1 ht1
    obtain ⟨hds2, _⟩ := hDZ t2 ht2
    rw [← hEq'] at hds2
    rcases lt_trichotomy (dOf t1 ht1) (dOf t2 ht2) with hlt | heq | hgt
    · have hB := belowDualChain_mono (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp ht2).1)
        (dualSteps_below_of_lt h0 h1 _ _ t1 t2 hlt hds1 hds2)
      exact False.elim (altNeed0_avoids_belowDualChain h0 h1 hSSub (Finset.mem_filter.mp ht1).2 hB)
    · exact dualSteps_unique h0 h1 (dOf t1 ht1) hds1 (heq ▸ hds2)
    · have hB := belowDualChain_mono (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp ht1).1)
        (dualSteps_below_of_lt h0 h1 _ _ t2 t1 hgt hds2 hds1)
      exact False.elim (altNeed0_avoids_belowDualChain h0 h1 hSSub (Finset.mem_filter.mp ht2).2 hB)
  have hCardLe := Finset.card_le_card_of_injOn zFun hMaps hInj
  have hTargLe : targ.card ≤ dropped.card + cutSet.card :=
    (Finset.card_union_le ..).trans (add_le_add Finset.card_image_le Finset.card_image_le)
  have hDropLe := card_altNeed0_compl_le_of_sparse c hc hSparse hf0 hf1 S hS
  dsimp only [sHit, cutSet, dropped, p, root] at hCardLe hTargLe ⊢
  omega
open scoped Classical in
/-- Monotone-forest declaration `card_sHit0_le`. -/
theorem card_sHit0_le {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    let p := c.program
    let root := c.outputs 0
    let S := segTopAND p root \ PureH1Bad p root
    (S.filter fun t => AltNeed0 p root S (.gate t)).card ≤ B + 113 * slack p root := by
  intro p root _
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  exact (card_sHit0_le_dualCutNodes c hc hSparse hf0 hf1).trans (add_le_add le_rfl
    ((Finset.card_le_card (dualCutNodes_subset p root)).trans (card_cutNode_le_slack p root h0 h1)))

end Cslib.MCSP.MonotoneForest
