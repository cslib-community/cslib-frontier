/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery.Prepare
import CslibFrontier.Computability.WordRAM.Admission
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.Nat.PowClog
import CslibFrontier.Foundations.Data.Nat.Radix
import Mathlib.Data.Nat.Log

/-!
# Complete leaf evaluation, traversal state, admission, and resource bounds

Connects complete prefix tasks to canonical box keys and `leafQueryValue`, verifies the
native leaf-evaluation routine (`exec_leaf`, `exec_fullLeaf`), defines the loop-ready
invariant `Ready` and stack/address budgets, and establishes separate native resource bounds
for query traversal, table preparation, and memory allocation.

## Main definitions

* `BoxQuery.completeLeaf`: leaf decoded from a depth-`L` prefix task.
* `BoxQuery.Ready`: loop invariant combining parameters, frontier, stack, answer, and readback.
* `BoxQuery.admissionWidth`: physical word-width bound determined by original inputs.
* `BoxQuery.queryTime`: charged instruction bound for one reusable sparse box query.

## Main results

* `BoxQuery.exec_fullLeaf`: evaluates a complete leaf task into the signed query accumulator.
* `BoxQuery.admission_bounds`: derives scalar and signed fitting from `admissionWidth`.
* `BoxQuery.queryTime_eq_alpha`: query charge expressed via the alpha counts through `t`.
* `BoxQuery.preparationTime_le`: table-preparation charge via shared geometry and beta counts.
* `BoxQuery.allocation_le`: total directory, descriptor, value, and stack allocation bound.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery

section

open Finset Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- The real leaf of a completed prefix, retaining each original term in its original level. -/
@[expose] def completeLeaf {L : ℕ} (xs : List Term) (h : xs.length = L) : Leaf L :=
  fun i => xs.get ⟨i.val, by omega⟩

/-- Reading every completed prefix term recovers that prefix exactly. -/
theorem ofFn_completeLeaf {L : ℕ} (xs : List Term) (h : xs.length = L) :
    List.ofFn (completeLeaf xs h) = xs := by
  subst L
  exact List.ofFn_get xs

/-- The native prefix code uses precisely the existing leaf-array indexing. -/
theorem prefixCode_ofFn {L : ℕ} (τ : Leaf L) :
    prefixCode (List.ofFn τ) = (Encoding.leafIndex τ).val := by
  rw [prefixCode, List.map_ofFn, Nat.ofDigits_ofFn_eq_sum]
  rfl

/-- The full prefix and actual decoded leaf have the same original numeric array position. -/
theorem prefixCode_completeLeaf {L : ℕ} (xs : List Term) (h : xs.length = L) :
    prefixCode xs = (Encoding.leafIndex (completeLeaf xs h)).val := by
  calc
    prefixCode xs = prefixCode (List.ofFn (completeLeaf xs h)) :=
      congrArg prefixCode (ofFn_completeLeaf xs h).symm
    _ = _ := prefixCode_ofFn _

/-- Native decimal decoding of the completed prefix recovers the actual leaf. -/
theorem leafAt_prefixCode {L : ℕ} (xs : List Term) (h : xs.length = L) :
    BoxTable.leafAt ⟨prefixCode xs, by simpa only [← h] using prefixCode_lt xs⟩ =
      completeLeaf xs h := by
  exact (congrArg BoxTable.leafAt (Fin.ext (prefixCode_completeLeaf xs h))).trans
    (BoxTable.leafAt_leafIndex _)

private theorem compatible_iff_get {L : ℕ} (η : OutStr L) (k : ℕ) (xs : List Term) :
    Compatible η k xs ↔ ∀ i : Fin xs.length, (xs.get i).Contributes (outAt η (k + i.val)) := by
  induction xs generalizing k with
  | nil => simp [Compatible]
  | cons lam xs ih =>
    simp only [Compatible, List.length_cons, Fin.forall_fin_succ, List.get_eq_getElem,
      List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Nat.add_zero,
      Fin.val_succ, ih]
    simp only [Nat.add_left_comm, Nat.add_comm]

/-- Compatibility of a complete tuple is exactly the existing contribution relation. -/
theorem compatible_ofFn_iff {L : ℕ} (η : OutStr L) (τ : Leaf L) :
    Compatible η 0 (List.ofFn τ) ↔ Leaf.Contributes τ η := by
  rw [compatible_iff_get, Leaf.Contributes]
  refine (finCongr List.length_ofFn).forall_congr fun i => ?_
  have hi : i.val < L := (finCongr List.length_ofFn i).isLt
  simp only [outAt, zero_add, hi, ↓reduceDIte, List.get_eq_getElem, List.getElem_ofFn,
    finCongr, Equiv.coe_fn_mk, Fin.cast]

private theorem usedFrom_eq_sum_get {L : ℕ} (η : OutStr L) (k : ℕ) (xs : List Term) :
    usedFrom η k xs = ∑ i : Fin xs.length,
      if (outAt η (k + i.val)).IsInner ∧ xs.get i ≠ .P0 then 1 else 0 := by
  induction xs generalizing k with
  | nil => simp [usedFrom]
  | cons lam xs ih =>
    simp only [usedFrom, List.length_cons]
    rw [Fin.sum_univ_succ, ih]
    simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ,
      Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.add_left_comm, Nat.add_comm]
    rfl

/-- The full used-count is the number of inner positions selecting a non-P0 term. -/
theorem usedFrom_ofFn {L : ℕ} (η : OutStr L) (τ : Leaf L) :
    usedFrom η 0 (List.ofFn τ) = ((innerSetO η).filter fun i => τ i ≠ .P0).card := by
  rw [usedFrom_eq_sum_get]
  calc
    _ = ∑ i : Fin L, if (η i).IsInner ∧ τ i ≠ .P0 then 1 else 0 :=
      Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun i => by
        have hi : i.val < L := (finCongr List.length_ofFn i).isLt
        simp only [outAt, zero_add, hi, ↓reduceDIte, List.get_eq_getElem, List.getElem_ofFn,
          ne_eq, finCongr, Equiv.coe_fn_mk, Fin.cast]
        rfl
    _ = ((innerSetO η).filter fun i => τ i ≠ .P0).card := by
      rw [sum_boole, Nat.cast_id]
      congr 1
      ext i
      simp [innerSetO]

/-- With actual contribution, native used-count is exactly the original signed order. -/
theorem usedFrom_ofFn_eq_order {L m : ℕ} (η : OutStr L) (τ : Leaf L)
    (hη : (innerSetO η).card = m) (hτ : Leaf.Contributes τ η) :
    (usedFrom η 0 (List.ofFn τ) : ℤ) = order m τ := by
  have hp := P0Levels_subset hτ
  have hset : (innerSetO η).filter (fun i => τ i ≠ .P0) = innerSetO η \ P0Levels τ :=
    Finset.ext fun _ => by simp
  rw [usedFrom_ofFn, hset, card_sdiff_of_subset hp, hη, order]
  have hc := card_le_card hp
  omega

/-- A complete good task is exactly a contributing leaf within the original order budget. -/
theorem Good_ofFn_iff {L m t : ℕ} (η : OutStr L) (hη : (innerSetO η).card = m)
    (τ : Leaf L) :
    Good η t (List.ofFn τ) ↔ Leaf.Contributes τ η ∧ order m τ ≤ (t : ℤ) := by
  simp only [Good, List.length_ofFn, le_refl, true_and, compatible_ofFn_iff]
  exact and_congr_right fun hc => by
    rw [← usedFrom_ofFn_eq_order η τ hη hc, Nat.cast_le]

/-- Complete compatible prefixes give actual contributing leaves. -/
theorem completeLeaf_contributes {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) (h : xs.length = L) : Leaf.Contributes (completeLeaf xs h) η := by
  rw [← compatible_ofFn_iff, ofFn_completeLeaf]
  exact hx.2.1

private theorem starsFrom_eq_sum_get {L : ℕ} (η : OutStr L) (k : ℕ) (xs : List Term) :
    starsFrom η k xs = ∑ i : Fin xs.length,
      if (outAt η (k + i.val)).IsInner ∧
        (∀ j : Fin xs.length, j ≤ i → (outAt η (k + j.val)).IsInner → xs.get j = .P0)
      then 1 else 0 := by
  induction xs generalizing k with
  | nil => simp [starsFrom]
  | cons lam xs ih =>
    simp only [starsFrom, List.length_cons, Fin.sum_univ_succ, Fin.forall_fin_succ,
      Fin.val_zero, Fin.val_succ, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ, Nat.add_zero, Fin.le_zero_iff, Fin.zero_le,
      Fin.succ_le_succ_iff, Fin.succ_ne_zero]
    by_cases hi : (outAt η k).IsInner <;> by_cases hp : lam = .P0
    all_goals simp [hi, hp, ih, Nat.add_left_comm, Nat.add_comm]

private theorem starsFrom_ofFn_eq_sum {L : ℕ} (η : OutStr L) (τ : Leaf L) :
    starsFrom η 0 (List.ofFn τ) = ∑ i : Fin L,
      if (η i).IsInner ∧ (∀ j : Fin L, j ≤ i → (η j).IsInner → τ j = .P0)
      then 1 else 0 := by
  rw [starsFrom_eq_sum_get]
  let e : Fin (List.ofFn τ).length ≃ Fin L := finCongr List.length_ofFn
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have hi : i.val < L := (e i).isLt
  have hpred :
      (∀ j : Fin (List.ofFn τ).length, j ≤ i →
        (outAt η (0 + j.val)).IsInner → (List.ofFn τ).get j = .P0) ↔
      (∀ j : Fin L, j ≤ e i → (η j).IsInner → τ j = .P0) :=
    e.forall_congr fun j => by
      have hj : j.val < L := (e j).isLt
      simp only [outAt, zero_add, hj, ↓reduceDIte, List.get_eq_getElem, List.getElem_ofFn,
        e, finCongr, Equiv.coe_fn_mk, Fin.cast, Fin.le_def]
  refine ite_congr (propext (and_congr ?_ hpred)) (fun _ => rfl) (fun _ => rfl)
  simp only [Nat.zero_add, outAt, hi, ↓reduceDIte, e, finCongr, Equiv.coe_fn_mk, Fin.cast]

/-- The native initial-P0 count is exactly the existing canonical output box's star count. -/
theorem starsFrom_ofFn {L : ℕ} (η : OutStr L) (τ : Leaf L) :
    starsFrom η 0 (List.ofFn τ) = (starBelow η τ).starLevels.card := by
  rw [starsFrom_ofFn_eq_sum, starBelow, Cube.starLevels_starAt]
  have hpred (i : Fin L) :
      ((η i).IsInner ∧ ∀ j : Fin L, j ≤ i → (η j).IsInner → τ j = .P0) ↔
      i ∈ initialLevels (innerSetO η) (P0LevelsWithin (innerSetO η) τ) := by
    simp only [initialLevels, mem_filter, mem_innerSetO]
    refine and_congr_right fun _ => ⟨fun h j hj => ?_, fun h j hji hj => ?_⟩
    · obtain ⟨hjQ, hjnot⟩ := mem_sdiff.mp hj
      exact by_contra fun hn =>
        hjnot (mem_filter.mpr ⟨hjQ, h j (le_of_not_gt hn) (mem_innerSetO.mp hjQ)⟩)
    · exact by_contra fun hn => not_lt_of_ge hji
        (h j (mem_sdiff.mpr ⟨mem_innerSetO.mpr hj, by simp [P0LevelsWithin, hn]⟩))
  simp [hpred]

/-- The actual full-prefix used scalar equals the original leaf's signed order. -/
theorem completeLeaf_used {L m t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) (h : xs.length = L) (hη : (innerSetO η).card = m) :
    (usedFrom η 0 xs : ℤ) = order m (completeLeaf xs h) := by
  simpa only [ofFn_completeLeaf] using usedFrom_ofFn_eq_order η (completeLeaf xs h)
    hη (completeLeaf_contributes hx h)

/-- The actual full-prefix initial-P0 scalar is the selected canonical box's star count. -/
theorem completeLeaf_stars {L : ℕ} (η : OutStr L) (xs : List Term) (h : xs.length = L) :
    starsFrom η 0 xs = (starBelow η (completeLeaf xs h)).starLevels.card := by
  simpa only [ofFn_completeLeaf] using starsFrom_ofFn η (completeLeaf xs h)

/-- Native multiplication/addition computes the exact existing key of the threshold box. -/
theorem completeLeaf_key {L : ℕ} (η : OutStr L) (xs : List Term) (h : xs.length = L) :
    starsFrom η 0 xs * 10 ^ L + prefixCode xs =
      BoxTable.cubeSlot (starBelow η (completeLeaf xs h)) := by
  rw [BoxTable.cubeSlot, starsToP0_starBelow, ← completeLeaf_stars η xs h,
    ← prefixCode_completeLeaf xs h]

/-- A reached threshold leaf selects a genuine global box at the original parameters. -/
theorem completeLeaf_threshold_isBox {L m t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) (h : xs.length = L) (hη : (innerSetO η).card = m)
    (hu : usedFrom η 0 xs = t) : IsBox m t (starBelow η (completeLeaf xs h)) := by
  have hord : order m (completeLeaf xs h) = (t : ℤ) := by
    rw [← completeLeaf_used hx h hη, hu]
  obtain ⟨V, hV, hπ⟩ := mem_biUnion.mp (starBelow_mem (completeLeaf_contributes hx h) hord)
  exact boxesAt_isBox hV hπ

/-- Consequently the actual native lookup addresses an emitted eligible directory entry. -/
theorem completeLeaf_threshold_eligible {L m t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) (h : xs.length = L) (hη : (innerSetO η).card = m)
    (hu : usedFrom η 0 xs = t) :
    BoxTable.Eligible L (m - t) (starsFrom η 0 xs * 10 ^ L + prefixCode xs) := by
  rw [completeLeaf_key η xs h]
  exact BoxTable.eligible_cubeSlot (completeLeaf_threshold_isBox hx h hη hu)

/-- That key is inside the real shared directory allocated by the constructor. -/
theorem completeLeaf_threshold_key_lt {L m t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) (h : xs.length = L) (hη : (innerSetO η).card = m)
    (hu : usedFrom η 0 xs = t) :
    starsFrom η 0 xs * 10 ^ L + prefixCode xs < (m - t + 1) * 10 ^ L := by
  rw [completeLeaf_key η xs h]
  exact BoxTable.cubeSlot_lt (completeLeaf_threshold_isBox hx h hη hu)

/-- The native low/threshold branch and numeric key select precisely the finite query value. -/
theorem completeLeaf_value {L m t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) (h : xs.length = L) (hη : (innerSetO η).card = m)
    (a b : Leaf L → ℤ) :
    leafQueryValue m t η a b (completeLeaf xs h) =
      if usedFrom η 0 xs < t then a (completeLeaf xs h) * b (completeLeaf xs h) else
        BoxTable.slotValue a b (starsFrom η 0 xs * 10 ^ L + prefixCode xs) := by
  unfold leafQueryValue
  have hord := completeLeaf_used hx h hη
  have hlt : order m (completeLeaf xs h) < (t : ℤ) ↔ usedFrom η 0 xs < t := by
    rw [← hord]
    exact_mod_cast Iff.rfl
  simp only [hlt, completeLeaf_key η xs h]

/-- The initial worklist's possible leaves are exactly the finite threshold-pruned query set. -/
theorem possibleLeaves_root_eq_queryLeaves {L m t : ℕ} (η : OutStr L)
    (hη : (innerSetO η).card = m) : possibleLeaves η t [] = queryLeaves m t η := by
  ext τ
  simp [Good_ofFn_iff η hη]

/-- The initial finite work potential uses the actual query cardinality. -/
theorem potential_root_eq {L m t : ℕ} (η : OutStr L) (hη : (innerSetO η).card = m) :
    potential η t [] = (L + 1) * (queryLeaves m t η).card := by
  simp [potential, possibleLeaves_root_eq_queryLeaves η hη]

/-- Its alpha-count bound therefore charges exactly the sparse query family, not all leaves. -/
theorem potential_root_eq_alpha {L m t : ℕ} (η : OutStr L)
    (hη : (innerSetO η).card = m) :
    potential η t [] = (L + 1) * ∑ d ∈ range (t + 1), alpha m d := by
  rw [potential_root_eq η hη, card_queryLeaves t η hη]

/-- Original depth and encoding span also bound every possible initial task contribution. -/
theorem potential_root_le_span {L m t : ℕ} (η : OutStr L)
    (hη : (innerSetO η).card = m) : potential η t [] ≤ (L + 1) * 10 ^ L := by
  rw [potential_root_eq η hη]
  exact Nat.mul_le_mul_left _ (card_queryLeaves_le_span t η hη)

/-- At the original depth only the actual decoded leaf remains, without repetition. -/
theorem possibleLeaves_complete {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) (h : xs.length = L) :
    possibleLeaves η t xs = {completeLeaf xs h} := by
  simpa only [ofFn_completeLeaf] using
    possibleLeaves_ofFn (completeLeaf xs h) ((ofFn_completeLeaf xs h).symm ▸ hx)

/-- A completed task's finite semantic sum is its actual full leaf's value. -/
theorem sum_possibleLeaves_complete {G : Type*} [AddCommMonoid G] {L t : ℕ}
    {η : OutStr L} {xs : List Term} (hx : Good η t xs) (h : xs.length = L)
    (f : Leaf L → G) : ∑ τ ∈ possibleLeaves η t xs, f τ = f (completeLeaf xs h) := by
  rw [possibleLeaves_complete hx h, sum_singleton]

/-- Popping one completed task consumes exactly one unit of the work potential. -/
theorem potential_complete {L t : ℕ} {η : OutStr L} {xs : List Term}
    (hx : Good η t xs) (h : xs.length = L) : potential η t xs = 1 := by
  simp [potential, h, possibleLeaves_complete hx h]

end

section

open Cslib.WordRAM

/-- Registers changed while reading and adding one complete query leaf. -/
@[expose] def LeafLocal (i : Fin registers) : Prop :=
  i.val < 9 ∨ i = BoxTable.Reg.completion ∨ i = BoxTable.Reg.address ∨
    i = BoxTable.Reg.accumulator ∨ i = BoxTable.Reg.childRank ∨
    i = Reg.temporary ∨ i = Reg.answer

instance (i : Fin registers) : Decidable (LeafLocal i) :=
  inferInstanceAs (Decidable (i.val < 9 ∨ i = BoxTable.Reg.completion ∨
    i = BoxTable.Reg.address ∨ i = BoxTable.Reg.accumulator ∨
    i = BoxTable.Reg.childRank ∨ i = Reg.temporary ∨ i = Reg.answer))

/-- The actual low-order addend costs at most twenty-one instructions and preserves memory. -/
theorem exec_lowAddend {w : ℕ} {a b : ℤ} (x : Data registers)
    (ha : GenericRAM.Signed.Fits w a) (hb : GenericRAM.Signed.Fits w b)
    (hab : GenericRAM.Signed.Fits w (a * b))
    (hleft : x.mem (x.regs BoxTable.Reg.arrayA + x.regs Reg.code) = Signed.encode a)
    (hright : x.mem (x.regs BoxTable.Reg.arrayB + x.regs Reg.code) = Signed.encode b)
    (hp : Fits (w + 2) (x.regs BoxTable.Reg.arrayA + x.regs Reg.code))
    (hq : Fits (w + 2) (x.regs BoxTable.Reg.arrayB + x.regs Reg.code)) :
    ∃ y, ExecWithin (w + 2) lowAddend x y 21 ∧
      y.regs Signed.right = Signed.encode (a * b) ∧ y.mem = x.mem ∧
      (∀ i, ¬LeafLocal i → y.regs i = x.regs i) := by
  suffices ∃ y, ExecWithin (w + 2) lowAddend x y 21 ∧
      y.regs Signed.right = Signed.encode (a * b) ∧ y.mem = x.mem by
    obtain ⟨y, he, hr, hm⟩ := this
    exact ⟨y, he, hr, hm, fun i hi => he.regs_eq (by unfold LeafLocal at hi; decide +revert)⟩
  wram_exec * [lowAddend, lowProduct]
  wram_call (BoxTable.exec_leafProduct ha hb hab _
    (by wram_simp; exact hleft) (by wram_simp; exact hright)
    (by wram_simp; exact hp) (by wram_simp; exact hq)) with v ⟨hprod, hmem, _⟩
  wram_exec *
  exact ⟨by wram_simp, by simpa only [Data.set_mem] using hmem⟩

/-- The threshold addend is an actual offset-one directory lookup and stored signed load. -/
theorem exec_boxAddend {w D V T c e r : ℕ} {a : ℤ} (x : Data registers)
    (hD : x.regs BoxTable.Reg.directory = D) (hV : x.regs BoxTable.Reg.values = V)
    (hT : x.regs BoxTable.Reg.span = T) (hc : x.regs Reg.code = c)
    (he : x.regs Reg.stars = e) (h1 : x.regs BoxTable.Reg.one = 1)
    (hrank : x.mem (D + (e * T + c)) = r + 1)
    (hvalue : x.mem (V + r) = Signed.encode a)
    (hfit : Fits w (D + V + e * T + c + r + 10)) :
    ∃ y, ExecWithin w boxAddend x y 7 ∧ y.regs Signed.right = Signed.encode a ∧
      y.mem = x.mem ∧ (∀ i, ¬LeafLocal i → y.regs i = x.regs i) := by
  suffices ∃ y, ExecWithin w boxAddend x y 7 ∧ y.regs Signed.right = Signed.encode a ∧
      y.mem = x.mem by
    obtain ⟨y, hy, hr, hm⟩ := this
    exact ⟨y, hy, hr, hm, fun i hi => hy.regs_eq (by unfold LeafLocal at hi; decide +revert)⟩
  wram_exec * [boxAddend, hrank, hvalue]
  exact ⟨by wram_simp, rfl⟩

/-- Canonical signed addition and delivery preserve all memory and every nonlocal register. -/
theorem exec_addAnswer {w : ℕ} {a b : ℤ} (x : Data registers)
    (ha : GenericRAM.Signed.Fits w a) (hb : GenericRAM.Signed.Fits w b)
    (hacc : x.regs Reg.answer = Signed.encode a)
    (hadd : x.regs Signed.right = Signed.encode b) :
    ∃ y, ExecWithin (w + 2) addAnswer x y 17 ∧
      y.regs Reg.answer = Signed.encode (a + b) ∧ y.mem = x.mem ∧
      (∀ i, ¬LeafLocal i → y.regs i = x.regs i) := by
  suffices ∃ y, ExecWithin (w + 2) addAnswer x y 17 ∧
      y.regs Reg.answer = Signed.encode (a + b) ∧ y.mem = x.mem by
    obtain ⟨y, he, hr, hm⟩ := this
    exact ⟨y, he, hr, hm, fun i hi => he.regs_eq (by unfold LeafLocal at hi; decide +revert)⟩
  wram_exec * [addAnswer]
  wram_call (Signed.exec_add (r := 55) ha hb _ (by wram_simp) (by wram_simp [hadd]))
    with v ⟨hsum, hframe⟩
  wram_exec *
  exact ⟨by wram_simp; rfl, by simpa only [Data.set_mem] using hframe.1⟩

/-- The complete actual leaf branch charges direct products or stored-box lookup and addition. -/
theorem exec_leaf {w D V AA BB T c e d t r : ℕ} {a b v z : ℤ} (x : Data registers)
    (ha : GenericRAM.Signed.Fits w a) (hb : GenericRAM.Signed.Fits w b)
    (hab : GenericRAM.Signed.Fits w (a * b)) (hv : GenericRAM.Signed.Fits w v)
    (hz : GenericRAM.Signed.Fits w z)
    (hD : x.regs BoxTable.Reg.directory = D) (hV : x.regs BoxTable.Reg.values = V)
    (hAA : x.regs BoxTable.Reg.arrayA = AA) (hBB : x.regs BoxTable.Reg.arrayB = BB)
    (hT : x.regs BoxTable.Reg.span = T) (hc : x.regs Reg.code = c)
    (he : x.regs Reg.stars = e) (hd : x.regs Reg.used = d)
    (ht : x.regs BoxTable.Reg.threshold = t) (h1 : x.regs BoxTable.Reg.one = 1)
    (hacc : x.regs Reg.answer = Signed.encode z)
    (hlow : d < t → x.mem (AA + c) = Signed.encode a ∧
      x.mem (BB + c) = Signed.encode b)
    (hhigh : ¬d < t → x.mem (D + (e * T + c)) = r + 1 ∧
      x.mem (V + r) = Signed.encode v)
    (hfit : Fits (w + 2) (D + V + AA + BB + e * T + c + r + 10)) :
    ∃ y, ExecWithin (w + 2) leaf x y 39 ∧
      y.regs Reg.answer = Signed.encode (z + if d < t then a * b else v) ∧
      y.mem = x.mem ∧ (∀ i, ¬LeafLocal i → y.regs i = x.regs i) := by
  suffices ∃ y, ExecWithin (w + 2) leaf x y 39 ∧
      y.regs Reg.answer = Signed.encode (z + if d < t then a * b else v) ∧ y.mem = x.mem by
    obtain ⟨y, hex, hya, hm⟩ := this
    exact ⟨y, hex, hya, hm, fun i hi => hex.regs_eq (by unfold LeafLocal at hi; decide +revert)⟩
  refine WP.exists_execWithin ?_
  unfold leaf
  wram_exec [hd, ht]
  · rename_i hcode
    wram_call (exec_lowAddend x ha hb hab (by simpa only [hAA, hcode] using (hlow hc).1)
      (by simpa only [hBB, hcode] using (hlow hc).2)
      (by rw [hAA, hcode]; fits) (by rw [hBB, hcode]; fits)) with u ⟨hvu, hum, huf⟩
    wram_call (exec_addAnswer u hz hab (by regs_frame) hvu) with y ⟨hya, hym, _⟩
    exact ⟨by omega, by simpa only [ite_eq_left hc] using hya, hym.trans hum⟩
  · rename_i hcode
    wram_call (exec_boxAddend x hD hV hT hcode he h1 (hhigh hc).1 (hhigh hc).2 (by fits))
      with u ⟨hvu, hum, huf⟩
    wram_call (exec_addAnswer u hz hv (by regs_frame) hvu) with y ⟨hya, hym, _⟩
    exact ⟨by omega, by simpa only [ite_eq_right hc] using hya, hym.trans hum⟩

end

section

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- Consume one actual completed task and add exactly its original finite query value. -/
theorem exec_fullLeaf {w L m t D V AA BB K F A B : ℕ} (x : Data registers)
    (η : OutStr L) (hη : (innerSetO η).card = m) (xs : List Term)
    (hgood : Good η t xs) (hlen : xs.length = L) (a b : Leaf L → ℤ)
    (ha : ∀ τ, (a τ).natAbs ≤ A) (hb : ∀ τ, (b τ).natAbs ≤ B)
    (hp : Parameters L t (PrunedQuery.queryIndex η).val AA BB D V K F x)
    (hc : x.regs Reg.code = prefixCode xs) (hu : x.regs Reg.used = usedFrom η 0 xs)
    (hs : x.regs Reg.stars = starsFrom η 0 xs)
    (hr : Readback m t D V AA BB a b x.mem) (z : ℤ)
    (hz : x.regs Reg.answer = Signed.encode z) (hzn : z.natAbs ≤ magnitudeBound L A B)
    (hfit : Fits (w + 2) (D + V + AA + BB + 2 * ((L + 1) * 10 ^ L) + 32))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound L A B : ℕ)) :
    ∃ y, ExecWithin (w + 2) leaf x y 39 ∧
      y.regs Reg.answer = Signed.encode
        (z + leafQueryValue m t η a b (completeLeaf xs hlen)) ∧ y.mem = x.mem ∧
      (∀ i, ¬LeafLocal i → y.regs i = x.regs i) := by
  let τ := completeLeaf xs hlen
  let c := prefixCode xs
  let e := starsFrom η 0 xs
  let s := e * 10 ^ L + c
  have hT : 1 ≤ 10 ^ L := Nat.one_le_pow L _ (by decide)
  have he : e ≤ L := by simpa only [e, hlen] using starsFrom_le η 0 xs
  have hcode : c < 10 ^ L := by simpa only [c, hlen] using prefixCode_lt xs
  have hcap : (L + 1) * 10 ^ L = L * 10 ^ L + 10 ^ L := by ring
  have hAB : A * B ≤ 10 ^ (2 * L) * (A * B) := Nat.le_mul_of_pos_left _ (by positivity)
  have hterm : 10 ^ L * (A * B) ≤ 10 ^ (2 * L) * (A * B) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hfa : GenericRAM.Signed.Fits w (a τ) :=
    hmag.of_natAbs_le ((ha _).trans (by unfold magnitudeBound; omega))
  have hfb : GenericRAM.Signed.Fits w (b τ) :=
    hmag.of_natAbs_le ((hb _).trans (by unfold magnitudeBound; omega))
  have hfab : GenericRAM.Signed.Fits w (a τ * b τ) := hmag.of_natAbs_le (by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul (ha _) (hb _)).trans (by unfold magnitudeBound; omega))
  have hfz : GenericRAM.Signed.Fits w z := hmag.of_natAbs_le hzn
  have hleft : x.mem (AA + c) = Signed.encode (a τ) := by
    simpa only [c, leafAt_prefixCode xs hlen, τ] using hr.left ⟨c, hcode⟩
  have hright : x.mem (BB + c) = Signed.encode (b τ) := by
    simpa only [c, leafAt_prefixCode xs hlen, τ] using hr.right ⟨c, hcode⟩
  have hfitr (r : ℕ) (hr : r ≤ (L + 1) * 10 ^ L) :
      Fits (w + 2) (D + V + AA + BB + e * 10 ^ L + c + r + 10) := hfit.of_le (by
    have heT := Nat.mul_le_mul_right (10 ^ L) he
    omega)
  by_cases hd : usedFrom η 0 xs < t
  · obtain ⟨y, hy, hyv, hym, hyf⟩ := exec_leaf (T := 10 ^ L) (c := c) (e := e)
      (d := usedFrom η 0 xs) (t := t) (r := 0) (v := 0) x hfa hfb hfab
      (GenericRAM.Signed.fits_zero hmag.1) hfz hp.directory hp.values hp.arrayA hp.arrayB
      hp.span hc hs hu hp.threshold hp.one hz (fun _ => ⟨hleft, hright⟩)
      (fun hn => (hn hd).elim) (hfitr 0 (Nat.zero_le _))
    refine ⟨y, hy, ?_, hym, hyf⟩
    simpa only [hd, ite_true, completeLeaf_value hgood hlen hη a b, τ] using hyv
  · have ht : usedFrom η 0 xs = t := by have := hgood.2.2; omega
    have heligible := completeLeaf_threshold_eligible hgood hlen hη ht
    have hslot := completeLeaf_threshold_key_lt hgood hlen hη ht
    let r := Nat.count (BoxTable.Eligible L (m - t)) s
    have hrank : x.mem (D + s) = r + 1 := by
      rw [hr.directory s hslot, BoxTable.directoryWord, ite_eq_left heligible]
    have hvalue : x.mem (V + r) = Signed.encode (BoxTable.slotValue a b s) :=
      hr.values s hslot heligible
    have hrS : r < 10 ^ L * (L + 1) := by
      have hm : m ≤ L := by
        simpa only [hη, Fintype.card_fin] using Finset.card_le_univ (innerSetO η)
      have hr' := (Nat.count_le (BoxTable.Eligible L (m - t)) (n := s)).trans_lt hslot
      have hSL := Nat.mul_le_mul_right (10 ^ L) (by omega : m - t + 1 ≤ L + 1)
      exact hr'.trans_le (by simpa only [Nat.mul_comm] using hSL)
    rw [Nat.mul_comm] at hrS
    have hfv : GenericRAM.Signed.Fits w (BoxTable.slotValue a b s) :=
      hmag.of_natAbs_le ((BoxTable.natAbs_slotValue_le a b ha hb heligible).trans
        (by unfold magnitudeBound; omega))
    obtain ⟨y, hy, hyv, hym, hyf⟩ := exec_leaf (T := 10 ^ L) (c := c) (e := e)
      (d := usedFrom η 0 xs) (t := t) (r := r) x hfa hfb hfab hfv hfz
      hp.directory hp.values hp.arrayA hp.arrayB hp.span hc hs hu hp.threshold hp.one hz
      (fun hl => (hd hl).elim) (fun _ => ⟨hrank, hvalue⟩) (hfitr r hrS.le)
    refine ⟨y, hy, ?_, hym, hyf⟩
    simpa only [completeLeaf_value hgood hlen hη a b, hd, ite_false, τ, s, c, e] using hyv

/-- One original depth/span bound reserves enough task words without clearing them. -/
@[expose] def stackCapacity (L : ℕ) : ℕ := (L + 1) * 10 ^ L + 10

/-- Uniform scalar/address envelope of the reusable query, derived from its original arguments. -/
@[expose] def queryAddressBound (L t AA BB D V K : ℕ) : ℕ :=
  100 * (AA + BB + D + V + K + (L + 1) * 10 ^ L + t + 64)

/-- Pure readback and conservation data for the actual native frontier. -/
structure Ready {L : ℕ} (η : OutStr L) (m t AA BB D V K F : ℕ) (a b : Leaf L → ℤ)
    (finished : List (Leaf L)) (tasks : List (List Term)) (x : Data registers) : Prop where
  /-- Original scalar arguments and initialized constants. -/
  parameters : Parameters L t (PrunedQuery.queryIndex η).val AA BB D V K F x
  /-- Finite occurrences, values and remaining work agree with the original query. -/
  frontier : FrontierInvariant η t (leafQueryValue m t η a b) finished tasks
  /-- The actual occupied-record count. -/
  top : x.regs Reg.top = tasks.length
  /-- Every actual pending task word. -/
  stack : StackMemory η F tasks x.mem
  /-- The actual canonical signed accumulator. -/
  answer : x.regs Reg.answer = Signed.encode ((finished.map (leafQueryValue m t η a b)).sum)
  /-- Protected original arrays and actual constructed-table words. -/
  table : Readback m t D V AA BB a b x.mem

/-- The pending actual stack count follows from the original finite query cardinality. -/
theorem Ready.pending_le {L m t AA BB D V K F : ℕ} {η : OutStr L} {a b : Leaf L → ℤ}
    {finished : List (Leaf L)} {tasks : List (List Term)} {x : Data registers}
    (h : Ready η m t AA BB D V K F a b finished tasks x)
    (hη : (innerSetO η).card = m) : tasks.length ≤ (L + 1) * 10 ^ L := by
  exact h.frontier.pending_length_le.trans <| Nat.mul_le_mul_left _
    (possibleLeaves_root_eq_queryLeaves η hη ▸ card_queryLeaves_le_span t η hη)

/-- The actual signed accumulator needs no supplied intermediate-fit certificate. -/
theorem Ready.answer_natAbs_le {L m t AA BB D V K F A B : ℕ} {η : OutStr L}
    {a b : Leaf L → ℤ} {finished : List (Leaf L)} {tasks : List (List Term)}
    {x : Data registers} (h : Ready η m t AA BB D V K F a b finished tasks x)
    (hη : (innerSetO η).card = m)
    (ha : ∀ τ, (a τ).natAbs ≤ A) (hb : ∀ τ, (b τ).natAbs ≤ B) :
    ((finished.map (leafQueryValue m t η a b)).sum).natAbs ≤ magnitudeBound L A B := by
  have hc : (possibleLeaves η t []).card ≤ 10 ^ L :=
    possibleLeaves_root_eq_queryLeaves η hη ▸ card_queryLeaves_le_span t η hη
  have hs : ((finished.map (leafQueryValue m t η a b)).sum).natAbs ≤ 10 ^ (2 * L) * (A * B) := by
    simpa only [← List.length_map (f := leafQueryValue m t η a b), List.take_length] using
      natAbs_sum_take_leafQueryValue_le m t η a b ha hb finished
        (h.frontier.finished_length_le.trans hc) finished.length
  exact hs.trans (by simp only [magnitudeBound]; omega)

end

section

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- The complete allocation contains the computed shared geometry/table and native stack. -/
@[expose, local wram_arith] def memoryEnd (L m t : ℕ) : ℕ := stackBase L m t + 5 * stackCapacity L

attribute [local wram_arith] queryAddressBound originalAddressBound valueBase recordBase
  directoryBase stackBase stackCapacity

private theorem box_span_bounds (L m t : ℕ) (hm : m ≤ L) :
    (boxes L m t).card ≤ (m - t + 1) * 10 ^ L ∧
      (m - t + 1) * 10 ^ L ≤ (L + 1) * 10 ^ L ∧
      10 ^ L ≤ (L + 1) * 10 ^ L := by
  have hB := Nat.count_le (BoxTable.Eligible L (m - t)) (n := (m - t + 1) * 10 ^ L)
  rw [BoxTable.count_eligible_eq_card_boxes] at hB
  exact ⟨hB, Nat.mul_le_mul_right (10 ^ L) (by omega), Nat.le_mul_of_pos_left _ (by omega)⟩

/-- Original headers derive the reusable query's scalar/address budget. -/
theorem query_address_le (L m t : ℕ) (hm : m ≤ L) :
    queryAddressBound L t 5 (5 + 10 ^ L) (directoryBase L) (valueBase L m t)
      (boxes L m t).card ≤ originalAddressBound L m t := by
  wram_omega [box_span_bounds L m t hm]

/-- All native stack addresses fit the original scalar envelope, without clearing that space. -/
theorem memoryEnd_le (L m t : ℕ) (hm : m ≤ L) : memoryEnd L m t ≤ originalAddressBound L m t := by
  wram_omega [box_span_bounds L m t hm]

/-- Positive physical admission determined by original header and signed-array bounds. -/
@[expose, local wram_arith] def admissionWidth (L m t A B : ℕ) : ℕ :=
  Nat.clog 2 (magnitudeBound L A B + originalAddressBound L m t + 1) + 3

theorem admissionWidth_pos (L m t A B : ℕ) : 0 < admissionWidth L m t A B := by wram_omega

/-- Every sufficiently wide physical machine admits all original signed and scalar bounds. -/
theorem admission_bounds {W L m t A B : ℕ} (hW : admissionWidth L m t A B ≤ W) :
    0 < W - 2 ∧ Fits W (originalAddressBound L m t) ∧
      GenericRAM.Signed.Fits (W - 2) (magnitudeBound L A B : ℕ) := by
  unfold admissionWidth at hW
  have hmag : magnitudeBound L A B < 2 ^ ((W - 2) - 1) :=
    fits_of_lt_clog_le (B := magnitudeBound L A B + originalAddressBound L m t + 1)
      (by omega) (by omega)
  refine ⟨by omega,
    fits_of_lt_clog_le (B := magnitudeBound L A B + originalAddressBound L m t + 1)
      (by omega) (by omega),
    by omega, (neg_nonpos.mpr (by positivity)).trans (Int.natCast_nonneg _), by exact_mod_cast hmag⟩

/-- A fixed original-input word/support envelope, independent of larger physical widths. -/
@[expose] def wordBound (L m t A B : ℕ) : ℕ :=
  16 * (magnitudeBound L A B + originalAddressBound L m t + 1)

/-- Minimum-width data are strictly below the same original polynomial envelope. -/
theorem pow_admissionWidth_lt_wordBound (L m t A B : ℕ) :
    2 ^ admissionWidth L m t A B < wordBound L m t A B := by
  let N := magnitudeBound L A B + originalAddressBound L m t + 1
  have h : 2 ^ Nat.clog 2 N < 2 * N := Nat.pow_clog_lt_mul Nat.one_lt_two (Nat.succ_ne_zero _)
  change 2 ^ (Nat.clog 2 N + 3) < 16 * N
  rw [pow_add]
  omega

/-- The complete fixed program, including its final halt, has a uniform constant code size. -/
theorem program_size_le : program.size + 1 ≤ 4096 := by decide

/-- All composed code is independent of physical width. -/
theorem not_readsWidth : ¬program.ReadsWidth := by decide

end

section

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- Complete reusable query charge, including scalar/root setup and actual loop exit. -/
@[expose] def queryTime {L : ℕ} (m t : ℕ) (η : OutStr L) : ℕ :=
  258 * (L + 1) * (queryLeaves m t η).card + 28

/-- The reusable query's actual charged bound is linear in its sparse leaf count,
with one depth factor for all prefix tasks. It does not scan the complete encoding span. -/
theorem queryTime_eq_alpha {L m : ℕ} (t : ℕ) (η : OutStr L)
    (hη : (innerSetO η).card = m) :
    queryTime m t η = 258 * (L + 1) * (∑ d ∈ Finset.range (t + 1), alpha m d) + 28 := by
  unfold queryTime
  rw [card_queryLeaves t η hη]

/-- Original input adaptation, shared geometry and one compact retained tile are
charged separately from every query. -/
theorem preparationTime_le (L m t : ℕ) (hm : m ≤ L) (ht : t ≤ m) :
    preparationTime L m t ≤ 4 * L + 21 + 64 * (L + 1) ^ 2 * 10 ^ L +
      328 * (m + 1) * (∑ d ∈ Finset.Icc t m, beta L m d) + 8 := by
  have hg := BoxTable.geometryTime_le L m t hm
  have hb := BoxTable.tileTime_le L m t hm ht
  unfold preparationTime
  unfold BoxTable.tileTime at hb
  omega

/-- Directory, descriptors, retained values and uncleared sparse traversal stack
all use polynomial-depth times the original encoding-array length. -/
theorem allocation_le (L m t : ℕ) (hm : m ≤ L) :
    memoryEnd L m t - directoryBase L ≤ 10 * (L + 1) * 10 ^ L + 50 := by
  have hB := Nat.count_le (BoxTable.Eligible L (m - t)) (n := (m - t + 1) * 10 ^ L)
  rw [BoxTable.count_eligible_eq_card_boxes] at hB
  have hS := Nat.mul_le_mul_right (10 ^ L) (by omega : m - t + 1 ≤ L + 1)
  unfold memoryEnd stackBase valueBase recordBase stackCapacity
  apply Nat.sub_le_of_le_add
  nlinarith

end

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery
