/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace

/-!
# The sorted memory check for a public RAM trace

Sorting chronological probes stably by address preserves the order within each cell.
The local read/write checks in those blocks certify exactly the chronological memory
semantics. Their propagated values, including the values of requested final reads, are
determined by the transcript and initial memory.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.Probe

/-- The cell touched by the memory probe. -/
def address : Probe → ℕ
  | read a _ | write a _ => a

/-- Replay a chronological list of memory probes, rejecting incorrect read claims. -/
def replayMemory : List Probe → (ℕ → ℕ) → Option (ℕ → ℕ)
  | [], m => some m
  | read a v :: ts, m => if m a = v then replayMemory ts m else none
  | write a v :: ts, m => replayMemory ts (Function.update m a v)

/-- Propagate one cell's value through an address block, rejecting incorrect reads. -/
def replayCell : List Probe → ℕ → Option ℕ
  | [], v => some v
  | read _ r :: ts, v => if v = r then replayCell ts v else none
  | write _ r :: ts, _ => replayCell ts r

/-- The block of chronological accesses to address `a`. -/
def addressBlock (a : ℕ) (ts : List Probe) : List Probe := ts.filter (fun t => t.address == a)

/-- Stable address sorting is equivalent to sorting by address and the original time index. -/
def sortByAddress (ts : List Probe) : List Probe := ts.mergeSort (fun x y => x.address ≤ y.address)

/-- Every addressed block has exactly its chronological probes, including duplicates. -/
theorem addressBlock_sortByAddress (a : ℕ) (ts : List Probe) :
    addressBlock a (sortByAddress ts) = addressBlock a ts := by
  let leAddr (x y : Probe) : Bool := decide (x.address ≤ y.address)
  have hmem (x : Probe) (hx : x ∈ addressBlock a ts) : x.address = a := by
    exact of_decide_eq_true (by simpa [addressBlock] using (List.mem_filter.mp hx).2)
  have hp : (addressBlock a ts).Pairwise (fun x y => leAddr x y = true) :=
    List.pairwise_of_forall_mem_list fun x hx y hy => by simp [leAddr, hmem x hx, hmem y hy]
  have hsub := List.sublist_mergeSort (le := leAddr)
    (fun x y z h₁ h₂ => by exact decide_eq_true (le_trans (of_decide_eq_true h₁)
      (of_decide_eq_true h₂)))
    (fun x y => by simpa [leAddr] using le_total x.address y.address) hp
      (List.filter_sublist (p := fun t : Probe => t.address == a) (l := ts))
  have hb := hsub.filter (fun t => t.address == a)
  have hself : (addressBlock a ts).filter (fun t => t.address == a) = addressBlock a ts :=
    List.filter_eq_self.mpr fun x hx => by simp [hmem x hx]
  rw [hself] at hb
  exact (hb.eq_of_length ((List.mergeSort_perm ts leAddr).filter _).length_eq.symm).symm

/-- A whole-memory replay succeeds exactly when all cell blocks succeed with the claimed
final values. This includes cells absent from the trace. -/
theorem replayMemory_iff_blocks (ts : List Probe) (m m' : ℕ → ℕ) :
    replayMemory ts m = some m' ↔
      ∀ a, replayCell (addressBlock a ts) (m a) = some (m' a) := by
  induction ts generalizing m with
  | nil => simp [replayMemory, replayCell, addressBlock, funext_iff]
  | cons t ts ih =>
    cases t with
    | read i v =>
      by_cases h : m i = v
      · rw [replayMemory, ite_eq_left h, ih]
        apply forall_congr'
        intro a
        by_cases ha : i = a
        · subst a
          simp [addressBlock, address, replayCell, h]
        · simp [addressBlock, address, ha]
      · simp only [replayMemory, ite_eq_right h, reduceCtorEq, false_iff]
        intro hall
        simpa [addressBlock, address, replayCell, h] using hall i
    | write i v =>
      rw [replayMemory, ih]
      apply forall_congr'
      intro a
      by_cases ha : i = a
      · subst a
        simp [addressBlock, address, replayCell]
      · simp [addressBlock, address, ha, Function.update_of_ne (Ne.symm ha)]

/-- The independent checks after sorting certify the actual chronological memory semantics. -/
theorem replayMemory_iff_sorted_blocks (ts : List Probe) (m m' : ℕ → ℕ) :
    replayMemory ts m = some m' ↔
      ∀ a, replayCell (addressBlock a (sortByAddress ts)) (m a) = some (m' a) := by
  simpa only [addressBlock_sortByAddress] using replayMemory_iff_blocks ts m m'

/-- Each adjacent row carries the incoming word for its cell. A read must equal this
word and a write replaces it before the next row. All supplied fields must be consumed. -/
def ValidFields : List Probe → ℕ → List ℕ → ℕ → Prop
  | [], v, fields, z => fields = [] ∧ v = z
  | read _ r :: ts, v, u :: us, z => u = v ∧ r = u ∧ ValidFields ts u us z
  | write _ r :: ts, v, u :: us, z => u = v ∧ ValidFields ts r us z
  | _ :: _, _, [], _ => False

/-- The forced incoming word at each probe of a single cell. -/
def currentFields : List Probe → ℕ → List ℕ
  | [], _ => []
  | read _ _ :: ts, v => v :: currentFields ts v
  | write _ r :: ts, v => v :: currentFields ts r

/-- The adjacency constraints force precisely the actual current values and validate each
read claim and the final word. -/
theorem validFields_iff (ts : List Probe) (v z : ℕ) (fields : List ℕ) :
    ValidFields ts v fields z ↔ fields = currentFields ts v ∧ replayCell ts v = some z := by
  induction ts generalizing v fields with
  | nil => simp [ValidFields, currentFields, replayCell]
  | cons t ts ih =>
    cases t <;> cases fields <;> simp [ValidFields, currentFields, replayCell, ih]
    all_goals grind

/-- Each locally consistent cell block has exactly one assignment to all its current-word
fields. Incorrect read claims and incorrect final words have no such assignment. -/
theorem replayCell_iff_unique_fields (ts : List Probe) (v z : ℕ) :
    replayCell ts v = some z ↔ ∃! fields, ValidFields ts v fields z := by
  simp only [validFields_iff]
  constructor
  · exact fun h => ⟨_, ⟨rfl, h⟩, fun _ hf => hf.1⟩
  · exact fun ⟨_, hf, _⟩ => hf.2

/-- Memory replay composes across successive segments of the public trace. -/
theorem replayMemory_append (ts us : List Probe) (m : ℕ → ℕ) :
    replayMemory (ts ++ us) m = (replayMemory ts m).bind (replayMemory us) := by
  induction ts generalizing m with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | read a v => by_cases h : m a = v <;> simp [replayMemory, h, ih]
    | write a v => simp [replayMemory, ih]

end Cslib.WordRAM.Probe

namespace Cslib.WordRAM

/-- The observed probes of one successful instruction replay to its resulting memory. -/
theorem Op.replayMemory {B : Basis} {r w : ℕ} {o : Op B r} {x y : Data r}
    (h : o.eval w x = some y) : Probe.replayMemory (o.probes x) x.mem = some y.mem := by
  cases o with
  | const =>
    obtain ⟨_, rfl⟩ := Data.put_eq_some.mp h
    rfl
  | alu =>
    obtain ⟨_, -, -, rfl⟩ := Op.eval_alu_eq_some.mp h
    rfl
  | copy | load | store =>
    cases h
    simp [Op.probes, Probe.replayMemory]

/-- The native RAM execution satisfies the memory checker with exactly its final memory. -/
theorem TraceExec.replayMemory {B : Basis} {r w n : ℕ} {c : Code B r} {x y : Data r}
    {ts : List Probe} (h : TraceExec w c x y n ts) : Probe.replayMemory ts x.mem = some y.mem := by
  induction h with
  | op h => exact Op.replayMemory h
  | seq _ _ h₁ h₂ | loop_iter _ _ _ h₁ h₂ | loopUntil_iter _ _ _ h₁ h₂ =>
    simp [Probe.replayMemory_append, h₁, h₂]
  | branch_pos _ _ h | branch_neg _ _ h => exact h
  | skip | loop_exit | loopUntil_exit => rfl

/-- Certifying the native execution's sorted blocks forces every claimed final memory value. -/
theorem TraceExec.sorted_memory_iff {B : Basis} {r w n : ℕ} {c : Code B r} {x y : Data r}
    {ts : List Probe} (h : TraceExec w c x y n ts) (m : ℕ → ℕ) :
    (∀ a, Probe.replayCell (Probe.addressBlock a (Probe.sortByAddress ts)) (x.mem a) = some (m a)) ↔
      m = y.mem := by
  rw [← Probe.replayMemory_iff_sorted_blocks, h.replayMemory]
  simp [eq_comm]

/-- Each accepting native trace contributes one assignment of the propagated word fields in
every sorted address block, even when it contains repeated identical reads or writes. -/
theorem TraceExec.unique_sorted_fields {B : Basis} {r w n : ℕ} {c : Code B r} {x y : Data r}
    {ts : List Probe} (h : TraceExec w c x y n ts) (a : ℕ) :
    ∃! fields, Probe.ValidFields (Probe.addressBlock a (Probe.sortByAddress ts))
      (x.mem a) fields (y.mem a) := by
  exact (Probe.replayCell_iff_unique_fields ..).mp ((h.sorted_memory_iff y.mem).mpr rfl a)

end Cslib.WordRAM
