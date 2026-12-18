/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagDescent
import CslibFrontier.Computability.Circuit.Encoding.EntryLookup

/-!
# Inverting wire references in circuit DAGs

A search for a fixed wire in the outputs of a composite circuit can descend into
a child by reversing the parent's offset. The equivalences cover shared-input append,
composition, parallel placement and replication. They separate input wires from gate wires
and exclude the gaps that arise from inserting another block of gates.

## Main results

* `appendCode_output_iff` recovers the child and its output index.
* `replicateWire_eq_iff` recovers the copy and the local wire even for a zero-width region.
-/

public section

namespace Cslib.Circuits.Boolean.Dag

open Circuit

/-- An offset leaves input indices fixed and introduces a gap before the first gate. -/
theorem shiftCodeWire_eq_iff {n off u w : ℕ} :
    shiftCodeWire n off u = w ↔
      (w < n ∧ u = w) ∨ (n + off ≤ w ∧ n ≤ u ∧ u = w - off) := by
  unfold shiftCodeWire
  split_ifs with hu <;> omega

/-- A shifted output is either an unchanged input or a translated gate wire. -/
theorem map_shiftCodeWire_eq_some {n off w : ℕ} {o : Option ℕ} :
    o.map (shiftCodeWire n off) = some w ↔
      (w < n ∧ o = some w) ∨ (n + off ≤ w ∧ o = some (w - off)) := by
  cases o with
  | none => simp
  | some v => simp only [Option.map_some, Option.some.injEq, shiftCodeWire_eq_iff]; omega

/-- Split the preimage of an output wire of an append into the two local preimages. -/
theorem appendCode_output_iff {n i w : ℕ} {l r : List (Op × List ℕ) × List ℕ} :
    (i < (Circuit.appendCode n l r).2.length ∧ (Circuit.appendCode n l r).2[i]? = some w) ↔
      (i < l.2.length ∧ l.2[i]? = some w) ∨
        ∃ j, (j < r.2.length ∧ (r.2[j]?).map (shiftCodeWire n l.1.length) = some w) ∧
          l.2.length + j = i := by
  rw [length_appendCode_outputs, getElem?_appendCode_snd]
  split
  · next hi =>
    constructor
    · exact fun h => Or.inl ⟨hi, h.2⟩
    · rintro (⟨_, h⟩ | ⟨_, _, he⟩)
      · exact ⟨by omega, h⟩
      · omega
  · next hi =>
    constructor
    · exact fun h => Or.inr ⟨i - l.2.length, ⟨by omega, h.2⟩, by omega⟩
    · rintro (⟨h, _⟩ | ⟨j, ⟨hj, he⟩, rfl⟩)
      · omega
      · rw [Nat.add_sub_cancel_left]
        exact ⟨by omega, he⟩

/-- A wire below the gate boundary must be one of the substituted outputs. -/
theorem compCodeWire_eq_iff_of_lt {n i w : ℕ} {c : List (Op × List ℕ) × List ℕ}
    (hw : w < n + c.1.length) :
    compCodeWire n c i = w ↔ i < c.2.length ∧ c.2[i]? = some w := by
  unfold compCodeWire
  split
  · next hi => simp [hi, List.getD_eq_getElem?_getD]
  · omega

/-- A wire above all substituted outputs comes from the translated gate range. -/
theorem compCodeWire_eq_iff_of_le {n i w : ℕ} {c : List (Op × List ℕ) × List ℕ}
    (hb : ∀ u ∈ c.2, u < n + c.1.length) (hw : n + c.1.length ≤ w) :
    compCodeWire n c i = w ↔ i = c.2.length + (w - (n + c.1.length)) := by
  unfold compCodeWire
  split
  · next hi =>
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have := hb _ (List.getElem_mem hi)
    omega
  · omega

/-- The second input block shifts only the gates in the left branch. -/
theorem dagParLeft_eq_shiftCodeWire (n p : ℕ) :
    dagParLeft n p = shiftCodeWire n p := by
  funext i
  unfold dagParLeft shiftCodeWire
  split <;> omega

/-- Invert the two offsets of the right branch, separating input and gate indices. -/
theorem shift_dagParRight_eq_iff {n p sa u w : ℕ} :
    shiftCodeWire (n + p) sa (dagParRight n p u) = w ↔
      (n ≤ w ∧ w < n + p ∧ u = w - n) ∨ (n + p + sa ≤ w ∧ p ≤ u ∧ u = w - (n + sa)) := by
  unfold shiftCodeWire dagParRight
  split_ifs <;> omega

/-- Invert a successful optional lookup into the shifted right branch. -/
theorem map_dagParRight_eq_some {n p sa w : ℕ} {o : Option ℕ} :
    o.map (shiftCodeWire (n + p) sa ∘ dagParRight n p) = some w ↔
      (n ≤ w ∧ w < n + p ∧ o = some (w - n)) ∨
      (n + p + sa ≤ w ∧ o = some (w - (n + sa))) := by
  cases o with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.some.injEq, Function.comp_apply, shift_dagParRight_eq_iff]
    omega

/-- Recover the copy number and local index in either nonempty range. -/
theorem replicateWire_eq_iff {n sc k q u w : ℕ} (hq : q < k) (hu : u < n + sc) :
    replicateWire n sc k q u = w ↔
      (w < k * n ∧ 0 < n ∧ q = w / n ∧ u = w % n) ∨
      (k * n ≤ w ∧ 0 < sc ∧ q = (w - k * n) / sc ∧ u = n + (w - k * n) % sc) := by
  constructor
  · rintro rfl
    unfold replicateWire
    split_ifs with h
    · have bit := Nat.zero_lt_of_lt h
      refine Or.inl ⟨?_, bit, ?_⟩
      · rw [Nat.mul_comm q]
        exact Nat.mul_add_lt_mul_of_lt_of_lt hq h
      · rw [eq_comm (a := q), eq_comm (a := u), Nat.div_mod_unique bit]
        exact ⟨by ac_rfl, h⟩
    · have slot : u - n < sc := by omega
      rw [Nat.add_assoc]
      refine Or.inr ⟨Nat.le_add_right _ _, Nat.zero_lt_of_lt slot, ?_⟩
      rw [Nat.add_sub_cancel_left]
      have parts : (q * sc + (u - n)) / sc = q ∧ (q * sc + (u - n)) % sc = u - n :=
        (Nat.div_mod_unique (Nat.zero_lt_of_lt slot)).mpr ⟨by ac_rfl, slot⟩
      rw [parts.1, parts.2, Nat.add_sub_of_le (le_of_not_gt h)]
      exact ⟨rfl, rfl⟩
  · rintro (⟨_, hn, rfl, rfl⟩ | ⟨hw, _, rfl, rfl⟩)
    · rw [replicateWire, ite_eq_left (Nat.mod_lt _ hn), Nat.div_add_mod']
    · rw [replicateWire, ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right _ _)),
        Nat.add_sub_cancel_left, Nat.add_assoc, Nat.div_add_mod', Nat.add_sub_of_le hw]

end Cslib.Circuits.Boolean.Dag
