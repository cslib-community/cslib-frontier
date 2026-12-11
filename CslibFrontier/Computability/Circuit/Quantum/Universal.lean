/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Foundations.Data.BitString.WordCount

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact universal quantum circuit over `{H, NOT, CNOT, Toffoli}`

This module constructs an **exact** polynomial-time-uniform universal quantum circuit
`Cslib.Quantum.Universal.codes` over the library's native finite gate set `Cslib.Quantum.GateCode`
(`{H, NOT, CNOT, Toffoli}`), with zero approximation error.

## Encoding and exact controlled-Hadamard mechanism

Any well-formed `GateCode` circuit `gs` of at most `S` gates on `W` qubits is encoded as a
classical bitstring of length `S * (2 + 3 * W)` using one-hot wire selectors per gate slot:
`isActive`, `isH`, `tgt[0..W-1]`, `c1[0..W-1]`, `c2[0..W-1]`.

Directly implementing a controlled Hadamard gate on `(c, t)` without fresh ancillas is impossible
over `{H, NOT, CNOT, Toffoli}` because every circuit with `h` Hadamard gates has all amplitudes in
`2 ^ (-h / 2) * ℤ`. Instead, slot `j` receives one dedicated ancilla qubit `hAnc_j` initialized to
`|0⟩` and `5` reusable scratch ancillas `sc0..sc4` initialized to `|0⟩`:

1. **Hadamard phase:** conditioned on `isActive && isH && tgt[i]`, Fredkin gates (each 3 gates:
   `CNOT, Toffoli, CNOT`) swap data wire `reg[i]` with `hAnc_j`; an unconditional Hadamard gate
   acts on `hAnc_j`; the same Fredkin layer swaps them back. When `isActive && isH`, this applies
   `H` to `reg[t]` and returns `hAnc_j` to `|0⟩`; otherwise `reg` is untouched and `hAnc_j` enters
   the unentangled product state `|+⟩` and is never touched again.
2. **Classical phase:** computes `isCl := isActive && !isH` and the control predicates `c1OK`,
   `c2OK` into `sc0..sc4`, applies `Toffoli(sc4, tgt[i] → reg[i])`, and uncomputes `sc0..sc4` in
   reverse (safe because `t ∉ cs`).

Witness qubits are used exclusively as controls and never as targets. Consequently, on any valid
circuit encoding `gs`, `Q` parallel copies running on disjoint data/ancilla blocks act
independently on each block and yield exact acceptance probabilities equal to
`Quantum.acceptProb W gs`.

## Main definitions

* `Cslib.Quantum.Universal.slotWidth`, `Cslib.Quantum.Universal.validSlot`,
  `Cslib.Quantum.Universal.validCircuit`: one-hot slot/circuit validation.
* `Cslib.Quantum.Universal.encodeCircuit`, `Cslib.Quantum.Universal.decodeCircuit`: exact encoding
  and decoding of well-formed `GateCode` circuits.
* `Cslib.Quantum.Universal.GateSlot`, `Cslib.Quantum.Universal.decodeGateSlotList`: finite gate-slot
  representation for counting well-formed `GateCode` circuits.
* `Cslib.Quantum.Universal.codes`: exact universal quantum circuit over `GateCode`.

## Main results

* `Cslib.Quantum.Universal.validCircuit_encodeCircuit`,
  `Cslib.Quantum.Universal.decodeCircuit_encodeCircuit`: encoding round-trip.
* `Cslib.Quantum.Universal.exists_decodeGateSlotList`, `Cslib.Quantum.Universal.card_gateSlot_le`:
  surjection and cardinality bound for finite gate-slot encodings.
* `Cslib.Quantum.Universal.wellFormed_codes`: well-formedness of `Universal.codes`.
* `Cslib.Quantum.Universal.computableInPolyTime_validCircuit`,
  `Cslib.Quantum.Universal.computableInPolyTime_codes`: polynomial-time constructibility.
* `Cslib.Quantum.Universal.eval_codes_ket_apply`: exact closed-form amplitudes on every basis state.
* `Cslib.Quantum.Universal.eval_parallel_codes_ket_apply`: exact product amplitudes for `Q`
  parallel universal circuit evaluations on disjoint blocks.
* `Cslib.Quantum.Universal.measureProb_parallel_codes_post`: exact independent product distribution
  for `Q` parallel universal circuit evaluations followed by classical postprocessing.
-/

public section

namespace Cslib.Quantum.Universal

open Finset GateCode Turing.MultiTapeTM

/-! ### 1. One-hot circuit encoding and validation -/

/-- Number of classical description bits per gate slot on `W` data qubits:
`isActive`, `isH`, and three `W`-bit one-hot wire masks (`tgt`, `c1`, `c2`). -/
@[expose] def slotWidth (W : ℕ) : ℕ := 2 + 3 * W

/-- One-hot bitmask of length `W` with `true` only at index `idx` (all `false` if `idx ≥ W`). -/
@[expose] def oneHot (W idx : ℕ) : List Bool :=
  (List.range W).map fun i => decide (i = idx)

/-- Optional one-hot bitmask of length `W` (all `false` for `none`). -/
@[expose] def optOneHot (W : ℕ) : Option ℕ → List Bool
  | none => List.replicate W false
  | some idx => oneHot W idx

/-- Encode a single optional `GateCode` into `slotWidth W` classical bits. -/
@[expose] def encodeSlot (W : ℕ) : Option GateCode → List Bool
  | none => List.replicate (slotWidth W) false
  | some (true, t, _) =>
    [true, true] ++ oneHot W t ++ List.replicate W false ++ List.replicate W false
  | some (false, t, []) =>
    [true, false] ++ oneHot W t ++ List.replicate W false ++ List.replicate W false
  | some (false, t, [c₁]) =>
    [true, false] ++ oneHot W t ++ oneHot W c₁ ++ List.replicate W false
  | some (false, t, c₁ :: c₂ :: _) =>
    [true, false] ++ oneHot W t ++ oneHot W c₁ ++ oneHot W c₂

/-- Encode a list of at most `S` gates on `W` qubits into `S * slotWidth W` bits. -/
@[expose] def encodeCircuit (W S : ℕ) (gs : List GateCode) : List Bool :=
  (List.range S).flatMap fun j => encodeSlot W gs[j]?

/-- Validate a `slotWidth W`-bit gate-slot description. -/
@[expose] def validSlot (W : ℕ) (bits : List Bool) : Bool :=
  let act := bits.getD 0 false
  let isH := bits.getD 1 false
  let tgt := (bits.drop 2).take W
  let c1 := (bits.drop (2 + W)).take W
  let c2 := (bits.drop (2 + 2 * W)).take W
  decide (bits.length = slotWidth W) &&
    if !act then
      !isH && decide (tgt.count true = 0) && decide (c1.count true = 0) &&
        decide (c2.count true = 0)
    else if isH then
      decide (tgt.count true = 1) && decide (c1.count true = 0) && decide (c2.count true = 0)
    else
      decide (tgt.count true = 1) && decide (c1.count true ≤ 1) && decide (c2.count true ≤ 1) &&
        (List.range W).all fun i =>
          !(tgt.getD i false && c1.getD i false) &&
          !(tgt.getD i false && c2.getD i false) &&
          !(c1.getD i false && c2.getD i false)

/-- Validate a `S * slotWidth W`-bit circuit description. -/
@[expose] def validCircuit (W S : ℕ) (bits : List Bool) : Bool :=
  decide (bits.length = S * slotWidth W) &&
    (List.range S).all fun j => validSlot W (BitString.listRow (slotWidth W) j bits)

/-- Decode a single gate slot into `Option GateCode`. -/
@[expose] def decodeSlot (W : ℕ) (bits : List Bool) : Option GateCode :=
  if !bits.getD 0 false then none
  else
    let tgt := (bits.drop 2).take W
    let c1 := (bits.drop (2 + W)).take W
    let c2 := (bits.drop (2 + 2 * W)).take W
    let t := ((List.range W).find? fun i => tgt.getD i false).getD 0
    if bits.getD 1 false then some (true, t, [])
    else
      let cs := ((List.range W).filter fun i => c1.getD i false) ++
        ((List.range W).filter fun i => c2.getD i false)
      some (false, t, cs)

/-- Decode an `S`-slot description into a `List GateCode`. -/
@[expose] def decodeCircuit (W S : ℕ) (bits : List Bool) : List GateCode :=
  (List.range S).filterMap fun j => decodeSlot W (BitString.listRow (slotWidth W) j bits)

/-! #### One-hot and encode/decode lemmas -/

theorem length_oneHot (W idx : ℕ) : (oneHot W idx).length = W := by
  simp only [oneHot, List.length_map, List.length_range]

theorem getD_oneHot (W idx i : ℕ) :
    (oneHot W idx).getD i false = decide (i < W ∧ i = idx) := by
  unfold oneHot
  by_cases hi : i < W
  · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
    simp [hi]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp [hi]

private theorem filter_range_eq_singleton {W t : ℕ} {P : ℕ → Bool} (ht : t < W)
    (hP : ∀ i < W, P i = decide (i = t)) :
    (List.range W).filter P = [t] := by
  have hnd : ((List.range W).filter P).Nodup := List.nodup_range.filter _
  have hmem (x : ℕ) : x ∈ (List.range W).filter P ↔ x = t := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨fun ⟨hxW, hxP⟩ => of_decide_eq_true ((hP x hxW).symm.trans hxP),
      fun hx => hx ▸ ⟨ht, (hP t ht).trans (decide_eq_true rfl)⟩⟩
  cases hl : (List.range W).filter P with
  | nil => exact absurd ((hmem t).2 rfl) (by simp [hl])
  | cons a l =>
    have ha : a = t := (hmem a).1 (hl ▸ List.mem_cons_self)
    subst a
    rw [hl, List.nodup_cons] at hnd
    cases l with
    | nil => rfl
    | cons b l' =>
      have hb : b = t := (hmem b).1 (hl ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      exact absurd (hb ▸ List.mem_cons_self) hnd.1

private theorem find?_range_eq_some {W t : ℕ} {P : ℕ → Bool} (ht : t < W)
    (hP : ∀ i < W, P i = decide (i = t)) :
    (List.range W).find? P = some t := by
  rw [List.find?_eq_some_iff_append]
  refine ⟨(hP t ht).trans (decide_eq_true rfl), List.range t,
    (List.range (W - (t + 1))).map (· + (t + 1)), ?_, fun x hx => ?_⟩
  · refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    rw [List.length_range] at hi
    simp only [List.getElem_range]
    by_cases h1 : i < t
    · rw [List.getElem_append_left (by simp [h1]), List.getElem_range]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_range]
      by_cases h2 : i = t
      · subst h2; simp
      · obtain ⟨d, hd⟩ : ∃ d, i - t = d + 1 := ⟨i - t - 1, by omega⟩
        have hdlt : d < (List.map (· + (t + 1)) (List.range (W - (t + 1)))).length := by
          simp only [List.length_map, List.length_range]; omega
        have hstep : (t :: List.map (· + (t + 1)) (List.range (W - (t + 1))))[i - t]'(by
            simp only [List.length_cons, List.length_map, List.length_range]; omega) =
            (List.map (· + (t + 1)) (List.range (W - (t + 1))))[d]'hdlt := by
          simp only [hd, List.getElem_cons_succ]
        rw [hstep, List.getElem_map, List.getElem_range]
        omega
  · have hxt : x < t := List.mem_range.mp hx
    rw [hP x (hxt.trans ht), decide_eq_false (by omega)]
    rfl

theorem count_oneHot_of_lt {W idx : ℕ} (h : idx < W) : (oneHot W idx).count true = 1 := by
  unfold oneHot
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  have hfilt : (List.range W).filter (fun i => decide (i = idx) == true) = [idx] :=
    filter_range_eq_singleton h fun i _ => by simp
  exact (congrArg List.length hfilt).trans rfl

theorem count_replicate_false (W : ℕ) : (List.replicate W false).count true = 0 := by
  simp [List.count_replicate]

theorem length_encodeSlot (W : ℕ) (og : Option GateCode) :
    (encodeSlot W og).length = slotWidth W := by
  rcases og with _ | ⟨_ | _, t, _ | ⟨c₁, _ | ⟨c₂, rest⟩⟩⟩ <;>
    simp only [encodeSlot, slotWidth, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, length_oneHot] <;> omega

theorem length_encodeCircuit (W S : ℕ) (gs : List GateCode) :
    (encodeCircuit W S gs).length = S * slotWidth W := by
  unfold encodeCircuit
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => slotWidth W)
    (fun j _ => length_encodeSlot W gs[j]?)]
  simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]

private theorem listRow_flatMap_fixed {α : Type*} {w : ℕ} (l : List α) (f : α → List Bool)
    (hf : ∀ a ∈ l, (f a).length = w) {j : ℕ} (hj : j < l.length) :
    BitString.listRow w j (l.flatMap f) = f l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    rw [List.flatMap_cons]
    have ha : (f a).length = w := hf a List.mem_cons_self
    cases j with
    | zero =>
      simp only [BitString.listRow, Nat.zero_mul, List.drop_zero, List.getElem_cons_zero,
        List.append_assoc]
      exact List.take_left' ha
    | succ j =>
      simp only [BitString.listRow, Nat.succ_mul, Nat.add_comm (j * w) w, ← List.drop_drop,
        List.getElem_cons_succ]
      rw [List.drop_left' ha]
      exact ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)) (by simpa using hj)

theorem listRow_encodeCircuit {W S j : ℕ} (gs : List GateCode) (hj : j < S) :
    BitString.listRow (slotWidth W) j (encodeCircuit W S gs) = encodeSlot W gs[j]? := by
  unfold encodeCircuit
  have h := listRow_flatMap_fixed (List.range S) (fun i => encodeSlot W gs[i]?)
    (fun i _ => length_encodeSlot W _) (by simpa using hj)
  simpa only [List.getElem_range] using h

private theorem find?_oneHot {W t : ℕ} (ht : t < W) :
    ((List.range W).find? fun i => (oneHot W t).getD i false) = some t :=
  find?_range_eq_some ht fun i hi => by rw [getD_oneHot]; simp [hi]

private theorem filter_oneHot {W c : ℕ} (hc : c < W) :
    ((List.range W).filter fun i => (oneHot W c).getD i false) = [c] :=
  filter_range_eq_singleton hc fun i hi => by rw [getD_oneHot]; simp [hi]

private theorem filter_replicate_false (W : ℕ) :
    ((List.range W).filter fun i => (List.replicate W false).getD i false) = [] := by
  rw [List.filter_eq_nil_iff]
  intro i _
  simp [List.getD_eq_getElem?_getD]

/-- Slice extraction on `[b0, b1] ++ l1 ++ l2 ++ l3` when `l1, l2, l3` each have length `W`. -/
private theorem slot_parts_drop_take {W : ℕ} (b0 b1 : Bool) {l1 l2 l3 : List Bool}
    (h1 : l1.length = W) (h2 : l2.length = W) (h3 : l3.length = W) :
    let bits := [b0, b1] ++ l1 ++ l2 ++ l3
    bits.getD 0 false = b0 ∧ bits.getD 1 false = b1 ∧
      ((bits.drop 2).take W = l1) ∧
      ((bits.drop (2 + W)).take W = l2) ∧
      ((bits.drop (2 + 2 * W)).take W = l3) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.append_assoc]
    exact List.take_left' h1
  · rw [show 2 + W = 2 + W from rfl, ← List.drop_drop]
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.append_assoc]
    rw [List.drop_left' h1]
    exact List.take_left' h2
  · rw [show 2 + 2 * W = (2 + W) + W by omega, ← List.drop_drop, ← List.drop_drop]
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.append_assoc]
    rw [List.drop_left' h1, List.drop_left' h2]
    exact List.take_of_length_le h3.le

/-- Any well-formed gate encodes into a valid slot. -/
theorem validSlot_encodeSlot_some {W : ℕ} {g : GateCode} (hg : g.WellFormed W) :
    validSlot W (encodeSlot W (some g)) = true := by
  match g, hg with
  | (true, t, []), ⟨ht, _⟩ =>
    obtain ⟨hb0, hb1, hd1, hd2, hd3⟩ :=
      slot_parts_drop_take true true (length_oneHot W t) (List.length_replicate (n := W))
        (List.length_replicate (n := W))
    unfold validSlot encodeSlot
    rw [hb0, hb1, hd1, hd2, hd3]
    simp only [slotWidth, List.length_append, List.length_cons, List.length_nil, length_oneHot,
      List.length_replicate, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, count_oneHot_of_lt ht, count_replicate_false, and_self, and_true]
    omega
  | (true, _, _ :: _), ⟨_, hne⟩ => exact absurd hne (List.cons_ne_nil _ _)
  | (false, t, []), ⟨_, _, hlt⟩ =>
    have ht : t < W := hlt t List.mem_cons_self
    obtain ⟨hb0, hb1, hd1, hd2, hd3⟩ :=
      slot_parts_drop_take true false (length_oneHot W t) (List.length_replicate (n := W))
        (List.length_replicate (n := W))
    unfold validSlot encodeSlot
    rw [hb0, hb1, hd1, hd2, hd3]
    simp only [slotWidth, List.length_append, List.length_cons, List.length_nil, length_oneHot,
      List.length_replicate, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range, count_oneHot_of_lt ht,
      count_replicate_false, Nat.zero_le, true_and, and_true]
    refine ⟨by omega, fun i _ => ?_⟩
    simp [List.getD_eq_getElem?_getD]
  | (false, t, [c₁]), ⟨_, hnd, hlt⟩ =>
    have ht : t < W := hlt t (by simp)
    have hc₁ : c₁ < W := hlt c₁ (by simp)
    have htc₁ : t ≠ c₁ := by
      simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd
      exact hnd.1
    obtain ⟨hb0, hb1, hd1, hd2, hd3⟩ :=
      slot_parts_drop_take true false (length_oneHot W t) (length_oneHot W c₁)
        (List.length_replicate (n := W))
    unfold validSlot encodeSlot
    rw [hb0, hb1, hd1, hd2, hd3]
    simp only [slotWidth, List.length_append, List.length_cons, List.length_nil, length_oneHot,
      List.length_replicate, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range, count_oneHot_of_lt ht,
      count_oneHot_of_lt hc₁, count_replicate_false, Nat.zero_le, le_refl, true_and, and_true]
    refine ⟨by omega, fun i hi => ?_⟩
    rw [getD_oneHot, getD_oneHot, List.getD_eq_getElem?_getD, List.getElem?_replicate,
      ite_eq_left hi, Option.getD_some]
    simp only [Bool.and_false, Bool.not_false, and_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases h1 : i = t
    · exact Or.inr fun h => htc₁ (h1 ▸ h.2)
    · exact Or.inl fun h => h1 h.2
  | (false, t, [c₁, c₂]), ⟨_, hnd, hlt⟩ =>
    have ht : t < W := hlt t (by simp)
    have hc₁ : c₁ < W := hlt c₁ (by simp)
    have hc₂ : c₂ < W := hlt c₂ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true] at hnd
    obtain ⟨hb0, hb1, hd1, hd2, hd3⟩ :=
      slot_parts_drop_take true false (length_oneHot W t) (length_oneHot W c₁)
        (length_oneHot W c₂)
    unfold validSlot encodeSlot
    rw [hb0, hb1, hd1, hd2, hd3]
    simp only [slotWidth, List.length_append, List.length_cons, List.length_nil, length_oneHot,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range, count_oneHot_of_lt ht, count_oneHot_of_lt hc₁,
      count_oneHot_of_lt hc₂, le_refl, true_and, and_true]
    refine ⟨by omega, fun i _ => ?_⟩
    simp only [getD_oneHot, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases h1 : i = t
      · exact Or.inr fun h => hnd.1 (Or.inl (h1 ▸ h.2))
      · exact Or.inl fun h => h1 h.2
    · by_cases h1 : i = t
      · exact Or.inr fun h => hnd.1 (Or.inr (h1 ▸ h.2))
      · exact Or.inl fun h => h1 h.2
    · by_cases h1 : i = c₁
      · exact Or.inr fun h => hnd.2 (h1 ▸ h.2)
      · exact Or.inl fun h => h1 h.2
  | (false, _, _ :: _ :: _ :: _), ⟨hlen, _, _⟩ => simp at hlen

/-- An inactive slot (`none`) is valid. -/
theorem validSlot_encodeSlot_none (W : ℕ) : validSlot W (encodeSlot W none) = true := by
  have h1 : ((List.replicate (slotWidth W) false).drop 2).take W = List.replicate W false := by
    rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by unfold slotWidth; omega)]
  have h2 : ((List.replicate (slotWidth W) false).drop (2 + W)).take W =
      List.replicate W false := by
    rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by unfold slotWidth; omega)]
  have h3 : ((List.replicate (slotWidth W) false).drop (2 + 2 * W)).take W =
      List.replicate W false := by
    rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by unfold slotWidth; omega)]
  have hg0 : (List.replicate (slotWidth W) false).getD 0 false = false := by
    simp [List.getD_eq_getElem?_getD, slotWidth]
  have hg1 : (List.replicate (slotWidth W) false).getD 1 false = false := by
    simp [List.getD_eq_getElem?_getD, slotWidth]
  simp only [validSlot, encodeSlot, hg0, hg1, h1, h2, h3, List.length_replicate,
    Bool.not_false, ↓reduceIte, count_replicate_false, decide_true, Bool.and_self]

/-- Encoding a well-formed circuit of length `≤ S` yields a valid circuit description. -/
theorem validCircuit_encodeCircuit {W S : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed W) :
    validCircuit W S (encodeCircuit W S gs) = true := by
  simp only [validCircuit, length_encodeCircuit, decide_true, Bool.true_and, List.all_eq_true,
    List.mem_range]
  intro j hj
  rw [listRow_encodeCircuit gs hj]
  cases h : gs[j]? with
  | none => exact validSlot_encodeSlot_none W
  | some g => exact validSlot_encodeSlot_some (hgs g (List.mem_of_getElem? h))

/-- Decoding an encoded well-formed gate slot recovers the gate. -/
theorem decodeSlot_encodeSlot_some {W : ℕ} {g : GateCode} (hg : g.WellFormed W) :
    decodeSlot W (encodeSlot W (some g)) = some g := by
  match g, hg with
  | (true, t, []), ⟨ht, _⟩ =>
    obtain ⟨hb0, hb1, hd1, -, -⟩ :=
      slot_parts_drop_take true true (length_oneHot W t) (List.length_replicate (n := W))
        (List.length_replicate (n := W))
    unfold decodeSlot encodeSlot
    rw [hb0, hb1, hd1]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, find?_oneHot ht, Option.getD_some]
  | (true, _, _ :: _), ⟨_, hne⟩ => exact absurd hne (List.cons_ne_nil _ _)
  | (false, t, []), ⟨_, _, hlt⟩ =>
    have ht : t < W := hlt t List.mem_cons_self
    obtain ⟨hb0, hb1, hd1, hd2, hd3⟩ :=
      slot_parts_drop_take true false (length_oneHot W t) (List.length_replicate (n := W))
        (List.length_replicate (n := W))
    unfold decodeSlot encodeSlot
    rw [hb0, hb1, hd1, hd2, hd3]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, find?_oneHot ht, Option.getD_some,
      filter_replicate_false, List.append_nil]
  | (false, t, [c₁]), ⟨_, _, hlt⟩ =>
    have ht : t < W := hlt t (by simp)
    have hc₁ : c₁ < W := hlt c₁ (by simp)
    obtain ⟨hb0, hb1, hd1, hd2, hd3⟩ :=
      slot_parts_drop_take true false (length_oneHot W t) (length_oneHot W c₁)
        (List.length_replicate (n := W))
    unfold decodeSlot encodeSlot
    rw [hb0, hb1, hd1, hd2, hd3]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, find?_oneHot ht, Option.getD_some,
      filter_oneHot hc₁, filter_replicate_false, List.append_nil]
  | (false, t, [c₁, c₂]), ⟨_, _, hlt⟩ =>
    have ht : t < W := hlt t (by simp)
    have hc₁ : c₁ < W := hlt c₁ (by simp)
    have hc₂ : c₂ < W := hlt c₂ (by simp)
    obtain ⟨hb0, hb1, hd1, hd2, hd3⟩ :=
      slot_parts_drop_take true false (length_oneHot W t) (length_oneHot W c₁)
        (length_oneHot W c₂)
    unfold decodeSlot encodeSlot
    rw [hb0, hb1, hd1, hd2, hd3]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, find?_oneHot ht, Option.getD_some,
      filter_oneHot hc₁, filter_oneHot hc₂, List.singleton_append]
  | (false, _, _ :: _ :: _ :: _), ⟨hlen, _, _⟩ => simp at hlen

theorem decodeSlot_encodeSlot_none (W : ℕ) : decodeSlot W (encodeSlot W none) = none := by
  have hg0 : (List.replicate (slotWidth W) false).getD 0 false = false := by
    simp [List.getD_eq_getElem?_getD, slotWidth]
  simp only [decodeSlot, encodeSlot, hg0, Bool.not_false, ↓reduceIte]

/-- Filtering `List.range S` through `gs[·]?` recovers `gs` whenever `gs.length ≤ S`. -/
theorem filterMap_range_getElem?_eq_of_length_le {α : Type*} {S : ℕ} {gs : List α}
    (hlen : gs.length ≤ S) : (List.range S).filterMap (fun j => gs[j]?) = gs := by
  induction S, hlen using Nat.le_induction with
  | base =>
    induction gs using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih =>
      rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append,
        List.filterMap_cons, List.filterMap_nil, List.getElem?_append_right le_rfl,
        Nat.sub_self, List.getElem?_cons_zero]
      have hpre : (List.range l.length).filterMap (fun j => (l ++ [a])[j]?) =
          (List.range l.length).filterMap (fun j => l[j]?) :=
        List.filterMap_congr rfl fun j hj => List.getElem?_append_left (List.mem_range.mp hj)
      rw [hpre, ih]
  | succ k hk ih =>
    rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.getElem?_eq_none hk, List.append_nil, ih]

/-- Decoding an encoded well-formed circuit of length `≤ S` recovers `gs` verbatim. -/
theorem decodeCircuit_encodeCircuit {W S : ℕ} {gs : List GateCode}
    (hlen : gs.length ≤ S) (hgs : ∀ g ∈ gs, g.WellFormed W) :
    decodeCircuit W S (encodeCircuit W S gs) = gs := by
  unfold decodeCircuit
  have hmap : (List.range S).filterMap
      (fun j => decodeSlot W (BitString.listRow (slotWidth W) j (encodeCircuit W S gs))) =
      (List.range S).filterMap fun j => gs[j]? := by
    refine List.filterMap_congr rfl fun j hj => ?_
    have hjS : j < S := List.mem_range.mp hj
    rw [listRow_encodeCircuit gs hjS]
    cases h : gs[j]? with
    | none => exact decodeSlot_encodeSlot_none W
    | some g => exact decodeSlot_encodeSlot_some (hgs g (List.mem_of_getElem? h))
  rw [hmap]
  exact filterMap_range_getElem?_eq_of_length_le hlen

/-- Finite representation of one optional gate slot on `W` wires for circuit counting. -/
abbrev GateSlot (W : ℕ) :=
  Option (Bool × Fin W × Option (Fin W) × Option (Fin W))

/-- Decode one finite gate slot on `W` wires back to an optional `GateCode`. -/
@[expose] def decodeGateSlot (W : ℕ) : GateSlot W → Option GateCode
  | none => none
  | some (true, t, _, _) => some (true, t.val, [])
  | some (false, t, none, _) => some (false, t.val, [])
  | some (false, t, some c₁, none) => some (false, t.val, [c₁.val])
  | some (false, t, some c₁, some c₂) => some (false, t.val, [c₁.val, c₂.val])

/-- Decode an `S`-slot tuple into a `GateCode` list of length at most `S`. -/
@[expose] def decodeGateSlotList (W S : ℕ) (f : Fin S → GateSlot W) : List GateCode :=
  (List.ofFn f).filterMap (decodeGateSlot W)

/-- Every well-formed `GateCode` list of length at most `S` on `W` wires arises from some
`Fin S → GateSlot W`. -/
theorem exists_decodeGateSlotList {W S : ℕ} {gs : List GateCode}
    (hlen : gs.length ≤ S) (hwf : ∀ g ∈ gs, g.WellFormed W) :
    ∃ f : Fin S → GateSlot W, decodeGateSlotList W S f = gs := by
  let slotOf (g : GateCode) (hg : g.WellFormed W) : GateSlot W :=
    match g, hg with
    | (true, t, []), ⟨ht, _⟩ => some (true, ⟨t, ht⟩, none, none)
    | (false, t, []), ⟨_, _, hlt⟩ => some (false, ⟨t, hlt t (by simp)⟩, none, none)
    | (false, t, [c₁]), ⟨_, _, hlt⟩ =>
      some (false, ⟨t, hlt t (by simp)⟩, some ⟨c₁, hlt c₁ (by simp)⟩, none)
    | (false, t, [c₁, c₂]), ⟨_, _, hlt⟩ =>
      some (false, ⟨t, hlt t (by simp)⟩, some ⟨c₁, hlt c₁ (by simp)⟩, some ⟨c₂, hlt c₂ (by simp)⟩)
    | (true, _, _ :: _), ⟨_, hne⟩ => absurd hne (List.cons_ne_nil _ _)
    | (false, _, _ :: _ :: _ :: _), ⟨hl, _, _⟩ => absurd hl (by simp)
  have hdec_slot (g : GateCode) (hg : g.WellFormed W) :
      decodeGateSlot W (slotOf g hg) = some g := by
    match g, hg with
    | (true, t, []), ⟨ht, _⟩ => rfl
    | (false, t, []), ⟨_, _, hlt⟩ => rfl
    | (false, t, [c₁]), ⟨_, _, hlt⟩ => rfl
    | (false, t, [c₁, c₂]), ⟨_, _, hlt⟩ => rfl
    | (true, _, _ :: _), ⟨_, hne⟩ => exact absurd hne (List.cons_ne_nil _ _)
    | (false, _, _ :: _ :: _ :: _), ⟨hl, _, _⟩ => exact absurd hl (by simp)
  let f : Fin S → GateSlot W := fun j =>
    if h : j.val < gs.length then slotOf gs[j.val] (hwf _ (List.getElem_mem h)) else none
  refine ⟨f, ?_⟩
  unfold decodeGateSlotList
  have hof : List.ofFn f = (List.range S).map fun j =>
      if h : j < gs.length then slotOf gs[j] (hwf _ (List.getElem_mem h)) else none := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, f]
  have hcongr : (List.range S).filterMap (fun j => decodeGateSlot W
      (if h : j < gs.length then slotOf gs[j] (hwf _ (List.getElem_mem h)) else none)) =
      (List.range S).filterMap fun j => gs[j]? := by
    refine List.filterMap_congr rfl fun j _ => ?_
    by_cases h : j < gs.length
    · rw [dite_eq_left h, List.getElem?_eq_getElem h]; exact hdec_slot _ _
    · rw [dite_eq_right h, List.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl
  rw [hof, List.filterMap_map]
  change (List.range S).filterMap (fun j => decodeGateSlot W
      (if h : j < gs.length then slotOf gs[j] (hwf _ (List.getElem_mem h)) else none)) = gs
  rw [hcongr]
  exact filterMap_range_getElem?_eq_of_length_le hlen

/-- Elementary cardinality upper bound on one `GateSlot W`. -/
theorem card_gateSlot_le (W : ℕ) : Fintype.card (GateSlot W) ≤ 2 * (W + 1) ^ 3 := by
  simp only [GateSlot, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith

private theorem length_filter_range_eq_count {W : ℕ} {l : List Bool} (hl : l.length = W) :
    ((List.range W).filter fun i => l.getD i false).length = l.count true := by
  have h1 : l = (List.range W).map (fun i => l.getD i false) := by
    refine List.ext_getElem (by simp [hl]) fun i hi _ => ?_
    simp [List.getD_eq_getElem?_getD, hi]
  conv_rhs => rw [h1]
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  rfl

private theorem exists_unique_of_count_eq_one {W : ℕ} {l : List Bool} (hl : l.length = W)
    (hc : l.count true = 1) :
    ∃ t < W, ∀ i < W, l.getD i false = decide (i = t) := by
  have hlen : ((List.range W).filter fun i => l.getD i false).length = 1 :=
    (length_filter_range_eq_count hl).trans hc
  obtain ⟨t, ht_eq⟩ := List.length_eq_one_iff.mp hlen
  have ht_mem : t ∈ (List.range W).filter fun i => l.getD i false := by rw [ht_eq]; simp
  rw [List.mem_filter, List.mem_range] at ht_mem
  refine ⟨t, ht_mem.1, fun i hi => ?_⟩
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  constructor
  · intro hli
    have hi_mem : i ∈ (List.range W).filter fun j => l.getD j false :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hi, hli⟩
    rw [ht_eq, List.mem_singleton] at hi_mem
    exact hi_mem
  · rintro rfl; exact ht_mem.2

private theorem all_false_of_count_eq_zero {W : ℕ} {l : List Bool} (hl : l.length = W)
    (hc : l.count true = 0) : ∀ i < W, l.getD i false = false := by
  intro i hi
  have hnot : true ∉ l := List.count_eq_zero.mp hc
  rw [List.getD_eq_getElem _ _ (hl.symm ▸ hi)]
  cases h : l[i]'(hl.symm ▸ hi)
  · rfl
  · exact absurd (h ▸ List.getElem_mem (hl.symm ▸ hi)) hnot

private theorem filter_range_le_one {W : ℕ} {l : List Bool} (hl : l.length = W)
    (hc : l.count true ≤ 1) :
    ((List.range W).filter fun i => l.getD i false).length ≤ 1 :=
  (length_filter_range_eq_count hl).symm ▸ hc

/-- Every gate decoded from a valid slot is well formed on `W` qubits. -/
theorem wellFormed_of_validSlot {W : ℕ} {bits : List Bool} (hv : validSlot W bits = true)
    {g : GateCode} (hg : decodeSlot W bits = some g) : g.WellFormed W := by
  simp only [validSlot, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hlen, hbody⟩ := hv
  have htgt_len : ((bits.drop 2).take W).length = W := by
    rw [List.length_take, List.length_drop, hlen]; unfold slotWidth; omega
  have hc1_len : ((bits.drop (2 + W)).take W).length = W := by
    rw [List.length_take, List.length_drop, hlen]; unfold slotWidth; omega
  have hc2_len : ((bits.drop (2 + 2 * W)).take W).length = W := by
    rw [List.length_take, List.length_drop, hlen]; unfold slotWidth; omega
  by_cases hact : bits.getD 0 false = true
  · simp only [decodeSlot, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
    by_cases hisH : bits.getD 1 false = true
    · simp only [hisH, ↓reduceIte, Option.some.injEq] at hg
      simp only [hisH, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨t, htW, ht_spec⟩ := exists_unique_of_count_eq_one htgt_len hbody.1.1
      rw [find?_range_eq_some htW ht_spec, Option.getD_some] at hg
      subst hg
      exact ⟨htW, rfl⟩
    · have hisHf : bits.getD 1 false = false := Bool.eq_false_iff.mpr hisH
      simp only [hisHf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hg
      simp only [hisHf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_range] at hbody
      obtain ⟨⟨⟨ht1, hc11⟩, hc21⟩, hdisj⟩ := hbody
      obtain ⟨t, htW, ht_spec⟩ := exists_unique_of_count_eq_one htgt_len ht1
      rw [find?_range_eq_some htW ht_spec, Option.getD_some] at hg
      subst hg
      set L1 := (List.range W).filter fun i => ((bits.drop (2 + W)).take W).getD i false
      set L2 := (List.range W).filter fun i => ((bits.drop (2 + 2 * W)).take W).getD i false
      have hL1_le : L1.length ≤ 1 := filter_range_le_one hc1_len hc11
      have hL2_le : L2.length ≤ 1 := filter_range_le_one hc2_len hc21
      have hL1_nd : L1.Nodup := List.nodup_range.filter _
      have hL2_nd : L2.Nodup := List.nodup_range.filter _
      have hL12_disj : ∀ x ∈ L1, x ∉ L2 := by
        intro x hx1 hx2
        rw [List.mem_filter, List.mem_range] at hx1 hx2
        have hd := (hdisj x hx1.1).2
        rw [hx1.2, hx2.2] at hd
        exact Bool.false_ne_true hd
      have ht_not_L1 : t ∉ L1 := by
        intro hmem
        rw [List.mem_filter, List.mem_range] at hmem
        have hd := (hdisj t htW).1.1
        have htt : ((bits.drop 2).take W).getD t false = true := by rw [ht_spec t htW]; simp
        rw [htt, hmem.2] at hd
        exact Bool.false_ne_true hd
      have ht_not_L2 : t ∉ L2 := by
        intro hmem
        rw [List.mem_filter, List.mem_range] at hmem
        have hd := (hdisj t htW).1.2
        have htt : ((bits.drop 2).take W).getD t false = true := by rw [ht_spec t htW]; simp
        rw [htt, hmem.2] at hd
        exact Bool.false_ne_true hd
      refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
      · rw [List.nodup_cons, List.nodup_append]
        exact ⟨by simp [ht_not_L1, ht_not_L2], hL1_nd, hL2_nd,
          fun a ha b hb hab => hL12_disj a ha (hab ▸ hb)⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact htW
        · rcases List.mem_append.mp hi with hi | hi
          · exact List.mem_range.mp (List.mem_filter.mp hi).1
          · exact List.mem_range.mp (List.mem_filter.mp hi).1
  · have hactf : bits.getD 0 false = false := Bool.eq_false_iff.mpr hact
    simp only [decodeSlot, hactf, Bool.not_false, ↓reduceIte, reduceCtorEq] at hg

/-- Every gate in `decodeCircuit W S bits` is well formed when `validCircuit W S bits = true`. -/
theorem wellFormed_decodeCircuit {W S : ℕ} {bits : List Bool} (hv : validCircuit W S bits = true) :
    ∀ g ∈ decodeCircuit W S bits, g.WellFormed W := by
  simp only [validCircuit, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hv
  intro g hg
  obtain ⟨j, hj, hdec⟩ := List.mem_filterMap.mp hg
  exact wellFormed_of_validSlot (hv.2 j (List.mem_range.mp hj)) hdec

/-! ### 2. Exact universal quantum gate codes -/

/-- Three-gate Fredkin (controlled-SWAP) circuit on control `c` and swapped wires `a, b`. -/
@[expose] def fredkinCodes (c a b : ℕ) : List GateCode :=
  [(false, a, [b]), (false, b, [c, a]), (false, a, [b])]

/-- Classical controlled-SWAP layer exchanging `regOff + i` with `hAnc` when `isActive && isH &&
tgt[i]` holds, using scratch qubits `sc0` and `sc0 + 1`. -/
@[expose] def swapLayerCodes (slotOff regOff hAnc sc0 W : ℕ) : List GateCode :=
  [(false, sc0, [slotOff, slotOff + 1])] ++
    ((List.range W).flatMap fun i =>
      [(false, sc0 + 1, [sc0, slotOff + 2 + i])] ++
        fredkinCodes (sc0 + 1) (regOff + i) hAnc ++
        [(false, sc0 + 1, [sc0, slotOff + 2 + i])]) ++
    [(false, sc0, [slotOff, slotOff + 1])]

/-- Reversible control-mask checker: sets `dst` to `1` iff every `i < W` with `ctrl[i] = true` has
`reg[i] = true` (assuming at most one `i < W` has `ctrl[i] = true` and `dst` starts at `0`). -/
@[expose] def ctrlCheckCodes (ctrlOff regOff dst W : ℕ) : List GateCode :=
  (false, dst, []) ::
    ((List.range W).flatMap fun i =>
      [(false, dst, [ctrlOff + i, regOff + i]), (false, dst, [ctrlOff + i])])

/-- Scratch-computation prefix of the classical gate executor (sets `sc0..sc4`). -/
@[expose] def classicalComputeCodes (slotOff regOff sc0 W : ℕ) : List GateCode :=
  [(false, sc0, [slotOff]), (false, sc0, [slotOff, slotOff + 1])] ++
    ctrlCheckCodes (slotOff + 2 + W) regOff (sc0 + 1) W ++
    ctrlCheckCodes (slotOff + 2 + 2 * W) regOff (sc0 + 2) W ++
    [(false, sc0 + 3, [sc0, sc0 + 1]), (false, sc0 + 4, [sc0 + 3, sc0 + 2])]

/-- Classical gate executor for one slot: computes `isActive && !isH && c1OK && c2OK` into
`sc0 + 4`, applies `Toffoli(sc0 + 4, tgt[i] → regOff + i)` for `i < W`, and uncomputes scratch. -/
@[expose] def classicalApplyCodes (slotOff regOff sc0 W : ℕ) : List GateCode :=
  let comp := classicalComputeCodes slotOff regOff sc0 W
  comp ++ ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])) ++
    comp.reverse

/-- Universal quantum circuit for a single gate slot. -/
@[expose] def slotCodes (slotOff regOff hAnc sc0 W : ℕ) : List GateCode :=
  swapLayerCodes slotOff regOff hAnc sc0 W ++
    [(true, hAnc, [])] ++
    swapLayerCodes slotOff regOff hAnc sc0 W ++
    classicalApplyCodes slotOff regOff sc0 W

/-- **Exact universal quantum circuit** executing an `S`-slot circuit on `W` qubits from classical
description bits at `witOff .. witOff + S * slotWidth W - 1` onto data register
`regOff .. regOff + W - 1`, using dedicated Hadamard ancillas `hAncOff .. hAncOff + S - 1` and
`5` reusable scratch ancillas `sc0 .. sc0 + 4`. -/
@[expose] def codes (witOff regOff hAncOff sc0 W S : ℕ) : List GateCode :=
  (List.range S).flatMap fun j =>
    slotCodes (witOff + j * slotWidth W) regOff (hAncOff + j) sc0 W

/-! #### Layout hypothesis and well-formedness -/

/-- Disjoint non-overlapping wire layout for one slot on a register of `N` qubits. -/
structure SlotLayout (N slotOff regOff hAnc sc0 W : ℕ) : Prop where
  slot_end : slotOff + slotWidth W ≤ N
  reg_end : regOff + W ≤ N
  hAnc_lt : hAnc < N
  sc_end : sc0 + 5 ≤ N
  slot_disj_reg : ∀ i < slotWidth W, ∀ j < W, slotOff + i ≠ regOff + j
  slot_disj_hAnc : ∀ i < slotWidth W, slotOff + i ≠ hAnc
  slot_disj_sc : ∀ i < slotWidth W, ∀ k < 5, slotOff + i ≠ sc0 + k
  reg_disj_hAnc : ∀ j < W, regOff + j ≠ hAnc
  reg_disj_sc : ∀ j < W, ∀ k < 5, regOff + j ≠ sc0 + k
  hAnc_disj_sc : ∀ k < 5, hAnc ≠ sc0 + k

/-- Disjoint non-overlapping wire layout for an `S`-slot universal circuit on `N` qubits. -/
structure Layout (N witOff regOff hAncOff sc0 W S : ℕ) : Prop where
  wit_end : witOff + S * slotWidth W ≤ N
  reg_end : regOff + W ≤ N
  hAnc_end : hAncOff + S ≤ N
  sc_end : sc0 + 5 ≤ N
  wit_disj_reg : ∀ i < S * slotWidth W, ∀ j < W, witOff + i ≠ regOff + j
  wit_disj_hAnc : ∀ i < S * slotWidth W, ∀ j < S, witOff + i ≠ hAncOff + j
  wit_disj_sc : ∀ i < S * slotWidth W, ∀ k < 5, witOff + i ≠ sc0 + k
  reg_disj_hAnc : ∀ j < W, ∀ s < S, regOff + j ≠ hAncOff + s
  reg_disj_sc : ∀ j < W, ∀ k < 5, regOff + j ≠ sc0 + k
  hAnc_disj_sc : ∀ s < S, ∀ k < 5, hAncOff + s ≠ sc0 + k

theorem Layout.slot {N witOff regOff hAncOff sc0 W S : ℕ}
    (L : Layout N witOff regOff hAncOff sc0 W S) {j : ℕ} (hj : j < S) :
    SlotLayout N (witOff + j * slotWidth W) regOff (hAncOff + j) sc0 W where
  slot_end := by
    have : (j + 1) * slotWidth W ≤ S * slotWidth W := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, one_mul] at this
    have := L.wit_end; omega
  reg_end := L.reg_end
  hAnc_lt := by have := L.hAnc_end; omega
  sc_end := L.sc_end
  slot_disj_reg := fun i hi r hr => by
    have hlt : j * slotWidth W + i < S * slotWidth W := by
      have : (j + 1) * slotWidth W ≤ S * slotWidth W := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, one_mul] at this; omega
    simpa only [Nat.add_assoc] using L.wit_disj_reg _ hlt r hr
  slot_disj_hAnc := fun i hi => by
    have hlt : j * slotWidth W + i < S * slotWidth W := by
      have : (j + 1) * slotWidth W ≤ S * slotWidth W := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, one_mul] at this; omega
    simpa only [Nat.add_assoc] using L.wit_disj_hAnc _ hlt j hj
  slot_disj_sc := fun i hi k hk => by
    have hlt : j * slotWidth W + i < S * slotWidth W := by
      have : (j + 1) * slotWidth W ≤ S * slotWidth W := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, one_mul] at this; omega
    simpa only [Nat.add_assoc] using L.wit_disj_sc _ hlt k hk
  reg_disj_hAnc := fun r hr => L.reg_disj_hAnc r hr j hj
  reg_disj_sc := L.reg_disj_sc
  hAnc_disj_sc := fun k hk => L.hAnc_disj_sc j hj k hk

theorem isClassical_fredkinCodes {N c a b : ℕ} (hc : c < N) (ha : a < N) (hb : b < N)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    IsClassical N (fredkinCodes c a b) := by
  intro g hg
  simp only [fredkinCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    exact ⟨rfl, by simp [WellFormed, hc, ha, hb, hca, hab, hcb.symm, hab.symm]⟩

theorem isClassical_swapLayerCodes {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W) :
    IsClassical N (swapLayerCodes slotOff regOff hAnc sc0 W) := by
  have hsw0 : 0 < slotWidth W := by unfold slotWidth; omega
  have hsw1 : 1 < slotWidth W := by unfold slotWidth; omega
  have hsc0 : sc0 < N := by have := L.sc_end; omega
  have hsc1 : sc0 + 1 < N := by have := L.sc_end; omega
  have hs0 : slotOff < N := by have := L.slot_end; omega
  have hs1 : slotOff + 1 < N := by have := L.slot_end; omega
  have hsc0_s0 : sc0 ≠ slotOff := fun h => L.slot_disj_sc 0 hsw0 0 (by omega) (by omega)
  have hsc0_s1 : sc0 ≠ slotOff + 1 := fun h => L.slot_disj_sc 1 hsw1 0 (by omega) (by omega)
  have htop : IsClassical N [(false, sc0, [slotOff, slotOff + 1])] := by
    intro g hg; rw [List.mem_singleton.mp hg]
    exact ⟨rfl, by simp [WellFormed, hsc0, hs0, hs1, hsc0_s0, hsc0_s1]⟩
  refine IsClassical.append.mpr
    ⟨IsClassical.append.mpr ⟨htop, IsClassical.flatMap fun i hi => ?_⟩, htop⟩
  have hiW : i < W := List.mem_range.mp hi
  have hswi : 2 + i < slotWidth W := by unfold slotWidth; omega
  have hti : slotOff + 2 + i < N := by have := L.slot_end; omega
  have hri : regOff + i < N := by have := L.reg_end; omega
  have h1 : sc0 + 1 ≠ slotOff + 2 + i := fun h =>
    L.slot_disj_sc (2 + i) hswi 1 (by omega) (by omega)
  have h2 : sc0 ≠ slotOff + 2 + i := fun h =>
    L.slot_disj_sc (2 + i) hswi 0 (by omega) (by omega)
  have h3 : sc0 + 1 ≠ regOff + i := fun h => L.reg_disj_sc i hiW 1 (by omega) h.symm
  have h4 : sc0 + 1 ≠ hAnc := fun h => L.hAnc_disj_sc 1 (by omega) h.symm
  have h5 : regOff + i ≠ hAnc := L.reg_disj_hAnc i hiW
  have htof : IsClassical N [(false, sc0 + 1, [sc0, slotOff + 2 + i])] := by
    intro g hg; rw [List.mem_singleton.mp hg]
    exact ⟨rfl, by simp [WellFormed, hsc1, hsc0, hti, h1, h2]⟩
  exact IsClassical.append.mpr ⟨IsClassical.append.mpr
    ⟨htof, isClassical_fredkinCodes hsc1 hri L.hAnc_lt h3 h4 h5⟩, htof⟩

private theorem wellFormed_toffoli {N t c₁ c₂ : ℕ} (ht : t < N) (h1 : c₁ < N) (h2 : c₂ < N)
    (ht1 : t ≠ c₁) (ht2 : t ≠ c₂) (h12 : c₁ ≠ c₂) :
    WellFormed N ((false, t, [c₁, c₂]) : GateCode) :=
  ⟨by simp, by simp [ht1, ht2, h12], by simp [ht, h1, h2]⟩

private theorem wellFormed_cnot {N t c : ℕ} (ht : t < N) (hc : c < N) (htc : t ≠ c) :
    WellFormed N ((false, t, [c]) : GateCode) :=
  ⟨by simp, by simp [htc], by simp [ht, hc]⟩

theorem isClassical_ctrlCheckCodes {N ctrlOff regOff dst W : ℕ}
    (hc_end : ctrlOff + W ≤ N) (hr_end : regOff + W ≤ N) (hd : dst < N)
    (hcr : ∀ i < W, ctrlOff + i ≠ regOff + i) (hcd : ∀ i < W, ctrlOff + i ≠ dst)
    (hrd : ∀ i < W, regOff + i ≠ dst) :
    IsClassical N (ctrlCheckCodes ctrlOff regOff dst W) := by
  refine IsClassical.cons.mpr ⟨⟨rfl, by simp [WellFormed, hd]⟩, IsClassical.flatMap fun i hi => ?_⟩
  have hiW : i < W := List.mem_range.mp hi
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact ⟨rfl, wellFormed_toffoli hd (by omega) (by omega) (hcd i hiW).symm (hrd i hiW).symm
      (hcr i hiW)⟩
  · exact ⟨rfl, wellFormed_cnot hd (by omega) (hcd i hiW).symm⟩

theorem isClassical_classicalComputeCodes {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W) :
    IsClassical N (classicalComputeCodes slotOff regOff sc0 W) := by
  have hsw0 : 0 < slotWidth W := by unfold slotWidth; omega
  have hsw1 : 1 < slotWidth W := by unfold slotWidth; omega
  have hsc : ∀ k < 5, sc0 + k < N := fun k hk => by have := L.sc_end; omega
  have hsc0 : sc0 < N := by have := L.sc_end; omega
  have hs0 : slotOff < N := by have := L.slot_end; omega
  have hs1 : slotOff + 1 < N := by have := L.slot_end; omega
  have hsc0_s0 : sc0 ≠ slotOff := fun h => L.slot_disj_sc 0 hsw0 0 (by omega) (by omega)
  have hsc0_s1 : sc0 ≠ slotOff + 1 := fun h => L.slot_disj_sc 1 hsw1 0 (by omega) (by omega)
  have h1 : IsClassical N [(false, sc0, [slotOff]), (false, sc0, [slotOff, slotOff + 1])] := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨rfl, wellFormed_cnot hsc0 hs0 hsc0_s0⟩
    · exact ⟨rfl, wellFormed_toffoli hsc0 hs0 hs1 hsc0_s0 hsc0_s1 (by omega)⟩
  have h2 : IsClassical N (ctrlCheckCodes (slotOff + 2 + W) regOff (sc0 + 1) W) :=
    isClassical_ctrlCheckCodes (by have := L.slot_end; unfold slotWidth at this; omega)
      L.reg_end (hsc 1 (by omega))
      (fun i hi => by
        have hlt : 2 + W + i < slotWidth W := by unfold slotWidth; omega
        simpa only [Nat.add_assoc] using L.slot_disj_reg _ hlt i hi)
      (fun i hi => by
        have hlt : 2 + W + i < slotWidth W := by unfold slotWidth; omega
        simpa only [Nat.add_assoc] using L.slot_disj_sc _ hlt 1 (by omega))
      (fun i hi => L.reg_disj_sc i hi 1 (by omega))
  have h3 : IsClassical N (ctrlCheckCodes (slotOff + 2 + 2 * W) regOff (sc0 + 2) W) :=
    isClassical_ctrlCheckCodes (by have := L.slot_end; unfold slotWidth at this; omega)
      L.reg_end (hsc 2 (by omega))
      (fun i hi => by
        have hlt : 2 + 2 * W + i < slotWidth W := by unfold slotWidth; omega
        simpa only [Nat.add_assoc] using L.slot_disj_reg _ hlt i hi)
      (fun i hi => by
        have hlt : 2 + 2 * W + i < slotWidth W := by unfold slotWidth; omega
        simpa only [Nat.add_assoc] using L.slot_disj_sc _ hlt 2 (by omega))
      (fun i hi => L.reg_disj_sc i hi 2 (by omega))
  have h4 : IsClassical N [(false, sc0 + 3, [sc0, sc0 + 1]),
      (false, sc0 + 4, [sc0 + 3, sc0 + 2])] := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨rfl, wellFormed_toffoli (hsc 3 (by omega)) hsc0 (hsc 1 (by omega)) (by omega)
        (by omega) (by omega)⟩
    · exact ⟨rfl, wellFormed_toffoli (hsc 4 (by omega)) (hsc 3 (by omega)) (hsc 2 (by omega))
        (by omega) (by omega) (by omega)⟩
  exact IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨h1, h2⟩, h3⟩, h4⟩

theorem isClassical_classicalApplyCodes {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W) :
    IsClassical N (classicalApplyCodes slotOff regOff sc0 W) := by
  have hcomp := isClassical_classicalComputeCodes L
  have hrev : IsClassical N (classicalComputeCodes slotOff regOff sc0 W).reverse := fun g hg =>
    hcomp g (List.mem_reverse.mp hg)
  have hbody : IsClassical N
      ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])) := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hiW : i < W := List.mem_range.mp hi
    have hswi : 2 + i < slotWidth W := by unfold slotWidth; omega
    have hri : regOff + i < N := by have := L.reg_end; omega
    have hsc4 : sc0 + 4 < N := by have := L.sc_end; omega
    have hti : slotOff + 2 + i < N := by have := L.slot_end; omega
    have h1 : regOff + i ≠ sc0 + 4 := L.reg_disj_sc i hiW 4 (by omega)
    have h2 : regOff + i ≠ slotOff + 2 + i := fun h =>
      L.slot_disj_reg (2 + i) hswi i hiW (by omega)
    have h3 : sc0 + 4 ≠ slotOff + 2 + i := fun h =>
      L.slot_disj_sc (2 + i) hswi 4 (by omega) (by omega)
    exact ⟨rfl, wellFormed_toffoli hri hsc4 hti h1 h2 h3⟩
  exact IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨hcomp, hbody⟩, hrev⟩

theorem wellFormed_slotCodes {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W) :
    ∀ g ∈ slotCodes slotOff regOff hAnc sc0 W, g.WellFormed N := by
  have hsw := isClassical_swapLayerCodes L
  have hcl := isClassical_classicalApplyCodes L
  intro g hg
  simp only [slotCodes, List.mem_append, List.mem_singleton] at hg
  rcases hg with (((hg | rfl) | hg) | hg)
  · exact (hsw g hg).2
  · exact ⟨L.hAnc_lt, rfl⟩
  · exact (hsw g hg).2
  · exact (hcl g hg).2

theorem wellFormed_codes {N witOff regOff hAncOff sc0 W S : ℕ}
    (L : Layout N witOff regOff hAncOff sc0 W S) :
    ∀ g ∈ codes witOff regOff hAncOff sc0 W S, g.WellFormed N := by
  intro g hg
  obtain ⟨j, hj, hgs⟩ := List.mem_flatMap.mp hg
  exact wellFormed_slotCodes (L.slot (List.mem_range.mp hj)) g hgs

/-! ### 3. Polynomial-time constructibility of `validCircuit` and `Universal.codes` -/

theorem computableInPolyTime_validSlot {γ : Type} {enc : γ ↪ List Bool}
    {W : γ → ℕ} {bits : γ → List Bool}
    (hW : ComputableInPolyTime W enc encUnary)
    (hbits : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun x => validSlot (W x) (bits x)) enc encBool := by
  open ComputableInPolyTime in
  have hact : ComputableInPolyTime (fun x => (bits x).getD 0 false) enc encBool :=
    bitsGetDWithInput hbits (const 0) false
  have hisH : ComputableInPolyTime (fun x => (bits x).getD 1 false) enc encBool :=
    bitsGetDWithInput hbits (const 1) false
  have htgt : ComputableInPolyTime (fun x => ((bits x).drop 2).take (W x)) enc encBits :=
    bitsTakeWithInput (bitsDropWithInput hbits (const 2)) hW
  have hc1 : ComputableInPolyTime (fun x => ((bits x).drop (2 + W x)).take (W x)) enc encBits :=
    bitsTakeWithInput (bitsDropWithInput hbits (unary_add' (const 2) hW)) hW
  have hc2 : ComputableInPolyTime (fun x => ((bits x).drop (2 + 2 * W x)).take (W x)) enc encBits :=
    bitsTakeWithInput (bitsDropWithInput hbits (unary_add' (const 2) (unary_mul' (const 2) hW))) hW
  have hcnt (f : γ → List Bool) (hf : ComputableInPolyTime f enc encBits) :
      ComputableInPolyTime (fun x => (f x).count true) enc encUnary :=
    bitsCountWithInput hf (const true)
  have hlen : ComputableInPolyTime (fun x => decide ((bits x).length = slotWidth (W x)))
      enc encBool := by
    unfold slotWidth
    exact decide_eq' (length_bits.comp hbits) (unary_add' (const 2) (unary_mul' (const 3) hW))
  have ht0 := decide_eq' (hcnt _ htgt) (const 0)
  have ht1 := decide_eq' (hcnt _ htgt) (const 1)
  have hc10 := decide_eq' (hcnt _ hc1) (const 0)
  have hc20 := decide_eq' (hcnt _ hc2) (const 0)
  have hc1le := unary_le' (hcnt _ hc1) (const 1)
  have hc2le := unary_le' (hcnt _ hc2) (const 1)
  have hall : ComputableInPolyTime
      (fun x => (List.range (W x)).all fun i =>
        !((((bits x).drop 2).take (W x)).getD i false &&
          (((bits x).drop (2 + W x)).take (W x)).getD i false) &&
        !((((bits x).drop 2).take (W x)).getD i false &&
          (((bits x).drop (2 + 2 * W x)).take (W x)).getD i false) &&
        !((((bits x).drop (2 + W x)).take (W x)).getD i false &&
          (((bits x).drop (2 + 2 * W x)).take (W x)).getD i false))
      enc encBool := by
    have hti := bitsGetDWithInput (htgt.comp (fst enc encUnary)) (snd enc encUnary) false
    have hc1i := bitsGetDWithInput (hc1.comp (fst enc encUnary)) (snd enc encUnary) false
    have hc2i := bitsGetDWithInput (hc2.comp (fst enc encUnary)) (snd enc encUnary) false
    exact allWithInput (range.comp hW)
      (bool_and' (bool_and' (bool_not.comp (bool_and' hti hc1i))
        (bool_not.comp (bool_and' hti hc2i)))
        (bool_not.comp (bool_and' hc1i hc2i)))
  unfold validSlot
  exact bool_and' hlen
    (ite' (bool_not.comp hact)
      (bool_and' (bool_and' (bool_and' (bool_not.comp hisH) ht0) hc10) hc20)
      (ite' hisH (bool_and' (bool_and' ht1 hc10) hc20)
        (bool_and' (bool_and' (bool_and' ht1 hc1le) hc2le) hall)))

theorem computableInPolyTime_validCircuit {γ : Type} {enc : γ ↪ List Bool}
    {W S : γ → ℕ} {bits : γ → List Bool}
    (hW : ComputableInPolyTime W enc encUnary)
    (hS : ComputableInPolyTime S enc encUnary)
    (hbits : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun x => validCircuit (W x) (S x) (bits x)) enc encBool := by
  open ComputableInPolyTime in
  have hsw : ComputableInPolyTime (fun x => slotWidth (W x)) enc encUnary := by
    unfold slotWidth; fun_prop
  have hlen : ComputableInPolyTime (fun x => decide ((bits x).length = S x * slotWidth (W x)))
      enc encBool := decide_eq' (length_bits.comp hbits) (unary_mul' hS hsw)
  have hrow : ComputableInPolyTime
      (fun p : γ × ℕ => BitString.listRow (slotWidth (W p.1)) p.2 (bits p.1))
      (encProd enc encUnary) encBits :=
    bitsRowWithInput (hsw.comp (fst _ _)) (snd _ _) (hbits.comp (fst _ _))
  unfold validCircuit
  exact bool_and' hlen
    (allWithInput (range.comp hS) (computableInPolyTime_validSlot (hW.comp (fst _ _)) hrow))

private theorem computableInPolyTime_fredkinCodes {γ : Type} {enc : γ ↪ List Bool}
    {c a b : γ → ℕ}
    (hc : ComputableInPolyTime c enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => fredkinCodes (c x) (a x) (b x)) enc (encList encGateCode) := by
  unfold fredkinCodes
  fun_prop

private theorem computableInPolyTime_swapLayerCodes {γ : Type} {enc : γ ↪ List Bool}
    {slotOff regOff hAnc sc0 W : γ → ℕ}
    (hs : ComputableInPolyTime slotOff enc encUnary)
    (hr : ComputableInPolyTime regOff enc encUnary)
    (hh : ComputableInPolyTime hAnc enc encUnary)
    (hsc : ComputableInPolyTime sc0 enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary) :
    ComputableInPolyTime (fun x => swapLayerCodes (slotOff x) (regOff x) (hAnc x) (sc0 x) (W x))
      enc (encList encGateCode) := by
  have hstep : ComputableInPolyTime
      (fun p : γ × ℕ =>
        [(false, sc0 p.1 + 1, [sc0 p.1, slotOff p.1 + 2 + p.2])] ++
          fredkinCodes (sc0 p.1 + 1) (regOff p.1 + p.2) (hAnc p.1) ++
          [(false, sc0 p.1 + 1, [sc0 p.1, slotOff p.1 + 2 + p.2])])
      (encProd enc encUnary) (encList encGateCode) := by
    have hfr := computableInPolyTime_fredkinCodes
      (enc := encProd enc encUnary)
      (c := fun p => sc0 p.1 + 1) (a := fun p => regOff p.1 + p.2) (b := fun p => hAnc p.1)
      (by fun_prop) (by fun_prop) (by fun_prop)
    have htof : ComputableInPolyTime
        (fun p : γ × ℕ => [((false, sc0 p.1 + 1, [sc0 p.1, slotOff p.1 + 2 + p.2]) : GateCode)])
        (encProd enc encUnary) (encList encGateCode) := by fun_prop
    exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' htof hfr) htof
  have hmid : ComputableInPolyTime
      (fun x => (List.range (W x)).flatMap fun i =>
        [(false, sc0 x + 1, [sc0 x, slotOff x + 2 + i])] ++
          fredkinCodes (sc0 x + 1) (regOff x + i) (hAnc x) ++
          [(false, sc0 x + 1, [sc0 x, slotOff x + 2 + i])])
      enc (encList encGateCode) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hW) hstep
  have htop : ComputableInPolyTime
      (fun x => [((false, sc0 x, [slotOff x, slotOff x + 1]) : GateCode)])
      enc (encList encGateCode) := by fun_prop
  unfold swapLayerCodes
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' htop hmid) htop

private theorem computableInPolyTime_ctrlCheckCodes {γ : Type} {enc : γ ↪ List Bool}
    {ctrlOff regOff dst W : γ → ℕ}
    (hc : ComputableInPolyTime ctrlOff enc encUnary)
    (hr : ComputableInPolyTime regOff enc encUnary)
    (hd : ComputableInPolyTime dst enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary) :
    ComputableInPolyTime (fun x => ctrlCheckCodes (ctrlOff x) (regOff x) (dst x) (W x))
      enc (encList encGateCode) := by
  have hstep : ComputableInPolyTime
      (fun p : γ × ℕ =>
        [((false, dst p.1, [ctrlOff p.1 + p.2, regOff p.1 + p.2]) : GateCode),
          (false, dst p.1, [ctrlOff p.1 + p.2])])
      (encProd enc encUnary) (encList encGateCode) := by fun_prop
  have hflat : ComputableInPolyTime
      (fun x => (List.range (W x)).flatMap fun i =>
        [((false, dst x, [ctrlOff x + i, regOff x + i]) : GateCode),
          (false, dst x, [ctrlOff x + i])])
      enc (encList encGateCode) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hW) hstep
  unfold ctrlCheckCodes
  exact ComputableInPolyTime.cons' (by fun_prop) hflat

private theorem computableInPolyTime_classicalApplyCodes {γ : Type} {enc : γ ↪ List Bool}
    {slotOff regOff sc0 W : γ → ℕ}
    (hs : ComputableInPolyTime slotOff enc encUnary)
    (hr : ComputableInPolyTime regOff enc encUnary)
    (hsc : ComputableInPolyTime sc0 enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary) :
    ComputableInPolyTime (fun x => classicalApplyCodes (slotOff x) (regOff x) (sc0 x) (W x))
      enc (encList encGateCode) := by
  have hc1 := computableInPolyTime_ctrlCheckCodes
    (ctrlOff := fun x => slotOff x + 2 + W x) (regOff := regOff) (dst := fun x => sc0 x + 1)
    (W := W) (by fun_prop) hr (by fun_prop) hW
  have hc2 := computableInPolyTime_ctrlCheckCodes
    (ctrlOff := fun x => slotOff x + 2 + 2 * W x) (regOff := regOff) (dst := fun x => sc0 x + 2)
    (W := W) (by fun_prop) hr (by fun_prop) hW
  have hcomp : ComputableInPolyTime
      (fun x => classicalComputeCodes (slotOff x) (regOff x) (sc0 x) (W x))
      enc (encList encGateCode) := by
    unfold classicalComputeCodes
    have ha : ComputableInPolyTime
        (fun x => [((false, sc0 x, [slotOff x]) : GateCode),
          (false, sc0 x, [slotOff x, slotOff x + 1])])
        enc (encList encGateCode) := by fun_prop
    have hb : ComputableInPolyTime
        (fun x => [((false, sc0 x + 3, [sc0 x, sc0 x + 1]) : GateCode),
          (false, sc0 x + 4, [sc0 x + 3, sc0 x + 2])])
        enc (encList encGateCode) := by fun_prop
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' ha hc1) hc2) hb
  have hbody : ComputableInPolyTime
      (fun x => (List.range (W x)).map fun i =>
        ((false, regOff x + i, [sc0 x + 4, slotOff x + 2 + i]) : GateCode))
      enc (encList encGateCode) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hW) (by fun_prop)
  have hrev := (ComputableInPolyTime.listReverse encGateCode).comp hcomp
  unfold classicalApplyCodes
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hcomp hbody) hrev

theorem computableInPolyTime_codes {γ : Type} {enc : γ ↪ List Bool}
    {witOff regOff hAncOff sc0 W S : γ → ℕ}
    (hw : ComputableInPolyTime witOff enc encUnary)
    (hr : ComputableInPolyTime regOff enc encUnary)
    (hh : ComputableInPolyTime hAncOff enc encUnary)
    (hs : ComputableInPolyTime sc0 enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary)
    (hS : ComputableInPolyTime S enc encUnary) :
    ComputableInPolyTime
      (fun c => codes (witOff c) (regOff c) (hAncOff c) (sc0 c) (W c) (S c))
      enc (encList encGateCode) := by
  have hslotOff : ComputableInPolyTime
      (fun p : γ × ℕ => witOff p.1 + p.2 * slotWidth (W p.1))
      (encProd enc encUnary) encUnary := by
    unfold slotWidth; fun_prop
  have hsw := computableInPolyTime_swapLayerCodes
    (enc := encProd enc encUnary) hslotOff (hr.comp (.fst _ _))
    (by fun_prop : ComputableInPolyTime (fun p : γ × ℕ => hAncOff p.1 + p.2) _ _)
    (hs.comp (.fst _ _)) (hW.comp (.fst _ _))
  have hcl := computableInPolyTime_classicalApplyCodes
    (enc := encProd enc encUnary) hslotOff (hr.comp (.fst _ _))
    (hs.comp (.fst _ _)) (hW.comp (.fst _ _))
  have hH : ComputableInPolyTime
      (fun p : γ × ℕ => [((true, hAncOff p.1 + p.2, []) : GateCode)])
      (encProd enc encUnary) (encList encGateCode) := by fun_prop
  have hslot : ComputableInPolyTime
      (fun p : γ × ℕ =>
        slotCodes (witOff p.1 + p.2 * slotWidth (W p.1)) (regOff p.1) (hAncOff p.1 + p.2)
          (sc0 p.1) (W p.1))
      (encProd enc encUnary) (encList encGateCode) := by
    unfold slotCodes
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hsw hH) hsw) hcl
  unfold codes
  exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hS) hslot

/-! ### 4. Exact operational semantics of `Universal.codes` -/

/-- Action of a well-formed Fredkin gate on basis strings. -/
private theorem readBit_classicalRun_fredkin {N c a b : ℕ} (_hc : c < N) (ha : a < N) (hb : b < N)
    (hca : c ≠ a) (_hcb : c ≠ b) (hab : a ≠ b) (X : Fin N → Bool) (p : ℕ) :
    readBit (classicalRun (fredkinCodes c a b) X) p =
      if readBit X c then
        if p = a then readBit X b else if p = b then readBit X a else readBit X p
      else readBit X p := by
  simp only [fredkinCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
    target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, ha, hb, and_true]
  by_cases hpa : p = a
  · subst hpa
    simp only [↓reduceIte, hca, hab, hab.symm, decide_true, decide_false,
      Bool.false_and, Bool.xor_false, Bool.true_and]
    cases readBit X c <;> cases readBit X p <;> cases readBit X b <;> rfl
  · by_cases hpb : p = b
    · subst hpb
      simp only [hpa, ↓reduceIte, hca, decide_true, decide_false,
        Bool.false_and, Bool.xor_false, Bool.true_and]
      cases readBit X c <;> cases readBit X a <;> cases readBit X p <;> rfl
    · simp only [hpa, hpb, ↓reduceIte, decide_false, Bool.false_and, Bool.xor_false]
      cases readBit X c <;> rfl

/-- Applying `classicalRun gs` followed by `classicalRun gs.reverse` is the identity on every
classical circuit `gs`. -/
private theorem classicalRun_reverse_classicalRun {N : ℕ} {gs : List GateCode}
    (h : IsClassical N gs) (X : Fin N → Bool) :
    classicalRun gs.reverse (classicalRun gs X) = X := by
  induction gs generalizing X with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨⟨h1, h2⟩, hrest⟩ := IsClassical.cons.mp h
    rw [List.reverse_cons, classicalRun_cons, classicalRun_append, ih hrest, classicalRun_cons,
      classicalRun_nil, classicalStep_classicalStep (target_notMem_of_wellFormed h1 h2)]

/-- Action of `ctrlCheckCodes` when at most one `i < W` has `readBit X (ctrlOff + i) = true` and
`readBit X dst = false`. -/
private theorem readBit_classicalRun_ctrlCheck {N ctrlOff regOff dst W : ℕ}
    (hd : dst < N) (hcd : ∀ i < W, ctrlOff + i ≠ dst) (hrd : ∀ i < W, regOff + i ≠ dst)
    (X : Fin N → Bool) (hXdst : readBit X dst = false)
    (huniq : ∀ i < W, ∀ j < W, readBit X (ctrlOff + i) = true →
      readBit X (ctrlOff + j) = true → i = j) (p : ℕ) :
    readBit (classicalRun (ctrlCheckCodes ctrlOff regOff dst W) X) p =
      if p = dst then
        decide (∀ i < W, readBit X (ctrlOff + i) = true → readBit X (regOff + i) = true)
      else readBit X p := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ W) (Y : Fin N → Bool),
      (∀ i < W, readBit Y (ctrlOff + i) = readBit X (ctrlOff + i)) →
      (∀ i < W, readBit Y (regOff + i) = readBit X (regOff + i)) →
      (∀ q ≠ dst, readBit Y q = readBit X q) →
      ∀ q, readBit (classicalRun ((List.range k).flatMap fun i =>
        [(false, dst, [ctrlOff + i, regOff + i]), (false, dst, [ctrlOff + i])]) Y) q =
        if q = dst then
          (readBit Y dst ^^ decide (∃ i < k, readBit X (ctrlOff + i) = true ∧
            readBit X (regOff + i) = false))
        else readBit X q := by
    intro k
    induction k with
    | zero =>
      intro _ Y _ _ hq q
      simp only [List.range_zero, List.flatMap_nil, classicalRun_nil, Nat.not_lt_zero, false_and,
        exists_false, decide_false, Bool.xor_false]
      split_ifs with hqd
      · subst hqd; rfl
      · exact hq q hqd
    | succ k ih =>
      intro hk Y hYc hYr hq q
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, classicalRun_append]
      set Z := classicalRun ((List.range k).flatMap fun i =>
        [(false, dst, [ctrlOff + i, regOff + i]), (false, dst, [ctrlOff + i])]) Y
      have hZ := ih (by omega) Y hYc hYr hq
      have hZc : readBit Z (ctrlOff + k) = readBit X (ctrlOff + k) := by
        rw [hZ, ite_eq_right (hcd k (by omega))]
      have hZr : readBit Z (regOff + k) = readBit X (regOff + k) := by
        rw [hZ, ite_eq_right (hrd k (by omega))]
      simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
        controls_mk, List.all_cons, List.all_nil, Bool.and_true, hd, and_true]
      by_cases hqd : q = dst
      · subst hqd
        have hne_c : ctrlOff + k ≠ q := hcd k (by omega)
        simp only [↓reduceIte, decide_true, Bool.true_and, decide_eq_false hne_c,
          Bool.false_and, Bool.xor_false, hZc, hZr]
        rw [hZ q, ite_eq_left rfl]
        by_cases hck : readBit X (ctrlOff + k) = true
        · have hprev : ¬ ∃ i < k, readBit X (ctrlOff + i) = true ∧
              readBit X (regOff + i) = false := by
            rintro ⟨i, hik, hci, -⟩
            have := huniq i (by omega) k (by omega) hci hck
            omega
          have hnow : (∃ i < k + 1, readBit X (ctrlOff + i) = true ∧
              readBit X (regOff + i) = false) ↔ readBit X (regOff + k) = false := by
            constructor
            · rintro ⟨i, hik, hci, hri⟩
              have hi : i = k := huniq i (by omega) k (by omega) hci hck
              exact hi ▸ hri
            · intro hrk; exact ⟨k, Nat.lt_succ_self k, hck, hrk⟩
          have hdec : decide (∃ i < k + 1, readBit X (ctrlOff + i) = true ∧
              readBit X (regOff + i) = false) = decide (readBit X (regOff + k) = false) :=
            decide_eq_decide.mpr hnow
          rw [decide_eq_false hprev, Bool.xor_false, hdec]
          by_cases hrx : readBit X (regOff + k) = true
          · simp [hck, hrx]
          · simp [hck, Bool.eq_false_iff.mpr hrx]
        · have hckf : readBit X (ctrlOff + k) = false := Bool.eq_false_iff.mpr hck
          have hnow : (∃ i < k + 1, readBit X (ctrlOff + i) = true ∧
              readBit X (regOff + i) = false) ↔
              ∃ i < k, readBit X (ctrlOff + i) = true ∧ readBit X (regOff + i) = false := by
            constructor
            · rintro ⟨i, hik, hci, hri⟩
              refine ⟨i, ?_, hci, hri⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | rfl
              · exact hlt
              · exact absurd hci hck
            · rintro ⟨i, hik, hci, hri⟩; exact ⟨i, by omega, hci, hri⟩
          have hdec : decide (∃ i < k + 1, readBit X (ctrlOff + i) = true ∧
              readBit X (regOff + i) = false) =
              decide (∃ i < k, readBit X (ctrlOff + i) = true ∧
                readBit X (regOff + i) = false) := decide_eq_decide.mpr hnow
          rw [hdec]
          simp [hckf]
      · simp only [hqd, ↓reduceIte, decide_false, Bool.false_and, Bool.xor_false]
        rw [hZ q, ite_eq_right hqd]
  rw [ctrlCheckCodes, classicalRun_cons]
  set Y := classicalStep (false, dst, []) X
  have hY (q : ℕ) : readBit Y q = if q = dst then true else readBit X q := by
    simp only [Y, readBit_classicalStep, target_mk, controls_mk, List.all_nil, Bool.and_true,
      hd, and_true]
    by_cases hqd : q = dst
    · subst hqd; simp [hXdst]
    · simp [hqd]
  rw [hstep W le_rfl Y
    (fun i hi => by rw [hY, ite_eq_right (hcd i hi)])
    (fun i hi => by rw [hY, ite_eq_right (hrd i hi)])
    (fun q hq => by rw [hY, ite_eq_right hq]) p]
  split_ifs with hpd
  · rw [hY dst, ite_eq_left rfl, Bool.true_xor]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff]
    push Not
    exact forall₂_congr fun i _ => ⟨fun h hc => Bool.eq_true_of_not_eq_false (h hc),
      fun h hc => by rw [h hc]; decide⟩
  · rfl

/-- Basis string obtained by swapping bits `a` and `b` of `X`. -/
private def swapBits {N : ℕ} (a b : ℕ) (X : Fin N → Bool) : Fin N → Bool :=
  fun j => if j.val = a then readBit X b else if j.val = b then readBit X a else X j

private theorem readBit_swapBits {N a b : ℕ} (ha : a < N) (hb : b < N)
    (X : Fin N → Bool) (p : ℕ) :
    readBit (swapBits a b X) p =
      if p = a then readBit X b else if p = b then readBit X a else readBit X p := by
  by_cases hpN : p < N
  · rw [readBit_of_lt _ hpN, swapBits]
    dsimp only
    split_ifs with h1 h2
    · rfl
    · rfl
    · exact (readBit_of_lt X hpN).symm
  · have hpa : p ≠ a := by omega
    have hpb : p ≠ b := by omega
    rw [readBit_of_le _ (not_lt.mp hpN), ite_eq_right hpa, ite_eq_right hpb,
      readBit_of_le _ (not_lt.mp hpN)]

private theorem swapBits_update_right {N a b : ℕ} (ha : a < N) (hb : b < N) (hab : a ≠ b)
    (X : Fin N → Bool) (c : Bool) :
    swapBits a b (Function.update (swapBits a b X) ⟨b, hb⟩ c) =
      Function.update X ⟨a, ha⟩ c := by
  refine funext_readBit fun p => ?_
  rw [readBit_swapBits ha hb]
  have hupd (q : ℕ) (hq : q < N) :
      readBit (Function.update (swapBits a b X) ⟨b, hb⟩ c) q =
        if q = b then c else readBit (swapBits a b X) q := by
    rw [readBit_of_lt _ hq, Function.update_apply]
    by_cases hqb : q = b
    · subst hqb; simp
    · simp [Fin.ext_iff, hqb, readBit_of_lt _ hq]
  have hupdX (q : ℕ) :
      readBit (Function.update X ⟨a, ha⟩ c) q = if q = a then c else readBit X q := by
    by_cases hqN : q < N
    · rw [readBit_of_lt _ hqN, Function.update_apply]
      by_cases hqa : q = a
      · subst hqa; simp
      · simp [Fin.ext_iff, hqa, readBit_of_lt _ hqN]
    · rw [readBit_of_le _ (not_lt.mp hqN), ite_eq_right (by omega),
        readBit_of_le _ (not_lt.mp hqN)]
  rw [hupdX]
  by_cases hpa : p = a
  · subst hpa; simp [hupd b hb]
  · by_cases hpb : p = b
    · subst hpb; simp [hpa, hupd a ha, hab, readBit_swapBits ha hb]
    · by_cases hpN : p < N
      · simp [hpa, hpb, hupd p hpN, readBit_swapBits ha hb]
      · simp [hpa, hpb, readBit_of_le _ (not_lt.mp hpN)]

/-- Structural unpacking of a valid gate slot into its exact wire-mask semantics. -/
private theorem validSlot_cases {W : ℕ} {bits : List Bool} (hv : validSlot W bits = true) :
    (bits.getD 0 false = false ∧ bits.getD 1 false = false ∧ decodeSlot W bits = none) ∨
    (∃ t < W, bits.getD 0 false = true ∧ bits.getD 1 false = true ∧
      (∀ i < W, bits.getD (2 + i) false = decide (i = t)) ∧
      (∀ i < W, bits.getD (2 + W + i) false = false) ∧
      (∀ i < W, bits.getD (2 + 2 * W + i) false = false) ∧
      decodeSlot W bits = some (true, t, [])) ∨
    (∃ t < W, ∃ cs : List ℕ, bits.getD 0 false = true ∧ bits.getD 1 false = false ∧
      (∀ i < W, bits.getD (2 + i) false = decide (i = t)) ∧
      (∀ i < W, ∀ j < W, bits.getD (2 + W + i) false = true →
        bits.getD (2 + W + j) false = true → i = j) ∧
      (∀ i < W, ∀ j < W, bits.getD (2 + 2 * W + i) false = true →
        bits.getD (2 + 2 * W + j) false = true → i = j) ∧
      bits.getD (2 + W + t) false = false ∧
      bits.getD (2 + 2 * W + t) false = false ∧
      (∀ c ∈ cs, c < W ∧ (bits.getD (2 + W + c) false = true ∨
        bits.getD (2 + 2 * W + c) false = true)) ∧
      (∀ i < W, bits.getD (2 + W + i) false = true → i ∈ cs) ∧
      (∀ i < W, bits.getD (2 + 2 * W + i) false = true → i ∈ cs) ∧
      decodeSlot W bits = some (false, t, cs)) := by
  simp only [validSlot, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hlen, hbody⟩ := hv
  have hgetD (off i : ℕ) (hi : i < W) (hoff : off + W ≤ slotWidth W) :
      ((bits.drop off).take W).getD i false = bits.getD (off + i) false := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop, hlen]; omega),
      List.getElem_take, List.getElem_drop,
      List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
  have htgt_len : ((bits.drop 2).take W).length = W := by
    rw [List.length_take, List.length_drop, hlen]; unfold slotWidth; omega
  have hc1_len : ((bits.drop (2 + W)).take W).length = W := by
    rw [List.length_take, List.length_drop, hlen]; unfold slotWidth; omega
  have hc2_len : ((bits.drop (2 + 2 * W)).take W).length = W := by
    rw [List.length_take, List.length_drop, hlen]; unfold slotWidth; omega
  have hfind_unique {t : ℕ} (ht : t < W)
      (hspec : ∀ i < W, ((bits.drop 2).take W).getD i false = decide (i = t)) :
      ((List.range W).find? fun i => ((bits.drop 2).take W).getD i false) = some t :=
    find?_range_eq_some ht hspec
  by_cases hact : bits.getD 0 false = true
  · simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
    by_cases hisH : bits.getD 1 false = true
    · right; left
      simp only [hisH, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨t, htW, ht_spec⟩ := exists_unique_of_count_eq_one htgt_len hbody.1.1
      have hc1_0 := all_false_of_count_eq_zero hc1_len hbody.1.2
      have hc2_0 := all_false_of_count_eq_zero hc2_len hbody.2
      refine ⟨t, htW, hact, hisH,
        fun i hi => (hgetD 2 i hi (by unfold slotWidth; omega)).symm.trans (ht_spec i hi),
        fun i hi => (hgetD (2 + W) i hi (by unfold slotWidth; omega)).symm.trans (hc1_0 i hi),
        fun i hi => (hgetD (2 + 2 * W) i hi (by unfold slotWidth; omega)).symm.trans (hc2_0 i hi),
        ?_⟩
      simp only [decodeSlot, hact, hisH, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hfind_unique htW ht_spec, Option.getD_some]
    · right; right
      have hisHf : bits.getD 1 false = false := Bool.eq_false_iff.mpr hisH
      simp only [hisHf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_range] at hbody
      obtain ⟨⟨⟨ht1, hc11⟩, hc21⟩, hdisj⟩ := hbody
      obtain ⟨t, htW, ht_spec⟩ := exists_unique_of_count_eq_one htgt_len ht1
      have hle_uniq {l : List Bool} (hl : l.length = W) (hc : l.count true ≤ 1) :
          ∀ i < W, ∀ j < W, l.getD i false = true → l.getD j false = true → i = j := by
        intro i hi j hj hli hlj
        have hf := filter_range_le_one hl hc
        set fl := (List.range W).filter fun x => l.getD x false
        have hi_m : i ∈ fl := List.mem_filter.mpr ⟨List.mem_range.mpr hi, hli⟩
        have hj_m : j ∈ fl := List.mem_filter.mpr ⟨List.mem_range.mpr hj, hlj⟩
        cases hfl : fl with
        | nil => rw [hfl] at hi_m; simp at hi_m
        | cons a rest =>
          have hrest : rest = [] := by
            rw [hfl, List.length_cons] at hf
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hrest
          rw [hfl, List.mem_singleton] at hi_m hj_m
          exact hi_m.trans hj_m.symm
      set cs := ((List.range W).filter fun i => ((bits.drop (2 + W)).take W).getD i false) ++
        ((List.range W).filter fun i => ((bits.drop (2 + 2 * W)).take W).getD i false)
      have ht_true : ((bits.drop 2).take W).getD t false = true := by rw [ht_spec t htW]; simp
      have hdt := hdisj t htW
      have hc1t : bits.getD (2 + W + t) false = false := by
        rw [← hgetD (2 + W) t htW (by unfold slotWidth; omega)]
        have h1 := hdt.1.1
        rw [ht_true, Bool.true_and, Bool.not_eq_true'] at h1
        exact h1
      have hc2t : bits.getD (2 + 2 * W + t) false = false := by
        rw [← hgetD (2 + 2 * W) t htW (by unfold slotWidth; omega)]
        have h2 := hdt.1.2
        rw [ht_true, Bool.true_and, Bool.not_eq_true'] at h2
        exact h2
      refine ⟨t, htW, cs, hact, hisHf,
        fun i hi => (hgetD 2 i hi (by unfold slotWidth; omega)).symm.trans (ht_spec i hi),
        fun i hi j hj h1 h2 => hle_uniq hc1_len hc11 i hi j hj
          ((hgetD (2 + W) i hi (by unfold slotWidth; omega)).trans h1)
          ((hgetD (2 + W) j hj (by unfold slotWidth; omega)).trans h2),
        fun i hi j hj h1 h2 => hle_uniq hc2_len hc21 i hi j hj
          ((hgetD (2 + 2 * W) i hi (by unfold slotWidth; omega)).trans h1)
          ((hgetD (2 + 2 * W) j hj (by unfold slotWidth; omega)).trans h2),
        hc1t, hc2t, ?_, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · rw [List.mem_filter, List.mem_range] at hc
          exact ⟨hc.1, Or.inl ((hgetD (2 + W) c hc.1 (by unfold slotWidth; omega)).symm.trans hc.2)⟩
        · rw [List.mem_filter, List.mem_range] at hc
          exact ⟨hc.1,
            Or.inr ((hgetD (2 + 2 * W) c hc.1 (by unfold slotWidth; omega)).symm.trans hc.2)⟩
      · intro i hi h1
        exact List.mem_append_left _ (List.mem_filter.mpr
          ⟨List.mem_range.mpr hi, (hgetD (2 + W) i hi (by unfold slotWidth; omega)).trans h1⟩)
      · intro i hi h2
        exact List.mem_append_right _ (List.mem_filter.mpr
          ⟨List.mem_range.mpr hi, (hgetD (2 + 2 * W) i hi (by unfold slotWidth; omega)).trans h2⟩)
      · simp only [decodeSlot, hact, hisHf, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hfind_unique htW ht_spec, Option.getD_some, cs]
  · left
    have hactf : bits.getD 0 false = false := Bool.eq_false_iff.mpr hact
    simp only [hactf, Bool.not_false, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hbody
    exact ⟨hactf, hbody.1.1.1, by simp only [decodeSlot, hactf, Bool.not_false, ↓reduceIte]⟩

/-- Action of a single `i`-iteration inside `swapLayerCodes`. -/
private theorem classicalRun_swapLayer_iter {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W) {i : ℕ} (hi : i < W)
    (X : Fin N → Bool) (hXsc1 : readBit X (sc0 + 1) = false) :
    classicalRun ([(false, sc0 + 1, [sc0, slotOff + 2 + i])] ++
        fredkinCodes (sc0 + 1) (regOff + i) hAnc ++
        [(false, sc0 + 1, [sc0, slotOff + 2 + i])]) X =
      if readBit X sc0 && readBit X (slotOff + 2 + i) then
        swapBits (regOff + i) hAnc X
      else X := by
  have hsc0 : sc0 < N := by have := L.sc_end; omega
  have hsc1 : sc0 + 1 < N := by have := L.sc_end; omega
  have hri : regOff + i < N := by have := L.reg_end; omega
  have hswi : 2 + i < slotWidth W := by unfold slotWidth; omega
  have h1 : sc0 + 1 ≠ regOff + i := fun h => L.reg_disj_sc i hi 1 (by omega) h.symm
  have h2 : sc0 + 1 ≠ hAnc := fun h => L.hAnc_disj_sc 1 (by omega) h.symm
  have h3 : regOff + i ≠ hAnc := L.reg_disj_hAnc i hi
  have h4 : sc0 ≠ sc0 + 1 := by omega
  have h5 : slotOff + 2 + i ≠ sc0 + 1 := fun h =>
    L.slot_disj_sc (2 + i) hswi 1 (by omega) (by omega)
  have h6 : sc0 ≠ regOff + i := fun h => L.reg_disj_sc i hi 0 (by omega) h.symm
  have h7 : sc0 ≠ hAnc := fun h => L.hAnc_disj_sc 0 (by omega) h.symm
  have h8 : slotOff + 2 + i ≠ regOff + i := fun h =>
    L.slot_disj_reg (2 + i) hswi i hi (by omega)
  have h9 : slotOff + 2 + i ≠ hAnc := fun h =>
    L.slot_disj_hAnc (2 + i) hswi (by omega)
  refine funext_readBit fun p => ?_
  rw [classicalRun_append, classicalRun_append]
  set Y := classicalRun [(false, sc0 + 1, [sc0, slotOff + 2 + i])] X
  set Z := classicalRun (fredkinCodes (sc0 + 1) (regOff + i) hAnc) Y
  have hY (q : ℕ) : readBit Y q =
      if q = sc0 + 1 then readBit X sc0 && readBit X (slotOff + 2 + i) else readBit X q := by
    simp only [Y, classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
      controls_mk, List.all_cons, List.all_nil, Bool.and_true, hsc1, and_true]
    by_cases hq : q = sc0 + 1
    · subst hq; simp [hXsc1]
    · simp [hq]
  have hZ (q : ℕ) : readBit Z q =
      if readBit X sc0 && readBit X (slotOff + 2 + i) then
        if q = regOff + i then readBit X hAnc
        else if q = hAnc then readBit X (regOff + i)
        else readBit Y q
      else readBit Y q := by
    rw [readBit_classicalRun_fredkin hsc1 hri L.hAnc_lt h1 h2 h3 Y q, hY (sc0 + 1), ite_eq_left rfl,
      hY (regOff + i), ite_eq_right h1.symm, hY hAnc, ite_eq_right h2.symm]
  have hZsc0 : readBit Z sc0 = readBit X sc0 := by
    rw [hZ sc0, ite_eq_right h6, ite_eq_right h7, hY sc0, ite_eq_right h4]; split_ifs <;> rfl
  have hZti : readBit Z (slotOff + 2 + i) = readBit X (slotOff + 2 + i) := by
    rw [hZ (slotOff + 2 + i), ite_eq_right h8, ite_eq_right h9, hY (slotOff + 2 + i),
      ite_eq_right h5]
    split_ifs <;> rfl
  simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk, controls_mk,
    List.all_cons, List.all_nil, Bool.and_true, hsc1, and_true, hZsc0, hZti]
  by_cases hcond : (readBit X sc0 && readBit X (slotOff + 2 + i)) = true
  · simp only [hcond, ↓reduceIte]
    rw [readBit_swapBits hri L.hAnc_lt X p, hZ p, ite_eq_left hcond, hY p]
    by_cases hp : p = sc0 + 1
    · subst hp; simp [h1, h2, hcond, hXsc1]
    · simp [hp]
  · have hcf : (readBit X sc0 && readBit X (slotOff + 2 + i)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    rw [hZ p, ite_eq_right hcond, hY p]
    by_cases hp : p = sc0 + 1
    · subst hp
      simp only [↓reduceIte, hcf, hXsc1, decide_true, Bool.and_false, Bool.xor_false]
    · simp [hp]

/-- Action of `swapLayerCodes` on a basis state matching a valid gate slot with zero scratch. -/
private theorem classicalRun_swapLayer {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W)
    {bits : List Bool} (hv : validSlot W bits = true)
    (X : Fin N → Bool)
    (hXslot : ∀ i < slotWidth W, readBit X (slotOff + i) = bits.getD i false)
    (hXsc : ∀ k < 5, readBit X (sc0 + k) = false) :
    classicalRun (swapLayerCodes slotOff regOff hAnc sc0 W) X =
      match decodeSlot W bits with
      | some (true, t, []) => swapBits (regOff + t) hAnc X
      | _ => X := by
  have hsc0 : sc0 < N := by have := L.sc_end; omega
  have hsw0 : 0 < slotWidth W := by unfold slotWidth; omega
  have hsw1 : 1 < slotWidth W := by unfold slotWidth; omega
  have hs0 : readBit X slotOff = bits.getD 0 false := by simpa using hXslot 0 hsw0
  have hs1 : readBit X (slotOff + 1) = bits.getD 1 false := hXslot 1 hsw1
  rw [swapLayerCodes, classicalRun_append, classicalRun_append]
  set Y0 := classicalRun [(false, sc0, [slotOff, slotOff + 1])] X
  have hY0 (q : ℕ) : readBit Y0 q =
      if q = sc0 then bits.getD 0 false && bits.getD 1 false else readBit X q := by
    simp only [Y0, classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
      controls_mk, List.all_cons, List.all_nil, Bool.and_true, hsc0, and_true, hs0, hs1]
    by_cases hq : q = sc0
    · subst hq; simpa using congrArg (· ^^ _) (hXsc 0 (by omega))
    · simp [hq]
  have hloop_noop (hfalse : (bits.getD 0 false && bits.getD 1 false) = false) :
      classicalRun ((List.range W).flatMap fun i =>
        [(false, sc0 + 1, [sc0, slotOff + 2 + i])] ++
          fredkinCodes (sc0 + 1) (regOff + i) hAnc ++
          [(false, sc0 + 1, [sc0, slotOff + 2 + i])]) Y0 = Y0 := by
    have hY0_eq : Y0 = X := funext_readBit fun q => by
      rw [hY0 q, hfalse]; split_ifs with hq; · exact (hq ▸ hXsc 0 (by omega)).symm
      · rfl
    rw [hY0_eq, classicalRun_flatMap]
    suffices ∀ l : List ℕ, (∀ i ∈ l, i < W) →
        l.foldl (fun Y i => classicalRun ([(false, sc0 + 1, [sc0, slotOff + 2 + i])] ++
          fredkinCodes (sc0 + 1) (regOff + i) hAnc ++
          [(false, sc0 + 1, [sc0, slotOff + 2 + i])]) Y) X = X from
      this (List.range W) fun i hi => List.mem_range.mp hi
    intro l hl
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldl_cons, classicalRun_swapLayer_iter L (hl i List.mem_cons_self) X
        (hXsc 1 (by omega))]
      have hsc0f : readBit X sc0 = false := by simpa using hXsc 0 (by omega)
      rw [hsc0f, Bool.false_and, ite_eq_right Bool.false_ne_true]
      exact ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
  rcases validSlot_cases hv with ⟨h0, h1, hdec⟩ | ⟨t, htW, h0, h1, htgt, -, -, hdec⟩ |
      ⟨t, htW, cs, h0, h1, -, -, -, -, -, -, -, -, hdec⟩
  · rw [hdec, hloop_noop (by rw [h0]; rfl)]
    refine funext_readBit fun p => ?_
    simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk, controls_mk,
      List.all_cons, List.all_nil, Bool.and_true, hsc0, and_true, hY0, h0, Bool.false_and]
    have hne0 : slotOff ≠ sc0 := fun h => L.slot_disj_sc 0 hsw0 0 (by omega) (by omega)
    have hne1 : slotOff + 1 ≠ sc0 := fun h => L.slot_disj_sc 1 hsw1 0 (by omega) (by omega)
    rw [ite_eq_right hne0, ite_eq_right hne1, hs0, h0, Bool.false_and, Bool.and_false,
      Bool.xor_false]
    split_ifs with hp
    · subst hp; have h0sc := hXsc 0 (by omega); simpa using h0sc.symm
    · rfl
  · rw [hdec, classicalRun_flatMap]
    have hY0_sc0 : readBit Y0 sc0 = true := by rw [hY0 sc0, ite_eq_left rfl, h0, h1]; rfl
    have hY0_sc1 : readBit Y0 (sc0 + 1) = false := by
      rw [hY0 (sc0 + 1), ite_eq_right (by omega)]; exact hXsc 1 (by omega)
    have hY0_slot (i : ℕ) (hi : i < W) : readBit Y0 (slotOff + 2 + i) = decide (i = t) := by
      have hswi : 2 + i < slotWidth W := by unfold slotWidth; omega
      have hne : slotOff + 2 + i ≠ sc0 := fun h =>
        L.slot_disj_sc (2 + i) hswi 0 (by omega) (by omega)
      rw [hY0, ite_eq_right hne, show slotOff + 2 + i = slotOff + (2 + i) by omega, hXslot _ hswi,
        htgt i hi]
    have hfold : ∀ (k : ℕ) (hk : k ≤ W),
        (List.range k).foldl (fun Y i => classicalRun ([(false, sc0 + 1, [sc0, slotOff + 2 + i])] ++
          fredkinCodes (sc0 + 1) (regOff + i) hAnc ++
          [(false, sc0 + 1, [sc0, slotOff + 2 + i])]) Y) Y0 =
          if t < k then swapBits (regOff + t) hAnc Y0 else Y0 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
        by_cases htk : t < k
        · rw [ite_eq_left htk, ite_eq_left (by omega : t < k + 1)]
          have hrt : regOff + t < N := by have := L.reg_end; omega
          have hne_rt : regOff + t ≠ hAnc := L.reg_disj_hAnc t htW
          have hZsc1 : readBit (swapBits (regOff + t) hAnc Y0) (sc0 + 1) = false := by
            rw [readBit_swapBits hrt L.hAnc_lt,
              ite_eq_right (fun h => L.reg_disj_sc t htW 1 (by omega) h.symm),
              ite_eq_right (fun h => L.hAnc_disj_sc 1 (by omega) h.symm), hY0_sc1]
          rw [classicalRun_swapLayer_iter L (by omega) _ hZsc1]
          have hswk : 2 + k < slotWidth W := by unfold slotWidth; omega
          have hZk : readBit (swapBits (regOff + t) hAnc Y0) (slotOff + 2 + k) = false := by
            rw [readBit_swapBits hrt L.hAnc_lt,
              ite_eq_right (fun h => L.slot_disj_reg (2 + k) hswk t htW (by omega)),
              ite_eq_right (fun h => L.slot_disj_hAnc (2 + k) hswk (by omega)),
              hY0_slot k (by omega), decide_eq_false (by omega)]
          rw [hZk, Bool.and_false, ite_eq_right Bool.false_ne_true]
        · rw [ite_eq_right htk, classicalRun_swapLayer_iter L (by omega) Y0 hY0_sc1, hY0_sc0,
            hY0_slot k (by omega), Bool.true_and]
          by_cases hkeq : k = t
          · subst hkeq; simp
          · simp [hkeq, show ¬ t < k + 1 by omega]
    rw [hfold W le_rfl, ite_eq_left htW]
    have hrt : regOff + t < N := by have := L.reg_end; omega
    have hne_rt : regOff + t ≠ hAnc := L.reg_disj_hAnc t htW
    have hne_s0 : slotOff ≠ sc0 := fun h => L.slot_disj_sc 0 hsw0 0 (by omega) (by omega)
    have hne_s1 : slotOff + 1 ≠ sc0 := fun h => L.slot_disj_sc 1 hsw1 0 (by omega) (by omega)
    have hne_rt_s0 : slotOff ≠ regOff + t := fun h => L.slot_disj_reg 0 hsw0 t htW (by omega)
    have hne_rt_s1 : slotOff + 1 ≠ regOff + t := fun h => L.slot_disj_reg 1 hsw1 t htW (by omega)
    have hne_h_s0 : slotOff ≠ hAnc := fun h => L.slot_disj_hAnc 0 hsw0 (by omega)
    have hne_h_s1 : slotOff + 1 ≠ hAnc := fun h => L.slot_disj_hAnc 1 hsw1 (by omega)
    have hne_rt_sc0 : sc0 ≠ regOff + t := fun h => L.reg_disj_sc t htW 0 (by omega) h.symm
    have hne_h_sc0 : sc0 ≠ hAnc := fun h => L.hAnc_disj_sc 0 (by omega) h.symm
    refine funext_readBit fun p => ?_
    simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk, controls_mk,
      List.all_cons, List.all_nil, Bool.and_true, hsc0, and_true]
    rw [readBit_swapBits hrt L.hAnc_lt Y0 slotOff, ite_eq_right hne_rt_s0, ite_eq_right hne_h_s0,
      hY0 slotOff, ite_eq_right hne_s0, hs0, h0,
      readBit_swapBits hrt L.hAnc_lt Y0 (slotOff + 1), ite_eq_right hne_rt_s1,
      ite_eq_right hne_h_s1, hY0 (slotOff + 1), ite_eq_right hne_s1, hs1, h1, Bool.and_true,
      Bool.and_true, readBit_swapBits hrt L.hAnc_lt Y0 p, readBit_swapBits hrt L.hAnc_lt X p]
    by_cases hp : p = sc0
    · subst hp
      simp only [ite_eq_right hne_rt_sc0, ite_eq_right hne_h_sc0, hY0_sc0, Bool.true_xor]
      have h0sc := hXsc 0 (by omega)
      simpa using h0sc.symm
    · rw [decide_eq_false hp, Bool.xor_false]
      split_ifs with h1' h2'
      · rw [hY0 hAnc, ite_eq_right hne_h_sc0.symm]
      · rw [hY0 (regOff + t), ite_eq_right hne_rt_sc0.symm]
      · rw [hY0 p, ite_eq_right hp]
  · rw [hdec, hloop_noop (by rw [h1, Bool.and_false])]
    refine funext_readBit fun p => ?_
    simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk, controls_mk,
      List.all_cons, List.all_nil, Bool.and_true, hsc0, and_true, hY0, h1, Bool.and_false]
    have hne0 : slotOff ≠ sc0 := fun h => L.slot_disj_sc 0 hsw0 0 (by omega) (by omega)
    have hne1 : slotOff + 1 ≠ sc0 := fun h => L.slot_disj_sc 1 hsw1 0 (by omega) (by omega)
    rw [ite_eq_right hne0, ite_eq_right hne1, hs1, h1, Bool.and_false, Bool.and_false,
      Bool.xor_false]
    split_ifs with hp
    · subst hp; have h0sc := hXsc 0 (by omega); simpa using h0sc.symm
    · rfl

/-- Exact action of `classicalApplyCodes` on a basis state matching a valid gate slot with zero
scratch: applies `classicalStep (false, t, cs)` on `regOff..regOff+W-1` when the slot is classical,
and acts as the identity otherwise. -/
private theorem classicalRun_classicalApply {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W)
    {bits : List Bool} (hv : validSlot W bits = true)
    (X : Fin N → Bool)
    (hXslot : ∀ i < slotWidth W, readBit X (slotOff + i) = bits.getD i false)
    (hXsc : ∀ k < 5, readBit X (sc0 + k) = false) :
    classicalRun (classicalApplyCodes slotOff regOff sc0 W) X =
      match decodeSlot W bits with
      | some (false, t, cs) => classicalStep (false, regOff + t, cs.map (· + regOff)) X
      | _ => X := by
  have hcomp_cl := isClassical_classicalComputeCodes L
  have hsc : ∀ k < 5, sc0 + k < N := fun k hk => by have := L.sc_end; omega
  have hsw0 : 0 < slotWidth W := by unfold slotWidth; omega
  have hsw1 : 1 < slotWidth W := by unfold slotWidth; omega
  have hcompute_eff : ∀ (Z : Fin N → Bool),
      (∀ i < slotWidth W, readBit Z (slotOff + i) = bits.getD i false) →
      (∀ k < 5, readBit Z (sc0 + k) = false) →
      (∀ q, (∀ k < 5, q ≠ sc0 + k) →
        readBit (classicalRun (classicalComputeCodes slotOff regOff sc0 W) Z) q = readBit Z q) ∧
      (readBit (classicalRun (classicalComputeCodes slotOff regOff sc0 W) Z) sc0 =
        (bits.getD 0 false && !bits.getD 1 false)) ∧
      ((∀ i < W, ∀ j < W, bits.getD (2 + W + i) false = true →
          bits.getD (2 + W + j) false = true → i = j) →
        readBit (classicalRun (classicalComputeCodes slotOff regOff sc0 W) Z) (sc0 + 1) =
          decide (∀ i < W, bits.getD (2 + W + i) false = true → readBit Z (regOff + i) = true)) ∧
      ((∀ i < W, ∀ j < W, bits.getD (2 + 2 * W + i) false = true →
          bits.getD (2 + 2 * W + j) false = true → i = j) →
        readBit (classicalRun (classicalComputeCodes slotOff regOff sc0 W) Z) (sc0 + 2) =
          decide (∀ i < W, bits.getD (2 + 2 * W + i) false = true →
            readBit Z (regOff + i) = true)) ∧
      (readBit (classicalRun (classicalComputeCodes slotOff regOff sc0 W) Z) (sc0 + 3) =
        (readBit (classicalRun (classicalComputeCodes slotOff regOff sc0 W) Z) sc0 &&
          readBit (classicalRun (classicalComputeCodes slotOff regOff sc0 W) Z) (sc0 + 1))) ∧
      (readBit (classicalRun (classicalComputeCodes slotOff regOff sc0 W) Z) (sc0 + 4) =
        (readBit (classicalRun (classicalComputeCodes slotOff regOff sc0 W) Z) (sc0 + 3) &&
          readBit (classicalRun (classicalComputeCodes slotOff regOff sc0 W) Z) (sc0 + 2))) := by
    intro Z hZslot hZsc
    unfold classicalComputeCodes
    rw [classicalRun_append, classicalRun_append, classicalRun_append]
    set Z1 := classicalRun [(false, sc0, [slotOff]), (false, sc0, [slotOff, slotOff + 1])] Z
    set Z2 := classicalRun (ctrlCheckCodes (slotOff + 2 + W) regOff (sc0 + 1) W) Z1
    set Z3 := classicalRun (ctrlCheckCodes (slotOff + 2 + 2 * W) regOff (sc0 + 2) W) Z2
    set Z4 := classicalRun [(false, sc0 + 3, [sc0, sc0 + 1]),
      (false, sc0 + 4, [sc0 + 3, sc0 + 2])] Z3
    have hs0 : readBit Z slotOff = bits.getD 0 false := by simpa using hZslot 0 hsw0
    have hs1 : readBit Z (slotOff + 1) = bits.getD 1 false := hZslot 1 hsw1
    have hZ1 (q : ℕ) : readBit Z1 q =
        if q = sc0 then bits.getD 0 false && !bits.getD 1 false else readBit Z q := by
      have hsc0 : sc0 < N := by have := L.sc_end; omega
      have hne0 : slotOff ≠ sc0 := fun h => L.slot_disj_sc 0 hsw0 0 (by omega) (by omega)
      have hne1 : slotOff + 1 ≠ sc0 := fun h => L.slot_disj_sc 1 hsw1 0 (by omega) (by omega)
      simp only [Z1, classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
        controls_mk, List.all_cons, List.all_nil, Bool.and_true, hsc0, and_true,
        hne0, hne1, decide_false, Bool.false_and, Bool.xor_false, hs0, hs1]
      by_cases hq : q = sc0
      · subst q
        have hz0 : readBit Z sc0 = false := by simpa using hZsc 0 (by omega)
        simp only [↓reduceIte, decide_true, Bool.true_and, hz0]
        cases bits.getD 0 false <;> cases bits.getD 1 false <;> rfl
      · simp [hq]
    have hZ2_off (q : ℕ) (hq : q ≠ sc0 + 1) : readBit Z2 q = readBit Z1 q := by
      refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) Z1
      simp only [ctrlCheckCodes, List.mem_cons, List.mem_flatMap, List.mem_range] at hg
      rcases hg with rfl | ⟨_, _, hg⟩
      · exact hq.symm
      · simp only [List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> exact hq.symm
    have hZ3_off (q : ℕ) (hq : q ≠ sc0 + 2) : readBit Z3 q = readBit Z2 q := by
      refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) Z2
      simp only [ctrlCheckCodes, List.mem_cons, List.mem_flatMap, List.mem_range] at hg
      rcases hg with rfl | ⟨_, _, hg⟩
      · exact hq.symm
      · simp only [List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> exact hq.symm
    have hZ4 (q : ℕ) : readBit Z4 q =
        if q = sc0 + 4 then (readBit Z3 sc0 && readBit Z3 (sc0 + 1)) && readBit Z3 (sc0 + 2)
        else if q = sc0 + 3 then readBit Z3 sc0 && readBit Z3 (sc0 + 1)
        else readBit Z3 q := by
      have hz33 : readBit Z3 (sc0 + 3) = false := by
        rw [hZ3_off _ (by omega), hZ2_off _ (by omega), hZ1 _ , ite_eq_right (by omega)]
        exact hZsc 3 (by omega)
      have hz34 : readBit Z3 (sc0 + 4) = false := by
        rw [hZ3_off _ (by omega), hZ2_off _ (by omega), hZ1 _ , ite_eq_right (by omega)]
        exact hZsc 4 (by omega)
      simp only [Z4, classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
        controls_mk, List.all_cons, List.all_nil, Bool.and_true, hsc 3 (by omega),
        hsc 4 (by omega), and_true]
      by_cases h4 : q = sc0 + 4
      · subst h4
        simp only [↓reduceIte, show sc0 + 4 ≠ sc0 + 3 by omega, show sc0 + 2 ≠ sc0 + 3 by omega,
          decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.xor_false, hz33, hz34,
          Bool.false_xor]
      · by_cases h3 : q = sc0 + 3
        · subst h3
          simp only [h4, ↓reduceIte, decide_true, decide_false, Bool.true_and, Bool.false_and,
            Bool.xor_false, hz33, Bool.false_xor]
        · simp [h4, h3]
    have hZ3_sc0 : readBit Z3 sc0 = (bits.getD 0 false && !bits.getD 1 false) := by
      rw [hZ3_off _ (by omega), hZ2_off _ (by omega), hZ1 _, ite_eq_left rfl]
    refine ⟨fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hZ4 q, ite_eq_right (hq 4 (by omega)), ite_eq_right (hq 3 (by omega)),
        hZ3_off q (hq 2 (by omega)), hZ2_off q (hq 1 (by omega)), hZ1 q,
        ite_eq_right (by simpa using hq 0 (by omega))]
    · rw [hZ4 sc0, ite_eq_right (by omega), ite_eq_right (by omega), hZ3_sc0]
    · intro huniq
      rw [hZ4 (sc0 + 1), ite_eq_right (by omega), ite_eq_right (by omega), hZ3_off _ (by omega)]
      have hZ1_c1 (i : ℕ) (hi : i < W) :
          readBit Z1 (slotOff + 2 + W + i) = bits.getD (2 + W + i) false := by
        have hlt : 2 + W + i < slotWidth W := by unfold slotWidth; omega
        rw [hZ1, ite_eq_right (fun h => L.slot_disj_sc _ hlt 0 (by omega) (by omega)),
          show slotOff + 2 + W + i = slotOff + (2 + W + i) by omega, hZslot _ hlt]
      have hZ1_reg (i : ℕ) (hi : i < W) : readBit Z1 (regOff + i) = readBit Z (regOff + i) := by
        rw [hZ1, ite_eq_right (fun h => L.reg_disj_sc i hi 0 (by omega) (by omega))]
      rw [readBit_classicalRun_ctrlCheck (hsc 1 (by omega))
        (fun i hi => by
          have hlt : 2 + W + i < slotWidth W := by unfold slotWidth; omega
          simpa only [Nat.add_assoc] using L.slot_disj_sc _ hlt 1 (by omega))
        (fun i hi => L.reg_disj_sc i hi 1 (by omega)) Z1
        (by rw [hZ1, ite_eq_right (by omega)]; exact hZsc 1 (by omega))
        (fun i hi j hj h1 h2 => huniq i hi j hj (hZ1_c1 i hi ▸ h1) (hZ1_c1 j hj ▸ h2))
        (sc0 + 1), ite_eq_left rfl]
      refine decide_eq_decide.mpr (forall₂_congr fun i hi => ?_)
      rw [hZ1_c1 i hi, hZ1_reg i hi]
    · intro huniq
      rw [hZ4 (sc0 + 2), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hZ2_c2 (i : ℕ) (hi : i < W) :
          readBit Z2 (slotOff + 2 + 2 * W + i) = bits.getD (2 + 2 * W + i) false := by
        have hlt : 2 + 2 * W + i < slotWidth W := by unfold slotWidth; omega
        rw [hZ2_off _ (fun h => L.slot_disj_sc _ hlt 1 (by omega) (by omega)),
          hZ1, ite_eq_right (fun h => L.slot_disj_sc _ hlt 0 (by omega) (by omega)),
          show slotOff + 2 + 2 * W + i = slotOff + (2 + 2 * W + i) by omega, hZslot _ hlt]
      have hZ2_reg (i : ℕ) (hi : i < W) : readBit Z2 (regOff + i) = readBit Z (regOff + i) := by
        rw [hZ2_off _ (L.reg_disj_sc i hi 1 (by omega)),
          hZ1, ite_eq_right (fun h => L.reg_disj_sc i hi 0 (by omega) (by omega))]
      rw [readBit_classicalRun_ctrlCheck (hsc 2 (by omega))
        (fun i hi => by
          have hlt : 2 + 2 * W + i < slotWidth W := by unfold slotWidth; omega
          simpa only [Nat.add_assoc] using L.slot_disj_sc _ hlt 2 (by omega))
        (fun i hi => L.reg_disj_sc i hi 2 (by omega)) Z2
        (by rw [hZ2_off _ (by omega), hZ1, ite_eq_right (by omega)]; exact hZsc 2 (by omega))
        (fun i hi j hj h1 h2 => huniq i hi j hj (hZ2_c2 i hi ▸ h1) (hZ2_c2 j hj ▸ h2))
        (sc0 + 2), ite_eq_left rfl]
      refine decide_eq_decide.mpr (forall₂_congr fun i hi => ?_)
      rw [hZ2_c2 i hi, hZ2_reg i hi]
    · rw [hZ4 (sc0 + 3), ite_eq_right (by omega), ite_eq_left rfl, hZ4 sc0, ite_eq_right (by omega),
        ite_eq_right (by omega), hZ4 (sc0 + 1), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [hZ4 (sc0 + 4), ite_eq_left rfl, hZ4 (sc0 + 3), ite_eq_right (by omega), ite_eq_left rfl,
        hZ4 (sc0 + 2), ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold classicalApplyCodes
  rw [classicalRun_append, classicalRun_append]
  set Y := classicalRun (classicalComputeCodes slotOff regOff sc0 W) X
  obtain ⟨hY_off, hY_sc0, hY_sc1, hY_sc2, hY_sc3, hY_sc4⟩ := hcompute_eff X hXslot hXsc
  have hbody_noop (hsc4f : readBit Y (sc0 + 4) = false) :
      classicalRun ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])) Y =
        Y := by
    refine funext_readBit fun p => ?_
    have hbody_cl : IsClassical N
        ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])) := by
      intro g hg
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have hiW : i < W := List.mem_range.mp hi
      have hswi : 2 + i < slotWidth W := by unfold slotWidth; omega
      exact ⟨rfl, wellFormed_toffoli (by have := L.reg_end; omega) (hsc 4 (by omega))
        (by have := L.slot_end; omega) (L.reg_disj_sc i hiW 4 (by omega))
        (fun h => L.slot_disj_reg (2 + i) hswi i hiW (by omega))
        (fun h => L.slot_disj_sc (2 + i) hswi 4 (by omega) (by omega))⟩
    have hread :
        ∀ g ∈ ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])),
        ∀ g' ∈ ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])),
          target g ∉ controls g' := by
      intro g hg g' hg' hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
      have hiW : i < W := List.mem_range.mp hi
      have hjW : j < W := List.mem_range.mp hj
      have hswj : 2 + j < slotWidth W := by unfold slotWidth; omega
      simp only [target_mk, controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h
      · exact L.reg_disj_sc i hiW 4 (by omega) h
      · exact L.slot_disj_reg (2 + j) hswj i hiW (by omega)
    rw [readBit_classicalRun_of_forall_notMem hbody_cl hread Y p]
    suffices ∀ l : List ℕ,
        ((l.map fun i => ((false, regOff + i, [sc0 + 4, slotOff + 2 + i]) : GateCode)).foldl
          (fun b g => b ^^ (decide (p = target g) && (controls g).all (readBit Y)))
          (readBit Y p)) = readBit Y p from this (List.range W)
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons, List.foldl_cons, target_mk, controls_mk, List.all_cons,
        List.all_nil, Bool.and_true, hsc4f, Bool.false_and, Bool.and_false, Bool.xor_false]
      exact ih
  rcases validSlot_cases hv with ⟨h0, h1, hdec⟩ | ⟨t, htW, h0, h1, -, -, -, hdec⟩ |
      ⟨t, htW, cs, h0, h1, htgt, huniq1, huniq2, hc1t, hc2t, hcs_in, hc1_in, hc2_in, hdec⟩
  · rw [hdec, hbody_noop (by rw [hY_sc4, hY_sc3, hY_sc0, h0]; simp)]
    exact classicalRun_reverse_classicalRun hcomp_cl X
  · rw [hdec, hbody_noop (by rw [hY_sc4, hY_sc3, hY_sc0, h1]; simp)]
    exact classicalRun_reverse_classicalRun hcomp_cl X
  · rw [hdec]
    set X' := classicalStep (false, regOff + t, cs.map (· + regOff)) X
    have hX'_reg (i : ℕ) : readBit X' (regOff + i) =
        if i = t then readBit X (regOff + t) ^^
          (cs.map (· + regOff)).all (readBit X) else readBit X (regOff + i) := by
      simp only [X', readBit_classicalStep, target_mk, controls_mk,
        show regOff + t < N by have := L.reg_end; omega, and_true]
      by_cases hit : i = t
      · subst hit; simp
      · simp [hit]
    have hX'_off (q : ℕ) (hq : q ≠ regOff + t) : readBit X' q = readBit X q := by
      simp only [X', readBit_classicalStep, target_mk, controls_mk,
        show regOff + t < N by have := L.reg_end; omega, and_true, decide_eq_false hq,
        Bool.false_and, Bool.xor_false]
    have hX'slot : ∀ i < slotWidth W, readBit X' (slotOff + i) = bits.getD i false := fun i hi =>
      (hX'_off _ (L.slot_disj_reg i hi t htW)).trans (hXslot i hi)
    have hX'sc : ∀ k < 5, readBit X' (sc0 + k) = false := fun k hk =>
      (hX'_off _ (fun h => L.reg_disj_sc t htW k hk h.symm)).trans (hXsc k hk)
    have hY_sc4_eq : readBit Y (sc0 + 4) = (cs.map (· + regOff)).all (readBit X) := by
      rw [hY_sc4, hY_sc3, hY_sc0, hY_sc1 huniq1, hY_sc2 huniq2, h0, h1]
      simp only [Bool.not_false, Bool.and_true, Bool.true_and]
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
        List.all_eq_true]
      constructor
      · rintro ⟨hc1ok, hc2ok⟩ w hw
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
        obtain ⟨hcW, h12⟩ := hcs_in c hc
        rcases h12 with h1' | h2'
        · simpa only [Nat.add_comm] using hc1ok c hcW h1'
        · simpa only [Nat.add_comm] using hc2ok c hcW h2'
      · intro hall
        refine ⟨fun i hi h1' => ?_, fun i hi h2' => ?_⟩
        · simpa only [Nat.add_comm] using
            hall (i + regOff) (List.mem_map.mpr ⟨i, hc1_in i hi h1', rfl⟩)
        · simpa only [Nat.add_comm] using
            hall (i + regOff) (List.mem_map.mpr ⟨i, hc2_in i hi h2', rfl⟩)
    -- Show `classicalRun body Y = classicalRun (classicalComputeCodes ...) X'`.
    suffices hmid :
        classicalRun
            ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])) Y =
          classicalRun (classicalComputeCodes slotOff regOff sc0 W) X' by
      rw [hmid]
      exact classicalRun_reverse_classicalRun hcomp_cl X'
    obtain ⟨hY'_off, hY'_sc0, hY'_sc1, hY'_sc2, hY'_sc3, hY'_sc4⟩ := hcompute_eff X' hX'slot hX'sc
    have hbody_cl : IsClassical N
        ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])) := by
      intro g hg
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have hiW : i < W := List.mem_range.mp hi
      have hswi : 2 + i < slotWidth W := by unfold slotWidth; omega
      exact ⟨rfl, wellFormed_toffoli (by have := L.reg_end; omega) (hsc 4 (by omega))
        (by have := L.slot_end; omega) (L.reg_disj_sc i hiW 4 (by omega))
        (fun h => L.slot_disj_reg (2 + i) hswi i hiW (by omega))
        (fun h => L.slot_disj_sc (2 + i) hswi 4 (by omega) (by omega))⟩
    have hread :
        ∀ g ∈ ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])),
        ∀ g' ∈ ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])),
          target g ∉ controls g' := by
      intro g hg g' hg' hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
      have hiW : i < W := List.mem_range.mp hi
      have hjW : j < W := List.mem_range.mp hj
      have hswj : 2 + j < slotWidth W := by unfold slotWidth; omega
      simp only [target_mk, controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h
      · exact L.reg_disj_sc i hiW 4 (by omega) h
      · exact L.slot_disj_reg (2 + j) hswj i hiW (by omega)
    have hsc1_eq :
        readBit (classicalRun (classicalComputeCodes slotOff regOff sc0 W) X') (sc0 + 1) =
        readBit Y (sc0 + 1) := by
      rw [hY'_sc1 huniq1, hY_sc1 huniq1]
      refine decide_eq_decide.mpr (forall₂_congr fun i _ => ⟨fun h h1' => ?_, fun h h1' => ?_⟩)
      · have hne : i ≠ t := fun he => by rw [he, hc1t] at h1'; simp at h1'
        simpa [hX'_reg i, hne] using h h1'
      · have hne : i ≠ t := fun he => by rw [he, hc1t] at h1'; simp at h1'
        simpa [hX'_reg i, hne] using h h1'
    have hsc2_eq :
        readBit (classicalRun (classicalComputeCodes slotOff regOff sc0 W) X') (sc0 + 2) =
        readBit Y (sc0 + 2) := by
      rw [hY'_sc2 huniq2, hY_sc2 huniq2]
      refine decide_eq_decide.mpr (forall₂_congr fun i _ => ⟨fun h h2' => ?_, fun h h2' => ?_⟩)
      · have hne : i ≠ t := fun he => by rw [he, hc2t] at h2'; simp at h2'
        simpa [hX'_reg i, hne] using h h2'
      · have hne : i ≠ t := fun he => by rw [he, hc2t] at h2'; simp at h2'
        simpa [hX'_reg i, hne] using h h2'
    refine funext_readBit fun p => ?_
    by_cases hpsc : ∃ k < 5, p = sc0 + k
    · obtain ⟨k, hk, rfl⟩ := hpsc
      rw [readBit_classicalRun_of_forall_ne (fun g hg => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        exact L.reg_disj_sc i (List.mem_range.mp hi) k hk)]
      have h0e : readBit (classicalRun (classicalComputeCodes slotOff regOff sc0 W) X') sc0 =
          readBit Y sc0 := by rw [hY'_sc0, hY_sc0]
      have h3e : readBit (classicalRun (classicalComputeCodes slotOff regOff sc0 W) X') (sc0 + 3) =
          readBit Y (sc0 + 3) := by rw [hY'_sc3, hY_sc3, h0e, hsc1_eq]
      have h4e : readBit (classicalRun (classicalComputeCodes slotOff regOff sc0 W) X') (sc0 + 4) =
          readBit Y (sc0 + 4) := by rw [hY'_sc4, hY_sc4, h3e, hsc2_eq]
      match k, hk with
      | 0, _ => simpa using h0e.symm
      | 1, _ => exact hsc1_eq.symm
      | 2, _ => exact hsc2_eq.symm
      | 3, _ => exact h3e.symm
      | 4, _ => exact h4e.symm
    · push Not at hpsc
      rw [hY'_off p hpsc]
      by_cases hpt : p = regOff + t
      · subst hpt
        have hnd : (((List.range W).map fun i =>
            ((false, regOff + i, [sc0 + 4, slotOff + 2 + i]) : GateCode)).map target).Nodup := by
          rw [List.map_map]
          exact List.nodup_range.map fun _ _ h => Nat.add_left_cancel h
        have hlt : ∀ g ∈ ((List.range W).map fun i =>
            ((false, regOff + i, [sc0 + 4, slotOff + 2 + i]) : GateCode)), target g < N := by
          intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
          have := L.reg_end; have := List.mem_range.mp hi; simp; omega
        have hg₀ : ((false, regOff + t, [sc0 + 4, slotOff + 2 + t]) : GateCode) ∈
            ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])) :=
          List.mem_map.mpr ⟨t, List.mem_range.mpr htW, rfl⟩
        have hmem := readBit_classicalRun_of_mem hlt hnd hread Y hg₀
        simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true] at hmem
        have hY_ti : readBit Y (slotOff + 2 + t) = true := by
          have hswt : 2 + t < slotWidth W := by unfold slotWidth; omega
          rw [hY_off _ (fun k hk h => L.slot_disj_sc (2 + t) hswt k hk (by omega)),
            show slotOff + 2 + t = slotOff + (2 + t) by omega, hXslot _ hswt, htgt t htW]
          simp
        rw [hmem, hY_off _ hpsc, hY_sc4_eq, hY_ti, Bool.and_true, hX'_reg t, ite_eq_left rfl]
      · rw [hX'_off p hpt, readBit_classicalRun_of_forall_notMem hbody_cl hread Y p, hY_off p hpsc]
        suffices ∀ l : List ℕ, (∀ i ∈ l, i < W) →
            ((l.map fun i => ((false, regOff + i, [sc0 + 4, slotOff + 2 + i]) : GateCode)).foldl
              (fun b g => b ^^ (decide (p = target g) && (controls g).all (readBit Y)))
              (readBit X p)) = readBit X p from
          this (List.range W) fun i hi => List.mem_range.mp hi
        intro l hl
        induction l with
        | nil => rfl
        | cons i l ih =>
          have hiW : i < W := hl i List.mem_cons_self
          have hswi : 2 + i < slotWidth W := by unfold slotWidth; omega
          simp only [List.map_cons, List.foldl_cons, target_mk, controls_mk, List.all_cons,
            List.all_nil, Bool.and_true]
          have hzero : (decide (p = regOff + i) &&
              (readBit Y (sc0 + 4) && readBit Y (slotOff + 2 + i))) = false := by
            by_cases hpi : p = regOff + i
            · have hit : i ≠ t := fun h => hpt (hpi.trans (by rw [h]))
              have hY_ti : readBit Y (slotOff + 2 + i) = false := by
                rw [hY_off _ (fun k hk h => L.slot_disj_sc (2 + i) hswi k hk (by omega)),
                  show slotOff + 2 + i = slotOff + (2 + i) by omega, hXslot _ hswi, htgt i hiW,
                  decide_eq_false hit]
              simp [hY_ti]
            · simp [hpi]
          rw [hzero, Bool.xor_false]
          exact ih fun j hj => hl j (List.mem_cons_of_mem _ hj)

/-- Exact unitary action of a single slot `slotCodes` on any basis state `|X⟩` whose slot bits match
valid `bits`, `hAnc = false`, and `sc0..sc4 = false`. -/
private theorem eval_slotCodes_ket {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W)
    {bits : List Bool} (hv : validSlot W bits = true)
    (X : Fin N → Bool)
    (hXslot : ∀ i < slotWidth W, readBit X (slotOff + i) = bits.getD i false)
    (hXhAnc : readBit X hAnc = false)
    (hXsc : ∀ k < 5, readBit X (sc0 + k) = false) :
    Circuit.eval (Circuit.ofCodes N (slotCodes slotOff regOff hAnc sc0 W)) (ket X) =
      match decodeSlot W bits with
      | none =>
        ∑ c : Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update X ⟨hAnc, L.hAnc_lt⟩ c)
      | some (true, t, []) =>
        if ht : t < W then
          ∑ c : Bool, ((if X ⟨regOff + t, by have := L.reg_end; omega⟩ && c then -1 else 1) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
            ket (Function.update X ⟨regOff + t, by have := L.reg_end; omega⟩ c)
        else ket X
      | some (false, t, cs) =>
        ∑ c : Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          ket (classicalStep (false, regOff + t, cs.map (· + regOff))
            (Function.update X ⟨hAnc, L.hAnc_lt⟩ c))
      | some (true, _, _ :: _) => ket X := by
  have hsw_cl := isClassical_swapLayerCodes L
  have hcl_cl := isClassical_classicalApplyCodes L
  obtain ⟨gh, hgh⟩ : ∃ g, toPlacedGate? N (true, hAnc, []) = some g :=
    Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr ⟨L.hAnc_lt, rfl⟩)
  have hH_ofCodes : Circuit.ofCodes N [(true, hAnc, [])] = [gh] := by
    simp [Circuit.ofCodes, hgh]
  rw [slotCodes, Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.ofCodes_append,
    Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_ofCodes_ket hsw_cl, hH_ofCodes, Circuit.eval_cons, Circuit.eval_nil]
  have hsw1 := classicalRun_swapLayer L hv X hXslot hXsc
  rcases validSlot_cases hv with ⟨h0, h1, hdec⟩ | ⟨t, htW, h0, h1, -, -, -, hdec⟩ |
      ⟨t, htW, cs, h0, h1, -, -, -, -, -, -, -, -, hdec⟩
  · rw [hdec] at hsw1 ⊢
    dsimp only at hsw1 ⊢
    rw [hsw1, GateCode.eval_toPlacedGate_hadamard_ket hgh L.hAnc_lt X,
      show X ⟨hAnc, L.hAnc_lt⟩ = false from by rw [← readBit_of_lt X L.hAnc_lt]; exact hXhAnc]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul, map_sum, map_smul,
      Circuit.eval_ofCodes_ket hsw_cl, Circuit.eval_ofCodes_ket hcl_cl]
    refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
    have hUslot : ∀ i < slotWidth W,
        readBit (Function.update X ⟨hAnc, L.hAnc_lt⟩ c) (slotOff + i) = bits.getD i false :=
      fun i hi => by
        have hne : slotOff + i ≠ hAnc := L.slot_disj_hAnc i hi
        have hlt : slotOff + i < N := by have := L.slot_end; omega
        rw [readBit_of_lt _ hlt, Function.update_of_ne (by simp [Fin.ext_iff, hne]),
          ← readBit_of_lt X hlt, hXslot i hi]
    have hUsc : ∀ k < 5, readBit (Function.update X ⟨hAnc, L.hAnc_lt⟩ c) (sc0 + k) = false :=
      fun k hk => by
        have hne : sc0 + k ≠ hAnc := (L.hAnc_disj_sc k hk).symm
        have hlt : sc0 + k < N := by have := L.sc_end; omega
        rw [readBit_of_lt _ hlt, Function.update_of_ne (by simp [Fin.ext_iff, hne]),
          ← readBit_of_lt X hlt, hXsc k hk]
    have hsw2 := classicalRun_swapLayer L hv (Function.update X ⟨hAnc, L.hAnc_lt⟩ c) hUslot hUsc
    have hcl2 :=
      classicalRun_classicalApply L hv (Function.update X ⟨hAnc, L.hAnc_lt⟩ c) hUslot hUsc
    rw [hdec] at hsw2 hcl2
    dsimp only at hsw2 hcl2
    rw [hsw2, hcl2]
  · rw [hdec] at hsw1 ⊢
    dsimp only at hsw1 ⊢
    rw [hsw1, dite_eq_left htW, GateCode.eval_toPlacedGate_hadamard_ket hgh L.hAnc_lt]
    have hrt : regOff + t < N := by have := L.reg_end; omega
    have hne_rt : regOff + t ≠ hAnc := L.reg_disj_hAnc t htW
    have hbit : swapBits (regOff + t) hAnc X ⟨hAnc, L.hAnc_lt⟩ = X ⟨regOff + t, hrt⟩ := by
      rw [← readBit_fin (swapBits (regOff + t) hAnc X), readBit_swapBits hrt L.hAnc_lt,
        ite_eq_right hne_rt.symm, ite_eq_left rfl, readBit_of_lt X hrt]
    rw [hbit]
    simp only [map_sum, map_smul, Circuit.eval_ofCodes_ket hsw_cl, Circuit.eval_ofCodes_ket hcl_cl]
    refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
    set U := Function.update (swapBits (regOff + t) hAnc X) ⟨hAnc, L.hAnc_lt⟩ c
    have hUslot : ∀ i < slotWidth W, readBit U (slotOff + i) = bits.getD i false := fun i hi => by
      have hlt : slotOff + i < N := by have := L.slot_end; omega
      rw [readBit_of_lt U hlt]
      dsimp only [U]
      rw [Function.update_of_ne (by simp [Fin.ext_iff, L.slot_disj_hAnc i hi]),
        ← readBit_of_lt (swapBits (regOff + t) hAnc X) hlt, readBit_swapBits hrt L.hAnc_lt,
        ite_eq_right (L.slot_disj_reg i hi t htW), ite_eq_right (L.slot_disj_hAnc i hi),
        hXslot i hi]
    have hUsc : ∀ k < 5, readBit U (sc0 + k) = false := fun k hk => by
      have hlt : sc0 + k < N := by have := L.sc_end; omega
      rw [readBit_of_lt U hlt]
      dsimp only [U]
      rw [Function.update_of_ne (by simp [Fin.ext_iff, (L.hAnc_disj_sc k hk).symm]),
        ← readBit_of_lt (swapBits (regOff + t) hAnc X) hlt, readBit_swapBits hrt L.hAnc_lt,
        ite_eq_right (fun h => L.reg_disj_sc t htW k hk h.symm),
        ite_eq_right (fun h => L.hAnc_disj_sc k hk h.symm), hXsc k hk]
    have hsw2 := classicalRun_swapLayer L hv U hUslot hUsc
    rw [hdec] at hsw2
    dsimp only at hsw2
    have hswap_back : swapBits (regOff + t) hAnc U = Function.update X ⟨regOff + t, hrt⟩ c :=
      swapBits_update_right hrt L.hAnc_lt hne_rt X c
    rw [hsw2, hswap_back]
    have hVslot : ∀ i < slotWidth W,
        readBit (Function.update X ⟨regOff + t, hrt⟩ c) (slotOff + i) = bits.getD i false :=
      fun i hi => by
        have hlt : slotOff + i < N := by have := L.slot_end; omega
        rw [readBit_of_lt _ hlt,
          Function.update_of_ne (by simp [Fin.ext_iff, L.slot_disj_reg i hi t htW]),
          ← readBit_of_lt X hlt, hXslot i hi]
    have hVsc : ∀ k < 5,
        readBit (Function.update X ⟨regOff + t, hrt⟩ c) (sc0 + k) = false := fun k hk => by
      have hlt : sc0 + k < N := by have := L.sc_end; omega
      rw [readBit_of_lt _ hlt,
        Function.update_of_ne (by simp [Fin.ext_iff, (L.reg_disj_sc t htW k hk).symm]),
        ← readBit_of_lt X hlt, hXsc k hk]
    have hcl2 :=
      classicalRun_classicalApply L hv (Function.update X ⟨regOff + t, hrt⟩ c) hVslot hVsc
    rw [hdec] at hcl2
    dsimp only at hcl2
    rw [hcl2]
  · rw [hdec] at hsw1 ⊢
    dsimp only at hsw1 ⊢
    rw [hsw1, GateCode.eval_toPlacedGate_hadamard_ket hgh L.hAnc_lt X,
      show X ⟨hAnc, L.hAnc_lt⟩ = false from by rw [← readBit_of_lt X L.hAnc_lt]; exact hXhAnc]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul, map_sum, map_smul,
      Circuit.eval_ofCodes_ket hsw_cl, Circuit.eval_ofCodes_ket hcl_cl]
    refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
    have hUslot : ∀ i < slotWidth W,
        readBit (Function.update X ⟨hAnc, L.hAnc_lt⟩ c) (slotOff + i) = bits.getD i false :=
      fun i hi => by
        have hlt : slotOff + i < N := by have := L.slot_end; omega
        rw [readBit_of_lt _ hlt,
          Function.update_of_ne (by simp [Fin.ext_iff, L.slot_disj_hAnc i hi]),
          ← readBit_of_lt X hlt, hXslot i hi]
    have hUsc : ∀ k < 5, readBit (Function.update X ⟨hAnc, L.hAnc_lt⟩ c) (sc0 + k) = false :=
      fun k hk => by
        have hlt : sc0 + k < N := by have := L.sc_end; omega
        rw [readBit_of_lt _ hlt,
          Function.update_of_ne (by simp [Fin.ext_iff, (L.hAnc_disj_sc k hk).symm]),
          ← readBit_of_lt X hlt, hXsc k hk]
    have hsw2 := classicalRun_swapLayer L hv (Function.update X ⟨hAnc, L.hAnc_lt⟩ c) hUslot hUsc
    have hcl2 :=
      classicalRun_classicalApply L hv (Function.update X ⟨hAnc, L.hAnc_lt⟩ c) hUslot hUsc
    rw [hdec] at hsw2 hcl2
    dsimp only at hsw2 hcl2
    rw [hsw2, hcl2]

/-- Whether slot `j` of `bits` encodes an active Hadamard gate. -/
@[expose] def isActiveH (W : ℕ) (bits : List Bool) (j : ℕ) : Bool :=
  let row := BitString.listRow (slotWidth W) j bits
  row.getD 0 false && row.getD 1 false

/-- Number of slots `j < k` whose dedicated Hadamard ancilla enters `|+⟩`. -/
@[expose] def plusCount (W : ℕ) (bits : List Bool) (k : ℕ) : ℕ :=
  ((List.range k).filter fun j => !isActiveH W bits j).length

/-- Exact amplitude characterization of `Universal.codes` on any basis state `X` holding a valid
circuit description `bits` at `witOff`, zero Hadamard ancillas, and zero scratch ancillas. -/
theorem eval_codes_ket_apply {N witOff regOff hAncOff sc0 W S : ℕ}
    (L : Layout N witOff regOff hAncOff sc0 W S)
    {bits : List Bool} (hv : validCircuit W S bits = true)
    (X : Fin N → Bool)
    (hXwit : ∀ i < S * slotWidth W, readBit X (witOff + i) = bits.getD i false)
    (hXhAnc : ∀ j < S, readBit X (hAncOff + j) = false)
    (hXsc : ∀ k < 5, readBit X (sc0 + k) = false)
    (Y : Fin N → Bool) :
    (Circuit.eval (Circuit.ofCodes N (codes witOff regOff hAncOff sc0 W S)) (ket X)).ofLp Y =
      if (∀ q : Fin N, (∀ i < W, q.val ≠ regOff + i) → (∀ j < S, q.val ≠ hAncOff + j) →
          Y q = X q) ∧
        (∀ j < S, isActiveH W bits j = true → readBit Y (hAncOff + j) = false) then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ plusCount W bits S *
          (Circuit.run (Circuit.ofCodes W (decodeCircuit W S bits))
            (X ∘ blockEmb regOff L.reg_end)).ofLp (Y ∘ blockEmb regOff L.reg_end)
      else 0 := by
  have hbits_len : bits.length = S * slotWidth W := by
    simp only [validCircuit, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1
  have hslot_v : ∀ j < S, validSlot W (BitString.listRow (slotWidth W) j bits) = true := by
    simp only [validCircuit, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hv
    exact hv.2
  have hrow_getD (j : ℕ) (hj : j < S) (i : ℕ) (hi : i < slotWidth W) :
      (BitString.listRow (slotWidth W) j bits).getD i false =
        bits.getD (j * slotWidth W + i) false := by
    have hlt : j * slotWidth W + i < S * slotWidth W := by
      have : (j + 1) * slotWidth W ≤ S * slotWidth W := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, one_mul] at this; omega
    have hdrop_len : i < (bits.drop (j * slotWidth W)).length := by
      rw [List.length_drop, hbits_len]; omega
    rw [BitString.listRow,
      List.getD_eq_getElem _ _ (by
        rw [List.length_take, List.length_append, List.length_replicate]; omega),
      List.getElem_take, List.getElem_append_left hdrop_len, List.getElem_drop,
      List.getD_eq_getElem _ _ (by rw [hbits_len]; omega)]
  let offRH (Z : Fin N → Bool) : Prop :=
    ∀ q : Fin N, (∀ i < W, q.val ≠ regOff + i) → (∀ j < S, q.val ≠ hAncOff + j) → Z q = X q
  let inv (k : ℕ) : Prop := ∀ Y : Fin N → Bool,
    (Circuit.eval (Circuit.ofCodes N ((List.range k).flatMap fun j =>
        slotCodes (witOff + j * slotWidth W) regOff (hAncOff + j) sc0 W)) (ket X)).ofLp Y =
      if offRH Y ∧ ∀ j < S, (k ≤ j ∨ isActiveH W bits j = true) →
          readBit Y (hAncOff + j) = false then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ plusCount W bits k *
          (Circuit.run (Circuit.ofCodes W ((List.range k).filterMap fun j =>
              decodeSlot W (BitString.listRow (slotWidth W) j bits)))
            (X ∘ blockEmb regOff L.reg_end)).ofLp (Y ∘ blockEmb regOff L.reg_end)
      else 0
  suffices hmain : ∀ k ≤ S, inv k by
    have hS := hmain S le_rfl Y
    refine hS.trans (if_congr (and_congr_right fun _ => ?_) rfl rfl)
    exact forall₂_congr fun j hj => ⟨fun h ha => h (Or.inr ha), fun h hdisj =>
      hdisj.elim (fun hge => absurd hj (not_lt.mpr hge)) h⟩
  intro k hk
  induction k with
  | zero =>
    intro Y
    simp only [List.range_zero, List.flatMap_nil, List.filterMap_nil, Circuit.ofCodes_nil,
      Circuit.eval_nil, Circuit.run, plusCount, List.filter_nil, List.length_nil, pow_zero,
      one_mul, ket_apply, Nat.zero_le, true_or, forall_const]
    by_cases hYX : Y = X
    · subst Y
      have hoff : offRH X := fun _ _ _ => rfl
      rw [ite_eq_left rfl, ite_eq_left ⟨hoff, hXhAnc⟩, ite_eq_left rfl]
    · rw [ite_eq_right hYX]
      by_cases hcond : offRH Y ∧ ∀ j < S, readBit Y (hAncOff + j) = false
      · rw [ite_eq_left hcond]
        have hreg_ne : Y ∘ blockEmb regOff L.reg_end ≠ X ∘ blockEmb regOff L.reg_end := by
          intro hreg
          apply hYX; funext q
          by_cases hr : ∃ i < W, q.val = regOff + i
          · obtain ⟨i, hi, hqi⟩ := hr
            have heq := congrFun hreg ⟨i, hi⟩
            have hbe : blockEmb regOff L.reg_end ⟨i, hi⟩ = q := Fin.ext (by simp [hqi]; omega)
            simpa [hbe] using heq
          · by_cases hh : ∃ j < S, q.val = hAncOff + j
            · obtain ⟨j, hj, hqj⟩ := hh
              have hyj := hcond.2 j hj
              have hxj := hXhAnc j hj
              rw [← hqj] at hyj hxj
              rw [readBit_of_lt Y q.isLt] at hyj
              rw [readBit_of_lt X q.isLt] at hxj
              exact hyj.trans hxj.symm
            · push Not at hr hh
              exact hcond.1 q hr hh
        simp [hreg_ne]
      · rw [ite_eq_right hcond]
  | succ k ih =>
    have hkS : k < S := hk
    have hih := ih (Nat.le_of_succ_le hk)
    set prevC := Circuit.ofCodes N ((List.range k).flatMap fun j =>
      slotCodes (witOff + j * slotWidth W) regOff (hAncOff + j) sc0 W)
    set prevGs := (List.range k).filterMap fun j =>
      decodeSlot W (BitString.listRow (slotWidth W) j bits)
    set row := BitString.listRow (slotWidth W) k bits
    have hvrow : validSlot W row = true := hslot_v k hkS
    set skC := Circuit.ofCodes N (slotCodes (witOff + k * slotWidth W) regOff (hAncOff + k) sc0 W)
    have hstep_eq :
        Circuit.eval (Circuit.ofCodes N ((List.range (k + 1)).flatMap fun j =>
            slotCodes (witOff + j * slotWidth W) regOff (hAncOff + j) sc0 W)) (ket X) =
          Circuit.eval skC (Circuit.eval prevC (ket X)) := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Circuit.ofCodes_append, Circuit.eval_append]
    have hZ_props (Z : Fin N → Bool)
        (hZ : offRH Z ∧ ∀ j < S, (k ≤ j ∨ isActiveH W bits j = true) →
          readBit Z (hAncOff + j) = false) :
        (∀ i < slotWidth W, readBit Z (witOff + k * slotWidth W + i) = row.getD i false) ∧
        readBit Z (hAncOff + k) = false ∧
        (∀ m < 5, readBit Z (sc0 + m) = false) := by
      refine ⟨fun i hi => ?_, hZ.2 k hkS (Or.inl le_rfl), fun m hm => ?_⟩
      · have hlt : k * slotWidth W + i < S * slotWidth W := by
          have : (k + 1) * slotWidth W ≤ S * slotWidth W := Nat.mul_le_mul_right _ hkS
          rw [Nat.add_mul, one_mul] at this; omega
        have hqN : witOff + k * slotWidth W + i < N := by have := L.wit_end; omega
        rw [readBit_of_lt Z hqN,
          hZ.1 ⟨witOff + k * slotWidth W + i, hqN⟩
            (fun r hr => by simpa [Nat.add_assoc] using L.wit_disj_reg _ hlt r hr)
            (fun j hj => by simpa [Nat.add_assoc] using L.wit_disj_hAnc _ hlt j hj),
          ← readBit_of_lt X hqN, Nat.add_assoc, hXwit _ hlt, ← hrow_getD k hkS i hi]
      · have hqN : sc0 + m < N := by have := L.sc_end; omega
        rw [readBit_of_lt Z hqN,
          hZ.1 ⟨sc0 + m, hqN⟩ (fun r hr => (L.reg_disj_sc r hr m hm).symm)
            (fun j hj => (L.hAnc_disj_sc j hj m hm).symm),
          ← readBit_of_lt X hqN, hXsc m hm]
    have hgs_succ :
        ((List.range (k + 1)).filterMap fun j =>
          decodeSlot W (BitString.listRow (slotWidth W) j bits)) =
          prevGs ++ (decodeSlot W row).toList := by
      rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      cases decodeSlot W row <;> rfl
    have hplus_succ : plusCount W bits (k + 1) =
        plusCount W bits k + if isActiveH W bits k then 0 else 1 := by
      unfold plusCount
      rw [List.range_succ, List.filter_append, List.length_append]
      cases h : isActiveH W bits k <;> simp [h]
    have hprev_sum : Circuit.eval prevC (ket X) =
        ∑ Z : Fin N → Bool, (Circuit.eval prevC (ket X)).ofLp Z • ket Z :=
      (sum_smul_ket _).symm
    intro Y
    rw [hstep_eq, hprev_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply, hgs_succ, hplus_succ]
    simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have hSL := L.slot hkS
    have hhAnc_lt : hAncOff + k < N := hSL.hAnc_lt
    -- Split by the 3 valid cases of slot `k`.
    rcases validSlot_cases hvrow with ⟨h0, h1, hdec⟩ | ⟨t, htW, h0, h1, -, -, -, hdec⟩ |
        ⟨t, htW, cs, h0, h1, -, -, -, -, -, hcs_in, -, -, hdec⟩
    · -- Case 1: Inactive slot (`none`).
      have hisH_f : isActiveH W bits k = false := by
        simp only [isActiveH, show BitString.listRow (slotWidth W) k bits = row from rfl,
          h0, Bool.false_and]
      simp only [hdec, Option.toList_none, List.append_nil, hisH_f, Bool.false_eq_true, ↓reduceIte,
        pow_succ]
      let Y0 := Function.update Y ⟨hAncOff + k, hhAnc_lt⟩ false
      have hterm (Z : Fin N → Bool) :
          (Circuit.eval prevC (ket X)).ofLp Z * (Circuit.eval skC (ket Z)).ofLp Y =
            if Z = Y0 then
              (Circuit.eval prevC (ket X)).ofLp Y0 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
            else 0 := by
        by_cases hZ : offRH Z ∧ ∀ j < S, (k ≤ j ∨ isActiveH W bits j = true) →
            readBit Z (hAncOff + j) = false
        · obtain ⟨hZs, hZh, hZsc⟩ := hZ_props Z hZ
          have hev := eval_slotCodes_ket hSL hvrow Z hZs hZh hZsc
          rw [hdec] at hev
          dsimp only at hev
          rw [hev, WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_bool]
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
          have hupd_eq (c : Bool) : Y = Function.update Z ⟨hAncOff + k, hhAnc_lt⟩ c ↔
              Z = Y0 ∧ Y ⟨hAncOff + k, hhAnc_lt⟩ = c := by
            constructor
            · intro h
              refine ⟨funext fun q => ?_, by rw [h, Function.update_self]⟩
              by_cases hq : q = ⟨hAncOff + k, hhAnc_lt⟩
              · subst hq; rw [← readBit_of_lt Z hhAnc_lt, hZh]; simp [Y0]
              · have hYq := congrFun h q
                rw [Function.update_of_ne hq] at hYq
                simp [Y0, hq, hYq]
            · rintro ⟨rfl, rfl⟩
              funext q
              by_cases hq : q = ⟨hAncOff + k, hhAnc_lt⟩
              · subst hq; simp
              · simp [Y0, hq]
          by_cases hZY0 : Z = Y0
          · subst hZY0
            rw [ite_eq_left rfl]
            cases hyc : Y ⟨hAncOff + k, hhAnc_lt⟩ <;>
              simp [hupd_eq, hyc]
          · rw [ite_eq_right hZY0]
            simp [hupd_eq, hZY0]
        · have h0' : (Circuit.eval prevC (ket X)).ofLp Z = 0 := by rw [hih Z, ite_eq_right hZ]
          rw [h0', zero_mul]
          split_ifs with hZY0
          · subst hZY0; rw [h0', zero_mul]
          · rfl
      rw [Finset.sum_congr rfl fun Z _ => hterm Z, Finset.sum_ite_eq' Finset.univ Y0,
        ite_eq_left (Finset.mem_univ Y0), hih Y0]
      have hcond_iff :
          (offRH Y0 ∧ ∀ j < S, (k ≤ j ∨ isActiveH W bits j = true) →
              readBit Y0 (hAncOff + j) = false) ↔
          (offRH Y ∧ ∀ j < S, (k + 1 ≤ j ∨ isActiveH W bits j = true) →
              readBit Y (hAncOff + j) = false) := by
        have hY0_off : offRH Y0 ↔ offRH Y := forall_congr' fun q => forall_congr' fun hr =>
          forall_congr' fun hh => by
            have hne : q ≠ ⟨hAncOff + k, hhAnc_lt⟩ := fun h => hh k hkS (congrArg Fin.val h)
            simp [Y0, hne]
        refine and_congr hY0_off (forall₂_congr fun j hj => ?_)
        by_cases hjk : j = k
        · subst j
          have hY0k : readBit Y0 (hAncOff + k) = false := by simp [Y0, readBit_of_lt Y0 hhAnc_lt]
          simp [hY0k, hisH_f]
        · have hY0j : readBit Y0 (hAncOff + j) = readBit Y (hAncOff + j) := by
            have hjN : hAncOff + j < N := by have := L.hAnc_end; omega
            have hne : (⟨hAncOff + j, hjN⟩ : Fin N) ≠ ⟨hAncOff + k, hhAnc_lt⟩ := by
              simp [Fin.ext_iff, hjk]
            rw [readBit_of_lt Y0 hjN, readBit_of_lt Y hjN]
            dsimp only [Y0]
            rw [Function.update_of_ne hne]
          rw [hY0j]
          exact imp_congr_left (or_congr_left ⟨fun h => by omega, fun h => by omega⟩)
      have hY0_reg : Y0 ∘ blockEmb regOff L.reg_end = Y ∘ blockEmb regOff L.reg_end := by
        funext i
        have hne : blockEmb regOff L.reg_end i ≠ ⟨hAncOff + k, hhAnc_lt⟩ :=
          fun h => L.reg_disj_hAnc i.val i.isLt k hkS (by
            have := congrArg Fin.val h; simp at this; omega)
        exact Function.update_of_ne hne false Y
      rw [hY0_reg]
      by_cases hc : offRH Y ∧ ∀ j < S, (k + 1 ≤ j ∨ isActiveH W bits j = true) →
          readBit Y (hAncOff + j) = false
      · rw [ite_eq_left (hcond_iff.2 hc), ite_eq_left hc]; ring
      · rw [ite_eq_right (mt hcond_iff.1 hc), ite_eq_right hc, zero_mul]
    · -- Case 2: Active Hadamard gate `some (true, t, [])`.
      have hisH_t : isActiveH W bits k = true := by
        simp only [isActiveH, show BitString.listRow (slotWidth W) k bits = row from rfl,
          h0, h1, Bool.and_self]
      simp only [hdec, Option.toList_some, hisH_t, ↓reduceIte, Nat.add_zero]
      have hrt : regOff + t < N := by have := L.reg_end; omega
      obtain ⟨gt, hgt⟩ : ∃ g, toPlacedGate? W (true, t, []) = some g :=
        Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr ⟨htW, rfl⟩)
      have hstep_run :
          (Circuit.run (Circuit.ofCodes W (prevGs ++ [(true, t, [])]))
              (X ∘ blockEmb regOff L.reg_end)).ofLp (Y ∘ blockEmb regOff L.reg_end) =
            ∑ b : Bool,
              (Circuit.run (Circuit.ofCodes W prevGs) (X ∘ blockEmb regOff L.reg_end)).ofLp
                (Function.update (Y ∘ blockEmb regOff L.reg_end) ⟨t, htW⟩ b) *
              ((if b && Y ⟨regOff + t, hrt⟩ then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
        rw [Circuit.run, Circuit.ofCodes_append, Circuit.eval_append,
          show Circuit.ofCodes W [(true, t, [])] = [gt] by simp [Circuit.ofCodes, hgt],
          Circuit.eval_cons, Circuit.eval_nil]
        set ψ := Circuit.eval (Circuit.ofCodes W prevGs) (ket (X ∘ blockEmb regOff L.reg_end))
        rw [← sum_smul_ket ψ, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
        simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          GateCode.eval_toPlacedGate_hadamard_ket hgt htW, Fintype.sum_bool, WithLp.ofLp_add,
          Pi.add_apply, ket_apply]
        let y0 := Function.update (Y ∘ blockEmb regOff L.reg_end) ⟨t, htW⟩ false
        let y1 := Function.update (Y ∘ blockEmb regOff L.reg_end) ⟨t, htW⟩ true
        have heq_y (z : Fin W → Bool) (c : Bool) :
            Y ∘ blockEmb regOff L.reg_end = Function.update z ⟨t, htW⟩ c ↔
              (z = if z ⟨t, htW⟩ then y1 else y0) ∧ Y ⟨regOff + t, hrt⟩ = c := by
          have hyt : (Y ∘ blockEmb regOff L.reg_end) ⟨t, htW⟩ = Y ⟨regOff + t, hrt⟩ := by
            simp only [Function.comp_apply]; congr 1; ext; simp [Nat.add_comm]
          constructor
          · intro h
            have hc : Y ⟨regOff + t, hrt⟩ = c := by rw [← hyt, h, Function.update_self]
            refine ⟨funext fun i => ?_, hc⟩
            by_cases hit : i = ⟨t, htW⟩
            · subst hit; cases hzt : z ⟨t, htW⟩ <;> simp [y0, y1]
            · cases hzt : z ⟨t, htW⟩ <;> simp [y0, y1, hit, h]
          · rintro ⟨hz, hc⟩
            funext i
            by_cases hit : i = ⟨t, htW⟩
            · subst hit; rw [Function.update_self, hyt, hc]
            · rw [Function.update_of_ne hit, hz]
              cases z ⟨t, htW⟩ <;> simp [y0, y1, hit]
        have hne01 : y0 ≠ y1 := fun h => by
          have := congrFun h ⟨t, htW⟩; simp [y0, y1] at this
        have hsum_pair :
            (∑ z : Fin W → Bool, ψ.ofLp z *
              (((if z ⟨t, htW⟩ && true then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                  (if Y ∘ blockEmb regOff L.reg_end = Function.update z ⟨t, htW⟩ true then 1
                    else 0) +
                ((if z ⟨t, htW⟩ && false then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                  (if Y ∘ blockEmb regOff L.reg_end = Function.update z ⟨t, htW⟩ false then 1
                    else 0))) =
            ψ.ofLp y1 *
              ((if true && Y ⟨regOff + t, hrt⟩ then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) +
            ψ.ofLp y0 *
              ((if false && Y ⟨regOff + t, hrt⟩ then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
          rw [Finset.sum_eq_add y0 y1 hne01]
          · have hy0t : y0 ⟨t, htW⟩ = false := Function.update_self ..
            have hy1t : y1 ⟨t, htW⟩ = true := Function.update_self ..
            cases hy : Y ⟨regOff + t, hrt⟩ <;> simp [heq_y, hy0t, hy1t, hy, add_comm]
          · intro z _ hz
            obtain ⟨hz0, hz1⟩ := hz
            have h1 : Y ∘ blockEmb regOff L.reg_end ≠ Function.update z ⟨t, htW⟩ false :=
              fun h => by
                have := (heq_y z false).1 h
                cases hzt : z ⟨t, htW⟩ <;> simp [hzt] at this <;> tauto
            have h2 : Y ∘ blockEmb regOff L.reg_end ≠ Function.update z ⟨t, htW⟩ true :=
              fun h => by
                have := (heq_y z true).1 h
                cases hzt : z ⟨t, htW⟩ <;> simp [hzt] at this <;> tauto
            simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ y0) h
          · intro h; exact absurd (Finset.mem_univ y1) h
        simpa only [y0, y1, ψ, Circuit.run] using hsum_pair
      let Yf := Function.update Y ⟨regOff + t, hrt⟩ false
      let Yt := Function.update Y ⟨regOff + t, hrt⟩ true
      have hneft : Yf ≠ Yt := fun h => by
        have := congrFun h ⟨regOff + t, hrt⟩; simp [Yf, Yt] at this
      have hcond_eq (b : Bool) :
          (offRH (Function.update Y ⟨regOff + t, hrt⟩ b) ∧
            ∀ j < S, (k ≤ j ∨ isActiveH W bits j = true) →
              readBit (Function.update Y ⟨regOff + t, hrt⟩ b) (hAncOff + j) = false) ↔
          (offRH Y ∧
            ∀ j < S, (k + 1 ≤ j ∨ isActiveH W bits j = true) →
              readBit Y (hAncOff + j) = false) := by
        have hoff : offRH (Function.update Y ⟨regOff + t, hrt⟩ b) ↔ offRH Y :=
          forall_congr' fun q => forall_congr' fun hr => forall_congr' fun _ => by
            have hne : q ≠ ⟨regOff + t, hrt⟩ := fun h => hr t htW (congrArg Fin.val h)
            simp [hne]
        refine and_congr hoff (forall₂_congr fun j hj => ?_)
        have hjN : hAncOff + j < N := by have := L.hAnc_end; omega
        have hne : (⟨hAncOff + j, hjN⟩ : Fin N) ≠ ⟨regOff + t, hrt⟩ :=
          fun h => L.reg_disj_hAnc t htW j hj (congrArg Fin.val h).symm
        rw [readBit_of_lt _ hjN, Function.update_of_ne hne, ← readBit_of_lt Y hjN]
        by_cases hjk : j = k
        · subst hjk; simp [hisH_t]
        · exact imp_congr_left (or_congr_left ⟨fun h => by omega, fun h => by omega⟩)
      have hterm_zero (Z : Fin N → Bool) (hZf : Z ≠ Yf) (hZt : Z ≠ Yt) :
          (Circuit.eval prevC (ket X)).ofLp Z * (Circuit.eval skC (ket Z)).ofLp Y = 0 := by
        by_cases hZ : offRH Z ∧ ∀ j < S, (k ≤ j ∨ isActiveH W bits j = true) →
            readBit Z (hAncOff + j) = false
        · obtain ⟨hZs, hZh, hZsc⟩ := hZ_props Z hZ
          have hev := eval_slotCodes_ket hSL hvrow Z hZs hZh hZsc
          rw [hdec] at hev
          dsimp only at hev
          rw [dite_eq_left htW] at hev
          rw [hev, WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_bool]
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
          have hno (c : Bool) : Y ≠ Function.update Z ⟨regOff + t, hrt⟩ c := fun h => by
            cases hzb : Z ⟨regOff + t, hrt⟩
            · apply hZf; funext q
              by_cases hq : q = ⟨regOff + t, hrt⟩
              · subst hq; simp [Yf, hzb]
              · have hYq := congrFun h q
                rw [Function.update_of_ne hq] at hYq
                simp [Yf, hq, hYq]
            · apply hZt; funext q
              by_cases hq : q = ⟨regOff + t, hrt⟩
              · subst hq; simp [Yt, hzb]
              · have hYq := congrFun h q
                rw [Function.update_of_ne hq] at hYq
                simp [Yt, hq, hYq]
          simp [hno false, hno true]
        · rw [hih Z, ite_eq_right hZ, zero_mul]
      rw [Finset.sum_eq_add Yf Yt hneft (fun Z _ h => hterm_zero Z h.1 h.2)
        (fun h => absurd (Finset.mem_univ Yf) h) (fun h => absurd (Finset.mem_univ Yt) h)]
      by_cases hcond : offRH Y ∧ ∀ j < S, (k + 1 ≤ j ∨ isActiveH W bits j = true) →
          readBit Y (hAncOff + j) = false
      · rw [ite_eq_left hcond, hstep_run, Fintype.sum_bool, mul_add]
        have hYf_cond := (hcond_eq false).2 hcond
        have hYt_cond := (hcond_eq true).2 hcond
        obtain ⟨hfs, hfh, hfsc⟩ := hZ_props Yf hYf_cond
        obtain ⟨hts, hth, htsc⟩ := hZ_props Yt hYt_cond
        have hevf := eval_slotCodes_ket hSL hvrow Yf hfs hfh hfsc
        have hevt := eval_slotCodes_ket hSL hvrow Yt hts hth htsc
        rw [hdec] at hevf hevt
        dsimp only at hevf hevt
        rw [dite_eq_left htW] at hevf hevt
        have hYf_upd (c : Bool) : Function.update Yf ⟨regOff + t, hrt⟩ c =
            Function.update Y ⟨regOff + t, hrt⟩ c := by simp [Yf]
        have hYt_upd (c : Bool) : Function.update Yt ⟨regOff + t, hrt⟩ c =
            Function.update Y ⟨regOff + t, hrt⟩ c := by simp [Yt]
        have hYf_bit : Yf ⟨regOff + t, hrt⟩ = false := Function.update_self ..
        have hYt_bit : Yt ⟨regOff + t, hrt⟩ = true := Function.update_self ..
        have hYf_reg : Yf ∘ blockEmb regOff L.reg_end =
            Function.update (Y ∘ blockEmb regOff L.reg_end) ⟨t, htW⟩ false := by
          funext i
          by_cases hit : i = ⟨t, htW⟩
          · subst hit; simp [Yf, Function.comp_apply, blockEmb, Nat.add_comm]
          · have hne : blockEmb regOff L.reg_end i ≠ ⟨regOff + t, hrt⟩ := fun h =>
              hit (Fin.ext (by
                have := congrArg Fin.val h; rw [blockEmb_apply_val] at this
                simp only at this ⊢; omega))
            simp [Yf, hne, hit]
        have hYt_reg : Yt ∘ blockEmb regOff L.reg_end =
            Function.update (Y ∘ blockEmb regOff L.reg_end) ⟨t, htW⟩ true := by
          funext i
          by_cases hit : i = ⟨t, htW⟩
          · subst hit; simp [Yt, Function.comp_apply, blockEmb, Nat.add_comm]
          · have hne : blockEmb regOff L.reg_end i ≠ ⟨regOff + t, hrt⟩ := fun h =>
              hit (Fin.ext (by
                have := congrArg Fin.val h; rw [blockEmb_apply_val] at this
                simp only at this ⊢; omega))
            simp [Yt, hne, hit]
        rw [hih Yf, ite_eq_left hYf_cond, hih Yt, ite_eq_left hYt_cond, hevf, hevt, hYf_reg,
          hYt_reg]
        simp only [Fintype.sum_bool, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, ket_apply, hYf_bit, hYt_bit, hYf_upd, hYt_upd]
        cases hy : Y ⟨regOff + t, hrt⟩
        · have h1 : Y = Function.update Y ⟨regOff + t, hrt⟩ false := by
            funext q; by_cases hq : q = ⟨regOff + t, hrt⟩
            · subst hq; simp [hy]
            · simp [hq]
          have h2 : Y ≠ Function.update Y ⟨regOff + t, hrt⟩ true := fun h => by
            have := congrFun h ⟨regOff + t, hrt⟩; simp [hy] at this
          simp [h1.symm, h2]; ring
        · have h1 : Y ≠ Function.update Y ⟨regOff + t, hrt⟩ false := fun h => by
            have := congrFun h ⟨regOff + t, hrt⟩; simp [hy] at this
          have h2 : Y = Function.update Y ⟨regOff + t, hrt⟩ true := by
            funext q; by_cases hq : q = ⟨regOff + t, hrt⟩
            · subst hq; simp [hy]
            · simp [hq]
          simp [h1, h2.symm]; ring
      · rw [ite_eq_right hcond, hih Yf, ite_eq_right (mt (hcond_eq false).1 hcond),
          hih Yt, ite_eq_right (mt (hcond_eq true).1 hcond)]
        simp
    · -- Case 3: Active classical gate `some (false, t, cs)`.
      have hisH_f : isActiveH W bits k = false := by
        simp only [isActiveH, show BitString.listRow (slotWidth W) k bits = row from rfl,
          h1, Bool.and_false]
      simp only [hdec, Option.toList_some, hisH_f, Bool.false_eq_true, ↓reduceIte, pow_succ]
      have hg_wf : GateCode.WellFormed W (false, t, cs) := wellFormed_of_validSlot hvrow hdec
      have hstep_cl : IsClassical N [(false, regOff + t, cs.map (· + regOff))] := by
        intro g hg; rw [List.mem_singleton.mp hg]
        refine ⟨rfl, ?_⟩
        have hshift := GateCode.WellFormed.shift L.reg_end hg_wf
        simpa [GateCode.shift, GateCode.relabel, Nat.add_comm] using hshift
      have hstep_inv (Z : Fin N → Bool) :
          classicalStep (false, regOff + t, cs.map (· + regOff))
            (classicalStep (false, regOff + t, cs.map (· + regOff)) Z) = Z :=
        classicalStep_classicalStep
          (target_notMem_of_wellFormed rfl (hstep_cl _ List.mem_cons_self).2) Z
      have hstep_comm_upd (Z : Fin N → Bool) (c : Bool) :
          classicalStep (false, regOff + t, cs.map (· + regOff))
            (Function.update Z ⟨hAncOff + k, hhAnc_lt⟩ c) =
          Function.update (classicalStep (false, regOff + t, cs.map (· + regOff)) Z)
            ⟨hAncOff + k, hhAnc_lt⟩ c := by
        have hrt : regOff + t < N := by have := L.reg_end; omega
        have hne_rt : regOff + t ≠ hAncOff + k := L.reg_disj_hAnc t htW k hkS
        have hcs_ne : ∀ d ∈ cs.map (· + regOff), d ≠ hAncOff + k := by
          intro d hd; obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hd
          have := (hcs_in c' hc').1
          simpa [Nat.add_comm] using L.reg_disj_hAnc c' this k hkS
        have hall_eq : (cs.map (· + regOff)).all
            (readBit (Function.update Z ⟨hAncOff + k, hhAnc_lt⟩ c)) =
            (cs.map (· + regOff)).all (readBit Z) := by
          rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
          refine forall₂_congr fun d hd => ?_
          obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hd
          have hdN : c' + regOff < N := by have := (hcs_in c' hc').1; have := L.reg_end; omega
          rw [readBit_of_lt _ hdN,
            Function.update_of_ne (by simp [Fin.ext_iff, hcs_ne _ hd]), ← readBit_of_lt Z hdN]
        refine funext_readBit fun p => ?_
        by_cases hph : p = hAncOff + k
        · subst hph
          rw [readBit_classicalStep, target_mk, controls_mk,
            decide_eq_false (fun h => hne_rt.symm h.1), Bool.false_and, Bool.xor_false,
            readBit_of_lt _ hhAnc_lt, Function.update_self,
            readBit_of_lt _ hhAnc_lt, Function.update_self]
        · by_cases hpN : p < N
          · have hne_fin : (⟨p, hpN⟩ : Fin N) ≠ ⟨hAncOff + k, hhAnc_lt⟩ := by
              simp [Fin.ext_iff, hph]
            rw [readBit_classicalStep, target_mk, controls_mk, hall_eq, readBit_of_lt _ hpN,
              Function.update_of_ne hne_fin, ← readBit_of_lt Z hpN,
              readBit_of_lt (Function.update _ _ _) hpN, Function.update_of_ne hne_fin,
              ← readBit_of_lt (classicalStep _ Z) hpN, readBit_classicalStep, target_mk,
              controls_mk]
          · rw [readBit_of_le _ (not_lt.mp hpN), readBit_of_le _ (not_lt.mp hpN)]
      let Y0 := Function.update (classicalStep (false, regOff + t, cs.map (· + regOff)) Y)
        ⟨hAncOff + k, hhAnc_lt⟩ false
      have hterm (Z : Fin N → Bool) :
          (Circuit.eval prevC (ket X)).ofLp Z * (Circuit.eval skC (ket Z)).ofLp Y =
            if Z = Y0 then
              (Circuit.eval prevC (ket X)).ofLp Y0 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
            else 0 := by
        by_cases hZ : offRH Z ∧ ∀ j < S, (k ≤ j ∨ isActiveH W bits j = true) →
            readBit Z (hAncOff + j) = false
        · obtain ⟨hZs, hZh, hZsc⟩ := hZ_props Z hZ
          have hev := eval_slotCodes_ket hSL hvrow Z hZs hZh hZsc
          rw [hdec] at hev
          dsimp only at hev
          rw [hev, WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_bool]
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, hstep_comm_upd]
          have hupd_eq (c : Bool) :
              Y = Function.update (classicalStep (false, regOff + t, cs.map (· + regOff)) Z)
                ⟨hAncOff + k, hhAnc_lt⟩ c ↔ Z = Y0 ∧ Y ⟨hAncOff + k, hhAnc_lt⟩ = c := by
            constructor
            · intro h
              have hc : Y ⟨hAncOff + k, hhAnc_lt⟩ = c := by rw [h, Function.update_self]
              refine ⟨?_, hc⟩
              have hstepY : classicalStep (false, regOff + t, cs.map (· + regOff)) Y =
                  Function.update Z ⟨hAncOff + k, hhAnc_lt⟩ c := by
                rw [h, ← hstep_comm_upd, hstep_inv]
              funext q
              by_cases hq : q = ⟨hAncOff + k, hhAnc_lt⟩
              · subst hq; rw [← readBit_of_lt Z hhAnc_lt, hZh]; simp [Y0]
              · simp [Y0, hstepY, hq]
            · rintro ⟨rfl, rfl⟩
              have hstepY0 : classicalStep (false, regOff + t, cs.map (· + regOff)) Y0 =
                  Function.update Y ⟨hAncOff + k, hhAnc_lt⟩ false := by
                dsimp only [Y0]; rw [hstep_comm_upd, hstep_inv]
              rw [hstepY0]
              funext q
              by_cases hq : q = ⟨hAncOff + k, hhAnc_lt⟩
              · subst hq; simp
              · simp [hq]
          by_cases hZY0 : Z = Y0
          · subst hZY0
            rw [ite_eq_left rfl]
            cases hyc : Y ⟨hAncOff + k, hhAnc_lt⟩ <;> simp [hupd_eq, hyc]
          · rw [ite_eq_right hZY0]; simp [hupd_eq, hZY0]
        · have h0' : (Circuit.eval prevC (ket X)).ofLp Z = 0 := by rw [hih Z, ite_eq_right hZ]
          rw [h0', zero_mul]
          split_ifs with hZY0
          · subst hZY0; rw [h0', zero_mul]
          · rfl
      rw [Finset.sum_congr rfl fun Z _ => hterm Z, Finset.sum_ite_eq' Finset.univ Y0,
        ite_eq_left (Finset.mem_univ Y0), hih Y0]
      have hrt : regOff + t < N := by have := L.reg_end; omega
      have hcond_iff :
          (offRH Y0 ∧ ∀ j < S, (k ≤ j ∨ isActiveH W bits j = true) →
              readBit Y0 (hAncOff + j) = false) ↔
          (offRH Y ∧ ∀ j < S, (k + 1 ≤ j ∨ isActiveH W bits j = true) →
              readBit Y (hAncOff + j) = false) := by
        have hoff : offRH Y0 ↔ offRH Y := forall_congr' fun q => forall_congr' fun hr =>
          forall_congr' fun hh => by
            have hne1 : q ≠ ⟨hAncOff + k, hhAnc_lt⟩ := fun h => hh k hkS (congrArg Fin.val h)
            have hne2 : q.val ≠ regOff + t := hr t htW
            simp only [Y0, Function.update_of_ne hne1]
            rw [← readBit_fin (classicalStep _ Y) q, readBit_classicalStep, target_mk,
              decide_eq_false (fun h => hne2 h.1), Bool.false_and, Bool.xor_false, readBit_fin]
        refine and_congr hoff (forall₂_congr fun j hj => ?_)
        by_cases hjk : j = k
        · subst hjk
          have hY0k : readBit Y0 (hAncOff + j) = false := by simp [Y0, readBit_of_lt _ hhAnc_lt]
          simp [hY0k, hisH_f]
        · have hjN : hAncOff + j < N := by have := L.hAnc_end; omega
          have hne_rt : hAncOff + j ≠ regOff + t := (L.reg_disj_hAnc t htW j hj).symm
          have hY0j : readBit Y0 (hAncOff + j) = readBit Y (hAncOff + j) := by
            have hne_fin : (⟨hAncOff + j, hjN⟩ : Fin N) ≠ ⟨hAncOff + k, hhAnc_lt⟩ := by
              simp [Fin.ext_iff, hjk]
            rw [readBit_of_lt Y0 hjN]
            dsimp only [Y0]
            rw [Function.update_of_ne hne_fin, ← readBit_of_lt (classicalStep _ Y) hjN,
              readBit_classicalStep, target_mk, decide_eq_false (fun h => hne_rt h.1),
              Bool.false_and, Bool.xor_false]
          rw [hY0j]
          exact imp_congr_left (or_congr_left ⟨fun h => by omega, fun h => by omega⟩)
      have hY0_reg : Y0 ∘ blockEmb regOff L.reg_end =
          classicalStep (false, t, cs) (Y ∘ blockEmb regOff L.reg_end) := by
        refine funext_readBit fun i => ?_
        by_cases hiW : i < W
        · rw [readBit_of_lt _ hiW, Function.comp_apply]
          have hne : blockEmb regOff L.reg_end ⟨i, hiW⟩ ≠ ⟨hAncOff + k, hhAnc_lt⟩ :=
            fun h => L.reg_disj_hAnc i hiW k hkS (by
              have := congrArg Fin.val h; simpa [Nat.add_comm] using this)
          rw [show Y0 (blockEmb regOff L.reg_end ⟨i, hiW⟩) =
              classicalStep (false, regOff + t, cs.map (· + regOff)) Y
                (blockEmb regOff L.reg_end ⟨i, hiW⟩) from by
              dsimp only [Y0]; rw [Function.update_of_ne hne],
            ← readBit_fin (classicalStep _ Y) (blockEmb regOff L.reg_end ⟨i, hiW⟩),
            blockEmb_apply_val, readBit_classicalStep, readBit_classicalStep,
            target_mk, controls_mk, target_mk, controls_mk]
          simp only [hrt, htW, and_true]
          have hread_i : readBit Y (i + regOff) = readBit (Y ∘ blockEmb regOff L.reg_end) i := by
            rw [readBit_of_lt _ hiW, Function.comp_apply,
              readBit_of_lt _ (by have := L.reg_end; omega)]; rfl
          have hall_cs : (cs.map (· + regOff)).all (readBit Y) =
              cs.all (readBit (Y ∘ blockEmb regOff L.reg_end)) := by
            rw [List.all_map]
            refine Bool.eq_iff_iff.mpr (by
              simp only [List.all_eq_true, Function.comp_apply]
              refine forall₂_congr fun c hc => ?_
              have hcW := (hcs_in c hc).1
              rw [readBit_of_lt _ hcW, Function.comp_apply,
                readBit_of_lt _ (by have := L.reg_end; omega)]; rfl)
          rw [hread_i, hall_cs,
            decide_eq_decide.mpr (show i + regOff = regOff + t ↔ i = t by omega)]
        · rw [readBit_of_le _ (not_lt.mp hiW), readBit_of_le _ (not_lt.mp hiW)]
      have hrun_step :
          (Circuit.run (Circuit.ofCodes W (prevGs ++ [(false, t, cs)]))
              (X ∘ blockEmb regOff L.reg_end)).ofLp (Y ∘ blockEmb regOff L.reg_end) =
            (Circuit.run (Circuit.ofCodes W prevGs) (X ∘ blockEmb regOff L.reg_end)).ofLp
              (classicalStep (false, t, cs) (Y ∘ blockEmb regOff L.reg_end)) := by
        rw [Circuit.run, Circuit.ofCodes_append, Circuit.eval_append,
          Circuit.eval_ofCodes_apply
            (fun g hg => by rw [List.mem_singleton.mp hg]; exact ⟨rfl, hg_wf⟩)]
        rfl
      rw [hY0_reg, hrun_step]
      by_cases hc : offRH Y ∧ ∀ j < S, (k + 1 ≤ j ∨ isActiveH W bits j = true) →
          readBit Y (hAncOff + j) = false
      · rw [ite_eq_left (hcond_iff.2 hc), ite_eq_left hc]; ring
      · rw [ite_eq_right (mt hcond_iff.1 hc), ite_eq_right hc, zero_mul]

/-- Exact product amplitudes for `Q` parallel copies of `Universal.codes` running on
pairwise-disjoint `(regOff q, hAncOff q, sc0 q)` blocks with a shared read-only witness `witOff`. -/
theorem eval_parallel_codes_ket_apply {N witOff W S Q : ℕ}
    (regOff hAncOff sc0 : Fin Q → ℕ)
    (hL : ∀ q : Fin Q, Layout N witOff (regOff q) (hAncOff q) (sc0 q) W S)
    (hdisj_rr : ∀ q₁ q₂ : Fin Q, q₁ ≠ q₂ → ∀ i₁ < W, ∀ i₂ < W, regOff q₁ + i₁ ≠ regOff q₂ + i₂)
    (hdisj_rh : ∀ q₁ q₂ : Fin Q, ∀ i < W, ∀ j < S, regOff q₁ + i ≠ hAncOff q₂ + j)
    (hdisj_rs : ∀ q₁ q₂ : Fin Q, ∀ i < W, ∀ k < 5, regOff q₁ + i ≠ sc0 q₂ + k)
    (hdisj_hh : ∀ q₁ q₂ : Fin Q, q₁ ≠ q₂ → ∀ j₁ < S, ∀ j₂ < S, hAncOff q₁ + j₁ ≠ hAncOff q₂ + j₂)
    (hdisj_hs : ∀ q₁ q₂ : Fin Q, ∀ j < S, ∀ k < 5, hAncOff q₁ + j ≠ sc0 q₂ + k)
    {bits : List Bool} (hv : validCircuit W S bits = true)
    (X : Fin N → Bool)
    (hXwit : ∀ i < S * slotWidth W, readBit X (witOff + i) = bits.getD i false)
    (hXhAnc : ∀ q : Fin Q, ∀ j < S, readBit X (hAncOff q + j) = false)
    (hXsc : ∀ q : Fin Q, ∀ k < 5, readBit X (sc0 q + k) = false)
    (Y : Fin N → Bool) :
    (Circuit.eval (Circuit.ofCodes N ((List.finRange Q).flatMap fun q =>
        codes witOff (regOff q) (hAncOff q) (sc0 q) W S)) (ket X)).ofLp Y =
      if (∀ p : Fin N, (∀ q : Fin Q, ∀ i < W, p.val ≠ regOff q + i) →
            (∀ q : Fin Q, ∀ j < S, p.val ≠ hAncOff q + j) → Y p = X p) ∧
          (∀ q : Fin Q, ∀ j < S, isActiveH W bits j = true →
            readBit Y (hAncOff q + j) = false) then
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ plusCount W bits S) ^ Q *
          ∏ q : Fin Q, (Circuit.run (Circuit.ofCodes W (decodeCircuit W S bits))
            (X ∘ blockEmb (regOff q) (hL q).reg_end)).ofLp
              (Y ∘ blockEmb (regOff q) (hL q).reg_end)
      else 0 := by
  classical
  set C := Circuit.ofCodes W (decodeCircuit W S bits)
  let sC : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ plusCount W bits S
  suffices hpref : ∀ (l : List (Fin Q)), l.Nodup → ∀ Y : Fin N → Bool,
      (Circuit.eval (Circuit.ofCodes N (l.flatMap fun q =>
          codes witOff (regOff q) (hAncOff q) (sc0 q) W S)) (ket X)).ofLp Y =
        if (∀ p : Fin N, (∀ q ∈ l, ∀ i < W, p.val ≠ regOff q + i) →
              (∀ q ∈ l, ∀ j < S, p.val ≠ hAncOff q + j) → Y p = X p) ∧
            (∀ q ∈ l, ∀ j < S, isActiveH W bits j = true → readBit Y (hAncOff q + j) = false) then
          (l.map fun q => sC * (Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)).ofLp
            (Y ∘ blockEmb (regOff q) (hL q).reg_end)).prod
        else 0 by
    rw [hpref (List.finRange Q) (List.nodup_finRange Q) Y]
    refine if_congr ?_ ?_ rfl
    · simp only [List.mem_finRange, true_imp_iff]
    · rw [← Fin.prod_univ_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
  intro l hnd
  induction l using List.reverseRecOn with
  | nil =>
    intro Y
    simp only [List.flatMap_nil, Circuit.ofCodes_nil, Circuit.eval_nil, ket_apply,
      List.not_mem_nil, false_imp_iff, implies_true, and_true, List.map_nil, List.prod_nil]
    exact if_congr (by simp [funext_iff]) rfl rfl
  | append_singleton l q₀ ih =>
    rw [List.nodup_append] at hnd
    obtain ⟨hnd_l, -, hdisj_l⟩ := hnd
    have hq₀_not : q₀ ∉ l := fun h => hdisj_l q₀ h q₀ List.mem_cons_self rfl
    have hih := ih hnd_l
    intro Y
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Circuit.ofCodes_append, Circuit.eval_append]
    set ψl := Circuit.eval (Circuit.ofCodes N (l.flatMap fun q =>
      codes witOff (regOff q) (hAncOff q) (sc0 q) W S)) (ket X)
    rw [← sum_smul_ket ψl, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    -- The unique `Z` matching `Y` off `(regOff q₀, hAncOff q₀)` and `X` on it.
    let Z₀ : Fin N → Bool := fun p =>
      if (∃ i < W, p.val = regOff q₀ + i) ∨ (∃ j < S, p.val = hAncOff q₀ + j) then X p else Y p
    have hZ₀_reg : Z₀ ∘ blockEmb (regOff q₀) (hL q₀).reg_end =
        X ∘ blockEmb (regOff q₀) (hL q₀).reg_end := by
      funext i; dsimp only [Z₀, Function.comp_apply, blockEmb_apply_val]
      exact ite_eq_left (Or.inl ⟨i.val, i.isLt, by omega⟩)
    have hZ₀_other (q : Fin Q) (hq : q ∈ l) :
        Z₀ ∘ blockEmb (regOff q) (hL q).reg_end = Y ∘ blockEmb (regOff q) (hL q).reg_end := by
      have hne : q ≠ q₀ := fun h => hq₀_not (h ▸ hq)
      funext i; dsimp only [Z₀, Function.comp_apply, blockEmb_apply_val]
      refine ite_eq_right ?_
      rintro (⟨i', hi', h⟩ | ⟨j', hj', h⟩)
      · exact hdisj_rr q q₀ hne i.val i.isLt i' hi' (by omega)
      · exact hdisj_rh q q₀ i.val i.isLt j' hj' (by omega)
    have hterm (Z : Fin N → Bool) :
        ψl.ofLp Z * (Circuit.eval (Circuit.ofCodes N
            (codes witOff (regOff q₀) (hAncOff q₀) (sc0 q₀) W S)) (ket Z)).ofLp Y =
          if Z = Z₀ then
            ψl.ofLp Z₀ * (Circuit.eval (Circuit.ofCodes N
              (codes witOff (regOff q₀) (hAncOff q₀) (sc0 q₀) W S)) (ket Z₀)).ofLp Y
          else 0 := by
      by_cases hZl : (∀ p : Fin N, (∀ q ∈ l, ∀ i < W, p.val ≠ regOff q + i) →
            (∀ q ∈ l, ∀ j < S, p.val ≠ hAncOff q + j) → Z p = X p) ∧
          (∀ q ∈ l, ∀ j < S, isActiveH W bits j = true → readBit Z (hAncOff q + j) = false)
      · have hZwit : ∀ i < S * slotWidth W, readBit Z (witOff + i) = bits.getD i false :=
          fun i hi => by
            have hpN : witOff + i < N := by have := (hL q₀).wit_end; omega
            rw [readBit_of_lt Z hpN,
              hZl.1 ⟨witOff + i, hpN⟩ (fun q _ r hr => (hL q).wit_disj_reg i hi r hr)
                (fun q _ j hj => (hL q).wit_disj_hAnc i hi j hj),
              ← readBit_of_lt X hpN, hXwit i hi]
        have hZhAnc : ∀ j < S, readBit Z (hAncOff q₀ + j) = false := fun j hj => by
          have hpN : hAncOff q₀ + j < N := by have := (hL q₀).hAnc_end; omega
          rw [readBit_of_lt Z hpN,
            hZl.1 ⟨hAncOff q₀ + j, hpN⟩
              (fun q _ r hr => (hdisj_rh q q₀ r hr j hj).symm)
              (fun q hq j' hj' => hdisj_hh q₀ q (fun h => hq₀_not (h ▸ hq)) j hj j' hj'),
            ← readBit_of_lt X hpN, hXhAnc q₀ j hj]
        have hZsc : ∀ m < 5, readBit Z (sc0 q₀ + m) = false := fun m hm => by
          have hpN : sc0 q₀ + m < N := by have := (hL q₀).sc_end; omega
          rw [readBit_of_lt Z hpN,
            hZl.1 ⟨sc0 q₀ + m, hpN⟩
              (fun q _ r hr => (hdisj_rs q q₀ r hr m hm).symm)
              (fun q _ j hj => (hdisj_hs q q₀ j hj m hm).symm),
            ← readBit_of_lt X hpN, hXsc q₀ m hm]
        by_cases hZZ₀ : Z = Z₀
        · rw [ite_eq_left hZZ₀, hZZ₀]
        · rw [ite_eq_right hZZ₀, eval_codes_ket_apply (hL q₀) hv Z hZwit hZhAnc hZsc Y,
            ite_eq_right, mul_zero]
          intro hYq₀
          apply hZZ₀; funext p
          dsimp only [Z₀]
          split_ifs with hp
          · rcases hp with ⟨i, hi, hpi⟩ | ⟨j, hj, hpj⟩
            · exact hZl.1 p (fun q hq i' hi' => by
                  rw [hpi]; exact hdisj_rr q₀ q (fun h => hq₀_not (h ▸ hq)) i hi i' hi')
                (fun q _ j' hj' => by rw [hpi]; exact hdisj_rh q₀ q i hi j' hj')
            · exact hZl.1 p (fun q _ i' hi' => by
                  rw [hpj]; exact (hdisj_rh q q₀ i' hi' j hj).symm)
                (fun q hq j' hj' => by
                  rw [hpj]; exact hdisj_hh q₀ q (fun h => hq₀_not (h ▸ hq)) j hj j' hj')
          · push Not at hp
            exact (hYq₀.1 p hp.1 hp.2).symm
      · have h0' : ψl.ofLp Z = 0 := by rw [hih Z, ite_eq_right hZl]
        rw [h0', zero_mul]
        split_ifs with hZZ₀
        · subst hZZ₀; rw [h0', zero_mul]
        · rfl
    rw [Finset.sum_congr rfl fun Z _ => hterm Z, Finset.sum_ite_eq' Finset.univ Z₀,
      ite_eq_left (Finset.mem_univ Z₀)]
    by_cases hcond :
        (∀ p : Fin N, (∀ q ∈ l ++ [q₀], ∀ i < W, p.val ≠ regOff q + i) →
            (∀ q ∈ l ++ [q₀], ∀ j < S, p.val ≠ hAncOff q + j) → Y p = X p) ∧
        (∀ q ∈ l ++ [q₀], ∀ j < S, isActiveH W bits j = true → readBit Y (hAncOff q + j) = false)
    · rw [ite_eq_left hcond, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton]
      have hZ₀_l : (∀ p : Fin N, (∀ q ∈ l, ∀ i < W, p.val ≠ regOff q + i) →
            (∀ q ∈ l, ∀ j < S, p.val ≠ hAncOff q + j) → Z₀ p = X p) ∧
          (∀ q ∈ l, ∀ j < S, isActiveH W bits j = true → readBit Z₀ (hAncOff q + j) = false) := by
        refine ⟨fun p hr hh => ?_, fun q hq j hj ha => ?_⟩
        · dsimp only [Z₀]
          split_ifs with hp
          · rfl
          · push Not at hp
            exact hcond.1 p
              (fun q hq i hi => by
                rcases List.mem_append.mp hq with hq | hq
                · exact hr q hq i hi
                · rw [List.mem_singleton.mp hq]; exact hp.1 i hi)
              (fun q hq j hj => by
                rcases List.mem_append.mp hq with hq | hq
                · exact hh q hq j hj
                · rw [List.mem_singleton.mp hq]; exact hp.2 j hj)
        · have hpN : hAncOff q + j < N := by have := (hL q).hAnc_end; omega
          have hne : q ≠ q₀ := fun h => hq₀_not (h ▸ hq)
          have hnot : ¬ ((∃ i < W, hAncOff q + j = regOff q₀ + i) ∨
              (∃ j' < S, hAncOff q + j = hAncOff q₀ + j')) := by
            rintro (⟨i, hi, h⟩ | ⟨j', hj', h⟩)
            · exact hdisj_rh q₀ q i hi j hj h.symm
            · exact hdisj_hh q q₀ hne j hj j' hj' h
          rw [readBit_of_lt Z₀ hpN]
          dsimp only [Z₀]
          rw [ite_eq_right hnot, ← readBit_of_lt Y hpN]
          exact hcond.2 q (List.mem_append_left _ hq) j hj ha
      have hZ₀_wit : ∀ i < S * slotWidth W, readBit Z₀ (witOff + i) = bits.getD i false :=
        fun i hi => by
          have hpN : witOff + i < N := by have := (hL q₀).wit_end; omega
          rw [readBit_of_lt Z₀ hpN,
            hZ₀_l.1 ⟨witOff + i, hpN⟩ (fun q _ r hr => (hL q).wit_disj_reg i hi r hr)
              (fun q _ j hj => (hL q).wit_disj_hAnc i hi j hj),
            ← readBit_of_lt X hpN, hXwit i hi]
      have hZ₀_hAnc : ∀ j < S, readBit Z₀ (hAncOff q₀ + j) = false := fun j hj => by
        have hpN : hAncOff q₀ + j < N := by have := (hL q₀).hAnc_end; omega
        rw [readBit_of_lt Z₀ hpN]
        dsimp only [Z₀]
        rw [ite_eq_left (Or.inr ⟨j, hj, rfl⟩), ← readBit_of_lt X hpN]
        exact hXhAnc q₀ j hj
      have hZ₀_sc : ∀ m < 5, readBit Z₀ (sc0 q₀ + m) = false := fun m hm => by
        have hpN : sc0 q₀ + m < N := by have := (hL q₀).sc_end; omega
        rw [readBit_of_lt Z₀ hpN,
          hZ₀_l.1 ⟨sc0 q₀ + m, hpN⟩ (fun q _ r hr => (hdisj_rs q q₀ r hr m hm).symm)
            (fun q _ j hj => (hdisj_hs q q₀ j hj m hm).symm),
          ← readBit_of_lt X hpN, hXsc q₀ m hm]
      have hYq₀ : (∀ p : Fin N, (∀ i < W, p.val ≠ regOff q₀ + i) →
            (∀ j < S, p.val ≠ hAncOff q₀ + j) → Y p = Z₀ p) ∧
          (∀ j < S, isActiveH W bits j = true → readBit Y (hAncOff q₀ + j) = false) := by
        refine ⟨fun p hr hh => ?_, hcond.2 q₀ (List.mem_append_right _ List.mem_cons_self)⟩
        dsimp only [Z₀]
        rw [ite_eq_right]
        rintro (⟨i, hi, h⟩ | ⟨j, hj, h⟩)
        · exact hr i hi h
        · exact hh j hj h
      rw [hih Z₀, ite_eq_left hZ₀_l, eval_codes_ket_apply (hL q₀) hv Z₀ hZ₀_wit hZ₀_hAnc hZ₀_sc Y,
        ite_eq_left hYq₀, hZ₀_reg]
      congr 1
      exact congrArg List.prod (List.map_congr_left fun q hq => by rw [hZ₀_other q hq])
    · rw [ite_eq_right hcond]
      by_cases hZ₀_l : (∀ p : Fin N, (∀ q ∈ l, ∀ i < W, p.val ≠ regOff q + i) →
            (∀ q ∈ l, ∀ j < S, p.val ≠ hAncOff q + j) → Z₀ p = X p) ∧
          (∀ q ∈ l, ∀ j < S, isActiveH W bits j = true → readBit Z₀ (hAncOff q + j) = false)
      · have hZ₀_wit : ∀ i < S * slotWidth W, readBit Z₀ (witOff + i) = bits.getD i false :=
          fun i hi => by
            have hpN : witOff + i < N := by have := (hL q₀).wit_end; omega
            rw [readBit_of_lt Z₀ hpN,
              hZ₀_l.1 ⟨witOff + i, hpN⟩ (fun q _ r hr => (hL q).wit_disj_reg i hi r hr)
                (fun q _ j hj => (hL q).wit_disj_hAnc i hi j hj),
              ← readBit_of_lt X hpN, hXwit i hi]
        have hZ₀_hAnc : ∀ j < S, readBit Z₀ (hAncOff q₀ + j) = false := fun j hj => by
          have hpN : hAncOff q₀ + j < N := by have := (hL q₀).hAnc_end; omega
          rw [readBit_of_lt Z₀ hpN]; dsimp only [Z₀]
          rw [ite_eq_left (Or.inr ⟨j, hj, rfl⟩), ← readBit_of_lt X hpN]; exact hXhAnc q₀ j hj
        have hZ₀_sc : ∀ m < 5, readBit Z₀ (sc0 q₀ + m) = false := fun m hm => by
          have hpN : sc0 q₀ + m < N := by have := (hL q₀).sc_end; omega
          rw [readBit_of_lt Z₀ hpN,
            hZ₀_l.1 ⟨sc0 q₀ + m, hpN⟩ (fun q _ r hr => (hdisj_rs q q₀ r hr m hm).symm)
              (fun q _ j hj => (hdisj_hs q q₀ j hj m hm).symm),
            ← readBit_of_lt X hpN, hXsc q₀ m hm]
        rw [eval_codes_ket_apply (hL q₀) hv Z₀ hZ₀_wit hZ₀_hAnc hZ₀_sc Y, ite_eq_right, mul_zero]
        intro hYq₀
        apply hcond
        refine ⟨fun p hr hh => ?_, fun q hq j hj ha => ?_⟩
        · have h1 := hYq₀.1 p (hr q₀ (List.mem_append_right _ List.mem_cons_self))
            (hh q₀ (List.mem_append_right _ List.mem_cons_self))
          exact h1.trans (hZ₀_l.1 p (fun q hq => hr q (List.mem_append_left _ hq))
            (fun q hq => hh q (List.mem_append_left _ hq)))
        · rcases List.mem_append.mp hq with hq | hq
          · have hpN : hAncOff q + j < N := by have := (hL q).hAnc_end; omega
            have hne : q ≠ q₀ := fun h => hq₀_not (h ▸ hq)
            have h1 := hYq₀.1 ⟨hAncOff q + j, hpN⟩
              (fun i hi => (hdisj_rh q₀ q i hi j hj).symm)
              (fun j' hj' => hdisj_hh q q₀ hne j hj j' hj')
            rw [readBit_of_lt Y hpN, h1, ← readBit_of_lt Z₀ hpN]
            exact hZ₀_l.2 q hq j hj ha
          · rw [List.mem_singleton.mp hq]
            exact hYq₀.2 j hj ha
      · rw [hih Z₀, ite_eq_right hZ₀_l, zero_mul]

/-- **Exact parallel multi-copy measurement distribution** for `Q` copies of `Universal.codes`
running on pairwise-disjoint `(regOff q, hAncOff q, sc0 q)` blocks with a shared read-only
witness `witOff`, followed by a classical postprocessing circuit `post` whose output on qubit `0`
depends only on the `Q` answer qubits `regOff q`. -/
theorem measureProb_parallel_codes_post {N witOff W S Q : ℕ}
    (regOff hAncOff sc0 : Fin Q → ℕ)
    (hW : 0 < W)
    (hL : ∀ q : Fin Q, Layout N witOff (regOff q) (hAncOff q) (sc0 q) W S)
    (hdisj_rr : ∀ q₁ q₂ : Fin Q, q₁ ≠ q₂ → ∀ i₁ < W, ∀ i₂ < W, regOff q₁ + i₁ ≠ regOff q₂ + i₂)
    (hdisj_rh : ∀ q₁ q₂ : Fin Q, ∀ i < W, ∀ j < S, regOff q₁ + i ≠ hAncOff q₂ + j)
    (hdisj_rs : ∀ q₁ q₂ : Fin Q, ∀ i < W, ∀ k < 5, regOff q₁ + i ≠ sc0 q₂ + k)
    (hdisj_hh : ∀ q₁ q₂ : Fin Q, q₁ ≠ q₂ → ∀ j₁ < S, ∀ j₂ < S, hAncOff q₁ + j₁ ≠ hAncOff q₂ + j₂)
    (hdisj_hs : ∀ q₁ q₂ : Fin Q, ∀ j < S, ∀ k < 5, hAncOff q₁ + j ≠ sc0 q₂ + k)
    {bits : List Bool} (hv : validCircuit W S bits = true)
    (X : Fin N → Bool)
    (hXwit : ∀ i < S * slotWidth W, readBit X (witOff + i) = bits.getD i false)
    (hXhAnc : ∀ q : Fin Q, ∀ j < S, readBit X (hAncOff q + j) = false)
    (hXsc : ∀ q : Fin Q, ∀ k < 5, readBit X (sc0 q + k) = false)
    {post : List GateCode} (hpost : IsClassical N post)
    (P : (Fin Q → Bool) → Bool)
    (hP : ∀ Y : Fin N → Bool,
      (∀ p : Fin N, (∀ q : Fin Q, ∀ i < W, p.val ≠ regOff q + i) →
        (∀ q : Fin Q, ∀ j < S, p.val ≠ hAncOff q + j) → Y p = X p) →
      (classicalRun post Y ∈ accepting N ↔ P (fun q => Y ⟨regOff q, by
        have := (hL q).reg_end; omega⟩) = true)) :
    measureProb (Circuit.eval (Circuit.ofCodes N
      (((List.finRange Q).flatMap fun q =>
        codes witOff (regOff q) (hAncOff q) (sc0 q) W S) ++ post)) (ket X)) (accepting N) =
      ∑ b : Fin Q → Bool, (if P b then (1 : ℝ) else 0) *
        ∏ q : Fin Q, if b q then
          measureProb (Circuit.run (Circuit.ofCodes W (decodeCircuit W S bits))
            (X ∘ blockEmb (regOff q) (hL q).reg_end)) (accepting W)
        else
          1 - measureProb (Circuit.run (Circuit.ofCodes W (decodeCircuit W S bits))
            (X ∘ blockEmb (regOff q) (hL q).reg_end)) (accepting W) := by
  classical
  set gs := decodeCircuit W S bits
  set C := Circuit.ofCodes W gs
  let sC : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ plusCount W bits S
  let offAll (Y : Fin N → Bool) : Prop :=
    ∀ p : Fin N, (∀ q : Fin Q, ∀ i < W, p.val ≠ regOff q + i) →
      (∀ q : Fin Q, ∀ j < S, p.val ≠ hAncOff q + j) → Y p = X p
  -- Step 1: exact product amplitude after all `Q` copies via `eval_parallel_codes_ket_apply`.
  have hfull := eval_parallel_codes_ket_apply regOff hAncOff sc0 hL
    hdisj_rr hdisj_rh hdisj_rs hdisj_hh hdisj_hs hv X hXwit hXhAnc hXsc
  -- Step 2: evaluate `measureProb` after `post` and collapse the `hAnc` and non-output wires!
  rw [Circuit.ofCodes_append, Circuit.eval_append, Circuit.measureProb_eval_ofCodes hpost]
  -- Index set of all active `(reg, free-hAnc)` wires.
  let freeS : Finset (Fin S) := Finset.univ.filter fun j => !isActiveH W bits j.val
  have hfreeS_card : freeS.card = plusCount W bits S := by
    unfold freeS plusCount
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine Finset.card_bij (fun j _ => j.val) (fun j hj => ?_) (fun _ _ _ _ h => Fin.ext h)
      (fun a ha => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_filter, List.mem_range] at hj ⊢
      exact ⟨j.isLt, hj⟩
    · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at ha
      exact ⟨⟨a, ha.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩, rfl⟩
  let domEmb : (Fin Q × Fin W) ⊕ (Fin Q × {j : Fin S // j ∈ freeS}) ↪ Fin N :=
    ⟨fun x => match x with
      | .inl (q, i) => ⟨regOff q + i.val, by have := (hL q).reg_end; omega⟩
      | .inr (q, j) => ⟨hAncOff q + j.val.val, by have := (hL q).hAnc_end; omega⟩, by
      rintro (⟨q₁, i₁⟩ | ⟨q₁, j₁⟩) (⟨q₂, i₂⟩ | ⟨q₂, j₂⟩) h
      · have hv : regOff q₁ + i₁.val = regOff q₂ + i₂.val := congrArg Fin.val h
        by_cases hq : q₁ = q₂
        · subst hq; exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (Nat.add_left_cancel hv)))
        · exact absurd hv (hdisj_rr q₁ q₂ hq i₁.val i₁.isLt i₂.val i₂.isLt)
      · have hv : regOff q₁ + i₁.val = hAncOff q₂ + j₂.val.val := congrArg Fin.val h
        exact absurd hv (hdisj_rh q₁ q₂ i₁.val i₁.isLt j₂.val.val j₂.val.isLt)
      · have hv : hAncOff q₁ + j₁.val.val = regOff q₂ + i₂.val := congrArg Fin.val h
        exact absurd hv.symm (hdisj_rh q₂ q₁ i₂.val i₂.isLt j₁.val.val j₁.val.isLt)
      · have hv : hAncOff q₁ + j₁.val.val = hAncOff q₂ + j₂.val.val := congrArg Fin.val h
        by_cases hq : q₁ = q₂
        · subst hq
          exact congrArg Sum.inr
            (Prod.ext rfl (Subtype.ext (Fin.ext (Nat.add_left_cancel hv))))
        · exact absurd hv (hdisj_hh q₁ q₂ hq j₁.val.val j₁.val.isLt j₂.val.val j₂.val.isLt)⟩
  have hcond_agree (Y : Fin N → Bool) :
      ((∀ p : Fin N, (∀ q : Fin Q, ∀ i < W, p.val ≠ regOff q + i) →
          (∀ q : Fin Q, ∀ j < S, p.val ≠ hAncOff q + j) → Y p = X p) ∧
        (∀ q : Fin Q, ∀ j < S, isActiveH W bits j = true →
          readBit Y (hAncOff q + j) = false)) ↔ AgreeOff domEmb Y X := by
    constructor
    · rintro ⟨hoff, hact⟩ p hp
      by_cases hh : ∃ q : Fin Q, ∃ j < S, p.val = hAncOff q + j
      · obtain ⟨q, j, hj, hpj⟩ := hh
        have hact_j : isActiveH W bits j = true := by
          by_contra hf
          exact hp (.inr (q, ⟨⟨j, hj⟩, by simp [freeS, Bool.eq_false_iff.mpr hf]⟩))
            (Fin.ext hpj.symm)
        have hy := hact q j hj hact_j
        have hx := hXhAnc q j hj
        rw [← hpj] at hy hx
        rw [readBit_of_lt Y p.isLt] at hy
        rw [readBit_of_lt X p.isLt] at hx
        exact hy.trans hx.symm
      · push Not at hh
        exact hoff p (fun q i hi h => hp (.inl (q, ⟨i, hi⟩)) (Fin.ext h.symm))
          (fun q j hj => hh q j hj)
    · intro hA
      refine ⟨fun p hr hh => hA p fun x hx => ?_, fun q j hj ha => ?_⟩
      · rcases x with ⟨q, i⟩ | ⟨q, j⟩
        · exact hr q i.val i.isLt (congrArg Fin.val hx).symm
        · exact hh q j.val.val j.val.isLt (congrArg Fin.val hx).symm
      · have hpN : hAncOff q + j < N := by have := (hL q).hAnc_end; omega
        rw [readBit_of_lt Y hpN, hA ⟨hAncOff q + j, hpN⟩ fun x hx => ?_, ← readBit_of_lt X hpN,
          hXhAnc q j hj]
        rcases x with ⟨q', i⟩ | ⟨q', ⟨j', hj'⟩⟩
        · exact hdisj_rh q' q i.val i.isLt j hj (congrArg Fin.val hx)
        · have hv : hAncOff q' + j'.val = hAncOff q + j := congrArg Fin.val hx
          by_cases hqq : q' = q
          · subst hqq
            have hjj : j'.val = j := Nat.add_left_cancel hv
            simp only [freeS, Finset.mem_filter, Finset.mem_univ, true_and, hjj, ha,
              Bool.not_true, Bool.false_eq_true] at hj'
          · exact hdisj_hh q' q hqq j'.val j'.isLt j hj hv
  have hnorm_sC : ‖sC‖ ^ 2 = ((2 : ℝ) ^ plusCount W bits S)⁻¹ := by
    simp only [sC, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg 2)]
    rw [← pow_mul, mul_comm (plusCount W bits S) 2, pow_mul, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow]
  have hterm_Y (Y : Fin N → Bool) :
      (if classicalRun post Y ∈ accepting N then
        ‖(Circuit.eval (Circuit.ofCodes N ((List.finRange Q).flatMap fun q =>
          codes witOff (regOff q) (hAncOff q) (sc0 q) W S)) (ket X)).ofLp Y‖ ^ 2 else 0) =
      if AgreeOff domEmb Y X then
        (if P (fun q => Y ⟨regOff q, by have := (hL q).reg_end; omega⟩) then (1 : ℝ) else 0) *
          (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q *
          ∏ q : Fin Q, ‖(Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)).ofLp
            (Y ∘ blockEmb (regOff q) (hL q).reg_end)‖ ^ 2
      else 0 := by
    rw [hfull Y]
    by_cases hA : AgreeOff domEmb Y X
    · rw [ite_eq_left ((hcond_agree Y).2 hA), ite_eq_left hA]
      have hoff : offAll Y := ((hcond_agree Y).2 hA).1
      rw [if_congr (hP Y hoff) rfl rfl]
      have hprod : ‖sC ^ Q * ∏ q : Fin Q,
          (Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)).ofLp
            (Y ∘ blockEmb (regOff q) (hL q).reg_end)‖ ^ 2 =
          (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q *
          ∏ q : Fin Q, ‖(Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)).ofLp
            (Y ∘ blockEmb (regOff q) (hL q).reg_end)‖ ^ 2 := by
        rw [norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm Q 2, pow_mul, hnorm_sC,
          norm_prod, ← Finset.prod_pow]
      change (if P _ = true then ‖sC ^ Q * ∏ q : Fin Q,
          (Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)).ofLp
            (Y ∘ blockEmb (regOff q) (hL q).reg_end)‖ ^ 2 else 0) = _
      rw [hprod]
      split_ifs <;> ring
    · rw [ite_eq_right (mt (hcond_agree Y).1 hA), ite_eq_right hA]; simp
  simp_rw [hterm_Y]
  have hcomp_sum := sum_agreeOff_comp domEmb X fun z =>
    (if P (fun q => z (.inl (q, ⟨0, hW⟩))) then (1 : ℝ) else 0) *
      (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q *
      ∏ q : Fin Q, ‖(Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)).ofLp
        (fun i => z (.inl (q, i)))‖ ^ 2
  have hmatch :
      (∑ Y : Fin N → Bool, if AgreeOff domEmb Y X then
          (if P (fun q => Y ⟨regOff q, by have := (hL q).reg_end; omega⟩) then (1 : ℝ) else 0) *
            (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q *
            ∏ q : Fin Q, ‖(Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)).ofLp
              (Y ∘ blockEmb (regOff q) (hL q).reg_end)‖ ^ 2
        else 0) =
      ∑ z : ((Fin Q × Fin W) ⊕ (Fin Q × {j : Fin S // j ∈ freeS})) → Bool,
        (if P (fun q => z (.inl (q, ⟨0, hW⟩))) then (1 : ℝ) else 0) *
          (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q *
          ∏ q : Fin Q, ‖(Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)).ofLp
            (fun i => z (.inl (q, i)))‖ ^ 2 := by
    refine (Finset.sum_congr rfl fun Y _ => if_congr Iff.rfl ?_ rfl).trans hcomp_sum
    have hq_eq : (fun q : Fin Q => Y ⟨regOff q, by have := (hL q).reg_end; omega⟩) =
        fun q => (Y ∘ domEmb) (.inl (q, ⟨0, hW⟩)) :=
      funext fun q => congrArg Y (Fin.ext (show regOff q = regOff q + 0 by omega))
    have hreg_eq (q : Fin Q) : Y ∘ blockEmb (regOff q) (hL q).reg_end =
        fun i => (Y ∘ domEmb) (.inl (q, i)) :=
      funext fun i => congrArg Y (Fin.ext (show i.val + regOff q = regOff q + i.val by omega))
    rw [hq_eq]
    congr 1
    exact Finset.prod_congr rfl fun q _ => by rw [hreg_eq q]
  rw [hmatch]
  -- Split `z` into `(z_reg : Fin Q → Fin W → Bool)` and `(z_anc : Fin Q × freeS → Bool)`.
  let eSplit : (((Fin Q × Fin W) ⊕ (Fin Q × {j : Fin S // j ∈ freeS})) → Bool) ≃
      (Fin Q → Fin W → Bool) × ((Fin Q × {j : Fin S // j ∈ freeS}) → Bool) :=
    (Equiv.sumArrowEquivProdArrow _ _ Bool).trans
      (Equiv.prodCongr (Equiv.curry (Fin Q) (Fin W) Bool) (Equiv.refl _))
  rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type]
  have hcard_anc : (Fintype.card ((Fin Q × {j : Fin S // j ∈ freeS}) → Bool) : ℝ) =
      ((2 : ℝ) ^ plusCount W bits S) ^ Q := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe, hfreeS_card, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_mul']
  have hsum_anc (u : Fin Q → Fin W → Bool) :
      (∑ _v : (Fin Q × {j : Fin S // j ∈ freeS}) → Bool,
        (if P (fun q => u q ⟨0, hW⟩) then (1 : ℝ) else 0) *
          (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q *
          ∏ q : Fin Q, ‖(Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)).ofLp (u q)‖ ^ 2) =
      (if P (fun q => u q ⟨0, hW⟩) then (1 : ℝ) else 0) *
        ∏ q : Fin Q, ‖(Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)).ofLp (u q)‖ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_anc]
    have hinv :
        ((2 : ℝ) ^ plusCount W bits S) ^ Q * (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
    calc ((2 : ℝ) ^ plusCount W bits S) ^ Q *
          ((if P (fun q => u q ⟨0, hW⟩) then (1 : ℝ) else 0) *
            (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q *
            ∏ q : Fin Q, ‖(Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)).ofLp (u q)‖ ^ 2)
        = (if P (fun q => u q ⟨0, hW⟩) then (1 : ℝ) else 0) *
            (((2 : ℝ) ^ plusCount W bits S) ^ Q * (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q) *
            ∏ q : Fin Q,
              ‖(Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)).ofLp (u q)‖ ^ 2 := by
            ring
      _ = _ := by rw [hinv, mul_one]
  simp only [eSplit, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply,
    Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.curry_symm_apply,
    Function.uncurry_apply_pair, hsum_anc]
  -- Group `u : Fin Q → Fin W → Bool` by output bits `b q = u q 0`.
  rw [← Finset.sum_fiberwise Finset.univ (fun u : Fin Q → Fin W → Bool => fun q => u q ⟨0, hW⟩)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hfib : Finset.univ.filter (fun u : Fin Q → Fin W → Bool => (fun q => u q ⟨0, hW⟩) = b) =
      Fintype.piFinset fun q => Finset.univ.filter fun z : Fin W → Bool => z ⟨0, hW⟩ = b q := by
    ext u; simp [Fintype.mem_piFinset, funext_iff]
  rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2],
    ← Finset.mul_sum, hfib,
    ← Finset.prod_univ_sum
      (fun q : Fin Q => Finset.univ.filter fun z : Fin W → Bool => z ⟨0, hW⟩ = b q)
      (fun q z => ‖(Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)).ofLp z‖ ^ 2)]
  congr 1
  refine Finset.prod_congr rfl fun q _ => ?_
  have hone : ∑ z : Fin W → Bool,
      ‖(Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)).ofLp z‖ ^ 2 = 1 := by
    rw [← measureProb, measureProb_univ, Circuit.norm_run, one_pow]
  have htrue : ∑ z ∈ Finset.univ.filter (fun z : Fin W → Bool => z ⟨0, hW⟩ = true),
      ‖(Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)).ofLp z‖ ^ 2 =
      measureProb (Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)) (accepting W) := by
    unfold measureProb
    congr 1; ext z; simp [mem_accepting hW]
  cases hb : b q
  · have hfalse : ∑ z ∈ Finset.univ.filter (fun z : Fin W → Bool => z ⟨0, hW⟩ = false),
        ‖(Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)).ofLp z‖ ^ 2 =
        1 - measureProb (Circuit.run C (X ∘ blockEmb (regOff q) (hL q).reg_end)) (accepting W) := by
      rw [← hone, ← htrue, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun z : Fin W → Bool => z ⟨0, hW⟩ = true)]
      simp
    simpa [hb] using hfalse
  · simpa [hb] using htrue

end Cslib.Quantum.Universal
