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
public import CslibFrontier.Foundations.Data.BitString.List

import CslibFrontier.Tactic.PolyTime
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

1. **Hadamard phase:** conditioned on `isActive && isH && tgt[i]`, Fredkin gates
   (`GateCode.fredkinCodes`) swap data wire `reg[i]` with `hAnc_j`; an unconditional Hadamard gate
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

* `Cslib.Quantum.Universal.slotWidth`, `Cslib.Quantum.Universal.validCircuit`: one-hot circuit
  width and validation predicate.
* `Cslib.Quantum.Universal.encodeCircuit`, `Cslib.Quantum.Universal.decodeCircuit`: exact encoding
  and decoding of well-formed `GateCode` circuits.
* `Cslib.Quantum.Universal.codes`: exact universal quantum circuit over `GateCode`.
* `Cslib.Quantum.Universal.Layout`, `Cslib.Quantum.Universal.ParallelLayout`: wire-disjointness
  layouts for single and parallel universal circuit executions, witnessed non-vacuously by
  `Layout.canonical` and `ParallelLayout.canonical`.

## Main results

* `Cslib.Quantum.Universal.validCircuit_encodeCircuit`,
  `Cslib.Quantum.Universal.decodeCircuit_encodeCircuit`,
  `Cslib.Quantum.Universal.wellFormed_decodeCircuit`: encoding round-trip and well-formedness.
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

private theorem slotWidth_block_le {W m : ℕ} (hm : m ≤ 2) : 2 + m * W + W ≤ slotWidth W := by
  unfold slotWidth
  nlinarith

private theorem slotWidth_block_lt {W m i : ℕ} (hm : m ≤ 2) (hi : i < W) :
    2 + m * W + i < slotWidth W := by
  unfold slotWidth
  nlinarith

/-- One-hot bitmask of length `W` with `true` only at index `idx` (all `false` if `idx ≥ W`). -/
private def oneHot (W idx : ℕ) : List Bool :=
  (List.range W).map fun i => decide (i = idx)

/-- Encode a single optional `GateCode` into `slotWidth W` classical bits. -/
private def encodeSlot (W : ℕ) : Option GateCode → List Bool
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
def encodeCircuit (W S : ℕ) (gs : List GateCode) : List Bool :=
  (List.range S).flatMap fun j => encodeSlot W gs[j]?

/-- Validate a `slotWidth W`-bit gate-slot description. -/
private def validSlot (W : ℕ) (bits : List Bool) : Bool :=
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

/-- Validate an `S * slotWidth W`-bit circuit description. -/
def validCircuit (W S : ℕ) (bits : List Bool) : Bool :=
  decide (bits.length = S * slotWidth W) &&
    (List.range S).all fun j => validSlot W (BitString.listRow (slotWidth W) j bits)

/-- Decode a single gate slot into `Option GateCode`. -/
private def decodeSlot (W : ℕ) (bits : List Bool) : Option GateCode :=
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
def decodeCircuit (W S : ℕ) (bits : List Bool) : List GateCode :=
  (List.range S).filterMap fun j => decodeSlot W (BitString.listRow (slotWidth W) j bits)

/-! #### One-hot and encode/decode lemmas -/

private theorem length_oneHot (W idx : ℕ) : (oneHot W idx).length = W := by
  simp only [oneHot, List.length_map, List.length_range]

private theorem getD_oneHot (W idx i : ℕ) :
    (oneHot W idx).getD i false = decide (i < W ∧ i = idx) := by
  unfold oneHot
  by_cases hi : i < W
  · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
    simp [hi]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp [hi]

private theorem getD_replicate_false (W i : ℕ) :
    (List.replicate W false).getD i false = false := by
  simp [List.getD_eq_getElem?_getD]

private theorem getD_oneHot_and_eq_false {W a b i : ℕ} (hab : a ≠ b) :
    ((oneHot W a).getD i false && (oneHot W b).getD i false) = false := by
  simp only [getD_oneHot, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  by_cases h : i = a
  · exact Or.inr fun hb => hab (h ▸ hb.2)
  · exact Or.inl fun ha => h ha.2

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
    (List.range W).find? P = some t :=
  List.find?_eq_some_iff_getElem.mpr
    ⟨(hP t ht).trans (decide_eq_true rfl), t, by simpa using ht, by simp, fun j hj => by
      simp only [List.getElem_range, hP j (hj.trans ht), decide_eq_false (Nat.ne_of_lt hj),
        Bool.not_false]⟩

private theorem count_oneHot_of_lt {W idx : ℕ} (h : idx < W) : (oneHot W idx).count true = 1 := by
  unfold oneHot
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  have hfilt : (List.range W).filter (fun i => decide (i = idx) == true) = [idx] :=
    filter_range_eq_singleton h fun i _ => by simp
  exact (congrArg List.length hfilt).trans rfl

private theorem length_encodeSlot (W : ℕ) (og : Option GateCode) :
    (encodeSlot W og).length = slotWidth W := by
  rcases og with _ | ⟨_ | _, t, _ | ⟨c₁, _ | ⟨c₂, rest⟩⟩⟩ <;>
    simp only [encodeSlot, slotWidth, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, length_oneHot] <;>
    omega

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

private theorem listRow_encodeCircuit {W S j : ℕ} (gs : List GateCode) (hj : j < S) :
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
  simp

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
  · rw [← List.drop_drop]
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.append_assoc]
    rw [List.drop_left' h1]
    exact List.take_left' h2
  · rw [show 2 + 2 * W = (2 + W) + W by omega, ← List.drop_drop, ← List.drop_drop]
    simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
      List.append_assoc]
    rw [List.drop_left' h1, List.drop_left' h2]
    exact List.take_of_length_le h3.le

/-- Any well-formed classical slot parts `(l1, l2, l3)` satisfy `validSlot`. -/
private theorem validSlot_classical_parts {W : ℕ} {l1 l2 l3 : List Bool}
    (h1 : l1.length = W) (h2 : l2.length = W) (h3 : l3.length = W)
    (hc1 : l1.count true = 1) (hc2 : l2.count true ≤ 1) (hc3 : l3.count true ≤ 1)
    (hd12 : ∀ i < W, (l1.getD i false && l2.getD i false) = false)
    (hd13 : ∀ i < W, (l1.getD i false && l3.getD i false) = false)
    (hd23 : ∀ i < W, (l2.getD i false && l3.getD i false) = false) :
    validSlot W ([true, false] ++ l1 ++ l2 ++ l3) = true := by
  obtain ⟨hb0, hb1, ht1, ht2, ht3⟩ := slot_parts_drop_take true false h1 h2 h3
  have hall : ((List.range W).all fun i =>
      !(l1.getD i false && l2.getD i false) &&
      !(l1.getD i false && l3.getD i false) &&
      !(l2.getD i false && l3.getD i false)) = true := by
    rw [List.all_eq_true]
    intro i hi
    have hiW : i < W := List.mem_range.mp hi
    rw [hd12 i hiW, hd13 i hiW, hd23 i hiW]
    rfl
  simp only [validSlot, hb0, hb1, ht1, ht2, ht3, hall, slotWidth, List.length_append,
    List.length_cons, List.length_nil, h1, h2, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq, hc1, hc2, hc3, and_true]
  omega

/-- Any well-formed gate encodes into a valid slot. -/
private theorem validSlot_encodeSlot_some {W : ℕ} {g : GateCode} (hg : g.WellFormed W) :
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
      decide_eq_true_eq, count_oneHot_of_lt ht, List.count_replicate, beq_iff_eq,
      Bool.false_eq_true, ↓reduceIte, and_self, and_true]
    omega
  | (true, _, _ :: _), ⟨_, hne⟩ => exact absurd hne (List.cons_ne_nil _ _)
  | (false, t, []), ⟨_, _, hlt⟩ =>
    have ht : t < W := hlt t List.mem_cons_self
    exact validSlot_classical_parts (length_oneHot W t) List.length_replicate List.length_replicate
      (count_oneHot_of_lt ht) (by simp [List.count_replicate]) (by simp [List.count_replicate])
      (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)
  | (false, t, [c₁]), ⟨_, hnd, hlt⟩ =>
    have ht : t < W := hlt t (by simp)
    have hc₁ : c₁ < W := hlt c₁ (by simp)
    have htc₁ : t ≠ c₁ := by
      simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd
      exact hnd.1
    exact validSlot_classical_parts (length_oneHot W t) (length_oneHot W c₁) List.length_replicate
      (count_oneHot_of_lt ht) (count_oneHot_of_lt hc₁).le (by simp [List.count_replicate])
      (fun _ _ => getD_oneHot_and_eq_false htc₁) (fun _ _ => by simp) (fun _ _ => by simp)
  | (false, t, [c₁, c₂]), ⟨_, hnd, hlt⟩ =>
    have ht : t < W := hlt t (by simp)
    have hc₁ : c₁ < W := hlt c₁ (by simp)
    have hc₂ : c₂ < W := hlt c₂ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true, not_or] at hnd
    exact validSlot_classical_parts (length_oneHot W t) (length_oneHot W c₁) (length_oneHot W c₂)
      (count_oneHot_of_lt ht) (count_oneHot_of_lt hc₁).le (count_oneHot_of_lt hc₂).le
      (fun _ _ => getD_oneHot_and_eq_false hnd.1.1)
      (fun _ _ => getD_oneHot_and_eq_false hnd.1.2)
      (fun _ _ => getD_oneHot_and_eq_false hnd.2)
  | (false, _, _ :: _ :: _ :: _), ⟨hlen, _, _⟩ => simp at hlen

/-- An inactive slot (`none`) is valid. -/
private theorem validSlot_encodeSlot_none (W : ℕ) : validSlot W (encodeSlot W none) = true := by
  have hrep (off : ℕ) (hoff : off + W ≤ slotWidth W) :
      ((List.replicate (slotWidth W) false).drop off).take W = List.replicate W false := by
    rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
  simp only [validSlot, encodeSlot, getD_replicate_false,
    hrep 2 (by unfold slotWidth; omega),
    hrep (2 + W) (by unfold slotWidth; omega),
    hrep (2 + 2 * W) (by unfold slotWidth; omega),
    List.length_replicate, Bool.not_false, ↓reduceIte, List.count_replicate, beq_iff_eq,
    Bool.false_eq_true, decide_true, Bool.and_self]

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
private theorem decodeSlot_encodeSlot_some {W : ℕ} {g : GateCode} (hg : g.WellFormed W) :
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

private theorem decodeSlot_encodeSlot_none (W : ℕ) : decodeSlot W (encodeSlot W none) = none := by
  simp only [decodeSlot, encodeSlot, getD_replicate_false, Bool.not_false, ↓reduceIte]

private theorem filterMap_range_getElem?_eq_of_length_le {α : Type*} {S : ℕ} {gs : List α}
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
  have ht_mem : t ∈ (List.range W).filter fun i => l.getD i false := by
    rw [ht_eq]
    simp
  rw [List.mem_filter, List.mem_range] at ht_mem
  refine ⟨t, ht_mem.1, fun i hi => ?_⟩
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  constructor
  · intro hli
    have hi_mem : i ∈ (List.range W).filter fun j => l.getD j false :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hi, hli⟩
    rw [ht_eq, List.mem_singleton] at hi_mem
    exact hi_mem
  · rintro rfl
    exact ht_mem.2

private theorem unique_of_count_le_one {W : ℕ} {l : List Bool} (hl : l.length = W)
    (hc : l.count true ≤ 1) :
    ∀ i < W, ∀ j < W, l.getD i false = true → l.getD j false = true → i = j := by
  intro i hi j hj hli hlj
  have hf : ((List.range W).filter fun x => l.getD x false).length ≤ 1 :=
    (length_filter_range_eq_count hl).symm ▸ hc
  set fl := (List.range W).filter fun x => l.getD x false
  have hi_m : i ∈ fl := List.mem_filter.mpr ⟨List.mem_range.mpr hi, hli⟩
  have hj_m : j ∈ fl := List.mem_filter.mpr ⟨List.mem_range.mpr hj, hlj⟩
  cases hfl : fl with
  | nil =>
    rw [hfl] at hi_m
    simp at hi_m
  | cons a rest =>
    have hrest : rest = [] := by
      rw [hfl, List.length_cons] at hf
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hrest
    rw [hfl, List.mem_singleton] at hi_m hj_m
    exact hi_m.trans hj_m.symm

/-- Structural view of a valid `slotWidth W`-bit gate slot. -/
private inductive ValidSlotView (W : ℕ) (bits : List Bool) : Prop
  | inactive (h0 : bits.getD 0 false = false) (h1 : bits.getD 1 false = false)
      (hdec : decodeSlot W bits = none)
  | hadamard (t : ℕ) (htW : t < W)
      (h0 : bits.getD 0 false = true) (h1 : bits.getD 1 false = true)
      (htgt : ∀ i < W, bits.getD (2 + i) false = decide (i = t))
      (hdec : decodeSlot W bits = some (true, t, []))
  | classical (t : ℕ) (htW : t < W) (cs : List ℕ)
      (h0 : bits.getD 0 false = true) (h1 : bits.getD 1 false = false)
      (htgt : ∀ i < W, bits.getD (2 + i) false = decide (i = t))
      (huniq1 : ∀ i < W, ∀ j < W, bits.getD (2 + W + i) false = true →
        bits.getD (2 + W + j) false = true → i = j)
      (huniq2 : ∀ i < W, ∀ j < W, bits.getD (2 + 2 * W + i) false = true →
        bits.getD (2 + 2 * W + j) false = true → i = j)
      (hc1t : bits.getD (2 + W + t) false = false)
      (hc2t : bits.getD (2 + 2 * W + t) false = false)
      (hcs_mem : ∀ c, c ∈ cs ↔ c < W ∧ (bits.getD (2 + W + c) false = true ∨
        bits.getD (2 + 2 * W + c) false = true))
      (hwf : GateCode.WellFormed W (false, t, cs))
      (hdec : decodeSlot W bits = some (false, t, cs))

/-- Unpack a valid gate slot into its exact wire-mask semantics and well-formedness. -/
private theorem validSlot_view {W : ℕ} {bits : List Bool} (hv : validSlot W bits = true) :
    ValidSlotView W bits := by
  simp only [validSlot, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hlen, hbody⟩ := hv
  have hle0 : 2 + W ≤ slotWidth W := by simpa using slotWidth_block_le (W := W) (m := 0) (by omega)
  have hle1 : 2 + W + W ≤ slotWidth W := by
    simpa [one_mul] using slotWidth_block_le (W := W) (m := 1) (by omega)
  have hle2 : 2 + 2 * W + W ≤ slotWidth W := slotWidth_block_le (m := 2) le_rfl
  have hlen_slice (off : ℕ) (hoff : off + W ≤ slotWidth W) :
      ((bits.drop off).take W).length = W := by
    rw [List.length_take, List.length_drop, hlen]
    omega
  have hgetD (off i : ℕ) (hi : i < W) (hoff : off + W ≤ slotWidth W) :
      ((bits.drop off).take W).getD i false = bits.getD (off + i) false := by
    have hlt1 : i < ((bits.drop off).take W).length := (hlen_slice off hoff).symm ▸ hi
    have hlt2 : off + i < bits.length := hlen.symm ▸ by omega
    rw [List.getD_eq_getElem _ _ hlt1, List.getElem_take, List.getElem_drop,
      List.getD_eq_getElem _ _ hlt2]
  have htgt_len : ((bits.drop 2).take W).length = W := hlen_slice 2 hle0
  have hc1_len : ((bits.drop (2 + W)).take W).length = W := hlen_slice (2 + W) hle1
  have hc2_len : ((bits.drop (2 + 2 * W)).take W).length = W := hlen_slice (2 + 2 * W) hle2
  by_cases hact : bits.getD 0 false = true
  · simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
    by_cases hisH : bits.getD 1 false = true
    · simp only [hisH, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨t, htW, ht_spec⟩ := exists_unique_of_count_eq_one htgt_len hbody.1.1
      refine .hadamard t htW hact hisH
        (fun i hi => (hgetD 2 i hi hle0).symm.trans (ht_spec i hi)) ?_
      simp only [decodeSlot, hact, hisH, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        find?_range_eq_some htW ht_spec, Option.getD_some]
    · have hisHf : bits.getD 1 false = false := Bool.eq_false_iff.mpr hisH
      simp only [hisHf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_range] at hbody
      obtain ⟨⟨⟨ht1, hc11⟩, hc21⟩, hdisj⟩ := hbody
      obtain ⟨t, htW, ht_spec⟩ := exists_unique_of_count_eq_one htgt_len ht1
      set L1 := (List.range W).filter fun i => ((bits.drop (2 + W)).take W).getD i false
      set L2 := (List.range W).filter fun i => ((bits.drop (2 + 2 * W)).take W).getD i false
      have ht_true : ((bits.drop 2).take W).getD t false = true := by
        rw [ht_spec t htW]
        simp
      have hc1t : bits.getD (2 + W + t) false = false := by
        rw [← hgetD (2 + W) t htW hle1]
        have h1 := (hdisj t htW).1.1
        rw [ht_true, Bool.true_and, Bool.not_eq_true'] at h1
        exact h1
      have hc2t : bits.getD (2 + 2 * W + t) false = false := by
        rw [← hgetD (2 + 2 * W) t htW hle2]
        have h2 := (hdisj t htW).1.2
        rw [ht_true, Bool.true_and, Bool.not_eq_true'] at h2
        exact h2
      have hcs_mem : ∀ c, c ∈ L1 ++ L2 ↔ c < W ∧
          (bits.getD (2 + W + c) false = true ∨ bits.getD (2 + 2 * W + c) false = true) := by
        intro c
        simp only [L1, L2, List.mem_append, List.mem_filter, List.mem_range]
        constructor
        · rintro (⟨hcW, h⟩ | ⟨hcW, h⟩)
          · exact ⟨hcW, Or.inl ((hgetD (2 + W) c hcW hle1).symm.trans h)⟩
          · exact ⟨hcW, Or.inr ((hgetD (2 + 2 * W) c hcW hle2).symm.trans h)⟩
        · rintro ⟨hcW, h | h⟩
          · exact Or.inl ⟨hcW, (hgetD (2 + W) c hcW hle1).trans h⟩
          · exact Or.inr ⟨hcW, (hgetD (2 + 2 * W) c hcW hle2).trans h⟩
      have hwf : GateCode.WellFormed W (false, t, L1 ++ L2) := by
        have hL1_le : L1.length ≤ 1 := (length_filter_range_eq_count hc1_len).symm ▸ hc11
        have hL2_le : L2.length ≤ 1 := (length_filter_range_eq_count hc2_len).symm ▸ hc21
        have hlen_cs : (L1 ++ L2).length ≤ 2 := List.length_append.symm ▸ by omega
        refine ⟨hlen_cs, ?_, ?_⟩
        · rw [List.nodup_cons, List.nodup_append]
          refine ⟨fun ht_mem => ?_, List.nodup_range.filter _, List.nodup_range.filter _,
            fun a ha b hb hab => ?_⟩
          · obtain ⟨-, h1 | h2⟩ := (hcs_mem t).mp ht_mem
            · exact Bool.false_ne_true (hc1t.symm.trans h1)
            · exact Bool.false_ne_true (hc2t.symm.trans h2)
          · subst hab
            rw [List.mem_filter, List.mem_range] at ha hb
            have hd := (hdisj a ha.1).2
            rw [ha.2, hb.2] at hd
            exact Bool.false_ne_true hd
        · intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · exact htW
          · exact ((hcs_mem i).mp hi).1
      refine .classical t htW (L1 ++ L2) hact hisHf
        (fun i hi => (hgetD 2 i hi hle0).symm.trans (ht_spec i hi))
        (fun i hi j hj h1 h2 => unique_of_count_le_one hc1_len hc11 i hi j hj
          ((hgetD (2 + W) i hi hle1).trans h1) ((hgetD (2 + W) j hj hle1).trans h2))
        (fun i hi j hj h1 h2 => unique_of_count_le_one hc2_len hc21 i hi j hj
          ((hgetD (2 + 2 * W) i hi hle2).trans h1) ((hgetD (2 + 2 * W) j hj hle2).trans h2))
        hc1t hc2t hcs_mem hwf ?_
      simp only [decodeSlot, hact, hisHf, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        find?_range_eq_some htW ht_spec, Option.getD_some, L1, L2]
  · have hactf : bits.getD 0 false = false := Bool.eq_false_iff.mpr hact
    simp only [hactf, Bool.not_false, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hbody
    exact .inactive hactf hbody.1.1.1 (by simp only [decodeSlot, hactf, Bool.not_false, ↓reduceIte])

/-- Every gate decoded from a valid slot is well formed on `W` qubits. -/
private theorem wellFormed_of_validSlot {W : ℕ} {bits : List Bool} (hv : validSlot W bits = true)
    {g : GateCode} (hg : decodeSlot W bits = some g) : g.WellFormed W := by
  rcases validSlot_view hv with ⟨-, -, hdec⟩ | ⟨t, htW, -, -, -, hdec⟩ |
      ⟨t, -, cs, -, -, -, -, -, -, -, -, hwf, hdec⟩
  · rw [hdec] at hg
    cases hg
  · rw [hdec, Option.some.injEq] at hg
    subst hg
    exact ⟨htW, rfl⟩
  · rw [hdec, Option.some.injEq] at hg
    subst hg
    exact hwf

/-- Every gate in `decodeCircuit W S bits` is well formed when `validCircuit W S bits = true`. -/
theorem wellFormed_decodeCircuit {W S : ℕ} {bits : List Bool} (hv : validCircuit W S bits = true) :
    ∀ g ∈ decodeCircuit W S bits, g.WellFormed W := by
  simp only [validCircuit, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hv
  intro g hg
  obtain ⟨j, hj, hdec⟩ := List.mem_filterMap.mp hg
  exact wellFormed_of_validSlot (hv.2 j (List.mem_range.mp hj)) hdec

/-! ### 2. Exact universal quantum gate codes -/

/-- Classical controlled-SWAP layer exchanging `regOff + i` with `hAnc` when `isActive && isH &&
tgt[i]` holds, using scratch qubits `sc0` and `sc0 + 1`. -/
private def swapLayerCodes (slotOff regOff hAnc sc0 W : ℕ) : List GateCode :=
  [(false, sc0, [slotOff, slotOff + 1])] ++
    ((List.range W).flatMap fun i =>
      [(false, sc0 + 1, [sc0, slotOff + 2 + i])] ++
        fredkinCodes (sc0 + 1) (regOff + i) hAnc ++
        [(false, sc0 + 1, [sc0, slotOff + 2 + i])]) ++
    [(false, sc0, [slotOff, slotOff + 1])]

/-- Reversible control-mask checker: sets `dst` to `1` iff every `i < W` with `ctrl[i] = true` has
`reg[i] = true` (assuming at most one `i < W` has `ctrl[i] = true` and `dst` starts at `0`). -/
private def ctrlCheckCodes (ctrlOff regOff dst W : ℕ) : List GateCode :=
  (false, dst, []) ::
    ((List.range W).flatMap fun i =>
      [(false, dst, [ctrlOff + i, regOff + i]), (false, dst, [ctrlOff + i])])

/-- Scratch-computation prefix of the classical gate executor (sets `sc0..sc4`). -/
private def classicalComputeCodes (slotOff regOff sc0 W : ℕ) : List GateCode :=
  [(false, sc0, [slotOff]), (false, sc0, [slotOff, slotOff + 1])] ++
    ctrlCheckCodes (slotOff + 2 + W) regOff (sc0 + 1) W ++
    ctrlCheckCodes (slotOff + 2 + 2 * W) regOff (sc0 + 2) W ++
    [(false, sc0 + 3, [sc0, sc0 + 1]), (false, sc0 + 4, [sc0 + 3, sc0 + 2])]

/-- Classical gate executor for one slot: computes `isActive && !isH && c1OK && c2OK` into
`sc0 + 4`, applies `Toffoli(sc0 + 4, tgt[i] → regOff + i)` for `i < W`, and uncomputes scratch. -/
private def classicalApplyCodes (slotOff regOff sc0 W : ℕ) : List GateCode :=
  let comp := classicalComputeCodes slotOff regOff sc0 W
  comp ++ ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])) ++
    comp.reverse

/-- Universal quantum circuit for a single gate slot. -/
private def slotCodes (slotOff regOff hAnc sc0 W : ℕ) : List GateCode :=
  swapLayerCodes slotOff regOff hAnc sc0 W ++
    [(true, hAnc, [])] ++
    swapLayerCodes slotOff regOff hAnc sc0 W ++
    classicalApplyCodes slotOff regOff sc0 W

/-- **Exact universal quantum circuit** executing an `S`-slot circuit on `W` qubits from classical
description bits at `witOff .. witOff + S * slotWidth W - 1` onto data register
`regOff .. regOff + W - 1`, using dedicated Hadamard ancillas `hAncOff .. hAncOff + S - 1` and
`5` reusable scratch ancillas `sc0 .. sc0 + 4`. -/
def codes (witOff regOff hAncOff sc0 W S : ℕ) : List GateCode :=
  (List.range S).flatMap fun j =>
    slotCodes (witOff + j * slotWidth W) regOff (hAncOff + j) sc0 W

/-! #### Layout structures, non-vacuity witnesses, and well-formedness -/

/-- Disjoint non-overlapping wire layout for one slot on a register of `N` qubits. -/
private structure SlotLayout (N slotOff regOff hAnc sc0 W : ℕ) : Prop where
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

/-- Canonical contiguous wire layout for a single universal circuit on `W` data qubits and `S`
gate slots, placing witness, data register, Hadamard ancillas, and `5` scratch qubits in adjacent
disjoint intervals. -/
theorem Layout.canonical (W S : ℕ) :
    Layout (S * slotWidth W + W + S + 5) 0 (S * slotWidth W) (S * slotWidth W + W)
      (S * slotWidth W + W + S) W S where
  wit_end := by omega
  reg_end := by omega
  hAnc_end := by omega
  sc_end := by omega
  wit_disj_reg _ _ _ _ := by omega
  wit_disj_hAnc _ _ _ _ := by omega
  wit_disj_sc _ _ _ _ := by omega
  reg_disj_hAnc _ _ _ _ := by omega
  reg_disj_sc _ _ _ _ := by omega
  hAnc_disj_sc _ _ _ _ := by omega

/-- Disjoint non-overlapping wire layout for `Q` parallel universal circuits sharing a read-only
witness block `witOff` on `N` qubits. -/
structure ParallelLayout (N witOff W S Q : ℕ) (regOff hAncOff sc0 : Fin Q → ℕ) : Prop where
  layout : ∀ q : Fin Q, Layout N witOff (regOff q) (hAncOff q) (sc0 q) W S
  reg_disj_reg : ∀ q₁ q₂ : Fin Q, q₁ ≠ q₂ → ∀ i₁ < W, ∀ i₂ < W, regOff q₁ + i₁ ≠ regOff q₂ + i₂
  reg_disj_hAnc_ne : ∀ q₁ q₂ : Fin Q, q₁ ≠ q₂ → ∀ i < W, ∀ j < S,
    regOff q₁ + i ≠ hAncOff q₂ + j
  reg_disj_sc_ne : ∀ q₁ q₂ : Fin Q, q₁ ≠ q₂ → ∀ i < W, ∀ k < 5, regOff q₁ + i ≠ sc0 q₂ + k
  hAnc_disj_hAnc : ∀ q₁ q₂ : Fin Q, q₁ ≠ q₂ → ∀ j₁ < S, ∀ j₂ < S,
    hAncOff q₁ + j₁ ≠ hAncOff q₂ + j₂
  hAnc_disj_sc_ne : ∀ q₁ q₂ : Fin Q, q₁ ≠ q₂ → ∀ j < S, ∀ k < 5, hAncOff q₁ + j ≠ sc0 q₂ + k

private theorem ParallelLayout.reg_disj_hAnc {N witOff W S Q : ℕ} {regOff hAncOff sc0 : Fin Q → ℕ}
    (L : ParallelLayout N witOff W S Q regOff hAncOff sc0) (q₁ q₂ : Fin Q)
    {i j : ℕ} (hi : i < W) (hj : j < S) : regOff q₁ + i ≠ hAncOff q₂ + j := by
  by_cases hq : q₁ = q₂
  · subst hq
    exact (L.layout q₁).reg_disj_hAnc i hi j hj
  · exact L.reg_disj_hAnc_ne q₁ q₂ hq i hi j hj

private theorem ParallelLayout.reg_disj_sc {N witOff W S Q : ℕ} {regOff hAncOff sc0 : Fin Q → ℕ}
    (L : ParallelLayout N witOff W S Q regOff hAncOff sc0) (q₁ q₂ : Fin Q)
    {i k : ℕ} (hi : i < W) (hk : k < 5) : regOff q₁ + i ≠ sc0 q₂ + k := by
  by_cases hq : q₁ = q₂
  · subst hq
    exact (L.layout q₁).reg_disj_sc i hi k hk
  · exact L.reg_disj_sc_ne q₁ q₂ hq i hi k hk

private theorem ParallelLayout.hAnc_disj_sc {N witOff W S Q : ℕ} {regOff hAncOff sc0 : Fin Q → ℕ}
    (L : ParallelLayout N witOff W S Q regOff hAncOff sc0) (q₁ q₂ : Fin Q)
    {j k : ℕ} (hj : j < S) (hk : k < 5) : hAncOff q₁ + j ≠ sc0 q₂ + k := by
  by_cases hq : q₁ = q₂
  · subst hq
    exact (L.layout q₁).hAnc_disj_sc j hj k hk
  · exact L.hAnc_disj_sc_ne q₁ q₂ hq j hj k hk

/-- Canonical contiguous wire layout for `Q` parallel universal circuits sharing a witness block at
offset `0`, allocating a stride of `W + S + 5` qubits to each copy `q : Fin Q`. -/
theorem ParallelLayout.canonical (W S Q : ℕ) :
    ParallelLayout (S * slotWidth W + Q * (W + S + 5)) 0 W S Q
      (fun q => S * slotWidth W + q.val * (W + S + 5))
      (fun q => S * slotWidth W + q.val * (W + S + 5) + W)
      (fun q => S * slotWidth W + q.val * (W + S + 5) + W + S) := by
  have hsep : ∀ ⦃q₁ q₂ : Fin Q⦄, q₁ ≠ q₂ → ∀ a₁ < W + S + 5, ∀ a₂ < W + S + 5,
      q₁.val * (W + S + 5) + a₁ ≠ q₂.val * (W + S + 5) + a₂ := by
    intro q₁ q₂ hne a₁ ha₁ a₂ ha₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have hm : (q₁.val + 1) * (W + S + 5) ≤ q₂.val * (W + S + 5) :=
        Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, one_mul] at hm
      omega
    · have hm : (q₂.val + 1) * (W + S + 5) ≤ q₁.val * (W + S + 5) :=
        Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, one_mul] at hm
      omega
  refine ⟨fun q => ?_,
    fun q₁ q₂ hne i₁ hi₁ i₂ hi₂ h => hsep hne i₁ (by omega) i₂ (by omega) (by omega),
    fun q₁ q₂ hne i hi j hj h => hsep hne i (by omega) (W + j) (by omega) (by omega),
    fun q₁ q₂ hne i hi k hk h => hsep hne i (by omega) (W + S + k) (by omega) (by omega),
    fun q₁ q₂ hne j₁ hj₁ j₂ hj₂ h =>
      hsep hne (W + j₁) (by omega) (W + j₂) (by omega) (by omega),
    fun q₁ q₂ hne j hj k hk h =>
      hsep hne (W + j) (by omega) (W + S + k) (by omega) (by omega)⟩
  have hq : (q.val + 1) * (W + S + 5) ≤ Q * (W + S + 5) := Nat.mul_le_mul_right _ q.isLt
  rw [Nat.add_mul, one_mul] at hq
  exact
    { wit_end := by omega
      reg_end := by omega
      hAnc_end := by omega
      sc_end := by omega
      wit_disj_reg := fun _ _ _ _ => by omega
      wit_disj_hAnc := fun _ _ _ _ => by omega
      wit_disj_sc := fun _ _ _ _ => by omega
      reg_disj_hAnc := fun _ _ _ _ => by omega
      reg_disj_sc := fun _ _ _ _ => by omega
      hAnc_disj_sc := fun _ _ _ _ => by omega }

private theorem Layout.slot {N witOff regOff hAncOff sc0 W S : ℕ}
    (L : Layout N witOff regOff hAncOff sc0 W S) {j : ℕ} (hj : j < S) :
    SlotLayout N (witOff + j * slotWidth W) regOff (hAncOff + j) sc0 W := by
  have hbound : (j + 1) * slotWidth W ≤ S * slotWidth W := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, one_mul] at hbound
  exact
    { slot_end := by have := L.wit_end; omega
      reg_end := L.reg_end
      hAnc_lt := by have := L.hAnc_end; omega
      sc_end := L.sc_end
      slot_disj_reg := fun i hi r hr => by
        simpa only [Nat.add_assoc] using L.wit_disj_reg (j * slotWidth W + i) (by omega) r hr
      slot_disj_hAnc := fun i hi => by
        simpa only [Nat.add_assoc] using L.wit_disj_hAnc (j * slotWidth W + i) (by omega) j hj
      slot_disj_sc := fun i hi k hk => by
        simpa only [Nat.add_assoc] using L.wit_disj_sc (j * slotWidth W + i) (by omega) k hk
      reg_disj_hAnc := fun r hr => L.reg_disj_hAnc r hr j hj
      reg_disj_sc := L.reg_disj_sc
      hAnc_disj_sc := fun k hk => L.hAnc_disj_sc j hj k hk }

private theorem SlotLayout.slot_lt {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W) {i : ℕ} (hi : i < slotWidth W) :
    slotOff + i < N :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi slotOff) L.slot_end

private theorem SlotLayout.reg_lt {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W) {i : ℕ} (hi : i < W) : regOff + i < N :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi regOff) L.reg_end

private theorem SlotLayout.sc_lt {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W) {k : ℕ} (hk : k < 5) : sc0 + k < N :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk sc0) L.sc_end

private theorem Layout.reg_lt {N witOff regOff hAncOff sc0 W S : ℕ}
    (L : Layout N witOff regOff hAncOff sc0 W S) {i : ℕ} (hi : i < W) : regOff + i < N :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi regOff) L.reg_end

private theorem Layout.sc_lt {N witOff regOff hAncOff sc0 W S : ℕ}
    (L : Layout N witOff regOff hAncOff sc0 W S) {k : ℕ} (hk : k < 5) : sc0 + k < N :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk sc0) L.sc_end

private theorem isClassical_swapLayerCodes {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W) :
    IsClassical N (swapLayerCodes slotOff regOff hAnc sc0 W) := by
  have hsw0 : 0 < slotWidth W := by
    unfold slotWidth
    omega
  have hsw1 : 1 < slotWidth W := by
    unfold slotWidth
    omega
  have hsc0 : sc0 < N := L.sc_lt (k := 0) (by omega)
  have hsc1 : sc0 + 1 < N := L.sc_lt (by omega)
  have hs0 : slotOff < N := L.slot_lt hsw0
  have hs1 : slotOff + 1 < N := L.slot_lt hsw1
  have hsc0_s0 : sc0 ≠ slotOff := fun h => L.slot_disj_sc 0 hsw0 0 (by omega) (by omega)
  have hsc0_s1 : sc0 ≠ slotOff + 1 := fun h => L.slot_disj_sc 1 hsw1 0 (by omega) (by omega)
  have htop : IsClassical N [(false, sc0, [slotOff, slotOff + 1])] := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact ⟨rfl, by simp [WellFormed, hsc0, hs0, hs1, hsc0_s0, hsc0_s1]⟩
  refine IsClassical.append.mpr
    ⟨IsClassical.append.mpr ⟨htop, IsClassical.flatMap fun i hi => ?_⟩, htop⟩
  have hiW : i < W := List.mem_range.mp hi
  have hswi : 2 + i < slotWidth W := by simpa using slotWidth_block_lt (m := 0) (by omega) hiW
  have hti : slotOff + 2 + i < N := Nat.add_assoc slotOff 2 i ▸ L.slot_lt hswi
  have hri : regOff + i < N := L.reg_lt hiW
  have h1 : sc0 + 1 ≠ slotOff + 2 + i := fun h =>
    L.slot_disj_sc (2 + i) hswi 1 (by omega) (by omega)
  have h2 : sc0 ≠ slotOff + 2 + i := fun h =>
    L.slot_disj_sc (2 + i) hswi 0 (by omega) (by omega)
  have h3 : sc0 + 1 ≠ regOff + i := fun h => L.reg_disj_sc i hiW 1 (by omega) h.symm
  have h4 : sc0 + 1 ≠ hAnc := fun h => L.hAnc_disj_sc 1 (by omega) h.symm
  have h5 : regOff + i ≠ hAnc := L.reg_disj_hAnc i hiW
  have htof : IsClassical N [(false, sc0 + 1, [sc0, slotOff + 2 + i])] := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact ⟨rfl, by simp [WellFormed, hsc1, hsc0, hti, h1, h2]⟩
  exact IsClassical.append.mpr ⟨IsClassical.append.mpr
    ⟨htof, isClassical_fredkinCodes hsc1 hri L.hAnc_lt h3 h4 h5⟩, htof⟩

private theorem isClassical_ctrlCheckCodes {N ctrlOff regOff dst W : ℕ}
    (hc_end : ctrlOff + W ≤ N) (hr_end : regOff + W ≤ N) (hd : dst < N)
    (hcr : ∀ i < W, ctrlOff + i ≠ regOff + i) (hcd : ∀ i < W, ctrlOff + i ≠ dst)
    (hrd : ∀ i < W, regOff + i ≠ dst) :
    IsClassical N (ctrlCheckCodes ctrlOff regOff dst W) := by
  refine IsClassical.cons.mpr ⟨⟨rfl, by simp [WellFormed, hd]⟩, IsClassical.flatMap fun i hi => ?_⟩
  have hiW : i < W := List.mem_range.mp hi
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact ⟨rfl, ⟨by simp, by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        not_false_eq_true, and_true]
      exact ⟨⟨(hcd i hiW).symm, (hrd i hiW).symm⟩, hcr i hiW⟩, by simp [hd]; omega⟩⟩
  · exact ⟨rfl, ⟨by simp, by simp [(hcd i hiW).symm], by simp [hd]; omega⟩⟩

private theorem isClassical_classicalComputeCodes {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W) :
    IsClassical N (classicalComputeCodes slotOff regOff sc0 W) := by
  have hsw0 : 0 < slotWidth W := by
    unfold slotWidth
    omega
  have hsw1 : 1 < slotWidth W := by
    unfold slotWidth
    omega
  have hsc0 : sc0 < N := L.sc_lt (k := 0) (by omega)
  have hs0 : slotOff < N := L.slot_lt hsw0
  have hs1 : slotOff + 1 < N := L.slot_lt hsw1
  have hsc0_s0 : sc0 ≠ slotOff := fun h => L.slot_disj_sc 0 hsw0 0 (by omega) (by omega)
  have hsc0_s1 : sc0 ≠ slotOff + 1 := fun h => L.slot_disj_sc 1 hsw1 0 (by omega) (by omega)
  have h1 : IsClassical N [(false, sc0, [slotOff]), (false, sc0, [slotOff, slotOff + 1])] := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨rfl, ⟨by simp, by simp [hsc0_s0], by simp [hsc0, hs0]⟩⟩
    · exact ⟨rfl, ⟨by simp, by simp [hsc0_s0, hsc0_s1], by simp [hsc0, hs0, hs1]⟩⟩
  have hchk (m : ℕ) (hm2 : m ≤ 2) :
      IsClassical N (ctrlCheckCodes (slotOff + 2 + m * W) regOff (sc0 + m) W) :=
    isClassical_ctrlCheckCodes
      (Nat.le_trans (by have := slotWidth_block_le (W := W) hm2; omega) L.slot_end)
      L.reg_end (L.sc_lt (by omega))
      (fun i hi => by
        simpa only [Nat.add_assoc] using L.slot_disj_reg _ (slotWidth_block_lt hm2 hi) i hi)
      (fun i hi => by
        simpa only [Nat.add_assoc] using L.slot_disj_sc _ (slotWidth_block_lt hm2 hi) m (by omega))
      (fun i hi => L.reg_disj_sc i hi m (by omega))
  have h4 : IsClassical N [(false, sc0 + 3, [sc0, sc0 + 1]),
      (false, sc0 + 4, [sc0 + 3, sc0 + 2])] := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨rfl, ⟨by simp, by simp,
        by simp [L.sc_lt (k := 3) (by omega), hsc0, L.sc_lt (k := 1) (by omega)]⟩⟩
    · exact ⟨rfl, ⟨by simp, by simp,
        by simp [L.sc_lt (k := 4) (by omega), L.sc_lt (k := 3) (by omega),
          L.sc_lt (k := 2) (by omega)]⟩⟩
  exact IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨IsClassical.append.mpr
    ⟨h1, by simpa [one_mul] using hchk 1 (by omega)⟩,
    hchk 2 le_rfl⟩, h4⟩

private theorem isClassical_applyBody {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W) :
    IsClassical N ((List.range W).map fun i =>
      (false, regOff + i, [sc0 + 4, slotOff + 2 + i])) := by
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
  exact ⟨rfl, ⟨by simp, by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    exact ⟨⟨h1, h2⟩, h3⟩, by simp [hri, hsc4, hti]⟩⟩

private theorem isClassical_classicalApplyCodes {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W) :
    IsClassical N (classicalApplyCodes slotOff regOff sc0 W) := by
  have hcomp := isClassical_classicalComputeCodes L
  have hrev : IsClassical N (classicalComputeCodes slotOff regOff sc0 W).reverse := fun g hg =>
    hcomp g (List.mem_reverse.mp hg)
  exact IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨hcomp, isClassical_applyBody L⟩, hrev⟩

private theorem wellFormed_slotCodes {N slotOff regOff hAnc sc0 W : ℕ}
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

private theorem computableInPolyTime_validSlot {γ : Type} {enc : γ ↪ List Bool}
    {W : γ → ℕ} {bits : γ → List Bool}
    (hW : ComputableInPolyTime W enc encUnary)
    (hbits : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun x => validSlot (W x) (bits x)) enc encBool := by
  polytime [validSlot, slotWidth]

theorem computableInPolyTime_validCircuit {γ : Type} {enc : γ ↪ List Bool}
    {W S : γ → ℕ} {bits : γ → List Bool}
    (hW : ComputableInPolyTime W enc encUnary)
    (hS : ComputableInPolyTime S enc encUnary)
    (hbits : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun x => validCircuit (W x) (S x) (bits x)) enc encBool := by
  have hslot : ComputableInPolyTime
      (fun p : γ × ℕ => validSlot (W p.1) (BitString.listRow (slotWidth (W p.1)) p.2 (bits p.1)))
      (encProd enc encUnary) encBool :=
    computableInPolyTime_validSlot (by polytime) (by polytime [slotWidth])
  polytime [validCircuit, slotWidth]

private theorem computableInPolyTime_swapLayerCodes {γ : Type} {enc : γ ↪ List Bool}
    {slotOff regOff hAnc sc0 W : γ → ℕ}
    (hs : ComputableInPolyTime slotOff enc encUnary)
    (hr : ComputableInPolyTime regOff enc encUnary)
    (hh : ComputableInPolyTime hAnc enc encUnary)
    (hsc : ComputableInPolyTime sc0 enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary) :
    ComputableInPolyTime (fun x => swapLayerCodes (slotOff x) (regOff x) (hAnc x) (sc0 x) (W x))
      enc (encList encGateCode) := by
  polytime [swapLayerCodes, fredkinCodes]

private theorem computableInPolyTime_ctrlCheckCodes {γ : Type} {enc : γ ↪ List Bool}
    {ctrlOff regOff dst W : γ → ℕ}
    (hc : ComputableInPolyTime ctrlOff enc encUnary)
    (hr : ComputableInPolyTime regOff enc encUnary)
    (hd : ComputableInPolyTime dst enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary) :
    ComputableInPolyTime (fun x => ctrlCheckCodes (ctrlOff x) (regOff x) (dst x) (W x))
      enc (encList encGateCode) := by
  polytime [ctrlCheckCodes]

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
    (W := W) (by polytime) hr (by polytime) hW
  have hc2 := computableInPolyTime_ctrlCheckCodes
    (ctrlOff := fun x => slotOff x + 2 + 2 * W x) (regOff := regOff) (dst := fun x => sc0 x + 2)
    (W := W) (by polytime) hr (by polytime) hW
  have hcomp : ComputableInPolyTime
      (fun x => classicalComputeCodes (slotOff x) (regOff x) (sc0 x) (W x))
      enc (encList encGateCode) := by
    polytime [classicalComputeCodes]
  polytime [classicalApplyCodes]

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
  have hsw := computableInPolyTime_swapLayerCodes (enc := encProd enc encUnary)
    (slotOff := fun p : γ × ℕ => witOff p.1 + p.2 * slotWidth (W p.1))
    (regOff := fun p => regOff p.1) (hAnc := fun p => hAncOff p.1 + p.2)
    (sc0 := fun p => sc0 p.1) (W := fun p => W p.1)
    (by polytime [slotWidth]) (by polytime) (by polytime) (by polytime) (by polytime)
  have hcl := computableInPolyTime_classicalApplyCodes (enc := encProd enc encUnary)
    (slotOff := fun p : γ × ℕ => witOff p.1 + p.2 * slotWidth (W p.1))
    (regOff := fun p => regOff p.1) (sc0 := fun p => sc0 p.1) (W := fun p => W p.1)
    (by polytime [slotWidth]) (by polytime) (by polytime) (by polytime)
  have hslot : ComputableInPolyTime
      (fun p : γ × ℕ => slotCodes (witOff p.1 + p.2 * slotWidth (W p.1)) (regOff p.1)
        (hAncOff p.1 + p.2) (sc0 p.1) (W p.1))
      (encProd enc encUnary) (encList encGateCode) := by
    polytime [slotCodes]
  polytime [codes]

/-! ### 4. Exact operational semantics of `Universal.codes` -/

/-- `ctrlCheckCodes` never modifies any bit other than `dst`. -/
private theorem readBit_classicalRun_ctrlCheck_ne {N ctrlOff regOff dst W : ℕ}
    (X : Fin N → Bool) {q : ℕ} (hq : q ≠ dst) :
    readBit (classicalRun (ctrlCheckCodes ctrlOff regOff dst W) X) q = readBit X q := by
  refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
  simp only [ctrlCheckCodes, List.mem_cons, List.mem_flatMap, List.mem_range] at hg
  rcases hg with rfl | ⟨_, _, hg⟩
  · exact hq.symm
  · simp only [List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact hq.symm

/-- Action of `ctrlCheckCodes` on `dst` when at most one `i < W` has
`readBit X (ctrlOff + i) = true` and `readBit X dst = false`. -/
private theorem readBit_classicalRun_ctrlCheck {N ctrlOff regOff dst W : ℕ}
    (hc_end : ctrlOff + W ≤ N) (hr_end : regOff + W ≤ N) (hd : dst < N)
    (hcr : ∀ i < W, ctrlOff + i ≠ regOff + i)
    (hcd : ∀ i < W, ctrlOff + i ≠ dst) (hrd : ∀ i < W, regOff + i ≠ dst)
    (X : Fin N → Bool) (hXdst : readBit X dst = false)
    (huniq : ∀ i < W, ∀ j < W, readBit X (ctrlOff + i) = true →
      readBit X (ctrlOff + j) = true → i = j) :
    readBit (classicalRun (ctrlCheckCodes ctrlOff regOff dst W) X) dst =
      decide (∀ i < W, readBit X (ctrlOff + i) = true → readBit X (regOff + i) = true) := by
  have hcl := isClassical_ctrlCheckCodes hc_end hr_end hd hcr hcd hrd
  have hread : ∀ g ∈ ctrlCheckCodes ctrlOff regOff dst W,
      ∀ g' ∈ ctrlCheckCodes ctrlOff regOff dst W, target g ∉ controls g' := by
    intro g hg g' hg' hmem
    have htg : target g = dst := by
      simp only [ctrlCheckCodes, List.mem_cons, List.mem_flatMap, List.mem_range] at hg
      rcases hg with rfl | ⟨_, _, hg⟩
      · rfl
      · simp only [List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> rfl
    rw [htg] at hmem
    simp only [ctrlCheckCodes, List.mem_cons, List.mem_flatMap, List.mem_range] at hg'
    rcases hg' with rfl | ⟨i, hi, hg'⟩
    · simp at hmem
    · simp only [List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl
      · simp only [controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h
        · exact hcd i hi h.symm
        · exact hrd i hi h.symm
      · simp only [controls_mk, List.mem_singleton] at hmem
        exact hcd i hi hmem.symm
  rw [readBit_classicalRun_of_forall_notMem hcl hread X dst]
  simp only [ctrlCheckCodes, List.foldl_cons, List.foldl_nil, target_mk, controls_mk, decide_true,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, hXdst, Bool.false_xor,
    List.foldl_flatMap]
  have hpair (b : Bool) (i : ℕ) :
      ((b ^^ (readBit X (ctrlOff + i) && readBit X (regOff + i))) ^^ readBit X (ctrlOff + i)) =
      (b ^^ (readBit X (ctrlOff + i) && !readBit X (regOff + i))) := by
    cases b <;> cases readBit X (ctrlOff + i) <;> cases readBit X (regOff + i) <;> rfl
  rw [List.foldl_ext _ _ _ fun b i _ => hpair b i]
  by_cases hex : ∃ i₀ < W, readBit X (ctrlOff + i₀) = true
  · obtain ⟨i₀, hi₀, hc₀⟩ := hex
    rw [foldl_xor_range W i₀ _ true (fun i hi hne => by
      have hf : readBit X (ctrlOff + i) = false :=
        Bool.eq_false_iff.mpr fun h => hne (huniq i hi i₀ hi₀ h hc₀)
      simp [hf])]
    simp only [hi₀, decide_true, hc₀, Bool.true_and, Bool.true_xor, Bool.not_not]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact ⟨fun hr i hi hc => (huniq i hi i₀ hi₀ hc hc₀) ▸ hr, fun hall => hall i₀ hi₀ hc₀⟩
  · push Not at hex
    rw [foldl_xor_range W W _ true (fun i hi _ => by
      simp [Bool.eq_false_iff.mpr (hex i hi)])]
    simp only [lt_irrefl, decide_false, Bool.false_and, Bool.xor_false]
    exact (decide_eq_true fun i hi hc => absurd hc (hex i hi)).symm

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

private theorem readBit_update {N a : ℕ} (ha : a < N) (X : Fin N → Bool) (c : Bool) (q : ℕ) :
    readBit (Function.update X ⟨a, ha⟩ c) q = if q = a then c else readBit X q := by
  by_cases hqN : q < N
  · rw [readBit_of_lt _ hqN, Function.update_apply]
    by_cases hqa : q = a
    · subst hqa
      simp
    · simp [Fin.ext_iff, hqa, readBit_of_lt _ hqN]
  · rw [readBit_of_le _ (not_lt.mp hqN), ite_eq_right (by omega),
      readBit_of_le _ (not_lt.mp hqN)]

private theorem swapBits_update_right {N a b : ℕ} (ha : a < N) (hb : b < N) (hab : a ≠ b)
    (X : Fin N → Bool) (c : Bool) :
    swapBits a b (Function.update (swapBits a b X) ⟨b, hb⟩ c) =
      Function.update X ⟨a, ha⟩ c := by
  refine funext_readBit fun p => ?_
  rw [readBit_swapBits ha hb, readBit_update ha]
  by_cases hpa : p = a
  · subst hpa
    simp [readBit_update hb]
  · by_cases hpb : p = b
    · subst hpb
      simp [hpa, readBit_update hb, hab, readBit_swapBits ha hb]
    · simp [hpa, hpb, readBit_update hb, readBit_swapBits ha hb]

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
    · subst hq
      simp [hXsc1]
    · simp [hq]
  have hZ (q : ℕ) : readBit Z q =
      if readBit X sc0 && readBit X (slotOff + 2 + i) then
        if q = regOff + i then readBit X hAnc
        else if q = hAnc then readBit X (regOff + i)
        else readBit Y q
      else readBit Y q := by
    rw [readBit_classicalRun_fredkinCodes hri L.hAnc_lt h2 h3 Y q, hY (sc0 + 1), ite_eq_left rfl,
      hY (regOff + i), ite_eq_right h1.symm, hY hAnc, ite_eq_right h2.symm]
  have hZsc0 : readBit Z sc0 = readBit X sc0 := by
    rw [hZ sc0, ite_eq_right h6, ite_eq_right h7, hY sc0, ite_eq_right h4]
    split_ifs <;> rfl
  have hZti : readBit Z (slotOff + 2 + i) = readBit X (slotOff + 2 + i) := by
    rw [hZ (slotOff + 2 + i), ite_eq_right h8, ite_eq_right h9, hY (slotOff + 2 + i),
      ite_eq_right h5]
    split_ifs <;> rfl
  simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk, controls_mk,
    List.all_cons, List.all_nil, Bool.and_true, hsc1, and_true, hZsc0, hZti]
  cases hcond : readBit X sc0 && readBit X (slotOff + 2 + i)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hZ p, hcond, ite_eq_right Bool.false_ne_true, hY p]
    by_cases hp : p = sc0 + 1
    · subst hp
      simp [hcond, hXsc1]
    · simp [hp]
  · simp only [↓reduceIte]
    rw [readBit_swapBits hri L.hAnc_lt X p, hZ p, hcond, ite_eq_left rfl, hY p]
    by_cases hp : p = sc0 + 1
    · subst hp
      simp [h1, h2, hcond, hXsc1]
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
    · subst hq
      simpa using congrArg (· ^^ _) (hXsc 0 (by omega))
    · simp [hq]
  have hnoop (hfalse : (bits.getD 0 false && bits.getD 1 false) = false) :
      classicalRun [(false, sc0, [slotOff, slotOff + 1])]
        (classicalRun ((List.range W).flatMap fun i =>
          [(false, sc0 + 1, [sc0, slotOff + 2 + i])] ++
            fredkinCodes (sc0 + 1) (regOff + i) hAnc ++
            [(false, sc0 + 1, [sc0, slotOff + 2 + i])]) Y0) = X := by
    have hY0_eq : Y0 = X := funext_readBit fun q => by
      rw [hY0 q, hfalse]
      split_ifs with hq
      · exact (hq ▸ hXsc 0 (by omega)).symm
      · rfl
    have hloop :
        classicalRun ((List.range W).flatMap fun i =>
          [(false, sc0 + 1, [sc0, slotOff + 2 + i])] ++
            fredkinCodes (sc0 + 1) (regOff + i) hAnc ++
            [(false, sc0 + 1, [sc0, slotOff + 2 + i])]) X = X := by
      rw [classicalRun_flatMap]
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
    rw [hY0_eq, hloop]
    exact hY0_eq
  cases validSlot_view hv with
  | inactive h0 _ hdec =>
    rw [hdec]
    exact hnoop (by rw [h0]; rfl)
  | hadamard t htW h0 h1 htgt hdec =>
    rw [hdec, classicalRun_flatMap]
    have hY0_sc0 : readBit Y0 sc0 = true := by
      rw [hY0 sc0, ite_eq_left rfl, h0, h1]
      rfl
    have hY0_sc1 : readBit Y0 (sc0 + 1) = false := by
      rw [hY0 (sc0 + 1), ite_eq_right (by omega)]
      exact hXsc 1 (by omega)
    have hY0_slot (i : ℕ) (hi : i < W) : readBit Y0 (slotOff + 2 + i) = decide (i = t) := by
      have hswi : 2 + i < slotWidth W := by unfold slotWidth; omega
      have hne : slotOff + 2 + i ≠ sc0 := fun h =>
        L.slot_disj_sc (2 + i) hswi 0 (by omega) (by omega)
      rw [hY0, ite_eq_right hne, show slotOff + 2 + i = slotOff + (2 + i) by omega, hXslot _ hswi,
        htgt i hi]
    have hrt : regOff + t < N := by have := L.reg_end; omega
    have hfold : ∀ k ≤ W,
        (List.range k).foldl (fun Y i => classicalRun ([(false, sc0 + 1, [sc0, slotOff + 2 + i])] ++
          fredkinCodes (sc0 + 1) (regOff + i) hAnc ++
          [(false, sc0 + 1, [sc0, slotOff + 2 + i])]) Y) Y0 =
          if t < k then swapBits (regOff + t) hAnc Y0 else Y0 := by
      intro k
      induction k with
      | zero =>
        intro _
        simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
        by_cases htk : t < k
        · rw [ite_eq_left htk, ite_eq_left (by omega : t < k + 1)]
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
          · subst hkeq
            simp
          · simp [hkeq, show ¬ t < k + 1 by omega]
    rw [hfold W le_rfl, ite_eq_left htW]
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
      split_ifs
      · rw [hY0 hAnc, ite_eq_right hne_h_sc0.symm]
      · rw [hY0 (regOff + t), ite_eq_right hne_rt_sc0.symm]
      · rw [hY0 p, ite_eq_right hp]
  | classical _ _ _ _ h1 _ _ _ _ _ _ _ hdec =>
    rw [hdec]
    exact hnoop (by rw [h1, Bool.and_false])

/-- Exact specification of the scratch-computation prefix `classicalComputeCodes` on any state `Z`
matching `bits` on the slot wires with zero scratch. -/
private theorem classicalRun_classicalCompute {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W)
    {bits : List Bool} (Z : Fin N → Bool)
    (hZslot : ∀ i < slotWidth W, readBit Z (slotOff + i) = bits.getD i false)
    (hZsc : ∀ k < 5, readBit Z (sc0 + k) = false) :
    let Y := classicalRun (classicalComputeCodes slotOff regOff sc0 W) Z
    (∀ q, (∀ k < 5, q ≠ sc0 + k) → readBit Y q = readBit Z q) ∧
    (readBit Y sc0 = (bits.getD 0 false && !bits.getD 1 false)) ∧
    ((∀ i < W, ∀ j < W, bits.getD (2 + W + i) false = true →
        bits.getD (2 + W + j) false = true → i = j) →
      readBit Y (sc0 + 1) =
        decide (∀ i < W, bits.getD (2 + W + i) false = true → readBit Z (regOff + i) = true)) ∧
    ((∀ i < W, ∀ j < W, bits.getD (2 + 2 * W + i) false = true →
        bits.getD (2 + 2 * W + j) false = true → i = j) →
      readBit Y (sc0 + 2) =
        decide (∀ i < W, bits.getD (2 + 2 * W + i) false = true → readBit Z (regOff + i) = true)) ∧
    (readBit Y (sc0 + 3) = (readBit Y sc0 && readBit Y (sc0 + 1))) ∧
    (readBit Y (sc0 + 4) = (readBit Y (sc0 + 3) && readBit Y (sc0 + 2))) := by
  have hsw0 : 0 < slotWidth W := by
    unfold slotWidth
    omega
  have hsw1 : 1 < slotWidth W := by
    unfold slotWidth
    omega
  dsimp only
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
    have hsc0 : sc0 < N := L.sc_lt (k := 0) (by omega)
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
  have hZ2_off (q : ℕ) (hq : q ≠ sc0 + 1) : readBit Z2 q = readBit Z1 q :=
    readBit_classicalRun_ctrlCheck_ne Z1 hq
  have hZ3_off (q : ℕ) (hq : q ≠ sc0 + 2) : readBit Z3 q = readBit Z2 q :=
    readBit_classicalRun_ctrlCheck_ne Z2 hq
  have hZ4 (q : ℕ) : readBit Z4 q =
      if q = sc0 + 4 then (readBit Z3 sc0 && readBit Z3 (sc0 + 1)) && readBit Z3 (sc0 + 2)
      else if q = sc0 + 3 then readBit Z3 sc0 && readBit Z3 (sc0 + 1)
      else readBit Z3 q := by
    have hz33 : readBit Z3 (sc0 + 3) = false := by
      rw [hZ3_off _ (by omega), hZ2_off _ (by omega), hZ1, ite_eq_right (by omega)]
      exact hZsc 3 (by omega)
    have hz34 : readBit Z3 (sc0 + 4) = false := by
      rw [hZ3_off _ (by omega), hZ2_off _ (by omega), hZ1, ite_eq_right (by omega)]
      exact hZsc 4 (by omega)
    simp only [Z4, classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
      controls_mk, List.all_cons, List.all_nil, Bool.and_true, L.sc_lt (k := 3) (by omega),
      L.sc_lt (k := 4) (by omega), and_true]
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
  have hchk (m : ℕ) (hm2 : m ≤ 2) (S : Fin N → Bool)
      (hSc : ∀ i < W, readBit S (slotOff + 2 + m * W + i) = bits.getD (2 + m * W + i) false)
      (hSr : ∀ i < W, readBit S (regOff + i) = readBit Z (regOff + i))
      (hSd : readBit S (sc0 + m) = false)
      (huniq : ∀ i < W, ∀ j < W, bits.getD (2 + m * W + i) false = true →
        bits.getD (2 + m * W + j) false = true → i = j) :
      readBit (classicalRun (ctrlCheckCodes (slotOff + 2 + m * W) regOff (sc0 + m) W) S)
        (sc0 + m) =
        decide (∀ i < W, bits.getD (2 + m * W + i) false = true →
          readBit Z (regOff + i) = true) := by
    rw [readBit_classicalRun_ctrlCheck
      (Nat.le_trans (by have := slotWidth_block_le (W := W) hm2; omega) L.slot_end)
      L.reg_end (L.sc_lt (by omega))
      (fun i hi => by
        simpa only [Nat.add_assoc] using L.slot_disj_reg _ (slotWidth_block_lt hm2 hi) i hi)
      (fun i hi => by
        simpa only [Nat.add_assoc] using L.slot_disj_sc _ (slotWidth_block_lt hm2 hi) m (by omega))
      (fun i hi => L.reg_disj_sc i hi m (by omega))
      S hSd (fun i hi j hj h1 h2 => huniq i hi j hj (hSc i hi ▸ h1) (hSc j hj ▸ h2))]
    refine decide_eq_decide.mpr (forall₂_congr fun i hi => ?_)
    rw [hSc i hi, hSr i hi]
  refine ⟨fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hZ4 q, ite_eq_right (hq 4 (by omega)), ite_eq_right (hq 3 (by omega)),
      hZ3_off q (hq 2 (by omega)), hZ2_off q (hq 1 (by omega)), hZ1 q,
      ite_eq_right (by simpa using hq 0 (by omega))]
  · rw [hZ4 sc0, ite_eq_right (by omega), ite_eq_right (by omega),
      hZ3_off _ (by omega), hZ2_off _ (by omega), hZ1, ite_eq_left rfl]
  · intro huniq
    rw [hZ4 (sc0 + 1), ite_eq_right (by omega), ite_eq_right (by omega), hZ3_off _ (by omega)]
    have hZ1_sc1 : readBit Z1 (sc0 + 1) = false :=
      (hZ1 (sc0 + 1)).trans ((ite_eq_right (by omega)).trans (hZsc 1 (by omega)))
    have h1 := hchk 1 (by omega) Z1
      (fun i hi => by
        have hlt : 2 + W + i < slotWidth W := by
          simpa [one_mul] using slotWidth_block_lt (m := 1) (by omega) hi
        rw [one_mul, hZ1, ite_eq_right (fun h => L.slot_disj_sc _ hlt 0 (by omega) (by omega)),
          show slotOff + 2 + W + i = slotOff + (2 + W + i) by omega, hZslot _ hlt])
      (fun i hi => by
        rw [hZ1, ite_eq_right (fun h => L.reg_disj_sc i hi 0 (by omega) (by omega))])
      hZ1_sc1 (by simpa [one_mul] using huniq)
    simpa [one_mul] using h1
  · intro huniq
    rw [hZ4 (sc0 + 2), ite_eq_right (by omega), ite_eq_right (by omega)]
    have hZ2_sc2 : readBit Z2 (sc0 + 2) = false :=
      (hZ2_off _ (by omega)).trans
        ((hZ1 (sc0 + 2)).trans ((ite_eq_right (by omega)).trans (hZsc 2 (by omega))))
    exact hchk 2 le_rfl Z2
      (fun i hi => by
        have hlt : 2 + 2 * W + i < slotWidth W := slotWidth_block_lt (m := 2) le_rfl hi
        rw [hZ2_off _ (fun h => L.slot_disj_sc _ hlt 1 (by omega) (by omega)),
          hZ1, ite_eq_right (fun h => L.slot_disj_sc _ hlt 0 (by omega) (by omega)),
          show slotOff + 2 + 2 * W + i = slotOff + (2 + 2 * W + i) by omega, hZslot _ hlt])
      (fun i hi => by
        rw [hZ2_off _ (L.reg_disj_sc i hi 1 (by omega)),
          hZ1, ite_eq_right (fun h => L.reg_disj_sc i hi 0 (by omega) (by omega))])
      hZ2_sc2 huniq
  · rw [hZ4 (sc0 + 3), ite_eq_right (by omega), ite_eq_left rfl, hZ4 sc0, ite_eq_right (by omega),
      ite_eq_right (by omega), hZ4 (sc0 + 1), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [hZ4 (sc0 + 4), ite_eq_left rfl, hZ4 (sc0 + 3), ite_eq_right (by omega), ite_eq_left rfl,
      hZ4 (sc0 + 2), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Exact action of the middle apply-loop in `classicalApplyCodes`. -/
private theorem readBit_classicalRun_applyBody {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W) (Y : Fin N → Bool) (p : ℕ) :
    readBit (classicalRun
        ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])) Y) p =
      (List.range W).foldl (fun b i =>
        b ^^ (decide (p = regOff + i) && (readBit Y (sc0 + 4) && readBit Y (slotOff + 2 + i))))
        (readBit Y p) := by
  have hread :
      ∀ g ∈ ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])),
      ∀ g' ∈ ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])),
        target g ∉ controls g' := by
    intro g hg g' hg' hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
    have hswj : 2 + j < slotWidth W := by unfold slotWidth; have := List.mem_range.mp hj; omega
    simp only [target_mk, controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h
    · exact L.reg_disj_sc i (List.mem_range.mp hi) 4 (by omega) h
    · exact L.slot_disj_reg (2 + j) hswj i (List.mem_range.mp hi) (by omega)
  rw [readBit_classicalRun_of_forall_notMem (isClassical_applyBody L) hread Y p, List.foldl_map]
  simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true]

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
  unfold classicalApplyCodes
  rw [classicalRun_append, classicalRun_append]
  set Y := classicalRun (classicalComputeCodes slotOff regOff sc0 W) X
  obtain ⟨hY_off, hY_sc0, hY_sc1, hY_sc2, hY_sc3, hY_sc4⟩ :=
    classicalRun_classicalCompute L X hXslot hXsc
  have hbody_noop (hsc4f : readBit Y (sc0 + 4) = false) :
      classicalRun ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])) Y =
        Y := funext_readBit fun p => by
    rw [readBit_classicalRun_applyBody L Y p,
      foldl_xor_range W W _ _ (fun _ _ _ => by simp [hsc4f])]
    simp
  cases validSlot_view hv with
  | inactive h0 _ hdec =>
    rw [hdec, hbody_noop (by rw [hY_sc4, hY_sc3, hY_sc0, h0]; simp)]
    exact classicalRun_reverse_self hcomp_cl X
  | hadamard _ _ _ h1 _ hdec =>
    rw [hdec, hbody_noop (by rw [hY_sc4, hY_sc3, hY_sc0, h1]; simp)]
    exact classicalRun_reverse_self hcomp_cl X
  | classical t htW cs h0 h1 htgt huniq1 huniq2 hc1t hc2t hcs_mem _ hdec =>
    rw [hdec]
    set X' := classicalStep (false, regOff + t, cs.map (· + regOff)) X
    have hX'_reg (i : ℕ) : readBit X' (regOff + i) =
        if i = t then readBit X (regOff + t) ^^ (cs.map (· + regOff)).all (readBit X)
        else readBit X (regOff + i) := by
      simp only [X', readBit_classicalStep, target_mk, controls_mk,
        show regOff + t < N by have := L.reg_end; omega, and_true]
      by_cases hit : i = t
      · subst hit
        simp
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
        obtain ⟨hcW, h1' | h2'⟩ := (hcs_mem c).mp hc
        · simpa only [Nat.add_comm] using hc1ok c hcW h1'
        · simpa only [Nat.add_comm] using hc2ok c hcW h2'
      · intro hall
        refine ⟨fun i hi h1' => ?_, fun i hi h2' => ?_⟩
        · simpa only [Nat.add_comm] using
            hall (i + regOff) (List.mem_map.mpr ⟨i, (hcs_mem i).mpr ⟨hi, Or.inl h1'⟩, rfl⟩)
        · simpa only [Nat.add_comm] using
            hall (i + regOff) (List.mem_map.mpr ⟨i, (hcs_mem i).mpr ⟨hi, Or.inr h2'⟩, rfl⟩)
    suffices hmid :
        classicalRun
            ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])) Y =
          classicalRun (classicalComputeCodes slotOff regOff sc0 W) X' by
      rw [hmid]
      exact classicalRun_reverse_self hcomp_cl X'
    obtain ⟨hY'_off, hY'_sc0, hY'_sc1, hY'_sc2, hY'_sc3, hY'_sc4⟩ :=
      classicalRun_classicalCompute L X' hX'slot hX'sc
    have hsc_c_eq (off : ℕ) (hoff_t : bits.getD (off + t) false = false) :
        decide (∀ i < W, bits.getD (off + i) false = true → readBit X' (regOff + i) = true) =
        decide (∀ i < W, bits.getD (off + i) false = true → readBit X (regOff + i) = true) := by
      refine decide_eq_decide.mpr (forall₂_congr fun i _ => ⟨fun h hc => ?_, fun h hc => ?_⟩)
      · have hne : i ≠ t := fun he => by rw [he, hoff_t] at hc; cases hc
        simpa [hX'_reg i, hne] using h hc
      · have hne : i ≠ t := fun he => by rw [he, hoff_t] at hc; cases hc
        simpa [hX'_reg i, hne] using h hc
    have hsc1_eq :
        readBit (classicalRun (classicalComputeCodes slotOff regOff sc0 W) X') (sc0 + 1) =
        readBit Y (sc0 + 1) := by
      rw [hY'_sc1 huniq1, hY_sc1 huniq1]
      exact hsc_c_eq (2 + W) hc1t
    have hsc2_eq :
        readBit (classicalRun (classicalComputeCodes slotOff regOff sc0 W) X') (sc0 + 2) =
        readBit Y (sc0 + 2) := by
      rw [hY'_sc2 huniq2, hY_sc2 huniq2]
      exact hsc_c_eq (2 + 2 * W) hc2t
    have hY_tgt (i : ℕ) (hi : i < W) : readBit Y (slotOff + 2 + i) = decide (i = t) := by
      have hswi : 2 + i < slotWidth W := by unfold slotWidth; omega
      rw [hY_off _ (fun k hk h => L.slot_disj_sc (2 + i) hswi k hk (by omega)),
        show slotOff + 2 + i = slotOff + (2 + i) by omega, hXslot _ hswi, htgt i hi]
    refine funext_readBit fun p => ?_
    rw [readBit_classicalRun_applyBody L Y p,
      foldl_xor_range W t _ _ (fun i hi hne => by simp [hY_tgt i hi, hne])]
    simp only [htW, decide_true, hY_tgt t htW, Bool.and_true, Bool.true_and]
    by_cases hpsc : ∃ k < 5, p = sc0 + k
    · obtain ⟨k, hk, rfl⟩ := hpsc
      have hne : sc0 + k ≠ regOff + t := (L.reg_disj_sc t htW k hk).symm
      simp only [hne, decide_false, Bool.false_and, Bool.xor_false]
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
      rw [hY'_off p hpsc, hY_off p hpsc, hY_sc4_eq]
      by_cases hpt : p = regOff + t
      · subst hpt
        simp [hX'_reg t]
      · simp [hpt, hX'_off p hpt]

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
  have hUslot_h (c : Bool) : ∀ i < slotWidth W,
      readBit (Function.update X ⟨hAnc, L.hAnc_lt⟩ c) (slotOff + i) = bits.getD i false :=
    fun i hi => by
      rw [readBit_update L.hAnc_lt, ite_eq_right (L.slot_disj_hAnc i hi), hXslot i hi]
  have hUsc_h (c : Bool) : ∀ k < 5,
      readBit (Function.update X ⟨hAnc, L.hAnc_lt⟩ c) (sc0 + k) = false :=
    fun k hk => by
      rw [readBit_update L.hAnc_lt, ite_eq_right (L.hAnc_disj_sc k hk).symm, hXsc k hk]
  have hnonH (hsw_id : ∀ Z : Fin N → Bool,
        (∀ i < slotWidth W, readBit Z (slotOff + i) = bits.getD i false) →
        (∀ k < 5, readBit Z (sc0 + k) = false) →
        classicalRun (swapLayerCodes slotOff regOff hAnc sc0 W) Z = Z) :
      Circuit.eval (Circuit.ofCodes N (classicalApplyCodes slotOff regOff sc0 W))
        (Circuit.eval (Circuit.ofCodes N (swapLayerCodes slotOff regOff hAnc sc0 W))
          (gh.eval (ket (classicalRun (swapLayerCodes slotOff regOff hAnc sc0 W) X)))) =
      ∑ c : Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        ket (classicalRun (classicalApplyCodes slotOff regOff sc0 W)
          (Function.update X ⟨hAnc, L.hAnc_lt⟩ c)) := by
    rw [hsw_id X hXslot hXsc, GateCode.eval_toPlacedGate_hadamard_ket hgh L.hAnc_lt X,
      show X ⟨hAnc, L.hAnc_lt⟩ = false from by rw [← readBit_of_lt X L.hAnc_lt]; exact hXhAnc]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul, map_sum, map_smul,
      Circuit.eval_ofCodes_ket hsw_cl, Circuit.eval_ofCodes_ket hcl_cl]
    refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
    rw [hsw_id _ (hUslot_h c) (hUsc_h c)]
  rcases validSlot_view hv with ⟨-, -, hdec⟩ | ⟨t, htW, -, -, -, hdec⟩ |
      ⟨t, -, cs, -, -, -, -, -, -, -, -, -, hdec⟩
  · rw [hdec]
    rw [hnonH fun Z hZs hZsc => by simpa [hdec] using classicalRun_swapLayer L hv Z hZs hZsc]
    refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
    simpa [hdec] using congrArg ket (classicalRun_classicalApply L hv _ (hUslot_h c) (hUsc_h c))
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
      rw [readBit_update L.hAnc_lt, ite_eq_right (L.slot_disj_hAnc i hi),
        readBit_swapBits hrt L.hAnc_lt, ite_eq_right (L.slot_disj_reg i hi t htW),
        ite_eq_right (L.slot_disj_hAnc i hi), hXslot i hi]
    have hUsc : ∀ k < 5, readBit U (sc0 + k) = false := fun k hk => by
      rw [readBit_update L.hAnc_lt, ite_eq_right (L.hAnc_disj_sc k hk).symm,
        readBit_swapBits hrt L.hAnc_lt,
        ite_eq_right (fun h => L.reg_disj_sc t htW k hk h.symm),
        ite_eq_right (fun h => L.hAnc_disj_sc k hk h.symm), hXsc k hk]
    have hsw2 : classicalRun (swapLayerCodes slotOff regOff hAnc sc0 W) U =
        Function.update X ⟨regOff + t, hrt⟩ c := by
      have h := classicalRun_swapLayer L hv U hUslot hUsc
      rw [hdec] at h
      exact h.trans (swapBits_update_right hrt L.hAnc_lt hne_rt X c)
    rw [hsw2]
    have hVslot : ∀ i < slotWidth W,
        readBit (Function.update X ⟨regOff + t, hrt⟩ c) (slotOff + i) = bits.getD i false :=
      fun i hi => by
        rw [readBit_update hrt, ite_eq_right (L.slot_disj_reg i hi t htW), hXslot i hi]
    have hVsc : ∀ k < 5,
        readBit (Function.update X ⟨regOff + t, hrt⟩ c) (sc0 + k) = false := fun k hk => by
      rw [readBit_update hrt, ite_eq_right (L.reg_disj_sc t htW k hk).symm, hXsc k hk]
    simpa [hdec] using congrArg ket (classicalRun_classicalApply L hv _ hVslot hVsc)
  · rw [hdec]
    rw [hnonH fun Z hZs hZsc => by simpa [hdec] using classicalRun_swapLayer L hv Z hZs hZsc]
    refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
    simpa [hdec] using congrArg ket (classicalRun_classicalApply L hv _ (hUslot_h c) (hUsc_h c))

/-- Whether slot `j` of `bits` encodes an active Hadamard gate. -/
@[expose] def isActiveH (W : ℕ) (bits : List Bool) (j : ℕ) : Bool :=
  let row := BitString.listRow (slotWidth W) j bits
  row.getD 0 false && row.getD 1 false

/-- Number of slots `j < k` whose dedicated Hadamard ancilla enters `|+⟩`. -/
@[expose] def plusCount (W : ℕ) (bits : List Bool) (k : ℕ) : ℕ :=
  ((List.range k).filter fun j => !isActiveH W bits j).length

/-- Pointwise amplitude formula for a placed single-qubit Hadamard gate on wire `t`. -/
private theorem eval_hadamard_apply {m t : ℕ} (ht : t < m) {gt : PlacedGate m}
    (hgt : toPlacedGate? m (true, t, []) = some gt) (ψ : Qubits m) (y : Fin m → Bool) :
    (gt.eval ψ).ofLp y =
      ∑ b : Bool, ψ.ofLp (Function.update y ⟨t, ht⟩ b) *
        ((if b && y ⟨t, ht⟩ then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
  conv_lhs => rw [← sum_smul_ket ψ]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    GateCode.eval_toPlacedGate_hadamard_ket hgt ht, Fintype.sum_bool, WithLp.ofLp_add,
    Pi.add_apply, ket_apply]
  let y0 := Function.update y ⟨t, ht⟩ false
  let y1 := Function.update y ⟨t, ht⟩ true
  have hne01 : y0 ≠ y1 := fun h => by
    have := congrFun h ⟨t, ht⟩
    simp [y0, y1] at this
  have heq_y (z : Fin m → Bool) (c : Bool) :
      y = Function.update z ⟨t, ht⟩ c ↔ (z = if z ⟨t, ht⟩ then y1 else y0) ∧ y ⟨t, ht⟩ = c := by
    constructor
    · intro h
      refine ⟨funext fun i => ?_, by rw [h, Function.update_self]⟩
      by_cases hit : i = ⟨t, ht⟩
      · subst hit
        cases z ⟨t, ht⟩ <;> simp [y0, y1]
      · cases z ⟨t, ht⟩ <;> simp [y0, y1, hit, h]
    · rintro ⟨hz, hc⟩
      funext i
      by_cases hit : i = ⟨t, ht⟩
      · subst hit
        rw [Function.update_self, hc]
      · rw [Function.update_of_ne hit, hz]
        cases z ⟨t, ht⟩ <;> simp [y0, y1, hit]
  rw [Finset.sum_eq_add y0 y1 hne01]
  · have hy0t : y0 ⟨t, ht⟩ = false := Function.update_self ..
    have hy1t : y1 ⟨t, ht⟩ = true := Function.update_self ..
    change _ = ψ.ofLp y1 * _ + ψ.ofLp y0 * _
    cases hy : y ⟨t, ht⟩ <;> simp [heq_y, hy0t, hy1t, hy, add_comm]
  · intro z _ hz
    have hno (c : Bool) : y ≠ Function.update z ⟨t, ht⟩ c := fun h => by
      have := (heq_y z c).1 h
      cases hzt : z ⟨t, ht⟩ <;> simp [hzt] at this <;> tauto
    simp [hno false, hno true]
  · intro h
    exact absurd (Finset.mem_univ y0) h
  · intro h
    exact absurd (Finset.mem_univ y1) h

/-- Amplitude collapse for a single non-Hadamard step (inactive or classical) that places `hAnc`
into `|+⟩` and applies a basis involution `f` commuting with updates on `hAnc`. -/
private theorem eval_nonHadamard_step {N : ℕ} {hAnc : Fin N}
    {prevC skC : Circuit N} {X Y : Fin N → Bool}
    {P : (Fin N → Bool) → Prop}
    {f : (Fin N → Bool) → (Fin N → Bool)}
    (hf_inv : ∀ Z, f (f Z) = Z)
    (hf_comm : ∀ Z c, f (Function.update Z hAnc c) = Function.update (f Z) hAnc c)
    (hprev_zero : ∀ Z, ¬ P Z → (Circuit.eval prevC (ket X)).ofLp Z = 0)
    (hsk : ∀ Z, P Z → Z hAnc = false ∧
      Circuit.eval skC (ket Z) =
        ∑ c : Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (f (Function.update Z hAnc c))) :
    (∑ Z : Fin N → Bool, (Circuit.eval prevC (ket X)).ofLp Z * (Circuit.eval skC (ket Z)).ofLp Y) =
      (Circuit.eval prevC (ket X)).ofLp (Function.update (f Y) hAnc false) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  let Y0 := Function.update (f Y) hAnc false
  have hterm (Z : Fin N → Bool) :
      (Circuit.eval prevC (ket X)).ofLp Z * (Circuit.eval skC (ket Z)).ofLp Y =
        if Z = Y0 then
          (Circuit.eval prevC (ket X)).ofLp Y0 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else 0 := by
    by_cases hZ : P Z
    · obtain ⟨hZh, hev⟩ := hsk Z hZ
      rw [hev, WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_bool]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, hf_comm]
      have hupd_eq (c : Bool) : Y = Function.update (f Z) hAnc c ↔ Z = Y0 ∧ Y hAnc = c := by
        constructor
        · intro h
          refine ⟨?_, by rw [h, Function.update_self]⟩
          have hfY : f Y = Function.update Z hAnc c := by rw [h, ← hf_comm, hf_inv]
          funext q
          by_cases hq : q = hAnc
          · subst hq
            simp [Y0, hZh]
          · simp [Y0, hfY, hq]
        · rintro ⟨rfl, rfl⟩
          have hfY0 : f Y0 = Function.update Y hAnc false := by
            dsimp only [Y0]
            rw [hf_comm, hf_inv]
          rw [hfY0]
          funext q
          by_cases hq : q = hAnc
          · subst hq
            simp
          · simp [hq]
      by_cases hZY0 : Z = Y0
      · subst hZY0
        rw [ite_eq_left rfl]
        cases hyc : Y hAnc <;> simp [hupd_eq, hyc]
      · rw [ite_eq_right hZY0]
        simp [hupd_eq, hZY0]
    · rw [hprev_zero Z hZ, zero_mul]
      split_ifs with hZY0
      · subst hZY0
        rw [hprev_zero Y0 hZ, zero_mul]
      · rfl
  rw [Finset.sum_congr rfl fun Z _ => hterm Z, Finset.sum_ite_eq' Finset.univ Y0,
    ite_eq_left (Finset.mem_univ Y0)]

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
    simp only [validCircuit, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1
  have hslot_v : ∀ j < S, validSlot W (BitString.listRow (slotWidth W) j bits) = true := by
    simp only [validCircuit, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hv
    exact hv.2
  have hrow_getD (j : ℕ) (hj : j < S) (i : ℕ) (hi : i < slotWidth W) :
      (BitString.listRow (slotWidth W) j bits).getD i false =
        bits.getD (j * slotWidth W + i) false := by
    have hlt : j * slotWidth W + i < S * slotWidth W := by
      have : (j + 1) * slotWidth W ≤ S * slotWidth W := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, one_mul] at this
      omega
    have hdrop_len : i < (bits.drop (j * slotWidth W)).length := by
      rw [List.length_drop, hbits_len]
      omega
    have hlt_bits : j * slotWidth W + i < bits.length := hbits_len.symm ▸ hlt
    rw [BitString.listRow,
      List.getD_eq_getElem _ _ (by
        rw [List.length_take, List.length_append, List.length_replicate]
        omega),
      List.getElem_take, List.getElem_append_left hdrop_len, List.getElem_drop,
      List.getD_eq_getElem _ _ hlt_bits]
  let offRH (Z : Fin N → Bool) : Prop :=
    ∀ q : Fin N, (∀ i < W, q.val ≠ regOff + i) → (∀ j < S, q.val ≠ hAncOff + j) → Z q = X q
  let cond (k : ℕ) (Z : Fin N → Bool) : Prop :=
    offRH Z ∧ ∀ j < S, (k ≤ j ∨ isActiveH W bits j = true) → readBit Z (hAncOff + j) = false
  let inv (k : ℕ) : Prop := ∀ Y : Fin N → Bool,
    (Circuit.eval (Circuit.ofCodes N ((List.range k).flatMap fun j =>
        slotCodes (witOff + j * slotWidth W) regOff (hAncOff + j) sc0 W)) (ket X)).ofLp Y =
      if cond k Y then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ plusCount W bits k *
          (Circuit.run (Circuit.ofCodes W ((List.range k).filterMap fun j =>
              decodeSlot W (BitString.listRow (slotWidth W) j bits)))
            (X ∘ blockEmb regOff L.reg_end)).ofLp (Y ∘ blockEmb regOff L.reg_end)
      else 0
  suffices hmain : ∀ k ≤ S, inv k by
    refine (hmain S le_rfl Y).trans (if_congr (and_congr_right fun _ => ?_) rfl rfl)
    exact forall₂_congr fun j hj => ⟨fun h ha => h (Or.inr ha), fun h hdisj =>
      hdisj.elim (fun hge => absurd hj (not_lt.mpr hge)) h⟩
  intro k hk
  induction k with
  | zero =>
    intro Y
    simp only [List.range_zero, List.flatMap_nil, List.filterMap_nil, Circuit.ofCodes_nil,
      Circuit.eval_nil, Circuit.run, plusCount, List.filter_nil, List.length_nil, pow_zero,
      one_mul, ket_apply, cond, Nat.zero_le, true_or, forall_const]
    by_cases hYX : Y = X
    · subst Y
      rw [ite_eq_left rfl, ite_eq_left ⟨fun _ _ _ => rfl, hXhAnc⟩, ite_eq_left rfl]
    · rw [ite_eq_right hYX]
      by_cases hcond : offRH Y ∧ ∀ j < S, readBit Y (hAncOff + j) = false
      · rw [ite_eq_left hcond]
        have hreg_ne : Y ∘ blockEmb regOff L.reg_end ≠ X ∘ blockEmb regOff L.reg_end := by
          intro hreg
          apply hYX
          funext q
          by_cases hr : ∃ i < W, q.val = regOff + i
          · obtain ⟨i, hi, hqi⟩ := hr
            have hbe : blockEmb regOff L.reg_end ⟨i, hi⟩ = q := Fin.ext (by
              rw [blockEmb_apply_val]
              simp only
              omega)
            simpa [hbe] using congrFun hreg ⟨i, hi⟩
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
    have hSL := L.slot hkS
    have hhAnc_lt : hAncOff + k < N := hSL.hAnc_lt
    have hstep_eq :
        Circuit.eval (Circuit.ofCodes N ((List.range (k + 1)).flatMap fun j =>
            slotCodes (witOff + j * slotWidth W) regOff (hAncOff + j) sc0 W)) (ket X) =
          Circuit.eval skC (Circuit.eval prevC (ket X)) := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Circuit.ofCodes_append, Circuit.eval_append]
    have hZ_props (Z : Fin N → Bool) (hZ : cond k Z) :
        (∀ i < slotWidth W, readBit Z (witOff + k * slotWidth W + i) = row.getD i false) ∧
        readBit Z (hAncOff + k) = false ∧
        (∀ m < 5, readBit Z (sc0 + m) = false) := by
      refine ⟨fun i hi => ?_, hZ.2 k hkS (Or.inl le_rfl), fun m hm => ?_⟩
      · have hlt : k * slotWidth W + i < S * slotWidth W := by
          have : (k + 1) * slotWidth W ≤ S * slotWidth W := Nat.mul_le_mul_right _ hkS
          rw [Nat.add_mul, one_mul] at this
          omega
        have hqN : witOff + k * slotWidth W + i < N :=
          Nat.add_assoc witOff _ i ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt witOff) L.wit_end
        rw [readBit_of_lt Z hqN,
          hZ.1 ⟨witOff + k * slotWidth W + i, hqN⟩
            (fun r hr => by simpa [Nat.add_assoc] using L.wit_disj_reg _ hlt r hr)
            (fun j hj => by simpa [Nat.add_assoc] using L.wit_disj_hAnc _ hlt j hj),
          ← readBit_of_lt X hqN, Nat.add_assoc, hXwit _ hlt, ← hrow_getD k hkS i hi]
      · have hqN : sc0 + m < N := L.sc_lt hm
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
    intro Y
    have hcond_nonH {f : (Fin N → Bool) → (Fin N → Bool)}
        (hisH_f : isActiveH W bits k = false)
        (hf_off : ∀ q : Fin N, (∀ i < W, q.val ≠ regOff + i) → (∀ j < S, q.val ≠ hAncOff + j) →
          f Y q = Y q)
        (hf_hAnc : ∀ j < S, j ≠ k → readBit (f Y) (hAncOff + j) = readBit Y (hAncOff + j)) :
        cond k (Function.update (f Y) ⟨hAncOff + k, hhAnc_lt⟩ false) ↔ cond (k + 1) Y := by
      have hoff : offRH (Function.update (f Y) ⟨hAncOff + k, hhAnc_lt⟩ false) ↔ offRH Y :=
        forall_congr' fun q => forall_congr' fun hr => forall_congr' fun hh => by
          have hne : q ≠ ⟨hAncOff + k, hhAnc_lt⟩ := fun h => hh k hkS (congrArg Fin.val h)
          rw [Function.update_of_ne hne, hf_off q hr hh]
      refine and_congr hoff (forall₂_congr fun j hj => ?_)
      by_cases hjk : j = k
      · subst j
        simp [readBit_update hhAnc_lt, hisH_f]
      · rw [readBit_update hhAnc_lt, ite_eq_right (by omega), hf_hAnc j hj hjk]
        exact imp_congr_left (or_congr_left ⟨fun h => by omega, fun h => by omega⟩)
    rw [hstep_eq, ← sum_smul_ket (Circuit.eval prevC (ket X)), map_sum, WithLp.ofLp_sum,
      Finset.sum_apply, hgs_succ, hplus_succ]
    simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    cases validSlot_view hvrow with
    | inactive h0 _ hdec =>
      -- Case 1: Inactive slot (`none`).
      have hisH_f : isActiveH W bits k = false := by
        simp only [isActiveH, show BitString.listRow (slotWidth W) k bits = row from rfl,
          h0, Bool.false_and]
      simp only [hdec, Option.toList_none, List.append_nil, hisH_f, Bool.false_eq_true, ↓reduceIte,
        pow_succ]
      rw [eval_nonHadamard_step (hAnc := ⟨hAncOff + k, hhAnc_lt⟩) (P := cond k) (f := id)
        (fun _ => rfl) (fun _ _ => rfl)
        (fun Z hZ => by rw [hih Z, ite_eq_right hZ])
        (fun Z hZ => by
          obtain ⟨hZs, hZh, hZsc⟩ := hZ_props Z hZ
          refine ⟨(readBit_of_lt Z hhAnc_lt).symm.trans hZh, ?_⟩
          simpa [hdec] using eval_slotCodes_ket hSL hvrow Z hZs hZh hZsc),
        hih]
      simp only [id_eq]
      have hY0_reg :
          Function.update Y ⟨hAncOff + k, hhAnc_lt⟩ false ∘ blockEmb regOff L.reg_end =
          Y ∘ blockEmb regOff L.reg_end := funext fun i => by
        have hne : blockEmb regOff L.reg_end i ≠ ⟨hAncOff + k, hhAnc_lt⟩ :=
          fun h => L.reg_disj_hAnc i.val i.isLt k hkS (by
            have := congrArg Fin.val h
            simp only [blockEmb_apply_val] at this
            omega)
        exact Function.update_of_ne hne false Y
      have hci := hcond_nonH (f := id) hisH_f (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      simp only [id_eq] at hci
      rw [hY0_reg]
      by_cases hc : cond (k + 1) Y
      · rw [ite_eq_left (hci.2 hc), ite_eq_left hc]
        ring
      · rw [ite_eq_right (mt hci.1 hc), ite_eq_right hc, zero_mul]
    | hadamard t htW h0 h1 _ hdec =>
      have hisH_t : isActiveH W bits k = true := by
        simp only [isActiveH, show BitString.listRow (slotWidth W) k bits = row from rfl,
          h0, h1, Bool.and_self]
      simp only [hdec, Option.toList_some, hisH_t, ↓reduceIte, Nat.add_zero]
      have hrt : regOff + t < N := L.reg_lt htW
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
          Circuit.eval_cons, Circuit.eval_nil, eval_hadamard_apply htW hgt]
        have hyt : (Y ∘ blockEmb regOff L.reg_end) ⟨t, htW⟩ = Y ⟨regOff + t, hrt⟩ :=
          congrArg Y (Fin.ext (by simp [Nat.add_comm]))
        simp only [hyt, Circuit.run]
      let Yb (b : Bool) : Fin N → Bool := Function.update Y ⟨regOff + t, hrt⟩ b
      have hneft : Yb false ≠ Yb true := fun h => by
        have := congrFun h ⟨regOff + t, hrt⟩
        simp [Yb] at this
      have hcond_eq (b : Bool) : cond k (Yb b) ↔ cond (k + 1) Y := by
        have hoff : offRH (Yb b) ↔ offRH Y :=
          forall_congr' fun q => forall_congr' fun hr => forall_congr' fun _ => by
            have hne : q ≠ ⟨regOff + t, hrt⟩ := fun h => hr t htW (congrArg Fin.val h)
            simp [Yb, hne]
        refine and_congr hoff (forall₂_congr fun j hj => ?_)
        rw [readBit_update hrt, ite_eq_right (L.reg_disj_hAnc t htW j hj).symm]
        by_cases hjk : j = k
        · subst hjk
          simp [hisH_t]
        · exact imp_congr_left (or_congr_left ⟨fun h => by omega, fun h => by omega⟩)
      have hYb_reg (b : Bool) : Yb b ∘ blockEmb regOff L.reg_end =
          Function.update (Y ∘ blockEmb regOff L.reg_end) ⟨t, htW⟩ b := funext fun i => by
        by_cases hit : i = ⟨t, htW⟩
        · subst hit
          simp [Yb, Function.comp_apply, blockEmb, Nat.add_comm]
        · have hne : blockEmb regOff L.reg_end i ≠ ⟨regOff + t, hrt⟩ := fun h =>
            hit (Fin.ext (by
              have := congrArg Fin.val h
              rw [blockEmb_apply_val] at this
              simp only at this ⊢
              omega))
          simp [Yb, hne, hit]
      have hterm_zero (Z : Fin N → Bool) (hZf : Z ≠ Yb false) (hZt : Z ≠ Yb true) :
          (Circuit.eval prevC (ket X)).ofLp Z * (Circuit.eval skC (ket Z)).ofLp Y = 0 := by
        by_cases hZ : cond k Z
        · obtain ⟨hZs, hZh, hZsc⟩ := hZ_props Z hZ
          have hev := eval_slotCodes_ket hSL hvrow Z hZs hZh hZsc
          rw [hdec] at hev
          dsimp only at hev
          rw [dite_eq_left htW] at hev
          rw [hev, WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_bool]
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
          have hno (c : Bool) : Y ≠ Function.update Z ⟨regOff + t, hrt⟩ c := fun h => by
            have hZeq : Z = Yb (Z ⟨regOff + t, hrt⟩) := funext fun q => by
              by_cases hq : q = ⟨regOff + t, hrt⟩
              · subst hq
                simp [Yb]
              · have hYq := congrFun h q
                rw [Function.update_of_ne hq] at hYq
                simp [Yb, hq, hYq]
            cases hzb : Z ⟨regOff + t, hrt⟩ <;> rw [hzb] at hZeq
            · exact hZf hZeq
            · exact hZt hZeq
          simp [hno false, hno true]
        · rw [hih Z, ite_eq_right hZ, zero_mul]
      rw [Finset.sum_eq_add (Yb false) (Yb true) hneft (fun Z _ h => hterm_zero Z h.1 h.2)
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
      by_cases hcond : cond (k + 1) Y
      · rw [ite_eq_left hcond, hstep_run, Fintype.sum_bool, mul_add]
        have hev_b (b : Bool) :
            (Circuit.eval skC (ket (Yb b))).ofLp Y =
              (if b && Y ⟨regOff + t, hrt⟩ then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
          obtain ⟨hs, hh, hsc⟩ := hZ_props (Yb b) ((hcond_eq b).2 hcond)
          have hev := eval_slotCodes_ket hSL hvrow (Yb b) hs hh hsc
          rw [hdec] at hev
          dsimp only at hev
          rw [dite_eq_left htW] at hev
          rw [hev, WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_bool]
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, Yb,
            Function.update_self, Function.update_idem]
          have hupd_iff (c : Bool) : Y = Function.update Y ⟨regOff + t, hrt⟩ c ↔
              c = Y ⟨regOff + t, hrt⟩ := by
            rw [eq_comm, Function.update_eq_self_iff]
          cases hy : Y ⟨regOff + t, hrt⟩ <;> simp [hupd_iff, hy]
        rw [hih (Yb false), ite_eq_left ((hcond_eq false).2 hcond),
          hih (Yb true), ite_eq_left ((hcond_eq true).2 hcond),
          hev_b false, hev_b true, hYb_reg false, hYb_reg true]
        ring
      · rw [ite_eq_right hcond, hih (Yb false), ite_eq_right (mt (hcond_eq false).1 hcond),
          hih (Yb true), ite_eq_right (mt (hcond_eq true).1 hcond)]
        simp
    | classical t htW cs _ h1 _ _ _ _ _ hcs_mem hg_wf hdec =>
      have hisH_f : isActiveH W bits k = false := by
        simp only [isActiveH, show BitString.listRow (slotWidth W) k bits = row from rfl,
          h1, Bool.and_false]
      simp only [hdec, Option.toList_some, hisH_f, Bool.false_eq_true, ↓reduceIte, pow_succ]
      have hrt : regOff + t < N := L.reg_lt htW
      let f : (Fin N → Bool) → (Fin N → Bool) :=
        classicalStep (false, regOff + t, cs.map (· + regOff))
      have hstep_cl : IsClassical N [(false, regOff + t, cs.map (· + regOff))] := by
        intro g hg
        rw [List.mem_singleton.mp hg]
        refine ⟨rfl, ?_⟩
        simpa [GateCode.shift, GateCode.relabel, Nat.add_comm] using
          GateCode.WellFormed.shift L.reg_end hg_wf
      have hf_inv (Z : Fin N → Bool) : f (f Z) = Z :=
        classicalStep_classicalStep
          (target_notMem_of_wellFormed rfl (hstep_cl _ List.mem_cons_self).2) Z
      have hf_comm (Z : Fin N → Bool) (c : Bool) :
          f (Function.update Z ⟨hAncOff + k, hhAnc_lt⟩ c) =
            Function.update (f Z) ⟨hAncOff + k, hhAnc_lt⟩ c := by
        have hne_rt : regOff + t ≠ hAncOff + k := L.reg_disj_hAnc t htW k hkS
        have hall_eq : (cs.map (· + regOff)).all
            (readBit (Function.update Z ⟨hAncOff + k, hhAnc_lt⟩ c)) =
            (cs.map (· + regOff)).all (readBit Z) := by
          rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
          refine forall₂_congr fun d hd => ?_
          obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hd
          have hne : c' + regOff ≠ hAncOff + k := by
            simpa [Nat.add_comm] using L.reg_disj_hAnc c' ((hcs_mem c').mp hc').1 k hkS
          rw [readBit_update hhAnc_lt, ite_eq_right hne]
        refine funext_readBit fun p => ?_
        rw [readBit_classicalStep, target_mk, controls_mk, hall_eq, readBit_update hhAnc_lt,
          readBit_update hhAnc_lt, readBit_classicalStep, target_mk, controls_mk]
        by_cases hph : p = hAncOff + k
        · subst hph
          simp [hne_rt.symm]
        · simp [hph]
      rw [eval_nonHadamard_step (hAnc := ⟨hAncOff + k, hhAnc_lt⟩) (P := cond k) (f := f)
        hf_inv hf_comm
        (fun Z hZ => by rw [hih Z, ite_eq_right hZ])
        (fun Z hZ => by
          obtain ⟨hZs, hZh, hZsc⟩ := hZ_props Z hZ
          refine ⟨(readBit_of_lt Z hhAnc_lt).symm.trans hZh, ?_⟩
          simpa [hdec, f] using eval_slotCodes_ket hSL hvrow Z hZs hZh hZsc),
        hih]
      have hY0_reg :
          Function.update (f Y) ⟨hAncOff + k, hhAnc_lt⟩ false ∘ blockEmb regOff L.reg_end =
          classicalStep (false, t, cs) (Y ∘ blockEmb regOff L.reg_end) :=
        funext_readBit fun i => by
          by_cases hiW : i < W
          · rw [readBit_of_lt _ hiW, Function.comp_apply]
            have hne : blockEmb regOff L.reg_end ⟨i, hiW⟩ ≠ ⟨hAncOff + k, hhAnc_lt⟩ :=
              fun h => L.reg_disj_hAnc i hiW k hkS (by
                have := congrArg Fin.val h
                simpa [Nat.add_comm] using this)
            rw [Function.update_of_ne hne,
              ← readBit_fin (f Y) (blockEmb regOff L.reg_end ⟨i, hiW⟩), blockEmb_apply_val,
              readBit_classicalStep, readBit_classicalStep, target_mk, controls_mk,
              target_mk, controls_mk]
            simp only [hrt, htW, and_true]
            have hread_at (c : ℕ) (hcW : c < W) :
                readBit Y (c + regOff) = readBit (Y ∘ blockEmb regOff L.reg_end) c := by
              rw [readBit_of_lt _ hcW, Function.comp_apply,
                readBit_of_lt _ (Nat.add_comm c regOff ▸ L.reg_lt hcW)]
              rfl
            have hall_cs : (cs.map (· + regOff)).all (readBit Y) =
                cs.all (readBit (Y ∘ blockEmb regOff L.reg_end)) := by
              rw [List.all_map]
              refine Bool.eq_iff_iff.mpr (by
                simp only [List.all_eq_true, Function.comp_apply]
                exact forall₂_congr fun c hc => by rw [hread_at c ((hcs_mem c).mp hc).1])
            rw [hread_at i hiW, hall_cs,
              decide_eq_decide.mpr (show i + regOff = regOff + t ↔ i = t by omega)]
          · rw [readBit_of_le _ (not_lt.mp hiW), readBit_of_le _ (not_lt.mp hiW)]
      have hrun_step :
          (Circuit.run (Circuit.ofCodes W (prevGs ++ [(false, t, cs)]))
              (X ∘ blockEmb regOff L.reg_end)).ofLp (Y ∘ blockEmb regOff L.reg_end) =
            (Circuit.run (Circuit.ofCodes W prevGs) (X ∘ blockEmb regOff L.reg_end)).ofLp
              (classicalStep (false, t, cs) (Y ∘ blockEmb regOff L.reg_end)) := by
        have hcl1 : IsClassical W [(false, t, cs)] := fun g hg =>
          List.mem_singleton.mp hg ▸ ⟨rfl, hg_wf⟩
        rw [Circuit.run, Circuit.ofCodes_append, Circuit.eval_append,
          Circuit.eval_ofCodes_apply hcl1]
        rfl
      have hci := hcond_nonH (f := f) hisH_f
        (fun q hr _ => by
          rw [← readBit_fin (f Y) q, readBit_classicalStep, target_mk,
            decide_eq_false (fun h => hr t htW h.1), Bool.false_and, Bool.xor_false, readBit_fin])
        (fun j hj _ => by
          rw [readBit_classicalStep, target_mk,
            decide_eq_false (fun h => (L.reg_disj_hAnc t htW j hj).symm h.1),
            Bool.false_and, Bool.xor_false])
      rw [hY0_reg, hrun_step]
      by_cases hc : cond (k + 1) Y
      · rw [ite_eq_left (hci.2 hc), ite_eq_left hc]
        ring
      · rw [ite_eq_right (mt hci.1 hc), ite_eq_right hc, zero_mul]

/-- Exact product amplitudes for `Q` parallel copies of `Universal.codes` running on
pairwise-disjoint `(regOff q, hAncOff q, sc0 q)` blocks with a shared read-only witness `witOff`. -/
theorem eval_parallel_codes_ket_apply {N witOff W S Q : ℕ}
    {regOff hAncOff sc0 : Fin Q → ℕ}
    (L : ParallelLayout N witOff W S Q regOff hAncOff sc0)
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
            (X ∘ blockEmb (regOff q) (L.layout q).reg_end)).ofLp
              (Y ∘ blockEmb (regOff q) (L.layout q).reg_end)
      else 0 := by
  classical
  set C := Circuit.ofCodes W (decodeCircuit W S bits)
  let sC : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ plusCount W bits S
  let condL (l : List (Fin Q)) (Z : Fin N → Bool) : Prop :=
    (∀ p : Fin N, (∀ q ∈ l, ∀ i < W, p.val ≠ regOff q + i) →
      (∀ q ∈ l, ∀ j < S, p.val ≠ hAncOff q + j) → Z p = X p) ∧
    (∀ q ∈ l, ∀ j < S, isActiveH W bits j = true → readBit Z (hAncOff q + j) = false)
  suffices hpref : ∀ (l : List (Fin Q)), l.Nodup → ∀ Y : Fin N → Bool,
      (Circuit.eval (Circuit.ofCodes N (l.flatMap fun q =>
          codes witOff (regOff q) (hAncOff q) (sc0 q) W S)) (ket X)).ofLp Y =
        if condL l Y then
          (l.map fun q => sC * (Circuit.run C (X ∘ blockEmb (regOff q) (L.layout q).reg_end)).ofLp
            (Y ∘ blockEmb (regOff q) (L.layout q).reg_end)).prod
        else 0 by
    rw [hpref (List.finRange Q) (List.nodup_finRange Q) Y]
    refine if_congr ?_ ?_ rfl
    · simp only [condL, List.mem_finRange, true_imp_iff]
    · rw [← Fin.prod_univ_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
  intro l hnd
  induction l using List.reverseRecOn with
  | nil =>
    intro Y
    simp only [List.flatMap_nil, Circuit.ofCodes_nil, Circuit.eval_nil, ket_apply, condL,
      List.not_mem_nil, false_imp_iff, implies_true, and_true, List.map_nil, List.prod_nil]
    exact if_congr (by simp [funext_iff]) rfl rfl
  | append_singleton l q₀ ih =>
    rw [List.nodup_append] at hnd
    obtain ⟨hnd_l, -, hdisj_l⟩ := hnd
    have hq₀_not : q₀ ∉ l := fun h => hdisj_l q₀ h q₀ List.mem_cons_self rfl
    have hih := ih hnd_l
    have hZ_pre (Z : Fin N → Bool) (hZl : condL l Z) :
        (∀ i < S * slotWidth W, readBit Z (witOff + i) = bits.getD i false) ∧
        (∀ j < S, readBit Z (hAncOff q₀ + j) = false) ∧
        (∀ m < 5, readBit Z (sc0 q₀ + m) = false) := by
      refine ⟨fun i hi => ?_, fun j hj => ?_, fun m hm => ?_⟩
      · have hpN : witOff + i < N := by have := (L.layout q₀).wit_end; omega
        rw [readBit_of_lt Z hpN,
          hZl.1 ⟨witOff + i, hpN⟩ (fun q _ r hr => (L.layout q).wit_disj_reg i hi r hr)
            (fun q _ j hj => (L.layout q).wit_disj_hAnc i hi j hj),
          ← readBit_of_lt X hpN, hXwit i hi]
      · have hpN : hAncOff q₀ + j < N := by have := (L.layout q₀).hAnc_end; omega
        rw [readBit_of_lt Z hpN,
          hZl.1 ⟨hAncOff q₀ + j, hpN⟩
            (fun q _ r hr => (L.reg_disj_hAnc q q₀ hr hj).symm)
            (fun q hq j' hj' => L.hAnc_disj_hAnc q₀ q (fun h => hq₀_not (h ▸ hq)) j hj j' hj'),
          ← readBit_of_lt X hpN, hXhAnc q₀ j hj]
      · have hpN : sc0 q₀ + m < N := by have := (L.layout q₀).sc_end; omega
        rw [readBit_of_lt Z hpN,
          hZl.1 ⟨sc0 q₀ + m, hpN⟩
            (fun q _ r hr => (L.reg_disj_sc q q₀ hr hm).symm)
            (fun q _ j hj => (L.hAnc_disj_sc q q₀ hj hm).symm),
          ← readBit_of_lt X hpN, hXsc q₀ m hm]
    intro Y
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Circuit.ofCodes_append, Circuit.eval_append]
    set ψl := Circuit.eval (Circuit.ofCodes N (l.flatMap fun q =>
      codes witOff (regOff q) (hAncOff q) (sc0 q) W S)) (ket X)
    rw [← sum_smul_ket ψl, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    let Z₀ : Fin N → Bool := fun p =>
      if (∃ i < W, p.val = regOff q₀ + i) ∨ (∃ j < S, p.val = hAncOff q₀ + j) then X p else Y p
    have hZ₀_reg : Z₀ ∘ blockEmb (regOff q₀) (L.layout q₀).reg_end =
        X ∘ blockEmb (regOff q₀) (L.layout q₀).reg_end := funext fun i => by
      dsimp only [Z₀, Function.comp_apply, blockEmb_apply_val]
      exact ite_eq_left (Or.inl ⟨i.val, i.isLt, by omega⟩)
    have hZ₀_other (q : Fin Q) (hq : q ∈ l) :
        Z₀ ∘ blockEmb (regOff q) (L.layout q).reg_end =
          Y ∘ blockEmb (regOff q) (L.layout q).reg_end := funext fun i => by
      have hne : q ≠ q₀ := fun h => hq₀_not (h ▸ hq)
      dsimp only [Z₀, Function.comp_apply, blockEmb_apply_val]
      refine ite_eq_right ?_
      rintro (⟨i', hi', h⟩ | ⟨j', hj', h⟩)
      · exact L.reg_disj_reg q q₀ hne i.val i.isLt i' hi' (by omega)
      · exact L.reg_disj_hAnc q q₀ i.isLt hj' (by omega)
    have hterm (Z : Fin N → Bool) :
        ψl.ofLp Z * (Circuit.eval (Circuit.ofCodes N
            (codes witOff (regOff q₀) (hAncOff q₀) (sc0 q₀) W S)) (ket Z)).ofLp Y =
          if Z = Z₀ then
            ψl.ofLp Z₀ * (Circuit.eval (Circuit.ofCodes N
              (codes witOff (regOff q₀) (hAncOff q₀) (sc0 q₀) W S)) (ket Z₀)).ofLp Y
          else 0 := by
      by_cases hZl : condL l Z
      · obtain ⟨hZwit, hZhAnc, hZsc⟩ := hZ_pre Z hZl
        by_cases hZZ₀ : Z = Z₀
        · rw [ite_eq_left hZZ₀, hZZ₀]
        · rw [ite_eq_right hZZ₀, eval_codes_ket_apply (L.layout q₀) hv Z hZwit hZhAnc hZsc Y,
            ite_eq_right, mul_zero]
          intro hYq₀
          apply hZZ₀
          funext p
          dsimp only [Z₀]
          split_ifs with hp
          · rcases hp with ⟨i, hi, hpi⟩ | ⟨j, hj, hpj⟩
            · exact hZl.1 p (fun q hq i' hi' => by
                  rw [hpi]
                  exact L.reg_disj_reg q₀ q (fun h => hq₀_not (h ▸ hq)) i hi i' hi')
                (fun q _ j' hj' => by
                  rw [hpi]
                  exact L.reg_disj_hAnc q₀ q hi hj')
            · exact hZl.1 p (fun q _ i' hi' => by
                  rw [hpj]
                  exact (L.reg_disj_hAnc q q₀ hi' hj).symm)
                (fun q hq j' hj' => by
                  rw [hpj]
                  exact L.hAnc_disj_hAnc q₀ q (fun h => hq₀_not (h ▸ hq)) j hj j' hj')
          · push Not at hp
            exact (hYq₀.1 p hp.1 hp.2).symm
      · have h0' : ψl.ofLp Z = 0 := by rw [hih Z, ite_eq_right hZl]
        rw [h0', zero_mul]
        split_ifs with hZZ₀
        · subst hZZ₀
          rw [h0', zero_mul]
        · rfl
    rw [Finset.sum_congr rfl fun Z _ => hterm Z, Finset.sum_ite_eq' Finset.univ Z₀,
      ite_eq_left (Finset.mem_univ Z₀)]
    by_cases hcond : condL (l ++ [q₀]) Y
    · rw [ite_eq_left hcond, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton]
      have hZ₀_l : condL l Z₀ := by
        refine ⟨fun p hr hh => ?_, fun q hq j hj ha => ?_⟩
        · dsimp only [Z₀]
          split_ifs with hp
          · rfl
          · push Not at hp
            exact hcond.1 p
              (fun q hq i hi => (List.mem_append.mp hq).elim (fun h => hr q h i hi)
                (fun h => (List.mem_singleton.mp h) ▸ hp.1 i hi))
              (fun q hq j hj => (List.mem_append.mp hq).elim (fun h => hh q h j hj)
                (fun h => (List.mem_singleton.mp h) ▸ hp.2 j hj))
        · have hpN : hAncOff q + j < N := by have := (L.layout q).hAnc_end; omega
          have hne : q ≠ q₀ := fun h => hq₀_not (h ▸ hq)
          have hnot : ¬ ((∃ i < W, hAncOff q + j = regOff q₀ + i) ∨
              (∃ j' < S, hAncOff q + j = hAncOff q₀ + j')) := by
            rintro (⟨i, hi, h⟩ | ⟨j', hj', h⟩)
            · exact L.reg_disj_hAnc q₀ q hi hj h.symm
            · exact L.hAnc_disj_hAnc q q₀ hne j hj j' hj' h
          rw [readBit_of_lt Z₀ hpN]
          dsimp only [Z₀]
          rw [ite_eq_right hnot, ← readBit_of_lt Y hpN]
          exact hcond.2 q (List.mem_append_left _ hq) j hj ha
      obtain ⟨hZ₀_wit, hZ₀_hAnc, hZ₀_sc⟩ := hZ_pre Z₀ hZ₀_l
      have hYq₀ : (∀ p : Fin N, (∀ i < W, p.val ≠ regOff q₀ + i) →
            (∀ j < S, p.val ≠ hAncOff q₀ + j) → Y p = Z₀ p) ∧
          (∀ j < S, isActiveH W bits j = true → readBit Y (hAncOff q₀ + j) = false) := by
        refine ⟨fun p hr hh => ?_, hcond.2 q₀ (List.mem_append_right _ List.mem_cons_self)⟩
        dsimp only [Z₀]
        rw [ite_eq_right]
        rintro (⟨i, hi, h⟩ | ⟨j, hj, h⟩)
        · exact hr i hi h
        · exact hh j hj h
      rw [hih Z₀, ite_eq_left hZ₀_l,
        eval_codes_ket_apply (L.layout q₀) hv Z₀ hZ₀_wit hZ₀_hAnc hZ₀_sc Y,
        ite_eq_left hYq₀, hZ₀_reg]
      congr 1
      exact congrArg List.prod (List.map_congr_left fun q hq => by rw [hZ₀_other q hq])
    · rw [ite_eq_right hcond]
      by_cases hZ₀_l : condL l Z₀
      · obtain ⟨hZ₀_wit, hZ₀_hAnc, hZ₀_sc⟩ := hZ_pre Z₀ hZ₀_l
        rw [eval_codes_ket_apply (L.layout q₀) hv Z₀ hZ₀_wit hZ₀_hAnc hZ₀_sc Y, ite_eq_right,
          mul_zero]
        intro hYq₀
        apply hcond
        refine ⟨fun p hr hh => ?_, fun q hq j hj ha => ?_⟩
        · exact (hYq₀.1 p (hr q₀ (List.mem_append_right _ List.mem_cons_self))
            (hh q₀ (List.mem_append_right _ List.mem_cons_self))).trans
            (hZ₀_l.1 p (fun q hq => hr q (List.mem_append_left _ hq))
              (fun q hq => hh q (List.mem_append_left _ hq)))
        · rcases List.mem_append.mp hq with hq | hq
          · have hpN : hAncOff q + j < N := by have := (L.layout q).hAnc_end; omega
            have hne : q ≠ q₀ := fun h => hq₀_not (h ▸ hq)
            have h1 := hYq₀.1 ⟨hAncOff q + j, hpN⟩
              (fun i hi => (L.reg_disj_hAnc q₀ q hi hj).symm)
              (fun j' hj' => L.hAnc_disj_hAnc q q₀ hne j hj j' hj')
            rw [readBit_of_lt Y hpN, h1, ← readBit_of_lt Z₀ hpN]
            exact hZ₀_l.2 q hq j hj ha
          · rw [List.mem_singleton.mp hq]
            exact hYq₀.2 j hj ha
      · rw [hih Z₀, ite_eq_right hZ₀_l, zero_mul]

/-- Wire embedding of all data registers and free (`|+⟩`) Hadamard ancillas for a parallel
layout. -/
private def ParallelLayout.domEmb {N witOff W S Q : ℕ} {regOff hAncOff sc0 : Fin Q → ℕ}
    (L : ParallelLayout N witOff W S Q regOff hAncOff sc0) (freeS : Finset (Fin S)) :
    (Fin Q × Fin W) ⊕ (Fin Q × {j : Fin S // j ∈ freeS}) ↪ Fin N :=
  ⟨fun x => match x with
    | .inl (q, i) => ⟨regOff q + i.val, by have := (L.layout q).reg_end; omega⟩
    | .inr (q, j) => ⟨hAncOff q + j.val.val, by have := (L.layout q).hAnc_end; omega⟩, by
    rintro (⟨q₁, i₁⟩ | ⟨q₁, j₁⟩) (⟨q₂, i₂⟩ | ⟨q₂, j₂⟩) h
    · have hv : regOff q₁ + i₁.val = regOff q₂ + i₂.val := congrArg Fin.val h
      by_cases hq : q₁ = q₂
      · subst hq
        exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (Nat.add_left_cancel hv)))
      · exact absurd hv (L.reg_disj_reg q₁ q₂ hq i₁.val i₁.isLt i₂.val i₂.isLt)
    · exact absurd (congrArg Fin.val h) (L.reg_disj_hAnc q₁ q₂ i₁.isLt j₂.val.isLt)
    · exact absurd (congrArg Fin.val h).symm (L.reg_disj_hAnc q₂ q₁ i₂.isLt j₁.val.isLt)
    · have hv : hAncOff q₁ + j₁.val.val = hAncOff q₂ + j₂.val.val := congrArg Fin.val h
      by_cases hq : q₁ = q₂
      · subst hq
        exact congrArg Sum.inr
          (Prod.ext rfl (Subtype.ext (Fin.ext (Nat.add_left_cancel hv))))
      · exact absurd hv (L.hAnc_disj_hAnc q₁ q₂ hq j₁.val.val j₁.val.isLt j₂.val.val j₂.val.isLt)⟩

/-- Equivalence between the support condition of `eval_parallel_codes_ket_apply` and `AgreeOff`
outside `ParallelLayout.domEmb`. -/
private theorem ParallelLayout.agreeOff_domEmb_iff {N witOff W S Q : ℕ}
    {regOff hAncOff sc0 : Fin Q → ℕ}
    (L : ParallelLayout N witOff W S Q regOff hAncOff sc0)
    (bits : List Bool) (X Y : Fin N → Bool)
    (hXhAnc : ∀ q : Fin Q, ∀ j < S, readBit X (hAncOff q + j) = false) :
    ((∀ p : Fin N, (∀ q : Fin Q, ∀ i < W, p.val ≠ regOff q + i) →
        (∀ q : Fin Q, ∀ j < S, p.val ≠ hAncOff q + j) → Y p = X p) ∧
      (∀ q : Fin Q, ∀ j < S, isActiveH W bits j = true →
        readBit Y (hAncOff q + j) = false)) ↔
      AgreeOff (L.domEmb (Finset.univ.filter fun j : Fin S => !isActiveH W bits j.val)) Y X := by
  constructor
  · rintro ⟨hoff, hact⟩ p hp
    by_cases hh : ∃ q : Fin Q, ∃ j < S, p.val = hAncOff q + j
    · obtain ⟨q, j, hj, hpj⟩ := hh
      have hact_j : isActiveH W bits j = true := by
        by_contra hf
        exact hp (.inr (q, ⟨⟨j, hj⟩, by simp [Bool.eq_false_iff.mpr hf]⟩))
          (Fin.ext hpj.symm)
      have hy := hact q j hj hact_j
      have hx := hXhAnc q j hj
      rw [← hpj] at hy hx
      rw [readBit_of_lt Y p.isLt] at hy
      rw [readBit_of_lt X p.isLt] at hx
      exact hy.trans hx.symm
    · push Not at hh
      exact hoff p (fun q i hi h => hp (.inl (q, ⟨i, hi⟩)) (Fin.ext h.symm)) hh
  · intro hA
    refine ⟨fun p hr hh => hA p fun x hx => ?_, fun q j hj ha => ?_⟩
    · rcases x with ⟨q, i⟩ | ⟨q, j⟩
      · exact hr q i.val i.isLt (congrArg Fin.val hx).symm
      · exact hh q j.val.val j.val.isLt (congrArg Fin.val hx).symm
    · have hpN : hAncOff q + j < N := by have := (L.layout q).hAnc_end; omega
      rw [readBit_of_lt Y hpN, hA ⟨hAncOff q + j, hpN⟩ fun x hx => ?_, ← readBit_of_lt X hpN,
        hXhAnc q j hj]
      rcases x with ⟨q', i⟩ | ⟨q', ⟨j', hj'⟩⟩
      · exact L.reg_disj_hAnc q' q i.isLt hj (congrArg Fin.val hx)
      · have hv : hAncOff q' + j'.val = hAncOff q + j := congrArg Fin.val hx
        by_cases hqq : q' = q
        · subst hqq
          have hjj : j'.val = j := Nat.add_left_cancel hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hjj, ha,
            Bool.not_true, Bool.false_eq_true] at hj'
        · exact L.hAnc_disj_hAnc q' q hqq j'.val j'.isLt j hj hv

/-- Single-copy probability of qubit `0` measuring `b` on a circuit run. -/
private theorem sum_filter_norm_run_sq {W : ℕ} (hW : 0 < W) (C : Circuit W)
    (x : Fin W → Bool) (b : Bool) :
    ∑ z ∈ Finset.univ.filter (fun z : Fin W → Bool => z ⟨0, hW⟩ = b),
      ‖(Circuit.run C x).ofLp z‖ ^ 2 =
      if b then measureProb (Circuit.run C x) (accepting W)
      else 1 - measureProb (Circuit.run C x) (accepting W) := by
  have hone : ∑ z : Fin W → Bool, ‖(Circuit.run C x).ofLp z‖ ^ 2 = 1 := by
    rw [← measureProb, measureProb_univ, Circuit.norm_run, one_pow]
  have htrue : ∑ z ∈ Finset.univ.filter (fun z : Fin W → Bool => z ⟨0, hW⟩ = true),
      ‖(Circuit.run C x).ofLp z‖ ^ 2 = measureProb (Circuit.run C x) (accepting W) := by
    unfold measureProb
    congr 1
    ext z
    simp [mem_accepting hW]
  cases b
  · rw [ite_eq_right Bool.false_ne_true, ← hone, ← htrue,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Fin W → Bool => z ⟨0, hW⟩ = true)]
    simp
  · simpa using htrue

/-- **Exact parallel multi-copy measurement distribution** for `Q` copies of `Universal.codes`
running on pairwise-disjoint `(regOff q, hAncOff q, sc0 q)` blocks with a shared read-only
witness `witOff`, followed by a classical postprocessing circuit `post` whose output on qubit `0`
depends only on the `Q` answer qubits `regOff q`. -/
theorem measureProb_parallel_codes_post {N witOff W S Q : ℕ}
    {regOff hAncOff sc0 : Fin Q → ℕ}
    (hW : 0 < W)
    (L : ParallelLayout N witOff W S Q regOff hAncOff sc0)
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
        have := (L.layout q).reg_end; omega⟩) = true)) :
    measureProb (Circuit.eval (Circuit.ofCodes N
      (((List.finRange Q).flatMap fun q =>
        codes witOff (regOff q) (hAncOff q) (sc0 q) W S) ++ post)) (ket X)) (accepting N) =
      ∑ b : Fin Q → Bool, (if P b then (1 : ℝ) else 0) *
        ∏ q : Fin Q, if b q then
          measureProb (Circuit.run (Circuit.ofCodes W (decodeCircuit W S bits))
            (X ∘ blockEmb (regOff q) (L.layout q).reg_end)) (accepting W)
        else
          1 - measureProb (Circuit.run (Circuit.ofCodes W (decodeCircuit W S bits))
            (X ∘ blockEmb (regOff q) (L.layout q).reg_end)) (accepting W) := by
  classical
  set C := Circuit.ofCodes W (decodeCircuit W S bits)
  let sC : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ plusCount W bits S
  have hfull := eval_parallel_codes_ket_apply L hv X hXwit hXhAnc hXsc
  rw [Circuit.ofCodes_append, Circuit.eval_append, Circuit.measureProb_eval_ofCodes hpost]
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
  let domEmb := L.domEmb freeS
  have hcond_agree (Y : Fin N → Bool) := L.agreeOff_domEmb_iff bits X Y hXhAnc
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
        (if P (fun q => Y ⟨regOff q, by have := (L.layout q).reg_end; omega⟩) then (1 : ℝ) else 0) *
          (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q *
          ∏ q : Fin Q, ‖(Circuit.run C (X ∘ blockEmb (regOff q) (L.layout q).reg_end)).ofLp
            (Y ∘ blockEmb (regOff q) (L.layout q).reg_end)‖ ^ 2
      else 0 := by
    rw [hfull Y]
    by_cases hA : AgreeOff domEmb Y X
    · rw [ite_eq_left ((hcond_agree Y).2 hA), ite_eq_left hA,
        if_congr (hP Y ((hcond_agree Y).2 hA).1) rfl rfl]
      have hprod : ‖sC ^ Q * ∏ q : Fin Q,
          (Circuit.run C (X ∘ blockEmb (regOff q) (L.layout q).reg_end)).ofLp
            (Y ∘ blockEmb (regOff q) (L.layout q).reg_end)‖ ^ 2 =
          (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q *
          ∏ q : Fin Q, ‖(Circuit.run C (X ∘ blockEmb (regOff q) (L.layout q).reg_end)).ofLp
            (Y ∘ blockEmb (regOff q) (L.layout q).reg_end)‖ ^ 2 := by
        rw [norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm Q 2, pow_mul, hnorm_sC,
          norm_prod, ← Finset.prod_pow]
      change (if P _ = true then ‖sC ^ Q * ∏ q : Fin Q,
          (Circuit.run C (X ∘ blockEmb (regOff q) (L.layout q).reg_end)).ofLp
            (Y ∘ blockEmb (regOff q) (L.layout q).reg_end)‖ ^ 2 else 0) = _
      rw [hprod]
      split_ifs <;> ring
    · rw [ite_eq_right (mt (hcond_agree Y).1 hA), ite_eq_right hA]
      simp
  simp_rw [hterm_Y]
  have hcomp_sum := sum_agreeOff_comp domEmb X fun z =>
    (if P (fun q => z (.inl (q, ⟨0, hW⟩))) then (1 : ℝ) else 0) *
      (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q *
      ∏ q : Fin Q, ‖(Circuit.run C (X ∘ blockEmb (regOff q) (L.layout q).reg_end)).ofLp
        (fun i => z (.inl (q, i)))‖ ^ 2
  have hmatch :
      (∑ Y : Fin N → Bool, if AgreeOff domEmb Y X then
      (if P (fun q => Y ⟨regOff q, by have := (L.layout q).reg_end; omega⟩) then (1 : ℝ) else 0) *
            (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q *
            ∏ q : Fin Q, ‖(Circuit.run C (X ∘ blockEmb (regOff q) (L.layout q).reg_end)).ofLp
              (Y ∘ blockEmb (regOff q) (L.layout q).reg_end)‖ ^ 2
        else 0) =
      ∑ z : ((Fin Q × Fin W) ⊕ (Fin Q × {j : Fin S // j ∈ freeS})) → Bool,
        (if P (fun q => z (.inl (q, ⟨0, hW⟩))) then (1 : ℝ) else 0) *
          (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q *
          ∏ q : Fin Q, ‖(Circuit.run C (X ∘ blockEmb (regOff q) (L.layout q).reg_end)).ofLp
            (fun i => z (.inl (q, i)))‖ ^ 2 := by
    refine (Finset.sum_congr rfl fun Y _ => if_congr Iff.rfl ?_ rfl).trans hcomp_sum
    have hq_eq : (fun q : Fin Q => Y ⟨regOff q, by have := (L.layout q).reg_end; omega⟩) =
        fun q => (Y ∘ domEmb) (.inl (q, ⟨0, hW⟩)) :=
      funext fun q => congrArg Y (Fin.ext (show regOff q = regOff q + 0 by omega))
    have hreg_eq (q : Fin Q) : Y ∘ blockEmb (regOff q) (L.layout q).reg_end =
        fun i => (Y ∘ domEmb) (.inl (q, i)) :=
      funext fun i => congrArg Y (Fin.ext (show i.val + regOff q = regOff q + i.val by omega))
    rw [hq_eq]
    congr 1
    exact Finset.prod_congr rfl fun q _ => by rw [hreg_eq q]
  rw [hmatch]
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
          ∏ q : Fin Q, ‖(Circuit.run C
            (X ∘ blockEmb (regOff q) (L.layout q).reg_end)).ofLp (u q)‖ ^ 2) =
      (if P (fun q => u q ⟨0, hW⟩) then (1 : ℝ) else 0) *
        ∏ q : Fin Q, ‖(Circuit.run C
          (X ∘ blockEmb (regOff q) (L.layout q).reg_end)).ofLp (u q)‖ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_anc]
    have hinv :
        ((2 : ℝ) ^ plusCount W bits S) ^ Q * (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
    calc ((2 : ℝ) ^ plusCount W bits S) ^ Q *
          ((if P (fun q => u q ⟨0, hW⟩) then (1 : ℝ) else 0) *
            (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q *
            ∏ q : Fin Q, ‖(Circuit.run C
              (X ∘ blockEmb (regOff q) (L.layout q).reg_end)).ofLp (u q)‖ ^ 2)
        = (if P (fun q => u q ⟨0, hW⟩) then (1 : ℝ) else 0) *
            (((2 : ℝ) ^ plusCount W bits S) ^ Q * (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q) *
            ∏ q : Fin Q,
              ‖(Circuit.run C (X ∘ blockEmb (regOff q) (L.layout q).reg_end)).ofLp (u q)‖ ^ 2 := by
            ring
      _ = _ := by rw [hinv, mul_one]
  simp only [eSplit, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply,
    Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.curry_symm_apply,
    Function.uncurry_apply_pair, hsum_anc]
  rw [← Finset.sum_fiberwise Finset.univ (fun u : Fin Q → Fin W → Bool => fun q => u q ⟨0, hW⟩)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hfib : Finset.univ.filter (fun u : Fin Q → Fin W → Bool => (fun q => u q ⟨0, hW⟩) = b) =
      Fintype.piFinset fun q => Finset.univ.filter fun z : Fin W → Bool => z ⟨0, hW⟩ = b q := by
    ext u
    simp [Fintype.mem_piFinset, funext_iff]
  rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2],
    ← Finset.mul_sum, hfib,
    ← Finset.prod_univ_sum
      (fun q : Fin Q => Finset.univ.filter fun z : Fin W → Bool => z ⟨0, hW⟩ = b q)
      (fun q z => ‖(Circuit.run C (X ∘ blockEmb (regOff q) (L.layout q).reg_end)).ofLp z‖ ^ 2)]
  congr 1
  exact Finset.prod_congr rfl fun q _ => sum_filter_norm_run_sq hW C _ (b q)

end Cslib.Quantum.Universal
