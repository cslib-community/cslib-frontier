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

private theorem slotWidth_zero_lt (W : ℕ) : 0 < slotWidth W := by
  unfold slotWidth
  omega

private theorem slotWidth_one_lt (W : ℕ) : 1 < slotWidth W := by
  unfold slotWidth
  omega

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

/-- Encoding a circuit into `S` slots produces `S * slotWidth W` bits. -/
@[simp] theorem length_encodeCircuit (W S : ℕ) (gs : List GateCode) :
    (encodeCircuit W S gs).length = S * slotWidth W := by
  unfold encodeCircuit
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => slotWidth W)
    (fun j _ => length_encodeSlot W gs[j]?)]
  simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]

private theorem listRow_encodeCircuit {W S j : ℕ} (gs : List GateCode) (hj : j < S) :
    BitString.listRow (slotWidth W) j (encodeCircuit W S gs) = encodeSlot W gs[j]? := by
  have h := BitString.listRow_flatMap_append (fun i => encodeSlot W gs[i]?) (List.range S)
    (fun i _ => length_encodeSlot W _) [] j (by simpa using hj)
  simpa only [encodeCircuit, List.append_nil, List.getElem_range] using h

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

/-- Encoding a well-formed circuit into `S` slots yields a valid circuit description. -/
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
  have hcl {t : ℕ} {l2 l3 : List Bool} (ht : t < W) (h2 : l2.length = W) (h3 : l3.length = W) :
      decodeSlot W ([true, false] ++ oneHot W t ++ l2 ++ l3) =
        some (false, t, ((List.range W).filter fun i => l2.getD i false) ++
          ((List.range W).filter fun i => l3.getD i false)) := by
    obtain ⟨hb0, hb1, hd1, hd2, hd3⟩ := slot_parts_drop_take true false (length_oneHot W t) h2 h3
    simp only [decodeSlot, hb0, hb1, hd1, hd2, hd3, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      find?_oneHot ht, Option.getD_some]
  match g, hg with
  | (true, t, []), ⟨ht, _⟩ =>
    obtain ⟨hb0, hb1, hd1, -, -⟩ := slot_parts_drop_take true true (length_oneHot W t)
      (List.length_replicate (n := W)) (List.length_replicate (n := W))
    unfold decodeSlot encodeSlot
    rw [hb0, hb1, hd1]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, find?_oneHot ht, Option.getD_some]
  | (true, _, _ :: _), ⟨_, hne⟩ => exact absurd hne (List.cons_ne_nil _ _)
  | (false, t, []), ⟨_, _, hlt⟩ =>
    rw [encodeSlot, hcl (hlt t (by simp)) List.length_replicate List.length_replicate,
      filter_replicate_false, List.append_nil]
  | (false, t, [c₁]), ⟨_, _, hlt⟩ =>
    rw [encodeSlot, hcl (hlt t (by simp)) (length_oneHot W c₁) List.length_replicate,
      filter_oneHot (hlt c₁ (by simp)), filter_replicate_false, List.append_nil]
  | (false, t, [c₁, c₂]), ⟨_, _, hlt⟩ =>
    rw [encodeSlot, hcl (hlt t (by simp)) (length_oneHot W c₁) (length_oneHot W c₂),
      filter_oneHot (hlt c₁ (by simp)), filter_oneHot (hlt c₂ (by simp)), List.singleton_append]
  | (false, _, _ :: _ :: _ :: _), ⟨hlen, _, _⟩ => simp at hlen

private theorem decodeSlot_encodeSlot_none (W : ℕ) : decodeSlot W (encodeSlot W none) = none := by
  simp only [decodeSlot, encodeSlot, getD_replicate_false, Bool.not_false, ↓reduceIte]

/-- Decoding an encoded well-formed circuit of length `≤ S` recovers `gs` verbatim. -/
theorem decodeCircuit_encodeCircuit {W S : ℕ} {gs : List GateCode}
    (hlen : gs.length ≤ S) (hgs : ∀ g ∈ gs, g.WellFormed W) :
    decodeCircuit W S (encodeCircuit W S gs) = gs := by
  have hmap : decodeCircuit W S (encodeCircuit W S gs) = (List.range S).filterMap (gs[·]?) := by
    refine List.filterMap_congr rfl fun j hj => ?_
    rw [listRow_encodeCircuit gs (List.mem_range.mp hj)]
    cases h : gs[j]? with
    | none => exact decodeSlot_encodeSlot_none W
    | some g => exact decodeSlot_encodeSlot_some (hgs g (List.mem_of_getElem? h))
  have htail : ((List.range (S - gs.length)).map (gs.length + ·)).filterMap (gs[·]?) = [] :=
    List.filterMap_eq_nil_iff.mpr fun x hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact List.getElem?_eq_none (by omega)
  rw [hmap, show S = gs.length + (S - gs.length) by omega, List.range_add, List.filterMap_append,
    htail, List.append_nil,
    show List.range gs.length = (List.finRange gs.length).map Fin.val from
      List.ext_getElem (by simp) fun i _ _ => by simp,
    List.filterMap_map,
    show (List.finRange gs.length).filterMap ((fun x => gs[x]?) ∘ Fin.val) =
        (List.finRange gs.length).filterMap (some ∘ fun i : Fin gs.length => gs[i.val]) from
      List.filterMap_congr rfl fun i _ => List.getElem?_eq_getElem i.isLt,
    ← List.filterMap_map, List.filterMap_some]
  exact List.ext_getElem (by simp) fun i _ _ => by simp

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
  have hlen_m (m : ℕ) (hm : m ≤ 2) : ((bits.drop (2 + m * W)).take W).length = W := by
    rw [List.length_take, List.length_drop, hlen, slotWidth]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le (by nlinarith))
  have hgetD (off i : ℕ) (hi : i < W) :
      ((bits.drop off).take W).getD i false = bits.getD (off + i) false := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  have htgt_len : ((bits.drop 2).take W).length = W := by simpa using hlen_m 0 (by omega)
  by_cases hact : bits.getD 0 false = true
  · simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
    by_cases hisH : bits.getD 1 false = true
    · simp only [hisH, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨t, htW, ht_spec⟩ := exists_unique_of_count_eq_one htgt_len hbody.1.1
      refine .hadamard t htW hact hisH (fun i hi => (hgetD 2 i hi).symm.trans (ht_spec i hi)) ?_
      simp only [decodeSlot, hact, hisH, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        find?_range_eq_some htW ht_spec, Option.getD_some]
    · have hisHf : bits.getD 1 false = false := Bool.eq_false_iff.mpr hisH
      have hc1_len : ((bits.drop (2 + W)).take W).length = W := by simpa using hlen_m 1 (by omega)
      simp only [hisHf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_range] at hbody
      obtain ⟨⟨⟨ht1, hc11⟩, hc21⟩, hdisj⟩ := hbody
      obtain ⟨t, htW, ht_spec⟩ := exists_unique_of_count_eq_one htgt_len ht1
      set L1 := (List.range W).filter fun i => ((bits.drop (2 + W)).take W).getD i false
      set L2 := (List.range W).filter fun i => ((bits.drop (2 + 2 * W)).take W).getD i false
      have ht_true : ((bits.drop 2).take W).getD t false = true := by simpa using ht_spec t htW
      have hc_t := (hdisj t htW).1
      simp only [ht_true, Bool.true_and, Bool.not_eq_true', hgetD (2 + W) t htW,
        hgetD (2 + 2 * W) t htW] at hc_t
      have hcs_mem (c : ℕ) : c ∈ L1 ++ L2 ↔ c < W ∧
          (bits.getD (2 + W + c) false = true ∨ bits.getD (2 + 2 * W + c) false = true) := by
        by_cases hcW : c < W
        · simp only [L1, L2, List.mem_append, List.mem_filter, List.mem_range, hcW, true_and,
            hgetD (2 + W) c hcW, hgetD (2 + 2 * W) c hcW]
        · simp [L1, L2, hcW]
      have hwf : GateCode.WellFormed W (false, t, L1 ++ L2) :=
        ⟨List.length_append ▸ Nat.add_le_add ((length_filter_range_eq_count hc1_len).symm ▸ hc11)
            ((length_filter_range_eq_count (hlen_m 2 le_rfl)).symm ▸ hc21),
          List.nodup_cons.mpr ⟨fun hm => ((hcs_mem t).mp hm).2.elim
            (fun h => Bool.false_ne_true (hc_t.1.symm.trans h))
            (fun h => Bool.false_ne_true (hc_t.2.symm.trans h)),
            List.nodup_append.mpr ⟨List.nodup_range.filter _, List.nodup_range.filter _,
              fun a ha b hb hab => by
                subst hab
                rw [List.mem_filter, List.mem_range] at ha hb
                exact Bool.false_ne_true (by simpa only [ha.2, hb.2, Bool.and_self,
                  Bool.not_true] using (hdisj a ha.1).2)⟩⟩,
          fun i hi => (List.mem_cons.mp hi).elim (· ▸ htW) fun h => ((hcs_mem i).mp h).1⟩
      refine .classical t htW (L1 ++ L2) hact hisHf
        (fun i hi => (hgetD 2 i hi).symm.trans (ht_spec i hi))
        (fun i hi j hj h1 h2 => unique_of_count_le_one hc1_len hc11 i hi j hj
          ((hgetD _ i hi).trans h1) ((hgetD _ j hj).trans h2))
        (fun i hi j hj h1 h2 => unique_of_count_le_one (hlen_m 2 le_rfl) hc21 i hi j hj
          ((hgetD _ i hi).trans h1) ((hgetD _ j hj).trans h2))
        hc_t.1 hc_t.2 hcs_mem hwf (by
          simp only [decodeSlot, hact, hisHf, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            find?_range_eq_some htW ht_spec, Option.getD_some, L1, L2])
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

/-- Disjoint wire layout for `Q` parallel universal circuits sharing a read-only witness block
`witOff` on `N` qubits. Data registers `regOff q` and Hadamard ancillas `hAncOff q` are pairwise
disjoint across copies and disjoint from all scratch blocks `sc0 q'`; scratch blocks `sc0 q` may
overlap or be reused across sequentially composed copies because every slot uncomputes scratch back
to `0`. -/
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

private theorem Layout.wit_lt {N witOff regOff hAncOff sc0 W S : ℕ}
    (L : Layout N witOff regOff hAncOff sc0 W S) {i : ℕ} (hi : i < S * slotWidth W) :
    witOff + i < N :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi witOff) L.wit_end

private theorem Layout.reg_lt {N witOff regOff hAncOff sc0 W S : ℕ}
    (L : Layout N witOff regOff hAncOff sc0 W S) {i : ℕ} (hi : i < W) : regOff + i < N :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi regOff) L.reg_end

private theorem Layout.hAnc_lt {N witOff regOff hAncOff sc0 W S : ℕ}
    (L : Layout N witOff regOff hAncOff sc0 W S) {j : ℕ} (hj : j < S) : hAncOff + j < N :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj hAncOff) L.hAnc_end

private theorem Layout.sc_lt {N witOff regOff hAncOff sc0 W S : ℕ}
    (L : Layout N witOff regOff hAncOff sc0 W S) {k : ℕ} (hk : k < 5) : sc0 + k < N :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk sc0) L.sc_end

private theorem isClassical_swapLayerCodes {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W) :
    IsClassical N (swapLayerCodes slotOff regOff hAnc sc0 W) := by
  have hsc0 : sc0 < N := L.sc_lt (k := 0) (by omega)
  have hsc1 : sc0 + 1 < N := L.sc_lt (by omega)
  have hs0 : slotOff < N := L.slot_lt (slotWidth_zero_lt W)
  have hs1 : slotOff + 1 < N := L.slot_lt (slotWidth_one_lt W)
  have hsc0_s0 : sc0 ≠ slotOff := fun h =>
    L.slot_disj_sc 0 (slotWidth_zero_lt W) 0 (by omega) (by omega)
  have hsc0_s1 : sc0 ≠ slotOff + 1 := fun h =>
    L.slot_disj_sc 1 (slotWidth_one_lt W) 0 (by omega) (by omega)
  have htop : IsClassical N [(false, sc0, [slotOff, slotOff + 1])] := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact ⟨rfl, by simp [WellFormed, hsc0, hs0, hs1, hsc0_s0, hsc0_s1]⟩
  refine IsClassical.append.mpr
    ⟨IsClassical.append.mpr ⟨htop, IsClassical.flatMap fun i hi => ?_⟩, htop⟩
  have hiW : i < W := List.mem_range.mp hi
  have hswi : 2 + i < slotWidth W := by simpa using slotWidth_block_lt (m := 0) (by omega) hiW
  have hti : slotOff + 2 + i < N := Nat.add_assoc slotOff 2 i ▸ L.slot_lt hswi
  have h1 : sc0 + 1 ≠ slotOff + 2 + i := fun h =>
    L.slot_disj_sc (2 + i) hswi 1 (by omega) (by omega)
  have h2 : sc0 ≠ slotOff + 2 + i := fun h =>
    L.slot_disj_sc (2 + i) hswi 0 (by omega) (by omega)
  have htof : IsClassical N [(false, sc0 + 1, [sc0, slotOff + 2 + i])] := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact ⟨rfl, by simp [WellFormed, hsc1, hsc0, hti, h1, h2]⟩
  exact IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨htof, isClassical_fredkinCodes hsc1
    (L.reg_lt hiW) L.hAnc_lt (fun h => L.reg_disj_sc i hiW 1 (by omega) h.symm)
    (fun h => L.hAnc_disj_sc 1 (by omega) h.symm) (L.reg_disj_hAnc i hiW)⟩, htof⟩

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
  have hsc0 : sc0 < N := L.sc_lt (k := 0) (by omega)
  have hs0 : slotOff < N := L.slot_lt (slotWidth_zero_lt W)
  have hs1 : slotOff + 1 < N := L.slot_lt (slotWidth_one_lt W)
  have hsc0_s0 : sc0 ≠ slotOff := fun h =>
    L.slot_disj_sc 0 (slotWidth_zero_lt W) 0 (by omega) (by omega)
  have hsc0_s1 : sc0 ≠ slotOff + 1 := fun h =>
    L.slot_disj_sc 1 (slotWidth_one_lt W) 0 (by omega) (by omega)
  have h1 : IsClassical N [(false, sc0, [slotOff]), (false, sc0, [slotOff, slotOff + 1])] := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨rfl, ⟨by simp, by simp [hsc0_s0], by simp [hsc0, hs0]⟩⟩
    · exact ⟨rfl, ⟨by simp, by simp [hsc0_s0, hsc0_s1], by simp [hsc0, hs0, hs1]⟩⟩
  have hchk (m : ℕ) (hm2 : m ≤ 2) :
      IsClassical N (ctrlCheckCodes (slotOff + 2 + m * W) regOff (sc0 + m) W) :=
    isClassical_ctrlCheckCodes
      (Nat.le_trans (by unfold slotWidth; nlinarith) L.slot_end)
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
  have hswi : 2 + i < slotWidth W := by simpa using slotWidth_block_lt (m := 0) (by omega) hiW
  have hti : slotOff + 2 + i < N := Nat.add_assoc slotOff 2 i ▸ L.slot_lt hswi
  have h1 : regOff + i ≠ sc0 + 4 := L.reg_disj_sc i hiW 4 (by omega)
  have h2 : regOff + i ≠ slotOff + 2 + i := fun h =>
    L.slot_disj_reg (2 + i) hswi i hiW (by omega)
  have h3 : sc0 + 4 ≠ slotOff + 2 + i := fun h =>
    L.slot_disj_sc (2 + i) hswi 4 (by omega) (by omega)
  exact ⟨rfl, ⟨by simp, by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    exact ⟨⟨h1, h2⟩, h3⟩, by simp [L.reg_lt hiW, L.sc_lt (k := 4) (by omega), hti]⟩⟩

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

/-- Every gate in `Universal.codes` is well formed on `N` qubits under a valid `Layout`. -/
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

/-- `validCircuit` is computable in polynomial time with `W` and `S` encoded in unary. -/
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

/-- `Universal.codes` is constructible in polynomial time with all wire parameters in unary. -/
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
    simp only [ctrlCheckCodes, List.mem_cons, List.mem_flatMap, List.mem_range,
      List.not_mem_nil, or_false] at hg hg'
    have htg : target g = dst := by rcases hg with rfl | ⟨_, _, rfl | rfl⟩ <;> rfl
    rcases hg' with rfl | ⟨i, hi, rfl | rfl⟩ <;> simp [htg] at hmem
    · exact hmem.elim (fun h => hcd i hi h.symm) (fun h => hrd i hi h.symm)
    · exact hcd i hi hmem.symm
  rw [readBit_classicalRun_of_forall_notMem hcl hread X dst]
  simp only [ctrlCheckCodes, List.foldl_cons, List.foldl_nil, target_mk, controls_mk, decide_true,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, hXdst, Bool.false_xor,
    List.foldl_flatMap]
  rw [List.foldl_ext _ (fun b i => b ^^ (readBit X (ctrlOff + i) && !readBit X (regOff + i))) _
    fun b i _ => by cases b <;> cases readBit X (ctrlOff + i) <;> cases readBit X (regOff + i) <;>
      rfl]
  by_cases hex : ∃ i₀ < W, readBit X (ctrlOff + i₀) = true
  · obtain ⟨i₀, hi₀, hc₀⟩ := hex
    rw [foldl_xor_range W i₀ _ true fun i hi hne => by
      simp [Bool.eq_false_iff.mpr fun h => hne (huniq i hi i₀ hi₀ h hc₀)]]
    simp only [hi₀, decide_true, hc₀, Bool.true_and, Bool.true_xor, Bool.not_not]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact ⟨fun hr i hi hc => (huniq i hi i₀ hi₀ hc hc₀) ▸ hr, fun hall => hall i₀ hi₀ hc₀⟩
  · push Not at hex
    rw [foldl_xor_range W W _ true fun i hi _ => by simp [Bool.eq_false_iff.mpr (hex i hi)]]
    simpa using (decide_eq_true fun i hi hc => absurd hc (hex i hi)).symm

/-- Action of a single `i`-iteration inside `swapLayerCodes`. -/
private theorem classicalRun_swapLayer_iter {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W) {i : ℕ} (hi : i < W)
    (X : Fin N → Bool) (hXsc1 : readBit X (sc0 + 1) = false) :
    classicalRun ([(false, sc0 + 1, [sc0, slotOff + 2 + i])] ++
        fredkinCodes (sc0 + 1) (regOff + i) hAnc ++
        [(false, sc0 + 1, [sc0, slotOff + 2 + i])]) X =
      if readBit X sc0 && readBit X (slotOff + 2 + i) then
        X ∘ Equiv.swap ⟨regOff + i, L.reg_lt hi⟩ ⟨hAnc, L.hAnc_lt⟩
      else X := by
  have hsc1 : sc0 + 1 < N := L.sc_lt (by omega)
  have hswi : 2 + i < slotWidth W := by simpa using slotWidth_block_lt (m := 0) (by omega) hi
  let g : GateCode := (false, sc0 + 1, [sc0, slotOff + 2 + i])
  have hg_inv : target g ∉ controls g := by
    simp only [g, target_mk, controls_mk, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨by omega, fun h => L.slot_disj_sc (2 + i) hswi 1 (by omega) (by omega)⟩
  rw [classicalRun_append, classicalRun_append, classicalRun_cons, classicalRun_nil,
    classicalRun_cons, classicalRun_nil]
  set Y := classicalStep g X
  have hYsc1 : Y ⟨sc0 + 1, hsc1⟩ = (readBit X sc0 && readBit X (slotOff + 2 + i)) := by
    rw [← readBit_fin Y, readBit_classicalStep]
    simp [g, hsc1, hXsc1]
  have hfred := classicalRun_fredkinCodes (c := ⟨sc0 + 1, hsc1⟩) (a := ⟨regOff + i, L.reg_lt hi⟩)
    (b := ⟨hAnc, L.hAnc_lt⟩) (fun h => L.hAnc_disj_sc 1 (by omega) (congrArg Fin.val h).symm)
    (Fin.ne_of_val_ne (L.reg_disj_hAnc i hi)) Y
  rw [hfred, hYsc1]
  split_ifs with hcond
  · rw [classicalStep_comp_swap_of_avoid
      (fun h => L.reg_disj_sc i hi 1 (by omega) h.symm)
      (fun h => L.hAnc_disj_sc 1 (by omega) h.symm)
      (by
        simp only [controls_mk, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨by simpa using L.reg_disj_sc i hi 0 (by omega),
          fun h => L.slot_disj_reg (2 + i) hswi i hi (by omega)⟩)
      (by
        simp only [controls_mk, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨by simpa using L.hAnc_disj_sc 0 (by omega),
          fun h => L.slot_disj_hAnc (2 + i) hswi (by omega)⟩),
      classicalStep_classicalStep hg_inv]
  · exact classicalStep_classicalStep hg_inv X

/-- Action of `swapLayerCodes` on a basis state matching a valid gate slot with zero scratch. -/
private theorem classicalRun_swapLayer {N slotOff regOff hAnc sc0 W : ℕ}
    (L : SlotLayout N slotOff regOff hAnc sc0 W)
    {bits : List Bool} (hv : validSlot W bits = true)
    (X : Fin N → Bool)
    (hXslot : ∀ i < slotWidth W, readBit X (slotOff + i) = bits.getD i false)
    (hXsc : ∀ k < 5, readBit X (sc0 + k) = false) :
    classicalRun (swapLayerCodes slotOff regOff hAnc sc0 W) X =
      match decodeSlot W bits with
      | some (true, t, []) =>
        if ht : t < W then X ∘ Equiv.swap ⟨regOff + t, L.reg_lt ht⟩ ⟨hAnc, L.hAnc_lt⟩ else X
      | _ => X := by
  have hsc0 : sc0 < N := L.sc_lt (k := 0) (by omega)
  let g0 : GateCode := (false, sc0, [slotOff, slotOff + 1])
  have hg0_inv : target g0 ∉ controls g0 := by
    simp only [g0, target_mk, controls_mk, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => L.slot_disj_sc 0 (slotWidth_zero_lt W) 0 (by omega) (by omega),
      fun h => L.slot_disj_sc 1 (slotWidth_one_lt W) 0 (by omega) (by omega)⟩
  rw [swapLayerCodes, classicalRun_append, classicalRun_append]
  set Y0 := classicalStep g0 X
  change classicalRun [g0] (classicalRun _ Y0) = _
  have hY0 (q : ℕ) : readBit Y0 q =
      if q = sc0 then bits.getD 0 false && bits.getD 1 false else readBit X q := by
    simp only [Y0, g0, readBit_classicalStep, target_mk, controls_mk, List.all_cons, List.all_nil,
      Bool.and_true, hsc0, and_true, show readBit X slotOff = bits.getD 0 false by
        simpa using hXslot 0 (slotWidth_zero_lt W), hXslot 1 (slotWidth_one_lt W)]
    by_cases hq : q = sc0
    · subst hq
      simpa using congrArg (· ^^ _) (hXsc 0 (by omega))
    · simp [hq]
  have hnoop (hfalse : (bits.getD 0 false && bits.getD 1 false) = false) :
      classicalRun [g0] (classicalRun ((List.range W).flatMap fun i =>
        [(false, sc0 + 1, [sc0, slotOff + 2 + i])] ++ fredkinCodes (sc0 + 1) (regOff + i) hAnc ++
          [(false, sc0 + 1, [sc0, slotOff + 2 + i])]) Y0) = X := by
    have hY0_eq : Y0 = X := funext_readBit fun q => by
      rw [hY0 q, hfalse]
      split_ifs with hq
      · exact (hq ▸ hXsc 0 (by omega)).symm
      · rfl
    have hloop : ∀ l : List ℕ, (∀ i ∈ l, i < W) → l.foldl (fun Y i => classicalRun
        ([(false, sc0 + 1, [sc0, slotOff + 2 + i])] ++ fredkinCodes (sc0 + 1) (regOff + i) hAnc ++
          [(false, sc0 + 1, [sc0, slotOff + 2 + i])]) Y) X = X := fun l hl => by
      induction l with
      | nil => rfl
      | cons i l ih =>
        rw [List.foldl_cons, classicalRun_swapLayer_iter L (hl i List.mem_cons_self) X
          (hXsc 1 (by omega)), show readBit X sc0 = false by simpa using hXsc 0 (by omega),
          Bool.false_and, ite_eq_right Bool.false_ne_true]
        exact ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    rw [hY0_eq, classicalRun_flatMap, hloop (List.range W) (fun _ h => List.mem_range.mp h)]
    exact hY0_eq
  cases validSlot_view hv with
  | inactive h0 _ hdec => exact hdec ▸ hnoop (by rw [h0, Bool.false_and])
  | hadamard t htW h0 h1 htgt hdec =>
    rw [hdec]
    dsimp only
    rw [dite_eq_left htW, classicalRun_flatMap]
    have hY0_sc0 : readBit Y0 sc0 = true :=
      (hY0 sc0).trans (by simp only [↓reduceIte, h0, h1, Bool.and_self])
    have hY0_sc1 : readBit Y0 (sc0 + 1) = false :=
      (hY0 _).trans ((ite_eq_right (by omega)).trans (hXsc 1 (by omega)))
    have hY0_slot (i : ℕ) (hi : i < W) : readBit Y0 (slotOff + 2 + i) = decide (i = t) := by
      have hswi : 2 + i < slotWidth W := by simpa using slotWidth_block_lt (m := 0) (by omega) hi
      rw [hY0, ite_eq_right (fun h => L.slot_disj_sc (2 + i) hswi 0 (by omega) (by omega)),
        Nat.add_assoc, hXslot _ hswi, htgt i hi]
    let e := Equiv.swap (⟨regOff + t, L.reg_lt htW⟩ : Fin N) ⟨hAnc, L.hAnc_lt⟩
    have hfold : ∀ k ≤ W, (List.range k).foldl (fun Y i => classicalRun
        ([(false, sc0 + 1, [sc0, slotOff + 2 + i])] ++ fredkinCodes (sc0 + 1) (regOff + i) hAnc ++
          [(false, sc0 + 1, [sc0, slotOff + 2 + i])]) Y) Y0 = if t < k then Y0 ∘ e else Y0 := by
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
          have hswk : 2 + k < slotWidth W := by
            simpa using slotWidth_block_lt (m := 0) (by omega) (by omega : k < W)
          rw [classicalRun_swapLayer_iter L (by omega) _
              ((readBit_comp_swap_of_ne (fun h => L.reg_disj_sc t htW 1 (by omega) h.symm)
                (fun h => L.hAnc_disj_sc 1 (by omega) h.symm) Y0).trans hY0_sc1),
            readBit_comp_swap_of_ne (p := slotOff + 2 + k)
              (Nat.add_assoc .. ▸ L.slot_disj_reg (2 + k) hswk t htW)
              (Nat.add_assoc .. ▸ L.slot_disj_hAnc (2 + k) hswk),
            hY0_slot k (by omega), decide_eq_false (by omega), Bool.and_false,
            ite_eq_right Bool.false_ne_true]
        · rw [ite_eq_right htk, classicalRun_swapLayer_iter L (by omega) Y0 hY0_sc1, hY0_sc0,
            hY0_slot k (by omega), Bool.true_and]
          by_cases hkeq : k = t
          · subst hkeq
            simp [e]
          · simp [hkeq, show ¬ t < k + 1 by omega]
    rw [hfold W le_rfl, ite_eq_left htW, classicalRun_cons, classicalRun_nil,
      classicalStep_comp_swap_of_avoid (fun h => L.reg_disj_sc t htW 0 (by omega) h.symm)
        (fun h => L.hAnc_disj_sc 0 (by omega) h.symm)
        (by
          simp only [g0, controls_mk, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h => L.slot_disj_reg 0 (slotWidth_zero_lt W) t htW (by omega),
            fun h => L.slot_disj_reg 1 (slotWidth_one_lt W) t htW (by omega)⟩)
        (by
          simp only [g0, controls_mk, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h => L.slot_disj_hAnc 0 (slotWidth_zero_lt W) (by omega),
            fun h => L.slot_disj_hAnc 1 (slotWidth_one_lt W) (by omega)⟩),
      classicalStep_classicalStep hg0_inv]
  | classical _ _ _ _ h1 _ _ _ _ _ _ _ hdec => exact hdec ▸ hnoop (by rw [h1, Bool.and_false])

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
  rw [classicalComputeCodes, classicalRun_append, classicalRun_append, classicalRun_append]
  set Z1 := classicalRun [(false, sc0, [slotOff]), (false, sc0, [slotOff, slotOff + 1])] Z
  set Z2 := classicalRun (ctrlCheckCodes (slotOff + 2 + W) regOff (sc0 + 1) W) Z1
  set Z3 := classicalRun (ctrlCheckCodes (slotOff + 2 + 2 * W) regOff (sc0 + 2) W) Z2
  set Z4 := classicalRun [(false, sc0 + 3, [sc0, sc0 + 1]),
    (false, sc0 + 4, [sc0 + 3, sc0 + 2])] Z3
  have hZ1 (q : ℕ) : readBit Z1 q =
      if q = sc0 then bits.getD 0 false && !bits.getD 1 false else readBit Z q := by
    simp only [Z1, classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
      controls_mk, List.all_cons, List.all_nil, Bool.and_true,
      show sc0 < N by simpa using L.sc_lt (k := 0) (by omega), and_true,
      show slotOff ≠ sc0 from fun h =>
        L.slot_disj_sc 0 (slotWidth_zero_lt W) 0 (by omega) (by omega),
      show slotOff + 1 ≠ sc0 from fun h =>
        L.slot_disj_sc 1 (slotWidth_one_lt W) 0 (by omega) (by omega),
      decide_false, Bool.false_and, Bool.xor_false,
      show readBit Z slotOff = bits.getD 0 false by simpa using hZslot 0 (slotWidth_zero_lt W),
      hZslot 1 (slotWidth_one_lt W)]
    by_cases hq : q = sc0
    · subst q
      simp only [↓reduceIte, decide_true, Bool.true_and,
        show readBit Z sc0 = false by simpa using hZsc 0 (by omega)]
      cases bits.getD 0 false <;> cases bits.getD 1 false <;> rfl
    · simp [hq]
  have hZ2_off := @readBit_classicalRun_ctrlCheck_ne N (slotOff + 2 + W) regOff (sc0 + 1) W Z1
  have hZ3_off := @readBit_classicalRun_ctrlCheck_ne N (slotOff + 2 + 2 * W) regOff (sc0 + 2) W Z2
  have hZ4_off (q : ℕ) (h3 : q ≠ sc0 + 3) (h4 : q ≠ sc0 + 4) : readBit Z4 q = readBit Z3 q := by
    simp [Z4, readBit_classicalStep, h3, h4]
  have hz3_sc (k : ℕ) (hk3 : 3 ≤ k) (hk5 : k < 5) : readBit Z3 (sc0 + k) = false := by
    rw [hZ3_off (by omega), hZ2_off (by omega), hZ1, ite_eq_right (by omega)]
    exact hZsc k hk5
  have hchk (m : ℕ) (hm2 : m ≤ 2) (S : Fin N → Bool)
      (hS_eq : ∀ q, (∀ k < m, q ≠ sc0 + k) → readBit S q = readBit Z q)
      (huniq : ∀ i < W, ∀ j < W, bits.getD (2 + m * W + i) false = true →
        bits.getD (2 + m * W + j) false = true → i = j) :
      readBit (classicalRun (ctrlCheckCodes (slotOff + 2 + m * W) regOff (sc0 + m) W) S)
        (sc0 + m) = decide (∀ i < W, bits.getD (2 + m * W + i) false = true →
          readBit Z (regOff + i) = true) := by
    have hSc (i : ℕ) (hi : i < W) :
        readBit S (slotOff + 2 + m * W + i) = bits.getD (2 + m * W + i) false := by
      have hlt := slotWidth_block_lt hm2 hi
      rw [hS_eq _ (fun k hk h => L.slot_disj_sc _ hlt k (by omega) (by omega)),
        show slotOff + 2 + m * W + i = slotOff + (2 + m * W + i) by omega, hZslot _ hlt]
    rw [readBit_classicalRun_ctrlCheck (Nat.le_trans (by unfold slotWidth; nlinarith) L.slot_end)
      L.reg_end (L.sc_lt (by omega))
      (fun i hi h => L.slot_disj_reg _ (slotWidth_block_lt hm2 hi) i hi (by omega))
      (fun i hi h => L.slot_disj_sc _ (slotWidth_block_lt hm2 hi) m (by omega) (by omega))
      (fun i hi => L.reg_disj_sc i hi m (by omega))
      S ((hS_eq _ fun k hk => by omega).trans (hZsc m (by omega)))
      (fun i hi j hj h1 h2 => huniq i hi j hj (hSc i hi ▸ h1) (hSc j hj ▸ h2))]
    exact decide_eq_decide.mpr (forall₂_congr fun i hi => by
      rw [hSc i hi, hS_eq _ fun k hk => L.reg_disj_sc i hi k (by omega)])
  refine ⟨fun q hq => by rw [hZ4_off q (hq 3 (by omega)) (hq 4 (by omega)),
      hZ3_off (hq 2 (by omega)), hZ2_off (hq 1 (by omega)), hZ1 q,
      ite_eq_right (by simpa using hq 0 (by omega))],
    by rw [hZ4_off sc0 (by omega) (by omega), hZ3_off (by omega), hZ2_off (by omega),
      hZ1, ite_eq_left rfl],
    fun huniq => by
      rw [hZ4_off _ (by omega) (by omega), hZ3_off (by omega)]
      simpa [one_mul] using hchk 1 (by omega) Z1
        (fun q hq => (hZ1 q).trans (ite_eq_right (by simpa using hq 0 (by omega))))
        (by simpa [one_mul] using huniq),
    fun huniq => by
      rw [hZ4_off _ (by omega) (by omega)]
      exact hchk 2 le_rfl Z2 (fun q hq => (hZ2_off (hq 1 (by omega))).trans
        ((hZ1 q).trans (ite_eq_right (by simpa using hq 0 (by omega))))) huniq,
    by simp [Z4, readBit_classicalStep, L.sc_lt (k := 3) (by omega), hz3_sc 3 le_rfl (by omega)],
    by simp [Z4, readBit_classicalStep, L.sc_lt (k := 3) (by omega), L.sc_lt (k := 4) (by omega),
      hz3_sc 3 (by omega) (by omega), hz3_sc 4 (by omega) (by omega)]⟩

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
    have hswj : 2 + j < slotWidth W := by
      simpa using slotWidth_block_lt (m := 0) (by omega) (List.mem_range.mp hj)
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
      simp only [X', readBit_classicalStep, target_mk, controls_mk, L.reg_lt htW, and_true]
      by_cases hit : i = t
      · subst hit
        simp
      · simp [hit]
    have hX'_off (q : ℕ) (hq : q ≠ regOff + t) : readBit X' q = readBit X q := by
      simp only [X', readBit_classicalStep, target_mk, controls_mk, L.reg_lt htW, and_true,
        decide_eq_false hq, Bool.false_and, Bool.xor_false]
    have hY_sc4_eq : readBit Y (sc0 + 4) = (cs.map (· + regOff)).all (readBit X) := by
      rw [hY_sc4, hY_sc3, hY_sc0, hY_sc1 huniq1, hY_sc2 huniq2, h0, h1]
      simp only [Bool.not_false, Bool.and_true, Bool.true_and]
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
        List.all_eq_true]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact ⟨fun ⟨h1', h2'⟩ c hc => ((hcs_mem c).mp hc).2.elim
          (fun h => by simpa [Nat.add_comm] using h1' c ((hcs_mem c).mp hc).1 h)
          (fun h => by simpa [Nat.add_comm] using h2' c ((hcs_mem c).mp hc).1 h),
        fun hall => ⟨fun i hi h1' => by
            simpa [Nat.add_comm] using hall i ((hcs_mem i).mpr ⟨hi, .inl h1'⟩),
          fun i hi h2' => by
            simpa [Nat.add_comm] using hall i ((hcs_mem i).mpr ⟨hi, .inr h2'⟩)⟩⟩
    set Y' := classicalRun (classicalComputeCodes slotOff regOff sc0 W) X'
    suffices hmid :
        classicalRun
            ((List.range W).map fun i => (false, regOff + i, [sc0 + 4, slotOff + 2 + i])) Y = Y' by
      rw [hmid]
      exact classicalRun_reverse_self hcomp_cl X'
    obtain ⟨hY'_off, hY'_sc0, hY'_sc1, hY'_sc2, hY'_sc3, hY'_sc4⟩ :=
      classicalRun_classicalCompute L X'
        (fun i hi => (hX'_off _ (L.slot_disj_reg i hi t htW)).trans (hXslot i hi))
        (fun k hk => (hX'_off _ (fun h => L.reg_disj_sc t htW k hk h.symm)).trans (hXsc k hk))
    have hsc_c_eq (off : ℕ) (hoff_t : bits.getD (off + t) false = false) :
        decide (∀ i < W, bits.getD (off + i) false = true → readBit X' (regOff + i) = true) =
        decide (∀ i < W, bits.getD (off + i) false = true → readBit X (regOff + i) = true) :=
      decide_eq_decide.mpr (forall₂_congr fun i _ => imp_congr_right fun hc => by
        rw [hX'_reg i, ite_eq_right fun he => Bool.false_ne_true ((he ▸ hoff_t).symm.trans hc)])
    have h0e : readBit Y' sc0 = readBit Y sc0 := by rw [hY'_sc0, hY_sc0]
    have h1e : readBit Y' (sc0 + 1) = readBit Y (sc0 + 1) := by
      rw [hY'_sc1 huniq1, hY_sc1 huniq1]
      exact hsc_c_eq (2 + W) hc1t
    have h2e : readBit Y' (sc0 + 2) = readBit Y (sc0 + 2) := by
      rw [hY'_sc2 huniq2, hY_sc2 huniq2]
      exact hsc_c_eq (2 + 2 * W) hc2t
    have h3e : readBit Y' (sc0 + 3) = readBit Y (sc0 + 3) := by rw [hY'_sc3, hY_sc3, h0e, h1e]
    have h4e : readBit Y' (sc0 + 4) = readBit Y (sc0 + 4) := by rw [hY'_sc4, hY_sc4, h3e, h2e]
    have hY_tgt (i : ℕ) (hi : i < W) : readBit Y (slotOff + 2 + i) = decide (i = t) := by
      have hswi : 2 + i < slotWidth W := by simpa using slotWidth_block_lt (m := 0) (by omega) hi
      rw [hY_off _ (fun k hk h => L.slot_disj_sc (2 + i) hswi k hk (by omega)),
        Nat.add_assoc, hXslot _ hswi, htgt i hi]
    refine funext_readBit fun p => ?_
    rw [readBit_classicalRun_applyBody L Y p,
      foldl_xor_range W t _ _ (fun i hi hne => by simp [hY_tgt i hi, hne])]
    simp only [htW, decide_true, hY_tgt t htW, Bool.and_true, Bool.true_and]
    by_cases hpsc : ∃ k < 5, p = sc0 + k
    · obtain ⟨k, hk, rfl⟩ := hpsc
      simp only [(L.reg_disj_sc t htW k hk).symm, decide_false, Bool.false_and, Bool.xor_false]
      match k, hk with
      | 0, _ => simpa using h0e.symm
      | 1, _ => exact h1e.symm
      | 2, _ => exact h2e.symm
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
          ∑ c : Bool, ((if X ⟨regOff + t, L.reg_lt ht⟩ && c then -1 else 1) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
            ket (Function.update X ⟨regOff + t, L.reg_lt ht⟩ c)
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
  rw [slotCodes, Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.ofCodes_append,
    Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_ofCodes_ket hsw_cl, show Circuit.ofCodes N [(true, hAnc, [])] = [gh] by
      simp [Circuit.ofCodes, hgh], Circuit.eval_cons, Circuit.eval_nil]
  have hnonH (hsw_id : ∀ Z : Fin N → Bool,
        (∀ i < slotWidth W, readBit Z (slotOff + i) = bits.getD i false) →
        (∀ k < 5, readBit Z (sc0 + k) = false) →
        classicalRun (swapLayerCodes slotOff regOff hAnc sc0 W) Z = Z) :
      Circuit.eval (Circuit.ofCodes N (classicalApplyCodes slotOff regOff sc0 W))
        (Circuit.eval (Circuit.ofCodes N (swapLayerCodes slotOff regOff hAnc sc0 W))
          (gh.eval (ket (classicalRun (swapLayerCodes slotOff regOff hAnc sc0 W) X)))) =
      ∑ c : Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        ket (match decodeSlot W bits with
          | some (false, t, cs) => classicalStep (false, regOff + t, cs.map (· + regOff))
              (Function.update X ⟨hAnc, L.hAnc_lt⟩ c)
          | _ => Function.update X ⟨hAnc, L.hAnc_lt⟩ c) := by
    rw [hsw_id X hXslot hXsc, GateCode.eval_toPlacedGate_hadamard_ket hgh L.hAnc_lt X,
      show X ⟨hAnc, L.hAnc_lt⟩ = false from (readBit_of_lt X L.hAnc_lt).symm.trans hXhAnc]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul, map_sum, map_smul,
      Circuit.eval_ofCodes_ket hsw_cl, Circuit.eval_ofCodes_ket hcl_cl]
    refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
    have hUslot : ∀ i < slotWidth W,
        readBit (Function.update X ⟨hAnc, L.hAnc_lt⟩ c) (slotOff + i) = bits.getD i false :=
      fun i hi => by rw [readBit_update, ite_eq_right (L.slot_disj_hAnc i hi), hXslot i hi]
    have hUsc : ∀ k < 5, readBit (Function.update X ⟨hAnc, L.hAnc_lt⟩ c) (sc0 + k) = false :=
      fun k hk => by rw [readBit_update, ite_eq_right (L.hAnc_disj_sc k hk).symm, hXsc k hk]
    rw [hsw_id _ hUslot hUsc, classicalRun_classicalApply L hv _ hUslot hUsc]
  rcases validSlot_view hv with ⟨-, -, hdec⟩ | ⟨t, htW, -, -, -, hdec⟩ |
      ⟨t, -, cs, -, -, -, -, -, -, -, -, -, hdec⟩
  · simpa [hdec] using hnonH fun Z hZs hZsc => by
      simpa [hdec] using classicalRun_swapLayer L hv Z hZs hZsc
  · have hsw1 := classicalRun_swapLayer L hv X hXslot hXsc
    rw [hdec] at hsw1 ⊢
    dsimp only at hsw1 ⊢
    let e := Equiv.swap (⟨regOff + t, L.reg_lt htW⟩ : Fin N) ⟨hAnc, L.hAnc_lt⟩
    rw [dite_eq_left htW] at hsw1 ⊢
    rw [hsw1, GateCode.eval_toPlacedGate_hadamard_ket hgh L.hAnc_lt]
    simp only [Function.comp_apply, Equiv.swap_apply_right, map_sum, map_smul,
      Circuit.eval_ofCodes_ket hsw_cl, Circuit.eval_ofCodes_ket hcl_cl]
    refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
    set U := Function.update (X ∘ e) ⟨hAnc, L.hAnc_lt⟩ c
    have hUslot : ∀ i < slotWidth W, readBit U (slotOff + i) = bits.getD i false := fun i hi => by
      rw [readBit_update, ite_eq_right (L.slot_disj_hAnc i hi),
        readBit_comp_swap_of_ne (L.slot_disj_reg i hi t htW) (L.slot_disj_hAnc i hi), hXslot i hi]
    have hUsc : ∀ k < 5, readBit U (sc0 + k) = false := fun k hk => by
      rw [readBit_update, ite_eq_right (L.hAnc_disj_sc k hk).symm,
        readBit_comp_swap_of_ne (L.reg_disj_sc t htW k hk).symm (L.hAnc_disj_sc k hk).symm,
        hXsc k hk]
    have hsw2 : classicalRun (swapLayerCodes slotOff regOff hAnc sc0 W) U =
        Function.update X ⟨regOff + t, L.reg_lt htW⟩ c := by
      have h := classicalRun_swapLayer L hv U hUslot hUsc
      rw [hdec] at h
      dsimp only at h
      rw [dite_eq_left htW] at h
      refine h.trans (funext fun q => ?_)
      by_cases hqa : q = ⟨regOff + t, L.reg_lt htW⟩
      · subst hqa
        simp [U, e]
      · by_cases hqb : q = ⟨hAnc, L.hAnc_lt⟩
        · subst hqb
          have hne : (⟨regOff + t, L.reg_lt htW⟩ : Fin N) ≠ ⟨hAnc, L.hAnc_lt⟩ :=
            Fin.ne_of_val_ne (L.reg_disj_hAnc t htW)
          simp [U, e, hne, hne.symm]
        · simp [U, e, hqa, hqb, Equiv.swap_apply_of_ne_of_ne hqa hqb]
    rw [hsw2]
    have hVslot : ∀ i < slotWidth W,
        readBit (Function.update X ⟨regOff + t, L.reg_lt htW⟩ c) (slotOff + i) =
          bits.getD i false := fun i hi => by
      rw [readBit_update, ite_eq_right (L.slot_disj_reg i hi t htW), hXslot i hi]
    have hVsc : ∀ k < 5,
        readBit (Function.update X ⟨regOff + t, L.reg_lt htW⟩ c) (sc0 + k) = false := fun k hk => by
      rw [readBit_update, ite_eq_right (L.reg_disj_sc t htW k hk).symm, hXsc k hk]
    simpa [hdec] using congrArg ket (classicalRun_classicalApply L hv _ hVslot hVsc)
  · simpa [hdec] using hnonH fun Z hZs hZsc => by
      simpa [hdec] using classicalRun_swapLayer L hv Z hZs hZsc

/-- Whether the two header bits of slot `j` indicate an active Hadamard gate (exact on valid
slots). -/
@[expose] def isActiveH (W : ℕ) (bits : List Bool) (j : ℕ) : Bool :=
  let row := BitString.listRow (slotWidth W) j bits
  row.getD 0 false && row.getD 1 false

/-- Number of slots `j < k` whose dedicated Hadamard ancilla enters `|+⟩`. -/
@[expose] def plusCount (W : ℕ) (bits : List Bool) (k : ℕ) : ℕ :=
  ((List.range k).filter fun j => !isActiveH W bits j).length

/-- Amplitude collapse for a single Hadamard-like step on wire `t` supported on `P`: if `ψ` vanishes
off `P` and `skC` maps each `|Z⟩` (for `P Z`) to the Hadamard superposition on wire `t`, then
`(skC ψ)(Y)` is the two-term Hadamard combination over `Function.update Y t b`. -/
private theorem eval_hadamard_step {N : ℕ} {t : Fin N} {ψ : Qubits N} {skC : Circuit N}
    {Y : Fin N → Bool} {P : (Fin N → Bool) → Prop}
    (hψ_zero : ∀ Z, ¬ P Z → ψ.ofLp Z = 0)
    (hsk : ∀ Z, P Z → Circuit.eval skC (ket Z) =
      ∑ c : Bool, ((if Z t && c then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        ket (Function.update Z t c)) :
    (Circuit.eval skC ψ).ofLp Y =
      ∑ b : Bool, ψ.ofLp (Function.update Y t b) *
        ((if b && Y t then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
  conv_lhs => rw [← sum_smul_ket ψ]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  let y0 := Function.update Y t false
  let y1 := Function.update Y t true
  have hne01 : y0 ≠ y1 := fun h => by
    have := congrFun h t
    simp [y0, y1] at this
  have heq_Y (Z : Fin N → Bool) (c : Bool) :
      Y = Function.update Z t c ↔ Z = Function.update Y t (Z t) ∧ Y t = c := by
    constructor
    · intro h
      refine ⟨funext fun q => ?_, by rw [h, Function.update_self]⟩
      by_cases hqt : q = t
      · subst hqt
        simp
      · rw [Function.update_of_ne hqt, h, Function.update_of_ne hqt]
    · rintro ⟨hZ, rfl⟩
      rw [hZ, Function.update_idem, Function.update_eq_self]
  have hterm (Z : Fin N → Bool) (hZ : P Z) :
      (Circuit.eval skC (ket Z)).ofLp Y =
        if Z = Function.update Y t (Z t) then
          (if Z t && Y t then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else 0 := by
    rw [hsk Z hZ, WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_bool]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, heq_Y]
    by_cases hZY : Z = Function.update Y t (Z t)
    · rw [ite_eq_left hZY]
      cases Y t <;> simp [eq_true hZY]
    · simp [hZY]
  rw [Finset.sum_eq_add y0 y1 hne01]
  · conv_rhs => rw [Fintype.sum_bool, add_comm]
    have hside (b : Bool) :
        ψ.ofLp (Function.update Y t b) *
            (Circuit.eval skC (ket (Function.update Y t b))).ofLp Y =
          ψ.ofLp (Function.update Y t b) *
            ((if b && Y t then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
      by_cases hP : P (Function.update Y t b)
      · rw [hterm _ hP, Function.update_self, ite_eq_left rfl]
      · rw [hψ_zero _ hP, zero_mul, zero_mul]
    exact congrArg₂ (· + ·) (hside false) (hside true)
  · intro Z _ hZne
    by_cases hP : P Z
    · rw [hterm Z hP, ite_eq_right (fun h => by cases hzt : Z t <;> rw [hzt] at h <;> tauto),
        mul_zero]
    · rw [hψ_zero Z hP, zero_mul]
  · exact fun h => absurd (Finset.mem_univ y0) h
  · exact fun h => absurd (Finset.mem_univ y1) h

/-- Amplitude collapse for a single non-Hadamard step (inactive or classical) that places `hAnc`
into `|+⟩` and applies a basis involution `f` commuting with updates on `hAnc`. -/
private theorem eval_nonHadamard_step {N : ℕ} {hAnc : Fin N}
    {ψ : Qubits N} {skC : Circuit N} {Y : Fin N → Bool}
    {P : (Fin N → Bool) → Prop}
    {f : (Fin N → Bool) → (Fin N → Bool)}
    (hf_inv : ∀ Z, f (f Z) = Z)
    (hf_comm : ∀ Z c, f (Function.update Z hAnc c) = Function.update (f Z) hAnc c)
    (hψ_zero : ∀ Z, ¬ P Z → ψ.ofLp Z = 0)
    (hsk : ∀ Z, P Z → Z hAnc = false ∧
      Circuit.eval skC (ket Z) =
        ∑ c : Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (f (Function.update Z hAnc c))) :
    (Circuit.eval skC ψ).ofLp Y =
      ψ.ofLp (Function.update (f Y) hAnc false) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  conv_lhs => rw [← sum_smul_ket ψ]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  let Y0 := Function.update (f Y) hAnc false
  have hterm (Z : Fin N → Bool) :
      ψ.ofLp Z * (Circuit.eval skC (ket Z)).ofLp Y =
        if Z = Y0 then ψ.ofLp Y0 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
    by_cases hZ : P Z
    · obtain ⟨hZh, hev⟩ := hsk Z hZ
      rw [hev, WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_bool]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, hf_comm]
      have hupd_eq (c : Bool) : Y = Function.update (f Z) hAnc c ↔ Z = Y0 ∧ Y hAnc = c := by
        constructor
        · intro h
          refine ⟨funext fun q => ?_, by rw [h, Function.update_self]⟩
          have hfY : f Y = Function.update Z hAnc c := by rw [h, ← hf_comm, hf_inv]
          by_cases hq : q = hAnc
          · subst hq
            simp [Y0, hZh]
          · simp [Y0, hfY, hq]
        · rintro ⟨rfl, rfl⟩
          have hfY0 : f Y0 = Function.update Y hAnc false := by
            dsimp only [Y0]
            rw [hf_comm, hf_inv]
          rw [hfY0, Function.update_idem, Function.update_eq_self]
      by_cases hZY0 : Z = Y0
      · subst hZY0
        rw [ite_eq_left rfl]
        cases hyc : Y hAnc <;> simp [hupd_eq, hyc]
      · rw [ite_eq_right hZY0]
        simp [hupd_eq, hZY0]
    · rw [hψ_zero Z hZ, zero_mul]
      split_ifs with hZY0
      · subst hZY0
        rw [hψ_zero Y0 hZ, zero_mul]
      · rfl
  rw [Finset.sum_congr rfl fun Z _ => hterm Z, Finset.sum_ite_eq' Finset.univ Y0,
    ite_eq_left (Finset.mem_univ Y0)]

/-- Restricting a shifted classical gate along `blockEmb` agrees with the unshifted gate. -/
private theorem classicalStep_comp_blockEmb {N regOff W t : ℕ} (hreg : regOff + W ≤ N)
    (htW : t < W) {cs : List ℕ} (hcs : ∀ c ∈ cs, c < W) (Y : Fin N → Bool) :
    classicalStep (false, regOff + t, cs.map (· + regOff)) Y ∘ blockEmb regOff hreg =
      classicalStep (false, t, cs) (Y ∘ blockEmb regOff hreg) := by
  have hread (c : ℕ) (hcW : c < W) :
      readBit Y (c + regOff) = readBit (Y ∘ blockEmb regOff hreg) c := by
    rw [readBit_of_lt _ hcW, Function.comp_apply, readBit_of_lt _ (by omega : c + regOff < N)]
    rfl
  have hall : (cs.map (· + regOff)).all (readBit Y) =
      cs.all (readBit (Y ∘ blockEmb regOff hreg)) := by
    rw [List.all_map, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun c hc => by simp only [Function.comp_apply, hread c (hcs c hc)]
  refine funext_readBit fun i => ?_
  by_cases hiW : i < W
  · rw [readBit_of_lt _ hiW, Function.comp_apply,
      ← readBit_fin (classicalStep _ Y) (blockEmb regOff hreg ⟨i, hiW⟩), blockEmb_apply_val,
      readBit_classicalStep, readBit_classicalStep, target_mk, controls_mk, target_mk,
      controls_mk, hall, hread i hiW]
    simp only [show regOff + t < N by omega, htW, and_true,
      decide_eq_decide.mpr (show i + regOff = regOff + t ↔ i = t by omega)]
  · rw [readBit_of_le _ (not_lt.mp hiW), readBit_of_le _ (not_lt.mp hiW)]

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
  let emb := blockEmb regOff L.reg_end
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hslot_v : ∀ j < S, validSlot W (BitString.listRow (slotWidth W) j bits) = true := by
    simp only [validCircuit, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hv
    exact hv.2
  let offRH (Z : Fin N → Bool) : Prop :=
    ∀ q : Fin N, (∀ i < W, q.val ≠ regOff + i) → (∀ j < S, q.val ≠ hAncOff + j) → Z q = X q
  let cond (k : ℕ) (Z : Fin N → Bool) : Prop :=
    offRH Z ∧ ∀ j < S, (k ≤ j ∨ isActiveH W bits j = true) → readBit Z (hAncOff + j) = false
  let inv (k : ℕ) : Prop := ∀ Y : Fin N → Bool,
    (Circuit.eval (Circuit.ofCodes N ((List.range k).flatMap fun j =>
        slotCodes (witOff + j * slotWidth W) regOff (hAncOff + j) sc0 W)) (ket X)).ofLp Y =
      if cond k Y then
        s ^ plusCount W bits k * (Circuit.run (Circuit.ofCodes W ((List.range k).filterMap fun j =>
          decodeSlot W (BitString.listRow (slotWidth W) j bits))) (X ∘ emb)).ofLp (Y ∘ emb)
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
        have hreg_ne : Y ∘ emb ≠ X ∘ emb := fun hreg => hYX (funext fun q => by
          by_cases hr : ∃ i < W, q.val = regOff + i
          · obtain ⟨i, hi, hqi⟩ := hr
            simpa [show emb ⟨i, hi⟩ = q from
              Fin.ext (by rw [blockEmb_apply_val, Nat.add_comm, hqi])] using congrFun hreg ⟨i, hi⟩
          · by_cases hh : ∃ j < S, q.val = hAncOff + j
            · obtain ⟨j, hj, hqj⟩ := hh
              rw [← readBit_fin Y, ← readBit_fin X, hqj, hcond.2 j hj, hXhAnc j hj]
            · exact hcond.1 q (fun i hi h => hr ⟨i, hi, h⟩) (fun j hj h => hh ⟨j, hj, h⟩))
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
    have hisH : isActiveH W bits k = (row.getD 0 false && row.getD 1 false) := rfl
    set skC := Circuit.ofCodes N (slotCodes (witOff + k * slotWidth W) regOff (hAncOff + k) sc0 W)
    have hSL := L.slot hkS
    have hhAnc_lt : hAncOff + k < N := hSL.hAnc_lt
    have hZ_props (Z : Fin N → Bool) (hZ : cond k Z) :
        (∀ i < slotWidth W, readBit Z (witOff + k * slotWidth W + i) = row.getD i false) ∧
        readBit Z (hAncOff + k) = false ∧ (∀ m < 5, readBit Z (sc0 + m) = false) := by
      have hZ_off {p : Fin N} (hr : ∀ r < W, p.val ≠ regOff + r)
          (hh : ∀ j < S, p.val ≠ hAncOff + j) : readBit Z p.val = readBit X p.val := by
        rw [readBit_fin, hZ.1 p hr hh, readBit_fin]
      refine ⟨fun i hi => ?_, hZ.2 k hkS (Or.inl le_rfl), fun m hm =>
        (hZ_off (p := ⟨_, L.sc_lt hm⟩) (fun r hr => (L.reg_disj_sc r hr m hm).symm)
          (fun j hj => (L.hAnc_disj_sc j hj m hm).symm)).trans (hXsc m hm)⟩
      have hlt : k * slotWidth W + i < S * slotWidth W := by nlinarith
      refine (hZ_off (p := ⟨_, Nat.add_assoc .. ▸ L.wit_lt hlt⟩)
          (fun r hr h => L.wit_disj_reg _ hlt r hr ((Nat.add_assoc ..).symm.trans h))
          (fun j hj h => L.wit_disj_hAnc _ hlt j hj ((Nat.add_assoc ..).symm.trans h))).trans ?_
      change readBit X (witOff + k * slotWidth W + i) = row.getD i false
      rw [Nat.add_assoc, hXwit _ hlt, BitString.getD_listRow hi]
    have hsk_ket (Z : Fin N → Bool) (hZ : cond k Z) :=
      eval_slotCodes_ket hSL hvrow Z (hZ_props Z hZ).1 (hZ_props Z hZ).2.1 (hZ_props Z hZ).2.2
    have hgs_succ : ((List.range (k + 1)).filterMap fun j =>
          decodeSlot W (BitString.listRow (slotWidth W) j bits)) =
        prevGs ++ (decodeSlot W row).toList := by
      rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      cases decodeSlot W row <;> rfl
    have hplus_succ : plusCount W bits (k + 1) =
        plusCount W bits k + if isActiveH W bits k then 0 else 1 := by
      rw [plusCount, List.range_succ, List.filter_append, List.length_append]
      cases h : isActiveH W bits k <;> simp [plusCount, h]
    intro Y
    have hfinish_nonH {f : (Fin N → Bool) → (Fin N → Bool)}
        (hisH_f : isActiveH W bits k = false) (hf_inv : ∀ Z, f (f Z) = Z)
        (hf_comm : ∀ Z c, f (Function.update Z ⟨hAncOff + k, hhAnc_lt⟩ c) =
          Function.update (f Z) ⟨hAncOff + k, hhAnc_lt⟩ c)
        (hf_off : ∀ q : Fin N, (∀ i < W, q.val ≠ regOff + i) → (∀ j < S, q.val ≠ hAncOff + j) →
          f Y q = Y q)
        (hf_hAnc : ∀ j < S, j ≠ k → readBit (f Y) (hAncOff + j) = readBit Y (hAncOff + j))
        (hsk : ∀ Z, cond k Z → Circuit.eval skC (ket Z) =
          ∑ c : Bool, s • ket (f (Function.update Z ⟨hAncOff + k, hhAnc_lt⟩ c)))
        (hrun : (Circuit.run (Circuit.ofCodes W (prevGs ++ (decodeSlot W row).toList))
            (X ∘ emb)).ofLp (Y ∘ emb) =
          (Circuit.run (Circuit.ofCodes W prevGs) (X ∘ emb)).ofLp (f Y ∘ emb)) :
        (Circuit.eval skC (Circuit.eval prevC (ket X))).ofLp Y =
          if cond (k + 1) Y then s ^ (plusCount W bits k + 1) *
            (Circuit.run (Circuit.ofCodes W (prevGs ++ (decodeSlot W row).toList))
              (X ∘ emb)).ofLp (Y ∘ emb) else 0 := by
      rw [eval_nonHadamard_step (hAnc := ⟨hAncOff + k, hhAnc_lt⟩) (P := cond k) (f := f)
        hf_inv hf_comm (fun Z hZ => by rw [hih Z, ite_eq_right hZ])
        (fun Z hZ => ⟨(readBit_of_lt Z hhAnc_lt).symm.trans (hZ_props Z hZ).2.1, hsk Z hZ⟩), hih]
      have hreg : Function.update (f Y) ⟨hAncOff + k, hhAnc_lt⟩ false ∘ emb = f Y ∘ emb :=
        funext fun i => Function.update_of_ne (fun h => L.reg_disj_hAnc i.val i.isLt k hkS
          (by simpa [emb, blockEmb_apply_val, Nat.add_comm] using congrArg Fin.val h)) _ _
      have hci : cond k (Function.update (f Y) ⟨hAncOff + k, hhAnc_lt⟩ false) ↔ cond (k + 1) Y :=
        and_congr (forall_congr' fun q => forall_congr' fun hr => forall_congr' fun hh => by
            rw [Function.update_of_ne (fun h => hh k hkS (congrArg Fin.val h)), hf_off q hr hh])
          (forall₂_congr fun j hj => by
            by_cases hjk : j = k
            · subst j
              simp [readBit_update, hisH_f]
            · rw [readBit_update, ite_eq_right (by omega : hAncOff + j ≠ hAncOff + k),
                hf_hAnc j hj hjk]
              exact imp_congr_left (or_congr_left ⟨fun h => by omega, fun h => by omega⟩))
      rw [hreg, hrun, pow_succ]
      by_cases hc : cond (k + 1) Y
      · rw [ite_eq_left (hci.2 hc), ite_eq_left hc]
        ring
      · simp [mt hci.1 hc, hc]
    rw [hgs_succ, hplus_succ]
    conv_lhs => rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Circuit.ofCodes_append, Circuit.eval_append]
    cases validSlot_view hvrow with
    | inactive h0 _ hdec =>
      have hisH_f : isActiveH W bits k = false := by rw [hisH, h0, Bool.false_and]
      simp only [hisH_f, Bool.false_eq_true, ↓reduceIte]
      exact hfinish_nonH (f := id) hisH_f (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun Z hZ => by simpa [hdec, s] using hsk_ket Z hZ) (by simp [hdec])
    | hadamard t htW h0 h1 _ hdec =>
      have hisH_t : isActiveH W bits k = true := by rw [hisH, h0, h1]; rfl
      have hrt : regOff + t < N := L.reg_lt htW
      obtain ⟨gt, hgt⟩ : ∃ g, toPlacedGate? W (true, t, []) = some g :=
        Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr ⟨htW, rfl⟩)
      simp only [hdec, Option.toList_some, hisH_t, ↓reduceIte, Nat.add_zero]
      rw [eval_hadamard_step (t := ⟨regOff + t, hrt⟩) (P := cond k)
        (fun Z hZ => by rw [hih Z, ite_eq_right hZ])
        (fun Z hZ => by simpa [hdec, htW] using hsk_ket Z hZ)]
      have hcond_eq (b : Bool) : cond k (Function.update Y ⟨regOff + t, hrt⟩ b) ↔ cond (k + 1) Y :=
        and_congr (forall_congr' fun q => forall_congr' fun hr => forall_congr' fun _ => by
            simp [show q ≠ ⟨regOff + t, hrt⟩ from fun h => hr t htW (congrArg Fin.val h)])
          (forall₂_congr fun j hj => by
            rw [readBit_update, ite_eq_right (L.reg_disj_hAnc t htW j hj).symm]
            by_cases hjk : j = k
            · subst hjk
              simp [hisH_t]
            · exact imp_congr_left (or_congr_left ⟨fun h => by omega, fun h => by omega⟩))
      have hYb_reg (b : Bool) : Function.update Y ⟨regOff + t, hrt⟩ b ∘ emb =
          Function.update (Y ∘ emb) ⟨t, htW⟩ b := funext fun i => by
        by_cases hit : i = ⟨t, htW⟩
        · subst hit
          simp [Function.comp_apply, emb, blockEmb, Nat.add_comm]
        · have hne : emb i ≠ ⟨regOff + t, hrt⟩ := fun h => hit (Fin.ext (Nat.add_right_cancel
            (((by simpa [emb, blockEmb_apply_val] using congrArg Fin.val h) :
              i.val + regOff = regOff + t).trans (Nat.add_comm regOff t))))
          simp [hne, hit]
      by_cases hcond : cond (k + 1) Y
      · rw [ite_eq_left hcond, Circuit.run, Circuit.ofCodes_append, Circuit.eval_append,
          show Circuit.ofCodes W [(true, t, [])] = [gt] by simp [Circuit.ofCodes, hgt],
          eval_hadamard_step (t := ⟨t, htW⟩) (P := fun _ => True) (fun _ h => absurd trivial h)
            (fun Z _ => by simpa using GateCode.eval_toPlacedGate_hadamard_ket hgt htW Z),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hih, ite_eq_left ((hcond_eq b).2 hcond), hYb_reg b,
          show (Y ∘ emb) ⟨t, htW⟩ = Y ⟨regOff + t, hrt⟩ from
            congrArg Y (Fin.ext (Nat.add_comm t regOff))]
        simp only [Circuit.run, s]
        ring
      · rw [ite_eq_right hcond]
        exact Finset.sum_eq_zero fun b _ => by
          rw [hih, ite_eq_right (mt (hcond_eq b).1 hcond), zero_mul]
    | classical t htW cs _ h1 _ _ _ _ _ hcs_mem hg_wf hdec =>
      have hisH_f : isActiveH W bits k = false := by rw [hisH, h1, Bool.and_false]
      simp only [hisH_f, Bool.false_eq_true, ↓reduceIte]
      let f : (Fin N → Bool) → _ := classicalStep (false, regOff + t, cs.map (· + regOff))
      exact hfinish_nonH (f := f) hisH_f
        (classicalStep_classicalStep (target_notMem_of_wellFormed rfl (by
          simpa [GateCode.shift, GateCode.relabel, Nat.add_comm] using
            GateCode.WellFormed.shift L.reg_end hg_wf)))
        (classicalStep_update_of_avoid (L.reg_disj_hAnc t htW k hkS) fun h => by
          obtain ⟨c', hc', heq⟩ := List.mem_map.mp h
          exact L.reg_disj_hAnc c' ((hcs_mem c').mp hc').1 k hkS (Nat.add_comm regOff c' ▸ heq))
        (fun q hr _ => by
          rw [← readBit_fin (f Y) q, readBit_classicalStep, target_mk,
            decide_eq_false (fun h => hr t htW h.1), Bool.false_and, Bool.xor_false, readBit_fin])
        (fun j hj _ => by
          rw [readBit_classicalStep, target_mk,
            decide_eq_false (fun h => (L.reg_disj_hAnc t htW j hj).symm h.1),
            Bool.false_and, Bool.xor_false])
        (fun Z hZ => by simpa [hdec, f, s] using hsk_ket Z hZ)
        (by
          rw [hdec, Option.toList_some, Circuit.run, Circuit.ofCodes_append, Circuit.eval_append,
            Circuit.eval_ofCodes_apply (fun g hg => List.mem_singleton.mp hg ▸ ⟨rfl, hg_wf⟩),
            classicalStep_comp_blockEmb L.reg_end htW (fun c hc => ((hcs_mem c).mp hc).1) Y]
          rfl)

/-- Exact product amplitudes for `Q` parallel copies of `Universal.codes` under a `ParallelLayout`
(pairwise-disjoint data registers `regOff q` and Hadamard ancillas `hAncOff q` sharing a read-only
witness `witOff`, with scratch blocks `sc0 q` disjoint from all data/ancilla wires). -/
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
  let emb (q : Fin Q) := blockEmb (regOff q) (L.layout q).reg_end
  let sC : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ plusCount W bits S
  let inCopy (q : Fin Q) (p : Fin N) : Prop :=
    (∃ i < W, p.val = regOff q + i) ∨ (∃ j < S, p.val = hAncOff q + j)
  have hdisj {q₁ q₂ : Fin Q} (hne : q₁ ≠ q₂) {p : Fin N} : inCopy q₁ p → ¬ inCopy q₂ p := by
    rintro (⟨i₁, hi₁, h₁⟩ | ⟨j₁, hj₁, h₁⟩) (⟨i₂, hi₂, h₂⟩ | ⟨j₂, hj₂, h₂⟩)
    · exact L.reg_disj_reg q₁ q₂ hne i₁ hi₁ i₂ hi₂ (h₁.symm.trans h₂)
    · exact L.reg_disj_hAnc q₁ q₂ hi₁ hj₂ (h₁.symm.trans h₂)
    · exact L.reg_disj_hAnc q₂ q₁ hi₂ hj₁ (h₂.symm.trans h₁)
    · exact L.hAnc_disj_hAnc q₁ q₂ hne j₁ hj₁ j₂ hj₂ (h₁.symm.trans h₂)
  let condL (l : List (Fin Q)) (Z : Fin N → Bool) : Prop :=
    (∀ p : Fin N, (∀ q ∈ l, ¬ inCopy q p) → Z p = X p) ∧
    (∀ q ∈ l, ∀ j < S, isActiveH W bits j = true → readBit Z (hAncOff q + j) = false)
  suffices hpref : ∀ (l : List (Fin Q)), l.Nodup → ∀ Y : Fin N → Bool,
      (Circuit.eval (Circuit.ofCodes N (l.flatMap fun q =>
          codes witOff (regOff q) (hAncOff q) (sc0 q) W S)) (ket X)).ofLp Y =
        if condL l Y then
          (l.map fun q => sC * (Circuit.run C (X ∘ emb q)).ofLp (Y ∘ emb q)).prod
        else 0 by
    rw [hpref (List.finRange Q) (List.nodup_finRange Q) Y]
    refine if_congr (by simp only [condL, inCopy, List.mem_finRange, true_imp_iff, not_or,
      not_exists, not_and, forall_and, and_imp]) ?_ rfl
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
    obtain ⟨hnd_l, -, hdisj_l⟩ := List.nodup_append.mp hnd
    have hq₀_ne {q : Fin Q} (hq : q ∈ l) : q ≠ q₀ := hdisj_l q hq q₀ List.mem_cons_self
    intro Y
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Circuit.ofCodes_append, Circuit.eval_append, ← sum_smul_ket (Circuit.eval _ (ket X)),
      map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    let Z₀ : Fin N → Bool := fun p => if inCopy q₀ p then X p else Y p
    have hiff (Z : Fin N → Bool) : (condL l Z ∧ (∀ p : Fin N, ¬ inCopy q₀ p → Y p = Z p) ∧
          (∀ j < S, isActiveH W bits j = true → readBit Y (hAncOff q₀ + j) = false)) ↔
        Z = Z₀ ∧ condL (l ++ [q₀]) Y := by
      refine ⟨fun ⟨hZl, hYoff, hYh⟩ => ⟨funext fun p =>
        if hp : inCopy q₀ p then
          (hZl.1 p fun q hq => hdisj (hq₀_ne hq).symm hp).trans (ite_eq_left hp).symm
        else (hYoff p hp).symm.trans (ite_eq_right hp).symm,
        ⟨fun p hno => (hYoff p (hno q₀ (List.mem_append_right _ List.mem_cons_self))).trans
            (hZl.1 p fun q hq => hno q (List.mem_append_left _ hq)),
          fun q hq j hj ha => (List.mem_append.mp hq).elim
            (fun hq => (readBit_of_lt Y ((L.layout q).hAnc_lt hj)).trans
              ((hYoff _ (hdisj (hq₀_ne hq) (Or.inr ⟨j, hj, rfl⟩))).trans
                ((readBit_of_lt Z ((L.layout q).hAnc_lt hj)).symm.trans (hZl.2 q hq j hj ha))))
            (fun hq => List.mem_singleton.mp hq ▸ hYh j hj ha)⟩⟩, ?_⟩
      rintro ⟨rfl, hcond⟩
      refine ⟨⟨fun p hno => if hp : inCopy q₀ p then ite_eq_left hp else
          (ite_eq_right hp).trans (hcond.1 p fun q hq =>
            (List.mem_append.mp hq).elim (hno q) fun h => List.mem_singleton.mp h ▸ hp),
        fun q hq j hj ha => (readBit_of_lt Z₀ ((L.layout q).hAnc_lt hj)).trans
          ((ite_eq_right (hdisj (hq₀_ne hq) (Or.inr ⟨j, hj, rfl⟩))).trans
            ((readBit_of_lt Y ((L.layout q).hAnc_lt hj)).symm.trans
              (hcond.2 q (List.mem_append_left _ hq) j hj ha)))⟩,
        fun p hp => (ite_eq_right hp).symm, hcond.2 q₀ (List.mem_append_right _ List.mem_cons_self)⟩
    refine (Finset.sum_congr rfl fun Z _ => ?_).trans
      ((Finset.sum_ite_eq' Finset.univ Z₀ fun _ => _).trans (ite_eq_left (Finset.mem_univ Z₀)))
    by_cases hZl : condL l Z
    · have hZ_at {p : Fin N} (hp : ∀ q ∈ l, ¬ inCopy q p) : readBit Z p.val = readBit X p.val :=
        (readBit_fin Z p).trans ((hZl.1 p hp).trans (readBit_fin X p).symm)
      have hq₀_off : (∀ p : Fin N, (∀ i < W, p.val ≠ regOff q₀ + i) →
            (∀ j < S, p.val ≠ hAncOff q₀ + j) → Y p = Z p) ↔
          (∀ p : Fin N, ¬ inCopy q₀ p → Y p = Z p) := by
        simp only [inCopy, not_or, not_exists, not_and, and_imp]
      rw [ih hnd_l Z, ite_eq_left hZl, eval_codes_ket_apply (L.layout q₀) hv Z
          (fun i hi => (hZ_at (p := ⟨_, (L.layout q₀).wit_lt hi⟩) fun q _ h => h.elim
            (fun ⟨r, hr, he⟩ => (L.layout q).wit_disj_reg i hi r hr he)
            (fun ⟨j, hj, he⟩ => (L.layout q).wit_disj_hAnc i hi j hj he)).trans (hXwit i hi))
          (fun j hj => (hZ_at (p := ⟨_, (L.layout q₀).hAnc_lt hj⟩) fun q hq =>
            hdisj (hq₀_ne hq).symm (Or.inr ⟨j, hj, rfl⟩)).trans (hXhAnc q₀ j hj))
          (fun m hm => (hZ_at (p := ⟨_, (L.layout q₀).sc_lt hm⟩) fun q _ h => h.elim
            (fun ⟨r, hr, he⟩ => L.reg_disj_sc q q₀ hr hm he.symm)
            (fun ⟨j, hj, he⟩ => L.hAnc_disj_sc q q₀ hj hm he.symm)).trans (hXsc q₀ m hm)) Y,
        if_congr (and_congr_left fun _ => hq₀_off) rfl rfl,
        if_congr ⟨fun h => (hiff Z).1 ⟨hZl, h⟩, fun h => ((hiff Z).2 h).2⟩ rfl rfl,
        mul_ite, mul_zero, ite_and]
      by_cases hZ : Z = Z₀
      · subst hZ
        simp only [↓reduceIte, List.map_append, List.map_singleton, List.prod_append,
          List.prod_singleton]
        refine if_congr Iff.rfl ?_ rfl
        rw [show Z₀ ∘ blockEmb (regOff q₀) (L.layout q₀).reg_end = X ∘ emb q₀ from funext fun i =>
          ite_eq_left (Or.inl ⟨i.val, i.isLt, (blockEmb_apply_val ..).trans (Nat.add_comm ..)⟩)]
        exact congrArg (· * _) (congrArg List.prod (List.map_congr_left fun q hq => by
          rw [show Z₀ ∘ emb q = Y ∘ emb q from funext fun i => ite_eq_right (hdisj (hq₀_ne hq)
            (Or.inl ⟨i.val, i.isLt, (blockEmb_apply_val ..).trans (Nat.add_comm ..)⟩))]))
      · simp [hZ]
    · rw [ih hnd_l Z, ite_eq_right hZl, zero_mul]
      split_ifs <;> first | rfl | exact absurd ((hiff Z).2 ⟨‹_›, ‹_›⟩).1 hZl

/-- Wire embedding of all data registers and free (`|+⟩`) Hadamard ancillas for a parallel
layout. -/
private def ParallelLayout.domEmb {N witOff W S Q : ℕ} {regOff hAncOff sc0 : Fin Q → ℕ}
    (L : ParallelLayout N witOff W S Q regOff hAncOff sc0) (freeS : Finset (Fin S)) :
    (Fin Q × Fin W) ⊕ (Fin Q × {j : Fin S // j ∈ freeS}) ↪ Fin N :=
  ⟨fun x => match x with
    | .inl (q, i) => ⟨regOff q + i.val, (L.layout q).reg_lt i.isLt⟩
    | .inr (q, j) => ⟨hAncOff q + j.val.val, (L.layout q).hAnc_lt j.val.isLt⟩, by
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
        exact hp (.inr (q, ⟨⟨j, hj⟩, by simp [Bool.eq_false_iff.mpr hf]⟩)) (Fin.ext hpj.symm)
      rw [← readBit_fin Y, ← readBit_fin X, hpj, hact q j hj hact_j, hXhAnc q j hj]
    · push Not at hh
      exact hoff p (fun q i hi h => hp (.inl (q, ⟨i, hi⟩)) (Fin.ext h.symm)) hh
  · intro hA
    refine ⟨fun p hr hh => hA p fun x hx => ?_, fun q j hj ha => ?_⟩
    · rcases x with ⟨q, i⟩ | ⟨q, j⟩
      · exact hr q i.val i.isLt (congrArg Fin.val hx).symm
      · exact hh q j.val.val j.val.isLt (congrArg Fin.val hx).symm
    · rw [readBit_of_lt Y ((L.layout q).hAnc_lt hj),
        hA ⟨hAncOff q + j, (L.layout q).hAnc_lt hj⟩ fun x hx => ?_,
        ← readBit_of_lt X ((L.layout q).hAnc_lt hj), hXhAnc q j hj]
      rcases x with ⟨q', i⟩ | ⟨q', ⟨j', hj'⟩⟩
      · exact L.reg_disj_hAnc q' q i.isLt hj (congrArg Fin.val hx)
      · have hv : hAncOff q' + j'.val = hAncOff q + j := congrArg Fin.val hx
        by_cases hqq : q' = q
        · subst hqq
          have hjj : j'.val = j := Nat.add_left_cancel hv
          simp [hjj, ha] at hj'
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
under a `ParallelLayout` (pairwise-disjoint data registers `regOff q` and Hadamard ancillas
`hAncOff q` sharing a read-only witness `witOff`, with scratch blocks `sc0 q` disjoint from all
data/ancilla wires), followed by a classical postprocessing circuit `post` whose output on qubit `0`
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
      (classicalRun post Y ∈ accepting N ↔ P (fun q => readBit Y (regOff q)) = true)) :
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
    rw [plusCount, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
      ← Finset.card_map Fin.valEmbedding]
    congr 1
    ext a
    simp [freeS, Fin.exists_iff, and_comm]
  let domEmb := L.domEmb freeS
  have hnorm_sC : ‖sC‖ ^ 2 = ((2 : ℝ) ^ plusCount W bits S)⁻¹ := by
    simp only [sC, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg 2)]
    rw [← pow_mul, mul_comm (plusCount W bits S) 2, pow_mul, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow]
  have hterm_Y (Y : Fin N → Bool) :
      (if classicalRun post Y ∈ accepting N then
        ‖(Circuit.eval (Circuit.ofCodes N ((List.finRange Q).flatMap fun q =>
          codes witOff (regOff q) (hAncOff q) (sc0 q) W S)) (ket X)).ofLp Y‖ ^ 2 else 0) =
      if AgreeOff domEmb Y X then (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q *
        ((if P (fun q => (Y ∘ domEmb) (.inl (q, ⟨0, hW⟩))) then (1 : ℝ) else 0) *
          ∏ q : Fin Q, ‖(Circuit.run C (X ∘ blockEmb (regOff q) (L.layout q).reg_end)).ofLp
            (fun i => (Y ∘ domEmb) (.inl (q, i)))‖ ^ 2) else 0 := by
    have hcond := L.agreeOff_domEmb_iff bits X Y hXhAnc
    rw [hfull Y]
    by_cases hA : AgreeOff domEmb Y X
    · have hq_eq : (fun q : Fin Q => readBit Y (regOff q)) =
          fun q => (Y ∘ domEmb) (.inl (q, ⟨0, hW⟩)) := funext fun q => by
        rw [readBit_of_lt Y (Nat.add_zero (regOff q) ▸ (L.layout q).reg_lt hW)]
        exact congrArg Y (Fin.ext (Nat.add_zero (regOff q)).symm)
      have hreg_eq (q : Fin Q) : Y ∘ blockEmb (regOff q) (L.layout q).reg_end =
          fun i => (Y ∘ domEmb) (.inl (q, i)) := funext fun i =>
        congrArg Y (Fin.ext (Nat.add_comm i.val (regOff q)))
      rw [ite_eq_left (hcond.2 hA), ite_eq_left hA, if_congr (hP Y (hcond.2 hA).1) rfl rfl,
        hq_eq, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm Q 2, pow_mul, hnorm_sC,
        norm_prod, ← Finset.prod_pow]
      simp only [hreg_eq]
      split_ifs <;> ring
    · simp [ite_eq_right (mt hcond.1 hA), ite_eq_right hA]
  rw [Finset.sum_congr rfl fun Y _ => hterm_Y Y,
    sum_agreeOff_comp domEmb X fun z => (((2 : ℝ) ^ plusCount W bits S)⁻¹) ^ Q *
      ((if P (fun q => z (.inl (q, ⟨0, hW⟩))) then (1 : ℝ) else 0) *
        ∏ q : Fin Q, ‖(Circuit.run C (X ∘ blockEmb (regOff q) (L.layout q).reg_end)).ofLp
          (fun i => z (.inl (q, i)))‖ ^ 2)]
  let eSplit : (((Fin Q × Fin W) ⊕ (Fin Q × {j : Fin S // j ∈ freeS})) → Bool) ≃
      (Fin Q → Fin W → Bool) × ((Fin Q × {j : Fin S // j ∈ freeS}) → Bool) :=
    (Equiv.sumArrowEquivProdArrow _ _ Bool).trans
      (Equiv.prodCongr (Equiv.curry (Fin Q) (Fin W) Bool) (Equiv.refl _))
  rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type]
  have hcard_anc : (Fintype.card ((Fin Q × {j : Fin S // j ∈ freeS}) → Bool) : ℝ) =
      ((2 : ℝ) ^ plusCount W bits S) ^ Q := by
    simp [hfreeS_card, pow_mul']
  simp only [eSplit, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply,
    Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.curry_symm_apply,
    Function.uncurry_apply_pair, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_anc,
    ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ plusCount W bits S ≠ 0),
    one_pow, one_mul]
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
