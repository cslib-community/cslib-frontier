/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.CriticalPath
public import CslibFrontier.Computability.MCSP.SharpMagnification.HashComposition
import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.InnerSize
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Optimality of `2n` for `B₂` Almost-Universal Hashes and Tight Binary-Tree Encoders

This module establishes matching unconditional lower and upper bounds around the `2n` gate
threshold for full binary circuits `B₂` (`Cslib.Circuits.fullSignature 2 Bool`):

1. **Unconditional `2n - 2m - 1` `B₂` hash optimality lower bound (`HashOptimality` §1):**
   Every `B₂` circuit `C : Circuit (fullSignature 2 Bool) n m` of size `s` (even with arbitrary
   nonlinear gates) induces at least `2 * n - s - 2 * m - 1` colliding unordered pairs in the
   `(n + 1)`-element Hamming-ball `weightLeOne n`
   (`two_mul_sub_two_mul_le_card_collisions_weightLeOne`).
   Consequently, no `B₂` circuit of size `< 2 * n - 2 * m - 1` is injective on `weightLeOne n`
   (`not_injOn_weightLeOne_of_size_lt`), and every `AlmostUniversalHashB2 n m s ε` (`1 ≤ n`) has
   collision probability at least `2 * (2 * n - s - 2 * m - 1) / ((n + 1) * n)`
   (`almostUniversalHashB2_err_ge`), proving CLY22's `2n + o(n)` hash size is optimal up to `o(n)`.

2. **Tight `2n - log₂ n - 2` binary-tree XOR encoder (`exists_b2Circuit_binaryIndexEncoder`):**
   Using divide-and-conquer XOR folding over `2 ^ k` inputs (`1 ≤ k`), all `k` coordinate-index
   bits of `unitVec i` are computed in at most `2 * 2 ^ k - k - 3` `B₂` gates. Over bipartite
   weight-2 inputs `L × R ⊆ W_{\le 2}`, this encodes `(i, j)` in `2n - 2 log₂ n - 2` gates
   (`exists_b2Circuit_bipartiteIndexEncoder`), giving an unconditional `2n + s_G - 2 log₂ n - 6`
   upper bound for any graph `G` (`exists_b2Circuit_bipartiteGraph_le`) and a `2n - 7` `B₂`
   circuit for the bipartite inner-product graph (`exists_b2Circuit_innerProduct_bipartite_le`).
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.Circuits Cslib.BitString Finset
open scoped NNReal

section WeightLeOne

/-- The `i`-th unit basis vector in `BitString n`. -/
@[expose] def unitVec {n : ℕ} (i : Fin n) : BitString n :=
  fun j => decide (j = i)

@[simp] theorem unitVec_self {n : ℕ} (i : Fin n) : unitVec i i = true := by
  simp [unitVec]

@[simp] theorem unitVec_of_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) : unitVec i j = false := by
  simp [unitVec, h]

theorem unitVec_eq_update {n : ℕ} (i : Fin n) :
    unitVec i = Function.update (fun _ => false) i true := by
  funext j
  by_cases h : j = i <;> simp [unitVec, h]

theorem unitVec_ne_zero {n : ℕ} (i : Fin n) : unitVec i ≠ fun _ => false := by
  intro h
  have := congrFun h i
  simp at this

theorem unitVec_injective {n : ℕ} : Function.Injective (unitVec (n := n)) := by
  intro i j h
  by_contra hne
  have := congrFun h i
  simp [hne] at this

/-- The `(n + 1)`-element set of Boolean inputs of Hamming weight at most `1`. -/
@[expose] def weightLeOne (n : ℕ) : Finset (BitString n) :=
  insert (fun _ => false) (Finset.univ.image unitVec)

@[simp] theorem zero_mem_weightLeOne (n : ℕ) :
    (fun _ => false) ∈ weightLeOne n :=
  mem_insert_self _ _

@[simp] theorem unitVec_mem_weightLeOne {n : ℕ} (i : Fin n) :
    unitVec i ∈ weightLeOne n :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))

theorem card_weightLeOne (n : ℕ) : (weightLeOne n).card = n + 1 := by
  have hnot : (fun _ : Fin n => false) ∉ Finset.univ.image unitVec := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    intro i hi
    exact unitVec_ne_zero i hi
  rw [weightLeOne, card_insert_of_notMem hnot, card_image_of_injective _ unitVec_injective,
    card_fin]

theorem card_offDiag_weightLeOne (n : ℕ) : (weightLeOne n).offDiag.card = (n + 1) * n := by
  rw [offDiag_card, card_weightLeOne, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]

end WeightLeOne

section OutputCriticalPath

variable {σ : Signature} {n m : ℕ}

private def hashPathAux (C : Circuit σ n m) : ℕ → Wire n C.size → List (Wire n C.size)
  | 0, v => [v]
  | fuel + 1, v =>
      if v ∈ C.outputsFinset then [v]
      else match C.uniqueReaderSlot v with
        | some s => v :: hashPathAux C fuel (.gate s.1)
        | none => [v]

private theorem hashPathAux_succ_of_mem {C : Circuit σ n m} {fuel : ℕ} {v : Wire n C.size}
    (hv : v ∈ C.outputsFinset) : hashPathAux C (fuel + 1) v = [v] := by
  simp [hashPathAux, hv]

private theorem hashPathAux_succ_of_none {C : Circuit σ n m} {fuel : ℕ} {v : Wire n C.size}
    (hv : v ∉ C.outputsFinset) (hu : C.uniqueReaderSlot v = none) :
    hashPathAux C (fuel + 1) v = [v] := by
  simp [hashPathAux, hv, hu]

private theorem hashPathAux_succ_of_some {C : Circuit σ n m} {fuel : ℕ} {v : Wire n C.size}
    {s : C.Slot} (hv : v ∉ C.outputsFinset) (hu : C.uniqueReaderSlot v = some s) :
    hashPathAux C (fuel + 1) v = v :: hashPathAux C fuel (.gate s.1) := by
  simp [hashPathAux, hv, hu]

private theorem hashPathAux_ne_nil (C : Circuit σ n m) (fuel : ℕ) (v : Wire n C.size) :
    hashPathAux C fuel v ≠ [] := by
  cases fuel with
  | zero => simp [hashPathAux]
  | succ fuel =>
    by_cases hv : v ∈ C.outputsFinset
    · simp [hashPathAux_succ_of_mem hv]
    · cases hu : C.uniqueReaderSlot v with
      | none => simp [hashPathAux_succ_of_none hv hu]
      | some s => simp [hashPathAux_succ_of_some hv hu]

private theorem head_hashPathAux (C : Circuit σ n m) (fuel : ℕ) (v : Wire n C.size) :
    (hashPathAux C fuel v).head (hashPathAux_ne_nil C fuel v) = v := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    by_cases hv : v ∈ C.outputsFinset
    · simp [hashPathAux_succ_of_mem hv]
    · cases hu : C.uniqueReaderSlot v with
      | none => simp [hashPathAux_succ_of_none hv hu]
      | some s => simp [hashPathAux_succ_of_some hv hu]

private theorem rank_lt_of_mem_tail_hashPathAux (C : Circuit σ n m) :
    ∀ (fuel : ℕ) (v w : Wire n C.size), w ∈ (hashPathAux C fuel v).tail → v.rank < w.rank
  | 0, _, _, hw => by simp [hashPathAux] at hw
  | fuel + 1, v, w, hw => by
    by_cases hv : v ∈ C.outputsFinset
    · simp [hashPathAux_succ_of_mem hv] at hw
    · cases hu : C.uniqueReaderSlot v with
      | none => simp [hashPathAux_succ_of_none hv hu] at hw
      | some s =>
        rw [hashPathAux_succ_of_some hv hu, List.tail_cons] at hw
        have hstep : v.rank < (Wire.gate s.1 : Wire n C.size).rank :=
          C.rank_lt_of_slotWire_eq
            (C.mem_slotReaders.mp (by simp [C.uniqueReaderSlot_eq_some_iff.mp hu]))
        have hcons := (List.cons_head_tail (hashPathAux_ne_nil C fuel (.gate s.1))).symm
        rw [hcons, List.mem_cons] at hw
        rcases hw with rfl | htail
        · rwa [head_hashPathAux]
        · exact hstep.trans (rank_lt_of_mem_tail_hashPathAux C fuel (.gate s.1) w htail)

private theorem getLast_hashPathAux_spec (C : Circuit σ n m) :
    ∀ (fuel : ℕ) (v : Wire n C.size), C.size ≤ fuel + v.rank →
      let r := (hashPathAux C fuel v).getLast (hashPathAux_ne_nil C fuel v)
      r ∈ C.outputsFinset ∨ C.outDeg r ≠ 1
  | 0, v, h => by
    have h0 : C.outDeg v = 0 := C.outDeg_eq_zero_iff.2 fun s hs => by
      have := C.rank_lt_of_slotWire_eq hs
      have := (Wire.gate s.1 : Wire n C.size).rank_le
      omega
    simp [hashPathAux, h0]
  | fuel + 1, v, h => by
    by_cases hv : v ∈ C.outputsFinset
    · simp [hashPathAux_succ_of_mem hv, hv]
    · cases hu : C.uniqueReaderSlot v with
      | none =>
        simp [hashPathAux_succ_of_none hv hu, C.uniqueReaderSlot_eq_none_iff.mp hu]
      | some s =>
        have hstep : v.rank < (Wire.gate s.1 : Wire n C.size).rank :=
          C.rank_lt_of_slotWire_eq
            (C.mem_slotReaders.mp (by simp [C.uniqueReaderSlot_eq_some_iff.mp hu]))
        have hcons := getLast_hashPathAux_spec C fuel (.gate s.1) (by omega)
        simpa [hashPathAux_succ_of_some hv hu,
          List.getLast_cons (hashPathAux_ne_nil C fuel (.gate s.1))] using hcons

private theorem mem_dropLast_hashPathAux_spec (C : Circuit σ n m) :
    ∀ (fuel : ℕ) (v w : Wire n C.size), w ∈ (hashPathAux C fuel v).dropLast →
      w ∉ C.outputsFinset ∧ ∃ s : C.Slot, C.slotReaders w = [s] ∧
        .gate s.1 ∈ hashPathAux C fuel v
  | 0, _, _, hw => by simp [hashPathAux] at hw
  | fuel + 1, v, w, hw => by
    by_cases hv : v ∈ C.outputsFinset
    · simp [hashPathAux_succ_of_mem hv] at hw
    · cases hu : C.uniqueReaderSlot v with
      | none => simp [hashPathAux_succ_of_none hv hu] at hw
      | some s =>
        have hne := hashPathAux_ne_nil C fuel (.gate s.1)
        rw [hashPathAux_succ_of_some hv hu, List.dropLast_cons_of_ne_nil hne, List.mem_cons] at hw
        rw [hashPathAux_succ_of_some hv hu]
        rcases hw with rfl | hw'
        · refine ⟨hv, s, C.uniqueReaderSlot_eq_some_iff.mp hu, List.mem_cons_of_mem _ ?_⟩
          simpa [head_hashPathAux] using List.head_mem hne
        · obtain ⟨hno, s', hs', hmem⟩ := mem_dropLast_hashPathAux_spec C fuel (.gate s.1) w hw'
          exact ⟨hno, s', hs', List.mem_cons_of_mem _ hmem⟩

private def hashPath (C : Circuit σ n m) (x : Fin n) : List (Wire n C.size) :=
  hashPathAux C C.size (.input x)

private theorem hashPath_ne_nil (C : Circuit σ n m) (x : Fin n) : hashPath C x ≠ [] :=
  hashPathAux_ne_nil C C.size (.input x)

private def hashEndpoint (C : Circuit σ n m) (x : Fin n) : Wire n C.size :=
  (hashPath C x).getLast (hashPath_ne_nil C x)

private theorem hashEndpoint_mem (C : Circuit σ n m) (x : Fin n) :
    hashEndpoint C x ∈ hashPath C x :=
  List.getLast_mem (hashPath_ne_nil C x)

private theorem hashEndpoint_spec (C : Circuit σ n m) (x : Fin n) :
    hashEndpoint C x ∈ C.outputsFinset ∨ C.outDeg (hashEndpoint C x) ≠ 1 :=
  getLast_hashPathAux_spec C C.size (.input x) (by simp)

private theorem gate_mem_hashPath_of_dropLast (C : Circuit σ n m) (i : Fin n)
    {k : Fin C.size} {a : Fin (σ.Arity (C.program.lines k).op)}
    (hk : Wire.gate k ∉ hashPath C i) :
    (C.program.lines k).wires a ∉ (hashPath C i).dropLast := by
  intro hv
  obtain ⟨_, s, hs, hmem⟩ := mem_dropLast_hashPathAux_spec C C.size (.input i) _ hv
  have hslot : ⟨k, a⟩ ∈ C.slotReaders ((C.program.lines k).wires a) := C.mem_slotReaders.mpr rfl
  rw [hs, List.mem_singleton] at hslot
  have hk_eq : k = s.1 := congrArg Sigma.fst hslot
  exact hk (hk_eq ▸ hmem)

private theorem input_not_mem_dropLast_eq_endpoint (C : Circuit σ n m) (i : Fin n)
    (hnot : Wire.input i ∉ (hashPath C i).dropLast) :
    hashEndpoint C i = .input i := by
  have hne := hashPath_ne_nil C i
  have hdl : (hashPath C i).dropLast ++ [hashEndpoint C i] = hashPath C i :=
    List.dropLast_append_getLast hne
  have hhd : (hashPath C i).head hne = .input i := head_hashPathAux C C.size (.input i)
  have hmem : Wire.input i ∈ (hashPath C i).dropLast ++ [hashEndpoint C i] := by
    rw [hdl, ← hhd]
    exact List.head_mem hne
  rw [List.mem_append, List.mem_singleton] at hmem
  exact (hmem.resolve_left hnot).symm

private theorem not_mem_dropLast_of_mem_outputsFinset (C : Circuit σ n m) (i : Fin n)
    (j : Fin m) : C.outputs j ∉ (hashPath C i).dropLast := fun h =>
  (mem_dropLast_hashPathAux_spec C C.size (.input i) _ h).1 (C.mem_outputsFinset.mpr ⟨j, rfl⟩)

private theorem gate_not_mem_hashPath_of_not_dropLast (C : Circuit σ n m) (i : Fin n)
    {k : Fin C.size} (hk : Wire.gate k ∉ (hashPath C i).dropLast)
    (hkr : Wire.gate k ≠ hashEndpoint C i) :
    Wire.gate k ∉ hashPath C i := fun hmem => by
  rw [← List.dropLast_append_getLast (hashPath_ne_nil C i), List.mem_append,
    List.mem_singleton] at hmem
  rcases hmem with hdl | hlast
  · exact hk hdl
  · exact hkr hlast

private theorem trace_unitVec_eq_zero_of_trace_eq (C : Circuit σ n m)
    (I : Interpretation σ Bool) (i : Fin n)
    (hEq : C.program.trace I (unitVec i) (hashEndpoint C i) =
      C.program.trace I (fun _ => false) (hashEndpoint C i)) :
    ∀ w : Wire n C.size, w ∉ (hashPath C i).dropLast →
      C.program.trace I (unitVec i) w = C.program.trace I (fun _ => false) w := by
  intro w
  refine C.program.wire_induction (P := fun w => w ∉ (hashPath C i).dropLast →
    C.program.trace I (unitVec i) w = C.program.trace I (fun _ => false) w)
    (fun z hz => ?_) (fun k ih hk => ?_) w
  · by_cases hzi : z = i
    · subst hzi
      rw [← input_not_mem_dropLast_eq_endpoint C z hz]
      exact hEq
    · simp [unitVec_of_ne hzi]
  · by_cases hkr : Wire.gate k = hashEndpoint C i
    · simpa [hkr] using hEq
    · have hkpath := gate_not_mem_hashPath_of_not_dropLast C i hk hkr
      rw [C.program.trace_gate, C.program.trace_gate]
      exact congrArg _ (funext fun a => ih a (gate_mem_hashPath_of_dropLast C i hkpath))

private theorem eval_unitVec_eq_zero_of_trace_eq (C : Circuit σ n m)
    (I : Interpretation σ Bool) (i : Fin n)
    (hEq : C.program.trace I (unitVec i) (hashEndpoint C i) =
      C.program.trace I (fun _ => false) (hashEndpoint C i)) :
    C.eval I (unitVec i) = C.eval I (fun _ => false) :=
  funext fun j =>
    trace_unitVec_eq_zero_of_trace_eq C I i hEq (C.outputs j)
      (not_mem_dropLast_of_mem_outputsFinset C i j)

private theorem trace_unitVec_eq_unitVec_of_trace_eq (C : Circuit σ n m)
    (I : Interpretation σ Bool) {i j : Fin n} {r : Wire n C.size}
    (hi : hashEndpoint C i = r) (hj : hashEndpoint C j = r)
    (hEq : C.program.trace I (unitVec i) r = C.program.trace I (unitVec j) r) :
    ∀ w : Wire n C.size, w ∉ (hashPath C i).dropLast → w ∉ (hashPath C j).dropLast →
      C.program.trace I (unitVec i) w = C.program.trace I (unitVec j) w := by
  intro w
  refine C.program.wire_induction (P := fun w =>
    w ∉ (hashPath C i).dropLast → w ∉ (hashPath C j).dropLast →
    C.program.trace I (unitVec i) w = C.program.trace I (unitVec j) w)
    (fun z hzi hzj => ?_) (fun k ih hki hkj => ?_) w
  · by_cases hiz : z = i
    · subst hiz
      simpa [hi.symm.trans (input_not_mem_dropLast_eq_endpoint C z hzi)] using hEq
    · by_cases hjz : z = j
      · subst hjz
        simpa [hj.symm.trans (input_not_mem_dropLast_eq_endpoint C z hzj)] using hEq
      · simp [unitVec_of_ne hiz, unitVec_of_ne hjz]
  · by_cases hkr : Wire.gate k = r
    · simpa [hkr] using hEq
    · have hkip := gate_not_mem_hashPath_of_not_dropLast C i hki (hi.symm ▸ hkr)
      have hkjp := gate_not_mem_hashPath_of_not_dropLast C j hkj (hj.symm ▸ hkr)
      rw [C.program.trace_gate, C.program.trace_gate]
      exact congrArg _ (funext fun a =>
        ih a (gate_mem_hashPath_of_dropLast C i hkip)
          (gate_mem_hashPath_of_dropLast C j hkjp))

private theorem eval_unitVec_eq_unitVec_of_trace_eq (C : Circuit σ n m)
    (I : Interpretation σ Bool) {i j : Fin n} {r : Wire n C.size}
    (hi : hashEndpoint C i = r) (hj : hashEndpoint C j = r)
    (hEq : C.program.trace I (unitVec i) r = C.program.trace I (unitVec j) r) :
    C.eval I (unitVec i) = C.eval I (unitVec j) :=
  funext fun o =>
    trace_unitVec_eq_unitVec_of_trace_eq C I hi hj hEq (C.outputs o)
      (not_mem_dropLast_of_mem_outputsFinset C i o) (not_mem_dropLast_of_mem_outputsFinset C j o)

end OutputCriticalPath

section HashLowerBound

variable {σ : Signature} {n m : ℕ}

private theorem input_hashEndpoint_gate_of_deg_one (C : Circuit σ n m) (hnoDead : C.NoDeadGates)
    {i : Fin n} (hdeg : C.outDeg (.input i) = 1) (hout : Wire.input i ∉ C.outputsFinset) :
    ∃ k : Fin C.size, hashEndpoint C i = .gate k ∧
      2 ≤ C.outDeg (.gate k) + (if Wire.gate k ∈ C.outputsFinset then 2 else 0) := by
  obtain ⟨s, hs⟩ := C.outDeg_eq_one_iff.mp hdeg
  have hne0 : C.size ≠ 0 := fun hz => (hz ▸ s.1).elim0
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero hne0
  have hu : C.uniqueReaderSlot (.input i) = some s := C.uniqueReaderSlot_eq_some_iff.mpr hs
  have hp : hashPath C i = .input i :: hashPathAux C f (.gate s.1) := by
    change hashPathAux C C.size (.input i) = _
    conv_lhs => arg 2; rw [hf]
    exact hashPathAux_succ_of_some hout hu
  have htail : hashEndpoint C i ∈ (hashPath C i).tail := by
    have hlast : hashEndpoint C i =
        (hashPathAux C f (.gate s.1)).getLast (hashPathAux_ne_nil C f (.gate s.1)) := by
      simp only [hashEndpoint, hp]
      exact List.getLast_cons (hashPathAux_ne_nil C f (.gate s.1))
    rw [hp, List.tail_cons, hlast]
    exact List.getLast_mem _
  have hr : 0 < (hashEndpoint C i).rank := by
    simpa using rank_lt_of_mem_tail_hashPathAux C C.size (.input i) (hashEndpoint C i) htail
  cases hend : hashEndpoint C i with
  | input z => simp [hend] at hr
  | gate k =>
    refine ⟨k, rfl, ?_⟩
    rcases hashEndpoint_spec C i with hmemOut | hne1
    · rw [hend] at hmemOut
      simp [hmemOut]
    · rw [hend] at hne1
      by_cases hk0 : C.outDeg (.gate k) = 0
      · simp [hnoDead k hk0]
      · omega

private theorem input_wire_degree_lower (C : Circuit σ n m) :
    let N0 := Finset.univ.filter fun i : Fin n =>
      C.outDeg (.input i) = 0 ∧ Wire.input i ∉ C.outputsFinset
    let N1 := Finset.univ.filter fun i : Fin n =>
      C.outDeg (.input i) = 1 ∧ Wire.input i ∉ C.outputsFinset
    2 * n - 2 * N0.card - N1.card ≤
      ∑ i : Fin n, (C.outDeg (.input i) + if Wire.input i ∈ C.outputsFinset then 2 else 0) := by
  intro N0 N1
  let bonus : Wire n C.size → ℕ := fun v => if v ∈ C.outputsFinset then 2 else 0
  let N2 := Finset.univ.filter fun i : Fin n =>
    2 ≤ C.outDeg (.input i) ∨ Wire.input i ∈ C.outputsFinset
  have h01 : Disjoint N0 N1 := disjoint_left.mpr fun i h0 h1 => by
    rcases mem_filter.mp h0 with ⟨_, h0d, _⟩
    rcases mem_filter.mp h1 with ⟨_, h1d, _⟩
    omega
  have h012 : Disjoint (N0 ∪ N1) N2 := disjoint_left.mpr fun i h01' h2 => by
    rcases mem_filter.mp h2 with ⟨_, h2d⟩
    rcases mem_union.mp h01' with h0 | h1
    · rcases mem_filter.mp h0 with ⟨_, h0d, h0o⟩
      rcases h2d with h | h <;> [omega; exact h0o h]
    · rcases mem_filter.mp h1 with ⟨_, h1d, h1o⟩
      rcases h2d with h | h <;> [omega; exact h1o h]
  have huniv : (N0 ∪ N1) ∪ N2 = Finset.univ := by
    ext i
    simp only [N0, N1, N2, mem_union, mem_filter, mem_univ, true_and, iff_true]
    by_cases ho : Wire.input i ∈ C.outputsFinset
    · exact Or.inr (Or.inr ho)
    · by_cases h0 : C.outDeg (.input i) = 0
      · exact Or.inl (Or.inl ⟨h0, ho⟩)
      · by_cases h1 : C.outDeg (.input i) = 1
        · exact Or.inl (Or.inr ⟨h1, ho⟩)
        · exact Or.inr (Or.inl (by omega))
  have hpart : N0.card + N1.card + N2.card = n := by
    rw [← card_union_of_disjoint h01, ← card_union_of_disjoint h012, huniv, card_fin]
  let f : Fin n → ℕ := fun i => C.outDeg (.input i) + bonus (.input i)
  have h1 : N1.card ≤ ∑ i ∈ N1, f i := by
    simpa [Finset.sum_const, smul_eq_mul] using
      Finset.card_nsmul_le_sum N1 f 1 fun i hi => by
        rcases (mem_filter.mp hi).2 with ⟨hdeg, _⟩
        simp [f, hdeg]
  have h2 : 2 * N2.card ≤ ∑ i ∈ N2, f i := by
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using
      Finset.card_nsmul_le_sum N2 f 2 fun i hi => by
        rcases (mem_filter.mp hi).2 with h | h
        · simp [f, bonus]; omega
        · simp [f, bonus, h]
  have hsum_le : ∑ i ∈ N1 ∪ N2, f i ≤ ∑ i : Fin n, f i :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have h12 : Disjoint N1 N2 := (disjoint_union_left.mp h012).2
  rw [sum_union h12] at hsum_le
  change _ ≤ ∑ i : Fin n, f i
  omega

private theorem gate_wire_degree_lower (C : Circuit σ n m) (hnoDead : C.NoDeadGates) :
    let R := Finset.univ.filter fun k : Fin C.size =>
      2 ≤ C.outDeg (.gate k) + (if Wire.gate k ∈ C.outputsFinset then 2 else 0)
    C.size + R.card ≤
      ∑ k : Fin C.size, (C.outDeg (.gate k) + if Wire.gate k ∈ C.outputsFinset then 2 else 0) := by
  intro R
  let g : Fin C.size → ℕ := fun k =>
    C.outDeg (.gate k) + if Wire.gate k ∈ C.outputsFinset then 2 else 0
  have hR : 2 * R.card ≤ ∑ k ∈ R, g k := by
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.card_nsmul_le_sum R g 2 fun k hk =>
      (mem_filter.mp hk).2
  have hRc : Rᶜ.card ≤ ∑ k ∈ Rᶜ, g k := by
    simpa [Finset.sum_const, smul_eq_mul] using Finset.card_nsmul_le_sum Rᶜ g 1 fun k _ => by
      by_cases hk : C.outDeg (.gate k) = 0
      · simp [g, hnoDead k hk]
      · simp [g]; omega
  have hcard : R.card + Rᶜ.card = C.size := by
    rw [card_compl, add_tsub_cancel_of_le (by simpa using card_le_univ R), Fintype.card_fin]
  rw [← sum_add_sum_compl R g]
  omega

private theorem wire_counting_hash (C : Circuit σ n m) (hfan : C.FanInAtMost 2)
    (hnoDead : C.NoDeadGates) :
    let N0 := Finset.univ.filter fun i : Fin n =>
      C.outDeg (.input i) = 0 ∧ Wire.input i ∉ C.outputsFinset
    let N1 := Finset.univ.filter fun i : Fin n =>
      C.outDeg (.input i) = 1 ∧ Wire.input i ∉ C.outputsFinset
    let R := Finset.univ.filter fun k : Fin C.size =>
      2 ≤ C.outDeg (.gate k) + (if Wire.gate k ∈ C.outputsFinset then 2 else 0)
    2 * n + R.card ≤ C.size + 2 * m + 2 * N0.card + N1.card := by
  intro N0 N1 R
  let bonus : Wire n C.size → ℕ := fun v => if v ∈ C.outputsFinset then 2 else 0
  have hin := input_wire_degree_lower C
  have hgate := gate_wire_degree_lower C hnoDead
  have hsplit : (∑ v : Wire n C.size, (C.outDeg v + bonus v)) =
      (∑ i : Fin n, (C.outDeg (.input i) + bonus (.input i))) +
        ∑ k : Fin C.size, (C.outDeg (.gate k) + bonus (.gate k)) := by
    have heq : (Finset.univ : Finset (Wire n C.size)) =
        (Finset.univ.image Wire.input) ∪ (Finset.univ.image Wire.gate) := by
      ext v; cases v <;> simp
    rw [heq, sum_union (by
      rw [disjoint_left]; intro v h1 h2; obtain ⟨_, _, rfl⟩ := mem_image.mp h1; simp at h2)]
    rw [sum_image (fun _ _ _ _ h => Wire.input.inj h),
      sum_image (fun _ _ _ _ h => Wire.gate.inj h)]
  have hupper : (∑ v : Wire n C.size, (C.outDeg v + bonus v)) ≤ 2 * C.size + 2 * m := by
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add (C.sum_outDeg_le_of_fanInAtMost hfan)
      (by simpa [bonus, Nat.mul_comm] using Nat.mul_le_mul_left 2 C.card_outputsFinset_le)
  dsimp only [bonus] at hsplit hupper
  dsimp only [N0, N1, R]
  omega

open Classical in
private theorem fiber_collisions_ge (C : Circuit σ n m) (I : Interpretation σ Bool)
    (k : Fin C.size) (S : Finset (Fin n)) (hS : ∀ i ∈ S, hashEndpoint C i = .gate k) :
    let zero : BitString n := fun _ => false
    let Coll := (weightLeOne n).offDiag.filter fun p => C.eval I p.1 = C.eval I p.2
    let fZ : Fin n → BitString n × BitString n := fun i => (unitVec i, zero)
    let fZ' : Fin n → BitString n × BitString n := fun i => (zero, unitVec i)
    let pairs (A B : Finset (Fin n)) : Finset (BitString n × BitString n) :=
      (A.image fZ ∪ A.image fZ') ∪ B.offDiag.image fun q => (unitVec q.1, unitVec q.2)
    2 * (S.card - 1) ≤ (pairs
      (S.filter fun i => C.program.trace I (unitVec i) (.gate k) =
        C.program.trace I zero (.gate k))
      (S.filter fun i => C.program.trace I (unitVec i) (.gate k) ≠
        C.program.trace I zero (.gate k))).card ∧
    pairs
      (S.filter fun i => C.program.trace I (unitVec i) (.gate k) =
        C.program.trace I zero (.gate k))
      (S.filter fun i => C.program.trace I (unitVec i) (.gate k) ≠
        C.program.trace I zero (.gate k)) ⊆ Coll := by
  intro zero Coll fZ fZ' pairs
  set A := S.filter fun i =>
    C.program.trace I (unitVec i) (.gate k) = C.program.trace I zero (.gate k)
  set B := S.filter fun i =>
    C.program.trace I (unitVec i) (.gate k) ≠ C.program.trace I zero (.gate k)
  have hS_eq : A.card + B.card = S.card := by
    simpa [A, B] using Finset.card_filter_add_card_filter_not
      (fun i => C.program.trace I (unitVec i) (.gate k) = C.program.trace I zero (.gate k))
      (s := S)
  have hinjZ : Function.Injective fZ := fun _ _ h => unitVec_injective (congrArg Prod.fst h)
  have hinjZ' : Function.Injective fZ' := fun _ _ h => unitVec_injective (congrArg Prod.snd h)
  have hinjP : Function.Injective fun q : Fin n × Fin n => (unitVec q.1, unitVec q.2) :=
    fun _ _ h => Prod.ext (unitVec_injective (congrArg Prod.fst h))
      (unitVec_injective (congrArg Prod.snd h))
  have hd1 : Disjoint (A.image fZ) (A.image fZ') := by
    rw [disjoint_left]; intro p h1 h2
    obtain ⟨i, _, rfl⟩ := mem_image.mp h1; obtain ⟨j, _, heq⟩ := mem_image.mp h2
    exact unitVec_ne_zero i (congrArg Prod.fst heq).symm
  have hd2 : Disjoint (A.image fZ ∪ A.image fZ')
      (B.offDiag.image fun q => (unitVec q.1, unitVec q.2)) := by
    rw [disjoint_left]; intro p h1 h2
    obtain ⟨q, _, rfl⟩ := mem_image.mp h2
    simp only [mem_union, mem_image] at h1
    rcases h1 with ⟨i, _, heq⟩ | ⟨i, _, heq⟩
    · exact unitVec_ne_zero q.2 (congrArg Prod.snd heq).symm
    · exact unitVec_ne_zero q.1 (congrArg Prod.fst heq).symm
  have hcardP : (pairs A B).card =
      2 * A.card + (B.card * B.card - B.card) := by
    simp only [pairs, card_union_of_disjoint hd2, card_union_of_disjoint hd1,
      card_image_of_injective _ hinjZ, card_image_of_injective _ hinjZ',
      card_image_of_injective _ hinjP, offDiag_card]
    omega
  have hcardB : 2 * B.card ≤ B.card * B.card - B.card + 2 := by
    rcases B.card with _ | _ | c
    · simp
    · simp
    · have h1 : (c + 2) * (c + 2) - (c + 2) = (c + 2) * (c + 1) := by
        rw [show (c + 2) * (c + 2) = (c + 2) * (c + 1) + (c + 2) by ring, Nat.add_sub_cancel]
      rw [h1]; nlinarith
  refine ⟨by rw [hcardP]; omega, ?_⟩
  intro p hp
  simp only [pairs, mem_union, mem_image] at hp
  rcases hp with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨q, hq, rfl⟩
  · have hiA := mem_filter.mp hi
    have htr := eval_unitVec_eq_zero_of_trace_eq C I i (by simpa [hS i hiA.1] using hiA.2)
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨unitVec_mem_weightLeOne i, zero_mem_weightLeOne n,
      unitVec_ne_zero i⟩, htr⟩
  · have hiA := mem_filter.mp hi
    have htr := eval_unitVec_eq_zero_of_trace_eq C I i (by simpa [hS i hiA.1] using hiA.2)
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨zero_mem_weightLeOne n, unitVec_mem_weightLeOne i,
      (unitVec_ne_zero i).symm⟩, htr.symm⟩
  · have hq' := mem_offDiag.mp hq
    have hiB' := mem_filter.mp hq'.1; have hjB' := mem_filter.mp hq'.2.1
    have htr : C.program.trace I (unitVec q.1) (.gate k) =
        C.program.trace I (unitVec q.2) (.gate k) := by
      cases hiV : C.program.trace I (unitVec q.1) (.gate k) <;>
        cases hjV : C.program.trace I (unitVec q.2) (.gate k) <;>
        cases hzV : C.program.trace I zero (.gate k) <;> simp_all
    have hev := eval_unitVec_eq_unitVec_of_trace_eq C I (hS q.1 hiB'.1) (hS q.2 hjB'.1) htr
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨unitVec_mem_weightLeOne q.1, unitVec_mem_weightLeOne q.2,
      fun h => hq'.2.2 (unitVec_injective h)⟩, hev⟩

open Classical in
private theorem iso_collisions_eq (C : Circuit σ n m) (I : Interpretation σ Bool)
    (N0 : Finset (Fin n)) (hN0 : ∀ i ∈ N0, C.outDeg (.input i) = 0 ∧
      Wire.input i ∉ C.outputsFinset) :
    let zero : BitString n := fun _ => false
    let Coll := (weightLeOne n).offDiag.filter fun p => C.eval I p.1 = C.eval I p.2
    let W0 := insert zero (N0.image unitVec)
    W0.offDiag.card = N0.card * N0.card + N0.card ∧ W0.offDiag ⊆ Coll := by
  intro zero Coll W0
  have hnot : zero ∉ N0.image unitVec := by
    simp only [mem_image, not_exists, not_and]
    intro i _ hi
    exact unitVec_ne_zero i hi
  have hcardW : W0.card = N0.card + 1 := by
    dsimp only [W0]
    rw [card_insert_of_notMem hnot, card_image_of_injective _ unitVec_injective]
  have hoff : W0.offDiag.card = N0.card * N0.card + N0.card := by
    rw [offDiag_card, hcardW, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    ring
  refine ⟨hoff, fun p hp => ?_⟩
  rw [mem_offDiag] at hp
  have hconst : ∀ x ∈ W0, C.eval I x = C.eval I zero := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hmem
    · rfl
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hmem
      have hi' := hN0 i hi
      rw [unitVec_eq_update]
      exact C.eval_update_of_outDeg_input_eq_zero I hi'.1 hi'.2 _ true
  have hw1 : p.1 ∈ weightLeOne n := by
    rcases mem_insert.mp hp.1 with h0 | hmem
    · rw [h0]; exact zero_mem_weightLeOne n
    · obtain ⟨i, _, hi⟩ := mem_image.mp hmem; rw [← hi]; exact unitVec_mem_weightLeOne i
  have hw2 : p.2 ∈ weightLeOne n := by
    rcases mem_insert.mp hp.2.1 with h0 | hmem
    · rw [h0]; exact zero_mem_weightLeOne n
    · obtain ⟨i, _, hi⟩ := mem_image.mp hmem; rw [← hi]; exact unitVec_mem_weightLeOne i
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hw1, hw2, hp.2.2⟩,
    (hconst p.1 hp.1).trans (hconst p.2 hp.2.1).symm⟩

open Classical in
private theorem fiberSet_mem_witness (C : Circuit σ n m) (I : Interpretation σ Bool)
    (N1 : Finset (Fin n)) (S : Fin C.size → Finset (Fin n))
    (hS : ∀ k i, i ∈ S k ↔ i ∈ N1 ∧ hashEndpoint C i = .gate k) (k : Fin C.size) :
    let zero : BitString n := fun _ => false
    let fZ : Fin n → BitString n × BitString n := fun i => (unitVec i, zero)
    let fZ' : Fin n → BitString n × BitString n := fun i => (zero, unitVec i)
    let fiberSet : Finset (BitString n × BitString n) :=
      let A := (S k).filter fun i => C.program.trace I (unitVec i) (.gate k) =
        C.program.trace I zero (.gate k)
      let B := (S k).filter fun i => C.program.trace I (unitVec i) (.gate k) ≠
        C.program.trace I zero (.gate k)
      (A.image fZ ∪ A.image fZ') ∪ B.offDiag.image fun q => (unitVec q.1, unitVec q.2)
    ∀ p ∈ fiberSet,
      (p.1 = zero → ∃ i ∈ N1, hashEndpoint C i = .gate k ∧ p.2 = unitVec i) ∧
      (p.1 ≠ zero → ∃ i ∈ N1, hashEndpoint C i = .gate k ∧ p.1 = unitVec i) := by
  intro zero fZ fZ' fiberSet p hp
  simp only [fiberSet, mem_union, mem_image, mem_offDiag, mem_filter] at hp
  rcases hp with (⟨i, ⟨hi, _⟩, rfl⟩ | ⟨i, ⟨hi, _⟩, rfl⟩) | ⟨q, ⟨⟨hq, _⟩, _⟩, rfl⟩
  · have hi' := (hS k i).mp hi
    exact ⟨fun hz => absurd hz (unitVec_ne_zero i), fun _ => ⟨i, hi'.1, hi'.2, rfl⟩⟩
  · have hi' := (hS k i).mp hi
    exact ⟨fun _ => ⟨i, hi'.1, hi'.2, rfl⟩, fun hnz => absurd rfl hnz⟩
  · have hq' := (hS k q.1).mp hq
    exact ⟨fun hz => absurd hz (unitVec_ne_zero q.1), fun _ => ⟨q.1, hq'.1, hq'.2, rfl⟩⟩

open Classical in
private theorem card_collisions_weightLeOne_noDead (C : Circuit σ n m) (I : Interpretation σ Bool)
    (hfan : C.FanInAtMost 2) (hnoDead : C.NoDeadGates) :
    2 * (2 * n - C.size - 2 * m - 1) ≤
      ((weightLeOne n).offDiag.filter fun p => C.eval I p.1 = C.eval I p.2).card := by
  let N0 := Finset.univ.filter fun i : Fin n =>
    C.outDeg (.input i) = 0 ∧ Wire.input i ∉ C.outputsFinset
  let N1 := Finset.univ.filter fun i : Fin n =>
    C.outDeg (.input i) = 1 ∧ Wire.input i ∉ C.outputsFinset
  let R := Finset.univ.filter fun k : Fin C.size =>
    2 ≤ C.outDeg (.gate k) + (if Wire.gate k ∈ C.outputsFinset then 2 else 0)
  have hwc := wire_counting_hash C hfan hnoDead
  have hN0_spec : ∀ i ∈ N0, C.outDeg (.input i) = 0 ∧ Wire.input i ∉ C.outputsFinset :=
    fun i hi => (mem_filter.mp hi).2
  let zero : BitString n := fun _ => false
  let W0 := insert zero (N0.image unitVec)
  obtain ⟨hW0_card, hW0_sub⟩ := iso_collisions_eq C I N0 hN0_spec
  let S : Fin C.size → Finset (Fin n) := fun k => N1.filter fun i => hashEndpoint C i = .gate k
  have hS_iff : ∀ k i, i ∈ S k ↔ i ∈ N1 ∧ hashEndpoint C i = .gate k :=
    fun k i => mem_filter
  let fZ : Fin n → BitString n × BitString n := fun i => (unitVec i, zero)
  let fZ' : Fin n → BitString n × BitString n := fun i => (zero, unitVec i)
  let fiberSet (k : Fin C.size) : Finset (BitString n × BitString n) :=
    let A := (S k).filter fun i => C.program.trace I (unitVec i) (.gate k) =
      C.program.trace I zero (.gate k)
    let B := (S k).filter fun i => C.program.trace I (unitVec i) (.gate k) ≠
      C.program.trace I zero (.gate k)
    (A.image fZ ∪ A.image fZ') ∪ B.offDiag.image fun q => (unitVec q.1, unitVec q.2)
  have hfib_prop : ∀ k : Fin C.size,
      2 * ((S k).card - 1) ≤ (fiberSet k).card ∧
      fiberSet k ⊆ ((weightLeOne n).offDiag.filter fun p => C.eval I p.1 = C.eval I p.2) :=
    fun k => fiber_collisions_ge C I k (S k) fun i hi => (mem_filter.mp hi).2
  have hS_disj : Set.PairwiseDisjoint (R : Set (Fin C.size)) S := by
    intro k₁ _ k₂ _ hne
    change Disjoint (S k₁) (S k₂)
    rw [disjoint_left]; intro i h1 h2
    exact hne (Wire.gate.inj (((hS_iff k₁ i).mp h1).2.symm.trans ((hS_iff k₂ i).mp h2).2))
  have hS_union : R.biUnion S = N1 := by
    ext i; simp only [mem_biUnion, hS_iff]
    refine ⟨fun ⟨_, _, hi, _⟩ => hi, fun hi => ?_⟩
    have hi' := (mem_filter.mp hi).2
    obtain ⟨k, hk1, hk2⟩ := input_hashEndpoint_gate_of_deg_one C hnoDead hi'.1 hi'.2
    exact ⟨k, mem_filter.mpr ⟨mem_univ _, hk2⟩, hi, hk1⟩
  have hN1_sum : N1.card = ∑ k ∈ R, (S k).card := by
    rw [← hS_union, card_biUnion hS_disj]
  have hfib_disj : Set.PairwiseDisjoint (R : Set (Fin C.size)) fiberSet := by
    intro k₁ _ k₂ _ hne
    change Disjoint (fiberSet k₁) (fiberSet k₂)
    rw [disjoint_left]; intro p hp1 hp2
    obtain ⟨w1a, w1b⟩ := fiberSet_mem_witness C I N1 S hS_iff k₁ p hp1
    obtain ⟨w2a, w2b⟩ := fiberSet_mem_witness C I N1 S hS_iff k₂ p hp2
    by_cases hz : p.1 = zero
    · obtain ⟨i₁, _, he1, hp1'⟩ := w1a hz; obtain ⟨i₂, _, he2, hp2'⟩ := w2a hz
      exact hne (Wire.gate.inj (he1.symm.trans ((unitVec_injective (hp1'.symm.trans hp2')) ▸ he2)))
    · obtain ⟨i₁, _, he1, hp1'⟩ := w1b hz; obtain ⟨i₂, _, he2, hp2'⟩ := w2b hz
      exact hne (Wire.gate.inj (he1.symm.trans ((unitVec_injective (hp1'.symm.trans hp2')) ▸ he2)))
  have hfib_disj_W0 : Disjoint W0.offDiag (R.biUnion fiberSet) := by
    rw [disjoint_left]; intro p hW hF
    obtain ⟨k, _, hpk⟩ := mem_biUnion.mp hF
    obtain ⟨w1a, w1b⟩ := fiberSet_mem_witness C I N1 S hS_iff k p hpk
    rw [mem_offDiag] at hW
    by_cases hz : p.1 = zero
    · obtain ⟨i, hiN1, _, hp2⟩ := w1a hz
      rcases mem_insert.mp hW.2.1 with hpz | hmem
      · exact unitVec_ne_zero i (hp2.symm.trans hpz)
      · obtain ⟨j, hjN0, hj⟩ := mem_image.mp hmem
        obtain rfl : j = i := unitVec_injective (hj.trans hp2)
        have h0' := (mem_filter.mp hjN0).2; have h1' := (mem_filter.mp hiN1).2; omega
    · obtain ⟨i, hiN1, _, hp1⟩ := w1b hz
      rcases mem_insert.mp hW.1 with hpz | hmem
      · exact hz hpz
      · obtain ⟨j, hjN0, hj⟩ := mem_image.mp hmem
        obtain rfl : j = i := unitVec_injective (hj.trans hp1)
        have h0' := (mem_filter.mp hjN0).2; have h1' := (mem_filter.mp hiN1).2; omega
  have hunion_sub : W0.offDiag ∪ R.biUnion fiberSet ⊆
      ((weightLeOne n).offDiag.filter fun p => C.eval I p.1 = C.eval I p.2) :=
    union_subset hW0_sub (biUnion_subset.mpr fun k _ => (hfib_prop k).2)
  have hfib_sum : 2 * (N1.card - R.card) ≤ (R.biUnion fiberSet).card := by
    rw [card_biUnion hfib_disj]
    have h1 : N1.card - R.card ≤ ∑ k ∈ R, ((S k).card - 1) := by
      have hle : ∑ k ∈ R, (S k).card ≤ ∑ k ∈ R, (((S k).card - 1) + 1) :=
        Finset.sum_le_sum fun k _ => by omega
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← hN1_sum] at hle
      omega
    have h2 : 2 * ∑ k ∈ R, ((S k).card - 1) ≤ ∑ k ∈ R, (fiberSet k).card := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => (hfib_prop k).1
    omega
  have hwc' : 2 * n + R.card ≤ C.size + 2 * m + 2 * N0.card + N1.card := by convert hwc
  have hN0_quad : 4 * N0.card ≤ W0.offDiag.card + 2 := by
    rw [hW0_card]
    rcases N0.card with _ | _ | c
    · simp
    · simp
    · nlinarith
  have hcard_all : W0.offDiag.card + (R.biUnion fiberSet).card ≤
      ((weightLeOne n).offDiag.filter fun p => C.eval I p.1 = C.eval I p.2).card := by
    rw [← card_union_of_disjoint hfib_disj_W0]
    exact card_le_card hunion_sub
  by_cases hlt : C.size + 2 * m + 1 < 2 * n
  · by_cases hN0_zero : N0.card = 0
    · rw [hN0_zero] at hwc'
      omega
    · omega
  · rw [show 2 * n - C.size - 2 * m - 1 = 0 by omega]
    simp

/-- **Unconditional `2n - 2m - 1` `B₂` hash optimality lower bound:**
every `B₂` circuit `C : Circuit (fullSignature 2 Bool) n m` (even with arbitrary nonlinear gates)
induces at least `2 * (2 * n - C.size - 2 * m - 1)` colliding ordered pairs in `weightLeOne n`. -/
theorem two_mul_sub_two_mul_le_card_collisions_weightLeOne {n m : ℕ}
    (C : Circuit (fullSignature 2 Bool) n m) :
    2 * (2 * n - C.size - 2 * m - 1) ≤
      ((weightLeOne n).offDiag.filter fun p =>
        C.eval fullInterpretation p.1 = C.eval fullInterpretation p.2).card := by
  obtain ⟨C', hnoDead, hsize, heval, -⟩ := C.exists_noDeadGates
  have hcore := card_collisions_weightLeOne_noDead C' fullInterpretation
    C'.fanInAtMost_fullSignature hnoDead
  have hfilt : ((weightLeOne n).offDiag.filter fun p =>
      C'.eval fullInterpretation p.1 = C'.eval fullInterpretation p.2) =
      ((weightLeOne n).offDiag.filter fun p =>
      C.eval fullInterpretation p.1 = C.eval fullInterpretation p.2) := by
    ext p
    simp only [mem_filter]
    refine and_congr_right fun _ => ?_
    rw [heval fullInterpretation p.1, heval fullInterpretation p.2]
  rw [hfilt] at hcore
  omega

/-- **No injective `B₂` hash below `2n - 2m - 1`:** any `B₂` circuit with
`C.size + 2 * m + 1 < 2 * n` collides on some pair of distinct inputs in `weightLeOne n`. -/
theorem not_injOn_weightLeOne_of_size_lt {n m : ℕ}
    (C : Circuit (fullSignature 2 Bool) n m) (hsize : C.size + 2 * m + 1 < 2 * n) :
    ¬ Set.InjOn (C.eval fullInterpretation) (weightLeOne n : Set (BitString n)) := by
  intro hinj
  have hcard := two_mul_sub_two_mul_le_card_collisions_weightLeOne C
  have hpos : 0 < 2 * (2 * n - C.size - 2 * m - 1) := by omega
  have hne : ((weightLeOne n).offDiag.filter fun p =>
      C.eval fullInterpretation p.1 = C.eval fullInterpretation p.2).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le hpos hcard)
  obtain ⟨⟨x, y⟩, hxy⟩ := hne
  simp only [mem_filter, mem_offDiag] at hxy
  exact hxy.1.2.2 (hinj hxy.1.1 hxy.1.2.1 hxy.2)

/-- **Quantitative error lower bound for any `B₂` almost-universal hash:**
every `AlmostUniversalHashB2 n m s ε` (`1 ≤ n`, linear or nonlinear) must have collision
probability at least `2 * (2 * n - s - 2 * m - 1) / ((n + 1) * n)`. -/
theorem almostUniversalHashB2_err_ge {n m s : ℕ} {ε : ℝ≥0} (hn : 1 ≤ n)
    (H : AlmostUniversalHashB2 n m s ε) :
    (2 * (2 * n - s - 2 * m - 1 : ℕ) : ℝ) / (((n + 1) * n : ℕ) : ℝ) ≤ (ε : ℝ) := by
  let _ := H.fintype
  let _ := H.nonempty
  let S : Finset (BitString n × BitString n) := (weightLeOne n).offDiag
  have hS_pos : (0 : ℝ) < S.card := by
    rw [show S.card = (n + 1) * n from card_offDiag_weightLeOne n]
    positivity
  have hV_pos : (0 : ℝ) < Fintype.card H.seed := Nat.cast_pos.mpr Fintype.card_pos
  have hpair : ∀ p ∈ S,
      ((Finset.univ.filter fun v : H.seed =>
        (H.circuit v).eval fullInterpretation p.1 =
          (H.circuit v).eval fullInterpretation p.2).card : ℝ) /
        (Fintype.card H.seed : ℝ) ≤ (ε : ℝ) := fun p hp => by
    have hne : p.1 ≠ p.2 := (mem_offDiag.mp hp).2.2
    simpa using H.universal.card_filter_le ENNReal.coe_ne_top hne
  have hsum_upper :
      ∑ p ∈ S, ((Finset.univ.filter fun v : H.seed =>
        (H.circuit v).eval fullInterpretation p.1 =
          (H.circuit v).eval fullInterpretation p.2).card : ℝ) ≤
        (S.card : ℝ) * (Fintype.card H.seed : ℝ) * (ε : ℝ) := by
    have h1 : ∀ p ∈ S,
        ((Finset.univ.filter fun v : H.seed =>
          (H.circuit v).eval fullInterpretation p.1 =
            (H.circuit v).eval fullInterpretation p.2).card : ℝ) ≤
          (Fintype.card H.seed : ℝ) * (ε : ℝ) := fun p hp =>
      (div_le_iff₀ hV_pos).mp (hpair p hp) |>.trans_eq (mul_comm _ _)
    calc
      ∑ p ∈ S, ((Finset.univ.filter fun v : H.seed =>
          (H.circuit v).eval fullInterpretation p.1 =
            (H.circuit v).eval fullInterpretation p.2).card : ℝ)
        ≤ ∑ _p ∈ S, (Fintype.card H.seed : ℝ) * (ε : ℝ) := Finset.sum_le_sum h1
      _ = (S.card : ℝ) * (Fintype.card H.seed : ℝ) * (ε : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hswap :
      (∑ p ∈ S, (Finset.univ.filter fun v : H.seed =>
        (H.circuit v).eval fullInterpretation p.1 =
          (H.circuit v).eval fullInterpretation p.2).card) =
        ∑ v : H.seed, (S.filter fun p =>
          (H.circuit v).eval fullInterpretation p.1 =
            (H.circuit v).eval fullInterpretation p.2).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hseed_low : ∀ v : H.seed,
      2 * (2 * n - s - 2 * m - 1) ≤ (S.filter fun p =>
        (H.circuit v).eval fullInterpretation p.1 =
          (H.circuit v).eval fullInterpretation p.2).card := fun v => by
    have h1 := two_mul_sub_two_mul_le_card_collisions_weightLeOne (H.circuit v)
    have h2 := H.size_le v
    have h3 : 2 * (2 * n - s - 2 * m - 1) ≤ 2 * (2 * n - (H.circuit v).size - 2 * m - 1) := by
      omega
    exact h3.trans h1
  have hsum_lower :
      (Fintype.card H.seed : ℝ) * (2 * (2 * n - s - 2 * m - 1 : ℕ) : ℝ) ≤
        ∑ p ∈ S, ((Finset.univ.filter fun v : H.seed =>
          (H.circuit v).eval fullInterpretation p.1 =
            (H.circuit v).eval fullInterpretation p.2).card : ℝ) := by
    have hnat : Fintype.card H.seed * (2 * (2 * n - s - 2 * m - 1)) ≤
        ∑ p ∈ S, (Finset.univ.filter fun v : H.seed =>
          (H.circuit v).eval fullInterpretation p.1 =
            (H.circuit v).eval fullInterpretation p.2).card := by
      rw [hswap]
      calc Fintype.card H.seed * (2 * (2 * n - s - 2 * m - 1))
          = ∑ _v : H.seed, 2 * (2 * n - s - 2 * m - 1) := by
            simp [Finset.sum_const, Finset.card_univ]
        _ ≤ ∑ v : H.seed, (S.filter fun p =>
            (H.circuit v).eval fullInterpretation p.1 =
              (H.circuit v).eval fullInterpretation p.2).card :=
            Finset.sum_le_sum fun v _ => hseed_low v
    exact_mod_cast hnat
  have hmul : (Fintype.card H.seed : ℝ) * (2 * (2 * n - s - 2 * m - 1 : ℕ) : ℝ) ≤
      (S.card : ℝ) * (Fintype.card H.seed : ℝ) * (ε : ℝ) :=
    hsum_lower.trans hsum_upper
  have hdiv : (2 * (2 * n - s - 2 * m - 1 : ℕ) : ℝ) ≤ (S.card : ℝ) * (ε : ℝ) := by
    nlinarith
  rw [div_le_iff₀ (by
    rw [← show S.card = (n + 1) * n from card_offDiag_weightLeOne n]
    exact hS_pos)]
  rw [show ((n + 1) * n : ℕ) = S.card from (card_offDiag_weightLeOne n).symm]
  simpa [mul_comm] using hdiv

end HashLowerBound

section BinaryTreeEncoder

private theorem parityOn_const_false {n : ℕ} (S : Finset (Fin n)) :
    parityOn S (fun _ => false) = false := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih => rw [parityOn_insert ha, ih]; rfl

private theorem parityOn_image_inj {α β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (S : Finset α) (x : β → Bool) :
    parityOn (S.image f) x = parityOn S (x ∘ f) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have hnot : f a ∉ T.image f := fun h => by
      obtain ⟨b, hb, hba⟩ := mem_image.mp h
      exact ha (hf hba ▸ hb)
    rw [image_insert, parityOn_insert hnot, parityOn_insert ha, ih]
    rfl

/-- Coordinate-index XOR encoder on `2 ^ k` Boolean inputs: output bit `j : Fin k` is the parity
of all inputs whose index `i` has bit `j` set. -/
@[expose] def binaryIndexFn (k : ℕ) (x : BitString (2 ^ k)) (j : Fin k) : Bool :=
  parityOn (Finset.univ.filter fun i : Fin (2 ^ k) => i.val.testBit j.val) x

theorem parityOn_unitVec {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    parityOn S (unitVec i) = decide (i ∈ S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [parityOn_insert ha, ih]
    by_cases hai : a = i
    · subst hai
      simp [ha]
    · have hne : unitVec i a = false := unitVec_of_ne hai
      simp [hne, Finset.mem_insert, Ne.symm hai]

@[simp] theorem binaryIndexFn_zero (k : ℕ) :
    binaryIndexFn k (fun _ => false) = fun _ => false := by
  funext j
  exact parityOn_const_false _

@[simp] theorem binaryIndexFn_unitVec (k : ℕ) (i : Fin (2 ^ k)) (j : Fin k) :
    binaryIndexFn k (unitVec i) j = i.val.testBit j.val := by
  simp [binaryIndexFn, parityOn_unitVec]

theorem binaryIndexFn_add (k : ℕ) (x y : BitString (2 ^ k)) :
    binaryIndexFn k (x + y) = binaryIndexFn k x + binaryIndexFn k y := by
  funext j
  change parityOn _ (x + y) = Bool.xor (parityOn _ x) (parityOn _ y)
  exact parityOn_add _ x y

theorem binaryIndexFn_injOn_unitVec (k : ℕ) {i₁ i₂ : Fin (2 ^ k)}
    (heq : binaryIndexFn k (unitVec i₁) = binaryIndexFn k (unitVec i₂)) : i₁ = i₂ := by
  ext
  refine Nat.eq_of_testBit_eq fun b => ?_
  by_cases hb : b < k
  · simpa using congrFun heq ⟨b, hb⟩
  · have h1 : i₁.val < 2 ^ k := i₁.isLt
    have h2 : i₂.val < 2 ^ k := i₂.isLt
    rw [Nat.testBit_lt_two_pow (h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (h2.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem parityOn_pair_sum {k : ℕ} (j : Fin k) (x : BitString (2 ^ (k + 1))) :
    parityOn (Finset.univ.filter fun i : Fin (2 ^ k) => i.val.testBit j.val)
      (fun i => Bool.xor (x ⟨2 * i.val, by rw [pow_succ']; omega⟩)
        (x ⟨2 * i.val + 1, by rw [pow_succ']; omega⟩)) =
      parityOn (Finset.univ.filter fun m : Fin (2 ^ (k + 1)) => m.val.testBit (j.val + 1)) x := by
  classical
  let S : Finset (Fin (2 ^ k)) := Finset.univ.filter fun i => i.val.testBit j.val
  let P0 : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun i => ⟨2 * i.val, by rw [pow_succ']; omega⟩
  let P1 : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun i => ⟨2 * i.val + 1, by rw [pow_succ']; omega⟩
  have hP0 : Function.Injective P0 := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simp [P0] at this; omega)
  have hP1 : Function.Injective P1 := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simp [P1] at this; omega)
  have hdisj : Disjoint (S.image P0) (S.image P1) := by
    rw [disjoint_left]; intro m hm0 hm1
    obtain ⟨a, _, ha⟩ := mem_image.mp hm0; obtain ⟨b, _, hb⟩ := mem_image.mp hm1
    have hval := (congrArg Fin.val ha).trans (congrArg Fin.val hb).symm
    simp [P0, P1] at hval; omega
  have heq_set : (Finset.univ.filter fun m : Fin (2 ^ (k + 1)) => m.val.testBit (j.val + 1)) =
      (S.image P0) ∪ (S.image P1) := by
    ext m
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, S]
    constructor
    · intro hm
      have hdiv : (m.val / 2).testBit j.val = true := by
        simpa [Nat.testBit_succ] using hm
      rcases Nat.even_or_odd m.val with ⟨q, hq⟩ | ⟨q, hq⟩
      · left
        refine ⟨⟨m.val / 2, by rw [pow_succ'] at m; omega⟩, hdiv, Fin.ext (by simp [P0]; omega)⟩
      · right
        refine ⟨⟨m.val / 2, by rw [pow_succ'] at m; omega⟩, hdiv, Fin.ext (by simp [P1]; omega)⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · simpa [P0, Nat.testBit_succ] using ha
      · simpa [P1, Nat.testBit_succ, show (2 * a.val + 1) / 2 = a.val by omega] using ha
  rw [heq_set, parityOn_union hdisj, parityOn_image_inj hP0, parityOn_image_inj hP1]
  have hxor : ∀ T : Finset (Fin (2 ^ k)),
      parityOn T (fun i => Bool.xor (x (P0 i)) (x (P1 i))) =
        Bool.xor (parityOn T (x ∘ P0)) (parityOn T (x ∘ P1)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [parityOn_insert ha, parityOn_insert ha, parityOn_insert ha, ih]
      simp only [Function.comp_apply]
      cases x (P0 a) <;> cases x (P1 a) <;>
        cases parityOn T (x ∘ P0) <;> cases parityOn T (x ∘ P1) <;> rfl
  exact hxor S

private theorem exists_b2Circuit_halfFold (k : ℕ) :
    ∃ C : Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) (1 + 2 ^ k),
      C.Computes fullInterpretation (fun x => Fin.append
        (fun _ : Fin 1 => binaryIndexFn (k + 1) x 0)
        (fun i : Fin (2 ^ k) => Bool.xor
          (x ⟨2 * i.val, by rw [pow_succ']; omega⟩)
          (x ⟨2 * i.val + 1, by rw [pow_succ']; omega⟩))) ∧
      C.size ≤ 2 ^ (k + 1) - 1 := by
  classical
  let rows : Fin (1 + 2 ^ k) → Finset (Fin (2 ^ (k + 1))) :=
    Fin.append
      (fun _ : Fin 1 => Finset.univ.filter fun m : Fin (2 ^ (k + 1)) => m.val.testBit 0)
      (fun i : Fin (2 ^ k) =>
        {⟨2 * i.val, by rw [pow_succ']; omega⟩, ⟨2 * i.val + 1, by rw [pow_succ']; omega⟩})
  have hne : ∀ j : Fin (1 + 2 ^ k), (rows j).Nonempty := fun j => by
    cases j using Fin.addCases with
    | left _ =>
      refine ⟨⟨1, by have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2; omega⟩, ?_⟩
      simp [rows]
    | right i => exact ⟨⟨2 * i.val, by rw [pow_succ']; omega⟩, by simp [rows]⟩
  have hrow : ∀ j, Synthesis (fullInterpretation (k := 2)) (inputs (2 ^ (k + 1)))
      {fun x => parityOn (rows j) x} ((rows j).card - 1) :=
    fun j => synthesis_parityOn_nonempty (Set.Subset.rfl) (hne j)
  obtain ⟨C, hC, hsize⟩ := (Synthesis.family (fun j x => parityOn (rows j) x)
    (fun j => (rows j).card - 1) hrow).exists_circuit_outputs
  have h0_card :
      (Finset.univ.filter fun m : Fin (2 ^ (k + 1)) => m.val.testBit 0).card ≤ 2 ^ k := by
    have hinj : Function.Injective (fun i : Fin (2 ^ k) =>
        (⟨2 * i.val + 1, by rw [pow_succ']; omega⟩ : Fin (2 ^ (k + 1)))) :=
      fun a b h => Fin.ext (by
        have := congrArg Fin.val h; simp at this; omega)
    have hsub : (Finset.univ.filter fun m : Fin (2 ^ (k + 1)) => m.val.testBit 0) ⊆
        Finset.univ.image (fun i : Fin (2 ^ k) =>
          (⟨2 * i.val + 1, by rw [pow_succ']; omega⟩ : Fin (2 ^ (k + 1)))) := by
      intro m hm
      rw [mem_filter] at hm
      have hmod : m.val % 2 = 1 := by simpa [Nat.testBit_zero] using hm.2
      exact mem_image.mpr ⟨⟨m.val / 2, by rw [pow_succ'] at m; omega⟩, mem_univ _,
        Fin.ext (by simp; omega)⟩
    exact (card_le_card hsub).trans
      (le_of_eq ((card_image_of_injective _ hinj).trans (card_fin _)))
  have hsize_le : ∑ j : Fin (1 + 2 ^ k), ((rows j).card - 1) ≤ 2 ^ (k + 1) - 1 := by
    rw [Fin.sum_univ_add]
    have hL : ∑ a : Fin 1, ((rows (Fin.castAdd (2 ^ k) a)).card - 1) ≤ 2 ^ k - 1 := by
      simpa [rows] using Nat.sub_le_sub_right h0_card 1
    have hR : ∑ i : Fin (2 ^ k), ((rows (Fin.natAdd 1 i)).card - 1) ≤ 2 ^ k := by
      have ht : ∀ i : Fin (2 ^ k), (rows (Fin.natAdd 1 i)).card - 1 ≤ 1 := fun i => by
        simp only [rows, Fin.append_right]
        exact Nat.sub_le_of_le_add ((card_insert_le _ _).trans (by simp))
      exact (Finset.sum_le_sum fun i _ => ht i).trans (by simp)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    omega
  refine ⟨C, fun x => funext fun j => ?_, hsize.trans hsize_le⟩
  rw [hC x]
  cases j using Fin.addCases with
  | left a =>
    rw [Subsingleton.elim a 0]
    simp [rows, binaryIndexFn]
  | right i =>
    have hne_idx : (⟨2 * i.val, by rw [pow_succ']; omega⟩ : Fin (2 ^ (k + 1))) ≠
        ⟨2 * i.val + 1, by rw [pow_succ']; omega⟩ := ne_of_apply_ne Fin.val (by dsimp; omega)
    simp only [rows, Fin.append_right]
    rw [parityOn_insert (by simp [hne_idx]), parityOn_singleton]

private theorem le_two_mul_pow_sub (k : ℕ) (hk : 1 ≤ k) : k + 3 ≤ 2 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | @succ k _ ihk => rw [pow_succ']; omega

/-- **Tight `2n - log₂ n - 2` binary-tree XOR encoder:** for every `k ≥ 1`, all `k` index bits
of `binaryIndexFn k` (`2 ^ k` inputs) are computed by a `B₂` circuit of size at most
`2 * 2 ^ k - k - 3`. -/
theorem exists_b2Circuit_binaryIndexEncoder (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : Circuit (fullSignature 2 Bool) (2 ^ k) k,
      C.Computes fullInterpretation (binaryIndexFn k) ∧ C.size ≤ 2 * 2 ^ k - k - 3 := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨Circuit.wiring (fullSignature 2 Bool) (fun _ => ⟨1, by decide⟩), fun x => ?_,
      by decide⟩
    ext j
    rw [Subsingleton.elim j 0]
    have hset : (Finset.univ.filter fun i : Fin (2 ^ 1) => i.val.testBit 0) =
        {⟨1, by decide⟩} := by decide
    rw [binaryIndexFn, Fin.val_zero, hset, parityOn_singleton]
    simp [Circuit.eval_wiring]
  | @succ k hk ih =>
    obtain ⟨Ck, hCk, hCkSize⟩ := ih
    obtain ⟨half, hhalf, hhalfSize⟩ := exists_b2Circuit_halfFold k
    let id1 : Circuit (fullSignature 2 Bool) (1 + 2 ^ k) 1 :=
      Circuit.wiring (fullSignature 2 Bool) (fun _ => (0 : Fin (1 + 2 ^ k)))
    let dropFirst : Circuit (fullSignature 2 Bool) (1 + 2 ^ k) (2 ^ k) :=
      Circuit.wiring (fullSignature 2 Bool) (Fin.natAdd 1)
    let top1 : Circuit (fullSignature 2 Bool) (1 + 2 ^ k) (1 + k) :=
      id1.append (Ck.comp dropFirst)
    let reindex : Circuit (fullSignature 2 Bool) (1 + k) (k + 1) :=
      Circuit.wiring (fullSignature 2 Bool) (Fin.cases (Fin.castAdd k 0) (Fin.natAdd 1))
    let C := (reindex.comp top1).comp half
    have h2pow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hk_pow := le_two_mul_pow_sub k hk
    have hCsize : C.size ≤ 2 * 2 ^ (k + 1) - (k + 1) - 3 := by
      simp only [C, Circuit.size_comp, Circuit.size_append, id1, dropFirst, reindex, top1,
        Circuit.size_wiring, zero_add]
      omega
    refine ⟨C, fun x => funext fun a => ?_, hCsize⟩
    simp only [C, top1, reindex, id1, dropFirst, Circuit.eval_comp, Circuit.eval_append,
      Circuit.eval_wiring, Function.comp_def, hhalf x]
    cases a using Fin.cases with
    | zero =>
      rw [Fin.cases_zero, Fin.append_left,
        show (0 : Fin (1 + 2 ^ k)) = Fin.castAdd (2 ^ k) 0 from rfl, Fin.append_left]
    | succ j =>
      rw [Fin.cases_succ, Fin.append_right, hCk, binaryIndexFn]
      simpa [binaryIndexFn] using parityOn_pair_sum j x

/-- A weight-2 bipartite input placing `1` at `i` in the left half and `1` at `j` in the right
half of `2 ^ (k + 1)` bits. -/
@[expose] def bipartitePairVec (k : ℕ) (i j : Fin (2 ^ k)) : BitString (2 ^ (k + 1)) :=
  unitVec ⟨i.val, by rw [pow_succ']; omega⟩ + unitVec ⟨2 ^ k + j.val, by rw [pow_succ']; omega⟩

/-- **Bipartite `L × R` encoder:** for `k ≥ 1`, a `B₂` circuit of size at most
`2 * 2 ^ (k + 1) - 2 * k - 6` recovers both `k`-bit indices `(i, j)` from `bipartitePairVec k i j`.
-/
theorem exists_b2Circuit_bipartiteIndexEncoder (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) (2 * k),
      C.size ≤ 2 * 2 ^ (k + 1) - 2 * k - 6 ∧
      ∀ (i j : Fin (2 ^ k)) (o : Fin (2 * k)),
        C.eval fullInterpretation (bipartitePairVec k i j) o =
          if o.val < k then i.val.testBit o.val else j.val.testBit (o.val - k) := by
  obtain ⟨Ck, hCk, hCkSize⟩ := exists_b2Circuit_binaryIndexEncoder k hk
  let inL : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun t => ⟨t.val, by rw [pow_succ']; omega⟩
  let inR : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun t => ⟨2 ^ k + t.val, by rw [pow_succ']; omega⟩
  let idxMap : Fin (2 * k) → Fin (k + k) := fun o => ⟨o.val, by omega⟩
  let rewire : Circuit (fullSignature 2 Bool) (k + k) (2 * k) :=
    Circuit.wiring (fullSignature 2 Bool) idxMap
  let C : Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) (2 * k) :=
    rewire.comp ((Ck.mapInputs inL).append (Ck.mapInputs inR))
  have hk_pow := le_two_mul_pow_sub k hk
  have h2pow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have hCsize : C.size ≤ 2 * 2 ^ (k + 1) - 2 * k - 6 := by
    simp only [C, rewire, Circuit.size_comp, Circuit.size_wiring, Circuit.size_append,
      Circuit.mapInputs_size]
    omega
  refine ⟨C, hCsize, fun i j o => ?_⟩
  have hL : (fun t => bipartitePairVec k i j (inL t)) = unitVec i := by
    funext t
    change Bool.xor (unitVec ⟨i.val, _⟩ (inL t)) (unitVec ⟨2 ^ k + j.val, _⟩ (inL t)) = unitVec i t
    have hne : inL t ≠ ⟨2 ^ k + j.val, by rw [pow_succ']; omega⟩ :=
      ne_of_apply_ne Fin.val (by dsimp [inL]; omega)
    rw [unitVec_of_ne hne, Bool.xor_false]
    simp [unitVec, inL, Fin.ext_iff]
  have hR : (fun t => bipartitePairVec k i j (inR t)) = unitVec j := by
    funext t
    change Bool.xor (unitVec ⟨i.val, _⟩ (inR t)) (unitVec ⟨2 ^ k + j.val, _⟩ (inR t)) = unitVec j t
    have hne : inR t ≠ ⟨i.val, by rw [pow_succ']; omega⟩ :=
      ne_of_apply_ne Fin.val (by dsimp [inR]; omega)
    rw [unitVec_of_ne hne, Bool.false_xor]
    simp [unitVec, inR, Fin.ext_iff]
  simp only [C, rewire, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Circuit.eval_mapInputs, Function.comp_def]
  change Fin.append (Ck.eval fullInterpretation (fun t => bipartitePairVec k i j (inL t)))
      (Ck.eval fullInterpretation (fun t => bipartitePairVec k i j (inR t))) (idxMap o) = _
  rw [hL, hR, hCk, hCk]
  by_cases ho : o.val < k
  · have heq : idxMap o = Fin.castAdd k ⟨o.val, ho⟩ := Fin.ext rfl
    rw [heq, Fin.append_left]
    simp [ho]
  · have heq : idxMap o = Fin.natAdd k ⟨o.val - k, by omega⟩ := Fin.ext (by simp [idxMap]; omega)
    rw [heq, Fin.append_right]
    simp [ho]

/-- **Unconditional `2n + o(n)` upper bound for every bipartite graph:**
any predicate `G : BitString (2 * k) → Bool` of `B₂` complexity at most `sG` can be evaluated on
all bipartite pairs `bipartitePairVec k i j` (`n = 2 ^ (k + 1)` variables) by a `B₂` circuit of
size at most `2 * 2 ^ (k + 1) - 2 * k - 6 + sG`. -/
theorem exists_b2Circuit_bipartiteGraph_le (k : ℕ) (hk : 1 ≤ k) {sG : ℕ}
    (G : BitString (2 * k) → Bool)
    (hG : complexity (fullInterpretation (k := 2)) (single G) ≤ sG) :
    ∃ C : Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) 1,
      C.size ≤ 2 * 2 ^ (k + 1) - 2 * k - 6 + sG ∧
      ∀ i j : Fin (2 ^ k),
        C.eval fullInterpretation (bipartitePairVec k i j) 0 =
          G (fun o : Fin (2 * k) =>
            if o.val < k then i.val.testBit o.val else j.val.testBit (o.val - k)) := by
  obtain ⟨Enc, hEncSize, hEncEval⟩ := exists_b2Circuit_bipartiteIndexEncoder k hk
  obtain ⟨Cg, hCgComp, hCgSize⟩ :=
    exists_computes_size_eq_complexity (I := fullInterpretation (k := 2)) (f := single G)
  refine ⟨Cg.comp Enc, ?_, fun i j => ?_⟩
  · rw [Circuit.size_comp]; exact Nat.add_le_add hEncSize (hCgSize ▸ hG)
  · rw [Circuit.eval_comp, show Enc.eval fullInterpretation (bipartitePairVec k i j) = _ from
      funext (hEncEval i j), hCgComp _]
    simp [single]

/-- The `k`-bit inner-product predicate `⟨u, v⟩ mod 2` on `BitString (2 * k)`. -/
@[expose] def innerProductFn (k : ℕ) (z : BitString (2 * k)) : Bool :=
  parityOn Finset.univ fun b : Fin k =>
    z ⟨b.val, by omega⟩ && z ⟨k + b.val, by omega⟩

private theorem synthesis_innerProduct_prefix (k t : ℕ) (ht : 1 ≤ t) (htk : t ≤ k) :
    Synthesis (fullInterpretation (k := 2)) (inputs (2 * k))
      {fun z : BitString (2 * k) =>
        parityOn (Finset.univ.filter fun b : Fin k => b.val < t) fun b =>
          z ⟨b.val, by omega⟩ && z ⟨k + b.val, by omega⟩}
      (2 * t - 1) := by
  induction t, ht using Nat.le_induction with
  | base =>
    let x0 : BitString (2 * k) → Bool := fun z => z ⟨0, by omega⟩
    let y0 : BitString (2 * k) → Bool := fun z => z ⟨k + 0, by omega⟩
    have hx0 : Synthesis (fullInterpretation (k := 2)) (inputs (2 * k)) {x0} 0 :=
      Synthesis.of_mem (Set.mem_range_self _)
    have hy0 : Synthesis (fullInterpretation (k := 2)) (inputs (2 * k)) {y0} 0 :=
      Synthesis.of_mem (Set.mem_range_self _)
    have hbin := hx0.full_binary hy0 Bool.and
    refine hbin.mono Set.Subset.rfl ?_ (by omega)
    rintro _ rfl
    ext z
    have hset : (Finset.univ.filter fun b : Fin k => b.val < 1) = {⟨0, by omega⟩} := by
      ext b; simp [Fin.ext_iff]
    rw [hset, parityOn_singleton]
  | @succ t ht ih =>
    have ih' := ih (by omega)
    let xt : BitString (2 * k) → Bool := fun z => z ⟨t, by omega⟩
    let yt : BitString (2 * k) → Bool := fun z => z ⟨k + t, by omega⟩
    have hxt : Synthesis (fullInterpretation (k := 2)) (inputs (2 * k)) {xt} 0 :=
      Synthesis.of_mem (Set.mem_range_self _)
    have hyt : Synthesis (fullInterpretation (k := 2)) (inputs (2 * k)) {yt} 0 :=
      Synthesis.of_mem (Set.mem_range_self _)
    have hterm := hxt.full_binary hyt Bool.and
    have hcomb := ih'.full_binary hterm Bool.xor
    refine hcomb.mono Set.Subset.rfl ?_ (by omega)
    rintro _ rfl
    ext z
    have hnot : (⟨t, by omega⟩ : Fin k) ∉ Finset.univ.filter fun b : Fin k => b.val < t := by
      simp
    have hset : (Finset.univ.filter fun b : Fin k => b.val < t + 1) =
        insert ⟨t, by omega⟩ (Finset.univ.filter fun b : Fin k => b.val < t) := by
      ext b; simp [Fin.ext_iff]; omega
    rw [hset, parityOn_insert hnot]
    simp [xt, yt, Bool.xor_comm]

/-- The bipartite inner-product graph on `n = 2 ^ (k + 1)` inputs has an unconditional `B₂`
circuit of size at most `2 * 2 ^ (k + 1) - 7` (strictly below `2n`!). -/
theorem exists_b2Circuit_innerProduct_bipartite_le (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) 1,
      C.size ≤ 2 * 2 ^ (k + 1) - 7 ∧
      ∀ i j : Fin (2 ^ k),
        C.eval fullInterpretation (bipartitePairVec k i j) 0 =
          innerProductFn k (fun o : Fin (2 * k) =>
            if o.val < k then i.val.testBit o.val else j.val.testBit (o.val - k)) := by
  have hsG : complexity (fullInterpretation (k := 2)) (single (innerProductFn k)) ≤ 2 * k - 1 := by
    have hs := synthesis_innerProduct_prefix k k hk le_rfl
    have heq : (fun z : BitString (2 * k) =>
        parityOn (Finset.univ.filter fun b : Fin k => b.val < k) fun b =>
          z ⟨b.val, by omega⟩ && z ⟨k + b.val, by omega⟩) = innerProductFn k := by
      ext z
      have hset : (Finset.univ.filter fun b : Fin k => b.val < k) = Finset.univ := by
        ext b; simp
      rw [hset]; rfl
    rw [heq] at hs
    exact hs.complexity_le
  obtain ⟨C, hCsize, hCeval⟩ := exists_b2Circuit_bipartiteGraph_le k hk (innerProductFn k) hsG
  refine ⟨C, hCsize.trans ?_, hCeval⟩
  have hk_pow := le_two_mul_pow_sub k hk
  have h2pow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  omega

end BinaryTreeEncoder

end Cslib.MCSP.SharpMagnification
