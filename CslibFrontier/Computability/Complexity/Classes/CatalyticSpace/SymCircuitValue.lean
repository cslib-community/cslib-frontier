/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.ThresholdLayer
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepModel
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepMachine
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Tactic.NatLog
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded-depth normalized symmetric-circuit value problem in `CL`

This module formalizes Slice 3B of tracked issue `#473`: compiling the prime-free 4-call iterative
catalytic symmetric-layer stack machine (`Cslib.Catalytic.symLayerIterStep` from
`CslibFrontier.Computability.Catalytic.ThresholdLayer`) into a native `CatalyticCounterProgram`
over `Turing.MultiTapeTM` to prove that the logarithmic-depth normalized symmetric-circuit value
language lies in deterministic catalytic logarithmic space:

* `Cslib.Complexity.symCircuitValueLang_mem_CL`:
  `symCircuitValueLang c ∈ CL encBits` for every logarithmic depth factor `c : ℕ`.

The binary input format `Cslib.Complexity.encSymCircuitValue` encodes a normalized
`SymCircuitValueInstance` as a unary header `1^d 0 1^s 0 1^m 0 1^n 0 1^out 0` followed by five
flat bit arrays (thermometer gate depths, one-hot leaf specifications, slot-indexed one-hot child
lists preserving multiplicity, accepting Hamming-weight bitvectors, and the `n`-bit input). Every
`SymLayerCircuit` (and hence every `Circuit Unbounded.extSignature n 1` covering `majority`,
`threshold`, `modGate q`, `AND`, `OR`, and `NOT` via `SymLayerCircuit.ofExtCircuit`) normalizes
cleanly into `SymCircuitValueInstance` while preserving exact evaluation.

The catalytic counter program adapts the catalytic-space framework of Buhrman, Cleve, Koucký, Loff,
and Speelman [BuhrmanCleveKouckyLoffSpeelman2014] to the prime-free indirect-address `ZMod (2 ^ k)`
layer engine (`k = minBitWidth m = ⌊log₂ m⌋ + 1`, `2 ^ k ≤ 2 * m + 2`), validating arbitrary input
bitstrings without touching the catalytic tape on malformed inputs, saving the initial top-level
output cell `ρ := (out d outGate).val`, running `symLayerIterStep` forward (`+`), reading the output
bit `ρ' ≠ ρ`, and running `symLayerIterStep` backward (`-`) to restore the catalytic tape
bit-for-bit.

**Scope:** This module proves `symCircuitValueLang c ∈ CL encBits` directly on `MultiTapeTM` via
`CatalyticCounterProgram.mem_CL`. Logspace uniformity reductions from `L`-uniform `TC¹` and
`L`-uniform `AC¹[q]` into `symCircuitValueLang c` remain tracked downstream in `#473`.

## Main definitions

* `Cslib.Complexity.SymCircuitValueInstance`: normalized symmetric-circuit value instance with
  canonicalized unused fields on leaf and internal gates.
* `Cslib.Complexity.SymCircuitValueInstance.ofSymLayerCircuit`: canonical normalizer from any
  `SymLayerCircuit` instance.
* `Cslib.Complexity.encSymCircuitValue`: injective unary-header plus flat bit-table encoding of
  `SymCircuitValueInstance` into `List Bool`.
* `Cslib.Complexity.symCircuitValueLang`: bounded-depth normalized symmetric-circuit value
  language `symCircuitValueLang c : Set (List Bool)` accepting valid encodings with
  `maxDepth ≤ c * (Nat.log2 w.length + 1)` that evaluate to `true`.

## Main results

* `Cslib.Complexity.SymCircuitValueInstance.eval_ofSymLayerCircuit`: normalization preserves exact
  circuit evaluation.
* `Cslib.Complexity.encSymCircuitValue_mem_symCircuitValueLang_iff`,
  `Cslib.Complexity.ofSymLayerCircuit_mem_symCircuitValueLang_iff`: exact membership
  characterization for valid and normalized circuit instances.
* `Cslib.Complexity.symCircuitValueLang_mem_CL`: **`symCircuitValueLang c ∈ CL encBits`** for
  every `c : ℕ`.

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Complexity

open Cslib.Complexity.CatalyticStep

open _root_.Turing _root_.Turing.CounterProgram _root_.Turing.CounterProgram.Expr
open Cslib.Catalytic
open CatalyticCounterProgram (Reaches)

/-! ### Section 1: Normalized symmetric-circuit value instances and flat binary encoding -/

/-- A normalized instance of the symmetric-circuit value problem: a `SymLayerCircuit` whose unused
fields are canonicalized (`leafSpec = .const false` on internal gates; `children = []` and
`acceptSet = ∅` on leaf gates), paired with an input assignment `input` and output gate
`outGate`. -/
structure SymCircuitValueInstance where
  /-- Underlying depth-bounded skip-layer symmetric-gate circuit. -/
  circuit : SymLayerCircuit
  /-- Boolean input assignment `x : Fin circuit.numInputs → Bool`. -/
  input : Fin circuit.numInputs → Bool
  /-- Designated output gate. -/
  outGate : Fin circuit.numGates
  /-- Canonical leaf specification on internal gates (`1 ≤ gateDepth g`). -/
  leafSpec_of_pos : ∀ g, 1 ≤ circuit.gateDepth g → circuit.leafSpec g = .const false
  /-- Canonical empty child list on leaf gates (`gateDepth g = 0`). -/
  children_of_zero : ∀ g, circuit.gateDepth g = 0 → circuit.children g = []
  /-- Canonical empty accepting weight set on leaf gates (`gateDepth g = 0`). -/
  acceptSet_of_zero : ∀ g, circuit.gateDepth g = 0 → circuit.acceptSet g = ∅

private theorem symCvp_mul_add_div_mod {g t k : ℕ} (ht : t < k) :
    (g * k + t) / k = g ∧ (g * k + t) % k = t :=
  ⟨by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero],
   by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht]⟩

private theorem symCvp_mul_add_lt {g s t k : ℕ} (hg : g < s) (ht : t < k) :
    g * k + t < s * k := by
  calc g * k + t < g * k + k := Nat.add_lt_add_left ht _
    _ = (g + 1) * k := by rw [Nat.succ_mul]
    _ ≤ s * k := Nat.mul_le_mul_right k hg

private theorem symCvp_section_decomp {idx off s k : ℕ} (hk : 0 < k) (hlo : off ≤ idx)
    (hhi : idx < off + s * k) : ∃ g t, g < s ∧ t < k ∧ off + g * k + t = idx := by
  refine ⟨(idx - off) / k, (idx - off) % k,
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega), Nat.mod_lt _ hk, ?_⟩
  have hdm := Nat.div_add_mod (idx - off) k; rw [Nat.mul_comm] at hdm; omega

namespace SymCircuitValueInstance

/-- Boolean value of a `SymCircuitValueInstance` at its designated output gate. -/
@[expose] def eval (I : SymCircuitValueInstance) : Bool :=
  I.circuit.evalGate I.input I.outGate

/-- Canonical normalizer turning any `(C, x, outGate)` into a `SymCircuitValueInstance` while
preserving `numInputs`, `numGates`, `maxDepth`, `maxFanIn`, `gateDepth`, and `evalGate`. -/
@[expose] def ofSymLayerCircuit (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (outGate : Fin C.numGates) : SymCircuitValueInstance where
  circuit :=
    { numInputs := C.numInputs
      numGates := C.numGates
      maxDepth := C.maxDepth
      maxFanIn := C.maxFanIn
      gateDepth := C.gateDepth
      leafSpec := fun g => if C.gateDepth g = 0 then C.leafSpec g else .const false
      children := fun g => if C.gateDepth g = 0 then [] else C.children g
      acceptSet := fun g => if C.gateDepth g = 0 then ∅ else C.acceptSet g
      gateDepth_le := C.gateDepth_le
      child_depth_lt := fun g hg h hh => by
        simp only [show ¬ C.gateDepth g = 0 by omega, ↓reduceIte] at hh
        exact C.child_depth_lt g hg h hh
      children_length_le := fun g hg => by
        simp only [show ¬ C.gateDepth g = 0 by omega, ↓reduceIte]
        exact C.children_length_le g hg
      acceptSet_le := fun g hg a ha => by
        simp only [show ¬ C.gateDepth g = 0 by omega, ↓reduceIte] at ha ⊢
        exact C.acceptSet_le g hg a ha }
  input := x
  outGate := outGate
  leafSpec_of_pos := fun g hg => by dsimp only at hg ⊢; simp [show ¬ C.gateDepth g = 0 by omega]
  children_of_zero := fun g hg => by dsimp only at hg ⊢; simp [hg]
  acceptSet_of_zero := fun g hg => by dsimp only at hg ⊢; simp [hg]

private theorem evalGateAux_ofSymLayerCircuit (C : SymLayerCircuit)
    (x : Fin C.numInputs → Bool) (outGate : Fin C.numGates) :
    ∀ (fuel : ℕ) (g : Fin C.numGates), C.gateDepth g ≤ fuel →
      (ofSymLayerCircuit C x outGate).circuit.evalGateAux x fuel g = C.evalGateAux x fuel g
  | 0, g, hle => by
    have hg0 : C.gateDepth g = 0 := by omega
    simp [SymLayerCircuit.evalGateAux, ofSymLayerCircuit, hg0]
  | fuel + 1, g, hle => by
    by_cases hg : C.gateDepth g = 0
    · simp [SymLayerCircuit.evalGateAux, ofSymLayerCircuit, hg]
    · have h1 : (ofSymLayerCircuit C x outGate).circuit.evalGateAux x (fuel + 1) g =
          decide (((C.children g).map fun h =>
            if (ofSymLayerCircuit C x outGate).circuit.evalGateAux x fuel h then 1 else 0).sum ∈
            C.acceptSet g) := by
        simp only [SymLayerCircuit.evalGateAux, ofSymLayerCircuit, hg, ↓reduceIte]; rfl
      have h2 : C.evalGateAux x (fuel + 1) g =
          decide (((C.children g).map fun h =>
            if C.evalGateAux x fuel h then 1 else 0).sum ∈ C.acceptSet g) := by
        simp only [SymLayerCircuit.evalGateAux, hg, ↓reduceIte]
      rw [h1, h2]
      congr 1; congr 1; congr 1
      refine List.map_congr_left fun h hh => ?_
      have hlt := C.child_depth_lt g (by omega) h hh
      rw [evalGateAux_ofSymLayerCircuit C x outGate fuel h (by omega)]

/-- Normalization preserves exact circuit evaluation on every `SymLayerCircuit`. -/
theorem eval_ofSymLayerCircuit (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (outGate : Fin C.numGates) :
    (ofSymLayerCircuit C x outGate).eval = C.evalGate x outGate :=
  evalGateAux_ofSymLayerCircuit C x outGate C.maxDepth outGate (C.gateDepth_le outGate)

/-- Flat integer tag (`0..n+1`) of a `LeafSource n`: `0 = const false`, `1 = const true`,
`2 + i = input i`. -/
@[expose] def leafCode {n : ℕ} : LeafSource n → ℕ
  | .const false => 0
  | .const true => 1
  | .input i => 2 + i.val

theorem leafCode_lt {n : ℕ} (ls : LeafSource n) : leafCode ls < n + 2 := by
  cases ls with
  | const b => cases b <;> simp [leafCode]
  | input i => simp [leafCode]; omega

theorem leafCode_injective {n : ℕ} : Function.Injective (@leafCode n) := by
  intro a b h
  cases a with
  | const ba =>
    cases b with
    | const bb => cases ba <;> cases bb <;> simp [leafCode] at h ⊢
    | input j => cases ba <;> (simp only [leafCode] at h; omega)
  | input i =>
    cases b with
    | const bb => cases bb <;> (simp only [leafCode] at h; omega)
    | input j =>
      simp only [leafCode] at h
      exact congrArg LeafSource.input (Fin.ext (by omega))

/-- Unary header `1^d 0 1^s 0 1^m 0 1^n 0 1^out 0` of length `d + s + m + n + out + 5`. -/
@[expose] def headerBits (d s m n out : ℕ) : List Bool :=
  List.replicate d true ++ [false] ++ List.replicate s true ++ [false] ++
    List.replicate m true ++ [false] ++ List.replicate n true ++ [false] ++
    List.replicate out true ++ [false]

@[simp] theorem length_headerBits (d s m n out : ℕ) :
    (headerBits d s m n out).length = d + s + m + n + out + 5 := by
  simp [headerBits]; omega

/-- Thermometer gate-depth table (`s * d` bits): bit `g * d + j` is `decide (j < gateDepth g)`. -/
@[expose] def depthBits (I : SymCircuitValueInstance) : List Bool :=
  List.ofFn fun idx : Fin (I.circuit.numGates * I.circuit.maxDepth) =>
    let g := idx.val / I.circuit.maxDepth
    let j := idx.val % I.circuit.maxDepth
    have hg : g < I.circuit.numGates :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
    decide (j < I.circuit.gateDepth ⟨g, hg⟩)

/-- One-hot leaf-source table (`s * (n + 2)` bits): for leaf gates (`gateDepth g = 0`), bit
`g * (n + 2) + t` is `decide (leafCode (leafSpec g) = t)`; for internal gates, all `false`. -/
@[expose] def leafBits (I : SymCircuitValueInstance) : List Bool :=
  List.ofFn fun idx : Fin (I.circuit.numGates * (I.circuit.numInputs + 2)) =>
    let g := idx.val / (I.circuit.numInputs + 2)
    let t := idx.val % (I.circuit.numInputs + 2)
    have hg : g < I.circuit.numGates :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
    if I.circuit.gateDepth ⟨g, hg⟩ = 0 then
      decide (leafCode (I.circuit.leafSpec ⟨g, hg⟩) = t)
    else false

/-- Slot-indexed one-hot child table (`s * m * s` bits): bit `(g * m + p) * s + h` is
`decide ((children g)[p]? = some h)`. -/
@[expose] def childBits (I : SymCircuitValueInstance) : List Bool :=
  List.ofFn fun idx : Fin (I.circuit.numGates * I.circuit.maxFanIn * I.circuit.numGates) =>
    have hs : 0 < I.circuit.numGates := Fin.pos I.outGate
    let h := idx.val % I.circuit.numGates
    let q := idx.val / I.circuit.numGates
    let p := q % I.circuit.maxFanIn
    let g := q / I.circuit.maxFanIn
    have hq : q < I.circuit.numGates * I.circuit.maxFanIn :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
    have hg : g < I.circuit.numGates :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq (Nat.mul_comm _ _))
    decide ((I.circuit.children ⟨g, hg⟩)[p]? = some ⟨h, Nat.mod_lt _ hs⟩)

/-- Accepting Hamming-weight table (`s * (m + 1)` bits): bit `g * (m + 1) + a` is
`decide (a ∈ acceptSet g)`. -/
@[expose] def acceptBits (I : SymCircuitValueInstance) : List Bool :=
  List.ofFn fun idx : Fin (I.circuit.numGates * (I.circuit.maxFanIn + 1)) =>
    let g := idx.val / (I.circuit.maxFanIn + 1)
    let a := idx.val % (I.circuit.maxFanIn + 1)
    have hg : g < I.circuit.numGates :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
    decide (a ∈ I.circuit.acceptSet ⟨g, hg⟩)

/-- Input assignment table (`n` bits): bit `i` is `I.input i`. -/
@[expose] def inputBits (I : SymCircuitValueInstance) : List Bool :=
  List.ofFn I.input

/-- Flat binary encoding of a normalized `SymCircuitValueInstance`: unary header
`1^d 0 1^s 0 1^m 0 1^n 0 1^out 0` followed by `depthBits`, `leafBits`, `childBits`, `acceptBits`,
and `inputBits`. -/
@[expose] def encode (I : SymCircuitValueInstance) : List Bool :=
  headerBits I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn I.circuit.numInputs
      I.outGate.val ++
    I.depthBits ++ I.leafBits ++ I.childBits ++ I.acceptBits ++ I.inputBits

/-- Total length formula from header parameters `(d, s, m, n, out)`. -/
@[expose] def encodedLength (d s m n out : ℕ) : ℕ :=
  (d + s + m + n + out + 5) + s * d + s * (n + 2) + s * m * s + s * (m + 1) + n

theorem length_encode (I : SymCircuitValueInstance) :
    I.encode.length =
      encodedLength I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn I.circuit.numInputs
        I.outGate.val := by
  simp only [encode, encodedLength, depthBits, leafBits, childBits, acceptBits, inputBits,
    List.length_append, length_headerBits, List.length_ofFn]

private theorem getElem?_append_slice {a b c : List Bool} {k : ℕ} (hk : k < b.length) :
    (a ++ b ++ c)[a.length + k]? = some (b[k]'hk) := by
  have h1 : a.length + k < (a ++ b).length := by simp; omega
  have h2 : a.length + k < (a ++ b ++ c).length := by simp; omega
  rw [List.getElem?_eq_getElem h2, List.getElem_append_left h1,
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp

private theorem getElem?_replicate_zero_block (u : ℕ) (rest : List Bool) {k : ℕ} (hk : k ≤ u) :
    (List.replicate u true ++ [false] ++ rest)[k]? = some (decide (k < u)) := by
  by_cases hlt : k < u
  · have h1 : k < (List.replicate u true ++ [false]).length := by simp; omega
    have h2 : k < (List.replicate u true ++ [false] ++ rest).length := by simp; omega
    rw [List.getElem?_eq_getElem h2, List.getElem_append_left h1,
      List.getElem_append_left (by simp; omega)]
    simp [hlt]
  · obtain rfl : u = k := by omega
    simp

private theorem headerBits_prefix_inj {d₁ s₁ m₁ n₁ o₁ d₂ s₂ m₂ n₂ o₂ : ℕ} {t₁ t₂ : List Bool}
    (h : headerBits d₁ s₁ m₁ n₁ o₁ ++ t₁ = headerBits d₂ s₂ m₂ n₂ o₂ ++ t₂) :
    d₁ = d₂ ∧ s₁ = s₂ ∧ m₁ = m₂ ∧ n₁ = n₂ ∧ o₁ = o₂ ∧ t₁ = t₂ := by
  have uinj : ∀ {a b : ℕ} {r₁ r₂ : List Bool},
      List.replicate a true ++ [false] ++ r₁ = List.replicate b true ++ [false] ++ r₂ →
      a = b ∧ r₁ = r₂ := by
    intro a b r₁ r₂ heq
    have hab : a = b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := congrArg (fun l => l[a]?) heq
        rw [getElem?_replicate_zero_block a r₁ le_rfl,
          getElem?_replicate_zero_block b r₂ hlt.le] at h1
        simp [hlt] at h1
      · have h1 := congrArg (fun l => l[b]?) heq
        rw [getElem?_replicate_zero_block a r₁ hgt.le,
          getElem?_replicate_zero_block b r₂ le_rfl] at h1
        simp [hgt] at h1
    subst hab
    simp only [List.append_assoc, List.append_cancel_left_eq] at heq
    exact ⟨rfl, heq⟩
  simp only [headerBits, List.append_assoc] at h
  obtain ⟨hd, h⟩ := uinj (by simpa only [List.append_assoc] using h)
  obtain ⟨hs, h⟩ := uinj (by simpa only [List.append_assoc] using h)
  obtain ⟨hm, h⟩ := uinj (by simpa only [List.append_assoc] using h)
  obtain ⟨hn, h⟩ := uinj (by simpa only [List.append_assoc] using h)
  obtain ⟨ho, h⟩ := uinj (by simpa only [List.append_assoc] using h)
  exact ⟨hd, hs, hm, hn, ho, h⟩

theorem getElem?_encode_depth (I : SymCircuitValueInstance) {g j : ℕ}
    (hg : g < I.circuit.numGates) (hj : j < I.circuit.maxDepth) :
    let hdr := I.circuit.maxDepth + I.circuit.numGates + I.circuit.maxFanIn +
      I.circuit.numInputs + I.outGate.val + 5
    I.encode[hdr + g * I.circuit.maxDepth + j]? =
      some (decide (j < I.circuit.gateDepth ⟨g, hg⟩)) := by
  intro hdr
  have hlt : g * I.circuit.maxDepth + j < I.depthBits.length := by
    simp only [depthBits, List.length_ofFn]
    have hd : 0 < I.circuit.maxDepth := by omega
    nlinarith
  have h := getElem?_append_slice
    (a := headerBits I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn I.circuit.numInputs
      I.outGate.val)
    (b := I.depthBits) (c := I.leafBits ++ I.childBits ++ I.acceptBits ++ I.inputBits) hlt
  have hd : 0 < I.circuit.maxDepth := by omega
  have hdiv : (g * I.circuit.maxDepth + j) / I.circuit.maxDepth = g := by
    rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (g * I.circuit.maxDepth + j) % I.circuit.maxDepth = j := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
  have heq : hdr + g * I.circuit.maxDepth + j =
      (headerBits I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn I.circuit.numInputs
        I.outGate.val).length + (g * I.circuit.maxDepth + j) := by
    rw [length_headerBits]; omega
  rw [heq]
  simpa only [encode, List.append_assoc, depthBits, List.getElem_ofFn, hdiv, hmod] using h

theorem getElem?_encode_leaf (I : SymCircuitValueInstance) {g t : ℕ}
    (hg : g < I.circuit.numGates) (ht : t < I.circuit.numInputs + 2) :
    let offLeaf := (I.circuit.maxDepth + I.circuit.numGates + I.circuit.maxFanIn +
      I.circuit.numInputs + I.outGate.val + 5) + I.circuit.numGates * I.circuit.maxDepth
    I.encode[offLeaf + g * (I.circuit.numInputs + 2) + t]? =
      some (if I.circuit.gateDepth ⟨g, hg⟩ = 0 then
        decide (leafCode (I.circuit.leafSpec ⟨g, hg⟩) = t) else false) := by
  intro offLeaf
  have hlt : g * (I.circuit.numInputs + 2) + t < I.leafBits.length := by
    simp only [leafBits, List.length_ofFn]; exact symCvp_mul_add_lt hg ht
  have h := getElem?_append_slice
    (a := headerBits I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn I.circuit.numInputs
      I.outGate.val ++ I.depthBits)
    (b := I.leafBits) (c := I.childBits ++ I.acceptBits ++ I.inputBits) hlt
  obtain ⟨hdiv, hmod⟩ := symCvp_mul_add_div_mod (g := g) ht
  have heq : offLeaf + g * (I.circuit.numInputs + 2) + t =
      (headerBits I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn I.circuit.numInputs
        I.outGate.val ++ I.depthBits).length + (g * (I.circuit.numInputs + 2) + t) := by
    simp only [List.length_append, length_headerBits, depthBits, List.length_ofFn, offLeaf]; omega
  rw [heq]
  simpa only [encode, List.append_assoc, leafBits, List.getElem_ofFn, hdiv, hmod] using h

theorem getElem?_encode_child (I : SymCircuitValueInstance) {g p h : ℕ}
    (hg : g < I.circuit.numGates) (hp : p < I.circuit.maxFanIn) (hh : h < I.circuit.numGates) :
    let offChild := (I.circuit.maxDepth + I.circuit.numGates + I.circuit.maxFanIn +
      I.circuit.numInputs + I.outGate.val + 5) + I.circuit.numGates * I.circuit.maxDepth +
      I.circuit.numGates * (I.circuit.numInputs + 2)
    I.encode[offChild + (g * I.circuit.maxFanIn + p) * I.circuit.numGates + h]? =
      some (decide ((I.circuit.children ⟨g, hg⟩)[p]? = some ⟨h, hh⟩)) := by
  intro offChild
  have hlt : (g * I.circuit.maxFanIn + p) * I.circuit.numGates + h < I.childBits.length := by
    simp only [childBits, List.length_ofFn]
    exact symCvp_mul_add_lt (symCvp_mul_add_lt hg hp) hh
  have hslice := getElem?_append_slice
    (a := headerBits I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn I.circuit.numInputs
      I.outGate.val ++ I.depthBits ++ I.leafBits)
    (b := I.childBits) (c := I.acceptBits ++ I.inputBits) hlt
  obtain ⟨hdiv1, hmod1⟩ := symCvp_mul_add_div_mod (g := g * I.circuit.maxFanIn + p) hh
  obtain ⟨hdiv2, hmod2⟩ := symCvp_mul_add_div_mod (g := g) hp
  have heq : offChild + (g * I.circuit.maxFanIn + p) * I.circuit.numGates + h =
      (headerBits I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn I.circuit.numInputs
        I.outGate.val ++ I.depthBits ++ I.leafBits).length +
        ((g * I.circuit.maxFanIn + p) * I.circuit.numGates + h) := by
    simp only [List.length_append, length_headerBits, depthBits, leafBits, List.length_ofFn,
      offChild]; omega
  rw [heq]
  simpa only [encode, List.append_assoc, childBits, List.getElem_ofFn, hdiv1, hmod1, hdiv2,
    hmod2] using hslice

theorem getElem?_encode_accept (I : SymCircuitValueInstance) {g a : ℕ}
    (hg : g < I.circuit.numGates) (ha : a < I.circuit.maxFanIn + 1) :
    let offAcc := (I.circuit.maxDepth + I.circuit.numGates + I.circuit.maxFanIn +
      I.circuit.numInputs + I.outGate.val + 5) + I.circuit.numGates * I.circuit.maxDepth +
      I.circuit.numGates * (I.circuit.numInputs + 2) +
      I.circuit.numGates * I.circuit.maxFanIn * I.circuit.numGates
    I.encode[offAcc + g * (I.circuit.maxFanIn + 1) + a]? =
      some (decide (a ∈ I.circuit.acceptSet ⟨g, hg⟩)) := by
  intro offAcc
  have hlt : g * (I.circuit.maxFanIn + 1) + a < I.acceptBits.length := by
    simp only [acceptBits, List.length_ofFn]; exact symCvp_mul_add_lt hg ha
  have hslice := getElem?_append_slice
    (a := headerBits I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn I.circuit.numInputs
      I.outGate.val ++ I.depthBits ++ I.leafBits ++ I.childBits)
    (b := I.acceptBits) (c := I.inputBits) hlt
  obtain ⟨hdiv, hmod⟩ := symCvp_mul_add_div_mod (g := g) ha
  have heq : offAcc + g * (I.circuit.maxFanIn + 1) + a =
      (headerBits I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn I.circuit.numInputs
        I.outGate.val ++ I.depthBits ++ I.leafBits ++ I.childBits).length +
        (g * (I.circuit.maxFanIn + 1) + a) := by
    simp only [List.length_append, length_headerBits, depthBits, leafBits, childBits,
      List.length_ofFn, offAcc]; omega
  rw [heq]
  simpa only [encode, List.append_assoc, acceptBits, List.getElem_ofFn, hdiv, hmod] using hslice

theorem getElem?_encode_input (I : SymCircuitValueInstance) {i : ℕ} (hi : i < I.circuit.numInputs) :
    let offIn := (I.circuit.maxDepth + I.circuit.numGates + I.circuit.maxFanIn +
      I.circuit.numInputs + I.outGate.val + 5) + I.circuit.numGates * I.circuit.maxDepth +
      I.circuit.numGates * (I.circuit.numInputs + 2) +
      I.circuit.numGates * I.circuit.maxFanIn * I.circuit.numGates +
      I.circuit.numGates * (I.circuit.maxFanIn + 1)
    I.encode[offIn + i]? = some (I.input ⟨i, hi⟩) := by
  intro offIn
  have hlt : i < I.inputBits.length := by simp only [inputBits, List.length_ofFn]; exact hi
  have hslice := getElem?_append_slice
    (a := headerBits I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn I.circuit.numInputs
      I.outGate.val ++ I.depthBits ++ I.leafBits ++ I.childBits ++ I.acceptBits)
    (b := I.inputBits) (c := []) hlt
  have heq : offIn + i =
      (headerBits I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn I.circuit.numInputs
        I.outGate.val ++ I.depthBits ++ I.leafBits ++ I.childBits ++ I.acceptBits).length + i := by
    simp only [List.length_append, length_headerBits, depthBits, leafBits, childBits, acceptBits,
      List.length_ofFn, offIn]
  rw [heq]
  simpa only [encode, List.append_nil, inputBits, List.getElem_ofFn] using hslice

/-- `SymCircuitValueInstance.encode` is strictly injective. -/
theorem encode_injective : Function.Injective encode := by
  intro I₁ I₂ heq
  obtain ⟨hd, hs, hm, hn, hout, _⟩ := headerBits_prefix_inj
    (by simpa only [encode, List.append_assoc] using heq)
  rcases I₁ with ⟨⟨n₁, s₁, d₁, m₁, gd₁, ls₁, ch₁, acc₁, gdl₁, cdl₁, cll₁, asl₁⟩, x₁, o₁,
    lsp₁, chz₁, asz₁⟩
  rcases I₂ with ⟨⟨n₂, s₂, d₂, m₂, gd₂, ls₂, ch₂, acc₂, gdl₂, cdl₂, cll₂, asl₂⟩, x₂, o₂,
    lsp₂, chz₂, asz₂⟩
  dsimp only at hd hs hm hn hout lsp₁ lsp₂ chz₁ chz₂ asz₁ asz₂
  subst hd hs hm hn
  have ho : o₁ = o₂ := Fin.ext hout
  subst ho
  set I₁ : SymCircuitValueInstance :=
    ⟨⟨n₁, s₁, d₁, m₁, gd₁, ls₁, ch₁, acc₁, gdl₁, cdl₁, cll₁, asl₁⟩, x₁, o₁, lsp₁, chz₁, asz₁⟩
  set I₂ : SymCircuitValueInstance :=
    ⟨⟨n₁, s₁, d₁, m₁, gd₂, ls₂, ch₂, acc₂, gdl₂, cdl₂, cll₂, asl₂⟩, x₂, o₁, lsp₂, chz₂, asz₂⟩
  have hgd : gd₁ = gd₂ := by
    funext g
    have hle1 := gdl₁ g
    have hle2 := gdl₂ g
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := getElem?_encode_depth I₁ g.isLt (by omega : gd₁ g < d₁)
      have h2 := getElem?_encode_depth I₂ g.isLt (by omega : gd₁ g < d₁)
      rw [heq] at h1
      have h3 := h1.symm.trans h2
      simp [I₁, I₂, hlt] at h3
    · have h1 := getElem?_encode_depth I₁ g.isLt (by omega : gd₂ g < d₁)
      have h2 := getElem?_encode_depth I₂ g.isLt (by omega : gd₂ g < d₁)
      rw [heq] at h1
      have h3 := h1.symm.trans h2
      simp [I₁, I₂, hgt] at h3
  have hls : ls₁ = ls₂ := by
    funext g
    by_cases hg0 : gd₁ g = 0
    · have hg0' : gd₂ g = 0 := hgd ▸ hg0
      have h1 := getElem?_encode_leaf I₁ g.isLt (leafCode_lt (ls₁ g))
      have h2 := getElem?_encode_leaf I₂ g.isLt (leafCode_lt (ls₁ g))
      rw [heq] at h1
      have h3 := h1.symm.trans h2
      simp only [I₁, I₂, hg0, hg0', ↓reduceIte, decide_true, Option.some.injEq,
        true_eq_decide_iff] at h3
      exact leafCode_injective h3.symm
    · have hpos1 : 1 ≤ gd₁ g := by omega
      have hpos2 : 1 ≤ gd₂ g := by rw [← hgd]; omega
      rw [lsp₁ g hpos1, lsp₂ g hpos2]
  have hch : ch₁ = ch₂ := by
    funext g
    by_cases hg0 : gd₁ g = 0
    · rw [chz₁ g hg0, chz₂ g (hgd ▸ hg0)]
    · have hpos1 : 1 ≤ gd₁ g := by omega
      have hpos2 : 1 ≤ gd₂ g := by rw [← hgd]; omega
      refine List.ext_getElem? fun p => ?_
      by_cases hp : p < m₁
      · cases h1 : (ch₁ g)[p]? with
        | none =>
          cases h2 : (ch₂ g)[p]? with
          | none => rfl
          | some v =>
            have e1 := getElem?_encode_child I₁ g.isLt hp v.isLt
            have e2 := getElem?_encode_child I₂ g.isLt hp v.isLt
            rw [heq] at e1
            have e3 := e1.symm.trans e2
            simp [I₁, I₂, h1, h2] at e3
        | some v =>
          have e1 := getElem?_encode_child I₁ g.isLt hp v.isLt
          have e2 := getElem?_encode_child I₂ g.isLt hp v.isLt
          rw [heq] at e1
          have e3 := e1.symm.trans e2
          simp only [I₁, I₂, h1, decide_true, Option.some.injEq, true_eq_decide_iff] at e3
          exact e3.symm
      · rw [List.getElem?_eq_none ((cll₁ g hpos1).trans (by omega)),
          List.getElem?_eq_none ((cll₂ g hpos2).trans (by omega))]
  have hacc : acc₁ = acc₂ := by
    funext g
    by_cases hg0 : gd₁ g = 0
    · rw [asz₁ g hg0, asz₂ g (hgd ▸ hg0)]
    · have hpos1 : 1 ≤ gd₁ g := by omega
      have hpos2 : 1 ≤ gd₂ g := by rw [← hgd]; omega
      ext a
      by_cases ha : a < m₁ + 1
      · have e1 := getElem?_encode_accept I₁ g.isLt ha
        have e2 := getElem?_encode_accept I₂ g.isLt ha
        rw [heq] at e1
        have e3 := e1.symm.trans e2
        simpa only [I₁, I₂, Option.some.injEq, decide_eq_decide] using e3
      · constructor
        · intro h; exact absurd ((asl₁ g hpos1 a h).trans (cll₁ g hpos1)) (by omega)
        · intro h; exact absurd ((asl₂ g hpos2 a h).trans (cll₂ g hpos2)) (by omega)
  have hx : x₁ = x₂ := by
    funext i
    have e1 := getElem?_encode_input I₁ i.isLt
    have e2 := getElem?_encode_input I₂ i.isLt
    rw [heq] at e1
    have e3 := e1.symm.trans e2
    simpa only [I₁, I₂, Option.some.injEq] using e3
  subst hgd hls hch hacc hx
  rfl

end SymCircuitValueInstance

/-- Named binary encoding of `SymCircuitValueInstance` (`1^d 0 1^s 0 1^m 0 1^n 0 1^out 0` header
followed by flat thermometer depth, one-hot leaf, slot-indexed child, accepting-weight, and input
bit arrays). -/
@[expose] def encSymCircuitValue : SymCircuitValueInstance ↪ List Bool :=
  ⟨SymCircuitValueInstance.encode, SymCircuitValueInstance.encode_injective⟩

/-- Bounded-depth normalized symmetric-circuit value language parameterized by logarithmic depth
factor `c : ℕ`: accepts binary words `w` validly encoding a `SymCircuitValueInstance` with
`maxDepth ≤ c * (Nat.log2 w.length + 1)` that evaluates to `true`. -/
@[expose] def symCircuitValueLang (c : ℕ) : Set (List Bool) :=
  {w | ∃ I : SymCircuitValueInstance,
    encSymCircuitValue I = w ∧
    I.circuit.maxDepth ≤ c * (Nat.log2 w.length + 1) ∧
    I.eval = true}

/-- Slice-3C-ready membership characterization for any encoded `SymCircuitValueInstance` satisfying
the logarithmic depth bound. -/
theorem encSymCircuitValue_mem_symCircuitValueLang_iff (c : ℕ) (I : SymCircuitValueInstance)
    (hdepth : I.circuit.maxDepth ≤ c * (Nat.log2 (encSymCircuitValue I).length + 1)) :
    encSymCircuitValue I ∈ symCircuitValueLang c ↔ I.eval = true := by
  constructor
  · rintro ⟨I', hI', -, hev⟩
    obtain rfl := encSymCircuitValue.injective hI'
    exact hev
  · intro hev
    exact ⟨I, rfl, hdepth, hev⟩

/-- Direct membership characterization for any `SymLayerCircuit` (including `majority`, `threshold`,
`modGate q`, `AND`, `OR`, and `NOT` circuits bridged via `SymLayerCircuit.ofExtCircuit`). -/
theorem ofSymLayerCircuit_mem_symCircuitValueLang_iff (c : ℕ) (C : SymLayerCircuit)
    (x : Fin C.numInputs → Bool) (outGate : Fin C.numGates)
    (hdepth : C.maxDepth ≤
      c * (Nat.log2 (encSymCircuitValue (.ofSymLayerCircuit C x outGate)).length + 1)) :
    encSymCircuitValue (.ofSymLayerCircuit C x outGate) ∈ symCircuitValueLang c ↔
      C.evalGate x outGate = true := by
  rw [encSymCircuitValue_mem_symCircuitValueLang_iff c _ hdepth,
    SymCircuitValueInstance.eval_ofSymLayerCircuit]

/-! ### Section 2: Bit-level validation predicate and instance reconstruction -/

/-- Structural bit-level validity predicate on an arbitrary binary word `w` with parsed header
`(d, s, m, n, out)`. Holds iff `w` is the exact encoding of some `SymCircuitValueInstance` with
depth at most `c * (Nat.log2 w.length + 1)`. -/
private structure ValidWord (c : ℕ) (w : List Bool) (d s m n out : ℕ) : Prop where
  out_lt : out < s
  len_eq : w.length = SymCircuitValueInstance.encodedLength d s m n out
  hdr_eq : w.take (d + s + m + n + out + 5) = SymCircuitValueInstance.headerBits d s m n out
  depth_cap : d ≤ c * (Nat.log2 w.length + 1)
  depth_mono : ∀ g < s, ∀ j, j + 1 < d →
    w.getD ((d + s + m + n + out + 5) + g * d + (j + 1)) false = true →
    w.getD ((d + s + m + n + out + 5) + g * d + j) false = true
  leaf_count : ∀ g < s,
    let offD := d + s + m + n + out + 5
    let offL := offD + s * d
    let isLeaf := d = 0 ∨ w.getD (offD + g * d) false = false
    ((List.range (n + 2)).filter fun t => w.getD (offL + g * (n + 2) + t) false).length =
      if isLeaf then 1 else 0
  child_zero : ∀ g < s,
    let offD := d + s + m + n + out + 5
    let offC := offD + s * d + s * (n + 2)
    (d = 0 ∨ w.getD (offD + g * d) false = false) →
    ∀ p < m, ∀ h < s, w.getD (offC + (g * m + p) * s + h) false = false
  child_pos_unique : ∀ g < s,
    let offD := d + s + m + n + out + 5
    let offC := offD + s * d + s * (n + 2)
    (0 < d ∧ w.getD (offD + g * d) false = true) →
    ∀ p < m,
      ((List.range s).filter fun h => w.getD (offC + (g * m + p) * s + h) false).length ≤ 1
  child_pos_prefix : ∀ g < s,
    let offD := d + s + m + n + out + 5
    let offC := offD + s * d + s * (n + 2)
    (0 < d ∧ w.getD (offD + g * d) false = true) →
    ∀ p, p + 1 < m →
      (∃ h < s, w.getD (offC + (g * m + (p + 1)) * s + h) false = true) →
      ∃ h < s, w.getD (offC + (g * m + p) * s + h) false = true
  child_pos_depth : ∀ g < s,
    let offD := d + s + m + n + out + 5
    let offC := offD + s * d + s * (n + 2)
    (0 < d ∧ w.getD (offD + g * d) false = true) →
    ∀ p < m, ∀ h < s, w.getD (offC + (g * m + p) * s + h) false = true →
      ∀ j < d, w.getD (offD + h * d + j) false = true →
        j + 1 < d ∧ w.getD (offD + g * d + (j + 1)) false = true
  acc_zero : ∀ g < s,
    let offD := d + s + m + n + out + 5
    let offA := offD + s * d + s * (n + 2) + s * m * s
    (d = 0 ∨ w.getD (offD + g * d) false = false) →
    ∀ a < m + 1, w.getD (offA + g * (m + 1) + a) false = false
  acc_pos_le : ∀ g < s,
    let offD := d + s + m + n + out + 5
    let offC := offD + s * d + s * (n + 2)
    let offA := offC + s * m * s
    (0 < d ∧ w.getD (offD + g * d) false = true) →
    let deg := ((List.range m).filter fun p =>
      (List.range s).any fun h => w.getD (offC + (g * m + p) * s + h) false).length
    ∀ a < m + 1, deg < a → w.getD (offA + g * (m + 1) + a) false = false

private theorem monotone_thermometer_eq {d : ℕ} (f : ℕ → Bool)
    (hmono : ∀ j, j + 1 < d → f (j + 1) = true → f j = true) :
    let val := ((List.range d).filter f).length
    val ≤ d ∧ ∀ j < d, f j = decide (j < val) := by
  have hpref : ∀ a b, a ≤ b → b < d → f b = true → f a = true := by
    intro a b hab hb hfb
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction k with
    | zero => simpa using hfb
    | succ k ih => exact ih (by omega) (by omega) (hmono (a + k) (by omega) hfb)
  have hfilt : ∀ k ≤ d, (∀ j < k, f j = true) → (∀ j, k ≤ j → j < d → f j = false) →
      ((List.range d).filter f).length = k := by
    intro k hk ht hf
    have heq : (List.range d).filter f = List.range k := by
      have hsplit : List.range d = List.range k ++ (List.range (d - k)).map (· + k) := by
        refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
        by_cases hik : i < k
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp; omega
      rw [hsplit, List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
      · simp
      · intro x hx
        rw [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [List.mem_range] at hy
        simp [hf (y + k) (by omega) (by omega)]
      · intro x hx
        rw [List.mem_range] at hx
        exact ht x hx
    rw [heq, List.length_range]
  by_cases hall : ∀ j < d, f j = true
  · have hv : ((List.range d).filter f).length = d :=
      hfilt d le_rfl hall fun _ h1 h2 => absurd h1 (not_le_of_gt h2)
    refine ⟨by omega, fun j hj => by simp [hv, hj, hall j hj]⟩
  · push Not at hall
    let k := Nat.find hall
    have hk_spec : k < d ∧ f k ≠ true := Nat.find_spec hall
    have hkt : ∀ j < k, f j = true := fun j hj => by
      by_contra hne
      exact Nat.find_min hall hj ⟨by omega, hne⟩
    have hkf : ∀ j, k ≤ j → j < d → f j = false := fun j hkj hjd => by
      cases hfj : f j with
      | false => rfl
      | true => exact absurd (hpref k j hkj hjd hfj) hk_spec.2
    have hv : ((List.range d).filter f).length = k := hfilt k hk_spec.1.le hkt hkf
    refine ⟨by omega, fun j hj => ?_⟩
    by_cases hjk : j < k
    · simp [hv, hjk, hkt j hjk]
    · simp [hv, hjk, hkf j (by omega) hj]

private theorem encode_eq_of_section_getElem? {d s m n out : ℕ} {enc w : List Bool}
    (hspos : 0 < s) (hlen : enc.length = w.length)
    (hlenW : w.length = SymCircuitValueInstance.encodedLength d s m n out)
    (hHdr : ∀ idx < d + s + m + n + out + 5, enc[idx]? = w[idx]?)
    (hD : ∀ g < s, ∀ j < d,
      enc[(d + s + m + n + out + 5) + g * d + j]? = w[(d + s + m + n + out + 5) + g * d + j]?)
    (hL : ∀ g < s, ∀ t < n + 2,
      enc[(d + s + m + n + out + 5) + s * d + g * (n + 2) + t]? =
        w[(d + s + m + n + out + 5) + s * d + g * (n + 2) + t]?)
    (hC : ∀ g < s, ∀ p < m, ∀ h < s,
      enc[(d + s + m + n + out + 5) + s * d + s * (n + 2) + (g * m + p) * s + h]? =
        w[(d + s + m + n + out + 5) + s * d + s * (n + 2) + (g * m + p) * s + h]?)
    (hA : ∀ g < s, ∀ a < m + 1,
      enc[(d + s + m + n + out + 5) + s * d + s * (n + 2) + s * m * s + g * (m + 1) + a]? =
        w[(d + s + m + n + out + 5) + s * d + s * (n + 2) + s * m * s + g * (m + 1) + a]?)
    (hI : ∀ i < n,
      enc[(d + s + m + n + out + 5) + s * d + s * (n + 2) + s * m * s + s * (m + 1) + i]? =
        w[(d + s + m + n + out + 5) + s * d + s * (n + 2) + s * m * s + s * (m + 1) + i]?) :
    enc = w := by
  let offD := d + s + m + n + out + 5
  let offL := offD + s * d
  let offC := offL + s * (n + 2)
  let offA := offC + s * m * s
  let offI := offA + s * (m + 1)
  refine List.ext_getElem hlen fun idx h1 h2 => ?_
  have hget : enc[idx]? = w[idx]? := by
    by_cases hcA : idx < offD
    · exact hHdr idx hcA
    · by_cases hcB : idx < offL
      · have hdpos : 0 < d := by
          by_contra h0; have : d = 0 := by omega
          simp only [offL, this, Nat.mul_zero, Nat.add_zero] at hcB; omega
        obtain ⟨g, j, hg, hj, hidx⟩ := symCvp_section_decomp hdpos (by omega) hcB
        rw [← hidx]; exact hD g hg j hj
      · by_cases hcC : idx < offC
        · obtain ⟨g, t, hg, ht, hidx⟩ := symCvp_section_decomp (by omega) (by omega) hcC
          rw [← hidx]; exact hL g hg t ht
        · by_cases hcD : idx < offA
          · have hmpos : 0 < m := by
              by_contra h0; have : m = 0 := by omega
              simp only [offA, this, Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hcD; omega
            let rel := idx - offC
            let h := rel % s
            let q := rel / s
            let p := q % m
            let g := q / m
            have hh : h < s := Nat.mod_lt _ hspos
            have hq : q < s * m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
            have hp : p < m := Nat.mod_lt _ hmpos
            have hg : g < s := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
            have hidx : offC + (g * m + p) * s + h = idx := by
              have h1' : q * s + h = rel := by rw [Nat.mul_comm]; exact Nat.div_add_mod rel s
              have h2' : g * m + p = q := by rw [Nat.mul_comm]; exact Nat.div_add_mod q m
              rw [h2', Nat.add_assoc, h1']; omega
            rw [← hidx]; exact hC g hg p hp h hh
          · by_cases hcE : idx < offI
            · obtain ⟨g, a, hg, ha, hidx⟩ := symCvp_section_decomp (by omega) (by omega) hcE
              rw [← hidx]; exact hA g hg a ha
            · let i := idx - offI
              have hi : i < n := by
                simp only [SymCircuitValueInstance.encodedLength] at hlenW; omega
              have hidx : offI + i = idx := by omega
              rw [← hidx]; exact hI i hi
  simpa only [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.some.injEq] using hget

private theorem validWord_reconstruct_encode_eq {c d s m n out : ℕ} {w : List Bool}
    (hv : ValidWord c w d s m n out) (I : SymCircuitValueInstance)
    (hd_eq : I.circuit.maxDepth = d) (hs_eq : I.circuit.numGates = s)
    (hm_eq : I.circuit.maxFanIn = m) (hn_eq : I.circuit.numInputs = n)
    (ho_eq : I.outGate.val = out)
    (hgd_bit : ∀ (g : ℕ) (hg : g < s) (j : ℕ), j < d →
      w.getD ((d + s + m + n + out + 5) + g * d + j) false =
        decide (j < I.circuit.gateDepth ⟨g, hs_eq.symm ▸ hg⟩))
    (hls_bit : ∀ (g : ℕ) (hg : g < s) (t : ℕ), t < n + 2 →
      w.getD ((d + s + m + n + out + 5) + s * d + g * (n + 2) + t) false =
        if I.circuit.gateDepth ⟨g, hs_eq.symm ▸ hg⟩ = 0 then
          decide (SymCircuitValueInstance.leafCode
            (I.circuit.leafSpec ⟨g, hs_eq.symm ▸ hg⟩) = t)
        else false)
    (hch_bit : ∀ (g : ℕ) (hg : g < s) (p : ℕ) (h : ℕ) (hh : h < s), p < m →
      w.getD ((d + s + m + n + out + 5) + s * d + s * (n + 2) + (g * m + p) * s + h) false =
        decide ((I.circuit.children ⟨g, hs_eq.symm ▸ hg⟩)[p]? = some ⟨h, hs_eq.symm ▸ hh⟩))
    (hacc_bit : ∀ (g : ℕ) (hg : g < s) (a : ℕ), a < m + 1 →
      ((a ∈ I.circuit.acceptSet ⟨g, hs_eq.symm ▸ hg⟩) ↔
        w.getD ((d + s + m + n + out + 5) + s * d + s * (n + 2) + s * m * s +
          g * (m + 1) + a) false = true))
    (hin_eq : ∀ (i : ℕ) (hi : i < n),
      I.input ⟨i, hn_eq.symm ▸ hi⟩ =
        w.getD ((d + s + m + n + out + 5) + s * d + s * (n + 2) + s * m * s +
          s * (m + 1) + i) false) :
    I.encode = w := by
  let offD := d + s + m + n + out + 5
  let offL := offD + s * d
  let offC := offL + s * (n + 2)
  let offA := offC + s * m * s
  let offI := offA + s * (m + 1)
  have hlen : I.encode.length = w.length := by
    rw [I.length_encode, ho_eq, hd_eq, hs_eq, hm_eq, hn_eq, hv.len_eq]
  have hI_hdr : ∀ idx < offD, I.encode[idx]? = w[idx]? := by
    intro idx hA
    have htk : w.take offD = SymCircuitValueInstance.headerBits d s m n out := hv.hdr_eq
    have h1' : idx < (SymCircuitValueInstance.headerBits d s m n out).length := by
      rw [SymCircuitValueInstance.length_headerBits]; exact hA
    have h1_eq : I.encode = SymCircuitValueInstance.headerBits d s m n out ++
        (I.depthBits ++ I.leafBits ++ I.childBits ++ I.acceptBits ++ I.inputBits) := by
      simp only [SymCircuitValueInstance.encode, hd_eq, hs_eq, hm_eq, hn_eq, ho_eq,
        List.append_assoc]
    rw [h1_eq, List.getElem?_append_left h1', ← htk, List.getElem?_take_of_lt hA]
  have hI_d : ∀ (g : ℕ), g < s → ∀ j < d, I.encode[offD + g * d + j]? = w[offD + g * d + j]? := by
    intro g hg j hj
    have he := I.getElem?_encode_depth (hs_eq.symm ▸ hg) (hd_eq.symm ▸ hj)
    simp only [hd_eq, hs_eq, hm_eq, hn_eq, ho_eq] at he
    have hlt : offD + g * d + j < w.length := by
      rw [hv.len_eq]; simp only [SymCircuitValueInstance.encodedLength, offD]
      have := symCvp_mul_add_lt hg hj; omega
    have hspec := hgd_bit g hg j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hspec
    rw [show offD + g * d + j = d + s + m + n + out + 5 + g * d + j from rfl, he,
      ← hspec, List.getElem?_eq_getElem hlt]
  have hI_l : ∀ (g : ℕ), g < s → ∀ t < n + 2,
      I.encode[offL + g * (n + 2) + t]? = w[offL + g * (n + 2) + t]? := by
    intro g hg t ht
    have he := I.getElem?_encode_leaf (hs_eq.symm ▸ hg) (hn_eq.symm ▸ ht)
    simp only [hd_eq, hs_eq, hm_eq, hn_eq, ho_eq] at he
    have hlt : offL + g * (n + 2) + t < w.length := by
      rw [hv.len_eq]; simp only [SymCircuitValueInstance.encodedLength, offL, offD]
      have := symCvp_mul_add_lt hg ht; omega
    have hspec := hls_bit g hg t ht
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hspec
    rw [show offL + g * (n + 2) + t =
        (d + s + m + n + out + 5) + s * d + g * (n + 2) + t from rfl,
      he, ← hspec, List.getElem?_eq_getElem hlt]
  have hI_c : ∀ (g : ℕ), g < s → ∀ p < m, ∀ h < s,
      I.encode[offC + (g * m + p) * s + h]? = w[offC + (g * m + p) * s + h]? := by
    intro g hg p hp h hh
    have he := I.getElem?_encode_child (hs_eq.symm ▸ hg) (hm_eq.symm ▸ hp) (hs_eq.symm ▸ hh)
    simp only [hd_eq, hs_eq, hm_eq, hn_eq, ho_eq] at he
    have hlt : offC + (g * m + p) * s + h < w.length := by
      rw [hv.len_eq]; simp only [SymCircuitValueInstance.encodedLength, offC, offL, offD]
      have := symCvp_mul_add_lt (symCvp_mul_add_lt hg hp) hh; omega
    have hspec := hch_bit g hg p h hh hp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hspec
    have hoff : offC + (g * m + p) * s + h =
        (d + s + m + n + out + 5) + s * d + s * (n + 2) + (g * m + p) * s + h := rfl
    rw [hoff, he, ← hoff, List.getElem?_eq_getElem hlt, hspec]
  have hI_a : ∀ (g : ℕ), g < s → ∀ a < m + 1,
      I.encode[offA + g * (m + 1) + a]? = w[offA + g * (m + 1) + a]? := by
    intro g hg a ha
    have he := I.getElem?_encode_accept (hs_eq.symm ▸ hg) (hm_eq.symm ▸ ha)
    simp only [hd_eq, hs_eq, hm_eq, hn_eq, ho_eq] at he
    have hlt : offA + g * (m + 1) + a < w.length := by
      rw [hv.len_eq]; simp only [SymCircuitValueInstance.encodedLength, offA, offC, offL, offD]
      have := symCvp_mul_add_lt hg ha; omega
    have hoff : offA + g * (m + 1) + a =
        (d + s + m + n + out + 5) + s * d + s * (n + 2) + s * m * s + g * (m + 1) + a := rfl
    rw [hoff, he, ← hoff, List.getElem?_eq_getElem hlt]
    congr 1
    have hbit : w.getD ((d + s + m + n + out + 5) + s * d + s * (n + 2) + s * m * s +
        g * (m + 1) + a) false = w[offA + g * (m + 1) + a]'hlt := by
      change w.getD (offA + g * (m + 1) + a) false = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    by_cases hmem : a ∈ I.circuit.acceptSet ⟨g, hs_eq.symm ▸ hg⟩
    · have ht := (hacc_bit g hg a ha).mp hmem
      rw [hbit] at ht
      simp only [hmem, decide_true, ht]
    · have hf : w[offA + g * (m + 1) + a]'hlt = false := by
        cases hb : w[offA + g * (m + 1) + a]'hlt with
        | false => rfl
        | true => exact absurd ((hacc_bit g hg a ha).mpr (hbit.trans hb)) hmem
      simp only [hmem, decide_false, hf]
  have hI_i : ∀ i < n, I.encode[offI + i]? = w[offI + i]? := by
    intro i hi
    have he := I.getElem?_encode_input (hn_eq.symm ▸ hi)
    simp only [hd_eq, hs_eq, hm_eq, hn_eq, ho_eq] at he
    have hlt : offI + i < w.length := by
      rw [hv.len_eq]
      simp only [SymCircuitValueInstance.encodedLength, offI, offA, offC, offL, offD]
      omega
    have hoff : offI + i = (d + s + m + n + out + 5) + s * d + s * (n + 2) + s * m * s +
        s * (m + 1) + i := rfl
    rw [hoff, he, hin_eq i hi, ← hoff, List.getElem?_eq_getElem hlt]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact encode_eq_of_section_getElem? (by have := hv.out_lt; omega) hlen hv.len_eq
    hI_hdr hI_d hI_l hI_c hI_a hI_i

private theorem exists_instance_of_validWord {c d s m n out : ℕ} {w : List Bool}
    (hv : ValidWord c w d s m n out) :
    ∃ I : SymCircuitValueInstance,
      encSymCircuitValue I = w ∧
      I.circuit.maxDepth ≤ c * (Nat.log2 w.length + 1) := by
  let offD := d + s + m + n + out + 5
  let offL := offD + s * d
  let offC := offL + s * (n + 2)
  let offA := offC + s * m * s
  let offI := offA + s * (m + 1)
  let gd : Fin s → ℕ := fun g =>
    ((List.range d).filter fun j => w.getD (offD + g.val * d + j) false).length
  have hgd_spec : ∀ g : Fin s, gd g ≤ d ∧
      ∀ j < d, w.getD (offD + g.val * d + j) false = decide (j < gd g) := fun g =>
    monotone_thermometer_eq (fun j => w.getD (offD + g.val * d + j) false)
      (hv.depth_mono g.val g.isLt)
  have hgd_zero_iff : ∀ g : Fin s,
      gd g = 0 ↔ (d = 0 ∨ w.getD (offD + g.val * d) false = false) := fun g => by
    rcases eq_or_ne d 0 with rfl | hdpos
    · have := (hgd_spec g).1; simp [show gd g = 0 by omega]
    · have h0 := (hgd_spec g).2 0 (Nat.pos_of_ne_zero hdpos)
      simp only [Nat.add_zero] at h0
      rw [h0]; simp [hdpos]
  have hgd_pos_iff : ∀ g : Fin s,
      1 ≤ gd g ↔ (0 < d ∧ w.getD (offD + g.val * d) false = true) := fun g => by
    rcases eq_or_ne d 0 with rfl | hdpos
    · have := (hgd_spec g).1; simp [show ¬ 1 ≤ gd g by omega]
    · have h0 := (hgd_spec g).2 0 (Nat.pos_of_ne_zero hdpos)
      simp only [Nat.add_zero] at h0
      rw [h0]; simp [Nat.pos_of_ne_zero hdpos]; omega
  let decodeLeaf : ℕ → LeafSource n := fun t =>
    if t = 0 then .const false
    else if t = 1 then .const true
    else if h : t - 2 < n then .input ⟨t - 2, h⟩ else .const false
  have hdecodeLeaf_code : ∀ t < n + 2, SymCircuitValueInstance.leafCode (decodeLeaf t) = t := by
    intro t ht
    rcases t with _ | _ | t'
    · rfl
    · rfl
    · dsimp only [decodeLeaf]
      simp only [show ¬ (t' + 2 = 0) by omega, show ¬ (t' + 2 = 1) by omega,
        show t' + 2 - 2 < n by omega, ↓reduceIte, ↓reduceDIte, SymCircuitValueInstance.leafCode]
      omega
  let ls : Fin s → LeafSource n := fun g =>
    if gd g = 0 then
      match ((List.range (n + 2)).filter fun t => w.getD (offL + g.val * (n + 2) + t) false) with
      | t :: _ => decodeLeaf t
      | [] => .const false
    else .const false
  have hls_bit : ∀ (g : Fin s) (t : ℕ), t < n + 2 →
      w.getD (offL + g.val * (n + 2) + t) false =
        if gd g = 0 then decide (SymCircuitValueInstance.leafCode (ls g) = t) else false := by
    intro g t ht
    have hcnt := hv.leaf_count g.val g.isLt
    change ((List.range (n + 2)).filter fun t' =>
        w.getD (offL + g.val * (n + 2) + t') false).length =
      if (d = 0 ∨ w.getD (offD + g.val * d) false = false) then 1 else 0 at hcnt
    by_cases hg0 : gd g = 0
    · have his : d = 0 ∨ w.getD (offD + g.val * d) false = false := (hgd_zero_iff g).mp hg0
      simp only [his, ↓reduceIte] at hcnt
      set fl := (List.range (n + 2)).filter fun t' => w.getD (offL + g.val * (n + 2) + t') false
      rcases List.length_eq_one_iff.mp hcnt with ⟨t0, hfl⟩
      have ht0_mem : t0 ∈ fl := by rw [hfl]; simp
      have ht0_spec := List.mem_filter.mp ht0_mem
      have ht0_lt : t0 < n + 2 := List.mem_range.mp ht0_spec.1
      have hlsg : ls g = decodeLeaf t0 := by
        dsimp only [ls]
        simp only [hg0, ↓reduceIte]
        change (match fl with | t :: _ => decodeLeaf t | [] => .const false) = _
        rw [hfl]
      simp only [hg0, ↓reduceIte, hlsg, hdecodeLeaf_code t0 ht0_lt]
      by_cases heq : t0 = t
      · subst heq
        simp only [decide_true]
        exact ht0_spec.2
      · simp only [heq, decide_false]
        by_contra htrue
        have hmem : t ∈ fl := List.mem_filter.mpr ⟨List.mem_range.mpr ht, by
          cases h : w.getD (offL + g.val * (n + 2) + t) false <;> simp_all⟩
        rw [hfl, List.mem_singleton] at hmem
        exact heq hmem.symm
    · have his : ¬ (d = 0 ∨ w.getD (offD + g.val * d) false = false) := fun h =>
        hg0 ((hgd_zero_iff g).mpr h)
      simp only [his, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff,
        List.mem_range] at hcnt
      simp only [hg0, ↓reduceIte]
      have hnt := hcnt t ht
      cases h : w.getD (offL + g.val * (n + 2) + t) false <;> simp_all
  let slotHas (g : Fin s) (p : ℕ) : Bool :=
    (List.range s).any fun h => w.getD (offC + (g.val * m + p) * s + h) false
  let deg (g : Fin s) : ℕ := ((List.range m).filter (slotHas g)).length
  have hslot_spec : ∀ (g : Fin s), 1 ≤ gd g →
      deg g ≤ m ∧ ∀ p < m, slotHas g p = decide (p < deg g) := fun g hg =>
    monotone_thermometer_eq (slotHas g) fun p hp hnext => by
      simp only [slotHas, List.any_eq_true, List.mem_range] at hnext ⊢
      exact hv.child_pos_prefix g.val g.isLt ((hgd_pos_iff g).mp hg) p hp hnext
  let slotChild (g : Fin s) (p : ℕ) : Fin s :=
    match (List.range s).filter fun h => w.getD (offC + (g.val * m + p) * s + h) false with
    | h :: _ => if hh : h < s then ⟨h, hh⟩ else ⟨out, hv.out_lt⟩
    | [] => ⟨out, hv.out_lt⟩
  let ch : Fin s → List (Fin s) := fun g =>
    if gd g = 0 then [] else (List.range (deg g)).map (slotChild g)
  have hch_len : ∀ g, 1 ≤ gd g → (ch g).length = deg g := fun g hg => by
    simp [ch, show ¬ gd g = 0 by omega]
  have hch_bit : ∀ (g : Fin s) (p : ℕ) (h : Fin s), p < m →
      w.getD (offC + (g.val * m + p) * s + h.val) false = decide ((ch g)[p]? = some h) := by
    intro g p h hp
    by_cases hg0 : gd g = 0
    · have h0 : w.getD (offC + (g.val * m + p) * s + h.val) false = false :=
        hv.child_zero g.val g.isLt ((hgd_zero_iff g).mp hg0) p hp h.val h.isLt
      simp only [ch, hg0, ↓reduceIte, List.getElem?_nil, reduceCtorEq, decide_false]
      exact h0
    · have hgpos : 1 ≤ gd g := by omega
      have hss := (hslot_spec g hgpos).2 p hp
      have huniq : ((List.range s).filter fun h' =>
          w.getD (offC + (g.val * m + p) * s + h') false).length ≤ 1 :=
        hv.child_pos_unique g.val g.isLt ((hgd_pos_iff g).mp hgpos) p hp
      set fl := (List.range s).filter fun h' => w.getD (offC + (g.val * m + p) * s + h') false
      by_cases hpd : p < deg g
      · have hany : slotHas g p = true := by rw [hss]; simp [hpd]
        simp only [slotHas, List.any_eq_true, List.mem_range] at hany
        obtain ⟨h0, hh0s, hh0t⟩ := hany
        have hfl_ne : fl ≠ [] := fun he => by
          have : h0 ∈ fl := List.mem_filter.mpr ⟨List.mem_range.mpr hh0s, hh0t⟩
          rw [he] at this; cases this
        have hfl_len : fl.length = 1 := by
          have hpos : 0 < fl.length := List.length_pos_iff.mpr hfl_ne
          omega
        rcases List.length_eq_one_iff.mp hfl_len with ⟨h1, hfl1⟩
        have hh1_spec := List.mem_filter.mp (show h1 ∈ fl by rw [hfl1]; simp)
        have hh1_lt : h1 < s := List.mem_range.mp hh1_spec.1
        have hsc : slotChild g p = ⟨h1, hh1_lt⟩ := by
          simp only [slotChild]
          change (match fl with | h :: _ => _ | [] => _) = _
          rw [hfl1]; simp [hh1_lt]
        have hget : (ch g)[p]? = some ⟨h1, hh1_lt⟩ := by
          simp only [ch, hg0, ↓reduceIte, List.getElem?_map, List.getElem?_range hpd,
            Option.map_some, hsc]
        rw [hget]
        by_cases heq : (⟨h1, hh1_lt⟩ : Fin s) = h
        · subst heq
          simp only [decide_true]
          exact hh1_spec.2
        · simp only [Option.some.injEq, heq, decide_false]
          by_contra htr
          have hmem : h.val ∈ fl := List.mem_filter.mpr ⟨List.mem_range.mpr h.isLt, by
            cases hb : w.getD (offC + (g.val * m + p) * s + h.val) false <;> simp_all⟩
          rw [hfl1, List.mem_singleton] at hmem
          exact heq (Fin.ext hmem.symm)
      · have hany : slotHas g p = false := by rw [hss]; simp [hpd]
        have hget : (ch g)[p]? = none := by
          rw [List.getElem?_eq_none (by rw [hch_len g hgpos]; omega)]
        rw [hget]
        simp only [reduceCtorEq, decide_false]
        cases hb : w.getD (offC + (g.val * m + p) * s + h.val) false with
        | false => rfl
        | true =>
          have : slotHas g p = true := List.any_eq_true.mpr ⟨h.val, List.mem_range.mpr h.isLt, hb⟩
          rw [hany] at this; cases this
  let acc : Fin s → Finset ℕ := fun g =>
    (Finset.range (m + 1)).filter fun a => w.getD (offA + g.val * (m + 1) + a) false = true
  let C : SymLayerCircuit :=
    { numInputs := n
      numGates := s
      maxDepth := d
      maxFanIn := m
      gateDepth := gd
      leafSpec := ls
      children := ch
      acceptSet := acc
      gateDepth_le := fun g => (hgd_spec g).1
      child_depth_lt := fun g hg h hh => by
        have hg0 : ¬ gd g = 0 := by omega
        simp only [ch, hg0, ↓reduceIte, List.mem_map, List.mem_range] at hh
        obtain ⟨p, hpd, rfl⟩ := hh
        have hpm : p < m := lt_of_lt_of_le hpd (hslot_spec g hg).1
        have hbit : w.getD (offC + (g.val * m + p) * s + (slotChild g p).val) false = true := by
          rw [hch_bit g p (slotChild g p) hpm]
          simp [ch, hg0, hpd]
        have hdep := hv.child_pos_depth g.val g.isLt ((hgd_pos_iff g).mp hg) p hpm
          (slotChild g p).val (slotChild g p).isLt hbit
        rcases eq_or_ne (gd (slotChild g p)) 0 with h0 | hpos
        · omega
        · have hjlt : gd (slotChild g p) - 1 < d := by
            have := (hgd_spec (slotChild g p)).1; omega
          have hjb : w.getD (offD + (slotChild g p).val * d + (gd (slotChild g p) - 1)) false =
              true := by
            rw [(hgd_spec (slotChild g p)).2 _ hjlt]; simp; omega
          have ⟨h1, h2⟩ := hdep (gd (slotChild g p) - 1) hjlt hjb
          rw [(hgd_spec g).2 _ h1] at h2
          simp only [decide_eq_true_eq] at h2
          omega
      children_length_le := fun g hg => by rw [hch_len g hg]; exact (hslot_spec g hg).1
      acceptSet_le := fun g hg a ha => by
        rw [hch_len g hg]
        simp only [acc, Finset.mem_filter, Finset.mem_range] at ha
        by_contra hgt
        have hlt_a : ((List.range m).filter fun p =>
            (List.range s).any fun h =>
              w.getD (offC + (g.val * m + p) * s + h) false).length < a := by
          change deg g < a; omega
        have h0 : w.getD (offA + g.val * (m + 1) + a) false = false :=
          hv.acc_pos_le g.val g.isLt ((hgd_pos_iff g).mp hg) a ha.1 hlt_a
        rw [ha.2] at h0; cases h0 }
  let I : SymCircuitValueInstance :=
    { circuit := C
      input := fun i => w.getD (offI + i.val) false
      outGate := ⟨out, hv.out_lt⟩
      leafSpec_of_pos := fun g hg => by dsimp only [C] at hg ⊢; simp [ls, show ¬ gd g = 0 by omega]
      children_of_zero := fun g hg => by dsimp only [C] at hg ⊢; simp [ch, hg]
      acceptSet_of_zero := fun g hg => by
        dsimp only [C] at hg ⊢
        ext a
        simp only [acc, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
          not_and]
        intro ha htr
        have h0 : w.getD (offA + g.val * (m + 1) + a) false = false :=
          hv.acc_zero g.val g.isLt ((hgd_zero_iff g).mp hg) a ha
        rw [htr] at h0; cases h0 }
  refine ⟨I, ?_, hv.depth_cap⟩
  exact validWord_reconstruct_encode_eq hv I rfl rfl rfl rfl rfl
    (fun g hg j hj => (hgd_spec ⟨g, hg⟩).2 j hj)
    (fun g hg t ht => hls_bit ⟨g, hg⟩ t ht)
    (fun g hg p h hh hp => hch_bit ⟨g, hg⟩ p ⟨h, hh⟩ hp)
    (fun g hg a ha => by
      simp only [I, C, acc, Finset.mem_filter, Finset.mem_range, ha, true_and]; exact Iff.rfl)
    (fun _ _ => rfl)

private theorem validWord_of_instance {c : ℕ} (I : SymCircuitValueInstance)
    (hdepth : I.circuit.maxDepth ≤ c * (Nat.log2 I.encode.length + 1)) :
    ValidWord c I.encode I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn
      I.circuit.numInputs I.outGate.val := by
  let d := I.circuit.maxDepth
  let s := I.circuit.numGates
  let m := I.circuit.maxFanIn
  let n := I.circuit.numInputs
  let out := I.outGate.val
  let offD := d + s + m + n + out + 5
  let offL := offD + s * d
  let offC := offL + s * (n + 2)
  let offA := offC + s * m * s
  have hgetD_depth : ∀ (g : ℕ) (hg : g < s) (j : ℕ), j < d →
      I.encode.getD (offD + g * d + j) false = decide (j < I.circuit.gateDepth ⟨g, hg⟩) := by
    intro g hg j hj
    rw [List.getD_eq_getElem?_getD, I.getElem?_encode_depth hg hj]; rfl
  have hgetD_leaf : ∀ (g : ℕ) (hg : g < s) (t : ℕ), t < n + 2 →
      I.encode.getD (offL + g * (n + 2) + t) false =
        if I.circuit.gateDepth ⟨g, hg⟩ = 0 then
          decide (SymCircuitValueInstance.leafCode (I.circuit.leafSpec ⟨g, hg⟩) = t)
        else false := by
    intro g hg t ht
    rw [List.getD_eq_getElem?_getD, I.getElem?_encode_leaf hg ht]; rfl
  have hgetD_child : ∀ (g : ℕ) (hg : g < s) (p : ℕ), p < m → ∀ (h : ℕ) (hh : h < s),
      I.encode.getD (offC + (g * m + p) * s + h) false =
        decide ((I.circuit.children ⟨g, hg⟩)[p]? = some ⟨h, hh⟩) := by
    intro g hg p hp h hh
    rw [List.getD_eq_getElem?_getD, I.getElem?_encode_child hg hp hh]; rfl
  have hgetD_acc : ∀ (g : ℕ) (hg : g < s) (a : ℕ), a < m + 1 →
      I.encode.getD (offA + g * (m + 1) + a) false =
        decide (a ∈ I.circuit.acceptSet ⟨g, hg⟩) := by
    intro g hg a ha
    rw [List.getD_eq_getElem?_getD, I.getElem?_encode_accept hg ha]; rfl
  have hisLeaf : ∀ (g : ℕ) (hg : g < s),
      (d = 0 ∨ I.encode.getD (offD + g * d) false = false) ↔
        I.circuit.gateDepth ⟨g, hg⟩ = 0 := fun g hg => by
    rcases eq_or_ne d 0 with hd0 | hdpos
    · have := I.circuit.gateDepth_le ⟨g, hg⟩
      simp [hd0, show I.circuit.gateDepth ⟨g, hg⟩ = 0 by omega]
    · have h0 := hgetD_depth g hg 0 (Nat.pos_of_ne_zero hdpos)
      simp only [Nat.add_zero] at h0
      rw [h0]; simp [hdpos]
  have hisPos : ∀ (g : ℕ) (hg : g < s),
      (0 < d ∧ I.encode.getD (offD + g * d) false = true) ↔
        1 ≤ I.circuit.gateDepth ⟨g, hg⟩ := fun g hg => by
    rcases eq_or_ne d 0 with hd0 | hdpos
    · have := I.circuit.gateDepth_le ⟨g, hg⟩
      simp [hd0, show ¬ 1 ≤ I.circuit.gateDepth ⟨g, hg⟩ by omega]
    · have h0 := hgetD_depth g hg 0 (Nat.pos_of_ne_zero hdpos)
      simp only [Nat.add_zero] at h0
      rw [h0]; simp [Nat.pos_of_ne_zero hdpos]; omega
  refine
    { out_lt := I.outGate.isLt
      len_eq := I.length_encode
      hdr_eq := by
        simp only [SymCircuitValueInstance.encode, List.append_assoc]
        rw [List.take_left' (SymCircuitValueInstance.length_headerBits d s m n out)]
      depth_cap := hdepth
      depth_mono := fun g hg j hj h1 => by
        rw [hgetD_depth g hg (j + 1) hj, decide_eq_true_eq] at h1
        rw [hgetD_depth g hg j (by omega), decide_eq_true_eq]; omega
      leaf_count := fun g hg => by
        dsimp only
        have hif : (if d = 0 ∨ I.encode.getD (offD + g * d) false = false then 1 else 0) =
            (if I.circuit.gateDepth ⟨g, hg⟩ = 0 then 1 else 0) :=
          if_congr (hisLeaf g hg) rfl rfl
        rw [hif]
        by_cases hg0 : I.circuit.gateDepth ⟨g, hg⟩ = 0
        · simp only [hg0, ↓reduceIte]
          let t0 := SymCircuitValueInstance.leafCode (I.circuit.leafSpec ⟨g, hg⟩)
          have ht0 : t0 < n + 2 := SymCircuitValueInstance.leafCode_lt _
          have hfilt : ((List.range (n + 2)).filter fun t =>
              I.encode.getD (offL + g * (n + 2) + t) false) = [t0] := by
            have h1 : ((List.range (n + 2)).filter fun t =>
                I.encode.getD (offL + g * (n + 2) + t) false) =
                (List.range (n + 2)).filter (fun t => decide (t0 = t)) := by
              refine List.filter_congr fun t ht => ?_
              rw [hgetD_leaf g hg t (List.mem_range.mp ht)]
              simp only [hg0, ↓reduceIte]; rfl
            rw [h1]
            have hnodup : (List.range (n + 2)).Nodup := List.nodup_range
            have hsub : ∀ x, x ∈ (List.range (n + 2)).filter (fun t => decide (t0 = t)) ↔
                x = t0 := fun x => by
              simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
              exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ ht0, h.symm⟩⟩
            cases hfl : (List.range (n + 2)).filter (fun t => decide (t0 = t)) with
            | nil => exact absurd ((hsub t0).mpr rfl) (by rw [hfl]; simp)
            | cons a rest =>
              have ha : a = t0 := (hsub a).mp (by rw [hfl]; simp)
              rw [ha] at hfl ⊢
              cases rest with
              | nil => rfl
              | cons b rest' =>
                have hb : b = t0 := (hsub b).mp (by rw [hfl]; simp)
                rw [hb] at hfl
                have hnd : (t0 :: t0 :: rest').Nodup := hfl ▸ hnodup.filter _
                simp at hnd
          rw [hfilt]; simp
        · simp only [hg0, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff,
            List.mem_range]
          intro t ht
          rw [hgetD_leaf g hg t ht, ite_eq_right_iff.mpr (fun h => absurd h hg0)]; decide
      child_zero := fun g hg h0 p hp h hh => by
        rw [hgetD_child g hg p hp h hh, I.children_of_zero ⟨g, hg⟩ ((hisLeaf g hg).mp h0)]; rfl
      child_pos_unique := fun g hg hpos p hp => by
        cases hc : (I.circuit.children ⟨g, hg⟩)[p]? with
        | none =>
          have hnil : ((List.range s).filter fun h =>
              I.encode.getD (offC + (g * m + p) * s + h) false) = [] := by
            rw [List.filter_eq_nil_iff]
            intro h hh
            rw [hgetD_child g hg p hp h (List.mem_range.mp hh), hc]; simp
          rw [hnil]; decide
        | some v =>
          have h1 : ((List.range s).filter fun h =>
              I.encode.getD (offC + (g * m + p) * s + h) false) =
              (List.range s).filter (fun h => decide (v.val = h)) := by
            refine List.filter_congr fun h hh => ?_
            rw [hgetD_child g hg p hp h (List.mem_range.mp hh), hc]
            simp [Fin.ext_iff]
          rw [h1]
          have hnodup : ((List.range s).filter (fun h => decide (v.val = h))).Nodup :=
            List.nodup_range.filter _
          cases hfl : (List.range s).filter (fun h => decide (v.val = h)) with
          | nil => simp
          | cons a rest =>
            cases rest with
            | nil => simp
            | cons b rest' =>
              have ha : a ∈ (List.range s).filter (fun h => decide (v.val = h)) := by
                rw [hfl]; simp
              have hb : b ∈ (List.range s).filter (fun h => decide (v.val = h)) := by
                rw [hfl]; simp
              simp only [List.mem_filter, decide_eq_true_eq] at ha hb
              have hab : a = b := ha.2.symm.trans hb.2
              subst hab
              rw [hfl] at hnodup; simp at hnodup
      child_pos_prefix := fun g hg _ p hp ⟨h, hh, htr⟩ => by
        rw [hgetD_child g hg (p + 1) hp h hh, decide_eq_true_eq] at htr
        have hlen : p + 1 < (I.circuit.children ⟨g, hg⟩).length := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at htr; cases htr
        let v := (I.circuit.children ⟨g, hg⟩)[p]'(by omega)
        refine ⟨v.val, v.isLt, ?_⟩
        rw [hgetD_child g hg p (by omega) v.val v.isLt, List.getElem?_eq_getElem (by omega)]
        simp [v]
      child_pos_depth := fun g hg hpos p hp h hh htr j hj hjb => by
        rw [hgetD_child g hg p hp h hh, decide_eq_true_eq] at htr
        have hmem : (⟨h, hh⟩ : Fin s) ∈ I.circuit.children ⟨g, hg⟩ := List.mem_of_getElem? htr
        have hlt := I.circuit.child_depth_lt ⟨g, hg⟩ ((hisPos g hg).mp hpos) ⟨h, hh⟩ hmem
        rw [hgetD_depth h hh j hj, decide_eq_true_eq] at hjb
        have hle := I.circuit.gateDepth_le ⟨g, hg⟩
        refine ⟨by omega, ?_⟩
        rw [hgetD_depth g hg (j + 1) (by omega), decide_eq_true_eq]; omega
      acc_zero := fun g hg h0 a ha => by
        rw [hgetD_acc g hg a ha, I.acceptSet_of_zero ⟨g, hg⟩ ((hisLeaf g hg).mp h0)]; rfl
      acc_pos_le := fun g hg hpos a ha hgt => by
        have hdeg : ((List.range m).filter fun p =>
            (List.range s).any fun h => I.encode.getD (offC + (g * m + p) * s + h) false).length =
            (I.circuit.children ⟨g, hg⟩).length := by
          have hcl := I.circuit.children_length_le ⟨g, hg⟩ ((hisPos g hg).mp hpos)
          have hany : ∀ p < m,
              ((List.range s).any fun h => I.encode.getD (offC + (g * m + p) * s + h) false) =
                decide (p < (I.circuit.children ⟨g, hg⟩).length) := fun p hp => by
            by_cases hpl : p < (I.circuit.children ⟨g, hg⟩).length
            · simp only [hpl, decide_true, List.any_eq_true, List.mem_range]
              let v := (I.circuit.children ⟨g, hg⟩)[p]'hpl
              exact ⟨v.val, v.isLt, by
                rw [hgetD_child g hg p hp v.val v.isLt, List.getElem?_eq_getElem hpl]; simp [v]⟩
            · simp only [hpl, decide_false]
              cases hres : (List.range s).any fun h =>
                  I.encode.getD (offC + (g * m + p) * s + h) false with
              | false => rfl
              | true =>
                obtain ⟨h, hh, htr⟩ := List.any_eq_true.mp hres
                rw [hgetD_child g hg p hp h (List.mem_range.mp hh),
                  List.getElem?_eq_none (by omega)] at htr
                simp at htr
          have h1 : ((List.range m).filter fun p =>
              (List.range s).any fun h => I.encode.getD (offC + (g * m + p) * s + h) false) =
              List.range (I.circuit.children ⟨g, hg⟩).length := by
            have h2 : ((List.range m).filter fun p =>
                (List.range s).any fun h => I.encode.getD (offC + (g * m + p) * s + h) false) =
                (List.range m).filter (fun p => decide (p < (I.circuit.children ⟨g, hg⟩).length)) :=
              List.filter_congr fun p hp => hany p (List.mem_range.mp hp)
            rw [h2]
            have hsplit : List.range m = List.range (I.circuit.children ⟨g, hg⟩).length ++
                (List.range (m - (I.circuit.children ⟨g, hg⟩).length)).map
                  (· + (I.circuit.children ⟨g, hg⟩).length) := by
              refine List.ext_getElem (by simp; omega) fun i h1' h2' => ?_
              by_cases hik : i < (I.circuit.children ⟨g, hg⟩).length
              · rw [List.getElem_append_left (by simp; omega)]; simp
              · rw [List.getElem_append_right (by simp; omega)]; simp; omega
            rw [hsplit, List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
            · simp
            · intro x hx
              rw [List.mem_map] at hx
              obtain ⟨y, _, rfl⟩ := hx; simp
            · intro x hx; rw [List.mem_range] at hx; simp [hx]
          rw [h1, List.length_range]
        rw [hdeg] at hgt
        rw [hgetD_acc g hg a ha, decide_eq_false_iff_not]
        intro hmem
        exact absurd (I.circuit.acceptSet_le ⟨g, hg⟩ ((hisPos g hg).mp hpos) a hmem) (by omega) }

/-! ### Section 3: The 254-instruction, 30-register catalytic counter program -/

/-- Flat bit address `((ℓ * s + g) * (2 ^ k + 2) + slot) * k + b` in `CounterProgram.Expr`
(`r1 = s`, `r11 = k`, `r12 = 2 ^ k`). -/
private def bankAddrExpr (ℓE gE slotE bE : Expr) : Expr :=
  add (mul (add (mul (add (mul ℓE (reg 1)) gE) (add (reg 12) (const 2))) slotE) (reg 11)) bE

/-- 7-instruction ripple-carry (`r20 = 1`) / ripple-borrow (`r20 = 0`) block on `(ℓE, gE, slotE)`
using `r29` as the bit index. Preserves `r0..r28`. -/
private def symRippleBlock (base ret : ℕ) (ℓE gE slotE : Expr) : List CatInstr :=
  let a := bankAddrExpr ℓE gE slotE (reg 29)
  [ .lt (reg 29) (reg 11) (base + 1) ret,
    .catRead a (base + 2) (base + 4) ret,
    .catFlip a (base + 3),
    .lt (const 0) (reg 20) (base + 6) ret,
    .catFlip a (base + 5),
    .lt (const 0) (reg 20) ret (base + 6),
    .assign 29 (add (reg 29) (const 1)) base ]

/-- 8-instruction cell reader placing `(cell(ℓE, gE, slotE)).val < 2 ^ k` into `r25` (using
`r26 = pow2`, `r27 = b`). Preserves `r0..r24` and `cat`. -/
private def readCellBlock (base ret : ℕ) (ℓE gE slotE : Expr) : List CatInstr :=
  [ .assign 25 (const 0) (base + 1),
    .assign 26 (const 1) (base + 2),
    .assign 27 (const 0) (base + 3),
    .lt (reg 27) (reg 11) (base + 4) ret,
    .catRead (bankAddrExpr ℓE gE slotE (reg 27)) (base + 5) (base + 6) (base + 6),
    .assign 25 (add (reg 25) (reg 26)) (base + 6),
    .assign 26 (mul (const 2) (reg 26)) (base + 7),
    .assign 27 (add (reg 27) (const 1)) (base + 3) ]

/-- 12-instruction cell add/sub block: adds `signedOne (r20 ≠ 0) * cell(sL, sG, sSlot)` into
disjoint target `cell(dL, dG, dSlot)`, using `r28, r29`. Preserves `r0..r27`. -/
private def addCellBlock (base ret : ℕ) (sL sG sSlot dL dG dSlot : Expr) : List CatInstr :=
  [ .assign 28 (const 0) (base + 1),
    .lt (reg 28) (reg 11) (base + 2) ret,
    .catRead (bankAddrExpr sL sG sSlot (reg 28)) (base + 3) (base + 4) (base + 4),
    .assign 29 (reg 28) (base + 5),
    .assign 28 (add (reg 28) (const 1)) (base + 1) ] ++
  symRippleBlock (base + 5) (base + 4) dL dG dSlot

/-- 10-instruction unary header parser for `d (r0), s (r1), m (r2), n (r3), out (r4)`. -/
private def hdrBlock (base lRej : ℕ) : List CatInstr :=
  [ .inRead (reg 0) (base + 1) (base + 2) lRej,
    .assign 0 (add (reg 0) (const 1)) base,
    .inRead (add (add (reg 0) (const 1)) (reg 1)) (base + 3) (base + 4) lRej,
    .assign 1 (add (reg 1) (const 1)) (base + 2),
    .inRead (add (add (add (reg 0) (reg 1)) (const 2)) (reg 2)) (base + 5) (base + 6) lRej,
    .assign 2 (add (reg 2) (const 1)) (base + 4),
    .inRead (add (add (add (add (reg 0) (reg 1)) (reg 2)) (const 3)) (reg 3))
      (base + 7) (base + 8) lRej,
    .assign 3 (add (reg 3) (const 1)) (base + 6),
    .inRead (add (add (add (add (add (reg 0) (reg 1)) (reg 2)) (reg 3)) (const 4)) (reg 4))
      (base + 9) (base + 10) lRej,
    .assign 4 (add (reg 4) (const 1)) (base + 8) ]

/-- 15-instruction setup block: checks `out < s`, computes section offsets `r5..r10`, verifies
`w.length = totalLen`, computes `Nat.log2 totalLen`, and checks `d ≤ c * (Nat.log2 w.length + 1)`.
-/
private def setupBlock (c base lRej : ℕ) : List CatInstr :=
  [ .lt (reg 4) (reg 1) (base + 1) lRej,
    .assign 5 (add (add (add (add (add (reg 0) (reg 1)) (reg 2)) (reg 3)) (reg 4)) (const 5))
      (base + 2),
    .assign 6 (add (reg 5) (mul (reg 1) (reg 0))) (base + 3),
    .assign 7 (add (reg 6) (mul (reg 1) (add (reg 3) (const 2)))) (base + 4),
    .assign 8 (add (reg 7) (mul (mul (reg 1) (reg 2)) (reg 1))) (base + 5),
    .assign 9 (add (reg 8) (mul (reg 1) (add (reg 2) (const 1)))) (base + 6),
    .assign 10 (add (reg 9) (reg 3)) (base + 7),
    .inRead (sub (reg 10) (const 1)) (base + 8) (base + 8) lRej,
    .inRead (reg 10) lRej lRej (base + 9),
    .assign 22 (const 0) (base + 10),
    .assign 23 (const 2) (base + 11),
    .lt (reg 10) (reg 23) (base + 14) (base + 12),
    .assign 22 (add (reg 22) (const 1)) (base + 13),
    .assign 23 (mul (const 2) (reg 23)) (base + 11),
    .lt (mul (const c) (add (reg 22) (const 1))) (reg 0) lRej (base + 15) ]

/-- 8-instruction validator for thermometer monotonicity of `depthBits`. -/
private def valDepthBlock (base lRej : ℕ) : List CatInstr :=
  [ .assign 22 (const 0) (base + 1),
    .lt (reg 22) (reg 1) (base + 2) (base + 8),
    .assign 23 (const 0) (base + 3),
    .lt (add (reg 23) (const 1)) (reg 0) (base + 4) (base + 7),
    .inRead (add (add (reg 5) (mul (reg 22) (reg 0))) (add (reg 23) (const 1)))
      (base + 5) (base + 6) lRej,
    .inRead (add (add (reg 5) (mul (reg 22) (reg 0))) (reg 23)) (base + 6) lRej lRej,
    .assign 23 (add (reg 23) (const 1)) (base + 3),
    .assign 22 (add (reg 22) (const 1)) (base + 1) ]

/-- 14-instruction validator for `leafBits` (one-hot on depth-0 leaves, all zero on internal). -/
private def valLeafBlock (base lRej : ℕ) : List CatInstr :=
  [ .assign 22 (const 0) (base + 1),
    .lt (reg 22) (reg 1) (base + 2) (base + 14),
    .assign 23 (const 0) (base + 3),
    .assign 24 (const 0) (base + 4),
    .lt (reg 24) (add (reg 3) (const 2)) (base + 5) (base + 8),
    .inRead (add (add (reg 6) (mul (reg 22) (add (reg 3) (const 2)))) (reg 24))
      (base + 6) (base + 7) lRej,
    .assign 23 (add (reg 23) (const 1)) (base + 7),
    .assign 24 (add (reg 24) (const 1)) (base + 4),
    .lt (const 0) (reg 0) (base + 9) (base + 10),
    .inRead (add (reg 5) (mul (reg 22) (reg 0))) (base + 12) (base + 10) lRej,
    .lt (const 0) (reg 23) (base + 11) lRej,
    .lt (reg 23) (const 2) (base + 13) lRej,
    .lt (const 0) (reg 23) lRej (base + 13),
    .assign 22 (add (reg 22) (const 1)) (base + 1) ]

/-- 39-instruction validator for `childBits` and `acceptBits` (strict DAG depths, contiguous
slot-indexed children, and accepting weights bounded by gate fan-in). -/
private def valCABlock (base lRej : ℕ) : List CatInstr :=
  [ .assign 22 (const 0) (base + 1),
    .lt (reg 22) (reg 1) (base + 2) (base + 39),
    .lt (const 0) (reg 0) (base + 3) (base + 4),
    .inRead (add (reg 5) (mul (reg 22) (reg 0))) (base + 12) (base + 4) lRej,
    -- 4..11: depth-0 gate checks
    .assign 23 (const 0) (base + 5),
    .lt (reg 23) (mul (reg 2) (reg 1)) (base + 6) (base + 8),
    .inRead (add (add (reg 7) (mul (mul (reg 22) (reg 2)) (reg 1))) (reg 23))
      lRej (base + 7) lRej,
    .assign 23 (add (reg 23) (const 1)) (base + 5),
    .assign 23 (const 0) (base + 9),
    .lt (reg 23) (add (reg 2) (const 1)) (base + 10) (base + 38),
    .inRead (add (add (reg 8) (mul (reg 22) (add (reg 2) (const 1)))) (reg 23))
      lRej (base + 11) lRej,
    .assign 23 (add (reg 23) (const 1)) (base + 9),
    -- 12..37: internal gate checks
    .assign 23 (const 0) (base + 13),
    .assign 24 (const 0) (base + 14),
    .assign 25 (const 0) (base + 15),
    .lt (reg 25) (reg 2) (base + 16) (base + 34),
    .assign 26 (const 0) (base + 17),
    .assign 27 (const 0) (base + 18),
    .lt (reg 27) (reg 1) (base + 19) (base + 30),
    .inRead (add (add (reg 7) (mul (add (mul (reg 22) (reg 2)) (reg 25)) (reg 1))) (reg 27))
      (base + 20) (base + 29) lRej,
    .lt (const 0) (reg 23) lRej (base + 21),
    .lt (const 0) (reg 26) lRej (base + 22),
    .assign 26 (const 1) (base + 23),
    .assign 28 (const 0) (base + 24),
    .lt (reg 28) (reg 0) (base + 25) (base + 29),
    .inRead (add (add (reg 5) (mul (reg 27) (reg 0))) (reg 28)) (base + 26) (base + 28) lRej,
    .lt (add (reg 28) (const 1)) (reg 0) (base + 27) lRej,
    .inRead (add (add (reg 5) (mul (reg 22) (reg 0))) (add (reg 28) (const 1)))
      (base + 28) lRej lRej,
    .assign 28 (add (reg 28) (const 1)) (base + 24),
    .assign 27 (add (reg 27) (const 1)) (base + 18),
    .lt (const 0) (reg 26) (base + 32) (base + 31),
    .assign 23 (const 1) (base + 33),
    .assign 24 (add (reg 24) (const 1)) (base + 33),
    .assign 25 (add (reg 25) (const 1)) (base + 15),
    .assign 25 (add (reg 24) (const 1)) (base + 35),
    .lt (reg 25) (add (reg 2) (const 1)) (base + 36) (base + 38),
    .inRead (add (add (reg 8) (mul (reg 22) (add (reg 2) (const 1)))) (reg 25))
      lRej (base + 37) lRej,
    .assign 25 (add (reg 25) (const 1)) (base + 35),
    .assign 22 (add (reg 22) (const 1)) (base + 1) ]

/-- 5-instruction bit-width setup computing `r11 = minBitWidth m`, `r12 = 2 ^ k`. -/
private def kSetupBlock (base : ℕ) : List CatInstr :=
  [ .assign 11 (const 1) (base + 1),
    .assign 12 (const 2) (base + 2),
    .lt (reg 2) (reg 12) (base + 5) (base + 3),
    .assign 11 (add (reg 11) (const 1)) (base + 4),
    .assign 12 (mul (const 2) (reg 12)) (base + 2) ]

/-- 29-instruction top-level driver: saves `ρ`, runs `symLayerIterStep` forward (`+`), reads
`ans := (ρ' ≠ ρ)`, runs `symLayerIterStep` backward (`-`) to restore `cat`, and halts. -/
private def driverBlock (base lDispatch lAcc lRej : ℕ) : List CatInstr :=
  readCellBlock base (base + 8) (reg 0) (reg 4) (const 0) ++
  [ .assign 13 (reg 25) (base + 9),
    .assign 14 (const 0) (base + 10),
    .assign 15 (const 0) (base + 11),
    .assign 16 (const 10) (base + 12),
    .assign 17 (const 0) lDispatch,
    .lt (const 0) (reg 15) (base + 28) (base + 14) ] ++
  readCellBlock (base + 14) (base + 22) (reg 0) (reg 4) (const 0) ++
  [ .lt (reg 25) (reg 13) (base + 24) (base + 23),
    .lt (reg 13) (reg 25) (base + 24) (base + 25),
    .assign 14 (const 1) (base + 25),
    .assign 15 (const 1) (base + 26),
    .assign 16 (const 1) (base + 27),
    .assign 17 (const 0) lDispatch,
    .lt (const 0) (reg 14) lAcc lRej ]

/-- 23-instruction `symLayerIterStep` base-19 stack dispatcher. -/
private def dispatchBlock (base lDriverRet lApply lAddCh : ℕ) : List CatInstr :=
  [ .lt (const 0) (reg 16) (base + 1) lDriverRet,
    .assign 18 (sub (mod (reg 16) (const 19)) (const 1)) (base + 2),
    .assign 16 (div (reg 16) (const 19)) (base + 3),
    .assign 19 (sub (reg 0) (reg 17)) (base + 4),
    .lt (const 0) (reg 19) (base + 7) (base + 5),
    .assign 20 (div (reg 18) (const 9)) (base + 6),
    .assign 21 (const 0) lApply,
    .lt (mod (reg 18) (const 9)) (const 8) (base + 10) (base + 8),
    .assign 20 (const 1) (base + 9),
    .assign 21 (const 4) lAddCh,
    .lt (const 0) (mod (mod (reg 18) (const 9)) (const 2)) (base + 16) (base + 11),
    .lt (const 0) (mod (reg 18) (const 9)) (base + 14) (base + 12),
    .assign 20 (div (reg 18) (const 9)) (base + 13),
    .assign 21 (const 1) lApply,
    .assign 20 (const 1) (base + 15),
    .assign 21 (div (mod (reg 18) (const 9)) (const 2)) lAddCh,
    .assign 16 (add (mul (reg 16) (const 19)) (add (reg 18) (const 2))) (base + 17),
    .lt (const 0) (mod (div (mod (reg 18) (const 9)) (const 2)) (const 2))
      (base + 19) (base + 18),
    .assign 16 (add (mul (reg 16) (const 19)) (const 10)) (base + 20),
    .assign 16 (add (mul (reg 16) (const 19)) (const 1)) (base + 20),
    .assign 17 (add (reg 17) (const 1)) base,
    .assign 16 (add (mul (reg 16) (const 19)) (add (reg 18) (const 2))) base,
    .assign 17 (sub (reg 17) (const 1)) base ]

/-- 22-instruction `applyLeaves` block. -/
private def applyLeavesBlock (base lPopRest lBump : ℕ) : List CatInstr :=
  [ .assign 22 (const 0) (base + 1),
    .lt (reg 22) (reg 1) (base + 2) (base + 20),
    .lt (const 0) (reg 0) (base + 3) (base + 4),
    .inRead (add (reg 5) (mul (reg 22) (reg 0))) (base + 19) (base + 4) (base + 19),
    .inRead (add (add (reg 6) (mul (reg 22) (add (reg 3) (const 2)))) (const 1))
      (base + 5) (base + 7) (base + 7),
    .assign 23 (reg 3) (base + 6),
    .assign 29 (const 0) (base + 12),
    .assign 23 (const 0) (base + 8),
    .lt (reg 23) (reg 3) (base + 9) (base + 19),
    .inRead (add (add (reg 6) (mul (reg 22) (add (reg 3) (const 2)))) (add (reg 23) (const 2)))
      (base + 10) (base + 11) (base + 11),
    .inRead (add (reg 9) (reg 23)) (base + 6) (base + 11) (base + 11),
    .assign 23 (add (reg 23) (const 1)) (base + 8) ] ++
  symRippleBlock (base + 12) (base + 11) (reg 19) (reg 22) (const 0) ++
  [ .assign 22 (add (reg 22) (const 1)) (base + 1),
    .lt (const 0) (reg 21) (base + 21) lPopRest,
    .assign 20 (const 1) lBump ]

/-- 22-instruction `bumpTbl` block. -/
private def bumpTblBlock (base lAfterMid : ℕ) : List CatInstr :=
  [ .assign 22 (const 0) (base + 1),
    .lt (reg 22) (reg 1) (base + 2) lAfterMid,
    .inRead (add (reg 5) (mul (reg 22) (reg 0))) (base + 3) (base + 21) (base + 21),
    .lt (reg 19) (reg 0) (base + 4) (base + 5),
    .inRead (add (add (reg 5) (mul (reg 22) (reg 0))) (reg 19))
      (base + 21) (base + 5) (base + 21) ] ++
  readCellBlock (base + 5) (base + 13) (reg 19) (reg 22) (const 1) ++
  [ .assign 29 (const 0) (base + 14) ] ++
  symRippleBlock (base + 14) (base + 21) (reg 19) (reg 22) (add (const 2) (reg 25)) ++
  [ .assign 22 (add (reg 22) (const 1)) (base + 1) ]

/-- 32-instruction `addChildSums` block plus 5-way caller return dispatch. -/
private def addChildSumsBlock (base lPushNext lPopRest lBump lAccum : ℕ) : List CatInstr :=
  [ .assign 22 (const 0) (base + 1),
    .lt (reg 22) (reg 1) (base + 2) (base + 25),
    .inRead (add (reg 5) (mul (reg 22) (reg 0))) (base + 3) (base + 24) (base + 24),
    .lt (reg 19) (reg 0) (base + 4) (base + 5),
    .inRead (add (add (reg 5) (mul (reg 22) (reg 0))) (reg 19)) (base + 24) (base + 5) (base + 24),
    .assign 23 (const 0) (base + 6),
    .lt (reg 23) (reg 2) (base + 7) (base + 24),
    .assign 24 (const 0) (base + 8),
    .lt (reg 24) (reg 1) (base + 9) (base + 23),
    .inRead (add (add (reg 7) (mul (add (mul (reg 22) (reg 2)) (reg 23)) (reg 1))) (reg 24))
      (base + 10) (base + 22) (base + 22) ] ++
  addCellBlock (base + 10) (base + 22) (sub (reg 19) (const 1)) (reg 24) (const 0)
    (reg 19) (reg 22) (const 1) ++
  [ .assign 24 (add (reg 24) (const 1)) (base + 8),
    .assign 23 (add (reg 23) (const 1)) (base + 6),
    .assign 22 (add (reg 22) (const 1)) (base + 1),
    .lt (const 0) (reg 21) (base + 26) lPushNext,
    .lt (reg 21) (const 2) (base + 29) (base + 27),
    .lt (reg 21) (const 3) (base + 30) (base + 28),
    .lt (reg 21) (const 4) (base + 31) lPopRest,
    .assign 20 (div (reg 18) (const 9)) lAccum,
    .assign 20 (const 0) lBump,
    .assign 20 (sub (const 1) (div (reg 18) (const 9))) lAccum ]

/-- 33-instruction `accumLookup` block plus 2-instruction shared `lAfterMid` trailer. -/
private def accumLookupBlock (base lAddCh : ℕ) : List CatInstr :=
  [ .assign 22 (const 0) (base + 1),
    .lt (reg 22) (reg 1) (base + 2) (base + 31),
    .inRead (add (reg 5) (mul (reg 22) (reg 0))) (base + 3) (base + 30) (base + 30),
    .lt (reg 19) (reg 0) (base + 4) (base + 5),
    .inRead (add (add (reg 5) (mul (reg 22) (reg 0))) (reg 19))
      (base + 30) (base + 5) (base + 30) ] ++
  readCellBlock (base + 5) (base + 13) (reg 19) (reg 22) (const 1) ++
  [ .assign 26 (const 0) (base + 14),
    .lt (reg 26) (add (reg 2) (const 1)) (base + 15) (base + 30),
    .inRead (add (add (reg 8) (mul (reg 22) (add (reg 2) (const 1)))) (reg 26))
      (base + 16) (base + 29) (base + 29),
    .assign 27 (add (const 2) (mod (sub (add (reg 25) (reg 12)) (reg 26)) (reg 12)))
      (base + 17) ] ++
  addCellBlock (base + 17) (base + 29) (reg 19) (reg 22) (reg 27) (reg 19) (reg 22) (const 0) ++
  [ .assign 26 (add (reg 26) (const 1)) (base + 14),
    .assign 22 (add (reg 22) (const 1)) (base + 1),
    .assign 20 (const 0) (base + 32),
    .assign 21 (const 0) lAddCh ]

private abbrev L_hdr : ℕ := 0
private abbrev L_setup : ℕ := 10
private abbrev L_valDepth : ℕ := 25
private abbrev L_valLeaf : ℕ := 33
private abbrev L_valCA : ℕ := 47
private abbrev L_kSetup : ℕ := 86
private abbrev L_driver : ℕ := 91
private abbrev L_driverRet : ℕ := 104
private abbrev L_dispatch : ℕ := 120
private abbrev L_pushNext : ℕ := 141
private abbrev L_popRest : ℕ := 142
private abbrev L_apply : ℕ := 143
private abbrev L_applyExit : ℕ := 163
private abbrev L_bump : ℕ := 165
private abbrev L_addCh : ℕ := 187
private abbrev L_addChExit : ℕ := 212
private abbrev L_accum : ℕ := 219
private abbrev L_afterMid : ℕ := 250
private abbrev L_acc : ℕ := 252
private abbrev L_rej : ℕ := 253
private abbrev L_codeLen : ℕ := 254

/-- Complete 254-instruction, 30-register catalytic counter program deciding
`symCircuitValueLang c`. -/
private def symCvpProgram (c : ℕ) : CatalyticCounterProgram where
  registers := 30
  code := List.flatten
    [ hdrBlock L_hdr L_rej,
      setupBlock c L_setup L_rej,
      valDepthBlock L_valDepth L_rej,
      valLeafBlock L_valLeaf L_rej,
      valCABlock L_valCA L_rej,
      kSetupBlock L_kSetup,
      driverBlock L_driver L_dispatch L_acc L_rej,
      dispatchBlock L_dispatch L_driverRet L_apply L_addCh,
      applyLeavesBlock L_apply L_popRest L_bump,
      bumpTblBlock L_bump L_afterMid,
      addChildSumsBlock L_addCh L_pushNext L_popRest L_bump L_accum,
      accumLookupBlock L_accum L_addCh,
      [ .halt true, .halt false ] ]

private theorem symCvpProgram_code_length (c : ℕ) : (symCvpProgram c).code.length = L_codeLen := by
  dsimp only [symCvpProgram]
  rw [List.length_flatten]
  simp [hdrBlock, setupBlock, valDepthBlock, valLeafBlock, valCABlock, kSetupBlock,
    driverBlock, dispatchBlock, applyLeavesBlock, bumpTblBlock, addChildSumsBlock,
    accumLookupBlock, readCellBlock, addCellBlock, symRippleBlock]

/-- Catalytic tape length polynomial `(N + 1) * N * (2 * N + 4) * (N + 1)`. -/
private noncomputable def symCatPoly : Polynomial ℕ :=
  (Polynomial.X + 1) * Polynomial.X * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) *
    (Polynomial.X + 1)

private theorem symCatPoly_eval (N : ℕ) :
    symCatPoly.eval N = (N + 1) * N * (2 * N + 4) * (N + 1) := by
  simp [symCatPoly]

/-! ### Section 4: Block placement, register-step helpers, and catalytic bank operations -/

private theorem codeAt_sym_hdr (c : ℕ) :
    (symCvpProgram c).CodeAt L_hdr (hdrBlock L_hdr L_rej) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

private theorem codeAt_sym_setup (c : ℕ) :
    (symCvpProgram c).CodeAt L_setup (setupBlock c L_setup L_rej) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

private theorem codeAt_sym_valDepth (c : ℕ) :
    (symCvpProgram c).CodeAt L_valDepth (valDepthBlock L_valDepth L_rej) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

private theorem codeAt_sym_valLeaf (c : ℕ) :
    (symCvpProgram c).CodeAt L_valLeaf (valLeafBlock L_valLeaf L_rej) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

private theorem codeAt_sym_valCA (c : ℕ) :
    (symCvpProgram c).CodeAt L_valCA (valCABlock L_valCA L_rej) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

private theorem codeAt_sym_kSetup (c : ℕ) :
    (symCvpProgram c).CodeAt L_kSetup (kSetupBlock L_kSetup) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

private theorem codeAt_sym_driver (c : ℕ) :
    (symCvpProgram c).CodeAt L_driver (driverBlock L_driver L_dispatch L_acc L_rej) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

private theorem codeAt_sym_dispatch (c : ℕ) :
    (symCvpProgram c).CodeAt L_dispatch (dispatchBlock L_dispatch L_driverRet L_apply L_addCh) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

private theorem codeAt_sym_apply (c : ℕ) :
    (symCvpProgram c).CodeAt L_apply (applyLeavesBlock L_apply L_popRest L_bump) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

private theorem codeAt_sym_bump (c : ℕ) :
    (symCvpProgram c).CodeAt L_bump (bumpTblBlock L_bump L_afterMid) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

private theorem codeAt_sym_addCh (c : ℕ) :
    (symCvpProgram c).CodeAt L_addCh
      (addChildSumsBlock L_addCh L_pushNext L_popRest L_bump L_accum) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

private theorem codeAt_sym_accum (c : ℕ) :
    (symCvpProgram c).CodeAt L_accum (accumLookupBlock L_accum L_addCh) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

private theorem sym_instr_acc (c : ℕ) : (symCvpProgram c).instr L_acc = .halt true := rfl

private theorem sym_instr_rej (c : ℕ) : (symCvpProgram c).instr L_rej = .halt false := rfl

private theorem symCvp_assign_pair {P : CatalyticCounterProgram} {w : List Bool}
    {B l₁ l₂ l₃ r₁ r₂ v₁ v₂ : ℕ} {e₁ e₂ : Expr} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 30)
    (hi₁ : P.instr l₁ = .assign r₁ e₁ l₂) (hi₂ : P.instr l₂ = .assign r₂ e₂ l₃)
    (he₁ : e₁.eval regs = v₁) (hv₁ : v₁ ≤ B)
    (he₂ : e₂.eval (regs.set r₁ v₁) = v₂) (hv₂ : v₂ ≤ B)
    (hreg : P.registers = 30 := by rfl) :
    let rg' := (regs.set r₁ v₁).set r₂ v₂
    P.Reaches w (P.Running B) ⟨l₁, regs, cat⟩ ⟨l₃, rg', cat⟩ ∧
    (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
    (∀ i, i ≠ r₁ → i ≠ r₂ → rg'.getD i 0 = regs.getD i 0) ∧
    (r₁ ≠ r₂ → r₁ < 30 → rg'.getD r₁ 0 = v₁) ∧
    (r₂ < 30 → rg'.getD r₂ 0 = v₂) := by
  obtain ⟨hs1, hB1, hlen1, hne1, hself1⟩ := Reaches.assign_bound hB (hreg.symm ▸ hlen) hi₁ he₁ hv₁
  obtain ⟨hs2, hB2, hlen2, hne2, hself2⟩ := Reaches.assign_bound hB1 hlen1 hi₂ he₂ hv₂
  exact ⟨hs1.trans hs2, hB2, hreg ▸ hlen2, fun i h1 h2 => (hne2 i h2).trans (hne1 i h1),
    fun h12 hr1 => (hne2 r₁ h12).trans (hself1 (by omega)), fun hr2 => hself2 (by omega)⟩

private theorem rej_halt_cfg (c : ℕ) {w : List Bool} {B : ℕ} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 30) :
    ∃ cEnd, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨L_rej, regs, cat⟩ cEnd ∧
      (∀ x ∈ cEnd.regs, x ≤ B) ∧ cEnd.regs.length = 30 ∧ cEnd.label ≤ L_codeLen ∧
      cEnd.cat = cat ∧ (symCvpProgram c).instr cEnd.label = .halt false :=
  ⟨⟨L_rej, regs, cat⟩, .refl _, hB, hlen, Nat.le_succ _, rfl, sym_instr_rej c⟩

private theorem length_filter_range_le_one_iff {n : ℕ} {p : ℕ → Bool} :
    ((List.range n).filter p).length ≤ 1 ↔
      ∀ a < n, ∀ b < n, p a = true → p b = true → a = b := by
  constructor
  · intro hle a ha b hb hpa hpb
    have hmemA : a ∈ (List.range n).filter p :=
      List.mem_filter.mpr ⟨List.mem_range.mpr ha, hpa⟩
    have hmemB : b ∈ (List.range n).filter p :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hb, hpb⟩
    cases hfl : (List.range n).filter p with
    | nil => rw [hfl] at hmemA; cases hmemA
    | cons x rest =>
      cases rest with
      | nil =>
        rw [hfl, List.mem_singleton] at hmemA hmemB
        exact hmemA.trans hmemB.symm
      | cons y rest' =>
        rw [hfl] at hle; simp at hle
  · intro huniq
    cases hfl : (List.range n).filter p with
    | nil => simp
    | cons a rest =>
      cases rest with
      | nil => simp
      | cons b rest' =>
        have ha := List.mem_filter.mp (show a ∈ (List.range n).filter p by rw [hfl]; simp)
        have hb := List.mem_filter.mp (show b ∈ (List.range n).filter p by rw [hfl]; simp)
        have hab : a = b := huniq a (List.mem_range.mp ha.1) b (List.mem_range.mp hb.1) ha.2 hb.2
        have hnd : (a :: b :: rest').Nodup := hfl ▸ List.nodup_range.filter _
        subst hab; simp at hnd

/-! #### Bank-cell bit access, `symRippleBlock`, `readCellBlock`, and `addCellBlock` -/

/-- Slice of `k` bits at `(ℓ, g, slot)` on catalytic tape `cat`. -/
private def cellBits (s k : ℕ) (cat : List Bool) (ℓ g slot : ℕ) : Fin k → Bool :=
  fun b => cat.getD (bankBitAddr s k ℓ g slot b.val) false

private theorem decodeBanks_out_eq (d s k : ℕ) (cat : List Bool) (ℓ : Fin (d + 1)) (g : Fin s) :
    (decodeBanks d s k cat).out ℓ g = ofBits (cellBits s k cat ℓ.val g.val 0) := rfl

private theorem decodeBanks_tbl_eq (d s k : ℕ) (cat : List Bool) (ℓ : Fin (d + 1)) (g : Fin s)
    (y : ZMod (2 ^ k)) :
    (decodeBanks d s k cat).tbl ℓ g y = ofBits (cellBits s k cat ℓ.val g.val (2 + y.val)) := rfl

/-- Updating only the `k` bits of cell `(ℓ, g, slot)` by `+ δ` over `ZMod (2 ^ k)` updates the
matching entry of `decodeBanks`, leaves all other entries unchanged, and preserves all tail bits
`idx ≥ flatBitCount d s k`. -/
private theorem decodeBanks_update_cell {d s k ℓ g slot : ℕ} {ct ct' : List Bool}
    {δ : ZMod (2 ^ k)} (hℓ : ℓ < d + 1) (hg : g < s) (hslot : slot < 2 ^ k + 2)
    (hof : ofBits (cellBits s k ct' ℓ g slot) = ofBits (cellBits s k ct ℓ g slot) + δ)
    (hoth : ∀ idx, (∀ b < k, idx ≠ bankBitAddr s k ℓ g slot b) →
      ct'.getD idx false = ct.getD idx false) :
    (∀ (ℓ' : Fin (d + 1)) (g' : Fin s),
      (decodeBanks d s k ct').out ℓ' g' =
        (decodeBanks d s k ct).out ℓ' g' + if ℓ'.val = ℓ ∧ g'.val = g ∧ slot = 0 then δ else 0) ∧
    (∀ (ℓ' : Fin (d + 1)) (g' : Fin s),
      (decodeBanks d s k ct').sum ℓ' g' =
        (decodeBanks d s k ct).sum ℓ' g' + if ℓ'.val = ℓ ∧ g'.val = g ∧ slot = 1 then δ else 0) ∧
    (∀ (ℓ' : Fin (d + 1)) (g' : Fin s) (y : ZMod (2 ^ k)),
      (decodeBanks d s k ct').tbl ℓ' g' y =
        (decodeBanks d s k ct).tbl ℓ' g' y +
          if ℓ'.val = ℓ ∧ g'.val = g ∧ slot = 2 + y.val then δ else 0) ∧
    (∀ idx, flatBitCount d s k ≤ idx → ct'.getD idx false = ct.getD idx false) := by
  have hcell : ∀ (ℓ' : Fin (d + 1)) (g' : Fin s) (slot' : ℕ), slot' < 2 ^ k + 2 →
      ofBits (cellBits s k ct' ℓ'.val g'.val slot') =
        ofBits (cellBits s k ct ℓ'.val g'.val slot') +
          if ℓ'.val = ℓ ∧ g'.val = g ∧ slot = slot' then δ else 0 := by
    intro ℓ' g' slot' hslot'
    by_cases h : ℓ'.val = ℓ ∧ g'.val = g ∧ slot = slot'
    · rcases h with ⟨h1, h2, h3⟩
      simp only [h1, h2, ← h3, and_self, ↓reduceIte, hof]
    · simp only [h, ↓reduceIte, add_zero]
      congr 1
      funext b
      exact hoth _ fun b' hb' heq => by
        obtain ⟨h1, h2, h3, _⟩ := bankBitAddr_inj g'.isLt hslot' b.isLt hg hslot hb' heq
        exact h ⟨h1, h2, h3.symm⟩
  refine ⟨fun ℓ' g' => hcell ℓ' g' 0 (Nat.zero_lt_succ _),
    fun ℓ' g' => hcell ℓ' g' 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)),
    fun ℓ' g' y => by
      have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
      have hy : y.val < 2 ^ k := ZMod.val_lt y
      exact hcell ℓ' g' (2 + y.val) (by omega),
    fun idx hidx => hoth idx fun b hb heq =>
      absurd (heq ▸ bankBitAddr_lt (d := d) hℓ hg hslot hb) (not_lt_of_ge hidx)⟩

/-- Exact bit-for-bit restoration from bank equality + tail agreement via `ofBits_injective`. -/
private theorem cat_eq_of_decodeBanks_eq {d s k : ℕ} {cat₁ cat₂ : List Bool}
    (hlen : cat₁.length = cat₂.length) (_hfit : flatBitCount d s k ≤ cat₁.length)
    (hdec : decodeBanks d s k cat₁ = decodeBanks d s k cat₂)
    (htail : ∀ idx, flatBitCount d s k ≤ idx → cat₁.getD idx false = cat₂.getD idx false) :
    cat₁ = cat₂ := by
  refine List.ext_getElem hlen fun idx h1 h2 => ?_
  have hgetD : cat₁.getD idx false = cat₂.getD idx false := by
    by_cases hlt : idx < flatBitCount d s k
    · have hk : 0 < k := by
        by_contra h0; have hk0 : k = 0 := by omega
        simp [flatBitCount, hk0] at hlt
      have hs : 0 < s := by
        by_contra h0; have hs0 : s = 0 := by omega
        simp [flatBitCount, bankCellCount, hs0] at hlt
      let b := idx % k
      let q1 := idx / k
      let slot := q1 % (2 ^ k + 2)
      let q2 := q1 / (2 ^ k + 2)
      let g := q2 % s
      let ℓ := q2 / s
      have hb : b < k := Nat.mod_lt _ hk
      have hq1 : q1 < (d + 1) * s * (2 ^ k + 2) :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (Nat.mul_comm _ _))
      have hslot : slot < 2 ^ k + 2 := Nat.mod_lt _ (Nat.zero_lt_succ _)
      have hq2 : q2 < (d + 1) * s :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq1 (Nat.mul_comm _ _))
      have hg : g < s := Nat.mod_lt _ hs
      have hℓ : ℓ < d + 1 :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq2 (Nat.mul_comm _ _))
      have hidx : bankBitAddr s k ℓ g slot b = idx := by
        unfold bankBitAddr
        have hdm1 : k * q1 + b = idx := Nat.div_add_mod idx k
        have hdm2 : (2 ^ k + 2) * q2 + slot = q1 := Nat.div_add_mod q1 (2 ^ k + 2)
        have hdm3 : s * ℓ + g = q2 := Nat.div_add_mod q2 s
        rw [Nat.mul_comm ℓ s, hdm3, Nat.mul_comm q2 (2 ^ k + 2), hdm2, Nat.mul_comm q1 k, hdm1]
      have hcell : cellBits s k cat₁ ℓ g slot = cellBits s k cat₂ ℓ g slot := by
        refine ofBits_injective ?_
        by_cases hs0 : slot = 0
        · rw [hs0]; exact congrFun (congrFun (congrArg LayerBankState.out hdec) ⟨ℓ, hℓ⟩) ⟨g, hg⟩
        · by_cases hs1 : slot = 1
          · rw [hs1]; exact congrFun (congrFun (congrArg LayerBankState.sum hdec) ⟨ℓ, hℓ⟩) ⟨g, hg⟩
          · have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
            let y : ZMod (2 ^ k) := ((slot - 2 : ℕ) : ZMod (2 ^ k))
            have hy : y.val = slot - 2 := ZMod.val_natCast_of_lt (by omega)
            have ht := congrFun (congrFun (congrFun (congrArg LayerBankState.tbl hdec) ⟨ℓ, hℓ⟩)
              ⟨g, hg⟩) y
            simpa only [decodeBanks_tbl_eq, hy, show 2 + (slot - 2) = slot by omega] using ht
      have := congrFun hcell ⟨b, hb⟩
      simpa only [cellBits, hidx] using this
    · exact htail idx (by omega)
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some] using hgetD

private theorem cellBits_flip_self {s k : ℕ} {cat : List Bool} {ℓ g slot p : ℕ}
    (hp : p < k) (hidx : bankBitAddr s k ℓ g slot p < cat.length) :
    cellBits s k (flipBitList cat (bankBitAddr s k ℓ g slot p)) ℓ g slot =
      Function.update (cellBits s k cat ℓ g slot) ⟨p, hp⟩
        (!(cellBits s k cat ℓ g slot ⟨p, hp⟩)) := by
  funext b
  simp only [cellBits, flipBitList, List.getElem?_eq_getElem hidx]
  by_cases hb : b.val = p
  · have hbe : b = ⟨p, hp⟩ := Fin.ext hb
    subst hbe
    rw [Function.update_self, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_set_self hidx, List.getElem?_eq_getElem hidx]
    rfl
  · have hne : bankBitAddr s k ℓ g slot b.val ≠ bankBitAddr s k ℓ g slot p := by
      unfold bankBitAddr; intro heq; exact hb (Nat.add_left_cancel heq)
    have hbe : b ≠ ⟨p, hp⟩ := fun h => hb (congrArg Fin.val h)
    simp only [Function.update_of_ne hbe, cellBits, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne hne.symm]

/-- Specification of `symRippleBlock base ret ℓE gE slotE`: updates cell `(ℓ, g, slot)` via
`rippleAddBit` (`sgn = true`) or `rippleSubBit` (`sgn = false`), leaving every other catalytic bit
and registers `0..28` unchanged. -/
private theorem reaches_symRippleBlock {P : CatalyticCounterProgram} {w : List Bool}
    {B base ret d s k ℓ g slot : ℕ} {ℓE gE slotE : Expr}
    (hcode : P.CodeAt base (symRippleBlock base ret ℓE gE slotE))
    (hregLen : P.registers = 30)
    (hℓ : ℓ < d + 1) (hg : g < s) (hslot : slot < 2 ^ k + 2) (hkB : k ≤ B) (sgn : Bool)
    (RegCtx : List ℕ → Prop)
    (hCtxPres : ∀ rg rg', (∀ i < 29, rg'.getD i 0 = rg.getD i 0) → RegCtx rg → RegCtx rg')
    (hEval : ∀ rg, RegCtx rg → ℓE.eval rg = ℓ ∧ gE.eval rg = g ∧ slotE.eval rg = slot) :
    ∀ (rem p : ℕ) (regs : List ℕ) (cat : List Bool),
      p + rem = k → (∀ x ∈ regs, x ≤ B) → regs.length = 30 →
      regs.getD 1 0 = s → regs.getD 11 0 = k → regs.getD 12 0 = 2 ^ k →
      regs.getD 20 0 = (if sgn then 1 else 0) → regs.getD 29 0 = p →
      RegCtx regs → flatBitCount d s k ≤ cat.length →
      ∃ regs' cat',
        P.Reaches w (P.Running B) ⟨base, regs, cat⟩ ⟨ret, regs', cat'⟩ ∧
        (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 30 ∧
        (∀ i < 29, regs'.getD i 0 = regs.getD i 0) ∧
        cat'.length = cat.length ∧
        cellBits s k cat' ℓ g slot =
          (if sgn then rippleAddBit k p else rippleSubBit k p) (cellBits s k cat ℓ g slot) ∧
        (∀ idx, (∀ b < k, idx ≠ bankBitAddr s k ℓ g slot b) →
          cat'.getD idx false = cat.getD idx false) := by
  have hi0 : P.instr base = .lt (reg 29) (reg 11) (base + 1) ret :=
    hcode 0 (by simp [symRippleBlock])
  have hi1 : P.instr (base + 1) =
      .catRead (bankAddrExpr ℓE gE slotE (reg 29)) (base + 2) (base + 4) ret :=
    hcode 1 (by simp [symRippleBlock])
  have hi2 : P.instr (base + 2) =
      .catFlip (bankAddrExpr ℓE gE slotE (reg 29)) (base + 3) :=
    hcode 2 (by simp [symRippleBlock])
  have hi3 : P.instr (base + 3) = .lt (const 0) (reg 20) (base + 6) ret :=
    hcode 3 (by simp [symRippleBlock])
  have hi4 : P.instr (base + 4) =
      .catFlip (bankAddrExpr ℓE gE slotE (reg 29)) (base + 5) :=
    hcode 4 (by simp [symRippleBlock])
  have hi5 : P.instr (base + 5) = .lt (const 0) (reg 20) ret (base + 6) :=
    hcode 5 (by simp [symRippleBlock])
  have hi6 : P.instr (base + 6) = .assign 29 (add (reg 29) (const 1)) base :=
    hcode 6 (by simp [symRippleBlock])
  intro rem
  induction rem with
  | zero =>
    intro p regs cat hp hB hlen _ h11 _ _ h29 _ _
    have hpk : p = k := by omega
    subst hpk
    have hs0 := Reaches.lt (w := w) (cat := cat) hB (hregLen ▸ hlen) hi0
    simp only [eval_reg, h29, h11, Nat.lt_irrefl, ↓reduceIte] at hs0
    refine ⟨regs, cat, hs0, hB, hlen, fun _ _ => rfl, rfl, ?_, fun _ _ => rfl⟩
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [rippleSubBit.eq_1]; simp
    · simp only [↓reduceIte]; rw [rippleAddBit.eq_1]; simp
  | succ rem ih =>
    intro p regs cat hp hB hlen h1 h11 h12 h20 h29 hCtx hclen
    have hpk : p < k := by omega
    have haddr_lt : bankBitAddr s k ℓ g slot p < cat.length :=
      (bankBitAddr_lt hℓ hg hslot hpk).trans_le hclen
    obtain ⟨heL, heG, heS⟩ := hEval regs hCtx
    have ha_eval : (bankAddrExpr ℓE gE slotE (reg 29)).eval regs = bankBitAddr s k ℓ g slot p := by
      simp only [bankAddrExpr, bankBitAddr, eval_add, eval_mul, eval_reg, eval_const,
        heL, heG, heS, h1, h11, h12, h29]
    have hs0 := Reaches.lt (w := w) (cat := cat) hB (hregLen ▸ hlen) hi0
    simp only [eval_reg, h29, h11, hpk, ↓reduceIte] at hs0
    let oldBit := cat.getD (bankBitAddr s k ℓ g slot p) false
    have hcat_get : cat[bankBitAddr s k ℓ g slot p]? = some oldBit := by
      simp [oldBit, List.getD_eq_getElem?_getD, haddr_lt]
    let cat1 := flipBitList cat (bankBitAddr s k ℓ g slot p)
    have hcat1_len : cat1.length = cat.length := length_flipBitList _ _
    have hcat1_other : ∀ idx, (∀ b < k, idx ≠ bankBitAddr s k ℓ g slot b) →
        cat1.getD idx false = cat.getD idx false := fun idx hidx => by
      simp only [cat1, flipBitList, List.getElem?_eq_getElem haddr_lt, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (hidx p hpk).symm]
    have hcat1_cell : cellBits s k cat1 ℓ g slot =
        Function.update (cellBits s k cat ℓ g slot) ⟨p, hpk⟩ (!oldBit) :=
      cellBits_flip_self hpk haddr_lt
    have hs1 := Reaches.catRead (w := w) (cat := cat) hB (hregLen ▸ hlen) hi1
    rw [ha_eval, hcat_get] at hs1
    have hstep : P.Reaches w (P.Running B) ⟨base, regs, cat⟩
        ⟨if oldBit = sgn then base + 6 else ret, regs, cat1⟩ := by
      cases hold : oldBit
      · simp only [hold] at hs1
        have hs4 := Reaches.catFlip (w := w) (cat := cat) hB (hregLen ▸ hlen) hi4
        rw [ha_eval] at hs4
        have hs5 := Reaches.lt (w := w) (cat := cat1) hB (hregLen ▸ hlen) hi5
        cases sgn <;>
          simpa only [eval_const, eval_reg, h20, Bool.false_eq_true, ↓reduceIte,
            Nat.lt_irrefl, Nat.zero_lt_one] using ((hs0.trans hs1).trans hs4).trans hs5
      · simp only [hold] at hs1
        have hs2 := Reaches.catFlip (w := w) (cat := cat) hB (hregLen ▸ hlen) hi2
        rw [ha_eval] at hs2
        have hs3 := Reaches.lt (w := w) (cat := cat1) hB (hregLen ▸ hlen) hi3
        cases sgn <;>
          simpa only [eval_const, eval_reg, h20, Bool.false_eq_true, Bool.true_eq_false,
            ↓reduceIte, Nat.lt_irrefl, Nat.zero_lt_one] using ((hs0.trans hs1).trans hs2).trans hs3
    by_cases hcont : oldBit = sgn
    · simp only [hcont, ↓reduceIte] at hstep
      obtain ⟨hs6, hB1, hlen1, hne1, hself1⟩ := Reaches.assign_bound (w := w) (cat := cat1)
        (v := p + 1) hB (hregLen ▸ hlen) hi6
        (by simp only [eval_add, eval_reg, eval_const, h29]) (by omega)
      have hlt29 : ∀ i < 29, (regs.set 29 (p + 1)).getD i 0 = regs.getD i 0 :=
        fun i hi => hne1 i (by omega)
      obtain ⟨regs', cat', hrest, hB', hlen', hreg', hclen', hcell', hoth'⟩ :=
        ih (p + 1) (regs.set 29 (p + 1)) cat1 (by omega) hB1 (hregLen ▸ hlen1)
          ((hlt29 1 (by omega)).trans h1) ((hlt29 11 (by omega)).trans h11)
          ((hlt29 12 (by omega)).trans h12) ((hlt29 20 (by omega)).trans h20)
          (hself1 (by omega)) (hCtxPres regs _ hlt29 hCtx) (by omega)
      refine ⟨regs', cat', (hstep.trans hs6).trans hrest, hB', hlen',
        fun i hi => (hreg' i hi).trans (hlt29 i hi), hclen'.trans hcat1_len, ?_,
        fun idx hidx => (hoth' idx hidx).trans (hcat1_other idx hidx)⟩
      have hob : cellBits s k cat ℓ g slot ⟨p, hpk⟩ = sgn := hcont
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcell' hob hcont ⊢
        rw [hcell', hcat1_cell, hcont]; conv_rhs => rw [rippleSubBit.eq_1]
        simp only [hpk, ↓reduceDIte, hob, Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte] at hcell' hob hcont ⊢
        rw [hcell', hcat1_cell, hcont]; conv_rhs => rw [rippleAddBit.eq_1]
        simp only [hpk, ↓reduceDIte, hob, ↓reduceIte]
    · simp only [hcont, ↓reduceIte] at hstep
      refine ⟨regs, cat1, hstep, hB, hlen, fun _ _ => rfl, hcat1_len, ?_, hcat1_other⟩
      have hob : cellBits s k cat ℓ g slot ⟨p, hpk⟩ = !sgn := by
        cases h : oldBit <;> cases sgn <;> simp_all [oldBit, cellBits]
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hcat1_cell]; conv_rhs => rw [rippleSubBit.eq_1]
        simp [hpk, hob, show oldBit = true from hob]
      · simp only [↓reduceIte]
        rw [hcat1_cell]; conv_rhs => rw [rippleAddBit.eq_1]
        simp [hpk, hob, show oldBit = false from hob]

/-- Specification of `readCellBlock base ret ℓE gE slotE`: reads `(ofBits (cellBits ...)).val`
into `r25`, leaving `r0..r24` and `cat` untouched. -/
private theorem reaches_readCellBlock {P : CatalyticCounterProgram} {w : List Bool}
    {B base ret d s k ℓ g slot : ℕ} {ℓE gE slotE : Expr}
    (hcode : P.CodeAt base (readCellBlock base ret ℓE gE slotE))
    (hregLen : P.registers = 30)
    (hℓ : ℓ < d + 1) (hg : g < s) (hslot : slot < 2 ^ k + 2)
    (hkB : k ≤ B) (h2kB : 2 ^ k ≤ B)
    (RegCtx : List ℕ → Prop)
    (hCtxPres : ∀ rg rg', (∀ i < 25, rg'.getD i 0 = rg.getD i 0) → RegCtx rg → RegCtx rg')
    (hEval : ∀ rg, RegCtx rg → ℓE.eval rg = ℓ ∧ gE.eval rg = g ∧ slotE.eval rg = slot)
    (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 30)
    (h1 : regs.getD 1 0 = s) (h11 : regs.getD 11 0 = k) (h12 : regs.getD 12 0 = 2 ^ k)
    (hCtx : RegCtx regs) (hclen : flatBitCount d s k ≤ cat.length) :
    ∃ regs',
      P.Reaches w (P.Running B) ⟨base, regs, cat⟩ ⟨ret, regs', cat⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 30 ∧
      (∀ i < 25, regs'.getD i 0 = regs.getD i 0) ∧
      regs'.getD 25 0 = (ofBits (cellBits s k cat ℓ g slot)).val := by
  have hi0 : P.instr base = .assign 25 (const 0) (base + 1) := hcode 0 (by simp [readCellBlock])
  have hi1 : P.instr (base + 1) = .assign 26 (const 1) (base + 2) :=
    hcode 1 (by simp [readCellBlock])
  have hi2 : P.instr (base + 2) = .assign 27 (const 0) (base + 3) :=
    hcode 2 (by simp [readCellBlock])
  have hi3 : P.instr (base + 3) = .lt (reg 27) (reg 11) (base + 4) ret :=
    hcode 3 (by simp [readCellBlock])
  have hi4 : P.instr (base + 4) =
      .catRead (bankAddrExpr ℓE gE slotE (reg 27)) (base + 5) (base + 6) (base + 6) :=
    hcode 4 (by simp [readCellBlock])
  have hi5 : P.instr (base + 5) = .assign 25 (add (reg 25) (reg 26)) (base + 6) :=
    hcode 5 (by simp [readCellBlock])
  have hi6 : P.instr (base + 6) = .assign 26 (mul (const 2) (reg 26)) (base + 7) :=
    hcode 6 (by simp [readCellBlock])
  have hi7 : P.instr (base + 7) = .assign 27 (add (reg 27) (const 1)) (base + 3) :=
    hcode 7 (by simp [readCellBlock])
  let bits := cellBits s k cat ℓ g slot
  let pfxSum (b : ℕ) : ℕ :=
    ∑ i ∈ Finset.range b, if h : i < k then (if bits ⟨i, h⟩ then 2 ^ i else 0) else 0
  have hpfx_lt : ∀ b ≤ k, pfxSum b < 2 ^ b := by
    intro b hb
    induction b with
    | zero => simp [pfxSum]
    | succ b ih =>
      have h1' : pfxSum b < 2 ^ b := ih (by omega)
      simp only [pfxSum] at h1' ⊢
      rw [Finset.sum_range_succ, pow_succ]
      split_ifs <;> omega
  have hpfx_k : pfxSum k = (ofBits bits).val := by
    have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
    have hcast : ((pfxSum k : ℕ) : ZMod (2 ^ k)) = ofBits bits := by
      simp only [pfxSum, ofBits, Nat.cast_sum]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [i.isLt, ↓reduceDIte]
      cases bits i <;> simp
    rw [← hcast, ZMod.val_natCast_of_lt (hpfx_lt k le_rfl)]
  obtain ⟨hs01, hB2, hlen2, h2_ne, h2_25, h2_26⟩ := symCvp_assign_pair (w := w) (cat := cat)
    (v₁ := 0) (v₂ := 1) hB hlen hi0 hi1 rfl (Nat.zero_le _) rfl
    (Nat.one_le_two_pow.trans h2kB) (hreg := hregLen)
  let Inv (b : ℕ) (rg : List ℕ) (ct : List Bool) : Prop :=
    (∀ i < 25, rg.getD i 0 = regs.getD i 0) ∧
      rg.getD 25 0 = pfxSum b ∧ rg.getD 26 0 = 2 ^ b ∧ ct = cat
  obtain ⟨rg', ct', hloop, hB', hlen', hlt25', h25', _, hct'⟩ :=
    Reaches.forLoop_init (P := P) (w := w) (B := B) (lInit := base + 2) (lHead := base + 3)
      (lBody := base + 4) (lInc := base + 7) (lExit := ret) (idxReg := 27) (bound := k)
      (boundE := reg 11) hi2 hi3 hi7 (by omega) hkB Inv
      (fun _ _ rg ct ⟨hlt, h25, h26, hct⟩ =>
        ⟨fun i hi => (List.getD_set_ne (by omega)).trans (hlt i hi),
         (List.getD_set_ne (by decide)).trans h25,
         (List.getD_set_ne (by decide)).trans h26, hct⟩)
      (fun _ _ rg _ hI => (hI.1 11 (by omega)).trans h11)
      (fun b hbk rg ct hBg hlg h27 ⟨hlt25, h25, h26, hct⟩ => by
        subst ct
        obtain ⟨heL, heG, heS⟩ := hEval rg (hCtxPres regs rg hlt25 hCtx)
        have haddr_lt : bankBitAddr s k ℓ g slot b < cat.length :=
          (bankBitAddr_lt hℓ hg hslot hbk).trans_le hclen
        have hs4 := Reaches.catRead (w := w) (cat := cat) hBg hlg hi4
        have ha_eval : (bankAddrExpr ℓE gE slotE (reg 27)).eval rg =
            bankBitAddr s k ℓ g slot b := by
          simp only [bankAddrExpr, bankBitAddr, eval_add, eval_mul, eval_reg, eval_const,
            heL, heG, heS, (hlt25 1 (by omega)).trans h1, (hlt25 11 (by omega)).trans h11,
            (hlt25 12 (by omega)).trans h12, h27]
        have hget : cat[bankBitAddr s k ℓ g slot b]? = some (bits ⟨b, hbk⟩) := by
          simp [bits, cellBits, List.getD_eq_getElem?_getD, haddr_lt]
        rw [ha_eval, hget] at hs4
        have hvNext : pfxSum (b + 1) = pfxSum b + if bits ⟨b, hbk⟩ then 2 ^ b else 0 := by
          simp [pfxSum, Finset.sum_range_succ, hbk]
        have h2b1_B : 2 ^ (b + 1) ≤ B :=
          (Nat.pow_le_pow_right (by decide) (by omega)).trans h2kB
        have hvNext_B : pfxSum (b + 1) ≤ B := (hpfx_lt (b + 1) (by omega)).le.trans h2b1_B
        let rg6 := if bits ⟨b, hbk⟩ then rg.set 25 (pfxSum (b + 1)) else rg
        have hto6 : P.Reaches w (P.Running B) ⟨base + 4, rg, cat⟩ ⟨base + 6, rg6, cat⟩ := by
          cases hbb : bits ⟨b, hbk⟩
          · simp only [hbb, rg6, Bool.false_eq_true, ↓reduceIte] at hs4 ⊢; exact hs4
          · simp only [hbb] at hs4
            have hs5 := Reaches.assign (w := w) (cat := cat) hBg hlg hi5
            simp only [eval_add, eval_reg, h25, h26,
              show pfxSum b + 2 ^ b = pfxSum (b + 1) by simp [hvNext, hbb]] at hs5
            simpa only [rg6, hbb, ↓reduceIte] using hs4.trans hs5
        have hB6 : ∀ x ∈ rg6, x ≤ B := by
          dsimp only [rg6]; split_ifs
          · exact List.forall_mem_set_of_forall_mem hBg hvNext_B
          · exact hBg
        have hlen6 : rg6.length = P.registers := by dsimp only [rg6]; split_ifs <;> simp [hlg]
        have h6_lt25 : ∀ i < 25, rg6.getD i 0 = regs.getD i 0 := fun i hi => by
          dsimp only [rg6]; split_ifs
          · exact (List.getD_set_ne (by omega)).trans (hlt25 i hi)
          · exact hlt25 i hi
        have h6_25 : rg6.getD 25 0 = pfxSum (b + 1) := by
          cases hbb : bits ⟨b, hbk⟩
          · simp only [rg6, hbb, Bool.false_eq_true, ↓reduceIte, hvNext, add_zero, h25]
          · simp only [rg6, hbb, ↓reduceIte, List.getD_set_self (show 25 < rg.length by omega)]
        have h6_26 : rg6.getD 26 0 = 2 ^ b := by
          dsimp only [rg6]; split_ifs
          · exact (List.getD_set_ne (by decide)).trans h26
          · exact h26
        have h6_27 : rg6.getD 27 0 = b := by
          dsimp only [rg6]; split_ifs
          · exact (List.getD_set_ne (by decide)).trans h27
          · exact h27
        obtain ⟨hs6, hB7, hlen7, h7_ne, h7_26⟩ := Reaches.assign_bound (w := w) (cat := cat)
          (v := 2 ^ (b + 1)) hB6 hlen6 hi6
          (by simp only [eval_mul, eval_const, eval_reg, h6_26, ← pow_succ']) h2b1_B
        exact ⟨rg6.set 26 (2 ^ (b + 1)), cat, hto6.trans hs6, hB7, hlen7,
          (h7_ne 27 (by decide)).trans h6_27,
          fun i hi => (h7_ne i (by omega)).trans (h6_lt25 i hi),
          (h7_ne 25 (by decide)).trans h6_25, h7_26 (by omega), rfl⟩)
      ((regs.set 25 0).set 26 1) cat hB2 (hregLen.symm ▸ hlen2)
      ⟨fun i hi => h2_ne i (by omega) (by omega),
       by simpa [pfxSum] using h2_25 (by decide) (by decide),
       by simpa using h2_26 (by decide), rfl⟩
  subst ct'
  exact ⟨rg', hs01.trans hloop, hB', hregLen ▸ hlen', hlt25', h25'.trans hpfx_k⟩

/-- Specification of `addCellBlock base ret sL sG sSlot dL dG dSlot`: adds
`signedOne sgn * ofBits (cellBits s k cat sℓ sg ss)` to disjoint cell `(dℓ, dg, ds)` over
`ZMod (2 ^ k)`, leaving all other catalytic bits and `r0..r27` unchanged. -/
private theorem reaches_addCellBlock {P : CatalyticCounterProgram} {w : List Bool}
    {B base ret d s k sℓ sg ss dℓ dg ds : ℕ} {sL sG sSlot dL dG dSlot : Expr}
    (hcode : P.CodeAt base (addCellBlock base ret sL sG sSlot dL dG dSlot))
    (hregLen : P.registers = 30)
    (hsℓ : sℓ < d + 1) (hsg : sg < s) (hss : ss < 2 ^ k + 2)
    (hdℓ : dℓ < d + 1) (hdg : dg < s) (hds : ds < 2 ^ k + 2)
    (hdisj : (sℓ, sg, ss) ≠ (dℓ, dg, ds)) (hkB : k ≤ B) (sgn : Bool)
    (RegCtx : List ℕ → Prop)
    (hCtxPres : ∀ rg rg', (∀ i < 28, rg'.getD i 0 = rg.getD i 0) → RegCtx rg → RegCtx rg')
    (hEval : ∀ rg, RegCtx rg →
      sL.eval rg = sℓ ∧ sG.eval rg = sg ∧ sSlot.eval rg = ss ∧
      dL.eval rg = dℓ ∧ dG.eval rg = dg ∧ dSlot.eval rg = ds)
    (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 30)
    (h1 : regs.getD 1 0 = s) (h11 : regs.getD 11 0 = k) (h12 : regs.getD 12 0 = 2 ^ k)
    (h20 : regs.getD 20 0 = if sgn then 1 else 0)
    (hCtx : RegCtx regs) (hclen : flatBitCount d s k ≤ cat.length) :
    ∃ regs' cat',
      P.Reaches w (P.Running B) ⟨base, regs, cat⟩ ⟨ret, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 30 ∧
      (∀ i < 28, regs'.getD i 0 = regs.getD i 0) ∧
      cat'.length = cat.length ∧
      ofBits (cellBits s k cat' dℓ dg ds) =
        ofBits (cellBits s k cat dℓ dg ds) + signedOne sgn * ofBits (cellBits s k cat sℓ sg ss) ∧
      (∀ idx, (∀ b < k, idx ≠ bankBitAddr s k dℓ dg ds b) →
        cat'.getD idx false = cat.getD idx false) := by
  have hi0 : P.instr base = .assign 28 (const 0) (base + 1) :=
    hcode 0 (by simp [addCellBlock, symRippleBlock])
  have hi1 : P.instr (base + 1) = .lt (reg 28) (reg 11) (base + 2) ret :=
    hcode 1 (by simp [addCellBlock, symRippleBlock])
  have hi2 : P.instr (base + 2) =
      .catRead (bankAddrExpr sL sG sSlot (reg 28)) (base + 3) (base + 4) (base + 4) :=
    hcode 2 (by simp [addCellBlock, symRippleBlock])
  have hi3 : P.instr (base + 3) = .assign 29 (reg 28) (base + 5) :=
    hcode 3 (by simp [addCellBlock, symRippleBlock])
  have hi4 : P.instr (base + 4) = .assign 28 (add (reg 28) (const 1)) (base + 1) :=
    hcode 4 (by simp [addCellBlock, symRippleBlock])
  have hrip : P.CodeAt (base + 5) (symRippleBlock (base + 5) (base + 4) dL dG dSlot) :=
    (CatalyticCounterProgram.codeAt_append.mp hcode).2
  let srcBits := cellBits s k cat sℓ sg ss
  have hsrc_ne_dst : ∀ b < k, ∀ b' < k,
      bankBitAddr s k sℓ sg ss b ≠ bankBitAddr s k dℓ dg ds b' := fun b hb b' hb' heq => by
    obtain ⟨h1', h2', h3', _⟩ := bankBitAddr_inj hsg hss hb hdg hds hb' heq
    exact hdisj (by simp [h1', h2', h3'])
  let Inv (b : ℕ) (rg : List ℕ) (ct : List Bool) : Prop :=
    (∀ i < 28, rg.getD i 0 = regs.getD i 0) ∧ ct.length = cat.length ∧
      ofBits (cellBits s k ct dℓ dg ds) =
        ofBits (cellBits s k cat dℓ dg ds) +
          (∑ j ∈ Finset.range b, if hj : j < k then
            (if srcBits ⟨j, hj⟩ then signedOne sgn * (2 ^ j : ZMod (2 ^ k)) else 0)
          else 0) ∧
      (∀ idx, (∀ b' < k, idx ≠ bankBitAddr s k dℓ dg ds b') →
        ct.getD idx false = cat.getD idx false)
  obtain ⟨regs', cat', hrun, hB', hlen', hreg', hcl', hof', hoth'⟩ :=
    Reaches.forLoop_init (P := P) (w := w) (B := B) (lInit := base) (lHead := base + 1)
      (lBody := base + 2) (lInc := base + 4) (lExit := ret) (idxReg := 28) (bound := k)
      (boundE := reg 11) hi0 hi1 hi4 (by omega) hkB Inv
      (fun _ _ rg ct ⟨hreg, hcl, hof, hoth⟩ =>
        ⟨fun i hi => (List.getD_set_ne (by omega)).trans (hreg i hi), hcl, hof, hoth⟩)
      (fun _ _ rg _ hI => (hI.1 11 (by omega)).trans h11)
      (fun b hbk rg ct hBg hlg h28 ⟨hreg, hcl, hof, hoth⟩ => by
        obtain ⟨hsL, hsG, hsS, hdL, hdG, hdS⟩ := hEval rg (hCtxPres regs rg hreg hCtx)
        have h1_ : rg.getD 1 0 = s := (hreg 1 (by omega)).trans h1
        have h11_ : rg.getD 11 0 = k := (hreg 11 (by omega)).trans h11
        have h12_ : rg.getD 12 0 = 2 ^ k := (hreg 12 (by omega)).trans h12
        have h20_ : rg.getD 20 0 = if sgn then 1 else 0 := (hreg 20 (by omega)).trans h20
        have hs2 := Reaches.catRead (w := w) (cat := ct) hBg hlg hi2
        have hsa : (bankAddrExpr sL sG sSlot (reg 28)).eval rg = bankBitAddr s k sℓ sg ss b := by
          simp only [bankAddrExpr, bankBitAddr, eval_add, eval_mul, eval_reg, eval_const,
            hsL, hsG, hsS, h1_, h11_, h12_, h28]
        have hslt : bankBitAddr s k sℓ sg ss b < ct.length :=
          (bankBitAddr_lt hsℓ hsg hss hbk).trans_le (hcl.symm ▸ hclen)
        have hget : ct[bankBitAddr s k sℓ sg ss b]? = some (srcBits ⟨b, hbk⟩) := by
          have hsrc := hoth _ (hsrc_ne_dst b hbk)
          simpa only [srcBits, cellBits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hslt,
            Option.getD_some] using congrArg some hsrc
        rw [hsa, hget] at hs2
        cases hsb : srcBits ⟨b, hbk⟩
        · simp only [hsb] at hs2
          refine ⟨rg, ct, hs2, hBg, hlg, h28, hreg, hcl, ?_, hoth⟩
          rw [hof, Finset.sum_range_succ]; simp [hbk, hsb]
        · simp only [hsb] at hs2
          obtain ⟨hs3, hB3, hlen3, h3_ne, h3_29⟩ := Reaches.assign_bound (w := w) (cat := ct)
            (v := b) hBg hlg hi3 (by simp only [eval_reg, h28]) (by omega)
          have h3_lt29 : ∀ i < 29, (rg.set 29 b).getD i 0 = rg.getD i 0 :=
            fun i hi => h3_ne i (by omega)
          obtain ⟨rg1, ct1, hripRun, hB1, hlen1, hreg1, hcl1, hcell1, hoth1⟩ :=
            reaches_symRippleBlock hrip hregLen hdℓ hdg hds hkB sgn RegCtx
              (fun a b heq h => hCtxPres a b (fun i hi => heq i (by omega)) h)
              (fun a h => ⟨(hEval a h).2.2.2.1, (hEval a h).2.2.2.2.1, (hEval a h).2.2.2.2.2⟩)
              (k - b) b (rg.set 29 b) ct (by omega) hB3 (hregLen ▸ hlen3)
              ((h3_lt29 1 (by omega)).trans h1_) ((h3_lt29 11 (by omega)).trans h11_)
              ((h3_lt29 12 (by omega)).trans h12_) ((h3_lt29 20 (by omega)).trans h20_)
              (h3_29 (by omega)) (hCtxPres regs _ (fun i hi => (h3_lt29 i (by omega)).trans
                (hreg i hi)) hCtx) (hcl.symm ▸ hclen)
          have hof1 : ofBits (cellBits s k ct1 dℓ dg ds) =
              ofBits (cellBits s k ct dℓ dg ds) + signedOne sgn * (2 ^ b : ZMod (2 ^ k)) := by
            rw [hcell1]
            cases sgn
            · simp [ofBits_rippleSubBit, sub_eq_add_neg]
            · simp [ofBits_rippleAddBit]
          refine ⟨rg1, ct1, (hs2.trans hs3).trans hripRun, hB1, hregLen.symm ▸ hlen1,
            (hreg1 28 (by omega)).trans ((h3_lt29 28 (by omega)).trans h28),
            fun i hi => (hreg1 i (by omega)).trans ((h3_lt29 i (by omega)).trans (hreg i hi)),
            hcl1.trans hcl, ?_, fun idx hidx => (hoth1 idx hidx).trans (hoth idx hidx)⟩
          rw [hof1, hof, Finset.sum_range_succ, add_assoc]
          simp [hbk, hsb])
      regs cat hB (hregLen ▸ hlen) ⟨fun _ _ => rfl, rfl, by simp, fun _ _ => rfl⟩
  refine ⟨regs', cat', hrun, hB', hregLen ▸ hlen', hreg', hcl', ?_, hoth'⟩
  rw [hof']
  congr 1
  rw [← Fin.sum_univ_eq_sum_range, ofBits, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [j.isLt, ↓reduceDIte]
  cases hb : srcBits j <;> simp [srcBits, hb]

/-- Shared 3-instruction power-of-two doubling loop (`lHead`: `rTarget < rPow → lExit / lInc1`,
`lInc1`: `rCnt := rCnt + 1 → lInc2`, `lInc2`: `rPow := 2 * rPow → lHead`) used by both
`setupBlock` (`Nat.log2 L`) and `kSetupBlock` (`Nat.log 2 m + 1`). -/
private theorem reaches_pow2_loop (c : ℕ) {w : List Bool}
    {B lHead lInc1 lInc2 lExit targetReg cntReg powReg val baseCnt steps : ℕ}
    (hiH : (symCvpProgram c).instr lHead = .lt (reg targetReg) (reg powReg) lExit lInc1)
    (hi1 : (symCvpProgram c).instr lInc1 = .assign cntReg (add (reg cntReg) (const 1)) lInc2)
    (hi2 : (symCvpProgram c).instr lInc2 = .assign powReg (mul (const 2) (reg powReg)) lHead)
    (hcnt_lt : cntReg < 30) (hpow_lt : powReg < 30)
    (hne_tc : targetReg ≠ cntReg) (hne_tp : targetReg ≠ powReg) (hne_cp : cntReg ≠ powReg)
    (hstep_le : ∀ j < steps, 2 ^ (j + 1) ≤ val) (hstep_lt : val < 2 ^ (steps + 1))
    (hcntB : baseCnt + steps ≤ B) (hpowB : 2 ^ (steps + 1) ≤ B)
    (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30)
    (htgt : rg.getD targetReg 0 = val)
    (hcnt : rg.getD cntReg 0 = baseCnt) (hpow : rg.getD powReg 0 = 2) :
    ∃ rg', (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
        ⟨lHead, rg, cat⟩ ⟨lExit, rg', cat⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
      (∀ i, i ≠ cntReg → i ≠ powReg → rg'.getD i 0 = rg.getD i 0) ∧
      rg'.getD cntReg 0 = baseCnt + steps ∧ rg'.getD powReg 0 = 2 ^ (steps + 1) := by
  have hloop : ∀ (rem j : ℕ) (rgJ : List ℕ),
      j + rem = steps → (∀ x ∈ rgJ, x ≤ B) → rgJ.length = 30 →
      (∀ i, i ≠ cntReg → i ≠ powReg → rgJ.getD i 0 = rg.getD i 0) →
      rgJ.getD cntReg 0 = baseCnt + j → rgJ.getD powReg 0 = 2 ^ (j + 1) →
      ∃ rg', (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨lHead, rgJ, cat⟩ ⟨lExit, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
        (∀ i, i ≠ cntReg → i ≠ powReg → rg'.getD i 0 = rg.getD i 0) ∧
        rg'.getD cntReg 0 = baseCnt + steps ∧ rg'.getD powReg 0 = 2 ^ (steps + 1) := by
    intro rem
    induction rem with
    | zero =>
      intro j rgJ hj hBJ hlenJ hpres hc hp
      have hjs : j = steps := by omega
      rw [hjs] at hc hp
      have hsH := Reaches.lt (w := w) (cat := cat) hBJ hlenJ hiH
      simp only [eval_reg, (hpres targetReg hne_tc hne_tp).trans htgt, hp, hstep_lt,
        ↓reduceIte] at hsH
      exact ⟨rgJ, hsH, hBJ, hlenJ, hpres, hc, hp⟩
    | succ rem ih =>
      intro j rgJ hj hBJ hlenJ hpres hc hp
      have hnlt : ¬ val < 2 ^ (j + 1) := not_lt_of_ge (hstep_le j (by omega))
      have hsH := Reaches.lt (w := w) (cat := cat) hBJ hlenJ hiH
      simp only [eval_reg, (hpres targetReg hne_tc hne_tp).trans htgt, hp, hnlt, ↓reduceIte] at hsH
      have h2j2B : 2 ^ (j + 2) ≤ B :=
        (Nat.pow_le_pow_right (by decide) (by omega : j + 2 ≤ steps + 1)).trans hpowB
      obtain ⟨hs12, hB2, hlen2, h2_ne, h2_c, h2_p⟩ := symCvp_assign_pair (w := w) (cat := cat)
        (v₁ := baseCnt + (j + 1)) (v₂ := 2 ^ (j + 2)) hBJ hlenJ hi1 hi2
        (by simp only [eval_add, eval_reg, eval_const, hc]; omega) (by omega)
        (by simp only [eval_mul, eval_const, eval_reg, List.getD_set_ne hne_cp, hp, ← pow_succ'])
        h2j2B
      obtain ⟨rg', htail, hB', hlen', hpres', hc', hp'⟩ :=
        ih (j + 1) _ (by omega) hB2 hlen2
          (fun i h1 h2 => (h2_ne i h1 h2).trans (hpres i h1 h2))
          (h2_c hne_cp hcnt_lt) (h2_p hpow_lt)
      exact ⟨rg', (hsH.trans hs12).trans htail, hB', hlen', hpres', hc', hp'⟩
  exact hloop steps 0 rg (Nat.zero_add steps) hB hlen (fun _ _ _ => rfl) (by simpa using hcnt) hpow

/-! ### Section 5: Header parsing, setup, and full validation correctness -/

private lemma encodedLength_le_pow4 {d s m n out L : ℕ}
    (hhdr : d + s + m + n + out + 5 ≤ L) :
    SymCircuitValueInstance.encodedLength d s m n out ≤ (L + 1) ^ 4 := by
  have hsd : s * d ≤ L ^ 2 := by nlinarith
  have hsn : s * (n + 2) ≤ L ^ 2 + 2 * L := by nlinarith
  have hsm : s * m ≤ L ^ 2 := by nlinarith
  have hsms : s * m * s ≤ L ^ 3 := by nlinarith
  have hsm1 : s * (m + 1) ≤ L ^ 2 + L := by nlinarith
  have h1 : SymCircuitValueInstance.encodedLength d s m n out ≤ L ^ 3 + 3 * L ^ 2 + 5 * L := by
    simp only [SymCircuitValueInstance.encodedLength]; omega
  have h2 : L ^ 3 + 3 * L ^ 2 + 5 * L ≤ (L + 1) ^ 4 := by nlinarith
  exact h1.trans h2

private theorem reaches_setup_after_hdr (c : ℕ) {w τ : List Bool} {d s m n out : ℕ}
    (hhdr_le : d + s + m + n + out + 5 ≤ w.length)
    (hhdr_eq : w.take (d + s + m + n + out + 5) =
      SymCircuitValueInstance.headerBits d s m n out)
    (huniq_hdr : ∀ d' s' m' n' out', ValidWord c w d' s' m' n' out' →
      d' = d ∧ s' = s ∧ m' = m ∧ n' = n ∧ out' = out)
    (rH' : List ℕ)
    (hBout' : ∀ x ∈ rH', x ≤ (w.length + 1) ^ (10 * c + 6))
    (hlenH' : rH'.length = 30)
    (hH0' : rH'.getD 0 0 = d) (hH1' : rH'.getD 1 0 = s) (hH2' : rH'.getD 2 0 = m)
    (hH3' : rH'.getD 3 0 = n) (hH4' : rH'.getD 4 0 = out) :
    let B := (w.length + 1) ^ (10 * c + 6)
    (∃ regs,
      (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
        ⟨L_setup, rH', τ⟩ ⟨L_valDepth, regs, τ⟩ ∧
      (∀ x ∈ regs, x ≤ B) ∧ regs.length = 30 ∧
      out < s ∧ w.length = SymCircuitValueInstance.encodedLength d s m n out ∧
      w.take (d + s + m + n + out + 5) = SymCircuitValueInstance.headerBits d s m n out ∧
      d ≤ c * (Nat.log2 w.length + 1) ∧
      regs.getD 0 0 = d ∧ regs.getD 1 0 = s ∧ regs.getD 2 0 = m ∧
      regs.getD 3 0 = n ∧ regs.getD 4 0 = out ∧
      regs.getD 5 0 = d + s + m + n + out + 5 ∧
      regs.getD 6 0 = (d + s + m + n + out + 5) + s * d ∧
      regs.getD 7 0 = (d + s + m + n + out + 5) + s * d + s * (n + 2) ∧
      regs.getD 8 0 = (d + s + m + n + out + 5) + s * d + s * (n + 2) + s * m * s ∧
      regs.getD 9 0 = (d + s + m + n + out + 5) + s * d + s * (n + 2) + s * m * s + s * (m + 1) ∧
      regs.getD 10 0 = SymCircuitValueInstance.encodedLength d s m n out) ∨
    ((¬ ∃ d' s' m' n' out', ValidWord c w d' s' m' n' out') ∧
      ∃ cEnd, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_setup, rH', τ⟩ cEnd ∧
        (∀ x ∈ cEnd.regs, x ≤ B) ∧ cEnd.regs.length = 30 ∧ cEnd.label ≤ L_codeLen ∧
        cEnd.cat = τ ∧ (symCvpProgram c).instr cEnd.label = .halt false) := by
  intro B
  let hdr := d + s + m + n + out + 5
  have hrej : ∀ {rgR : List ℕ}, (∀ x ∈ rgR, x ≤ B) → rgR.length = 30 →
      (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨L_setup, rH', τ⟩ ⟨L_rej, rgR, τ⟩ →
      (ValidWord c w d s m n out → False) →
      (¬ ∃ d' s' m' n' out', ValidWord c w d' s' m' n' out') ∧
        ∃ cEnd, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨L_setup, rH', τ⟩ cEnd ∧
          (∀ x ∈ cEnd.regs, x ≤ B) ∧ cEnd.regs.length = 30 ∧ cEnd.label ≤ L_codeLen ∧
          cEnd.cat = τ ∧ (symCvpProgram c).instr cEnd.label = .halt false := by
    intro rgR hBR hlenR htoRej hnot
    obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBR hlenR
    refine ⟨?_, cEnd, htoRej.trans hEnd, hrest⟩
    rintro ⟨d', s', m', n', out', hv⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq_hdr d' s' m' n' out' hv
    exact hnot hv
  have hs0 := Reaches.lt (w := w) (cat := τ) hBout' hlenH'
    (codeAt_sym_setup c 0 (by simp [setupBlock]))
  simp only [eval_reg, hH4', hH1'] at hs0
  by_cases hout_s : out < s
  · simp only [hout_s, ↓reduceIte] at hs0
    have hB4 : (w.length + 1) ^ 4 ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
    let offL := hdr + s * d
    let offC := offL + s * (n + 2)
    let offA := offC + s * m * s
    let offI := offA + s * (m + 1)
    let tot := offI + n
    have htot_B : tot ≤ B := (encodedLength_le_pow4 hhdr_le).trans hB4
    have h2LB : 2 * w.length ≤ B := by
      have h1 : 2 * (w.length + 1) ≤ (w.length + 1) * (w.length + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (w.length + 1) ^ 2 ≤ B :=
        (Nat.pow_le_pow_right (by omega) (by decide)).trans hB4
      rw [sq] at h2; omega
    obtain ⟨hs12, hB6, hlen6, hne6, h6_5, h6_6⟩ := symCvp_assign_pair (w := w) (cat := τ)
      (v₁ := hdr) (v₂ := offL) hBout' hlenH' (codeAt_sym_setup c 1 (by simp [setupBlock]))
      (codeAt_sym_setup c 2 (by simp [setupBlock]))
      (by simp only [eval_add, eval_reg, eval_const, hH0', hH1', hH2', hH3', hH4', hdr]) (by omega)
      (by simp only [eval_add, eval_mul, eval_reg, List.getD_set_ne (show 5 ≠ 0 by decide),
            List.getD_set_ne (show 5 ≠ 1 by decide),
            List.getD_set_self (show 5 < rH'.length by omega), hH0', hH1', offL])
      (by dsimp only [tot, offI, offA, offC] at htot_B; omega)
    set r6 := (rH'.set 5 hdr).set 6 offL
    obtain ⟨hs34, hB8, hlen8, hne8, h8_7, h8_8⟩ := symCvp_assign_pair (w := w) (cat := τ)
      (v₁ := offC) (v₂ := offA) hB6 hlen6 (codeAt_sym_setup c 3 (by simp [setupBlock]))
      (codeAt_sym_setup c 4 (by simp [setupBlock]))
      (by simp only [eval_add, eval_mul, eval_reg, eval_const, h6_6 (by decide),
            (hne6 1 (by decide) (by decide)).trans hH1',
            (hne6 3 (by decide) (by decide)).trans hH3', offC])
      (by dsimp only [tot, offI, offA] at htot_B; omega)
      (by simp only [eval_add, eval_mul, eval_reg, List.getD_set_ne (show 7 ≠ 1 by decide),
            List.getD_set_ne (show 7 ≠ 2 by decide),
            List.getD_set_self (show 7 < r6.length by rw [hlen6]; decide),
            (hne6 1 (by decide) (by decide)).trans hH1',
            (hne6 2 (by decide) (by decide)).trans hH2', offA])
      (by dsimp only [tot, offI] at htot_B; omega)
    set r8 := (r6.set 7 offC).set 8 offA
    obtain ⟨hs56, hB10, hlen10, hne10, h10_9, h10_10'⟩ := symCvp_assign_pair (w := w) (cat := τ)
      (v₁ := offI) (v₂ := tot) hB8 hlen8 (codeAt_sym_setup c 5 (by simp [setupBlock]))
      (codeAt_sym_setup c 6 (by simp [setupBlock]))
      (by simp only [eval_add, eval_mul, eval_reg, eval_const, h8_8 (by decide),
            (hne8 1 (by decide) (by decide)).trans ((hne6 1 (by decide) (by decide)).trans hH1'),
            (hne8 2 (by decide) (by decide)).trans ((hne6 2 (by decide) (by decide)).trans hH2'),
            offI])
      (by dsimp only [tot] at htot_B; omega)
      (by simp only [eval_add, eval_reg, List.getD_set_ne (show 9 ≠ 3 by decide),
            List.getD_set_self (show 9 < r8.length by rw [hlen8]; decide),
            (hne8 3 (by decide) (by decide)).trans ((hne6 3 (by decide) (by decide)).trans hH3'),
            tot]) htot_B
    set r10 := (r8.set 9 offI).set 10 tot
    have h10_10 := h10_10' (by decide)
    have hrun_off := ((hs0.trans hs12).trans hs34).trans hs56
    have hs7 := Reaches.inRead (w := w) (cat := τ) hB10 hlen10
      (codeAt_sym_setup c 7 (by simp [setupBlock]))
    simp only [eval_sub, eval_reg, eval_const, h10_10] at hs7
    have htot_pos : 1 ≤ tot := by dsimp only [tot, offI, offA, offC, offL, hdr]; omega
    by_cases hlen_le : tot ≤ w.length
    · have hlt1 : tot - 1 < w.length := by omega
      rw [List.getElem?_eq_getElem hlt1] at hs7
      have hs7' : (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_setup + 7, r10, τ⟩ ⟨L_setup + 8, r10, τ⟩ := by
        cases hb : w[tot - 1]'hlt1 <;> (simp only [hb] at hs7; exact hs7)
      have hs8 := Reaches.inRead (w := w) (cat := τ) hB10 hlen10
        (codeAt_sym_setup c 8 (by simp [setupBlock]))
      simp only [eval_reg, h10_10] at hs8
      by_cases hlen_eq : w.length = tot
      · rw [List.getElem?_eq_none (by omega)] at hs8
        have h10_lt5 : ∀ i < 5, r10.getD i 0 = rH'.getD i 0 := fun i hi =>
          (hne10 i (by omega) (by omega)).trans
            ((hne8 i (by omega) (by omega)).trans (hne6 i (by omega) (by omega)))
        have h10_0 : r10.getD 0 0 = d := (h10_lt5 0 (by decide)).trans hH0'
        obtain ⟨hs910, hBB, hlenB, hneB, hB22, hB23⟩ := symCvp_assign_pair (w := w) (cat := τ)
          (v₁ := 0) (v₂ := 2) hB10 hlen10 (codeAt_sym_setup c 9 (by simp [setupBlock]))
          (codeAt_sym_setup c 10 (by simp [setupBlock])) rfl (Nat.zero_le _) rfl (by omega)
        have hpow_le : ∀ j < Nat.log2 w.length, 2 ^ (j + 1) ≤ w.length := fun j hj =>
          (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.log2_self_le (by omega))
        have hpowB : 2 ^ (Nat.log2 w.length + 1) ≤ B := by
          rw [pow_succ']
          exact (Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))).trans h2LB
        obtain ⟨rLg, hlgRun, hBLg, hlenLg, hLg_ne, hLg22, _⟩ := reaches_pow2_loop c
          (targetReg := 10) (cntReg := 22) (powReg := 23) (val := w.length) (baseCnt := 0)
          (steps := Nat.log2 w.length) (codeAt_sym_setup c 11 (by simp [setupBlock]))
          (codeAt_sym_setup c 12 (by simp [setupBlock]))
          (codeAt_sym_setup c 13 (by simp [setupBlock])) (by decide) (by decide) (by decide)
          (by decide) (by decide) hpow_le Nat.lt_log2_self
          (by
            have hlog_le : Nat.log2 w.length ≤ w.length :=
              (Nat.lt_two_pow_self (n := Nat.log2 w.length)).le.trans (Nat.log2_self_le (by omega))
            omega) hpowB
          ((r10.set 22 0).set 23 2) τ hBB hlenB
          ((hneB 10 (by decide) (by decide)).trans (h10_10.trans hlen_eq.symm))
          (hB22 (by decide) (by decide)) (hB23 (by decide))
        have hLg_lt22 : ∀ i < 22, rLg.getD i 0 = r10.getD i 0 := fun i hi =>
          (hLg_ne i (by omega) (by omega)).trans (hneB i (by omega) (by omega))
        simp only [Nat.zero_add] at hLg22
        have hpre14 := (((hrun_off.trans hs7').trans hs8).trans hs910).trans hlgRun
        have hs14 := Reaches.lt (w := w) (cat := τ) hBLg hlenLg
          (codeAt_sym_setup c 14 (by simp [setupBlock]))
        have hLg0 : rLg.getD 0 0 = d := (hLg_lt22 0 (by omega)).trans h10_0
        simp only [eval_mul, eval_const, eval_add, eval_reg, hLg22, hLg0] at hs14
        by_cases hdcap : d ≤ c * (Nat.log2 w.length + 1)
        · simp only [show ¬ c * (Nat.log2 w.length + 1) < d by omega, ↓reduceIte] at hs14
          exact Or.inl ⟨rLg, hpre14.trans hs14, hBLg, hlenLg, hout_s, hlen_eq, hhdr_eq, hdcap, hLg0,
            (hLg_lt22 1 (by omega)).trans ((h10_lt5 1 (by decide)).trans hH1'),
            (hLg_lt22 2 (by omega)).trans ((h10_lt5 2 (by decide)).trans hH2'),
            (hLg_lt22 3 (by omega)).trans ((h10_lt5 3 (by decide)).trans hH3'),
            (hLg_lt22 4 (by omega)).trans ((h10_lt5 4 (by decide)).trans hH4'),
            (hLg_lt22 5 (by omega)).trans ((hne10 5 (by decide) (by decide)).trans
              ((hne8 5 (by decide) (by decide)).trans (h6_5 (by decide) (by decide)))),
            (hLg_lt22 6 (by omega)).trans ((hne10 6 (by decide) (by decide)).trans
              ((hne8 6 (by decide) (by decide)).trans (h6_6 (by decide)))),
            (hLg_lt22 7 (by omega)).trans ((hne10 7 (by decide) (by decide)).trans
              (h8_7 (by decide) (by decide))),
            (hLg_lt22 8 (by omega)).trans ((hne10 8 (by decide) (by decide)).trans
              (h8_8 (by decide))),
            (hLg_lt22 9 (by omega)).trans (h10_9 (by decide) (by decide)),
            (hLg_lt22 10 (by omega)).trans h10_10⟩
        · simp only [show c * (Nat.log2 w.length + 1) < d by omega, ↓reduceIte] at hs14
          exact Or.inr (hrej hBLg hlenLg (hpre14.trans hs14) fun hv => hdcap hv.depth_cap)
      · have hlt2 : tot < w.length := by omega
        rw [List.getElem?_eq_getElem hlt2] at hs8
        have hs8' : (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨L_setup + 8, r10, τ⟩ ⟨L_rej, r10, τ⟩ := by
          cases hb : w[tot]'hlt2 <;> (simp only [hb] at hs8; exact hs8)
        exact Or.inr (hrej hB10 hlen10 ((hrun_off.trans hs7').trans hs8') fun hv =>
          hlen_eq hv.len_eq)
    · rw [List.getElem?_eq_none (by omega)] at hs7
      exact Or.inr (hrej hB10 hlen10 (hrun_off.trans hs7) fun hv => hlen_le hv.len_eq.symm.le)
  · simp only [hout_s, ↓reduceIte] at hs0
    exact Or.inr (hrej hBout' hlenH' hs0 fun hv => hout_s hv.out_lt)

/-- Combined header + setup reachability (`0 → L_valDepth` or `0 → L_rej`): either `w` fails header,
`out < s`, exact length, or logarithmic depth cap and halts `false` with `cat = τ`; or we reach
`L_valDepth` with `r0..r10` set to `(d, s, m, n, out, offD, offL, offC, offA, offI, totalLen)`. -/
private theorem reaches_hdr_setup (c : ℕ) (w τ : List Bool) :
    let B := (w.length + 1) ^ (10 * c + 6)
    (∃ regs d s m n out,
      (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
        ((symCvpProgram c).initCfg τ) ⟨L_valDepth, regs, τ⟩ ∧
      (∀ x ∈ regs, x ≤ B) ∧ regs.length = 30 ∧
      out < s ∧ w.length = SymCircuitValueInstance.encodedLength d s m n out ∧
      w.take (d + s + m + n + out + 5) = SymCircuitValueInstance.headerBits d s m n out ∧
      d ≤ c * (Nat.log2 w.length + 1) ∧
      regs.getD 0 0 = d ∧ regs.getD 1 0 = s ∧ regs.getD 2 0 = m ∧ regs.getD 3 0 = n ∧
      regs.getD 4 0 = out ∧
      regs.getD 5 0 = d + s + m + n + out + 5 ∧
      regs.getD 6 0 = (d + s + m + n + out + 5) + s * d ∧
      regs.getD 7 0 = (d + s + m + n + out + 5) + s * d + s * (n + 2) ∧
      regs.getD 8 0 = (d + s + m + n + out + 5) + s * d + s * (n + 2) + s * m * s ∧
      regs.getD 9 0 = (d + s + m + n + out + 5) + s * d + s * (n + 2) + s * m * s +
        s * (m + 1) ∧
      regs.getD 10 0 = SymCircuitValueInstance.encodedLength d s m n out) ∨
    ((¬ ∃ d s m n out, ValidWord c w d s m n out) ∧
      ∃ cEnd, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
        ((symCvpProgram c).initCfg τ) cEnd ∧
        (∀ x ∈ cEnd.regs, x ≤ B) ∧ cEnd.regs.length = 30 ∧ cEnd.label ≤ L_codeLen ∧
        cEnd.cat = τ ∧ (symCvpProgram c).instr cEnd.label = .halt false) := by
  intro B
  have hLB : w.length ≤ B := by
    have h1 : w.length + 1 ≤ (w.length + 1) ^ (10 * c + 6) :=
      Nat.le_self_pow (by omega) (w.length + 1)
    omega
  let r0 : List ℕ := List.replicate 30 0
  have hB0 : ∀ x ∈ r0, x ≤ B := fun x hx => by
    rw [List.mem_replicate] at hx; rw [hx.2]; exact Nat.zero_le _
  have hlen0 : r0.length = 30 := by simp [r0]
  have hfail_hdr : ∀ {off : ℕ}, (w.take off).count false < 5 →
      (∀ t, off + t < w.length → w[off + t]? = some true) →
      ∀ d s m n out, ¬ ValidWord c w d s m n out := by
    intro off hcnt hall d s m n out hv
    have hdrop0 : (w.drop off).count false = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      simp only [List.length_drop] at hi
      have ht := hall i (by omega)
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at ht
      rw [List.getElem_drop] at hget
      rw [hget] at ht; cases ht
    have hw_lt : w.count false < 5 := by
      rw [← List.take_append_drop off w, List.count_append, hdrop0, Nat.add_zero]
      exact hcnt
    have hhdr5 : (w.take (d + s + m + n + out + 5)).count false = 5 := by
      rw [hv.hdr_eq]
      simp [SymCircuitValueInstance.headerBits, List.count_append, List.count_replicate]
    have hge5 : 5 ≤ w.count false := by
      rw [← List.take_append_drop (d + s + m + n + out + 5) w, List.count_append, hhdr5]
      omega
    omega
  have htake_seg : ∀ (off u : ℕ), off + u < w.length →
      (∀ t < u, w[off + t]? = some true) → w[off + u]? = some false →
      (w.drop off).take (u + 1) = List.replicate u true ++ [false] := by
    intro off u hu hpt hpf
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.length_take, List.length_drop] at h1
    rw [List.getElem_take, List.getElem_drop]
    by_cases hiu : i < u
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have := hpt i hiu; rw [List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    · obtain rfl : i = u := by simp at h2; omega
      rw [List.getElem_append_right (by simp)]
      have := hpf; rw [List.getElem?_eq_getElem (by omega)] at this
      simpa using Option.some.inj this
  have hparse : ∀ {dst lRead lInc lNext off : ℕ} {addrE : Expr} {rg : List ℕ},
      (symCvpProgram c).instr lRead = .inRead addrE lInc lNext L_rej →
      (symCvpProgram c).instr lInc = .assign dst (add (reg dst) (const 1)) lRead →
      dst < 5 → (w.take off).count false = dst →
      (∀ x ∈ rg, x ≤ B) → rg.length = 30 → rg.getD dst 0 = 0 →
      (∀ rg', (∀ j < dst, rg'.getD j 0 = rg.getD j 0) → addrE.eval rg' = off + rg'.getD dst 0) →
      (∃ u, off + u < w.length ∧
          (w.drop off).take (u + 1) = List.replicate u true ++ [false] ∧
          (w.take (off + u + 1)).count false = dst + 1 ∧
          (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨lRead, rg, τ⟩ ⟨lNext, rg.set dst u, τ⟩ ∧
          (∀ x ∈ rg.set dst u, x ≤ B) ∧ (rg.set dst u).length = 30 ∧
          (∀ j, j ≠ dst → (rg.set dst u).getD j 0 = rg.getD j 0) ∧
          (rg.set dst u).getD dst 0 = u) ∨
      ((¬ ∃ d s m n out, ValidWord c w d s m n out) ∧
        ∃ cEnd, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨lRead, rg, τ⟩ cEnd ∧
          (∀ x ∈ cEnd.regs, x ≤ B) ∧ cEnd.regs.length = 30 ∧ cEnd.label ≤ L_codeLen ∧
          cEnd.cat = τ ∧ (symCvpProgram c).instr cEnd.label = .halt false) := by
    intro dst lRead lInc lNext off addrE rg hRead hInc hdst hcnt hBg hlenG h0 hAddr
    rcases Reaches.unaryRead (P := symCvpProgram c) (w := w) (B := B) hRead hInc
        (by simp [symCvpProgram]; omega) (by omega)
        (fun rg' => ∀ j < dst, rg'.getD j 0 = rg.getD j 0)
        (fun rg' _ h j hj => (List.getD_set_ne (by omega)).trans (h j hj)) hAddr rg τ hBg hlenG h0
        (fun _ _ => rfl) with ⟨u, hu, hpt, hpf, hrun, hBu⟩ | ⟨hall, hrun, hBu⟩
    · have hseg := htake_seg off u hu hpt hpf
      have hcnt' : (w.take (off + u + 1)).count false = dst + 1 := by
        rw [show off + u + 1 = off + (u + 1) by omega, List.take_add, List.count_append, hseg, hcnt]
        simp [List.count_append, List.count_replicate]
      exact Or.inl ⟨u, hu, hseg, hcnt', hrun, hBu, by simp [hlenG],
        fun j hj => List.getD_set_ne hj.symm, List.getD_set_self (by omega)⟩
    · obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBu (by simp [hlenG])
      exact Or.inr ⟨fun ⟨d', s', m', n', out', hv⟩ =>
        hfail_hdr (by omega) hall d' s' m' n' out' hv, cEnd, hrun.trans hEnd, hrest⟩
  -- Parse d, s, m, n, out sequentially
  rcases hparse (dst := 0) (off := 0) (codeAt_sym_hdr c 0 (by decide))
      (codeAt_sym_hdr c 1 (by decide)) (by decide) (by simp) hB0 hlen0 (by simp [r0])
      (fun _ _ => by simp) with
    ⟨d, hdlt, t0, hc1, hrun_d, hBd, hlen_d, hd_ne, hrd0⟩ | ⟨hnv, cEnd, hrun, hrest⟩
  · rcases hparse (dst := 1) (off := d + 1) (codeAt_sym_hdr c 2 (by decide))
        (codeAt_sym_hdr c 3 (by decide)) (by decide) (by simpa using hc1) hBd hlen_d
        ((hd_ne 1 (by decide)).trans (by simp [r0]))
        (fun rg h => by simp only [eval_add, eval_reg, eval_const, h 0 (by decide), hrd0]) with
      ⟨s, hslt, t1, hc2, hrun_s, hBs, hlen_s, hs_ne, hrds1⟩ | ⟨hnv, cEnd, hrun, hrest⟩
    · have hrds0 : ((r0.set 0 d).set 1 s).getD 0 0 = d := (hs_ne 0 (by decide)).trans hrd0
      rcases hparse (dst := 2) (off := d + s + 2) (codeAt_sym_hdr c 4 (by decide))
          (codeAt_sym_hdr c 5 (by decide)) (by decide)
          (by rwa [show d + s + 2 = d + 1 + s + 1 by omega]) hBs
          hlen_s ((hs_ne 2 (by decide)).trans ((hd_ne 2 (by decide)).trans (by simp [r0])))
          (fun rg h => by
            simp only [eval_add, eval_reg, eval_const, h 0 (by decide), h 1 (by decide),
              hrds0, hrds1]) with
        ⟨m, hmlt, t2, hc3, hrun_m, hBm, hlen_m, hm_ne, hrdsm2⟩ | ⟨hnv, cEnd, hrun, hrest⟩
      · have hrdsm0 : (((r0.set 0 d).set 1 s).set 2 m).getD 0 0 = d :=
          (hm_ne 0 (by decide)).trans hrds0
        have hrdsm1 : (((r0.set 0 d).set 1 s).set 2 m).getD 1 0 = s :=
          (hm_ne 1 (by decide)).trans hrds1
        rcases hparse (dst := 3) (off := d + s + m + 3) (codeAt_sym_hdr c 6 (by decide))
            (codeAt_sym_hdr c 7 (by decide)) (by decide)
            (by rwa [show d + s + m + 3 = d + s + 2 + m + 1 by omega]) hBm
            hlen_m ((hm_ne 3 (by decide)).trans ((hs_ne 3 (by decide)).trans
              ((hd_ne 3 (by decide)).trans (by simp [r0]))))
            (fun rg h => by
              simp only [eval_add, eval_reg, eval_const, h 0 (by decide), h 1 (by decide),
                h 2 (by decide), hrdsm0, hrdsm1, hrdsm2]) with
          ⟨n, hnlt, t3, hc4, hrun_n, hBn, hlen_n, hn_ne, h43⟩ | ⟨hnv, cEnd, hrun, hrest⟩
        · have h40 : ((((r0.set 0 d).set 1 s).set 2 m).set 3 n).getD 0 0 = d :=
            (hn_ne 0 (by decide)).trans hrdsm0
          have h41 : ((((r0.set 0 d).set 1 s).set 2 m).set 3 n).getD 1 0 = s :=
            (hn_ne 1 (by decide)).trans hrdsm1
          have h42 : ((((r0.set 0 d).set 1 s).set 2 m).set 3 n).getD 2 0 = m :=
            (hn_ne 2 (by decide)).trans hrdsm2
          rcases hparse (dst := 4) (off := d + s + m + n + 4) (codeAt_sym_hdr c 8 (by decide))
              (codeAt_sym_hdr c 9 (by decide)) (by decide)
              (by rwa [show d + s + m + n + 4 = d + s + m + 3 + n + 1 by omega]) hBn
              hlen_n ((hn_ne 4 (by decide)).trans ((hm_ne 4 (by decide)).trans
                ((hs_ne 4 (by decide)).trans ((hd_ne 4 (by decide)).trans (by simp [r0])))))
              (fun rg h => by
                simp only [eval_add, eval_reg, eval_const, h 0 (by decide), h 1 (by decide),
                  h 2 (by decide), h 3 (by decide), h40, h41, h42, h43]) with
            ⟨out, houtlt, t4, _, hrun_out, hBout, hlenH, hout_ne, hH4⟩ | ⟨hnv, cEnd, hrun, hrest⟩
          · let hdr := d + s + m + n + out + 5
            have hhdr_eq : w.take hdr = SymCircuitValueInstance.headerBits d s m n out := by
              simp only [List.drop_zero] at t0
              rw [show hdr = ((((d + 1) + (s + 1)) + (m + 1)) + (n + 1)) + (out + 1) by omega,
                List.take_add, List.take_add, List.take_add, List.take_add,
                show d + 1 + (s + 1) = d + s + 2 by omega,
                show d + s + 2 + (m + 1) = d + s + m + 3 by omega,
                show d + s + m + 3 + (n + 1) = d + s + m + n + 4 by omega, t0, t1, t2, t3, t4]
              simp [SymCircuitValueInstance.headerBits, List.append_assoc]
            have huniq_hdr : ∀ d' s' m' n' out', ValidWord c w d' s' m' n' out' →
                d' = d ∧ s' = s ∧ m' = m ∧ n' = n ∧ out' = out := fun d' s' m' n' out' hv => by
              have h1 : w = SymCircuitValueInstance.headerBits d s m n out ++ w.drop hdr := by
                rw [← hhdr_eq, List.take_append_drop]
              have h2 : w = SymCircuitValueInstance.headerBits d' s' m' n' out' ++
                  w.drop (d' + s' + m' + n' + out' + 5) := by
                rw [← hv.hdr_eq, List.take_append_drop]
              obtain ⟨a, b, c', d_, e, _⟩ :=
                SymCircuitValueInstance.headerBits_prefix_inj (h2.symm.trans h1)
              exact ⟨a, b, c', d_, e⟩
            have hrun_hdr := (((hrun_d.trans hrun_s).trans hrun_m).trans hrun_n).trans hrun_out
            rcases reaches_setup_after_hdr c (by omega) hhdr_eq huniq_hdr _ hBout hlenH
                ((hout_ne 0 (by decide)).trans h40) ((hout_ne 1 (by decide)).trans h41)
                ((hout_ne 2 (by decide)).trans h42) ((hout_ne 3 (by decide)).trans h43) hH4 with
              ⟨rLg, hsetup, hrest⟩ | ⟨hnv, cEnd, hsetup, hrest⟩
            · exact Or.inl ⟨rLg, d, s, m, n, out, hrun_hdr.trans hsetup, hrest⟩
            · exact Or.inr ⟨hnv, cEnd, hrun_hdr.trans hsetup, hrest⟩
          · exact Or.inr ⟨hnv, cEnd,
              (((hrun_d.trans hrun_s).trans hrun_m).trans hrun_n).trans hrun, hrest⟩
        · exact Or.inr ⟨hnv, cEnd, ((hrun_d.trans hrun_s).trans hrun_m).trans hrun, hrest⟩
      · exact Or.inr ⟨hnv, cEnd, (hrun_d.trans hrun_s).trans hrun, hrest⟩
    · exact Or.inr ⟨hnv, cEnd, hrun_d.trans hrun, hrest⟩
  · exact Or.inr ⟨hnv, cEnd, hrun, hrest⟩

/-- Shared immutable register bundle `r0..r10` after header and setup. -/
private structure SetupRegs (d s m n out : ℕ) (rg : List ℕ) : Prop where
  r0 : rg.getD 0 0 = d
  r1 : rg.getD 1 0 = s
  r2 : rg.getD 2 0 = m
  r3 : rg.getD 3 0 = n
  r4 : rg.getD 4 0 = out
  r5 : rg.getD 5 0 = d + s + m + n + out + 5
  r6 : rg.getD 6 0 = (d + s + m + n + out + 5) + s * d
  r7 : rg.getD 7 0 = (d + s + m + n + out + 5) + s * d + s * (n + 2)
  r8 : rg.getD 8 0 = (d + s + m + n + out + 5) + s * d + s * (n + 2) + s * m * s
  r9 : rg.getD 9 0 = (d + s + m + n + out + 5) + s * d + s * (n + 2) + s * m * s + s * (m + 1)
  r10 : rg.getD 10 0 = SymCircuitValueInstance.encodedLength d s m n out

private theorem SetupRegs.of_eq {d s m n out k : ℕ} {rg rg' : List ℕ} (hk : 11 ≤ k)
    (heq : ∀ i < k, rg'.getD i 0 = rg.getD i 0) (h : SetupRegs d s m n out rg) :
    SetupRegs d s m n out rg' where
  r0 := (heq 0 (by omega)).trans h.r0
  r1 := (heq 1 (by omega)).trans h.r1
  r2 := (heq 2 (by omega)).trans h.r2
  r3 := (heq 3 (by omega)).trans h.r3
  r4 := (heq 4 (by omega)).trans h.r4
  r5 := (heq 5 (by omega)).trans h.r5
  r6 := (heq 6 (by omega)).trans h.r6
  r7 := (heq 7 (by omega)).trans h.r7
  r8 := (heq 8 (by omega)).trans h.r8
  r9 := (heq 9 (by omega)).trans h.r9
  r10 := (heq 10 (by omega)).trans h.r10

private theorem SetupRegs.of_set {d s m n out r v : ℕ} {rg : List ℕ} (hr : 11 ≤ r)
    (h : SetupRegs d s m n out rg) : SetupRegs d s m n out (rg.set r v) :=
  h.of_eq hr fun _ hi => List.getD_set_ne (by omega)

private theorem symCvp_branch_isLeaf (c : ℕ) {w : List Bool}
    {B d s m n out g lLt lRd lLeaf lInt lOob : ℕ}
    (hlenW : w.length = SymCircuitValueInstance.encodedLength d s m n out) (hg : g < s)
    (hiLt : (symCvpProgram c).instr lLt = .lt (const 0) (reg 0) lRd lLeaf)
    (hiRd : (symCvpProgram c).instr lRd =
      .inRead (add (reg 5) (mul (reg 22) (reg 0))) lInt lLeaf lOob)
    (rg : List ℕ) (ct : List Bool) (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30)
    (hS : SetupRegs d s m n out rg) (h22 : rg.getD 22 0 = g) :
    let isLeaf := d = 0 ∨ w.getD ((d + s + m + n + out + 5) + g * d) false = false
    (isLeaf ∧
      (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨lLt, rg, ct⟩ ⟨lLeaf, rg, ct⟩) ∨
    (¬ isLeaf ∧
      (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨lLt, rg, ct⟩ ⟨lInt, rg, ct⟩) := by
  intro isLeaf
  have hs0 := Reaches.lt (w := w) (cat := ct) hB hlen hiLt
  simp only [eval_const, eval_reg, hS.r0] at hs0
  rcases eq_or_ne d 0 with rfl | hdpos
  · simp only [Nat.lt_irrefl, ↓reduceIte] at hs0
    exact Or.inl ⟨Or.inl rfl, hs0⟩
  · have h0d : 0 < d := Nat.pos_of_ne_zero hdpos
    simp only [h0d, ↓reduceIte] at hs0
    have hltW : (d + s + m + n + out + 5) + g * d < w.length := by
      rw [hlenW]; simp only [SymCircuitValueInstance.encodedLength]
      have : g * d < s * d := by nlinarith
      omega
    have hs1 := Reaches.inRead (w := w) (cat := ct) hB hlen hiRd
    have hev :
        (add (reg 5) (mul (reg 22) (reg 0))).eval rg = (d + s + m + n + out + 5) + g * d := by
      simp only [eval_add, eval_mul, eval_reg, hS.r5, h22, hS.r0]
    rw [hev, List.getElem?_eq_getElem hltW] at hs1
    cases hb : w[(d + s + m + n + out + 5) + g * d]'hltW with
    | false =>
      simp only [hb] at hs1
      exact Or.inl ⟨Or.inr (by simp [List.getD_eq_getElem?_getD, hltW, hb]), hs0.trans hs1⟩
    | true =>
      simp only [hb] at hs1
      exact Or.inr ⟨by simp [isLeaf, hdpos, List.getD_eq_getElem?_getD, hltW, hb], hs0.trans hs1⟩

private theorem reaches_valDepth (c : ℕ) {w : List Bool} {B d s m n out : ℕ}
    (hlenW : w.length = SymCircuitValueInstance.encodedLength d s m n out)
    (hsB : s ≤ B) (hdB : d ≤ B) (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hS : SetupRegs d s m n out rg) :
    let P := ∀ g < s, ∀ j, j + 1 < d →
      w.getD ((d + s + m + n + out + 5) + g * d + (j + 1)) false = true →
      w.getD ((d + s + m + n + out + 5) + g * d + j) false = true
    (P ∧ ∃ rg',
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_valDepth, rg, cat⟩ ⟨L_valLeaf, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧ SetupRegs d s m n out rg') ∨
    (¬ P ∧ ∃ rg',
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_valDepth, rg, cat⟩ ⟨L_rej, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30) := by
  intro P
  let offD := d + s + m + n + out + 5
  exact Reaches.forLoop_or_rej_init (P := symCvpProgram c) (w := w) (B := B)
    (lInit := L_valDepth) (lHead := L_valDepth + 1) (lBody := L_valDepth + 2)
    (lInc := L_valDepth + 7) (lExit := L_valLeaf) (lRej := L_rej) (idxReg := 22) (bound := s)
    (lhsE := reg 22) (rhsE := reg 1) (codeAt_sym_valDepth c 0 (by decide))
    (codeAt_sym_valDepth c 1 (by decide)) (codeAt_sym_valDepth c 7 (by decide))
    (by simp [symCvpProgram]) hsB
    (fun _ => SetupRegs d s m n out) (fun _ _ _ h => h.of_set (by decide))
    (fun _ _ _ h22 hS' => by simp only [eval_reg, h22, hS'.r1])
    (fun g => ∀ j, j + 1 < d → w.getD (offD + g * d + (j + 1)) false = true →
      w.getD (offD + g * d + j) false = true) cat
    (fun g hg rgG hBG hlenG h22G hSG => by
      rcases Reaches.forLoop_or_rej_init (P := symCvpProgram c) (w := w) (B := B)
          (lInit := L_valDepth + 2) (lHead := L_valDepth + 3) (lBody := L_valDepth + 4)
          (lInc := L_valDepth + 6) (lExit := L_valDepth + 7) (lRej := L_rej)
          (idxReg := 23) (bound := d - 1) (lhsE := add (reg 23) (const 1)) (rhsE := reg 0)
          (codeAt_sym_valDepth c 2 (by decide)) (codeAt_sym_valDepth c 3 (by decide))
          (codeAt_sym_valDepth c 6 (by decide)) (by simp [symCvpProgram]) (by omega)
          (fun _ rg' => SetupRegs d s m n out rg' ∧ rg'.getD 22 0 = g)
          (fun _ _ _ ⟨h1, h2⟩ => ⟨h1.of_set (by decide), (List.getD_set_ne (by decide)).trans h2⟩)
          (fun _ _ _ h23 ⟨h1, _⟩ => by
            simp only [eval_add, eval_reg, eval_const, h23, h1.r0]; omega)
          (fun j => w.getD (offD + g * d + (j + 1)) false = true →
            w.getD (offD + g * d + j) false = true) cat
          (fun j hj rgJ hBJ hlenJ h23J ⟨hSJ, h22J⟩ => by
            have hltW1 : offD + g * d + (j + 1) < w.length := by
              rw [hlenW]; simp only [SymCircuitValueInstance.encodedLength, offD]
              have : g * d + (j + 1) < s * d := symCvp_mul_add_lt hg (by omega)
              omega
            have hltW0 : offD + g * d + j < w.length := by omega
            have hs4 := Reaches.inRead (w := w) (cat := cat) hBJ hlenJ
              (codeAt_sym_valDepth c 4 (by decide))
            have heval4 :
                (add (add (reg 5) (mul (reg 22) (reg 0))) (add (reg 23) (const 1))).eval rgJ =
                offD + g * d + (j + 1) := by
              simp only [eval_add, eval_mul, eval_reg, eval_const, hSJ.r5, h22J, hSJ.r0, h23J, offD]
            rw [heval4, List.getElem?_eq_getElem hltW1] at hs4
            cases hb1 : w[offD + g * d + (j + 1)]'hltW1 with
            | false =>
              simp only [hb1] at hs4
              exact Or.inl ⟨by simp [List.getD_eq_getElem?_getD, hltW1, hb1], rgJ, hs4, hBJ, hlenJ,
                h23J, hSJ, h22J⟩
            | true =>
              simp only [hb1] at hs4
              have hs5 := Reaches.inRead (w := w) (cat := cat) hBJ hlenJ
                (codeAt_sym_valDepth c 5 (by decide))
              have heval5 : (add (add (reg 5) (mul (reg 22) (reg 0))) (reg 23)).eval rgJ =
                  offD + g * d + j := by
                simp only [eval_add, eval_mul, eval_reg, hSJ.r5, h22J, hSJ.r0, h23J, offD]
              rw [heval5, List.getElem?_eq_getElem hltW0] at hs5
              cases hb0 : w[offD + g * d + j]'hltW0 with
              | true =>
                simp only [hb0] at hs5
                exact Or.inl ⟨fun _ => by simp [List.getD_eq_getElem?_getD, hltW0, hb0],
                  rgJ, hs4.trans hs5, hBJ, hlenJ, h23J, hSJ, h22J⟩
              | false =>
                simp only [hb0] at hs5
                refine Or.inr ⟨fun h => ?_, rgJ, hs4.trans hs5, hBJ, hlenJ⟩
                have := h (by simp [List.getD_eq_getElem?_getD, hltW1, hb1])
                simp [List.getD_eq_getElem?_getD, hltW0, hb0] at this)
          rgG hBG hlenG ⟨hSG, h22G⟩ with
        ⟨hAll, rg1, hrun1, hB1, hlen1, hS1, h221⟩ | ⟨hnAll, rg1, hrun1, hB1, hlen1⟩
      · exact Or.inl ⟨fun j hj => hAll j (by omega), rg1, hrun1, hB1, hlen1, h221, hS1⟩
      · exact Or.inr ⟨fun h => hnAll fun j hj => h j (by omega), rg1, hrun1, hB1, hlen1⟩)
    rg hB hlen hS

private theorem reaches_valLeaf (c : ℕ) {w : List Bool} {B d s m n out : ℕ}
    (hlenW : w.length = SymCircuitValueInstance.encodedLength d s m n out)
    (hsB : s ≤ B) (hn2B : n + 2 ≤ B) (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hS : SetupRegs d s m n out rg) :
    let offD := d + s + m + n + out + 5
    let offL := offD + s * d
    let P := ∀ g < s,
      ((List.range (n + 2)).filter fun t => w.getD (offL + g * (n + 2) + t) false).length =
        if (d = 0 ∨ w.getD (offD + g * d) false = false) then 1 else 0
    (P ∧ ∃ rg',
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_valLeaf, rg, cat⟩ ⟨L_valCA, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧ SetupRegs d s m n out rg') ∨
    (¬ P ∧ ∃ rg',
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_valLeaf, rg, cat⟩ ⟨L_rej, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30) := by
  intro offD offL P
  exact Reaches.forLoop_or_rej_init (P := symCvpProgram c) (w := w) (B := B)
    (lInit := L_valLeaf) (lHead := L_valLeaf + 1) (lBody := L_valLeaf + 2)
    (lInc := L_valLeaf + 13) (lExit := L_valCA) (lRej := L_rej) (idxReg := 22) (bound := s)
    (lhsE := reg 22) (rhsE := reg 1) (codeAt_sym_valLeaf c 0 (by decide))
    (codeAt_sym_valLeaf c 1 (by decide)) (codeAt_sym_valLeaf c 13 (by decide))
    (by simp [symCvpProgram]) hsB
    (fun _ => SetupRegs d s m n out) (fun _ _ _ h => h.of_set (by decide))
    (fun _ _ _ h22 hS' => by simp only [eval_reg, h22, hS'.r1])
    (fun g => ((List.range (n + 2)).filter fun t => w.getD (offL + g * (n + 2) + t) false).length =
      if (d = 0 ∨ w.getD (offD + g * d) false = false) then 1 else 0) cat
    (fun g hg rgG hBG hlenG h22G hSG => by
      let pfxCnt (t : ℕ) : ℕ :=
        ((List.range t).filter fun t' => w.getD (offL + g * (n + 2) + t') false).length
      have hpfx_le : ∀ t, pfxCnt t ≤ t := fun t => (List.length_filter_le ..).trans (by simp)
      obtain ⟨hs2, hB3, hlen3, h3_ne, h3_23⟩ := Reaches.assign_bound (w := w) (cat := cat) (v := 0)
        hBG hlenG (codeAt_sym_valLeaf c 2 (by decide)) rfl (Nat.zero_le _)
      let Inv (t : ℕ) (rgT : List ℕ) (ctT : List Bool) : Prop :=
        SetupRegs d s m n out rgT ∧ rgT.getD 22 0 = g ∧ rgT.getD 23 0 = pfxCnt t ∧ ctT = cat
      obtain ⟨rg8, ct8, hcntRun, hB8, hlen8, hS8, h8_22, h8_23, hct8⟩ :=
        Reaches.forLoop_init (P := symCvpProgram c) (w := w) (B := B)
          (lInit := L_valLeaf + 3) (lHead := L_valLeaf + 4) (lBody := L_valLeaf + 5)
          (lInc := L_valLeaf + 7) (lExit := L_valLeaf + 8) (idxReg := 24) (bound := n + 2)
          (boundE := add (reg 3) (const 2)) (codeAt_sym_valLeaf c 3 (by decide))
          (codeAt_sym_valLeaf c 4 (by decide)) (codeAt_sym_valLeaf c 7 (by decide))
          (by simp [symCvpProgram]) hn2B Inv
          (fun _ _ _ _ ⟨h1, h2, h3, h4⟩ =>
            ⟨h1.of_set (by decide), (List.getD_set_ne (by decide)).trans h2,
             (List.getD_set_ne (by decide)).trans h3, h4⟩)
          (fun _ _ _ _ hI => by simp only [eval_add, eval_reg, eval_const, hI.1.r3])
          (fun t ht rgT ctT hBT hlenT h24T ⟨hST, h22T, h23T, hctT⟩ => by
            subst ctT
            have hltW : offL + g * (n + 2) + t < w.length := by
              rw [hlenW]; simp only [SymCircuitValueInstance.encodedLength, offL, offD]
              have : g * (n + 2) + t < s * (n + 2) := by nlinarith
              omega
            have hs5 := Reaches.inRead (w := w) (cat := cat) hBT hlenT
              (codeAt_sym_valLeaf c 5 (by decide))
            have heval5 :
                (add (add (reg 6) (mul (reg 22) (add (reg 3) (const 2)))) (reg 24)).eval rgT =
                offL + g * (n + 2) + t := by
              simp only [eval_add, eval_mul, eval_reg, eval_const, hST.r6, h22T, hST.r3, h24T,
                offL, offD]
            rw [heval5, List.getElem?_eq_getElem hltW] at hs5
            have hnext : pfxCnt (t + 1) =
                pfxCnt t + if w[offL + g * (n + 2) + t]'hltW then 1 else 0 := by
              simp only [pfxCnt, List.range_succ, List.filter_append, List.length_append,
                List.filter_cons, List.filter_nil, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hltW, Option.getD_some]
              cases w[offL + g * (n + 2) + t]'hltW <;> simp
            cases hb : w[offL + g * (n + 2) + t]'hltW
            · simp only [hb] at hs5
              exact ⟨rgT, cat, hs5, hBT, hlenT, h24T, hST, h22T,
                by simpa only [hnext, hb, Bool.false_eq_true, ↓reduceIte, add_zero] using h23T, rfl⟩
            · simp only [hb] at hs5
              obtain ⟨hs6, hB6, hlen6, h6_ne, h6_23⟩ := Reaches.assign_bound (w := w) (cat := cat)
                (v := pfxCnt (t + 1)) hBT hlenT (codeAt_sym_valLeaf c 6 (by decide))
                (by simp only [eval_add, eval_reg, eval_const, h23T, hnext, hb, ↓reduceIte])
                ((hpfx_le (t + 1)).trans (by omega))
              exact ⟨rgT.set 23 (pfxCnt (t + 1)), cat, hs5.trans hs6, hB6, hlen6,
                (h6_ne 24 (by decide)).trans h24T, hST.of_set (by decide),
                (h6_ne 22 (by decide)).trans h22T, h6_23 (by simp [symCvpProgram]), rfl⟩)
          (rgG.set 23 0) cat hB3 hlen3
          ⟨hSG.of_set (by decide), (h3_ne 22 (by decide)).trans h22G,
           by simpa [pfxCnt] using h3_23 (by simp [symCvpProgram]), rfl⟩
      subst ct8
      have hpre8 := hs2.trans hcntRun
      set cnt := pfxCnt (n + 2)
      rcases symCvp_branch_isLeaf c hlenW hg (codeAt_sym_valLeaf c 8 (by decide))
          (codeAt_sym_valLeaf c 9 (by decide)) rg8 cat hB8 hlen8 hS8 h8_22 with
        ⟨his, hto10⟩ | ⟨hnis, hto12⟩
      · have hs10 := Reaches.lt (w := w) (cat := cat) hB8 hlen8
          (codeAt_sym_valLeaf c 10 (by decide))
        simp only [eval_const, eval_reg, h8_23] at hs10
        by_cases hc1 : cnt = 1
        · simp only [show 0 < cnt by omega, ↓reduceIte] at hs10
          have hs11 := Reaches.lt (w := w) (cat := cat) hB8 hlen8
            (codeAt_sym_valLeaf c 11 (by decide))
          simp only [eval_reg, eval_const, h8_23, show cnt < 2 by omega, ↓reduceIte] at hs11
          exact Or.inl ⟨by dsimp only [offD]; rw [ite_eq_left his]; exact hc1, rg8,
            ((hpre8.trans hto10).trans hs10).trans hs11, hB8, hlen8, h8_22, hS8⟩
        · by_cases hpos : 0 < cnt
          · simp only [hpos, ↓reduceIte] at hs10
            have hs11 := Reaches.lt (w := w) (cat := cat) hB8 hlen8
              (codeAt_sym_valLeaf c 11 (by decide))
            simp only [eval_reg, eval_const, h8_23, show ¬ cnt < 2 by omega, ↓reduceIte] at hs11
            exact Or.inr ⟨by dsimp only [offD]; rw [ite_eq_left his]; exact hc1, rg8,
              ((hpre8.trans hto10).trans hs10).trans hs11, hB8, hlen8⟩
          · simp only [hpos, ↓reduceIte] at hs10
            exact Or.inr ⟨by dsimp only [offD]; rw [ite_eq_left his]; exact hc1, rg8,
              (hpre8.trans hto10).trans hs10, hB8, hlen8⟩
      · have hs12 := Reaches.lt (w := w) (cat := cat) hB8 hlen8
          (codeAt_sym_valLeaf c 12 (by decide))
        simp only [eval_const, eval_reg, h8_23] at hs12
        by_cases hc0 : cnt = 0
        · simp only [show ¬ 0 < cnt by omega, ↓reduceIte] at hs12
          exact Or.inl ⟨by dsimp only [offD]; rw [ite_eq_right hnis]; exact hc0, rg8,
            (hpre8.trans hto12).trans hs12, hB8, hlen8, h8_22, hS8⟩
        · simp only [show 0 < cnt by omega, ↓reduceIte] at hs12
          exact Or.inr ⟨by dsimp only [offD]; rw [ite_eq_right hnis]; exact hc0, rg8,
            (hpre8.trans hto12).trans hs12, hB8, hlen8⟩)
    rg hB hlen hS

/-- Gate-level validity predicate checked by `valCABlock` for gate `g < s`. -/
private def ValidCAAt (w : List Bool) (d s m n out g : ℕ) : Prop :=
  let offD := d + s + m + n + out + 5
  let offC := offD + s * d + s * (n + 2)
  let offA := offC + s * m * s
  if (d = 0 ∨ w.getD (offD + g * d) false = false) then
    (∀ p < m, ∀ h < s, w.getD (offC + (g * m + p) * s + h) false = false) ∧
    (∀ a < m + 1, w.getD (offA + g * (m + 1) + a) false = false)
  else
    (∀ p < m,
      ((List.range s).filter fun h => w.getD (offC + (g * m + p) * s + h) false).length ≤ 1) ∧
    (∀ p, p + 1 < m →
      (∃ h < s, w.getD (offC + (g * m + (p + 1)) * s + h) false = true) →
      ∃ h < s, w.getD (offC + (g * m + p) * s + h) false = true) ∧
    (∀ p < m, ∀ h < s, w.getD (offC + (g * m + p) * s + h) false = true →
      ∀ j < d, w.getD (offD + h * d + j) false = true →
        j + 1 < d ∧ w.getD (offD + g * d + (j + 1)) false = true) ∧
    (let deg := ((List.range m).filter fun p =>
        (List.range s).any fun h => w.getD (offC + (g * m + p) * s + h) false).length
      ∀ a < m + 1, deg < a → w.getD (offA + g * (m + 1) + a) false = false)

private theorem reaches_valCA_internal (c : ℕ) {w : List Bool} {B d s m n out g : ℕ}
    (hlenW : w.length = SymCircuitValueInstance.encodedLength d s m n out)
    (hdB : d ≤ B) (hsB : s ≤ B) (hm1B : m + 1 ≤ B) (hg : g < s)
    (hnis : ¬ (d = 0 ∨ w.getD ((d + s + m + n + out + 5) + g * d) false = false))
    (rgG : List ℕ) (ct : List Bool)
    (hBG : ∀ x ∈ rgG, x ≤ B) (hlenG : rgG.length = 30) (h22G : rgG.getD 22 0 = g)
    (hSG : SetupRegs d s m n out rgG) :
    (ValidCAAt w d s m n out g ∧ ∃ rg1,
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_valCA + 12, rgG, ct⟩ ⟨L_valCA + 38, rg1, ct⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧ rg1.getD 22 0 = g ∧ SetupRegs d s m n out rg1) ∨
    (¬ ValidCAAt w d s m n out g ∧ ∃ rg1,
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_valCA + 12, rgG, ct⟩ ⟨L_rej, rg1, ct⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30) := by
  let offD := d + s + m + n + out + 5
  let offL := offD + s * d
  let offC := offL + s * (n + 2)
  let offA := offC + s * m * s
  let slotAny (p : ℕ) : Bool :=
    (List.range s).any fun h => w.getD (offC + (g * m + p) * s + h) false
  let pfxDeg (p : ℕ) : ℕ := ((List.range p).filter slotAny).length
  let SlotOk (p : ℕ) : Prop :=
    ((List.range s).filter fun h => w.getD (offC + (g * m + p) * s + h) false).length ≤ 1 ∧
    (∀ h < s, w.getD (offC + (g * m + p) * s + h) false = true →
      ∀ j < d, w.getD (offD + h * d + j) false = true →
        j + 1 < d ∧ w.getD (offD + g * d + (j + 1)) false = true)
  obtain ⟨hs123, hB14, hlen14, h14_ne, h14_23, h14_24⟩ := symCvp_assign_pair (w := w) (cat := ct)
    (v₁ := 0) (v₂ := 0) hBG hlenG (codeAt_sym_valCA c 12 (by decide))
    (codeAt_sym_valCA c 13 (by decide)) rfl (Nat.zero_le _) rfl (Nat.zero_le _)
  let PInv (p : ℕ) (rgP : List ℕ) : Prop :=
    SetupRegs d s m n out rgP ∧ rgP.getD 22 0 = g ∧
      rgP.getD 23 0 = (if ∃ q < p, slotAny q = false then 1 else 0) ∧ rgP.getD 24 0 = pfxDeg p
  rcases Reaches.forLoop_or_rej_init (P := symCvpProgram c) (w := w) (B := B)
      (lInit := L_valCA + 14) (lHead := L_valCA + 15) (lBody := L_valCA + 16)
      (lInc := L_valCA + 33) (lExit := L_valCA + 34) (lRej := L_rej) (idxReg := 25) (bound := m)
      (lhsE := reg 25) (rhsE := reg 2) (codeAt_sym_valCA c 14 (by decide))
      (codeAt_sym_valCA c 15 (by decide)) (codeAt_sym_valCA c 33 (by decide))
      (by simp [symCvpProgram])
      (by omega) PInv
      (fun _ _ _ ⟨h1, h2, h3, h4⟩ =>
        ⟨h1.of_set (by decide), (List.getD_set_ne (by decide)).trans h2,
         (List.getD_set_ne (by decide)).trans h3, (List.getD_set_ne (by decide)).trans h4⟩)
      (fun _ _ _ h25 ⟨h1, _⟩ => by simp only [eval_reg, h25, h1.r2])
      (fun p => SlotOk p ∧ ((∃ r < p, slotAny r = false) → slotAny p = false)) ct
      (fun p hpm rgP hBP hlenP h25P hPI => by
        obtain ⟨hs16, hB17, hlen17, h17_ne, h17_26⟩ := Reaches.assign_bound (w := w) (cat := ct)
          (v := 0) hBP hlenP (codeAt_sym_valCA c 16 (by decide)) rfl (Nat.zero_le _)
        let pfxHas (h : ℕ) : Bool :=
          (List.range h).any fun h' => w.getD (offC + (g * m + p) * s + h') false
        let HBase (rgH : List ℕ) : Prop := PInv p rgH ∧ rgH.getD 25 0 = p
        have hBase_set : ∀ {r v : ℕ} {rgH : List ℕ}, 26 ≤ r → HBase rgH → HBase (rgH.set r v) :=
          fun {r _ _} hr ⟨⟨h1, h2, h3, h4⟩, h5⟩ =>
            ⟨⟨h1.of_set (by omega), (List.getD_set_ne (by omega)).trans h2,
              (List.getD_set_ne (by omega)).trans h3, (List.getD_set_ne (by omega)).trans h4⟩,
             (List.getD_set_ne (by omega)).trans h5⟩
        let HInv (h : ℕ) (rgH : List ℕ) : Prop :=
          HBase rgH ∧ rgH.getD 26 0 = if pfxHas h then 1 else 0
        let HStep (h : ℕ) : Prop :=
          w.getD (offC + (g * m + p) * s + h) false = true →
            (¬ ∃ r < p, slotAny r = false) ∧
            (∀ h'' < h, w.getD (offC + (g * m + p) * s + h'') false = false) ∧
            (∀ j < d, w.getD (offD + h * d + j) false = true →
              j + 1 < d ∧ w.getD (offD + g * d + (j + 1)) false = true)
        rcases Reaches.forLoop_or_rej_init (P := symCvpProgram c) (w := w) (B := B)
            (lInit := L_valCA + 17) (lHead := L_valCA + 18) (lBody := L_valCA + 19)
            (lInc := L_valCA + 29) (lExit := L_valCA + 30) (lRej := L_rej) (idxReg := 27)
            (bound := s) (lhsE := reg 27) (rhsE := reg 1) (codeAt_sym_valCA c 17 (by decide))
            (codeAt_sym_valCA c 18 (by decide)) (codeAt_sym_valCA c 29 (by decide))
            (by simp [symCvpProgram])
            hsB HInv
            (fun _ _ _ ⟨hb, h26⟩ => ⟨hBase_set (by decide) hb,
              (List.getD_set_ne (by decide)).trans h26⟩)
            (fun _ _ _ h27 ⟨⟨⟨hS, _⟩, _⟩, _⟩ => by simp only [eval_reg, h27, hS.r1]) HStep ct
            (fun h hhs rgH hBH hlenH h27H ⟨hBHbase, h26H⟩ => by
              have ⟨⟨hSH, h22H, h23H, _⟩, h25H⟩ := hBHbase
              have hltC : offC + (g * m + p) * s + h < w.length := by
                rw [hlenW]; simp only [SymCircuitValueInstance.encodedLength, offC, offL, offD]
                have h1 := symCvp_mul_add_lt hg hpm
                have h2 := symCvp_mul_add_lt h1 hhs
                omega
              have hs19 := Reaches.inRead (w := w) (cat := ct) hBH hlenH
                (codeAt_sym_valCA c 19 (by decide))
              have heval19 :
                  (add (add (reg 7) (mul (add (mul (reg 22) (reg 2)) (reg 25)) (reg 1)))
                    (reg 27)).eval rgH = offC + (g * m + p) * s + h := by
                simp only [eval_add, eval_mul, eval_reg, hSH.r7, h22H, hSH.r2, h25H, hSH.r1,
                  h27H, offC, offL, offD]
              rw [heval19, List.getElem?_eq_getElem hltC] at hs19
              cases hcb : w[offC + (g * m + p) * s + h]'hltC with
              | false =>
                simp only [hcb] at hs19
                have hpfxN : pfxHas (h + 1) = pfxHas h := by
                  simp [pfxHas, List.range_succ, List.getD_eq_getElem?_getD, hltC, hcb]
                exact Or.inl ⟨fun ht => by simp [List.getD_eq_getElem?_getD, hltC, hcb] at ht,
                  rgH, hs19, hBH, hlenH, h27H, hBHbase, by rw [hpfxN]; exact h26H⟩
              | true =>
                simp only [hcb] at hs19
                have hcbD : w.getD (offC + (g * m + p) * s + h) false = true := by
                  simp [List.getD_eq_getElem?_getD, hltC, hcb]
                have hs20 := Reaches.lt (w := w) (cat := ct) hBH hlenH
                  (codeAt_sym_valCA c 20 (by decide))
                simp only [eval_const, eval_reg, h23H] at hs20
                by_cases hseen : ∃ q < p, slotAny q = false
                · simp only [hseen, ↓reduceIte, Nat.zero_lt_one] at hs20
                  exact Or.inr ⟨fun hst => (hst hcbD).1 hseen, rgH, hs19.trans hs20, hBH, hlenH⟩
                · simp only [hseen, ↓reduceIte, Nat.lt_irrefl] at hs20
                  have hs21 := Reaches.lt (w := w) (cat := ct) hBH hlenH
                    (codeAt_sym_valCA c 21 (by decide))
                  simp only [eval_const, eval_reg, h26H] at hs21
                  cases hprev : pfxHas h with
                  | true =>
                    simp only [hprev, ↓reduceIte, Nat.zero_lt_one] at hs21
                    obtain ⟨h'', hh''m, hh''t⟩ := List.any_eq_true.mp hprev
                    refine Or.inr ⟨fun hst => ?_, rgH, (hs19.trans hs20).trans hs21, hBH, hlenH⟩
                    have := (hst hcbD).2.1 h'' (List.mem_range.mp hh''m)
                    rw [hh''t] at this; cases this
                  | false =>
                    simp only [hprev, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl] at hs21
                    have hprev0 : ∀ h'' < h, w.getD (offC + (g * m + p) * s + h'') false = false :=
                      fun h'' hh'' => by
                        cases hb'' : w.getD (offC + (g * m + p) * s + h'') false
                        · rfl
                        · have : pfxHas h = true :=
                            List.any_eq_true.mpr ⟨h'', List.mem_range.mpr hh'', hb''⟩
                          rw [hprev] at this; cases this
                    obtain ⟨hs22, hB23, hlen23, h23_ne, h23_26⟩ := Reaches.assign_bound (w := w)
                      (cat := ct) (v := 1) hBH hlenH (codeAt_sym_valCA c 22 (by decide)) rfl
                      (by omega)
                    let JInv (_ : ℕ) (rgJ : List ℕ) : Prop :=
                      HBase rgJ ∧ rgJ.getD 26 0 = 1 ∧ rgJ.getD 27 0 = h
                    rcases Reaches.forLoop_or_rej_init (P := symCvpProgram c) (w := w) (B := B)
                        (lInit := L_valCA + 23) (lHead := L_valCA + 24) (lBody := L_valCA + 25)
                        (lInc := L_valCA + 28) (lExit := L_valCA + 29) (lRej := L_rej)
                        (idxReg := 28) (bound := d) (lhsE := reg 28) (rhsE := reg 0)
                        (codeAt_sym_valCA c 23 (by decide)) (codeAt_sym_valCA c 24 (by decide))
                        (codeAt_sym_valCA c 28 (by decide)) (by simp [symCvpProgram]) hdB JInv
                        (fun _ _ _ ⟨hb, h26, h27⟩ =>
                          ⟨hBase_set (by decide) hb, (List.getD_set_ne (by decide)).trans h26,
                           (List.getD_set_ne (by decide)).trans h27⟩)
                        (fun _ _ _ h28 ⟨⟨⟨hS, _⟩, _⟩, _⟩ => by simp only [eval_reg, h28, hS.r0])
                        (fun j => w.getD (offD + h * d + j) false = true →
                          j + 1 < d ∧ w.getD (offD + g * d + (j + 1)) false = true) ct
                        (fun j hj rgJ hBJ hlenJ h28J ⟨⟨⟨hSJ, h22J, _⟩, _⟩, h26J, h27J⟩ => by
                          have hltJh : offD + h * d + j < w.length := by
                            rw [hlenW]; simp only [SymCircuitValueInstance.encodedLength, offD]
                            have := symCvp_mul_add_lt hhs hj; omega
                          have hs25 := Reaches.inRead (w := w) (cat := ct) hBJ hlenJ
                            (codeAt_sym_valCA c 25 (by decide))
                          have heval25 :
                              (add (add (reg 5) (mul (reg 27) (reg 0))) (reg 28)).eval rgJ =
                              offD + h * d + j := by
                            simp only [eval_add, eval_mul, eval_reg, hSJ.r5, h27J, hSJ.r0, h28J,
                              offD]
                          rw [heval25, List.getElem?_eq_getElem hltJh] at hs25
                          cases hbj : w[offD + h * d + j]'hltJh with
                          | false =>
                            simp only [hbj] at hs25
                            exact Or.inl ⟨fun ht => by
                              simp [List.getD_eq_getElem?_getD, hltJh, hbj] at ht,
                              rgJ, hs25, hBJ, hlenJ, h28J, ⟨⟨hSJ, h22J, ‹_›⟩, ‹_›⟩, h26J, h27J⟩
                          | true =>
                            simp only [hbj] at hs25
                            have hs26 := Reaches.lt (w := w) (cat := ct) hBJ hlenJ
                              (codeAt_sym_valCA c 26 (by decide))
                            simp only [eval_add, eval_reg, eval_const, h28J, hSJ.r0] at hs26
                            by_cases hj1 : j + 1 < d
                            · simp only [hj1, ↓reduceIte] at hs26
                              have hltJg : offD + g * d + (j + 1) < w.length := by
                                rw [hlenW]; simp only [SymCircuitValueInstance.encodedLength, offD]
                                have := symCvp_mul_add_lt hg hj1; omega
                              have hs27 := Reaches.inRead (w := w) (cat := ct) hBJ hlenJ
                                (codeAt_sym_valCA c 27 (by decide))
                              have heval27 :
                                  (add (add (reg 5) (mul (reg 22) (reg 0)))
                                    (add (reg 28) (const 1))).eval rgJ =
                                  offD + g * d + (j + 1) := by
                                simp only [eval_add, eval_mul, eval_reg, eval_const, hSJ.r5, h22J,
                                  hSJ.r0, h28J, offD]
                              rw [heval27, List.getElem?_eq_getElem hltJg] at hs27
                              cases hbg : w[offD + g * d + (j + 1)]'hltJg with
                              | true =>
                                simp only [hbg] at hs27
                                exact Or.inl ⟨fun _ => ⟨hj1, by
                                  simp [List.getD_eq_getElem?_getD, hltJg, hbg]⟩,
                                  rgJ, (hs25.trans hs26).trans hs27, hBJ, hlenJ, h28J,
                                  ⟨⟨hSJ, h22J, ‹_›⟩, ‹_›⟩, h26J, h27J⟩
                              | false =>
                                simp only [hbg] at hs27
                                refine Or.inr ⟨fun hok => ?_, rgJ, (hs25.trans hs26).trans hs27,
                                  hBJ, hlenJ⟩
                                have h2 := (hok (by
                                  simp [List.getD_eq_getElem?_getD, hltJh, hbj])).2
                                simp [List.getD_eq_getElem?_getD, hltJg, hbg] at h2
                            · simp only [hj1, ↓reduceIte] at hs26
                              exact Or.inr ⟨fun hok => hj1 (hok (by
                                simp [List.getD_eq_getElem?_getD, hltJh, hbj])).1,
                                rgJ, hs25.trans hs26, hBJ, hlenJ⟩)
                        (rgH.set 26 1) hB23 hlen23
                        ⟨hBase_set (by decide) hBHbase, h23_26 (by simp [symCvpProgram]),
                         (h23_ne 27 (by decide)).trans h27H⟩ with
                      ⟨hDep, rg29, hrun29, hB29, hlen29, hBase29, h29_26, h29_27⟩ |
                      ⟨hnDep, rgR, hrunR, hBR, hlenR⟩
                    · have hpfxN : pfxHas (h + 1) = true := by
                        simp [-List.getD_eq_getElem?_getD, pfxHas, List.range_succ, hcbD]
                      exact Or.inl ⟨fun _ => ⟨hseen, hprev0, hDep⟩, rg29,
                        (((hs19.trans hs20).trans hs21).trans hs22).trans hrun29, hB29, hlen29,
                        h29_27, hBase29, by rw [hpfxN]; exact h29_26⟩
                    · exact Or.inr ⟨fun hst => hnDep (hst hcbD).2.2, rgR,
                        (((hs19.trans hs20).trans hs21).trans hs22).trans hrunR, hBR, hlenR⟩)
            (rgP.set 26 0) hB17 hlen17
            ⟨hBase_set (by decide) ⟨hPI, h25P⟩,
             by simpa only [pfxHas, List.range_zero, List.any_nil, Bool.false_eq_true, ↓reduceIte]
               using h17_26 (by simp [symCvpProgram])⟩ with
          ⟨hAllH, rg30, hrun30, hB30, hlen30, ⟨⟨hS30, h22_30, h23_30, h24_30⟩, h25_30⟩, h30_26⟩ |
          ⟨hnAllH, rgR, hrunR, hBR, hlenR⟩
        · have hSlotOk_p : SlotOk p ∧ ((∃ r < p, slotAny r = false) → slotAny p = false) := by
            refine ⟨⟨length_filter_range_le_one_iff.mpr fun a ha b hb hta htb => ?_,
                fun h hh htr => (hAllH h hh htr).2.2⟩, fun hex => ?_⟩
            · rcases lt_trichotomy a b with hlt | rfl | hgt
              · have := (hAllH b hb htb).2.1 a hlt; rw [hta] at this; cases this
              · rfl
              · have := (hAllH a ha hta).2.1 b hgt; rw [htb] at this; cases this
            · cases hsa : slotAny p with
              | false => rfl
              | true =>
                obtain ⟨h, hh, htr⟩ := List.any_eq_true.mp hsa
                exact absurd hex (hAllH h (List.mem_range.mp hh) htr).1
          have hs30 := Reaches.lt (w := w) (cat := ct) hB30 hlen30
            (codeAt_sym_valCA c 30 (by decide))
          change rg30.getD 26 0 = if slotAny p then 1 else 0 at h30_26
          simp only [eval_const, eval_reg, h30_26] at hs30
          have hpfxN : pfxDeg (p + 1) = pfxDeg p + if slotAny p then 1 else 0 := by
            simp only [pfxDeg, List.range_succ, List.filter_append, List.length_append]
            cases h : slotAny p <;> simp [h]
          have hpfx_le : pfxDeg (p + 1) ≤ m := by
            have h1 : pfxDeg (p + 1) ≤ (List.range (p + 1)).length := List.length_filter_le ..
            rw [List.length_range] at h1; omega
          have hseenN : (∃ q < p + 1, slotAny q = false) ↔
              ((∃ q < p, slotAny q = false) ∨ slotAny p = false) :=
            ⟨fun ⟨q, hq, hqf⟩ => (lt_or_eq_of_le (Nat.lt_succ_iff.mp hq)).elim
              (fun h => Or.inl ⟨q, h, hqf⟩) (fun h => Or.inr (h ▸ hqf)),
             fun h => h.elim (fun ⟨q, hq, hqf⟩ => ⟨q, by omega, hqf⟩)
              (fun hpf => ⟨p, Nat.lt_succ_self p, hpf⟩)⟩
          cases hsa : slotAny p with
          | false =>
            simp only [hsa, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl] at hs30
            obtain ⟨hs31, hB33, hlen33, h33_ne, h33_23⟩ := Reaches.assign_bound (w := w) (cat := ct)
              (v := 1) hB30 hlen30 (codeAt_sym_valCA c 31 (by decide)) rfl (by omega)
            have hex : ∃ q < p + 1, slotAny q = false := ⟨p, Nat.lt_succ_self p, hsa⟩
            exact Or.inl ⟨hsa ▸ hSlotOk_p, rg30.set 23 1,
              ((hs16.trans hrun30).trans hs30).trans hs31, hB33, hlen33,
              (h33_ne 25 (by decide)).trans h25_30, hS30.of_set (by decide),
              (h33_ne 22 (by decide)).trans h22_30,
              by rw [h33_23 (by simp [symCvpProgram])]; simp only [hex, ↓reduceIte],
              (h33_ne 24 (by decide)).trans (by rw [h24_30, hpfxN, hsa]; simp)⟩
          | true =>
            simp only [hsa, ↓reduceIte, Nat.zero_lt_one] at hs30
            obtain ⟨hs32, hB33, hlen33, h33_ne, h33_24⟩ := Reaches.assign_bound (w := w) (cat := ct)
              (v := pfxDeg (p + 1)) hB30 hlen30 (codeAt_sym_valCA c 32 (by decide))
              (by simp only [eval_add, eval_reg, eval_const, h24_30, hpfxN, hsa, ↓reduceIte])
              (by omega)
            have hiff : (∃ q < p + 1, slotAny q = false) ↔ (∃ q < p, slotAny q = false) := by
              rw [hseenN]; simp [hsa]
            exact Or.inl ⟨hsa ▸ hSlotOk_p, rg30.set 24 (pfxDeg (p + 1)),
              ((hs16.trans hrun30).trans hs30).trans hs32, hB33, hlen33,
              (h33_ne 25 (by decide)).trans h25_30, hS30.of_set (by decide),
              (h33_ne 22 (by decide)).trans h22_30,
              (h33_ne 23 (by decide)).trans (by rw [h23_30]; exact if_congr hiff.symm rfl rfl),
              h33_24 (by simp [symCvpProgram])⟩
        · refine Or.inr ⟨fun ⟨⟨huniq, hdep⟩, hpref⟩ => hnAllH fun h hh htr => ?_, rgR,
            hs16.trans hrunR, hBR, hlenR⟩
          refine ⟨fun hex => ?_, fun h'' hh'' => ?_, hdep h hh htr⟩
          · have hsaf := hpref hex
            have hsat : slotAny p = true := List.any_eq_true.mpr ⟨h, List.mem_range.mpr hh, htr⟩
            rw [hsaf] at hsat; cases hsat
          · cases hb'' : w.getD (offC + (g * m + p) * s + h'') false
            · rfl
            · have := length_filter_range_le_one_iff.mp huniq h'' (by omega) h hh hb'' htr
              omega)
      ((rgG.set 23 0).set 24 0) hB14 hlen14
      ⟨hSG.of_eq (k := 23) (by decide) fun i hi => h14_ne i (by omega) (by omega),
       (h14_ne 22 (by decide) (by decide)).trans h22G,
       by simpa only [Nat.not_lt_zero, false_and, exists_false, ↓reduceIte] using
         h14_23 (by decide) (by decide),
       by simpa only [pfxDeg, List.range_zero, List.filter_nil, List.length_nil] using
         h14_24 (by decide)⟩ with
    ⟨hAllSlots, rg34, hrun34, hB34, hlen34, hS34, h34_22, _, h34_24⟩ |
    ⟨hnAllSlots, rgR, hrunR, hBR, hlenR⟩
  · have hdeg_le : pfxDeg m ≤ m := (List.length_filter_le ..).trans (by simp)
    obtain ⟨hs34, hB35, hlen35, h35_ne, h35_25⟩ := Reaches.assign_bound (w := w) (cat := ct)
      (v := pfxDeg m + 1) hB34 hlen34 (codeAt_sym_valCA c 34 (by decide))
      (by simp only [eval_add, eval_reg, eval_const, h34_24]) (by omega)
    rcases Reaches.forLoop_or_rej (P := symCvpProgram c) (w := w) (B := B)
        (lHead := L_valCA + 35) (lBody := L_valCA + 36) (lInc := L_valCA + 37)
        (lExit := L_valCA + 38) (lRej := L_rej) (idxReg := 25) (bound := m + 1)
        (k := pfxDeg m + 1) (lhsE := reg 25) (rhsE := add (reg 2) (const 1))
        (codeAt_sym_valCA c 35 (by decide)) (codeAt_sym_valCA c 37 (by decide))
        (by simp [symCvpProgram]) hm1B
        (by omega) (fun _ rgA => SetupRegs d s m n out rgA ∧ rgA.getD 22 0 = g)
        (fun _ _ _ _ ⟨h1, h2⟩ => ⟨h1.of_set (by decide), (List.getD_set_ne (by decide)).trans h2⟩)
        (fun _ _ _ _ h25 ⟨h1, _⟩ => by simp only [eval_reg, eval_add, eval_const, h25, h1.r2])
        (fun a => w.getD (offA + g * (m + 1) + a) false = false) ct
        (fun a _ halt rgA hBA hlenA h25A ⟨hSA, h22A⟩ => by
          have hltA : offA + g * (m + 1) + a < w.length := by
            rw [hlenW]; simp only [SymCircuitValueInstance.encodedLength, offA, offC, offL, offD]
            have := symCvp_mul_add_lt hg halt; omega
          have hs36 := Reaches.inRead (w := w) (cat := ct) hBA hlenA
            (codeAt_sym_valCA c 36 (by decide))
          have heval36 :
              (add (add (reg 8) (mul (reg 22) (add (reg 2) (const 1)))) (reg 25)).eval rgA =
              offA + g * (m + 1) + a := by
            simp only [eval_add, eval_mul, eval_reg, eval_const, hSA.r8, h22A, hSA.r2, h25A,
              offA, offC, offL, offD]
          rw [heval36, List.getElem?_eq_getElem hltA] at hs36
          cases hab : w[offA + g * (m + 1) + a]'hltA with
          | false =>
            simp only [hab] at hs36
            exact Or.inl ⟨by simp [List.getD_eq_getElem?_getD, hltA, hab], rgA, hs36, hBA, hlenA,
              h25A, hSA, h22A⟩
          | true =>
            simp only [hab] at hs36
            exact Or.inr ⟨by simp [List.getD_eq_getElem?_getD, hltA, hab], rgA, hs36, hBA, hlenA⟩)
        (rg34.set 25 (pfxDeg m + 1)) hB35 hlen35 (h35_25 (by simp [symCvpProgram]))
        ⟨hS34.of_set (by decide), (h35_ne 22 (by decide)).trans h34_22⟩ with
      ⟨hAcc, rg38, hrun38, hB38, hlen38, hS38, h38_22⟩ | ⟨hnAcc, rgR, hrunR, hBR, hlenR⟩
    · refine Or.inl ⟨?_, rg38, ((hs123.trans hrun34).trans hs34).trans hrun38, hB38, hlen38,
        h38_22, hS38⟩
      simp only [ValidCAAt, hnis, ↓reduceIte]
      refine ⟨fun p hp => (hAllSlots p hp).1.1, fun p hp ⟨h, hh, htr⟩ => ?_,
        fun p hp => (hAllSlots p hp).1.2,
        fun a ha hgt => hAcc a (by change pfxDeg m < a at hgt; omega) ha⟩
      by_contra hnone
      have hsaf : slotAny p = false := by
        cases hsa : slotAny p with
        | false => rfl
        | true =>
          obtain ⟨h0, hh0, ht0⟩ := List.any_eq_true.mp hsa
          exact absurd ⟨h0, List.mem_range.mp hh0, ht0⟩ hnone
      have hnextf := (hAllSlots (p + 1) hp).2 ⟨p, Nat.lt_succ_self p, hsaf⟩
      have hnextt : slotAny (p + 1) = true := List.any_eq_true.mpr ⟨h, List.mem_range.mpr hh, htr⟩
      rw [hnextf] at hnextt; cases hnextt
    · refine Or.inr ⟨fun hV => hnAcc fun a h1 h2 => ?_, rgR,
        ((hs123.trans hrun34).trans hs34).trans hrunR, hBR, hlenR⟩
      simp only [ValidCAAt, hnis, ↓reduceIte] at hV
      exact hV.2.2.2 a h2 (by change pfxDeg m < a; omega)
  · refine Or.inr ⟨fun hV => hnAllSlots fun q hqm => ?_, rgR, hs123.trans hrunR, hBR, hlenR⟩
    simp only [ValidCAAt, hnis, ↓reduceIte] at hV
    refine ⟨⟨hV.1 q hqm, hV.2.2.1 q hqm⟩, fun ⟨r, hrq, hrf⟩ => ?_⟩
    have hdown : ∀ k, r + k < m → slotAny (r + k) = false := by
      intro k
      induction k with
      | zero => intro _; simpa using hrf
      | succ k ihk =>
        intro hlt
        cases hsa : slotAny (r + (k + 1)) with
        | false => rfl
        | true =>
          obtain ⟨h, hh, htr⟩ := List.any_eq_true.mp hsa
          obtain ⟨h', hh', ht'⟩ := hV.2.1 (r + k) (by omega) ⟨h, List.mem_range.mp hh, htr⟩
          have : slotAny (r + k) = true := List.any_eq_true.mpr ⟨h', List.mem_range.mpr hh', ht'⟩
          rw [ihk (by omega)] at this; cases this
    have := hdown (q - r) (by omega)
    rwa [Nat.add_sub_cancel' hrq.le] at this

private theorem reaches_valCA (c : ℕ) {w : List Bool} {B d s m n out : ℕ}
    (hlenW : w.length = SymCircuitValueInstance.encodedLength d s m n out)
    (hdB : d ≤ B) (hsB : s ≤ B) (hm1B : m + 1 ≤ B) (hmsB : m * s ≤ B)
    (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hS : SetupRegs d s m n out rg) :
    ((∀ g < s, ValidCAAt w d s m n out g) ∧ ∃ rg',
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_valCA, rg, cat⟩ ⟨L_kSetup, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧ SetupRegs d s m n out rg') ∨
    ((¬ ∀ g < s, ValidCAAt w d s m n out g) ∧ ∃ rg',
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_valCA, rg, cat⟩ ⟨L_rej, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30) := by
  let offD := d + s + m + n + out + 5
  let offL := offD + s * d
  let offC := offL + s * (n + 2)
  let offA := offC + s * m * s
  exact Reaches.forLoop_or_rej_init (P := symCvpProgram c) (w := w) (B := B)
    (lInit := L_valCA) (lHead := L_valCA + 1) (lBody := L_valCA + 2)
    (lInc := L_valCA + 38) (lExit := L_kSetup) (lRej := L_rej) (idxReg := 22) (bound := s)
    (lhsE := reg 22) (rhsE := reg 1) (codeAt_sym_valCA c 0 (by decide))
    (codeAt_sym_valCA c 1 (by decide)) (codeAt_sym_valCA c 38 (by decide))
    (by simp [symCvpProgram]) hsB
    (fun _ => SetupRegs d s m n out) (fun _ _ _ h => h.of_set (by decide))
    (fun _ _ _ h22 hS' => by simp only [eval_reg, h22, hS'.r1])
    (ValidCAAt w d s m n out) cat
    (fun g hg rgG hBG hlenG h22G hSG => by
      rcases symCvp_branch_isLeaf c hlenW hg (codeAt_sym_valCA c 2 (by decide))
          (codeAt_sym_valCA c 3 (by decide)) rgG cat hBG hlenG hSG h22G with
        ⟨his, hto4⟩ | ⟨hnis, hpre12⟩
      · have hVeq : ValidCAAt w d s m n out g ↔
            (∀ idx < m * s, w.getD (offC + g * m * s + idx) false = false) ∧
            (∀ a < m + 1, w.getD (offA + g * (m + 1) + a) false = false) := by
          dsimp only [ValidCAAt]
          rw [ite_eq_left_iff.mpr (fun h => absurd his h)]
          refine and_congr ⟨fun h0 idx hidx => ?_, fun h0 p hp h hh => ?_⟩ Iff.rfl
          · have hspos : 0 < s := by omega
            have hmpos : 0 < m := by
              by_contra h; have : m = 0 := by omega
              simp [this] at hidx
            have hp : idx / s < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
            have hh : idx % s < s := Nat.mod_lt _ hspos
            have heq : offC + (g * m + idx / s) * s + idx % s = offC + g * m * s + idx := by
              have := Nat.div_add_mod idx s; rw [Nat.mul_comm] at this; ring_nf; omega
            rw [← heq]; exact h0 _ hp _ hh
          · have hidx : p * s + h < m * s := by nlinarith
            have heq : offC + (g * m + p) * s + h = offC + g * m * s + (p * s + h) := by ring
            rw [heq]; exact h0 _ hidx
        have hzeroLoop : ∀ {l0 lExit bnd base : ℕ} {bndE addrE : Expr},
            (symCvpProgram c).instr l0 = .assign 23 (const 0) (l0 + 1) →
            (symCvpProgram c).instr (l0 + 1) = .lt (reg 23) bndE (l0 + 2) lExit →
            (symCvpProgram c).instr (l0 + 2) = .inRead addrE L_rej (l0 + 3) L_rej →
            (symCvpProgram c).instr (l0 + 3) = .assign 23 (add (reg 23) (const 1)) (l0 + 1) →
            bnd ≤ B → (∀ i < bnd, base + i < w.length) →
            (∀ rg', SetupRegs d s m n out rg' → rg'.getD 22 0 = g → bndE.eval rg' = bnd) →
            (∀ rg' i, SetupRegs d s m n out rg' → rg'.getD 22 0 = g → rg'.getD 23 0 = i →
              addrE.eval rg' = base + i) →
            ∀ rg0, (∀ x ∈ rg0, x ≤ B) → rg0.length = 30 →
              SetupRegs d s m n out rg0 → rg0.getD 22 0 = g →
            ((∀ i < bnd, w.getD (base + i) false = false) ∧ ∃ rg1,
                (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
                  ⟨l0, rg0, cat⟩ ⟨lExit, rg1, cat⟩ ∧
                (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧
                SetupRegs d s m n out rg1 ∧ rg1.getD 22 0 = g) ∨
            ((¬ ∀ i < bnd, w.getD (base + i) false = false) ∧ ∃ rgR,
                (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
                  ⟨l0, rg0, cat⟩ ⟨L_rej, rgR, cat⟩ ∧
                (∀ x ∈ rgR, x ≤ B) ∧ rgR.length = 30) := by
          intro l0 lExit bnd base bndE addrE hi0 hi1 hi2 hi3 hbB hltA hbEv haEv rg0 hB0 hlen0
            hS0 h220
          exact Reaches.forLoop_or_rej_init (P := symCvpProgram c) (w := w) (B := B)
            (lInit := l0) (lHead := l0 + 1) (lBody := l0 + 2) (lInc := l0 + 3) (lExit := lExit)
            (lRej := L_rej) (idxReg := 23) (bound := bnd) (lhsE := reg 23) (rhsE := bndE)
            hi0 hi1 hi3 (by simp [symCvpProgram]) hbB
            (fun _ rg' => SetupRegs d s m n out rg' ∧ rg'.getD 22 0 = g)
            (fun _ _ _ ⟨h1, h2⟩ => ⟨h1.of_set (by decide), (List.getD_set_ne (by decide)).trans h2⟩)
            (fun _ _ rg' h23 ⟨h1, h2⟩ => by simp only [eval_reg, h23, hbEv rg' h1 h2])
            (fun i => w.getD (base + i) false = false) cat
            (fun i hi rgI hBI hlenI h23I ⟨hSI, h22I⟩ => by
              have hltW := hltA i hi
              have hs := Reaches.inRead (w := w) (cat := cat) hBI hlenI hi2
              rw [haEv rgI i hSI h22I h23I, List.getElem?_eq_getElem hltW] at hs
              cases hb : w[base + i]'hltW with
              | false =>
                simp only [hb] at hs
                exact Or.inl ⟨by simp [List.getD_eq_getElem?_getD, hltW, hb], rgI, hs, hBI, hlenI,
                  h23I, hSI, h22I⟩
              | true =>
                simp only [hb] at hs
                exact Or.inr ⟨by simp [List.getD_eq_getElem?_getD, hltW, hb], rgI, hs, hBI, hlenI⟩)
            rg0 hB0 hlen0 ⟨hS0, h220⟩
        rcases hzeroLoop (l0 := L_valCA + 4) (lExit := L_valCA + 8) (bnd := m * s)
            (base := offC + g * m * s) (codeAt_sym_valCA c 4 (by decide))
            (codeAt_sym_valCA c 5 (by decide)) (codeAt_sym_valCA c 6 (by decide))
            (codeAt_sym_valCA c 7 (by decide)) hmsB
            (fun idx hidx => by
              rw [hlenW]; simp only [SymCircuitValueInstance.encodedLength, offC, offL, offD]
              have : g * (m * s) + idx < s * (m * s) := symCvp_mul_add_lt hg hidx; linarith)
            (fun rg' h1 _ => by simp only [eval_mul, eval_reg, h1.r2, h1.r1])
            (fun rg' i h1 h22 h23 => by
              simp only [eval_add, eval_mul, eval_reg, h1.r7, h22, h1.r2, h1.r1, h23, offC, offL,
                offD])
            rgG hBG hlenG hSG h22G with
          ⟨hCh0, rg8, hrun8, hB8, hlen8, hS8, h228⟩ | ⟨hnCh0, rgR, hrunR, hBR, hlenR⟩
        · rcases hzeroLoop (l0 := L_valCA + 8) (lExit := L_valCA + 38) (bnd := m + 1)
              (base := offA + g * (m + 1)) (codeAt_sym_valCA c 8 (by decide))
              (codeAt_sym_valCA c 9 (by decide)) (codeAt_sym_valCA c 10 (by decide))
              (codeAt_sym_valCA c 11 (by decide)) hm1B
              (fun a ha => by
                rw [hlenW]
                simp only [SymCircuitValueInstance.encodedLength, offA, offC, offL, offD]
                have := symCvp_mul_add_lt hg ha; omega)
              (fun rg' h1 _ => by simp only [eval_add, eval_reg, eval_const, h1.r2])
              (fun rg' a h1 h22 h23 => by
                simp only [eval_add, eval_mul, eval_reg, eval_const, h1.r8, h22, h1.r2, h23, offA,
                  offC, offL, offD])
              rg8 hB8 hlen8 hS8 h228 with
            ⟨hAcc0, rgE, hrunE, hBE, hlenE, hSE, h22E⟩ | ⟨hnAcc0, rgR, hrunR, hBR, hlenR⟩
          · exact Or.inl ⟨hVeq.mpr ⟨hCh0, hAcc0⟩, rgE, (hto4.trans hrun8).trans hrunE, hBE, hlenE,
              h22E, hSE⟩
          · exact Or.inr ⟨fun h => hnAcc0 (hVeq.mp h).2, rgR, (hto4.trans hrun8).trans hrunR, hBR,
              hlenR⟩
        · exact Or.inr ⟨fun h => hnCh0 (hVeq.mp h).1, rgR, hto4.trans hrunR, hBR, hlenR⟩
      · rcases reaches_valCA_internal c hlenW hdB hsB hm1B hg hnis rgG cat hBG hlenG h22G hSG with
          ⟨hOk, rg38, hrun38, hB38, hlen38, h2238, hS38⟩ | ⟨hnOk, rgR, hrunR, hBR, hlenR⟩
        · exact Or.inl ⟨hOk, rg38, hpre12.trans hrun38, hB38, hlen38, h2238, hS38⟩
        · exact Or.inr ⟨hnOk, rgR, hpre12.trans hrunR, hBR, hlenR⟩)
    rg hB hlen hS

/-- `kSetupBlock`: computes `r11 = Nat.log 2 m + 1`, `r12 = 2 ^ (Nat.log 2 m + 1)`, preserving
`r0..r10`. -/
private theorem reaches_kSetup (c : ℕ) {w : List Bool} {B d s m n out : ℕ}
    (hkB : Nat.log 2 m + 1 ≤ B) (h2kB : 2 ^ (Nat.log 2 m + 1) ≤ B)
    (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hS : SetupRegs d s m n out rg) :
    ∃ rg', (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
        ⟨L_kSetup, rg, cat⟩ ⟨L_driver, rg', cat⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧ SetupRegs d s m n out rg' ∧
      rg'.getD 11 0 = Nat.log 2 m + 1 ∧ rg'.getD 12 0 = 2 ^ (Nat.log 2 m + 1) := by
  have h2B : 2 ≤ B :=
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le _))).trans h2kB
  obtain ⟨hs01, hB2, hlen2, h2_ne, h2_11, h2_12⟩ := symCvp_assign_pair (w := w) (cat := cat)
    (v₁ := 1) (v₂ := 2) hB hlen (codeAt_sym_kSetup c 0 (by decide))
    (codeAt_sym_kSetup c 1 (by decide)) rfl (by omega) rfl h2B
  obtain ⟨rg', htail, hB', hlen', hpres', h11', h12'⟩ := reaches_pow2_loop c
    (targetReg := 2) (cntReg := 11) (powReg := 12) (val := m) (baseCnt := 1) (steps := Nat.log 2 m)
    (codeAt_sym_kSetup c 2 (by decide)) (codeAt_sym_kSetup c 3 (by decide))
    (codeAt_sym_kSetup c 4 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun j hj => by
      have hmne : m ≠ 0 := by rintro rfl; simp at hj
      nat_log)
    (Nat.lt_pow_succ_log_self (by decide) m) (by omega) h2kB
    ((rg.set 11 1).set 12 2) cat hB2 hlen2
    ((h2_ne 2 (by decide) (by decide)).trans hS.r2) (h2_11 (by decide) (by decide))
    (h2_12 (by decide))
  exact ⟨rg', hs01.trans htail, hB', hlen',
    hS.of_eq le_rfl fun i hi =>
      (hpres' i (by omega) (by omega)).trans (h2_ne i (by omega) (by omega)),
    by rw [Nat.add_comm] at h11'; exact h11', h12'⟩

/-! ### Section 6: Atomic layer operations (`applyLeaves`, `bumpTbl`, `addChildSums`) -/

/-- Immutable registers `r0..r12` during catalytic evaluation of a `SymCircuitValueInstance`. -/
private structure EvalRegs (I : SymCircuitValueInstance) (rg : List ℕ) : Prop where
  setup : SetupRegs I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn I.circuit.numInputs
    I.outGate.val rg
  r11 : rg.getD 11 0 = (Nat.log 2 I.circuit.maxFanIn + 1)
  r12 : rg.getD 12 0 = 2 ^ (Nat.log 2 I.circuit.maxFanIn + 1)

private theorem EvalRegs.of_eq {I : SymCircuitValueInstance} {k : ℕ} {rg rg' : List ℕ}
    (hk : 13 ≤ k) (heq : ∀ i < k, rg'.getD i 0 = rg.getD i 0) (h : EvalRegs I rg) :
    EvalRegs I rg' where
  setup := h.setup.of_eq (by omega) heq
  r11 := (heq 11 (by omega)).trans h.r11
  r12 := (heq 12 (by omega)).trans h.r12

private def GateLoopInv (I : SymCircuitValueInstance) (L : ℕ) (sgn : Bool) (rg : List ℕ) : Prop :=
  EvalRegs I rg ∧ rg.getD 19 0 = L ∧ rg.getD 20 0 = (if sgn then 1 else 0)

private theorem symCvp_gateForLoop (c : ℕ) (I : SymCircuitValueInstance)
    {B L lInit lInc lExit : ℕ} (hsB : I.circuit.numGates ≤ B) (sgn : Bool)
    (hInit : (symCvpProgram c).instr lInit = .assign 22 (const 0) (lInit + 1))
    (hHead : (symCvpProgram c).instr (lInit + 1) = .lt (reg 22) (reg 1) (lInit + 2) lExit)
    (hInc : (symCvpProgram c).instr lInc = .assign 22 (add (reg 22) (const 1)) (lInit + 1))
    (rg : List ℕ) (cat : List Bool)
    (BankInv : ℕ → LayerBankState I.circuit.maxDepth I.circuit.numGates
      (2 ^ (Nat.log 2 I.circuit.maxFanIn + 1)) → Prop)
    (hBank0 : BankInv 0 (decodeBanks I.circuit.maxDepth I.circuit.numGates
      (Nat.log 2 I.circuit.maxFanIn + 1) cat))
    (hbody : ∀ g < I.circuit.numGates, ∀ rgG ct,
      (∀ x ∈ rgG, x ≤ B) → rgG.length = 30 → rgG.getD 22 0 = g →
      (∀ i < 22, rgG.getD i 0 = rg.getD i 0) →
      EvalRegs I rgG → rgG.getD 19 0 = L → rgG.getD 20 0 = (if sgn then 1 else 0) →
      ct.length = cat.length →
      BankInv g (decodeBanks I.circuit.maxDepth I.circuit.numGates
        (Nat.log 2 I.circuit.maxFanIn + 1) ct) →
      (∀ idx, flatBitCount I.circuit.maxDepth I.circuit.numGates
        (Nat.log 2 I.circuit.maxFanIn + 1) ≤ idx → ct.getD idx false = cat.getD idx false) →
      ∃ rg1 ct1,
        (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨lInit + 2, rgG, ct⟩ ⟨lInc, rg1, ct1⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧
        (∀ i ≤ 22, rg1.getD i 0 = rgG.getD i 0) ∧
        ct1.length = cat.length ∧
        BankInv (g + 1) (decodeBanks I.circuit.maxDepth I.circuit.numGates
          (Nat.log 2 I.circuit.maxFanIn + 1) ct1) ∧
        (∀ idx, flatBitCount I.circuit.maxDepth I.circuit.numGates
          (Nat.log 2 I.circuit.maxFanIn + 1) ≤ idx → ct1.getD idx false = cat.getD idx false))
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30)
    (hE : EvalRegs I rg) (h19 : rg.getD 19 0 = L) (h20 : rg.getD 20 0 = if sgn then 1 else 0) :
    ∃ rg' cat',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lInit, rg, cat⟩ ⟨lExit, rg', cat'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
      (∀ i < 22, rg'.getD i 0 = rg.getD i 0) ∧
      cat'.length = cat.length ∧
      BankInv I.circuit.numGates (decodeBanks I.circuit.maxDepth I.circuit.numGates
        (Nat.log 2 I.circuit.maxFanIn + 1) cat') ∧
      (∀ idx, flatBitCount I.circuit.maxDepth I.circuit.numGates
        (Nat.log 2 I.circuit.maxFanIn + 1) ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  let Inv (g : ℕ) (rgG : List ℕ) (ct : List Bool) : Prop :=
    (∀ i < 22, rgG.getD i 0 = rg.getD i 0) ∧ ct.length = cat.length ∧
      BankInv g (decodeBanks I.circuit.maxDepth I.circuit.numGates
        (Nat.log 2 I.circuit.maxFanIn + 1) ct) ∧
      (∀ idx, flatBitCount I.circuit.maxDepth I.circuit.numGates
        (Nat.log 2 I.circuit.maxFanIn + 1) ≤ idx → ct.getD idx false = cat.getD idx false)
  exact Reaches.forLoop_init (P := symCvpProgram c) (w := I.encode) (B := B)
    (lInit := lInit) (lHead := lInit + 1) (lBody := lInit + 2) (lInc := lInc) (lExit := lExit)
    (idxReg := 22) (bound := I.circuit.numGates) (boundE := reg 1) hInit hHead hInc
    (by simp [symCvpProgram])
    hsB Inv
    (fun _ _ _ _ ⟨hlt, hcl, hbi, hoth⟩ =>
      ⟨fun i hi => (List.getD_set_ne (by omega)).trans (hlt i hi), hcl, hbi, hoth⟩)
    (fun _ _ _ _ hI => (hI.1 1 (by omega)).trans hE.setup.r1)
    (fun g hg rgG ct hBG hlenG h22G ⟨hlt, hcl, hbi, hoth⟩ => by
      obtain ⟨rg1, ct1, hrun, hB1, hlen1, hle22, hcl1, hbi1, hoth1⟩ :=
        hbody g hg rgG ct hBG hlenG h22G hlt (hE.of_eq (by omega) hlt)
          ((hlt 19 (by omega)).trans h19) ((hlt 20 (by omega)).trans h20) hcl hbi hoth
      exact ⟨rg1, ct1, hrun, hB1, hlen1, (hle22 22 le_rfl).trans h22G,
        fun i hi => (hle22 i (by omega)).trans (hlt i hi), hcl1, hbi1, hoth1⟩)
    rg cat hB hlen ⟨fun _ _ => rfl, rfl, hBank0, fun _ _ => rfl⟩

/-- Active internal-gate guard (`2..4`) shared by `bumpTbl`, `addChildSums`, and `accumLookup`:
jumps to `base + 5` iff `1 ≤ gateDepth g ∧ gateDepth g ≤ L`, else jumps to `lSkip`. -/
private theorem reaches_activeGateGuard (c : ℕ) (I : SymCircuitValueInstance)
    {B base lSkip L g : ℕ} (hcode0 : (symCvpProgram c).instr (base + 2) =
      .inRead (add (reg 5) (mul (reg 22) (reg 0))) (base + 3) lSkip lSkip)
    (hcode1 : (symCvpProgram c).instr (base + 3) = .lt (reg 19) (reg 0) (base + 4) (base + 5))
    (hcode2 : (symCvpProgram c).instr (base + 4) =
      .inRead (add (add (reg 5) (mul (reg 22) (reg 0))) (reg 19)) lSkip (base + 5) lSkip)
    (hLpos : 1 ≤ L) (hLle : L ≤ I.circuit.maxDepth)
    (hg : g < I.circuit.numGates) (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hE : EvalRegs I rg)
    (h19 : rg.getD 19 0 = L) (h22 : rg.getD 22 0 = g) :
    (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
      ⟨base + 2, rg, cat⟩
      ⟨if 1 ≤ I.circuit.gateDepth ⟨g, hg⟩ ∧ I.circuit.gateDepth ⟨g, hg⟩ ≤ L
        then base + 5 else lSkip, rg, cat⟩ := by
  have hs2 := Reaches.inRead (w := I.encode) (cat := cat) hB hlen hcode0
  have hd0 := I.getElem?_encode_depth hg (show 0 < I.circuit.maxDepth by omega)
  simp only [Nat.add_zero] at hd0
  simp only [eval_add, eval_mul, eval_reg, hE.setup.r5, h22, hE.setup.r0, hd0] at hs2
  by_cases hg1 : 1 ≤ I.circuit.gateDepth ⟨g, hg⟩
  · have hpos : decide (0 < I.circuit.gateDepth ⟨g, hg⟩) = true := by simp; omega
    simp only [hpos] at hs2
    have hs3 := Reaches.lt (w := I.encode) (cat := cat) hB hlen hcode1
    simp only [eval_reg, h19, hE.setup.r0] at hs3
    by_cases hLd : L < I.circuit.maxDepth
    · simp only [hLd, ↓reduceIte] at hs3
      have hs4 := Reaches.inRead (w := I.encode) (cat := cat) hB hlen hcode2
      have hdL := I.getElem?_encode_depth hg hLd
      simp only [eval_add, eval_mul, eval_reg, hE.setup.r5, h22, hE.setup.r0, h19, hdL] at hs4
      by_cases hgle : I.circuit.gateDepth ⟨g, hg⟩ ≤ L
      · simp only [show decide (L < I.circuit.gateDepth ⟨g, hg⟩) = false by simp; omega] at hs4
        simpa [hg1, hgle] using (hs2.trans hs3).trans hs4
      · simp only [show decide (L < I.circuit.gateDepth ⟨g, hg⟩) = true by simp; omega] at hs4
        simpa [hg1, hgle] using (hs2.trans hs3).trans hs4
    · obtain rfl : L = I.circuit.maxDepth := by omega
      have hgle : I.circuit.gateDepth ⟨g, hg⟩ ≤ I.circuit.maxDepth := I.circuit.gateDepth_le _
      simp only [Nat.lt_irrefl, ↓reduceIte] at hs3
      simpa [hg1, hgle] using hs2.trans hs3
  · simp only [show decide (0 < I.circuit.gateDepth ⟨g, hg⟩) = false by simp; omega] at hs2
    simpa [hg1] using hs2

/-- Exact specification of `applyLeavesBlock` (`L_apply → L_applyExit`). -/
private theorem reaches_applyLeaves (c : ℕ) (I : SymCircuitValueInstance) {B L : ℕ}
    (hL : L ≤ I.circuit.maxDepth) (hsB : I.circuit.numGates ≤ B)
    (hn1B : I.circuit.numInputs + 1 ≤ B) (hkB : (Nat.log 2 I.circuit.maxFanIn + 1) ≤ B)
    (sgn : Bool) (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hE : EvalRegs I rg)
    (h19 : rg.getD 19 0 = L) (h20 : rg.getD 20 0 = if sgn then 1 else 0)
    (hclen : flatBitCount I.circuit.maxDepth I.circuit.numGates
      ((Nat.log 2 I.circuit.maxFanIn + 1)) ≤ cat.length) :
    let k := (Nat.log 2 I.circuit.maxFanIn + 1)
    ∃ rg' cat',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨L_apply, rg, cat⟩ ⟨L_applyExit, rg', cat'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
      (∀ i < 22, rg'.getD i 0 = rg.getD i 0) ∧
      cat'.length = cat.length ∧
      decodeBanks I.circuit.maxDepth I.circuit.numGates k cat' =
        applyLeaves I.circuit I.input ⟨L, Nat.lt_succ_of_le hL⟩ sgn
          (decodeBanks I.circuit.maxDepth I.circuit.numGates k cat) ∧
      (∀ idx, flatBitCount I.circuit.maxDepth I.circuit.numGates k ≤ idx →
        cat'.getD idx false = cat.getD idx false) := by
  intro k
  let d := I.circuit.maxDepth
  let s := I.circuit.numGates
  let n := I.circuit.numInputs
  let st0 := decodeBanks d s k cat
  have hrip : (symCvpProgram c).CodeAt (L_apply + 12)
      (symRippleBlock (L_apply + 12) (L_apply + 11) (reg 19) (reg 22) (const 0)) :=
    CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩
  have hrip_once : ∀ (g : ℕ) (hg : g < s) (rgR : List ℕ) (ctR : List Bool),
      (∀ x ∈ rgR, x ≤ B) → rgR.length = 30 → GateLoopInv I L sgn rgR → rgR.getD 22 0 = g →
      flatBitCount d s k ≤ ctR.length →
      ∃ rg1 ct1,
        (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨L_apply + 6, rgR, ctR⟩ ⟨L_apply + 11, rg1, ct1⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧ (∀ i < 29, rg1.getD i 0 = rgR.getD i 0) ∧
        ct1.length = ctR.length ∧
        (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
          (decodeBanks d s k ct1).out ℓ' g' =
            (decodeBanks d s k ctR).out ℓ' g' +
              if ℓ'.val = L ∧ g'.val = g then signedOne sgn else 0) ∧
        (decodeBanks d s k ct1).sum = (decodeBanks d s k ctR).sum ∧
        (decodeBanks d s k ct1).tbl = (decodeBanks d s k ctR).tbl ∧
        (∀ idx, flatBitCount d s k ≤ idx → ct1.getD idx false = ctR.getD idx false) := by
    intro g hg rgR ctR hBR hlenR ⟨hER, h19R, h20R⟩ h22R hCR
    obtain ⟨hs6, hB6, hlen6, h6_ne, h6_29⟩ := Reaches.assign_bound (w := I.encode) (cat := ctR)
      (v := 0) hBR hlenR (codeAt_sym_apply c 6 (by decide)) rfl (Nat.zero_le _)
    have h6_lt29 : ∀ i < 29, (rgR.set 29 0).getD i 0 = rgR.getD i 0 :=
      fun i hi => h6_ne i (by omega)
    obtain ⟨rg1, ct1, hrunR, hB1, hlen1, hreg1, hcl1, hcell1, hoth1⟩ :=
      reaches_symRippleBlock hrip rfl (slot := 0) (Nat.lt_succ_of_le hL) hg (Nat.zero_lt_succ _)
        hkB sgn (fun a => a.getD 19 0 = L ∧ a.getD 22 0 = g)
        (fun _ _ heq ⟨h1, h2⟩ => ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2⟩)
        (fun _ ⟨h1, h2⟩ => ⟨h1, h2, rfl⟩) k 0 (rgR.set 29 0) ctR (Nat.zero_add k) hB6 hlen6
        ((h6_lt29 1 (by omega)).trans hER.setup.r1) ((h6_lt29 11 (by omega)).trans hER.r11)
        ((h6_lt29 12 (by omega)).trans hER.r12) ((h6_lt29 20 (by omega)).trans h20R)
        (h6_29 (by simp [symCvpProgram])) ⟨(h6_lt29 19 (by omega)).trans h19R,
          (h6_lt29 22 (by omega)).trans h22R⟩ hCR
    have hof1 : ofBits (cellBits s k ct1 L g 0) =
        ofBits (cellBits s k ctR L g 0) + signedOne sgn := by
      dsimp only [s, k] at hcell1 ⊢
      rw [hcell1]
      cases sgn
      · simp [ofBits_rippleSubBit, signedOne_false, sub_eq_add_neg]
      · simp [ofBits_rippleAddBit, signedOne_true]
    obtain ⟨hout1, hsum1, htbl1, htail1⟩ := decodeBanks_update_cell (d := d)
      (Nat.lt_succ_of_le hL) hg (Nat.zero_lt_succ _) hof1 hoth1
    exact ⟨rg1, ct1, hs6.trans hrunR, hB1, hlen1, fun i hi => (hreg1 i hi).trans (h6_lt29 i hi),
      hcl1, fun ℓ' g' => by simpa only [and_true] using hout1 ℓ' g',
      (by funext ℓ' g'; rw [hsum1]; simp),
      (by funext ℓ' g' y; rw [htbl1]; simp [show (0 : ℕ) ≠ 2 + y.val by omega]), htail1⟩
  let BankInv (g0 : ℕ) (st : LayerBankState d s (2 ^ k)) : Prop :=
    (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
      st.out ℓ' g' = st0.out ℓ' g' +
        if ℓ'.val = L ∧ g'.val < g0 ∧ I.circuit.gateDepth g' = 0 then
          signedOne sgn * BitString.bitVal (ZMod (2 ^ k)) ((I.circuit.leafSpec g').eval I.input)
        else 0) ∧
    st.sum = st0.sum ∧ st.tbl = st0.tbl
  have hstep_out : ∀ {g : ℕ} (hg : g < s) {st ct1 : List Bool},
      (∀ ℓ' g', (decodeBanks d s k ct1).out ℓ' g' =
        (decodeBanks d s k st).out ℓ' g' +
          if ℓ'.val = L ∧ g'.val = g ∧ I.circuit.gateDepth ⟨g, hg⟩ = 0 then
            signedOne sgn * BitString.bitVal (ZMod (2 ^ k))
              ((I.circuit.leafSpec ⟨g, hg⟩).eval I.input)
          else 0) →
      (decodeBanks d s k ct1).sum = (decodeBanks d s k st).sum →
      (decodeBanks d s k ct1).tbl = (decodeBanks d s k st).tbl →
      BankInv g (decodeBanks d s k st) → BankInv (g + 1) (decodeBanks d s k ct1) :=
    fun {g} hg {_ _} hout hsum htbl ⟨hbo, hbs, hbt⟩ =>
      ⟨fun ℓ' g' => by
        rw [hout, hbo, add_assoc]; congr 1
        by_cases hgg : g'.val = g
        · have hg' : g' = ⟨g, hg⟩ := Fin.ext hgg; subst hg'
          simp
        · have hne : ¬ (ℓ'.val = L ∧ g'.val = g ∧ I.circuit.gateDepth ⟨g, hg⟩ = 0) :=
            fun h => hgg h.2.1
          simp only [hne, ↓reduceIte, add_zero]
          exact if_congr ⟨fun h => ⟨h.1, by omega, h.2.2⟩, fun h => ⟨h.1, by omega, h.2.2⟩⟩ rfl rfl,
       hsum.trans hbs, htbl.trans hbt⟩
  obtain ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ⟨hout', hsum', htbl'⟩, hoth'⟩ :=
    symCvp_gateForLoop c I hsB sgn (lInit := L_apply) (lInc := L_apply + 19) (lExit := L_applyExit)
      (codeAt_sym_apply c 0 (by decide)) (codeAt_sym_apply c 1 (by decide))
      (codeAt_sym_apply c 19 (by decide)) rg cat BankInv
      ⟨fun _ _ => by simp [st0, d, s, k], rfl, rfl⟩
      (fun g hg rgG ct hBG hlenG h22G _ hEG h19G h20G hclG hbiG hothG => by
        have hCG : flatBitCount d s k ≤ ct.length := hclG.symm ▸ hclen
        have hs2 := Reaches.lt (w := I.encode) (cat := ct) hBG hlenG
          (codeAt_sym_apply c 2 (by decide))
        simp only [eval_const, eval_reg, hEG.setup.r0] at hs2
        have hstep_g0 : (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
            ⟨L_apply + 2, rgG, ct⟩
            ⟨if I.circuit.gateDepth ⟨g, hg⟩ = 0 then L_apply + 4 else L_apply + 19, rgG, ct⟩ := by
          rcases eq_or_ne d 0 with hd0 | hdpos
          · have hg0 : I.circuit.gateDepth ⟨g, hg⟩ = 0 := by
              have := I.circuit.gateDepth_le ⟨g, hg⟩; omega
            simp only [d] at hd0; simpa [hd0, hg0] using hs2
          · have h0d : 0 < d := Nat.pos_of_ne_zero hdpos
            simp only [show 0 < I.circuit.maxDepth from h0d, ↓reduceIte] at hs2
            have hs3 := Reaches.inRead (w := I.encode) (cat := ct) hBG hlenG
              (codeAt_sym_apply c 3 (by decide))
            have hge := I.getElem?_encode_depth hg h0d
            simp only [Nat.add_zero] at hge
            simp only [eval_add, eval_mul, eval_reg, hEG.setup.r5, h22G, hEG.setup.r0, hge] at hs3
            by_cases hg0 : I.circuit.gateDepth ⟨g, hg⟩ = 0
            · simpa [hg0] using hs2.trans hs3
            · simp only [show decide (0 < I.circuit.gateDepth ⟨g, hg⟩) = true by simp; omega] at hs3
              simpa [hg0] using hs2.trans hs3
        by_cases hg0 : I.circuit.gateDepth ⟨g, hg⟩ = 0
        · simp only [hg0, ↓reduceIte] at hstep_g0
          have hs4 := Reaches.inRead (w := I.encode) (cat := ct) hBG hlenG
            (codeAt_sym_apply c 4 (by decide))
          have hlf1 := I.getElem?_encode_leaf hg (show 1 < n + 2 by omega)
          simp only [eval_add, eval_mul, eval_reg, eval_const, hEG.setup.r6, h22G, hEG.setup.r3,
            hlf1, hg0, ↓reduceIte] at hs4
          by_cases hctrue : I.circuit.leafSpec ⟨g, hg⟩ = .const true
          · simp only [hctrue, SymCircuitValueInstance.leafCode, decide_true] at hs4
            obtain ⟨hs5, hB5, hlen5, h5_ne, h5_23⟩ := Reaches.assign_bound (w := I.encode)
              (cat := ct) (v := n) hBG hlenG (codeAt_sym_apply c 5 (by decide))
              (by simp only [eval_reg, hEG.setup.r3, n]) (show n ≤ B by dsimp only [n]; omega)
            have h5_lt23 : ∀ i < 23, (rgG.set 23 n).getD i 0 = rgG.getD i 0 :=
              fun i hi => h5_ne i (by omega)
            obtain ⟨rg11, ct1, hrip1, hB11, hlen11, hreg11, hcl1, hout1, hsum1, htbl1, hoth1⟩ :=
              hrip_once g hg (rgG.set 23 n) ct hB5 hlen5
                ⟨hEG.of_eq (by omega) h5_lt23, (h5_lt23 19 (by omega)).trans h19G,
                 (h5_lt23 20 (by omega)).trans h20G⟩ ((h5_lt23 22 (by omega)).trans h22G) hCG
            obtain ⟨hs11, hB8, hlen8, h8_ne, h8_23⟩ := Reaches.assign_bound (w := I.encode)
              (cat := ct1) (v := n + 1) hB11 hlen11 (codeAt_sym_apply c 11 (by decide))
              (by simp only [eval_add, eval_reg, eval_const, hreg11 23 (by omega),
                h5_23 (by simp [symCvpProgram])])
              hn1B
            have hs8 := Reaches.lt (w := I.encode) (cat := ct1) hB8 hlen8
              (codeAt_sym_apply c 8 (by decide))
            have h8_3 : (rg11.set 23 (n + 1)).getD 3 0 = n :=
              (h8_ne 3 (by decide)).trans ((hreg11 3 (by omega)).trans
                ((h5_lt23 3 (by omega)).trans hEG.setup.r3))
            simp only [eval_reg, h8_23 (by simp [symCvpProgram]), h8_3, show ¬ n + 1 < n by omega,
              ↓reduceIte] at hs8
            refine ⟨rg11.set 23 (n + 1), ct1,
              ((((hstep_g0.trans hs4).trans hs5).trans hrip1).trans hs11).trans hs8, hB8, hlen8,
              fun i hi => (h8_ne i (by omega)).trans ((hreg11 i (by omega)).trans
                (h5_lt23 i (by omega))), hcl1.trans hclG,
              hstep_out hg (fun ℓ' g' => by simpa [hg0, hctrue, LeafSource.eval] using hout1 ℓ' g')
                hsum1 htbl1 hbiG, fun idx hidx => (hoth1 idx hidx).trans (hothG idx hidx)⟩
          · -- Unified `i`-loop for both `const false` and `input i0` (`leafSpec ≠ .const true`)
            have hne1 : decide (SymCircuitValueInstance.leafCode (I.circuit.leafSpec ⟨g, hg⟩) = 1) =
                false := by
              cases hls : I.circuit.leafSpec ⟨g, hg⟩ with
              | const b => cases b <;> simp_all [SymCircuitValueInstance.leafCode]
              | input i0 =>
                change decide (2 + i0.val = 1) = false
                rw [decide_eq_false_iff_not]; omega
            simp only [hne1] at hs4
            let hitBefore (i : ℕ) : Prop :=
              ∃ i0 : Fin n, I.circuit.leafSpec ⟨g, hg⟩ = .input i0 ∧ i0.val < i ∧ I.input i0 = true
            let IInv (i : ℕ) (rgI : List ℕ) (ctI : List Bool) : Prop :=
              (∀ j ≤ 22, rgI.getD j 0 = rgG.getD j 0) ∧ ctI.length = ct.length ∧
              (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
                (decodeBanks d s k ctI).out ℓ' g' =
                  (decodeBanks d s k ct).out ℓ' g' +
                    if ℓ'.val = L ∧ g'.val = g ∧ hitBefore i then signedOne sgn else 0) ∧
              (decodeBanks d s k ctI).sum = (decodeBanks d s k ct).sum ∧
              (decodeBanks d s k ctI).tbl = (decodeBanks d s k ct).tbl ∧
              (∀ idx, flatBitCount d s k ≤ idx → ctI.getD idx false = ct.getD idx false)
            obtain ⟨rg19, ct1, hloopI, hB19, hlen19, hle22, hcl1, hout1, hsum1, htbl1, hoth1⟩ :=
              Reaches.forLoop_init (P := symCvpProgram c) (w := I.encode) (B := B)
                (lInit := L_apply + 7) (lHead := L_apply + 8) (lBody := L_apply + 9)
                (lInc := L_apply + 11) (lExit := L_apply + 19) (idxReg := 23) (bound := n)
                (boundE := reg 3) (codeAt_sym_apply c 7 (by decide))
                (codeAt_sym_apply c 8 (by decide)) (codeAt_sym_apply c 11 (by decide))
                (by simp [symCvpProgram]) (by omega) IInv
                (fun _ _ _ _ ⟨h1, h2⟩ => ⟨fun j hj => (List.getD_set_ne (by omega)).trans (h1 j hj),
                  h2⟩)
                (fun _ _ _ _ hI => (hI.1 3 (by omega)).trans hEG.setup.r3)
                (fun i hi rgI ctI hBI hlenI h23I ⟨hleI, hclI, houtI, hsumI, htblI, hothI⟩ => by
                  have hEI := hEG.of_eq (k := 23) (by omega) fun j hj => hleI j (by omega)
                  have h22I : rgI.getD 22 0 = g := (hleI 22 le_rfl).trans h22G
                  have hs9 := Reaches.inRead (w := I.encode) (cat := ctI) hBI hlenI
                    (codeAt_sym_apply c 9 (by decide))
                  have hlf := I.getElem?_encode_leaf hg (show i + 2 < n + 2 by omega)
                  simp only [eval_add, eval_mul, eval_reg, eval_const, hEI.setup.r6, h22I,
                    hEI.setup.r3, h23I, hlf, hg0, ↓reduceIte] at hs9
                  have hnohit : I.circuit.leafSpec ⟨g, hg⟩ ≠ .input ⟨i, hi⟩ →
                      (hitBefore (i + 1) ↔ hitBefore i) := fun hne =>
                    ⟨fun ⟨i0, hls, hlt, htr⟩ =>
                      ⟨i0, hls, by
                        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | heq
                        · exact h
                        · exact absurd (hls.trans (congrArg LeafSource.input (Fin.ext heq))) hne,
                        htr⟩,
                     fun ⟨i0, hls, hlt, htr⟩ => ⟨i0, hls, by omega, htr⟩⟩
                  by_cases hmatch : I.circuit.leafSpec ⟨g, hg⟩ = .input ⟨i, hi⟩
                  · simp only [hmatch, SymCircuitValueInstance.leafCode,
                      show decide (2 + i = i + 2) = true by simp [Nat.add_comm]] at hs9
                    have hs10 := Reaches.inRead (w := I.encode) (cat := ctI) hBI hlenI
                      (codeAt_sym_apply c 10 (by decide))
                    have hin := I.getElem?_encode_input hi
                    simp only [eval_add, eval_reg, hEI.setup.r9, h23I, hin] at hs10
                    cases hx : I.input ⟨i, hi⟩ with
                    | false =>
                      simp only [hx] at hs10
                      have hiff : hitBefore (i + 1) ↔ hitBefore i :=
                        ⟨fun ⟨i0, hls, _, htr⟩ => (by
                          have heq : i0 = ⟨i, hi⟩ := LeafSource.input.inj (hls.symm.trans hmatch)
                          subst heq; rw [hx] at htr; cases htr),
                         fun ⟨i0, hls, hlt, htr⟩ => ⟨i0, hls, by omega, htr⟩⟩
                      exact ⟨rgI, ctI, hs9.trans hs10, hBI, hlenI, h23I, hleI, hclI,
                        fun ℓ' g' => by
                          rw [houtI]; exact congrArg _ (if_congr (by simp [hiff]) rfl rfl),
                        hsumI, htblI, hothI⟩
                    | true =>
                      simp only [hx] at hs10
                      obtain ⟨rg1, ct2, hrip2, hB2, hlen2, hreg2, hcl2, hout2, hsum2, htbl2,
                          hoth2⟩ := hrip_once g hg rgI ctI hBI hlenI
                        ⟨hEI, (hleI 19 (by omega)).trans h19G, (hleI 20 (by omega)).trans h20G⟩
                        h22I (hclI.symm ▸ hCG)
                      have hnot_pre : ¬ hitBefore i := fun ⟨i0, hls, hlt, _⟩ => by
                        have heq : i0 = ⟨i, hi⟩ := LeafSource.input.inj (hls.symm.trans hmatch)
                        subst heq; exact Nat.lt_irrefl _ hlt
                      have hhit_post : hitBefore (i + 1) :=
                        ⟨⟨i, hi⟩, hmatch, Nat.lt_succ_self i, hx⟩
                      refine ⟨rg1, ct2, (hs9.trans hs10).trans hrip2, hB2, hlen2,
                        (hreg2 23 (by omega)).trans h23I,
                        fun j hj => (hreg2 j (by omega)).trans (hleI j hj), hcl2.trans hclI,
                        fun ℓ' g' => ?_, hsum2.trans hsumI, htbl2.trans htblI,
                        fun idx hidx => (hoth2 idx hidx).trans (hothI idx hidx)⟩
                      rw [hout2, houtI]
                      simp [hnot_pre, hhit_post]
                  · have hcodeF : decide (SymCircuitValueInstance.leafCode
                        (I.circuit.leafSpec ⟨g, hg⟩) = i + 2) = false := by
                      cases hls : I.circuit.leafSpec ⟨g, hg⟩ with
                      | const b => cases b <;> simp [SymCircuitValueInstance.leafCode]
                      | input i0 =>
                        rw [SymCircuitValueInstance.leafCode, decide_eq_false_iff_not]
                        intro heq
                        exact hmatch (hls.trans (congrArg LeafSource.input
                          (Fin.ext (show i0.val = i by omega))))
                    simp only [hcodeF] at hs9
                    exact ⟨rgI, ctI, hs9, hBI, hlenI, h23I, hleI, hclI,
                      fun ℓ' g' => by
                        rw [houtI]
                        exact congrArg _ (if_congr (by simp [hnohit hmatch]) rfl rfl),
                      hsumI, htblI, hothI⟩)
                rgG ct hBG hlenG ⟨fun _ _ => rfl, rfl,
                  fun _ _ => by simp [hitBefore], rfl, rfl, fun _ _ => rfl⟩
            have hhit_eq : (if hitBefore n then signedOne sgn else (0 : ZMod (2 ^ k))) =
                signedOne sgn * BitString.bitVal (ZMod (2 ^ k))
                  ((I.circuit.leafSpec ⟨g, hg⟩).eval I.input) := by
              dsimp only [hitBefore]
              cases hls : I.circuit.leafSpec ⟨g, hg⟩ with
              | const b =>
                cases b
                · simp [LeafSource.eval]
                · exact absurd hls hctrue
              | input i0 =>
                cases hx : I.input i0 <;> simp [hx, LeafSource.eval]
            refine ⟨rg19, ct1, (hstep_g0.trans hs4).trans hloopI, hB19, hlen19, hle22,
              hcl1.trans hclG, hstep_out hg (fun ℓ' g' => ?_) hsum1 htbl1 hbiG,
              fun idx hidx => (hoth1 idx hidx).trans (hothG idx hidx)⟩
            rw [hout1]
            by_cases hlg : ℓ'.val = L ∧ g'.val = g
            · simp [hlg, hg0, hhit_eq]
            · simp [show ¬ (ℓ'.val = L ∧ g'.val = g ∧ hitBefore n) from fun h => hlg ⟨h.1, h.2.1⟩,
                show ¬ (ℓ'.val = L ∧ g'.val = g ∧ I.circuit.gateDepth ⟨g, hg⟩ = 0) from
                  fun h => hlg ⟨h.1, h.2.1⟩]
        · simp only [hg0, ↓reduceIte] at hstep_g0
          exact ⟨rgG, ct, hstep_g0, hBG, hlenG, fun _ _ => rfl, hclG,
            hstep_out hg (fun _ _ => by simp [hg0]) rfl rfl hbiG, hothG⟩)
      hB hlen hE h19 h20
  refine ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ?_, hoth'⟩
  refine LayerBankState.ext ?_ hsum' htbl'
  funext ℓ' g'
  rw [hout' ℓ' g']
  simp only [applyLeaves, LayerBankState.addOut, Function.update_apply, g'.isLt, true_and]
  by_cases hℓ : ℓ' = ⟨L, Nat.lt_succ_of_le hL⟩
  · subst hℓ; dsimp only [d, s, k, st0]; simp
  · have hne : ℓ'.val ≠ L := fun h => hℓ (Fin.ext h)
    dsimp only [d, s, k, st0]; simp [hℓ, hne]

/-- Exact specification of `bumpTblBlock` (`L_bump → L_afterMid`). -/
private theorem reaches_bumpTbl (c : ℕ) (I : SymCircuitValueInstance) {B L : ℕ}
    (hLpos : 1 ≤ L) (hLle : L ≤ I.circuit.maxDepth) (hsB : I.circuit.numGates ≤ B)
    (hkB : (Nat.log 2 I.circuit.maxFanIn + 1) ≤ B)
    (h2kB : 2 ^ (Nat.log 2 I.circuit.maxFanIn + 1) ≤ B)
    (sgn : Bool) (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hE : EvalRegs I rg)
    (h19 : rg.getD 19 0 = L) (h20 : rg.getD 20 0 = if sgn then 1 else 0)
    (hclen : flatBitCount I.circuit.maxDepth I.circuit.numGates
      ((Nat.log 2 I.circuit.maxFanIn + 1)) ≤ cat.length) :
    let k := (Nat.log 2 I.circuit.maxFanIn + 1)
    ∃ rg' cat',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨L_bump, rg, cat⟩ ⟨L_afterMid, rg', cat'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
      (∀ i < 22, rg'.getD i 0 = rg.getD i 0) ∧
      cat'.length = cat.length ∧
      decodeBanks I.circuit.maxDepth I.circuit.numGates k cat' =
        bumpTbl I.circuit ⟨L, Nat.lt_succ_of_le hLle⟩ sgn
          (decodeBanks I.circuit.maxDepth I.circuit.numGates k cat) ∧
      (∀ idx, flatBitCount I.circuit.maxDepth I.circuit.numGates k ≤ idx →
        cat'.getD idx false = cat.getD idx false) := by
  intro k
  let d := I.circuit.maxDepth
  let s := I.circuit.numGates
  let st0 := decodeBanks d s k cat
  have hreadCode : (symCvpProgram c).CodeAt (L_bump + 5)
      (readCellBlock (L_bump + 5) (L_bump + 13) (reg 19) (reg 22) (const 1)) :=
    CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩
  have hripCode : (symCvpProgram c).CodeAt (L_bump + 14)
      (symRippleBlock (L_bump + 14) (L_bump + 21) (reg 19) (reg 22) (add (const 2) (reg 25))) :=
    CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩
  let BankInv (g0 : ℕ) (st : LayerBankState d s (2 ^ k)) : Prop :=
    st.out = st0.out ∧ st.sum = st0.sum ∧
    (∀ ℓ' : Fin (d + 1), ∀ (g' : Fin s) (y : ZMod (2 ^ k)),
      st.tbl ℓ' g' y = st0.tbl ℓ' g' y +
        if ℓ'.val = L ∧ g'.val < g0 ∧
            (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L) ∧ y = st0.sum ℓ' g' then
          signedOne sgn
        else 0)
  obtain ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ⟨hout', hsum', htbl'⟩, hoth'⟩ :=
    symCvp_gateForLoop c I hsB sgn (lInit := L_bump) (lInc := L_bump + 21) (lExit := L_afterMid)
      (codeAt_sym_bump c 0 (by decide)) (codeAt_sym_bump c 1 (by decide))
      (codeAt_sym_bump c 21 (by decide)) rg cat BankInv
      ⟨rfl, rfl, fun _ _ _ => by simp [st0, d, s, k]⟩
      (fun g hg rgG ct hBG hlenG h22G _ hEG h19G h20G hclG ⟨hbo, hbs, hbt⟩ hothG => by
        have hCG : flatBitCount d s k ≤ ct.length := hclG.symm ▸ hclen
        have hgrd := reaches_activeGateGuard c I (base := L_bump) (lSkip := L_bump + 21)
          (codeAt_sym_bump c 2 (by decide)) (codeAt_sym_bump c 3 (by decide))
          (codeAt_sym_bump c 4 (by decide)) hLpos hLle hg rgG ct hBG hlenG hEG h19G h22G
        by_cases hact : 1 ≤ I.circuit.gateDepth ⟨g, hg⟩ ∧ I.circuit.gateDepth ⟨g, hg⟩ ≤ L
        · simp only [hact, and_self, ↓reduceIte] at hgrd
          obtain ⟨rg13, hread, hB13, hlen13, h13_lt25, h13_25⟩ :=
            reaches_readCellBlock hreadCode rfl (slot := 1) (Nat.lt_succ_of_le hLle) hg
              (Nat.succ_lt_succ (Nat.zero_lt_succ _)) hkB h2kB
              (fun a => a.getD 19 0 = L ∧ a.getD 22 0 = g)
              (fun _ _ heq ⟨h1, h2⟩ => ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2⟩)
              (fun _ ⟨h1, h2⟩ => ⟨h1, h2, rfl⟩)
              rgG ct hBG hlenG hEG.setup.r1 hEG.r11 hEG.r12 ⟨h19G, h22G⟩ hCG
          let sval := st0.sum ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩
          have hsval_eq : rg13.getD 25 0 = sval.val := by
            have : (decodeBanks d s k ct).sum ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩ = sval := by
              rw [hbs]
            exact h13_25.trans (congrArg ZMod.val this)
          have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
          have hsval_slot : 2 + sval.val < 2 ^ k + 2 := by have := ZMod.val_lt sval; omega
          obtain ⟨hs13, hB14, hlen14, h14_ne, h14_29⟩ := Reaches.assign_bound (w := I.encode)
            (cat := ct) (v := 0) hB13 hlen13 (codeAt_sym_bump c 13 (by decide)) rfl (Nat.zero_le _)
          have h14_lt29 : ∀ i < 29, (rg13.set 29 0).getD i 0 = rg13.getD i 0 :=
            fun i hi => h14_ne i (by omega)
          obtain ⟨rg1, ct1, hrip, hB1, hlen1, hreg1, hcl1, hcell1, hoth1⟩ :=
            reaches_symRippleBlock hripCode rfl (slot := 2 + sval.val) (Nat.lt_succ_of_le hLle) hg
              hsval_slot hkB sgn
              (fun a => a.getD 19 0 = L ∧ a.getD 22 0 = g ∧ a.getD 25 0 = sval.val)
              (fun _ _ heq ⟨h1, h2, h3⟩ =>
                ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2,
                 (heq 25 (by omega)).trans h3⟩)
              (fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, by simp only [eval_add, eval_const, eval_reg, h3]⟩)
              k 0 (rg13.set 29 0) ct (Nat.zero_add k) hB14 hlen14
              ((h14_lt29 1 (by omega)).trans ((h13_lt25 1 (by omega)).trans hEG.setup.r1))
              ((h14_lt29 11 (by omega)).trans ((h13_lt25 11 (by omega)).trans hEG.r11))
              ((h14_lt29 12 (by omega)).trans ((h13_lt25 12 (by omega)).trans hEG.r12))
              ((h14_lt29 20 (by omega)).trans ((h13_lt25 20 (by omega)).trans h20G))
              (h14_29 (by simp [symCvpProgram]))
              ⟨(h14_lt29 19 (by omega)).trans ((h13_lt25 19 (by omega)).trans h19G),
               (h14_lt29 22 (by omega)).trans ((h13_lt25 22 (by omega)).trans h22G),
               (h14_lt29 25 (by omega)).trans hsval_eq⟩ hCG
          have hof1 : ofBits (cellBits s k ct1 L g (2 + sval.val)) =
              ofBits (cellBits s k ct L g (2 + sval.val)) + signedOne sgn := by
            dsimp only [s, k] at hcell1 ⊢
            rw [hcell1]
            cases sgn
            · simp [ofBits_rippleSubBit, signedOne_false, sub_eq_add_neg]
            · simp [ofBits_rippleAddBit, signedOne_true]
          obtain ⟨hout1, hsum1, htbl1, htail1⟩ := decodeBanks_update_cell (d := d)
            (Nat.lt_succ_of_le hLle) hg hsval_slot hof1 hoth1
          refine ⟨rg1, ct1, ((hgrd.trans hread).trans hs13).trans hrip, hB1, hlen1,
            fun i hi => (hreg1 i (by omega)).trans ((h14_lt29 i (by omega)).trans
              (h13_lt25 i (by omega))), hcl1.trans hclG,
            ⟨(by funext ℓ' g'; rw [hout1, hbo]; simp),
             (by funext ℓ' g'; rw [hsum1, hbs]; simp [show 2 + sval.val ≠ 1 by omega]),
             fun ℓ' g' y => ?_⟩, fun idx hidx => (htail1 idx hidx).trans (hothG idx hidx)⟩
          rw [htbl1, hbt, add_assoc]; congr 1
          by_cases hlg : ℓ'.val = L ∧ g'.val = g
          · rcases hlg with ⟨hℓe, hge⟩
            have hℓf : ℓ' = ⟨L, Nat.lt_succ_of_le hLle⟩ := Fin.ext hℓe
            have hgf : g' = ⟨g, hg⟩ := Fin.ext hge
            subst hℓf hgf
            have hyiff : sval.val = y.val ↔ y = sval :=
              ⟨fun h => (ZMod.val_injective _ h).symm, fun h => by rw [h]⟩
            simp [hact, hyiff, sval]
          · simp only [show ¬ (ℓ'.val = L ∧ g'.val = g ∧ 2 + sval.val = 2 + y.val) from
              fun h => hlg ⟨h.1, h.2.1⟩, ↓reduceIte, add_zero]
            exact if_congr ⟨fun h => ⟨h.1, by omega, h.2.2⟩,
              fun h => ⟨h.1, by have : g'.val ≠ g := fun he => hlg ⟨h.1, he⟩; omega, h.2.2⟩⟩ rfl rfl
        · simp only [hact, ↓reduceIte] at hgrd
          refine ⟨rgG, ct, hgrd, hBG, hlenG, fun _ _ => rfl, hclG, ⟨hbo, hbs, fun ℓ' g' y => ?_⟩,
            hothG⟩
          rw [hbt]; congr 1
          refine if_congr ⟨fun h => ⟨h.1, by omega, h.2.2⟩,
            fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ?_, h3, h4⟩⟩ rfl rfl
          by_contra hne
          have hgf : g' = ⟨g, hg⟩ := Fin.ext (show g'.val = g by omega)
          subst hgf; exact hact h3)
      hB hlen hE h19 h20
  refine ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ?_, hoth'⟩
  refine LayerBankState.ext hout' hsum' ?_
  funext ℓ' g' y
  rw [htbl' ℓ' g' y]
  simp only [bumpTbl, Function.update_apply, g'.isLt, true_and]
  by_cases hℓ : ℓ' = ⟨L, Nat.lt_succ_of_le hLle⟩
  · subst hℓ; dsimp only [d, s, k, st0]
    simp only [↓reduceIte, true_and]
    by_cases hact : 1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L
    · simp only [hact, and_self, ↓reduceIte, true_and, Function.update_apply]
      by_cases hy : y = (decodeBanks I.circuit.maxDepth I.circuit.numGates
          (Nat.log 2 I.circuit.maxFanIn + 1) cat).sum ⟨L, Nat.lt_succ_of_le hLle⟩ g'
      · rw [hy]; simp
      · simp [hy]
    · simp [hact]
  · have hne : ℓ'.val ≠ L := fun h => hℓ (Fin.ext h)
    dsimp only [d, s, k, st0]; simp [hℓ, hne]

/-- Exact specification of `addChildSumsBlock` (`L_addCh → L_addChExit`). -/
private theorem reaches_addChildSums (c : ℕ) (I : SymCircuitValueInstance) {B L : ℕ}
    (hLpos : 1 ≤ L) (hLle : L ≤ I.circuit.maxDepth) (hsB : I.circuit.numGates ≤ B)
    (hmB : I.circuit.maxFanIn ≤ B) (hkB : (Nat.log 2 I.circuit.maxFanIn + 1) ≤ B)
    (sgn : Bool) (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hE : EvalRegs I rg)
    (h19 : rg.getD 19 0 = L) (h20 : rg.getD 20 0 = if sgn then 1 else 0)
    (hclen : flatBitCount I.circuit.maxDepth I.circuit.numGates
      ((Nat.log 2 I.circuit.maxFanIn + 1)) ≤ cat.length) :
    let k := (Nat.log 2 I.circuit.maxFanIn + 1)
    ∃ rg' cat',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨L_addCh, rg, cat⟩ ⟨L_addChExit, rg', cat'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
      (∀ i < 22, rg'.getD i 0 = rg.getD i 0) ∧
      cat'.length = cat.length ∧
      decodeBanks I.circuit.maxDepth I.circuit.numGates k cat' =
        addChildSums I.circuit ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨L - 1, by omega⟩ sgn
          (decodeBanks I.circuit.maxDepth I.circuit.numGates k cat) ∧
      (∀ idx, flatBitCount I.circuit.maxDepth I.circuit.numGates k ≤ idx →
        cat'.getD idx false = cat.getD idx false) := by
  intro k
  let d := I.circuit.maxDepth
  let s := I.circuit.numGates
  let m := I.circuit.maxFanIn
  let st0 := decodeBanks d s k cat
  have haddCode : (symCvpProgram c).CodeAt (L_addCh + 10)
      (addCellBlock (L_addCh + 10) (L_addCh + 22) (sub (reg 19) (const 1)) (reg 24) (const 0)
        (reg 19) (reg 22) (const 1)) :=
    CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩
  let BankInv (g0 : ℕ) (st : LayerBankState d s (2 ^ k)) : Prop :=
    st.out = st0.out ∧ st.tbl = st0.tbl ∧
    (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
      st.sum ℓ' g' = st0.sum ℓ' g' +
        if ℓ'.val = L ∧ g'.val < g0 ∧
            (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L) then
          signedOne sgn * ((I.circuit.children g').map (st0.out ⟨L - 1, by omega⟩)).sum
        else 0)
  obtain ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ⟨hout', htbl', hsum'⟩, hoth'⟩ :=
    symCvp_gateForLoop c I hsB sgn (lInit := L_addCh) (lInc := L_addCh + 24) (lExit := L_addChExit)
      (codeAt_sym_addCh c 0 (by decide)) (codeAt_sym_addCh c 1 (by decide))
      (codeAt_sym_addCh c 24 (by decide)) rg cat BankInv
      ⟨rfl, rfl, fun _ _ => by simp [st0, d, s, k]⟩
      (fun g hg rgG ct hBG hlenG h22G _ hEG h19G h20G hclG ⟨hbo, hbt, hbs⟩ hothG => by
        have hCG : flatBitCount d s k ≤ ct.length := hclG.symm ▸ hclen
        have hgrd := reaches_activeGateGuard c I (base := L_addCh) (lSkip := L_addCh + 24)
          (codeAt_sym_addCh c 2 (by decide)) (codeAt_sym_addCh c 3 (by decide))
          (codeAt_sym_addCh c 4 (by decide)) hLpos hLle hg rgG ct hBG hlenG hEG h19G h22G
        by_cases hact : 1 ≤ I.circuit.gateDepth ⟨g, hg⟩ ∧ I.circuit.gateDepth ⟨g, hg⟩ ≤ L
        · simp only [hact, and_self, ↓reduceIte] at hgrd
          let ch := I.circuit.children ⟨g, hg⟩
          have hch_le : ch.length ≤ m := I.circuit.children_length_le ⟨g, hg⟩ hact.1
          let slotTerm (p : ℕ) : ZMod (2 ^ k) :=
            match ch[p]? with
            | some h => signedOne sgn * st0.out ⟨L - 1, by omega⟩ h
            | none => 0
          let PInv (p : ℕ) (rgP : List ℕ) (ctP : List Bool) : Prop :=
            (∀ i ≤ 22, rgP.getD i 0 = rgG.getD i 0) ∧ ctP.length = ct.length ∧
            (decodeBanks d s k ctP).out = st0.out ∧ (decodeBanks d s k ctP).tbl = st0.tbl ∧
            (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
              (decodeBanks d s k ctP).sum ℓ' g' = (decodeBanks d s k ct).sum ℓ' g' +
                if ℓ'.val = L ∧ g'.val = g then ∑ q ∈ Finset.range p, slotTerm q else 0) ∧
            (∀ idx, flatBitCount d s k ≤ idx → ctP.getD idx false = ct.getD idx false)
          obtain ⟨rg24, ct1, hloopP, hB24, hlen24, hle22, hcl1, hout1, htbl1, hsum1, hoth1⟩ :=
            Reaches.forLoop_init (P := symCvpProgram c) (w := I.encode) (B := B)
              (lInit := L_addCh + 5) (lHead := L_addCh + 6) (lBody := L_addCh + 7)
              (lInc := L_addCh + 23) (lExit := L_addCh + 24) (idxReg := 23) (bound := m)
              (boundE := reg 2) (codeAt_sym_addCh c 5 (by decide))
              (codeAt_sym_addCh c 6 (by decide)) (codeAt_sym_addCh c 23 (by decide))
              (by simp [symCvpProgram]) hmB PInv
              (fun _ _ _ _ ⟨h1, h2⟩ => ⟨fun i hi => (List.getD_set_ne (by omega)).trans (h1 i hi),
                h2⟩)
              (fun _ _ _ _ hI => (hI.1 2 (by omega)).trans hEG.setup.r2)
              (fun p hp rgP ctP hBP hlenP h23P ⟨hleP, hclP, houtP, htblP, hsumP, hothP⟩ => by
                let HInv (h : ℕ) (rgH : List ℕ) (ctH : List Bool) : Prop :=
                  (∀ i ≤ 23, rgH.getD i 0 = rgP.getD i 0) ∧ ctH.length = ctP.length ∧
                  (decodeBanks d s k ctH).out = st0.out ∧ (decodeBanks d s k ctH).tbl = st0.tbl ∧
                  (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
                    (decodeBanks d s k ctH).sum ℓ' g' = (decodeBanks d s k ctP).sum ℓ' g' +
                      if ℓ'.val = L ∧ g'.val = g then
                        match ch[p]? with
                        | some v => if v.val < h then signedOne sgn * st0.out ⟨L - 1, by omega⟩ v
                          else 0
                        | none => 0
                      else 0) ∧
                  (∀ idx, flatBitCount d s k ≤ idx → ctH.getD idx false = ctP.getD idx false)
                obtain ⟨rg23, ct2, hloopH, hB23, hlen23, hle23, hcl2, hout2, htbl2, hsum2, hoth2⟩ :=
                  Reaches.forLoop_init (P := symCvpProgram c) (w := I.encode) (B := B)
                    (lInit := L_addCh + 7) (lHead := L_addCh + 8) (lBody := L_addCh + 9)
                    (lInc := L_addCh + 22) (lExit := L_addCh + 23) (idxReg := 24) (bound := s)
                    (boundE := reg 1) (codeAt_sym_addCh c 7 (by decide))
                    (codeAt_sym_addCh c 8 (by decide)) (codeAt_sym_addCh c 22 (by decide))
                    (by simp [symCvpProgram]) hsB HInv
                    (fun _ _ _ _ ⟨h1, h2⟩ =>
                      ⟨fun i hi => (List.getD_set_ne (by omega)).trans (h1 i hi), h2⟩)
                    (fun _ _ _ _ hI => (hI.1 1 (by omega)).trans ((hleP 1 (by omega)).trans
                      hEG.setup.r1))
                    (fun h hh rgH ctH hBH hlenH h24H ⟨hleH, hclH, houtH, htblH, hsumH, hothH⟩ => by
                      have hlt23 : ∀ i < 23, rgH.getD i 0 = rgG.getD i 0 :=
                        fun i hi => (hleH i (by omega)).trans (hleP i (by omega))
                      have hEH := hEG.of_eq (by omega) hlt23
                      have h22H : rgH.getD 22 0 = g := (hlt23 22 (by omega)).trans h22G
                      have h23H : rgH.getD 23 0 = p := (hleH 23 le_rfl).trans h23P
                      have hs9 := Reaches.inRead (w := I.encode) (cat := ctH) hBH hlenH
                        (codeAt_sym_addCh c 9 (by decide))
                      have hcb := I.getElem?_encode_child hg hp hh
                      simp only [eval_add, eval_mul, eval_reg, hEH.setup.r7, h22H,
                        hEH.setup.r2, h23H, hEH.setup.r1, h24H, hcb] at hs9
                      by_cases hmatch : ch[p]? = some ⟨h, hh⟩
                      · simp only [ch] at hmatch
                        simp only [hmatch, decide_true] at hs9
                        obtain ⟨rg22, ct3, haddRun, hB22, hlen22, hreg22, hcl3, hof3, hoth3⟩ :=
                          reaches_addCellBlock haddCode rfl (ss := 0) (ds := 1)
                            (by omega : L - 1 < d + 1) hh (Nat.zero_lt_succ _)
                            (Nat.lt_succ_of_le hLle) hg (Nat.succ_lt_succ (Nat.zero_lt_succ _))
                            (by intro heq; simp at heq) hkB sgn
                            (fun a => a.getD 19 0 = L ∧ a.getD 22 0 = g ∧ a.getD 24 0 = h)
                            (fun _ _ heq ⟨h1, h2, h3⟩ =>
                              ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2,
                               (heq 24 (by omega)).trans h3⟩)
                            (fun _ ⟨h1, h2, h3⟩ =>
                              ⟨by simp only [eval_sub, eval_reg, eval_const, h1], h3, rfl, h1, h2,
                                rfl⟩)
                            rgH ctH hBH hlenH hEH.setup.r1 hEH.r11 hEH.r12
                            ((hlt23 20 (by omega)).trans h20G)
                            ⟨(hlt23 19 (by omega)).trans h19G, h22H, h24H⟩
                            (hclH.symm ▸ hclP.symm ▸ hCG)
                        obtain ⟨hout3, hsum3, htbl3, htail3⟩ := decodeBanks_update_cell (d := d)
                          (Nat.lt_succ_of_le hLle) hg (Nat.succ_lt_succ (Nat.zero_lt_succ _))
                          hof3 hoth3
                        have hsrc_eq : ofBits (cellBits s k ctH (L - 1) h 0) =
                            st0.out ⟨L - 1, by omega⟩ ⟨h, hh⟩ := by
                          simpa only [decodeBanks_out_eq] using
                            congrFun (congrFun houtH ⟨L - 1, by omega⟩) ⟨h, hh⟩
                        refine ⟨rg22, ct3, hs9.trans haddRun, hB22, hlen22,
                          (hreg22 24 (by omega)).trans h24H,
                          fun i hi => (hreg22 i (by omega)).trans (hleH i hi), hcl3.trans hclH,
                          (by funext ℓ' g'; rw [hout3, houtH]; simp),
                          (by funext ℓ' g' y; rw [htbl3, htblH]
                              simp [show (1 : ℕ) ≠ 2 + y.val by omega]),
                          fun ℓ' g' => ?_, fun idx hidx => (htail3 idx hidx).trans (hothH idx hidx)⟩
                        rw [hsum3, hsumH, hsrc_eq]
                        by_cases hlg : ℓ'.val = L ∧ g'.val = g
                        · simp [hlg, ch, hmatch]
                        · simp [hlg]
                      · simp only [ch] at hmatch
                        simp only [hmatch, decide_false] at hs9
                        refine ⟨rgH, ctH, hs9, hBH, hlenH, h24H, hleH, hclH, houtH, htblH,
                          fun ℓ' g' => ?_, hothH⟩
                        rw [hsumH]; congr 1
                        by_cases hlg : ℓ'.val = L ∧ g'.val = g
                        · simp only [hlg, and_self, ↓reduceIte]
                          cases hchp : ch[p]? with
                          | none => rfl
                          | some v =>
                            have hvne : v.val ≠ h := fun heq =>
                              hmatch (by
                                simpa only [ch] using hchp.trans (congrArg some (Fin.ext heq)))
                            exact if_congr (by omega) rfl rfl
                        · simp [hlg])
                    rgP ctP hBP hlenP ⟨fun _ _ => rfl, rfl, houtP, htblP,
                      fun _ _ => by cases ch[p]? <;> simp, fun _ _ => rfl⟩
                refine ⟨rg23, ct2, hloopH, hB23, hlen23, (hle23 23 le_rfl).trans h23P,
                  fun i hi => (hle23 i (by omega)).trans (hleP i hi), hcl2.trans hclP, hout2, htbl2,
                  fun ℓ' g' => ?_, fun idx hidx => (hoth2 idx hidx).trans (hothP idx hidx)⟩
                rw [hsum2, hsumP, add_assoc]; congr 1
                by_cases hlg : ℓ'.val = L ∧ g'.val = g
                · simp only [hlg, and_self, ↓reduceIte, Finset.sum_range_succ, add_comm]
                  congr 1
                  cases hchp : ch[p]? with
                  | none => simp [slotTerm, hchp]
                  | some v => simp [slotTerm, hchp, show v.val < s from v.isLt]
                · simp [hlg])
              rgG ct hBG hlenG ⟨fun _ _ => rfl, rfl, hbo, hbt, fun _ _ => by simp, fun _ _ => rfl⟩
          have hsum_ch : (∑ q ∈ Finset.range m, slotTerm q) =
              signedOne sgn * (ch.map (st0.out ⟨L - 1, by omega⟩)).sum := by
            have h1 : (ch.map (st0.out ⟨L - 1, by omega⟩)).sum =
                ∑ i : Fin ch.length, st0.out ⟨L - 1, by omega⟩ ch[i.val] := by
              rw [Fin.sum_univ_def]; congr 1
              exact List.ext_getElem (by simp) fun i _ _ => by simp
            rw [h1, Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ hch_le]
            have htail0 : ∑ q ∈ Finset.Ico ch.length m, slotTerm q = 0 :=
              Finset.sum_eq_zero fun q hq => by
                simp only [slotTerm, List.getElem?_eq_none (Finset.mem_Ico.mp hq).1]
            rw [htail0, add_zero, ← Fin.sum_univ_eq_sum_range]
            exact Finset.sum_congr rfl fun i _ => by simp [slotTerm]
          refine ⟨rg24, ct1, hgrd.trans hloopP, hB24, hlen24, hle22, hcl1.trans hclG,
            ⟨hout1, htbl1, fun ℓ' g' => ?_⟩,
            fun idx hidx => (hoth1 idx hidx).trans (hothG idx hidx)⟩
          rw [hsum1, hbs, add_assoc]; congr 1
          by_cases hlg : ℓ'.val = L ∧ g'.val = g
          · rcases hlg with ⟨hℓe, hge⟩
            have hgf : g' = ⟨g, hg⟩ := Fin.ext hge; subst hgf
            simp only [hℓe, Nat.lt_irrefl, hact, and_self, and_false, false_and, ↓reduceIte,
              zero_add, Nat.lt_succ_self]
            exact hsum_ch
          · simp only [hlg, ↓reduceIte, add_zero]
            exact if_congr ⟨fun h => ⟨h.1, by omega, h.2.2⟩,
              fun h => ⟨h.1, by have : g'.val ≠ g := fun he => hlg ⟨h.1, he⟩; omega, h.2.2⟩⟩ rfl rfl
        · simp only [hact, ↓reduceIte] at hgrd
          refine ⟨rgG, ct, hgrd, hBG, hlenG, fun _ _ => rfl, hclG, ⟨hbo, hbt, fun ℓ' g' => ?_⟩,
            hothG⟩
          rw [hbs]; congr 1
          refine if_congr ⟨fun h => ⟨h.1, by omega, h.2.2⟩,
            fun ⟨h1, h2, h3⟩ => ⟨h1, ?_, h3⟩⟩ rfl rfl
          by_contra hne
          have hgf : g' = ⟨g, hg⟩ := Fin.ext (show g'.val = g by omega)
          subst hgf; exact hact h3)
      hB hlen hE h19 h20
  refine ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ?_, hoth'⟩
  refine LayerBankState.ext hout' ?_ htbl'
  funext ℓ' g'
  rw [hsum' ℓ' g']
  simp only [addChildSums, Function.update_apply, g'.isLt, true_and]
  by_cases hℓ : ℓ' = ⟨L, Nat.lt_succ_of_le hLle⟩
  · subst hℓ; dsimp only [d, s, k, st0]; simp only [↓reduceIte, true_and]; split_ifs <;> simp
  · have hne : ℓ'.val ≠ L := fun h => hℓ (Fin.ext h)
    dsimp only [d, s, k, st0]; simp [hℓ, hne]

/-- Exact specification of `accumLookupBlock` (`L_accum → L_afterMid`). -/
private theorem reaches_accumLookup (c : ℕ) (I : SymCircuitValueInstance) {B L : ℕ}
    (hLpos : 1 ≤ L) (hLle : L ≤ I.circuit.maxDepth) (hsB : I.circuit.numGates ≤ B)
    (hm1B : I.circuit.maxFanIn + 1 ≤ B) (hkB : (Nat.log 2 I.circuit.maxFanIn + 1) ≤ B)
    (h2k2B : 2 ^ (Nat.log 2 I.circuit.maxFanIn + 1) + 2 ≤ B)
    (sgn : Bool) (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hE : EvalRegs I rg)
    (h19 : rg.getD 19 0 = L) (h20 : rg.getD 20 0 = if sgn then 1 else 0)
    (hclen : flatBitCount I.circuit.maxDepth I.circuit.numGates
      ((Nat.log 2 I.circuit.maxFanIn + 1)) ≤ cat.length) :
    let k := (Nat.log 2 I.circuit.maxFanIn + 1)
    ∃ rg' cat',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨L_accum, rg, cat⟩ ⟨L_afterMid, rg', cat'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
      (∀ i < 22, rg'.getD i 0 = rg.getD i 0) ∧
      cat'.length = cat.length ∧
      decodeBanks I.circuit.maxDepth I.circuit.numGates k cat' =
        accumLookup I.circuit ⟨L, Nat.lt_succ_of_le hLle⟩ sgn
          (decodeBanks I.circuit.maxDepth I.circuit.numGates k cat) ∧
      (∀ idx, flatBitCount I.circuit.maxDepth I.circuit.numGates k ≤ idx →
        cat'.getD idx false = cat.getD idx false) := by
  intro k
  let d := I.circuit.maxDepth
  let s := I.circuit.numGates
  let m := I.circuit.maxFanIn
  let st0 := decodeBanks d s k cat
  have hreadCode : (symCvpProgram c).CodeAt (L_accum + 5)
      (readCellBlock (L_accum + 5) (L_accum + 13) (reg 19) (reg 22) (const 1)) :=
    CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩
  have haddCode : (symCvpProgram c).CodeAt (L_accum + 17)
      (addCellBlock (L_accum + 17) (L_accum + 29) (reg 19) (reg 22) (reg 27)
        (reg 19) (reg 22) (const 0)) :=
    CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩
  let BankInv (g0 : ℕ) (st : LayerBankState d s (2 ^ k)) : Prop :=
    st.sum = st0.sum ∧ st.tbl = st0.tbl ∧
    (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
      st.out ℓ' g' = st0.out ℓ' g' +
        if ℓ'.val = L ∧ g'.val < g0 ∧
            (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L) then
          signedOne sgn * ∑ a ∈ I.circuit.acceptSet g',
            st0.tbl ℓ' g' (st0.sum ℓ' g' - (a : ZMod (2 ^ k)))
        else 0)
  obtain ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ⟨hsum', htbl', hout'⟩, hoth'⟩ :=
    symCvp_gateForLoop c I hsB sgn (lInit := L_accum) (lInc := L_accum + 30) (lExit := L_afterMid)
      (codeAt_sym_accum c 0 (by decide)) (codeAt_sym_accum c 1 (by decide))
      (codeAt_sym_accum c 30 (by decide)) rg cat BankInv
      ⟨rfl, rfl, fun _ _ => by simp [st0, d, s, k]⟩
      (fun g hg rgG ct hBG hlenG h22G _ hEG h19G h20G hclG ⟨hbs, hbt, hbo⟩ hothG => by
        have hCG : flatBitCount d s k ≤ ct.length := hclG.symm ▸ hclen
        have hgrd := reaches_activeGateGuard c I (base := L_accum) (lSkip := L_accum + 30)
          (codeAt_sym_accum c 2 (by decide)) (codeAt_sym_accum c 3 (by decide))
          (codeAt_sym_accum c 4 (by decide)) hLpos hLle hg rgG ct hBG hlenG hEG h19G h22G
        by_cases hact : 1 ≤ I.circuit.gateDepth ⟨g, hg⟩ ∧ I.circuit.gateDepth ⟨g, hg⟩ ≤ L
        · simp only [hact, and_self, ↓reduceIte] at hgrd
          obtain ⟨rg13, hread, hB13, hlen13, h13_lt25, h13_25⟩ :=
            reaches_readCellBlock hreadCode rfl (slot := 1) (Nat.lt_succ_of_le hLle) hg
              (Nat.succ_lt_succ (Nat.zero_lt_succ _)) hkB (by omega)
              (fun a => a.getD 19 0 = L ∧ a.getD 22 0 = g)
              (fun _ _ heq ⟨h1, h2⟩ => ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2⟩)
              (fun _ ⟨h1, h2⟩ => ⟨h1, h2, rfl⟩)
              rgG ct hBG hlenG hEG.setup.r1 hEG.r11 hEG.r12 ⟨h19G, h22G⟩ hCG
          let sval := st0.sum ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩
          have hsval_eq : rg13.getD 25 0 = sval.val := by
            have : (decodeBanks d s k ct).sum ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩ = sval := by
              rw [hbs]
            exact h13_25.trans (congrArg ZMod.val this)
          have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
          let accTerm (a : ℕ) : ZMod (2 ^ k) :=
            if a ∈ I.circuit.acceptSet ⟨g, hg⟩ then
              signedOne sgn * st0.tbl ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩
                (sval - (a : ZMod (2 ^ k)))
            else 0
          let AInv (a : ℕ) (rgA : List ℕ) (ctA : List Bool) : Prop :=
            (∀ i < 26, rgA.getD i 0 = rg13.getD i 0) ∧ ctA.length = ct.length ∧
            (decodeBanks d s k ctA).sum = st0.sum ∧ (decodeBanks d s k ctA).tbl = st0.tbl ∧
            (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
              (decodeBanks d s k ctA).out ℓ' g' = (decodeBanks d s k ct).out ℓ' g' +
                if ℓ'.val = L ∧ g'.val = g then ∑ b ∈ Finset.range a, accTerm b else 0) ∧
            (∀ idx, flatBitCount d s k ≤ idx → ctA.getD idx false = ct.getD idx false)
          obtain ⟨rg30, ct1, hloopA, hB30, hlen30, hlt26, hcl1, hsum1, htbl1, hout1, hoth1⟩ :=
            Reaches.forLoop_init (P := symCvpProgram c) (w := I.encode) (B := B)
              (lInit := L_accum + 13) (lHead := L_accum + 14) (lBody := L_accum + 15)
              (lInc := L_accum + 29) (lExit := L_accum + 30) (idxReg := 26) (bound := m + 1)
              (boundE := add (reg 2) (const 1)) (codeAt_sym_accum c 13 (by decide))
              (codeAt_sym_accum c 14 (by decide)) (codeAt_sym_accum c 29 (by decide))
              (by simp [symCvpProgram]) hm1B AInv
              (fun _ _ _ _ ⟨h1, h2⟩ => ⟨fun i hi => (List.getD_set_ne (by omega)).trans (h1 i hi),
                h2⟩)
              (fun _ _ _ _ hI => by
                simp only [eval_add, eval_reg, eval_const, (hI.1 2 (by omega)).trans
                  ((h13_lt25 2 (by omega)).trans hEG.setup.r2), m])
              (fun a ha rgA ctA hBA hlenA h26A ⟨hltA, hclA, hsumA, htblA, houtA, hothA⟩ => by
                have hlt25 : ∀ i < 25, rgA.getD i 0 = rgG.getD i 0 :=
                  fun i hi => (hltA i (by omega)).trans (h13_lt25 i hi)
                have hEA := hEG.of_eq (by omega) hlt25
                have h22A : rgA.getD 22 0 = g := (hlt25 22 (by omega)).trans h22G
                have h25A : rgA.getD 25 0 = sval.val := (hltA 25 (by omega)).trans hsval_eq
                have hs15 := Reaches.inRead (w := I.encode) (cat := ctA) hBA hlenA
                  (codeAt_sym_accum c 15 (by decide))
                have hab := I.getElem?_encode_accept hg ha
                simp only [eval_add, eval_mul, eval_reg, eval_const, hEA.setup.r8, h22A,
                  hEA.setup.r2, h26A, hab] at hs15
                by_cases hmem : a ∈ I.circuit.acceptSet ⟨g, hg⟩
                · simp only [hmem, decide_true] at hs15
                  have ha_lt_2k : a < 2 ^ k := by
                    have hlt : m < 2 ^ k := Nat.lt_pow_succ_log_self (b := 2) (by decide) m
                    omega
                  let diffVal := (sval - (a : ZMod (2 ^ k))).val
                  have hsub_val : (sval.val + 2 ^ k - a) % 2 ^ k = diffVal := by
                    have hcast : (((sval.val + 2 ^ k - a) % 2 ^ k : ℕ) : ZMod (2 ^ k)) =
                        sval - (a : ZMod (2 ^ k)) := by
                      rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
                        ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
                    dsimp only [diffVal]
                    rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k))]
                  have hdiff_lt : diffVal < 2 ^ k := ZMod.val_lt _
                  have hdiff_slot : 2 + diffVal < 2 ^ k + 2 := by omega
                  obtain ⟨hs16, hB17, hlen17, h17_ne, h17_27⟩ :=
                    Reaches.assign_bound (w := I.encode)
                    (cat := ctA) (v := 2 + diffVal) hBA hlenA (codeAt_sym_accum c 16 (by decide))
                    (by simp only [eval_add, eval_const, eval_mod, eval_sub, eval_reg, h25A,
                          hEA.r12, h26A]; exact congrArg (2 + ·) hsub_val)
                    (by dsimp only [k, m] at hdiff_lt; omega)
                  have h17_lt27 : ∀ i < 27, (rgA.set 27 (2 + diffVal)).getD i 0 = rgA.getD i 0 :=
                    fun i hi => h17_ne i (by omega)
                  obtain ⟨rg29, ct2, haddRun, hB29, hlen29, hreg29, hcl2, hof2, hoth2⟩ :=
                    reaches_addCellBlock haddCode rfl (ss := 2 + diffVal) (ds := 0)
                      (Nat.lt_succ_of_le hLle) hg hdiff_slot
                      (Nat.lt_succ_of_le hLle) hg (Nat.zero_lt_succ _)
                      (by intro heq; simp at heq) hkB sgn
                      (fun x => x.getD 19 0 = L ∧ x.getD 22 0 = g ∧ x.getD 27 0 = 2 + diffVal)
                      (fun _ _ heq ⟨h1, h2, h3⟩ =>
                        ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2,
                         (heq 27 (by omega)).trans h3⟩)
                      (fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, h1, h2, rfl⟩)
                      (rgA.set 27 (2 + diffVal)) ctA hB17 hlen17
                      ((h17_lt27 1 (by omega)).trans hEA.setup.r1)
                      ((h17_lt27 11 (by omega)).trans hEA.r11)
                      ((h17_lt27 12 (by omega)).trans hEA.r12)
                      ((h17_lt27 20 (by omega)).trans ((hlt25 20 (by omega)).trans h20G))
                      ⟨(h17_lt27 19 (by omega)).trans ((hlt25 19 (by omega)).trans h19G),
                       (h17_lt27 22 (by omega)).trans h22A, h17_27 (by simp [symCvpProgram])⟩
                      (hclA.symm ▸ hCG)
                  obtain ⟨hout2, hsum2, htbl2, htail2⟩ := decodeBanks_update_cell (d := d)
                    (Nat.lt_succ_of_le hLle) hg (Nat.zero_lt_succ _) hof2 hoth2
                  have hsrc_eq : ofBits (cellBits s k ctA L g (2 + diffVal)) =
                      st0.tbl ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩ (sval - (a : ZMod (2 ^ k))) := by
                    simpa only [decodeBanks_tbl_eq, diffVal] using
                      congrFun (congrFun (congrFun htblA ⟨L, Nat.lt_succ_of_le hLle⟩) ⟨g, hg⟩)
                        (sval - (a : ZMod (2 ^ k)))
                  refine ⟨rg29, ct2, (hs15.trans hs16).trans haddRun, hB29, hlen29,
                    (hreg29 26 (by omega)).trans ((h17_lt27 26 (by omega)).trans h26A),
                    fun i hi => (hreg29 i (by omega)).trans
                      ((h17_lt27 i (by omega)).trans (hltA i hi)),
                    hcl2.trans hclA, (by funext ℓ' g'; rw [hsum2, hsumA]; simp),
                    (by funext ℓ' g' y; rw [htbl2, htblA]
                        simp [show (0 : ℕ) ≠ 2 + y.val by omega]),
                    fun ℓ' g' => ?_, fun idx hidx => (htail2 idx hidx).trans (hothA idx hidx)⟩
                  rw [hout2, houtA, hsrc_eq, add_assoc]; congr 1
                  by_cases hlg : ℓ'.val = L ∧ g'.val = g
                  · rw [Finset.sum_range_succ]; simp [hlg, accTerm, hmem]
                  · simp [hlg]
                · simp only [hmem, decide_false] at hs15
                  refine ⟨rgA, ctA, hs15, hBA, hlenA, h26A, hltA, hclA, hsumA, htblA,
                    fun ℓ' g' => ?_, hothA⟩
                  rw [houtA]; congr 1
                  by_cases hlg : ℓ'.val = L ∧ g'.val = g
                  · rw [Finset.sum_range_succ]; simp [hlg, accTerm, hmem]
                  · simp [hlg])
              rg13 ct hB13 hlen13
              ⟨fun _ _ => rfl, rfl, hbs, hbt, fun _ _ => by simp, fun _ _ => rfl⟩
          have hsum_acc : (∑ b ∈ Finset.range (m + 1), accTerm b) =
              signedOne sgn * ∑ a ∈ I.circuit.acceptSet ⟨g, hg⟩,
                st0.tbl ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩ (sval - (a : ZMod (2 ^ k))) := by
            simp only [accTerm, ← Finset.sum_filter, Finset.mul_sum]
            have hsub : (Finset.range (m + 1)).filter (· ∈ I.circuit.acceptSet ⟨g, hg⟩) =
                I.circuit.acceptSet ⟨g, hg⟩ := by
              ext a
              simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
              intro ha
              have hle := (I.circuit.acceptSet_le ⟨g, hg⟩ hact.1 a ha).trans
                (I.circuit.children_length_le ⟨g, hg⟩ hact.1)
              omega
            rw [hsub]
          refine ⟨rg30, ct1, (hgrd.trans hread).trans hloopA, hB30, hlen30,
            fun i hi => (hlt26 i (by omega)).trans (h13_lt25 i (by omega)), hcl1.trans hclG,
            ⟨hsum1, htbl1, fun ℓ' g' => ?_⟩,
            fun idx hidx => (hoth1 idx hidx).trans (hothG idx hidx)⟩
          rw [hout1, hbo, add_assoc]; congr 1
          by_cases hlg : ℓ'.val = L ∧ g'.val = g
          · rcases hlg with ⟨hℓe, hge⟩
            have hℓf : ℓ' = ⟨L, Nat.lt_succ_of_le hLle⟩ := Fin.ext hℓe
            have hgf : g' = ⟨g, hg⟩ := Fin.ext hge
            subst hℓf hgf
            simp only [Nat.lt_irrefl, hact, and_self, and_false, false_and, ↓reduceIte,
              zero_add, Nat.lt_succ_self]
            exact hsum_acc
          · simp only [hlg, ↓reduceIte, add_zero]
            exact if_congr ⟨fun h => ⟨h.1, by omega, h.2.2⟩,
              fun h => ⟨h.1, by have : g'.val ≠ g := fun he => hlg ⟨h.1, he⟩; omega, h.2.2⟩⟩ rfl rfl
        · simp only [hact, ↓reduceIte] at hgrd
          refine ⟨rgG, ct, hgrd, hBG, hlenG, fun _ _ => rfl, hclG, ⟨hbs, hbt, fun ℓ' g' => ?_⟩,
            hothG⟩
          rw [hbo]; congr 1
          refine if_congr ⟨fun h => ⟨h.1, by omega, h.2.2⟩,
            fun ⟨h1, h2, h3⟩ => ⟨h1, ?_, h3⟩⟩ rfl rfl
          by_contra hne
          have hgf : g' = ⟨g, hg⟩ := Fin.ext (show g'.val = g by omega)
          subst hgf; exact hact h3)
      hB hlen hE h19 h20
  refine ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ?_, hoth'⟩
  refine LayerBankState.ext ?_ hsum' htbl'
  funext ℓ' g'
  rw [hout' ℓ' g']
  simp only [accumLookup, LayerBankState.addOut, Function.update_apply, g'.isLt, true_and]
  by_cases hℓ : ℓ' = ⟨L, Nat.lt_succ_of_le hLle⟩
  · subst hℓ; dsimp only [d, s, k, st0]; simp
  · have hne : ℓ'.val ≠ L := fun h => hℓ (Fin.ext h)
    dsimp only [d, s, k, st0]; simp [hℓ, hne]

/-! ### Section 7: Iterative stack machine, top-level driver, and `symCircuitValueLang ∈ CL` -/

private theorem encodeSymFrame_mod9 (dir : Bool) {ph : ℕ} (hph : ph < 9) :
    encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩ % 9 = ph := by
  unfold encodeSymFrame; cases dir <;> simp <;> omega

private theorem encodeSymFrame_div9 (dir : Bool) {ph : ℕ} (hph : ph < 9) :
    encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩ / 9 = if dir then 1 else 0 := by
  unfold encodeSymFrame; cases dir <;> simp <;> omega

private theorem encodeSymStack_push_next {d B ph : ℕ} (h19B : 19 ^ (d + 1) ≤ B)
    (dir : Bool) (hph : ph < 9) (hph8 : ph < 8)
    (rest : List SymLayerFrame) (hrest_lt : rest.length < d) :
    encodeSymStack rest * 19 + (encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩ + 2) =
      encodeSymStack (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
    encodeSymStack (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ≤ B :=
  ⟨by cases dir <;> (simp only [encodeSymStack, encodeStackBase, encodeSymFrame,
      Bool.false_eq_true, ↓reduceIte]; omega),
   ((encodeSymStack_lt_pow _).le.trans
      (Nat.pow_le_pow_right (by decide) (by simp; omega))).trans h19B⟩

private theorem symCvp_addChildSums_call (c : ℕ) (I : SymCircuitValueInstance)
    {B k' l₁ l₂ tag : ℕ} {e₁ e₂ : Expr} (hLle : k' + 1 ≤ I.circuit.maxDepth)
    (hsB : I.circuit.numGates ≤ B) (hm1B : I.circuit.maxFanIn + 1 ≤ B)
    (hkB : Nat.log 2 I.circuit.maxFanIn + 1 ≤ B) (sgn : Bool)
    (hi₁ : (symCvpProgram c).instr l₁ = .assign 20 e₁ l₂)
    (hi₂ : (symCvpProgram c).instr l₂ = .assign 21 e₂ L_addCh)
    (rg : List ℕ) (ct : List Bool) (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30)
    (hE : EvalRegs I rg) (h19 : rg.getD 19 0 = k' + 1)
    (he₁ : e₁.eval rg = if sgn then 1 else 0) (hsgnB : (if sgn then 1 else 0) ≤ B)
    (he₂ : e₂.eval (rg.set 20 (if sgn then 1 else 0)) = tag) (htagB : tag ≤ B)
    (hclen : flatBitCount I.circuit.maxDepth I.circuit.numGates
      (Nat.log 2 I.circuit.maxFanIn + 1) ≤ ct.length) :
    let d := I.circuit.maxDepth
    let s := I.circuit.numGates
    let k := Nat.log 2 I.circuit.maxFanIn + 1
    ∃ rgX ct1,
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨l₁, rg, ct⟩ ⟨L_addChExit, rgX, ct1⟩ ∧
      (∀ x ∈ rgX, x ≤ B) ∧ rgX.length = 30 ∧
      (∀ i < 20, rgX.getD i 0 = rg.getD i 0) ∧ rgX.getD 21 0 = tag ∧
      ct1.length = ct.length ∧
      decodeBanks d s k ct1 =
        addChildSums I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ ⟨k', by omega⟩ sgn
          (decodeBanks d s k ct) ∧
      (∀ idx, flatBitCount d s k ≤ idx → ct1.getD idx false = ct.getD idx false) := by
  obtain ⟨hs12, hBC, hlenC, hC_ne, hC_20, hC_21⟩ := symCvp_assign_pair (w := I.encode) (cat := ct)
    (v₁ := if sgn then 1 else 0) (v₂ := tag) hB hlen hi₁ hi₂ he₁ hsgnB he₂ htagB
  have hC_lt20 : ∀ i < 20, ((rg.set 20 (if sgn then 1 else 0)).set 21 tag).getD i 0 = rg.getD i 0 :=
    fun i hi => hC_ne i (by omega) (by omega)
  obtain ⟨rgX, ct1, hadd, hBX, hlenX, hregX, hcl1, hdec1, hoth1⟩ :=
    reaches_addChildSums c I (by omega) hLle hsB (by omega) hkB sgn _ ct hBC hlenC
      (hE.of_eq (k := 13) le_rfl fun i hi => hC_lt20 i (by omega))
      ((hC_lt20 19 (by omega)).trans h19) (hC_20 (by decide) (by decide)) hclen
  exact ⟨rgX, ct1, hs12.trans hadd, hBX, hlenX,
    fun i hi => (hregX i (by omega)).trans (hC_lt20 i hi),
    (hregX 21 (by omega)).trans (hC_21 (by decide)),
    hcl1, by simpa only [Nat.add_sub_cancel] using hdec1, hoth1⟩

private theorem reaches_symIter_mid (c : ℕ) (I : SymCircuitValueInstance) {B k' ph : ℕ}
    (hLle : k' + 1 ≤ I.circuit.maxDepth) (hsB : I.circuit.numGates ≤ B)
    (hm1B : I.circuit.maxFanIn + 1 ≤ B) (hkB : (Nat.log 2 I.circuit.maxFanIn + 1) ≤ B)
    (h2k2B : 2 ^ (Nat.log 2 I.circuit.maxFanIn + 1) + 2 ≤ B)
    (h19_ge : 19 ≤ B)
    (dir : Bool) (hph : ph < 9) (hph8 : ph < 8) (heven : ph % 2 = 0) (hphpos : 0 < ph)
    (r4 : List ℕ) (cat : List Bool)
    (hB4 : ∀ x ∈ r4, x ≤ B) (hlen4 : r4.length = 30) (hE4 : EvalRegs I r4)
    (h4_18 : r4.getD 18 0 = encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩)
    (h4_19 : r4.getD 19 0 = k' + 1)
    (hclen : flatBitCount I.circuit.maxDepth I.circuit.numGates
      (Nat.log 2 I.circuit.maxFanIn + 1) ≤ cat.length) :
    let d := I.circuit.maxDepth
    let s := I.circuit.numGates
    let k := Nat.log 2 I.circuit.maxFanIn + 1
    let midOp :=
      if ph / 2 = 1 then accumLookup I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ dir
      else if ph / 2 = 2 then bumpTbl I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ false
      else accumLookup I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ (!dir)
    ∃ rgM ct2,
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨L_dispatch + 7, r4, cat⟩ ⟨L_afterMid, rgM, ct2⟩ ∧
      (∀ x ∈ rgM, x ≤ B) ∧ rgM.length = 30 ∧
      (∀ i < 20, rgM.getD i 0 = r4.getD i 0) ∧
      ct2.length = cat.length ∧
      decodeBanks d s k ct2 =
        midOp (addChildSums I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ ⟨k', by omega⟩ true
          (decodeBanks d s k cat)) ∧
      (∀ idx, flatBitCount d s k ≤ idx → ct2.getD idx false = cat.getD idx false) := by
  intro d s k midOp
  have hLpos : 1 ≤ k' + 1 := by omega
  have hdir_div := encodeSymFrame_div9 dir hph
  have hph_mod := encodeSymFrame_mod9 dir hph
  have hs7 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 7 (by decide))
  simp only [eval_mod, eval_reg, eval_const, h4_18, hph_mod, hph8, ↓reduceIte] at hs7
  have hs10 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 10 (by decide))
  simp only [eval_const, eval_mod, eval_reg, h4_18, hph_mod, heven, Nat.lt_irrefl,
    ↓reduceIte] at hs10
  have hs11 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 11 (by decide))
  simp only [eval_const, eval_mod, eval_reg, h4_18, hph_mod, hphpos, ↓reduceIte] at hs11
  obtain ⟨rgX, ct1, hadd1, hBX, hlenX, hX_lt20, hX21, hcl1, hdec1', hoth1⟩ :=
    symCvp_addChildSums_call c I (tag := ph / 2) hLle hsB hm1B hkB true
      (codeAt_sym_dispatch c 14 (by decide)) (codeAt_sym_dispatch c 15 (by decide)) r4 cat hB4
      hlen4 hE4 h4_19 rfl (by simp only [↓reduceIte]; omega)
      (by simp only [eval_div, eval_mod, eval_reg, eval_const,
            List.getD_set_ne (show 20 ≠ 18 by decide), h4_18, hph_mod])
      (by omega) hclen
  have hpreX := ((hs7.trans hs10).trans hs11).trans hadd1
  have hs25 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX (codeAt_sym_addCh c 25 (by decide))
  simp only [eval_const, eval_reg, hX21, show 0 < ph / 2 by omega, ↓reduceIte] at hs25
  have hs26 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX (codeAt_sym_addCh c 26 (by decide))
  simp only [eval_reg, eval_const, hX21] at hs26
  have hdiv3 : ph / 2 = 1 ∨ ph / 2 = 2 ∨ ph / 2 = 3 := by omega
  rcases hdiv3 with h1 | h2 | h3
  · simp only [h1, show 1 < 2 by decide, ↓reduceIte] at hs26
    obtain ⟨hs29, hBM0, hlenM0, hM_ne, hM_20⟩ := Reaches.assign_bound (w := I.encode) (cat := ct1)
      (v := if dir then 1 else 0) hBX hlenX (codeAt_sym_addCh c 29 (by decide))
      (by simp only [eval_div, eval_reg, eval_const, hX_lt20 18 (by omega), h4_18, hdir_div])
      (by split_ifs <;> omega)
    have hM_lt20 : ∀ i < 20, (rgX.set 20 (if dir then 1 else 0)).getD i 0 = r4.getD i 0 :=
      fun i hi => (hM_ne i (by omega)).trans (hX_lt20 i hi)
    obtain ⟨rgM, ct2, hmid, hBM, hlenM, hregM, hcl2, hdec2, hoth2⟩ :=
      reaches_accumLookup c I hLpos hLle hsB hm1B hkB h2k2B dir _ ct1 hBM0 hlenM0
        (hE4.of_eq (k := 13) le_rfl fun i hi => hM_lt20 i (by omega))
        ((hM_lt20 19 (by omega)).trans h4_19) (hM_20 (by simp [symCvpProgram])) (hcl1.symm ▸ hclen)
    refine ⟨rgM, ct2, (((hpreX.trans hs25).trans hs26).trans hs29).trans hmid, hBM, hlenM,
      fun i hi => (hregM i (by omega)).trans (hM_lt20 i hi), hcl2.trans hcl1, ?_,
      fun idx hidx => (hoth2 idx hidx).trans (hoth1 idx hidx)⟩
    rw [hdec2, hdec1']; dsimp only [midOp]; simp only [h1, ↓reduceIte]; rfl
  · simp only [h2, show ¬ 2 < 2 by decide, ↓reduceIte] at hs26
    have hs27 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX
      (codeAt_sym_addCh c 27 (by decide))
    simp only [eval_reg, eval_const, hX21, h2, show 2 < 3 by decide, ↓reduceIte] at hs27
    obtain ⟨hs30, hBM0, hlenM0, hM_ne, hM_20⟩ := Reaches.assign_bound (w := I.encode) (cat := ct1)
      (v := 0) hBX hlenX (codeAt_sym_addCh c 30 (by decide)) rfl (Nat.zero_le _)
    have hM_lt20 : ∀ i < 20, (rgX.set 20 0).getD i 0 = r4.getD i 0 :=
      fun i hi => (hM_ne i (by omega)).trans (hX_lt20 i hi)
    obtain ⟨rgM, ct2, hmid, hBM, hlenM, hregM, hcl2, hdec2, hoth2⟩ :=
      reaches_bumpTbl c I hLpos hLle hsB hkB (by omega) false _ ct1 hBM0 hlenM0
        (hE4.of_eq (k := 13) le_rfl fun i hi => hM_lt20 i (by omega))
        ((hM_lt20 19 (by omega)).trans h4_19) (hM_20 (by simp [symCvpProgram])) (hcl1.symm ▸ hclen)
    refine ⟨rgM, ct2, ((((hpreX.trans hs25).trans hs26).trans hs27).trans hs30).trans hmid, hBM,
      hlenM, fun i hi => (hregM i (by omega)).trans (hM_lt20 i hi), hcl2.trans hcl1, ?_,
      fun idx hidx => (hoth2 idx hidx).trans (hoth1 idx hidx)⟩
    rw [hdec2, hdec1']; dsimp only [midOp]
    simp only [h2, show ¬ (2 = 1) by decide, ↓reduceIte]; rfl
  · simp only [h3, show ¬ 3 < 2 by decide, ↓reduceIte] at hs26
    have hs27 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX
      (codeAt_sym_addCh c 27 (by decide))
    simp only [eval_reg, eval_const, hX21, h3, show ¬ 3 < 3 by decide, ↓reduceIte] at hs27
    have hs28 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX
      (codeAt_sym_addCh c 28 (by decide))
    simp only [eval_reg, eval_const, hX21, h3, show 3 < 4 by decide, ↓reduceIte] at hs28
    have hnotd : 1 - (if dir then 1 else 0) = if !dir then 1 else 0 := by cases dir <;> rfl
    obtain ⟨hs31, hBM0, hlenM0, hM_ne, hM_20⟩ := Reaches.assign_bound (w := I.encode) (cat := ct1)
      (v := if !dir then 1 else 0) hBX hlenX (codeAt_sym_addCh c 31 (by decide))
      (by simp only [eval_sub, eval_const, eval_div, eval_reg, hX_lt20 18 (by omega), h4_18,
            hdir_div, hnotd])
      (by split_ifs <;> omega)
    have hM_lt20 : ∀ i < 20, (rgX.set 20 (if !dir then 1 else 0)).getD i 0 = r4.getD i 0 :=
      fun i hi => (hM_ne i (by omega)).trans (hX_lt20 i hi)
    obtain ⟨rgM, ct2, hmid, hBM, hlenM, hregM, hcl2, hdec2, hoth2⟩ :=
      reaches_accumLookup c I hLpos hLle hsB hm1B hkB h2k2B (!dir) _ ct1 hBM0 hlenM0
        (hE4.of_eq (k := 13) le_rfl fun i hi => hM_lt20 i (by omega))
        ((hM_lt20 19 (by omega)).trans h4_19) (hM_20 (by simp [symCvpProgram])) (hcl1.symm ▸ hclen)
    refine ⟨rgM, ct2,
      (((((hpreX.trans hs25).trans hs26).trans hs27).trans hs28).trans hs31).trans hmid, hBM, hlenM,
      fun i hi => (hregM i (by omega)).trans (hM_lt20 i hi), hcl2.trans hcl1, ?_,
      fun idx hidx => (hoth2 idx hidx).trans (hoth1 idx hidx)⟩
    rw [hdec2, hdec1']; dsimp only [midOp]
    simp only [h3, show ¬ (3 = 1) by decide, show ¬ (3 = 2) by decide, ↓reduceIte]; rfl

private theorem reaches_symIter_phase0 (c : ℕ) (I : SymCircuitValueInstance) {B k' : ℕ}
    (hLle : k' + 1 ≤ I.circuit.maxDepth) (hsB : I.circuit.numGates ≤ B)
    (hn1B : I.circuit.numInputs + 1 ≤ B) (hkB : (Nat.log 2 I.circuit.maxFanIn + 1) ≤ B)
    (h2k2B : 2 ^ (Nat.log 2 I.circuit.maxFanIn + 1) + 2 ≤ B) (h19_ge : 19 ≤ B)
    (dir : Bool) (r4 : List ℕ) (cat : List Bool)
    (hB4 : ∀ x ∈ r4, x ≤ B) (hlen4 : r4.length = 30) (hE4 : EvalRegs I r4)
    (h4_18 : r4.getD 18 0 = encodeSymFrame ⟨dir, ⟨0, by decide⟩⟩)
    (h4_19 : r4.getD 19 0 = k' + 1)
    (hclen : flatBitCount I.circuit.maxDepth I.circuit.numGates
      (Nat.log 2 I.circuit.maxFanIn + 1) ≤ cat.length) :
    let d := I.circuit.maxDepth
    let s := I.circuit.numGates
    let k := Nat.log 2 I.circuit.maxFanIn + 1
    let L : Fin (d + 1) := ⟨k' + 1, Nat.lt_succ_of_le hLle⟩
    ∃ rgM ct2,
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨L_dispatch + 7, r4, cat⟩ ⟨L_afterMid, rgM, ct2⟩ ∧
      (∀ x ∈ rgM, x ≤ B) ∧ rgM.length = 30 ∧
      (∀ i < 20, rgM.getD i 0 = r4.getD i 0) ∧
      ct2.length = cat.length ∧
      decodeBanks d s k ct2 =
        bumpTbl I.circuit L true (applyLeaves I.circuit I.input L dir (decodeBanks d s k cat)) ∧
      (∀ idx, flatBitCount d s k ≤ idx → ct2.getD idx false = cat.getD idx false) := by
  intro d s k L
  have hLpos : 1 ≤ k' + 1 := by omega
  have hdir_div := encodeSymFrame_div9 dir (by decide : 0 < 9)
  have hph_mod := encodeSymFrame_mod9 dir (by decide : 0 < 9)
  have hs7 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 7 (by decide))
  simp only [eval_mod, eval_reg, eval_const, h4_18, hph_mod, show 0 < 8 by decide,
    ↓reduceIte] at hs7
  have hs10 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 10 (by decide))
  simp only [eval_const, eval_mod, eval_reg, h4_18, hph_mod, show ¬ 0 < 0 % 2 by decide,
    ↓reduceIte] at hs10
  have hs11 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 11 (by decide))
  simp only [eval_const, eval_mod, eval_reg, h4_18, hph_mod, Nat.lt_irrefl, ↓reduceIte] at hs11
  obtain ⟨hs123, hBA, hlenA, hA_ne, hA_20, hA_21⟩ := symCvp_assign_pair (w := I.encode) (cat := cat)
    (v₁ := if dir then 1 else 0) (v₂ := 1) hB4 hlen4 (codeAt_sym_dispatch c 12 (by decide))
    (codeAt_sym_dispatch c 13 (by decide))
    (by simp only [eval_div, eval_reg, eval_const, h4_18, hdir_div])
    (by split_ifs <;> omega) rfl (by omega)
  have hA_lt20 : ∀ i < 20, ((r4.set 20 (if dir then 1 else 0)).set 21 1).getD i 0 = r4.getD i 0 :=
    fun i hi => hA_ne i (by omega) (by omega)
  obtain ⟨rgE, ct1, happ, hBE, hlenE, hregE, hcl1, hdec1, hoth1⟩ :=
    reaches_applyLeaves c I hLle hsB hn1B hkB dir _ cat hBA hlenA
      (hE4.of_eq (k := 13) le_rfl fun i hi => hA_lt20 i (by omega))
      ((hA_lt20 19 (by omega)).trans h4_19) (hA_20 (by decide) (by decide)) hclen
  have hE21 : rgE.getD 21 0 = 1 := (hregE 21 (by omega)).trans (hA_21 (by decide))
  have hsE20 := Reaches.lt (w := I.encode) (cat := ct1) hBE hlenE
    (codeAt_sym_apply c 20 (by decide))
  simp only [eval_const, eval_reg, hE21, Nat.zero_lt_one, ↓reduceIte] at hsE20
  obtain ⟨hsE21, hBB, hlenB, hB_ne, hB_20⟩ := Reaches.assign_bound (w := I.encode) (cat := ct1)
    (v := 1) hBE hlenE (codeAt_sym_apply c 21 (by decide)) rfl (by omega)
  have hB_lt20 : ∀ i < 20, (rgE.set 20 1).getD i 0 = r4.getD i 0 :=
    fun i hi => (hB_ne i (by omega)).trans ((hregE i (by omega)).trans (hA_lt20 i hi))
  obtain ⟨rgM, ct2, hbmp, hBM, hlenM, hregM, hcl2, hdec2, hoth2⟩ :=
    reaches_bumpTbl c I hLpos hLle hsB hkB (by omega) true _ ct1 hBB hlenB
      (hE4.of_eq (k := 13) le_rfl fun i hi => hB_lt20 i (by omega))
      ((hB_lt20 19 (by omega)).trans h4_19) (hB_20 (by simp [symCvpProgram])) (hcl1.symm ▸ hclen)
  exact ⟨rgM, ct2,
    ((((((hs7.trans hs10).trans hs11).trans hs123).trans happ).trans hsE20).trans hsE21).trans hbmp,
    hBM, hlenM, fun i hi => (hregM i (by omega)).trans (hB_lt20 i hi), hcl2.trans hcl1,
    by rw [hdec2, hdec1], fun idx hidx => (hoth2 idx hidx).trans (hoth1 idx hidx)⟩

private theorem reaches_symIter_odd (c : ℕ) (I : SymCircuitValueInstance) {B ph : ℕ}
    (h19B : 19 ^ (I.circuit.maxDepth + 1) ≤ B)
    (dir : Bool) (hph : ph < 9) (hph8 : ph < 8) (hodd : ph % 2 = 1)
    (rest : List SymLayerFrame) (hrest_lt : rest.length < I.circuit.maxDepth)
    (r4 : List ℕ) (cat : List Bool)
    (hB4 : ∀ x ∈ r4, x ≤ B) (hlen4 : r4.length = 30)
    (h4_16 : r4.getD 16 0 = encodeSymStack rest) (h4_17 : r4.getD 17 0 = rest.length)
    (h4_18 : r4.getD 18 0 = encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩) :
    let cd : Bool := decide (ph / 2 % 2 = 0)
    ∃ rg', (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨L_dispatch + 7, r4, cat⟩ ⟨L_dispatch, rg', cat⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
      (∀ i < 16, rg'.getD i 0 = r4.getD i 0) ∧
      rg'.getD 16 0 =
        encodeSymStack (⟨cd, ⟨0, by decide⟩⟩ :: ⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
      rg'.getD 17 0 = rest.length + 1 := by
  intro cd
  have hph_mod := encodeSymFrame_mod9 dir hph
  obtain ⟨hnext_enc, hpush1_B⟩ := encodeSymStack_push_next h19B dir hph hph8 rest hrest_lt
  have hpush2_B :
      encodeSymStack (⟨cd, ⟨0, by decide⟩⟩ :: ⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ≤ B :=
    ((encodeSymStack_lt_pow _).le.trans
      (Nat.pow_le_pow_right (by decide) (by simp; omega))).trans h19B
  have hlen_B : rest.length + 1 ≤ B := by
    have h1 : rest.length + 1 ≤ 19 ^ (I.circuit.maxDepth + 1) := by
      have := Nat.lt_pow_self (a := 19) (by decide) (n := I.circuit.maxDepth + 1); omega
    exact h1.trans h19B
  have hs7 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 7 (by decide))
  simp only [eval_mod, eval_reg, eval_const, h4_18, hph_mod, hph8, ↓reduceIte] at hs7
  have hs10 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 10 (by decide))
  simp only [eval_const, eval_mod, eval_reg, h4_18, hph_mod, hodd, Nat.zero_lt_one,
    ↓reduceIte] at hs10
  let s1 := encodeSymStack (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest)
  obtain ⟨hs16, hB17, hlen17, h17_ne, h17_16'⟩ := Reaches.assign_bound (w := I.encode) (cat := cat)
    (v := s1) hB4 hlen4 (codeAt_sym_dispatch c 16 (by decide))
    (by simp only [eval_add, eval_mul, eval_reg, eval_const, h4_16, h4_18, hnext_enc, s1]) hpush1_B
  have h17_18 : (r4.set 16 s1).getD 18 0 = encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩ :=
    (h17_ne 18 (by decide)).trans h4_18
  have h17_16 : (r4.set 16 s1).getD 16 0 = s1 := h17_16' (by simp [symCvpProgram])
  have hs17 := Reaches.lt (w := I.encode) (cat := cat) hB17 hlen17
    (codeAt_sym_dispatch c 17 (by decide))
  simp only [eval_const, eval_mod, eval_div, eval_reg, h17_18, hph_mod] at hs17
  let s2 := encodeSymStack (⟨cd, ⟨0, by decide⟩⟩ :: ⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest)
  let r20 := (r4.set 16 s1).set 16 s2
  have hto20 : (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
      ⟨L_dispatch + 17, r4.set 16 s1, cat⟩ ⟨L_dispatch + 20, r20, cat⟩ := by
    have hpush_step : ∀ {l δ : ℕ},
        (symCvpProgram c).instr l = .assign 16 (add (mul (reg 16) (const 19)) (const δ))
          (L_dispatch + 20) →
        s1 * 19 + δ = s2 →
        (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨l, r4.set 16 s1, cat⟩ ⟨L_dispatch + 20, r20, cat⟩ := fun hi hδ =>
      (Reaches.assign_bound (w := I.encode) (cat := cat) (v := s2) hB17 hlen17 hi
        (by simp only [eval_add, eval_mul, eval_reg, eval_const, h17_16, hδ]) hpush2_B).1
    by_cases hdiv0 : ph / 2 % 2 = 0
    · simp only [hdiv0, Nat.lt_irrefl, ↓reduceIte] at hs17
      exact hs17.trans (hpush_step (codeAt_sym_dispatch c 18 (by decide))
        (by simp [s2, s1, cd, hdiv0, encodeStackBase, encodeSymFrame]))
    · simp only [show 0 < ph / 2 % 2 by omega, ↓reduceIte] at hs17
      exact hs17.trans (hpush_step (codeAt_sym_dispatch c 19 (by decide))
        (by simp [s2, s1, cd, hdiv0, encodeStackBase, encodeSymFrame]))
  have hB20 : ∀ x ∈ r20, x ≤ B := List.forall_mem_set_of_forall_mem hB17 hpush2_B
  have hlen20 : r20.length = 30 := by simpa [r20, symCvpProgram] using hlen17
  obtain ⟨hs20, hB', hlen', h20_ne, h20_17'⟩ := Reaches.assign_bound (w := I.encode) (cat := cat)
    (v := rest.length + 1) hB20 hlen20 (codeAt_sym_dispatch c 20 (by decide))
    (by simp only [eval_add, eval_reg, eval_const, r20, List.getD_set_ne (show 16 ≠ 17 by decide),
          h4_17]) hlen_B
  exact ⟨r20.set 17 (rest.length + 1), (((hs7.trans hs10).trans hs16).trans hto20).trans hs20,
    hB', hlen', fun i hi => (h20_ne i (by omega)).trans
      ((List.getD_set_ne (show 16 ≠ i by omega)).trans (h17_ne i (by omega))),
    (h20_ne 16 (by decide)).trans
      (List.getD_set_self (show 16 < (r4.set 16 s1).length by simp [hlen4])),
    h20_17' (by simp [symCvpProgram])⟩

private theorem reaches_symIter_phase8 (c : ℕ) (I : SymCircuitValueInstance) {B k' : ℕ}
    (hLle : k' + 1 ≤ I.circuit.maxDepth) (hsB : I.circuit.numGates ≤ B)
    (hm1B : I.circuit.maxFanIn + 1 ≤ B)
    (hkB : (Nat.log 2 I.circuit.maxFanIn + 1) ≤ B) (h19_ge : 19 ≤ B)
    (dir : Bool) (r4 : List ℕ) (cat : List Bool)
    (hB4 : ∀ x ∈ r4, x ≤ B) (hlen4 : r4.length = 30) (hE4 : EvalRegs I r4)
    (h4_18 : r4.getD 18 0 = encodeSymFrame ⟨dir, ⟨8, by decide⟩⟩)
    (h4_19 : r4.getD 19 0 = k' + 1)
    (hclen : flatBitCount I.circuit.maxDepth I.circuit.numGates
      (Nat.log 2 I.circuit.maxFanIn + 1) ≤ cat.length) :
    let d := I.circuit.maxDepth
    let s := I.circuit.numGates
    let k := Nat.log 2 I.circuit.maxFanIn + 1
    ∃ rgX ct1,
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨L_dispatch + 7, r4, cat⟩ ⟨L_popRest, rgX, ct1⟩ ∧
      (∀ x ∈ rgX, x ≤ B) ∧ rgX.length = 30 ∧
      (∀ i < 20, rgX.getD i 0 = r4.getD i 0) ∧
      ct1.length = cat.length ∧
      decodeBanks d s k ct1 =
        addChildSums I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ ⟨k', by omega⟩ true
          (decodeBanks d s k cat) ∧
      (∀ idx, flatBitCount d s k ≤ idx → ct1.getD idx false = cat.getD idx false) := by
  intro d s k
  have hph_mod := encodeSymFrame_mod9 dir (by decide : 8 < 9)
  have hs7 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 7 (by decide))
  simp only [eval_mod, eval_reg, eval_const, h4_18, hph_mod, Nat.lt_irrefl, ↓reduceIte] at hs7
  obtain ⟨rgX, ct1, hadd, hBX, hlenX, hX_lt20, hX21, hcl1, hdec1, hoth1⟩ :=
    symCvp_addChildSums_call c I (tag := 4) hLle hsB hm1B hkB true
      (codeAt_sym_dispatch c 8 (by decide)) (codeAt_sym_dispatch c 9 (by decide)) r4 cat hB4 hlen4
      hE4 h4_19 rfl (by simp only [↓reduceIte]; omega) rfl (by omega) hclen
  have hs25 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX (codeAt_sym_addCh c 25 (by decide))
  simp only [eval_const, eval_reg, hX21, show 0 < 4 by decide, ↓reduceIte] at hs25
  have hs26 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX (codeAt_sym_addCh c 26 (by decide))
  simp only [eval_reg, eval_const, hX21, show ¬ 4 < 2 by decide, ↓reduceIte] at hs26
  have hs27 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX (codeAt_sym_addCh c 27 (by decide))
  simp only [eval_reg, eval_const, hX21, show ¬ 4 < 3 by decide, ↓reduceIte] at hs27
  have hs28 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX (codeAt_sym_addCh c 28 (by decide))
  simp only [eval_reg, eval_const, hX21, Nat.lt_irrefl, ↓reduceIte] at hs28
  exact ⟨rgX, ct1, ((((hs7.trans hadd).trans hs25).trans hs26).trans hs27).trans hs28,
    hBX, hlenX, hX_lt20, hcl1, hdec1, hoth1⟩

private theorem reaches_symIter_finishEven (c : ℕ) (I : SymCircuitValueInstance) {B k' ph : ℕ}
    (hLle : k' + 1 ≤ I.circuit.maxDepth) (hsB : I.circuit.numGates ≤ B)
    (hm1B : I.circuit.maxFanIn + 1 ≤ B) (hkB : (Nat.log 2 I.circuit.maxFanIn + 1) ≤ B)
    (h19B : 19 ^ (I.circuit.maxDepth + 1) ≤ B)
    (dir : Bool) (hph : ph < 9) (hph8 : ph < 8)
    (rest : List SymLayerFrame) (hrest_lt : rest.length < I.circuit.maxDepth)
    (rgM : List ℕ) (ctM : List Bool)
    (hBM : ∀ x ∈ rgM, x ≤ B) (hlenM : rgM.length = 30) (hEM : EvalRegs I rgM)
    (hM16 : rgM.getD 16 0 = encodeSymStack rest) (hM17 : rgM.getD 17 0 = rest.length)
    (hM18 : rgM.getD 18 0 = encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩) (hM19 : rgM.getD 19 0 = k' + 1)
    (hCM : flatBitCount I.circuit.maxDepth I.circuit.numGates
      (Nat.log 2 I.circuit.maxFanIn + 1) ≤ ctM.length) :
    let d := I.circuit.maxDepth
    let s := I.circuit.numGates
    let k := Nat.log 2 I.circuit.maxFanIn + 1
    ∃ rg' ct',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨L_afterMid, rgM, ctM⟩ ⟨L_dispatch, rg', ct'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
      (∀ i < 16, rg'.getD i 0 = rgM.getD i 0) ∧
      rg'.getD 16 0 = encodeSymStack (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
      rg'.getD 17 0 = rest.length ∧
      ct'.length = ctM.length ∧
      decodeBanks d s k ct' =
        addChildSums I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ ⟨k', by omega⟩ false
          (decodeBanks d s k ctM) ∧
      (∀ idx, flatBitCount d s k ≤ idx → ct'.getD idx false = ctM.getD idx false) := by
  intro d s k
  obtain ⟨hnext_enc, hpush1_B⟩ := encodeSymStack_push_next h19B dir hph hph8 rest hrest_lt
  obtain ⟨rgX, ct', hadd, hBX, hlenX, hX_lt20, hX21, hcl', hdec', hoth'⟩ :=
    symCvp_addChildSums_call c I hLle hsB hm1B hkB false
      (codeAt_sym_accum c 31 (by decide)) (codeAt_sym_accum c 32 (by decide)) rgM ctM hBM hlenM
      hEM hM19 rfl (Nat.zero_le _) rfl (Nat.zero_le _) hCM
  have hsX := Reaches.lt (w := I.encode) (cat := ct') hBX hlenX (codeAt_sym_addCh c 25 (by decide))
  simp only [eval_const, eval_reg, hX21, Nat.lt_irrefl, ↓reduceIte] at hsX
  obtain ⟨hsP, hB', hlen', hne', hself'⟩ := Reaches.assign_bound (w := I.encode) (cat := ct') hBX
    hlenX (codeAt_sym_dispatch c 21 (by decide))
    (by simp only [eval_add, eval_mul, eval_reg, eval_const, (hX_lt20 16 (by omega)).trans hM16,
          (hX_lt20 18 (by omega)).trans hM18, hnext_enc]) hpush1_B
  exact ⟨_, ct', (hadd.trans hsX).trans hsP, hB', hlen',
    fun i hi => (hne' i (by omega)).trans (hX_lt20 i (by omega)),
    hself' (by simp [symCvpProgram]),
    (hne' 17 (by decide)).trans ((hX_lt20 17 (by omega)).trans hM17), hcl', hdec', hoth'⟩

/-- One step of `symLayerIterStep` simulated at `L_dispatch → L_dispatch` for a non-empty stack
`f :: rest` with `rest.length ≤ I.circuit.maxDepth`. -/
private theorem reaches_symIter_oneStep (c : ℕ) (I : SymCircuitValueInstance) {B : ℕ}
    (hsB : I.circuit.numGates ≤ B) (hm1B : I.circuit.maxFanIn + 1 ≤ B)
    (hn1B : I.circuit.numInputs + 1 ≤ B) (hdB : I.circuit.maxDepth ≤ B)
    (hkB : (Nat.log 2 I.circuit.maxFanIn + 1) ≤ B)
    (h2k2B : 2 ^ (Nat.log 2 I.circuit.maxFanIn + 1) + 2 ≤ B)
    (h19B : 19 ^ (I.circuit.maxDepth + 1) ≤ B)
    (f : SymLayerFrame) (rest : List SymLayerFrame) (hrest : rest.length ≤ I.circuit.maxDepth)
    (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 30) (hE : EvalRegs I regs)
    (h16 : regs.getD 16 0 = encodeSymStack (f :: rest))
    (h17 : regs.getD 17 0 = rest.length)
    (hclen : flatBitCount I.circuit.maxDepth I.circuit.numGates
      ((Nat.log 2 I.circuit.maxFanIn + 1)) ≤ cat.length) :
    let d := I.circuit.maxDepth
    let s := I.circuit.numGates
    let k := (Nat.log 2 I.circuit.maxFanIn + 1)
    let res := symLayerIterStep I.circuit I.input (f :: rest, decodeBanks d s k cat)
    ∃ regs' cat',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨L_dispatch, regs, cat⟩ ⟨L_dispatch, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 30 ∧
      (∀ i < 16, regs'.getD i 0 = regs.getD i 0) ∧
      regs'.getD 16 0 = encodeSymStack res.1 ∧
      (res.1 ≠ [] → regs'.getD 17 0 = res.1.length - 1) ∧
      cat'.length = cat.length ∧
      decodeBanks d s k cat' = res.2 ∧
      (∀ idx, flatBitCount d s k ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  intro d s k res
  have hpos : 0 < encodeSymStack (f :: rest) := encodeStackBase_cons_pos 19 encodeSymFrame f rest
  have hflt : encodeSymFrame f < 18 := encodeSymFrame_lt f
  have h19_ge : 19 ≤ B := (by nat_log : 19 ≤ 19 ^ (d + 1)).trans h19B
  have hrest_B : encodeSymStack rest ≤ B :=
    ((encodeSymStack_lt_pow rest).le.trans (by nat_log)).trans h19B
  -- Steps 0..3: decode `f` into r18, pop stack into r16, compute curL = d - restLen into r19
  have hs0 := Reaches.lt (w := I.encode) (cat := cat) hB hlen (codeAt_sym_dispatch c 0 (by decide))
  simp only [eval_const, eval_reg, h16, hpos, ↓reduceIte] at hs0
  obtain ⟨hs12, hB3, hlen3, h3_ne, h3_18, h3_16⟩ := symCvp_assign_pair (w := I.encode) (cat := cat)
    (v₁ := encodeSymFrame f) (v₂ := encodeSymStack rest) hB hlen
    (codeAt_sym_dispatch c 1 (by decide)) (codeAt_sym_dispatch c 2 (by decide))
    (by simp only [eval_sub, eval_mod, eval_reg, eval_const, h16, encodeSymStack,
          encodeStackBase_cons_mod (B := 19) (enc := encodeSymFrame) (f := f) (by omega) rest])
    (by omega)
    (by simp only [eval_div, eval_reg, eval_const, List.getD_set_ne (show 18 ≠ 16 by decide), h16,
          encodeSymStack,
          encodeStackBase_cons_div (B := 19) (enc := encodeSymFrame) (f := f) (by omega) rest])
    hrest_B
  obtain ⟨hs3, hB4, hlen4, h4_ne, h4_19'⟩ := Reaches.assign_bound (w := I.encode) (cat := cat)
    (v := d - rest.length) hB3 hlen3 (codeAt_sym_dispatch c 3 (by decide))
    (by simp only [eval_sub, eval_reg, h3_ne 0 (by decide) (by decide), hE.setup.r0,
          h3_ne 17 (by decide) (by decide), h17, d]) (by omega)
  set r4 := ((regs.set 18 (encodeSymFrame f)).set 16 (encodeSymStack rest)).set 19 (d - rest.length)
  have h4_lt16 : ∀ i < 16, r4.getD i 0 = regs.getD i 0 :=
    fun i hi => (h4_ne i (by omega)).trans (h3_ne i (by omega) (by omega))
  have h4_16 : r4.getD 16 0 = encodeSymStack rest :=
    (h4_ne 16 (by decide)).trans (h3_16 (by decide))
  have h4_17 : r4.getD 17 0 = rest.length :=
    (h4_ne 17 (by decide)).trans ((h3_ne 17 (by decide) (by decide)).trans h17)
  have h4_18 : r4.getD 18 0 = encodeSymFrame f :=
    (h4_ne 18 (by decide)).trans (h3_18 (by decide) (by decide))
  have h4_19 : r4.getD 19 0 = d - rest.length := h4_19' (by simp [symCvpProgram])
  have hpre4 := (hs0.trans hs12).trans hs3
  have hs4 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 4 (by decide))
  simp only [eval_const, eval_reg, h4_19] at hs4
  have hdoPop : ∀ (rgP : List ℕ) (ctP : List Bool),
      (∀ x ∈ rgP, x ≤ B) → rgP.length = 30 → (∀ i < 16, rgP.getD i 0 = regs.getD i 0) →
      rgP.getD 16 0 = encodeSymStack rest → rgP.getD 17 0 = rest.length →
      ∃ rg', (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨L_popRest, rgP, ctP⟩ ⟨L_dispatch, rg', ctP⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧ (∀ i < 16, rg'.getD i 0 = regs.getD i 0) ∧
        rg'.getD 16 0 = encodeSymStack rest ∧ (rest ≠ [] → rg'.getD 17 0 = rest.length - 1) := by
    intro rgP ctP hBP hlenP hPlt hP16 hP17
    obtain ⟨hsP, hB', hlen', hne', h17'⟩ := Reaches.assign_bound (w := I.encode) (cat := ctP)
      (v := rest.length - 1) hBP hlenP (codeAt_sym_dispatch c 22 (by decide))
      (by simp only [eval_sub, eval_reg, eval_const, hP17]) (by omega)
    exact ⟨rgP.set 17 (rest.length - 1), hsP, hB', hlen',
      fun i hi => (hne' i (by omega)).trans (hPlt i hi), (hne' 16 (by decide)).trans hP16,
      fun _ => h17' (by simp [symCvpProgram])⟩
  cases hk : d - rest.length with
  | zero =>
    have hres_eq : res = (rest, applyLeaves I.circuit I.input ⟨0, Nat.zero_lt_succ _⟩ f.dir
        (decodeBanks d s k cat)) := by
      dsimp only [res, symLayerIterStep]; split
      · rfl
      · omega
    simp only [hk, Nat.lt_irrefl, ↓reduceIte] at hs4
    obtain ⟨hs56, hBA, hlenA, hA_ne, hA_20, hA_21⟩ :=
      symCvp_assign_pair (w := I.encode) (cat := cat)
      (v₁ := if f.dir then 1 else 0) (v₂ := 0) hB4 hlen4 (codeAt_sym_dispatch c 5 (by decide))
      (codeAt_sym_dispatch c 6 (by decide))
      (by simp only [eval_div, eval_reg, eval_const, h4_18, encodeSymFrame_div9 f.dir f.phase.isLt])
      (by split_ifs <;> omega) rfl (Nat.zero_le _)
    have hA_lt20 : ∀ i < 20,
        ((r4.set 20 (if f.dir then 1 else 0)).set 21 0).getD i 0 = r4.getD i 0 :=
      fun i hi => hA_ne i (by omega) (by omega)
    obtain ⟨rgE, cat1, happ, hBE, hlenE, hregE, hcl1, hdec1, hoth1⟩ :=
      reaches_applyLeaves c I (Nat.zero_le d) hsB hn1B hkB f.dir _ cat hBA hlenA
        (hE.of_eq (k := 13) le_rfl fun i hi => (hA_lt20 i (by omega)).trans (h4_lt16 i (by omega)))
        (by rw [hA_lt20 19 (by omega), h4_19, hk]) (hA_20 (by decide) (by decide)) hclen
    have hE21 : rgE.getD 21 0 = 0 := (hregE 21 (by omega)).trans (hA_21 (by decide))
    have hsE := Reaches.lt (w := I.encode) (cat := cat1) hBE hlenE
      (codeAt_sym_apply c 20 (by decide))
    simp only [eval_const, eval_reg, hE21, Nat.lt_irrefl, ↓reduceIte] at hsE
    obtain ⟨rg', hpop, hB', hlen', hlt16', h16', h17'⟩ :=
      hdoPop rgE cat1 hBE hlenE
        (fun i hi => (hregE i (by omega)).trans ((hA_lt20 i (by omega)).trans (h4_lt16 i hi)))
        ((hregE 16 (by omega)).trans ((hA_lt20 16 (by omega)).trans h4_16))
        ((hregE 17 (by omega)).trans ((hA_lt20 17 (by omega)).trans h4_17))
    rw [hres_eq]
    exact ⟨rg', cat1, ((((hpre4.trans hs4).trans hs56).trans happ).trans hsE).trans hpop,
      hB', hlen', hlt16', h16', h17', hcl1, hdec1, hoth1⟩
  | succ k' =>
    have hLle : k' + 1 ≤ d := by omega
    simp only [hk, Nat.zero_lt_succ, ↓reduceIte] at hs4
    have hpre7 := hpre4.trans hs4
    rcases f with ⟨dir, ⟨ph, hph⟩⟩
    have hE4 : EvalRegs I r4 := hE.of_eq (k := 13) le_rfl fun i hi => h4_lt16 i (by omega)
    have h4_19s : r4.getD 19 0 = k' + 1 := h4_19.trans hk
    have hres_succ : res =
        let L : Fin (d + 1) := ⟨k' + 1, Nat.lt_succ_of_le hLle⟩
        let Lprev : Fin (d + 1) := ⟨k', by omega⟩
        match (⟨ph, hph⟩ : Fin 9) with
        | ⟨0, _⟩ => (⟨dir, ⟨1, by decide⟩⟩ :: rest,
            addChildSums I.circuit L Lprev false
              (bumpTbl I.circuit L true
                (applyLeaves I.circuit I.input L dir (decodeBanks d s k cat))))
        | ⟨1, _⟩ => (⟨true, ⟨0, by decide⟩⟩ :: ⟨dir, ⟨2, by decide⟩⟩ :: rest, decodeBanks d s k cat)
        | ⟨2, _⟩ => (⟨dir, ⟨3, by decide⟩⟩ :: rest,
            addChildSums I.circuit L Lprev false
              (accumLookup I.circuit L dir
                (addChildSums I.circuit L Lprev true (decodeBanks d s k cat))))
        | ⟨3, _⟩ =>
            (⟨false, ⟨0, by decide⟩⟩ :: ⟨dir, ⟨4, by decide⟩⟩ :: rest, decodeBanks d s k cat)
        | ⟨4, _⟩ => (⟨dir, ⟨5, by decide⟩⟩ :: rest,
            addChildSums I.circuit L Lprev false
              (bumpTbl I.circuit L false
                (addChildSums I.circuit L Lprev true (decodeBanks d s k cat))))
        | ⟨5, _⟩ => (⟨true, ⟨0, by decide⟩⟩ :: ⟨dir, ⟨6, by decide⟩⟩ :: rest, decodeBanks d s k cat)
        | ⟨6, _⟩ => (⟨dir, ⟨7, by decide⟩⟩ :: rest,
            addChildSums I.circuit L Lprev false
              (accumLookup I.circuit L (!dir)
                (addChildSums I.circuit L Lprev true (decodeBanks d s k cat))))
        | ⟨7, _⟩ =>
            (⟨false, ⟨0, by decide⟩⟩ :: ⟨dir, ⟨8, by decide⟩⟩ :: rest, decodeBanks d s k cat)
        | ⟨8, _⟩ => (rest, addChildSums I.circuit L Lprev true (decodeBanks d s k cat)) := by
      dsimp only [res, symLayerIterStep]; split
      · omega
      · rename_i k'' _
        have hk'' : k'' = k' := by omega
        subst hk''
        rfl
    have hfinishEven : ∀ (hph8 : ph < 8) (rgM : List ℕ) (ctM : List Bool),
        (∀ x ∈ rgM, x ≤ B) → rgM.length = 30 → (∀ i < 20, rgM.getD i 0 = r4.getD i 0) →
        ctM.length = cat.length →
        (∀ idx, flatBitCount d s k ≤ idx → ctM.getD idx false = cat.getD idx false) →
        (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨L_dispatch + 7, r4, cat⟩ ⟨L_afterMid, rgM, ctM⟩ →
        ∃ rg' ct',
          (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
            ⟨L_dispatch, regs, cat⟩ ⟨L_dispatch, rg', ct'⟩ ∧
          (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧ (∀ i < 16, rg'.getD i 0 = regs.getD i 0) ∧
          rg'.getD 16 0 = encodeSymStack (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
          (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest ≠ [] → rg'.getD 17 0 = rest.length) ∧
          ct'.length = cat.length ∧
          decodeBanks d s k ct' =
            addChildSums I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ ⟨k', by omega⟩ false
              (decodeBanks d s k ctM) ∧
          (∀ idx, flatBitCount d s k ≤ idx → ct'.getD idx false = cat.getD idx false) := by
      intro hph8 rgM ctM hBM hlenM hMlt hclM hothM htoM
      obtain ⟨rg', ct', hfin, hB', hlen', hlt16', h16', h17', hcl', hdec', hoth'⟩ :=
        reaches_symIter_finishEven c I hLle hsB hm1B hkB h19B dir hph hph8 rest (by omega)
          rgM ctM hBM hlenM (hE4.of_eq (k := 13) le_rfl fun i hi => hMlt i (by omega))
          ((hMlt 16 (by omega)).trans h4_16) ((hMlt 17 (by omega)).trans h4_17)
          ((hMlt 18 (by omega)).trans h4_18) ((hMlt 19 (by omega)).trans h4_19s)
          (hclM.symm ▸ hclen)
      exact ⟨rg', ct', (hpre7.trans htoM).trans hfin, hB', hlen',
        fun i hi => (hlt16' i hi).trans ((hMlt i (by omega)).trans (h4_lt16 i hi)),
        h16', fun _ => h17', hcl'.trans hclM, hdec',
        fun idx hidx => (hoth' idx hidx).trans (hothM idx hidx)⟩
    clear hs0 hs12 hs3 hs4 hpre4 hpos hflt hrest_B
    rcases (by omega : ph = 0 ∨ (ph = 1 ∨ ph = 3 ∨ ph = 5 ∨ ph = 7) ∨
        (ph = 2 ∨ ph = 4 ∨ ph = 6) ∨ ph = 8) with h0 | hodd | hmid | h8
    · subst h0
      obtain ⟨rgM, ct2, hp0, hBM, hlenM, hM_lt20, hcl2, hdec2, hoth2⟩ :=
        reaches_symIter_phase0 c I hLle hsB hn1B hkB h2k2B h19_ge dir r4 cat hB4 hlen4
          hE4 h4_18 h4_19s hclen
      obtain ⟨rg', ct', hr, hB', hlen', hlt, h16', h17', hcl', hdec', hoth'⟩ :=
        hfinishEven (by decide) rgM ct2 hBM hlenM hM_lt20 hcl2 hoth2 hp0
      rw [hres_succ]; dsimp only
      exact ⟨rg', ct', hr, hB', hlen', hlt, h16', h17', hcl', hdec'.trans (congrArg _ hdec2),
        hoth'⟩
    · rcases hodd with rfl | rfl | rfl | rfl <;>
      · obtain ⟨rg', hrun, hB', hlen', hlt, h16', h17'⟩ :=
          reaches_symIter_odd c I h19B dir (by decide) (by decide) rfl rest (by omega) r4 cat hB4
            hlen4 h4_16 h4_17 h4_18
        rw [hres_succ]; dsimp only
        exact ⟨rg', cat, hpre7.trans hrun, hB', hlen', fun i hi => (hlt i hi).trans (h4_lt16 i hi),
          h16', fun _ => h17', rfl, rfl, fun _ _ => rfl⟩
    · rcases hmid with rfl | rfl | rfl <;>
      · obtain ⟨rgM, ct2, hmidR, hBM, hlenM, hM_lt20, hcl2, hdec2, hoth2⟩ :=
          reaches_symIter_mid c I hLle hsB hm1B hkB h2k2B h19_ge dir (by decide) (by decide) rfl
            (by decide) r4 cat hB4 hlen4 hE4 h4_18 h4_19s hclen
        obtain ⟨rg', ct', hr, hB', hlen', hlt, h16', h17', hcl', hdec', hoth'⟩ :=
          hfinishEven (by decide) rgM ct2 hBM hlenM hM_lt20 hcl2 hoth2 hmidR
        rw [hres_succ]; dsimp only
        exact ⟨rg', ct', hr, hB', hlen', hlt, h16', h17', hcl', hdec'.trans (congrArg _ hdec2),
          hoth'⟩
    · subst h8
      obtain ⟨rgX, ct1, hp8, hBX, hlenX, hX_lt20, hcl1, hdec1, hoth1⟩ :=
        reaches_symIter_phase8 c I hLle hsB hm1B hkB h19_ge dir r4 cat hB4 hlen4
          hE4 h4_18 h4_19s hclen
      obtain ⟨rg', hpop, hB', hlen', hlt16', h16', h17'⟩ :=
        hdoPop rgX ct1 hBX hlenX (fun i hi => (hX_lt20 i (by omega)).trans (h4_lt16 i hi))
          ((hX_lt20 16 (by omega)).trans h4_16) ((hX_lt20 17 (by omega)).trans h4_17)
      rw [hres_succ]; dsimp only
      exact ⟨rg', ct1, (hpre7.trans hp8).trans hpop, hB', hlen', hlt16', h16', h17', hcl1, hdec1,
        hoth1⟩

/-- Full iterative pass `L_dispatch → L_driverRet`: simulates `matPowIterSteps d` steps of
`symLayerIterStep`, updating `decodeBanks` by `layerExec` and preserving `r0..r15`. -/
private theorem reaches_symPass (c : ℕ) (I : SymCircuitValueInstance) {B : ℕ}
    (hsB : I.circuit.numGates ≤ B) (hm1B : I.circuit.maxFanIn + 1 ≤ B)
    (hn1B : I.circuit.numInputs + 1 ≤ B) (hdB : I.circuit.maxDepth ≤ B)
    (hkB : (Nat.log 2 I.circuit.maxFanIn + 1) ≤ B)
    (h2k2B : 2 ^ (Nat.log 2 I.circuit.maxFanIn + 1) + 2 ≤ B)
    (h19B : 19 ^ (I.circuit.maxDepth + 1) ≤ B)
    (dir : Bool) (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 30) (hE : EvalRegs I regs)
    (h16 : regs.getD 16 0 = encodeSymStack [⟨dir, ⟨0, by decide⟩⟩])
    (h17 : regs.getD 17 0 = 0)
    (hclen : flatBitCount I.circuit.maxDepth I.circuit.numGates
      ((Nat.log 2 I.circuit.maxFanIn + 1)) ≤ cat.length) :
    let d := I.circuit.maxDepth
    let s := I.circuit.numGates
    let k := (Nat.log 2 I.circuit.maxFanIn + 1)
    ∃ regs' cat',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨L_dispatch, regs, cat⟩ ⟨L_driverRet, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 30 ∧
      (∀ i < 16, regs'.getD i 0 = regs.getD i 0) ∧
      cat'.length = cat.length ∧
      decodeBanks d s k cat' =
        layerExec I.circuit I.input d le_rfl dir (decodeBanks d s k cat) ∧
      (∀ idx, flatBitCount d s k ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  intro d s k
  have hsteps : ∀ (t : ℕ) (stk : List SymLayerFrame) (rg : List ℕ) (ct : List Bool),
      stk.length ≤ d + 1 →
      (∀ x ∈ rg, x ≤ B) → rg.length = 30 → EvalRegs I rg →
      rg.getD 16 0 = encodeSymStack stk → (stk ≠ [] → rg.getD 17 0 = stk.length - 1) →
      flatBitCount d s k ≤ ct.length →
      let res := (symLayerIterStep I.circuit I.input)^[t] (stk, decodeBanks d s k ct)
      ∃ rg' ct',
        (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨L_dispatch, rg, ct⟩ ⟨L_dispatch, rg', ct'⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
        (∀ i < 16, rg'.getD i 0 = rg.getD i 0) ∧
        rg'.getD 16 0 = encodeSymStack res.1 ∧
        (res.1 ≠ [] → rg'.getD 17 0 = res.1.length - 1) ∧
        ct'.length = ct.length ∧ decodeBanks d s k ct' = res.2 ∧
        (∀ idx, flatBitCount d s k ≤ idx → ct'.getD idx false = ct.getD idx false) := by
    intro t
    induction t with
    | zero =>
      intro stk rg ct _ hBg hlg _ h16g h17g _
      exact ⟨rg, ct, .refl _, hBg, hlg, fun _ _ => rfl, h16g, h17g, rfl, rfl, fun _ _ => rfl⟩
    | succ t ih =>
      intro stk rg ct hstk hBg hlg hEg h16g h17g hct
      cases stk with
      | nil =>
        have hnil : (symLayerIterStep I.circuit I.input)^[t + 1] ([], decodeBanks d s k ct) =
            ([], decodeBanks d s k ct) := by
          clear ih
          induction t with
          | zero => rfl
          | succ t' ih' => rw [Function.iterate_succ_apply, symLayerIterStep]; exact ih'
        simp only [hnil]
        exact ⟨rg, ct, .refl _, hBg, hlg, fun _ _ => rfl, h16g, fun h => absurd rfl h, rfl, rfl,
          fun _ _ => rfl⟩
      | cons f rest =>
        have hrest : rest.length ≤ d := by simp only [List.length_cons] at hstk; omega
        have h17_eq : rg.getD 17 0 = rest.length := by
          simpa using h17g (List.cons_ne_nil f rest)
        obtain ⟨rg1, ct1, h1, hB1, hlen1, hlt1, h16_1, h17_1, hcl1, hdec1, hoth1⟩ :=
          reaches_symIter_oneStep c I hsB hm1B hn1B hdB hkB h2k2B h19B f rest hrest rg ct hBg hlg
            hEg h16g h17_eq hct
        let st1 := symLayerIterStep I.circuit I.input (f :: rest, decodeBanks d s k ct)
        have hstk1 : st1.1.length ≤ d + 1 := by
          have := symLayerIterStep_stack_le I.circuit I.input 1 (f :: rest) hstk
            (decodeBanks d s k ct)
          simpa [st1] using this
        obtain ⟨rg', ct', htail, hB', hlen', hlt', h16', h17', hcl', hdec', hoth'⟩ :=
          ih st1.1 rg1 ct1 hstk1 hB1 hlen1 (hEg.of_eq (by omega) hlt1) h16_1 h17_1 (hcl1.symm ▸ hct)
        have hiter : (symLayerIterStep I.circuit I.input)^[t + 1]
            (f :: rest, decodeBanks d s k ct) =
            (symLayerIterStep I.circuit I.input)^[t] (st1.1, decodeBanks d s k ct1) := by
          rw [Function.iterate_succ_apply, hdec1]
        rw [hiter]
        exact ⟨rg', ct', h1.trans htail, hB', hlen', fun i hi => (hlt' i hi).trans (hlt1 i hi),
          h16', h17', hcl'.trans hcl1, hdec',
          fun idx hidx => (hoth' idx hidx).trans (hoth1 idx hidx)⟩
  obtain ⟨rg1, ct1, hrun, hB1, hlen1, hlt1, h16_1, _, hcl1, hdec1, hoth1⟩ :=
    hsteps (matPowIterSteps d) [⟨dir, ⟨0, by decide⟩⟩] regs cat (by simp) hB hlen hE h16
      (fun _ => h17) hclen
  have hspec := symLayerIterStep_run_level (N := 2 ^ k) I.circuit I.input d le_rfl []
    (Nat.zero_le _) (Nat.sub_zero _) dir (decodeBanks d s k cat)
  rw [hspec] at h16_1 hdec1
  have hs0 := Reaches.lt (w := I.encode) (cat := ct1) hB1 hlen1
    (codeAt_sym_dispatch c 0 (by decide))
  simp only [eval_const, eval_reg, h16_1, encodeStackBase, Nat.lt_irrefl, ↓reduceIte] at hs0
  exact ⟨rg1, ct1, hrun.trans hs0, hB1, hlen1, hlt1, hcl1, hdec1, hoth1⟩

/-- Top-level catalytic driver (`L_driver → L_acc` or `L_rej`): decides `I.eval = true` and
restores `cat` bit-for-bit. -/
private theorem reaches_driver (c : ℕ) (I : SymCircuitValueInstance) {B : ℕ}
    (hsB : I.circuit.numGates ≤ B) (hm1B : I.circuit.maxFanIn + 1 ≤ B)
    (hn1B : I.circuit.numInputs + 1 ≤ B) (hdB : I.circuit.maxDepth ≤ B)
    (hkB : (Nat.log 2 I.circuit.maxFanIn + 1) ≤ B)
    (h2k2B : 2 ^ (Nat.log 2 I.circuit.maxFanIn + 1) + 2 ≤ B)
    (h19B : 19 ^ (I.circuit.maxDepth + 1) ≤ B)
    (regs : List ℕ) (τ : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 30) (hE : EvalRegs I regs)
    (hclen : flatBitCount I.circuit.maxDepth I.circuit.numGates
      ((Nat.log 2 I.circuit.maxFanIn + 1)) ≤ τ.length) :
    ∃ cEnd, (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨L_driver, regs, τ⟩ cEnd ∧
      (∀ x ∈ cEnd.regs, x ≤ B) ∧ cEnd.regs.length = 30 ∧ cEnd.label ≤ L_codeLen ∧
      cEnd.cat = τ ∧ (symCvpProgram c).instr cEnd.label = .halt I.eval := by
  let d := I.circuit.maxDepth
  let s := I.circuit.numGates
  let m := I.circuit.maxFanIn
  let k := (Nat.log 2 m + 1)
  have hread0Code : (symCvpProgram c).CodeAt L_driver
      (readCellBlock L_driver (L_driver + 8) (reg 0) (reg 4) (const 0)) :=
    CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩
  have hread1Code : (symCvpProgram c).CodeAt (L_driver + 14)
      (readCellBlock (L_driver + 14) (L_driver + 22) (reg 0) (reg 4) (const 0)) :=
    CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩
  have h19_ge : 19 ≤ B := (by nat_log : 19 ≤ 19 ^ (d + 1)).trans h19B
  have hreadOut : ∀ {l₀ lExit : ℕ} (rg0 : List ℕ) (ct0 : List Bool),
      (symCvpProgram c).CodeAt l₀ (readCellBlock l₀ lExit (reg 0) (reg 4) (const 0)) →
      (∀ x ∈ rg0, x ≤ B) → rg0.length = 30 → EvalRegs I rg0 →
      flatBitCount d s k ≤ ct0.length →
      ∃ rg', (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨l₀, rg0, ct0⟩ ⟨lExit, rg', ct0⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧ (∀ i < 25, rg'.getD i 0 = rg0.getD i 0) ∧
        rg'.getD 25 0 = ((decodeBanks d s k ct0).out ⟨d, Nat.lt_succ_self d⟩ I.outGate).val :=
    fun rg0 ct0 hcode hB0 hlen0 hE0 hcl0 =>
      reaches_readCellBlock hcode rfl (slot := 0) (Nat.lt_succ_self d) I.outGate.isLt
        (Nat.zero_lt_succ _) hkB (by omega)
        (fun a => a.getD 0 0 = d ∧ a.getD 4 0 = I.outGate.val)
        (fun _ _ heq ⟨h1, h2⟩ => ⟨(heq 0 (by omega)).trans h1, (heq 4 (by omega)).trans h2⟩)
        (fun _ ⟨h1, h2⟩ => ⟨h1, h2, rfl⟩)
        rg0 ct0 hB0 hlen0 hE0.setup.r1 hE0.r11 hE0.r12 ⟨hE0.setup.r0, hE0.setup.r4⟩ hcl0
  -- Step 1: Read initial `rho = (out d outGate).val`
  obtain ⟨rg8, hread0, hB8, hlen8, h8_lt25, h8_25⟩ := hreadOut regs τ hread0Code hB hlen hE hclen
  let st0 := decodeBanks d s k τ
  let top : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  let rho := st0.out top I.outGate
  have hrho_eq : rg8.getD 25 0 = rho.val := h8_25
  have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
  have hrho_B : rho.val ≤ B := by have hlt := ZMod.val_lt rho; dsimp only [k, m] at hlt; omega
  have hsetPass : ∀ {l₀ pVal stkVal : ℕ} (rg0 : List ℕ) (ct0 : List Bool),
      (symCvpProgram c).instr l₀ = .assign 15 (const pVal) (l₀ + 1) →
      (symCvpProgram c).instr (l₀ + 1) = .assign 16 (const stkVal) (l₀ + 2) →
      (symCvpProgram c).instr (l₀ + 2) = .assign 17 (const 0) L_dispatch →
      (∀ x ∈ rg0, x ≤ B) → rg0.length = 30 → pVal ≤ B → stkVal ≤ B →
      let rg3 := ((rg0.set 15 pVal).set 16 stkVal).set 17 0
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨l₀, rg0, ct0⟩ ⟨L_dispatch, rg3, ct0⟩ ∧
      (∀ x ∈ rg3, x ≤ B) ∧ rg3.length = 30 ∧
      (∀ i < 15, rg3.getD i 0 = rg0.getD i 0) ∧
      rg3.getD 15 0 = pVal ∧ rg3.getD 16 0 = stkVal ∧ rg3.getD 17 0 = 0 := by
    intro l₀ pVal stkVal rg0 ct0 hi0 hi1 hi2 hB0 hlen0 hpB hsB'
    obtain ⟨h01, hB2, hlen2, h2_ne, h2_15, h2_16⟩ := symCvp_assign_pair (w := I.encode) (cat := ct0)
      (v₁ := pVal) (v₂ := stkVal) hB0 hlen0 hi0 hi1 rfl hpB rfl hsB'
    obtain ⟨h2, hB3, hlen3, h3_ne, h3_17⟩ :=
      Reaches.assign_bound (w := I.encode) (cat := ct0) (v := 0) hB2 hlen2 hi2 rfl (Nat.zero_le _)
    exact ⟨h01.trans h2, hB3, hlen3,
      fun i hi => (h3_ne i (by omega)).trans (h2_ne i (by omega) (by omega)),
      (h3_ne 15 (by decide)).trans (h2_15 (by decide) (by decide)),
      (h3_ne 16 (by decide)).trans (h2_16 (by decide)), h3_17 (by simp [symCvpProgram])⟩
  -- Steps 8..12: set rho, ans := 0, pass := 0, stk := 10, restLen := 0 → L_dispatch
  obtain ⟨hs89, hB10, hlen10, h10_ne, h10_13, h10_14⟩ := symCvp_assign_pair (w := I.encode)
    (cat := τ) (v₁ := rho.val) (v₂ := 0) hB8 hlen8 (codeAt_sym_driver c 8 (by decide))
    (codeAt_sym_driver c 9 (by decide)) (by simp only [eval_reg, hrho_eq]) hrho_B rfl
    (Nat.zero_le _)
  obtain ⟨hs1012, hBF0, hlenF0, hF0_lt15, hF0_15, hF0_16, hF0_17⟩ :=
    hsetPass ((rg8.set 13 rho.val).set 14 0) τ (l₀ := L_driver + 10)
      (codeAt_sym_driver c 10 (by decide)) (codeAt_sym_driver c 11 (by decide))
      (codeAt_sym_driver c 12 (by decide)) hB10 hlen10 (Nat.zero_le _) (by omega)
  have hF_lt13 : ∀ i < 13,
      (((((rg8.set 13 rho.val).set 14 0).set 15 0).set 16 10).set 17 0).getD i 0 =
        regs.getD i 0 :=
    fun i hi => (hF0_lt15 i (by omega)).trans ((h10_ne i (by omega) (by omega)).trans
      (h8_lt25 i (by omega)))
  -- Step 2: Forward pass
  obtain ⟨rgF, catPlus, hpassF, hBF, hlenF, hFlt16, hclPlus, hdecPlus, hothPlus⟩ :=
    reaches_symPass c I hsB hm1B hn1B hdB hkB h2k2B h19B true _ τ hBF0 hlenF0
      (hE.of_eq le_rfl hF_lt13) (by simpa [encodeStackBase, encodeSymFrame] using hF0_16)
      hF0_17 hclen
  have hF13 : rgF.getD 13 0 = rho.val :=
    (hFlt16 13 (by omega)).trans ((hF0_lt15 13 (by omega)).trans (h10_13 (by decide) (by decide)))
  have hF14 : rgF.getD 14 0 = 0 :=
    (hFlt16 14 (by omega)).trans ((hF0_lt15 14 (by omega)).trans (h10_14 (by decide)))
  have hF15 : rgF.getD 15 0 = 0 := (hFlt16 15 (by omega)).trans hF0_15
  -- Step 3: Check pass = 0 → read rho', compare with rho, set ans := I.eval
  have hs13 := Reaches.lt (w := I.encode) (cat := catPlus) hBF hlenF
    (codeAt_sym_driver c 13 (by decide))
  simp only [eval_const, eval_reg, hF15, Nat.lt_irrefl, ↓reduceIte] at hs13
  have hEF : EvalRegs I rgF :=
    hE.of_eq le_rfl fun i hi => (hFlt16 i (by omega)).trans (hF_lt13 i hi)
  obtain ⟨rg22, hread1, hB22, hlen22, h22_lt25, h22_25⟩ :=
    hreadOut rgF catPlus hread1Code hBF hlenF hEF (hclPlus.symm ▸ hclen)
  let rho' := (decodeBanks d s k catPlus).out top I.outGate
  have hrho'_eq : rg22.getD 25 0 = rho'.val := h22_25
  have h22_13 : rg22.getD 13 0 = rho.val := (h22_lt25 13 (by omega)).trans hF13
  have h22_14 : rg22.getD 14 0 = 0 := (h22_lt25 14 (by omega)).trans hF14
  have hdiff_iff : rho'.val ≠ rho.val ↔ I.eval = true := by
    have h2 : 2 ≤ 2 ^ k := by nat_log
    have hm : I.circuit.maxFanIn < 2 ^ k := Nat.lt_pow_succ_log_self (b := 2) (by decide) m
    have htop :=
      congrArg Prod.fst (evalTopBank_eq (N := 2 ^ k) I.circuit h2 hm I.input I.outGate st0)
    have hne_iff : rho'.val ≠ rho.val ↔ rho' ≠ rho :=
      not_congr ⟨fun h => ZMod.val_injective _ h, fun h => congrArg ZMod.val h⟩
    have hrp : rho' = (layerExec I.circuit I.input d le_rfl true st0).out top I.outGate := by
      dsimp only [rho', st0]; rw [hdecPlus]
    have htop' : decide ((layerExec I.circuit I.input d le_rfl true st0).out top I.outGate ≠ rho) =
        I.eval := by
      simpa only [evalTopBank, SymCircuitValueInstance.eval, rho, top, d] using htop
    rw [hne_iff, hrp, ← htop', decide_eq_true_eq]
  let rg25 := if rho'.val ≠ rho.val then rg22.set 14 1 else rg22
  have hto25 : (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
      ⟨L_driver + 22, rg22, catPlus⟩ ⟨L_driver + 25, rg25, catPlus⟩ := by
    have hs22 := Reaches.lt (w := I.encode) (cat := catPlus) hB22 hlen22
      (codeAt_sym_driver c 22 (by decide))
    have hs24 := (Reaches.assign_bound (w := I.encode) (cat := catPlus) (v := 1) hB22 hlen22
      (codeAt_sym_driver c 24 (by decide)) rfl (by omega)).1
    simp only [eval_reg, hrho'_eq, h22_13] at hs22
    by_cases hlt1 : rho'.val < rho.val
    · simp only [hlt1, ↓reduceIte] at hs22
      dsimp only [rg25]; rw [ite_eq_left (by omega)]
      exact hs22.trans hs24
    · simp only [hlt1, ↓reduceIte] at hs22
      have hs23 := Reaches.lt (w := I.encode) (cat := catPlus) hB22 hlen22
        (codeAt_sym_driver c 23 (by decide))
      simp only [eval_reg, h22_13, hrho'_eq] at hs23
      by_cases hlt2 : rho.val < rho'.val
      · simp only [hlt2, ↓reduceIte] at hs23
        dsimp only [rg25]; rw [ite_eq_left (by omega)]
        exact (hs22.trans hs23).trans hs24
      · simp only [hlt2, ↓reduceIte] at hs23
        dsimp only [rg25]; rw [ite_eq_right (by omega)]
        exact hs22.trans hs23
  have hB25 : ∀ x ∈ rg25, x ≤ B := by
    dsimp only [rg25]; split_ifs
    · exact List.forall_mem_set_of_forall_mem hB22 (by omega)
    · exact hB22
  have hlen25 : rg25.length = 30 := by dsimp only [rg25]; split_ifs <;> simp [hlen22]
  have h25_lt13 : ∀ i < 13, rg25.getD i 0 = regs.getD i 0 := fun i hi => by
    dsimp only [rg25]; split_ifs
    · exact (List.getD_set_ne (by omega)).trans ((h22_lt25 i (by omega)).trans
        ((hFlt16 i (by omega)).trans (hF_lt13 i hi)))
    · exact (h22_lt25 i (by omega)).trans ((hFlt16 i (by omega)).trans (hF_lt13 i hi))
  have h25_14 : rg25.getD 14 0 = if I.eval then 1 else 0 := by
    cases hev : I.eval with
    | true =>
      dsimp only [rg25]; rw [ite_eq_left (hdiff_iff.mpr hev)]; simp only [↓reduceIte]
      exact List.getD_set_self (show 14 < rg22.length by omega)
    | false =>
      have hne : ¬ rho'.val ≠ rho.val := fun h => by
        have := hdiff_iff.mp h; rw [hev] at this; cases this
      dsimp only [rg25]; rw [ite_eq_right hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact h22_14
  -- Step 4: Backward pass (`pass := 1`, `stk := 1`, `restLen := 0`) restoring `τ` bit-for-bit
  obtain ⟨hs2527, hBB0, hlenB0, hB0_lt15, hB0_15, hB0_16, hB0_17⟩ :=
    hsetPass rg25 catPlus (l₀ := L_driver + 25) (codeAt_sym_driver c 25 (by decide))
      (codeAt_sym_driver c 26 (by decide)) (codeAt_sym_driver c 27 (by decide)) hB25 hlen25
      (by omega) (by omega)
  obtain ⟨rgB, catRest, hpassB, hBB, hlenB, hBlt16, hclRest, hdecRest, hothRest⟩ :=
    reaches_symPass c I hsB hm1B hn1B hdB hkB h2k2B h19B false _ catPlus hBB0 hlenB0
      (hE.of_eq le_rfl fun i hi => (hB0_lt15 i (by omega)).trans (h25_lt13 i hi))
      (by simpa [encodeStackBase, encodeSymFrame] using hB0_16) hB0_17 (hclPlus.symm ▸ hclen)
  have hcat_eq : catRest = τ := by
    refine cat_eq_of_decodeBanks_eq (hclRest.trans hclPlus)
      (by rw [hclRest, hclPlus]; exact hclen) ?_
      fun idx hidx => (hothRest idx hidx).trans (hothPlus idx hidx)
    rw [hdecRest, hdecPlus]
    exact layerExec_inv I.circuit (Nat.lt_pow_succ_log_self (b := 2) (by decide) m) I.input d le_rfl
      true (decodeBanks d s k τ)
  subst hcat_eq
  -- Step 5: Check pass = 1 → halt with I.eval
  have hB14 : rgB.getD 14 0 = if I.eval then 1 else 0 :=
    (hBlt16 14 (by omega)).trans ((hB0_lt15 14 (by omega)).trans h25_14)
  have hB15 : rgB.getD 15 0 = 1 := (hBlt16 15 (by omega)).trans hB0_15
  have hs13b := Reaches.lt (w := I.encode) (cat := catRest) hBB hlenB
    (codeAt_sym_driver c 13 (by decide))
  simp only [eval_const, eval_reg, hB15, Nat.zero_lt_one, ↓reduceIte] at hs13b
  have hs28 := Reaches.lt (w := I.encode) (cat := catRest) hBB hlenB
    (codeAt_sym_driver c 28 (by decide))
  simp only [eval_const, eval_reg, hB14] at hs28
  have hpre28 :=
    (((((((hread0.trans hs89).trans hs1012).trans hpassF).trans hs13).trans hread1).trans
      hto25).trans hs2527).trans (hpassB.trans hs13b)
  cases hev : I.eval with
  | true =>
    simp only [hev, ↓reduceIte, Nat.zero_lt_one] at hs28
    exact ⟨⟨L_acc, rgB, catRest⟩, hpre28.trans hs28, hBB, hlenB,
      show L_acc ≤ L_codeLen by decide, rfl, sym_instr_acc c⟩
  | false =>
    simp only [hev, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl] at hs28
    exact ⟨⟨L_rej, rgB, catRest⟩, hpre28.trans hs28, hBB, hlenB,
      show L_rej ≤ L_codeLen by decide, rfl, sym_instr_rej c⟩

private theorem symCvp_poly_bounds {c L : ℕ} (h5 : 5 ≤ L) :
    let B := (L + 1) ^ (10 * c + 6)
    (L + 1) ^ 2 ≤ B ∧ (L + 1) * (L + 1) ≤ B ∧ L + 1 ≤ B := by
  have hB2 : (L + 1) ^ 2 ≤ (L + 1) ^ (10 * c + 6) := by nat_log
  have hL2 : (L + 1) * (L + 1) ≤ (L + 1) ^ (10 * c + 6) := by simpa [sq] using hB2
  exact ⟨hB2, hL2, (Nat.le_mul_self (L + 1)).trans hL2⟩

private theorem symCircuitValue_valid_run (c : ℕ) {w τ : List Bool} {d s m n out : ℕ}
    (hτ : τ.length = symCatPoly.eval (Turing.MultiTapeTM.encBits w).length)
    (hVW : ValidWord c w d s m n out)
    (huniq : ∀ d' s' m' n' out', ValidWord c w d' s' m' n' out' →
      d' = d ∧ s' = s ∧ m' = m ∧ n' = n ∧ out' = out)
    (rgK : List ℕ)
    (hBK : ∀ x ∈ rgK, x ≤ (w.length + 1) ^ (10 * c + 6))
    (hlenK : rgK.length = 30) (hSK : SetupRegs d s m n out rgK) :
    let B := (w.length + 1) ^ (10 * c + 6)
    ∃ cEnd,
      (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨L_kSetup, rgK, τ⟩ cEnd ∧
      (∀ x ∈ cEnd.regs, x ≤ B) ∧ cEnd.regs.length = 30 ∧ cEnd.label ≤ L_codeLen ∧
      cEnd.cat = τ ∧
      (symCvpProgram c).instr cEnd.label =
        .halt (open scoped Classical in decide (w ∈ symCircuitValueLang c)) := by
  intro B
  let L := w.length
  have hhdr_le : d + s + m + n + out + 5 ≤ L := by
    have := hVW.len_eq
    simp only [SymCircuitValueInstance.encodedLength] at this; omega
  have hL5 : 5 ≤ L := by omega
  obtain ⟨hB2, hL2, hL1⟩ := symCvp_poly_bounds (c := c) (L := w.length) hL5
  have hdB : d ≤ B := by omega
  have hsB : s ≤ B := by omega
  have hm1B : m + 1 ≤ B := by omega
  obtain ⟨I, hIw, hIdcap⟩ := exists_instance_of_validWord hVW
  have hIw' : I.encode = w := hIw
  have hparams := huniq I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn
    I.circuit.numInputs I.outGate.val (hIw' ▸ validWord_of_instance I (hIw' ▸ hIdcap))
  rcases hparams with ⟨hdEq, hsEq, hmEq, hnEq, houtEq⟩
  have hk_le : Nat.log 2 m + 1 ≤ L + 1 := by
    have : Nat.log 2 m ≤ m := Nat.log_le_self 2 m; omega
  have h2k_le : 2 ^ (Nat.log 2 m + 1) ≤ 2 * L + 2 := by
    rcases eq_or_ne m 0 with rfl | hne
    · simp only [Nat.log_zero_right, zero_add, pow_one]; omega
    · have hle := Nat.pow_log_le_self 2 hne; rw [pow_succ']; omega
  have h5L : 5 * (w.length + 1) ≤ (w.length + 1) * (w.length + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hkB : (Nat.log 2 m + 1) ≤ B := by omega
  have h2k2B : 2 ^ (Nat.log 2 m + 1) + 2 ≤ B := by omega
  have h19B : 19 ^ (d + 1) ≤ B := by
    have h1 : 19 ^ (d + 1) ≤ 32 * (2 ^ (Nat.log2 L + 1)) ^ (5 * c) := by
      have : 5 * d ≤ (Nat.log2 L + 1) * (5 * c) := by nlinarith [hVW.depth_cap]
      nat_log
    have h2log : 2 ^ (Nat.log2 L + 1) ≤ (L + 1) ^ 2 := by
      have := Nat.two_pow_log2_succ_le L
      nlinarith
    have h32 : 32 ≤ (L + 1) ^ 2 := by nlinarith
    exact h1.trans (by nat_log)
  have hcat_fits : flatBitCount d s (Nat.log 2 m + 1) ≤ τ.length := by
    rw [hτ, Turing.MultiTapeTM.encBits_apply, symCatPoly_eval]
    have h1 : flatBitCount d s (Nat.log 2 m + 1) ≤
        (d + 1) * s * (2 * m + 4) * (Nat.log 2 m + 1) := by
      unfold flatBitCount bankCellCount
      have h2m : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m + 2 := by
        rcases eq_or_ne m 0 with rfl | hne
        · decide
        · have hle := Nat.pow_log_le_self 2 hne; rw [pow_succ']; omega
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have hmul1 : (d + 1) * s ≤ (L + 1) * L := Nat.mul_le_mul (by omega) (by omega)
    have hmul2 : (d + 1) * s * (2 * m + 4) ≤ (L + 1) * L * (2 * L + 4) :=
      Nat.mul_le_mul hmul1 (by omega)
    exact h1.trans (Nat.mul_le_mul hmul2 hk_le)
  obtain ⟨rgD, hrunK, hBD, hlenD, hSD, h11D, h12D⟩ :=
    reaches_kSetup c hkB (by omega) rgK τ hBK hlenK hSK
  have hED : EvalRegs I rgD := ⟨by rw [houtEq, hdEq, hsEq, hmEq, hnEq]; exact hSD,
    by rw [hmEq]; exact h11D, by rw [hmEq]; exact h12D⟩
  obtain ⟨cEnd, hdrv, hBEnd, hlenEnd, hlblEnd, hcatEnd, hhaltEnd⟩ :=
    reaches_driver c I (by rw [hsEq]; exact hsB) (by rw [hmEq]; exact hm1B)
      (by rw [hnEq]; omega) (by rw [hdEq]; exact hdB) (by rw [hmEq]; exact hkB)
      (by rw [hmEq]; exact h2k2B) (by rw [hdEq]; exact h19B) rgD τ hBD hlenD hED
      (by rw [hdEq, hsEq, hmEq]; exact hcat_fits)
  have hdec_eq : (open scoped Classical in decide (w ∈ symCircuitValueLang c)) = I.eval := by
    open scoped Classical in
    rw [← hIw, encSymCircuitValue_mem_symCircuitValueLang_iff c I (hIw ▸ hIdcap)]
    cases I.eval <;> simp
  refine ⟨cEnd, hrunK.trans (hIw' ▸ hdrv), hBEnd, hlenEnd, hlblEnd, hcatEnd, ?_⟩
  rw [hdec_eq]; exact hhaltEnd

/-- **Main Slice 3B theorem**: for every logarithmic depth factor `c : ℕ`, the bounded-depth
normalized symmetric-circuit value language lies in deterministic catalytic logarithmic space
(`symCircuitValueLang c ∈ CL encBits`), compiled directly onto `Turing.MultiTapeTM` via
`CatalyticCounterProgram.mem_CL` (adapting [BuhrmanCleveKouckyLoffSpeelman2014] to the prime-free
4-call `ZMod (2 ^ k)` layer engine). -/
theorem symCircuitValueLang_mem_CL (c : ℕ) :
    symCircuitValueLang c ∈ CL Turing.MultiTapeTM.encBits := by
  refine (symCvpProgram c).mem_CL (10 * c + 6) symCatPoly fun w τ hτ => ?_
  let L := w.length
  let B := (L + 1) ^ (10 * c + 6)
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  have hrej_of_notValid : (¬ ∃ d s m n out, ValidWord c w d s m n out) →
      (open scoped Classical in decide (w ∈ symCircuitValueLang c)) = false := fun hnv => by
    open scoped Classical in
    rw [decide_eq_false_iff_not]
    rintro ⟨I, rfl, hdepth, _⟩
    exact hnv ⟨I.circuit.maxDepth, I.circuit.numGates, I.circuit.maxFanIn, I.circuit.numInputs,
      I.outGate.val, validWord_of_instance I hdepth⟩
  rcases reaches_hdr_setup c w τ with
    ⟨rgV, d, s, m, n, out, hrunH, hBV, hlenV, hout_s, hlenW, hhdrW, hdcap,
      hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10⟩ |
    ⟨hnv, cEnd, hrunR, hBR, hlenR, hlblR, hcatR, hhaltR⟩
  · have hS : SetupRegs d s m n out rgV := ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10⟩
    have hhdr_le : d + s + m + n + out + 5 ≤ L := by
      rw [show L = w.length from rfl, hlenW]
      simp only [SymCircuitValueInstance.encodedLength]; omega
    have hL5 : 5 ≤ L := by omega
    obtain ⟨_, hL2, hL1⟩ := symCvp_poly_bounds (c := c) hL5
    have hdB : d ≤ B := by omega
    have hsB : s ≤ B := by omega
    have hm1B : m + 1 ≤ B := by omega
    have hn2B : n + 2 ≤ B := by omega
    have hmsB : m * s ≤ B := (Nat.mul_le_mul (by omega) (by omega)).trans hL2
    have huniq : ∀ d' s' m' n' out', ValidWord c w d' s' m' n' out' →
        d' = d ∧ s' = s ∧ m' = m ∧ n' = n ∧ out' = out := fun d' s' m' n' out' hv => by
      have h1 : w = SymCircuitValueInstance.headerBits d s m n out ++
          w.drop (d + s + m + n + out + 5) := by rw [← hhdrW, List.take_append_drop]
      have h2 : w = SymCircuitValueInstance.headerBits d' s' m' n' out' ++
          w.drop (d' + s' + m' + n' + out' + 5) := by rw [← hv.hdr_eq, List.take_append_drop]
      obtain ⟨a, b, c', d_, e, _⟩ :=
        SymCircuitValueInstance.headerBits_prefix_inj (h2.symm.trans h1)
      exact ⟨a, b, c', d_, e⟩
    have hrej_at : ∀ {rgR : List ℕ},
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ((symCvpProgram c).initCfg τ) ⟨L_rej, rgR, τ⟩ →
        (∀ x ∈ rgR, x ≤ B) → rgR.length = 30 → (ValidWord c w d s m n out → False) →
        ∃ cEnd, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ((symCvpProgram c).initCfg τ) cEnd ∧
          (∀ x ∈ cEnd.regs, x ≤ B) ∧ cEnd.regs.length = 30 ∧
          cEnd.label ≤ (symCvpProgram c).code.length ∧ cEnd.cat = τ ∧
          (symCvpProgram c).instr cEnd.label =
            .halt (open scoped Classical in decide (w ∈ symCircuitValueLang c)) := by
      intro rgR htoRej hBR hlenR hnot
      obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBR hlenR
      have hnv : ¬ ∃ d' s' m' n' out', ValidWord c w d' s' m' n' out' := by
        rintro ⟨d', s', m', n', out', hv⟩
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq d' s' m' n' out' hv
        exact hnot hv
      exact ⟨cEnd, htoRej.trans hEnd, hrest.1, hrest.2.1, hcodeLen.symm ▸ hrest.2.2.1,
        hrest.2.2.2.1, by rw [hrej_of_notValid hnv]; exact hrest.2.2.2.2⟩
    rcases reaches_valDepth c hlenW hsB hdB rgV τ hBV hlenV hS with
      ⟨hDMono, rgL, hrunD, hBL, hlenL, hSL⟩ | ⟨hnD, rgR, hrunD, hBR, hlenR⟩
    · rcases reaches_valLeaf c hlenW hsB hn2B rgL τ hBL hlenL hSL with
        ⟨hLeafCnt, rgCA, hrunL, hBCA, hlenCA, hSCA⟩ | ⟨hnL, rgR, hrunL, hBR, hlenR⟩
      · rcases reaches_valCA c hlenW hdB hsB hm1B hmsB rgCA τ hBCA hlenCA hSCA with
          ⟨hCAOk, rgK, hrunCA, hBK, hlenK, hSK⟩ | ⟨hnCA, rgR, hrunCA, hBR, hlenR⟩
        · have hCA_pos : ∀ {g}, g < s →
              (0 < d ∧ w.getD ((d + s + m + n + out + 5) + g * d) false = true) →
              (∀ p < m, ((List.range s).filter fun h =>
                  w.getD ((d + s + m + n + out + 5) + s * d + s * (n + 2) +
                    (g * m + p) * s + h) false).length ≤ 1) ∧
              (∀ p, p + 1 < m →
                (∃ h < s, w.getD ((d + s + m + n + out + 5) + s * d + s * (n + 2) +
                  (g * m + (p + 1)) * s + h) false = true) →
                ∃ h < s, w.getD ((d + s + m + n + out + 5) + s * d + s * (n + 2) +
                  (g * m + p) * s + h) false = true) ∧
              (∀ p < m, ∀ h < s, w.getD ((d + s + m + n + out + 5) + s * d + s * (n + 2) +
                  (g * m + p) * s + h) false = true →
                ∀ j < d, w.getD ((d + s + m + n + out + 5) + h * d + j) false = true →
                  j + 1 < d ∧ w.getD ((d + s + m + n + out + 5) + g * d + (j + 1)) false = true) ∧
              (∀ a < m + 1,
                ((List.range m).filter fun p => (List.range s).any fun h =>
                  w.getD ((d + s + m + n + out + 5) + s * d + s * (n + 2) +
                    (g * m + p) * s + h) false).length < a →
                w.getD ((d + s + m + n + out + 5) + s * d + s * (n + 2) + s * m * s +
                  g * (m + 1) + a) false = false) := fun {g} hg hpos => by
            have hni : ¬ (d = 0 ∨ w.getD ((d + s + m + n + out + 5) + g * d) false = false) := by
              simp only [show d ≠ 0 by omega, hpos.2, false_or, Bool.true_eq_false,
                not_false_eq_true]
            simpa only [ValidCAAt, hni, ↓reduceIte] using hCAOk g hg
          have hVW : ValidWord c w d s m n out :=
            { out_lt := hout_s, len_eq := hlenW, hdr_eq := hhdrW, depth_cap := hdcap,
              depth_mono := hDMono, leaf_count := hLeafCnt,
              child_zero := fun g hg h0 => by
                have h := hCAOk g hg; simp only [ValidCAAt, h0, ↓reduceIte] at h; exact h.1,
              child_pos_unique := fun g hg hpos => (hCA_pos hg hpos).1,
              child_pos_prefix := fun g hg hpos => (hCA_pos hg hpos).2.1,
              child_pos_depth := fun g hg hpos => (hCA_pos hg hpos).2.2.1,
              acc_zero := fun g hg h0 => by
                have h := hCAOk g hg; simp only [ValidCAAt, h0, ↓reduceIte] at h; exact h.2,
              acc_pos_le := fun g hg hpos => (hCA_pos hg hpos).2.2.2 }
          obtain ⟨cEnd, htail, hBEnd, hlenEnd, hlblEnd, hcatEnd, hhaltEnd⟩ :=
            symCircuitValue_valid_run c hτ hVW huniq rgK hBK hlenK hSK
          exact ⟨cEnd, ((((hrunH.trans hrunD).trans hrunL).trans hrunCA).trans htail),
            hBEnd, hlenEnd, hcodeLen.symm ▸ hlblEnd, hcatEnd, hhaltEnd⟩
        · refine hrej_at (((hrunH.trans hrunD).trans hrunL).trans hrunCA) hBR hlenR fun hv =>
            hnCA fun g hg => ?_
          dsimp only [ValidCAAt]; split_ifs with h0
          · exact ⟨hv.child_zero g hg h0, hv.acc_zero g hg h0⟩
          · have hpos : 0 < d ∧ w.getD ((d + s + m + n + out + 5) + g * d) false = true := by
              push Not at h0
              refine ⟨Nat.pos_of_ne_zero h0.1, ?_⟩
              cases hb : w.getD ((d + s + m + n + out + 5) + g * d) false
              · exact absurd hb h0.2
              · rfl
            exact ⟨hv.child_pos_unique g hg hpos, hv.child_pos_prefix g hg hpos,
              hv.child_pos_depth g hg hpos, hv.acc_pos_le g hg hpos⟩
      · exact hrej_at ((hrunH.trans hrunD).trans hrunL) hBR hlenR fun hv => hnL hv.leaf_count
    · exact hrej_at (hrunH.trans hrunD) hBR hlenR fun hv => hnD hv.depth_mono
  · exact ⟨cEnd, hrunR, hBR, hlenR, hcodeLen.symm ▸ hlblR, hcatR,
      by rw [hrej_of_notValid hnv]; exact hhaltR⟩

end Cslib.Complexity
