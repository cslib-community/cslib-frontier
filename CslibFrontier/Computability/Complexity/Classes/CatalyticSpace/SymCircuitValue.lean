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
  code :=
    hdrBlock L_hdr L_rej ++
    (setupBlock c L_setup L_rej ++
    (valDepthBlock L_valDepth L_rej ++
    (valLeafBlock L_valLeaf L_rej ++
    (valCABlock L_valCA L_rej ++
    (kSetupBlock L_kSetup ++
    (driverBlock L_driver L_dispatch L_acc L_rej ++
    (dispatchBlock L_dispatch L_driverRet L_apply L_addCh ++
    (applyLeavesBlock L_apply L_popRest L_bump ++
    (bumpTblBlock L_bump L_afterMid ++
    (addChildSumsBlock L_addCh L_pushNext L_popRest L_bump L_accum ++
    (accumLookupBlock L_accum L_addCh ++
    [ .halt true, .halt false ])))))))))))

private theorem symCvpProgram_code_length (c : ℕ) : (symCvpProgram c).code.length = L_codeLen := by
  simp only [symCvpProgram, List.length_append, List.length_cons, List.length_nil, hdrBlock,
    setupBlock, valDepthBlock, valLeafBlock, valCABlock, kSetupBlock, driverBlock, dispatchBlock,
    applyLeavesBlock, bumpTblBlock, addChildSumsBlock, accumLookupBlock, symRippleBlock,
    readCellBlock, addCellBlock, L_codeLen]

/-- Catalytic tape length polynomial `(N + 1) * N * (2 * N + 4) * (N + 1)`. -/
private noncomputable def symCatPoly : Polynomial ℕ :=
  (Polynomial.X + 1) * Polynomial.X * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) *
    (Polynomial.X + 1)

private theorem symCatPoly_eval (N : ℕ) :
    symCatPoly.eval N = (N + 1) * N * (2 * N + 4) * (N + 1) := by
  simp [symCatPoly]

/-! ### Section 4: Generic `CatalyticCounterProgram` stepping and block lemmas -/

private theorem codeAt_self (P : CatalyticCounterProgram) : P.CodeAt 0 P.code := fun i hi => by
  simp [CatalyticCounterProgram.instr, List.getD_eq_getElem?_getD, hi]

private theorem codeAt_append_left {P : CatalyticCounterProgram} {base : ℕ}
    {a b : List CatInstr} (h : P.CodeAt base (a ++ b)) : P.CodeAt base a := fun i hi => by
  have := h i (by simp; omega)
  simpa [List.getElem_append_left hi] using this

private theorem codeAt_append_right {P : CatalyticCounterProgram} {base : ℕ}
    {a b : List CatInstr} (h : P.CodeAt base (a ++ b)) : P.CodeAt (base + a.length) b :=
  fun i hi => by
    have := h (a.length + i) (by simp; omega)
    rw [show base + (a.length + i) = base + a.length + i by omega,
      List.getElem_append_right (Nat.le_add_right _ _)] at this
    simpa [Nat.add_sub_cancel_left] using this

private theorem codeAt_append_right' {P : CatalyticCounterProgram} {base base' : ℕ}
    {a b : List CatInstr} (h : P.CodeAt base (a ++ b)) (heq : base + a.length = base') :
    P.CodeAt base' b := heq ▸ codeAt_append_right h

private theorem codeAt_sym_hdr (c : ℕ) :
    (symCvpProgram c).CodeAt L_hdr (hdrBlock L_hdr L_rej) :=
  codeAt_append_left (codeAt_self (symCvpProgram c))

private theorem codeAt_sym_tail1 (c : ℕ) :
    (symCvpProgram c).CodeAt L_setup
      (setupBlock c L_setup L_rej ++
      (valDepthBlock L_valDepth L_rej ++
      (valLeafBlock L_valLeaf L_rej ++
      (valCABlock L_valCA L_rej ++
      (kSetupBlock L_kSetup ++
      (driverBlock L_driver L_dispatch L_acc L_rej ++
      (dispatchBlock L_dispatch L_driverRet L_apply L_addCh ++
      (applyLeavesBlock L_apply L_popRest L_bump ++
      (bumpTblBlock L_bump L_afterMid ++
      (addChildSumsBlock L_addCh L_pushNext L_popRest L_bump L_accum ++
      (accumLookupBlock L_accum L_addCh ++
      [.halt true, .halt false]))))))))))) :=
  codeAt_append_right' (codeAt_self (symCvpProgram c)) (by simp [hdrBlock, L_hdr, L_setup])

private theorem codeAt_sym_setup (c : ℕ) :
    (symCvpProgram c).CodeAt L_setup (setupBlock c L_setup L_rej) :=
  codeAt_append_left (codeAt_sym_tail1 c)

private theorem codeAt_sym_tail2 (c : ℕ) :
    (symCvpProgram c).CodeAt L_valDepth
      (valDepthBlock L_valDepth L_rej ++
      (valLeafBlock L_valLeaf L_rej ++
      (valCABlock L_valCA L_rej ++
      (kSetupBlock L_kSetup ++
      (driverBlock L_driver L_dispatch L_acc L_rej ++
      (dispatchBlock L_dispatch L_driverRet L_apply L_addCh ++
      (applyLeavesBlock L_apply L_popRest L_bump ++
      (bumpTblBlock L_bump L_afterMid ++
      (addChildSumsBlock L_addCh L_pushNext L_popRest L_bump L_accum ++
      (accumLookupBlock L_accum L_addCh ++
      [.halt true, .halt false])))))))))) :=
  codeAt_append_right' (codeAt_sym_tail1 c) (by simp [setupBlock, L_setup, L_valDepth])

private theorem codeAt_sym_valDepth (c : ℕ) :
    (symCvpProgram c).CodeAt L_valDepth (valDepthBlock L_valDepth L_rej) :=
  codeAt_append_left (codeAt_sym_tail2 c)

private theorem codeAt_sym_tail3 (c : ℕ) :
    (symCvpProgram c).CodeAt L_valLeaf
      (valLeafBlock L_valLeaf L_rej ++
      (valCABlock L_valCA L_rej ++
      (kSetupBlock L_kSetup ++
      (driverBlock L_driver L_dispatch L_acc L_rej ++
      (dispatchBlock L_dispatch L_driverRet L_apply L_addCh ++
      (applyLeavesBlock L_apply L_popRest L_bump ++
      (bumpTblBlock L_bump L_afterMid ++
      (addChildSumsBlock L_addCh L_pushNext L_popRest L_bump L_accum ++
      (accumLookupBlock L_accum L_addCh ++
      [.halt true, .halt false]))))))))) :=
  codeAt_append_right' (codeAt_sym_tail2 c) (by simp [valDepthBlock, L_valDepth, L_valLeaf])

private theorem codeAt_sym_valLeaf (c : ℕ) :
    (symCvpProgram c).CodeAt L_valLeaf (valLeafBlock L_valLeaf L_rej) :=
  codeAt_append_left (codeAt_sym_tail3 c)

private theorem codeAt_sym_tail4 (c : ℕ) :
    (symCvpProgram c).CodeAt L_valCA
      (valCABlock L_valCA L_rej ++
      (kSetupBlock L_kSetup ++
      (driverBlock L_driver L_dispatch L_acc L_rej ++
      (dispatchBlock L_dispatch L_driverRet L_apply L_addCh ++
      (applyLeavesBlock L_apply L_popRest L_bump ++
      (bumpTblBlock L_bump L_afterMid ++
      (addChildSumsBlock L_addCh L_pushNext L_popRest L_bump L_accum ++
      (accumLookupBlock L_accum L_addCh ++
      [.halt true, .halt false])))))))) :=
  codeAt_append_right' (codeAt_sym_tail3 c) (by simp [valLeafBlock, L_valLeaf, L_valCA])

private theorem codeAt_sym_valCA (c : ℕ) :
    (symCvpProgram c).CodeAt L_valCA (valCABlock L_valCA L_rej) :=
  codeAt_append_left (codeAt_sym_tail4 c)

private theorem codeAt_sym_tail5 (c : ℕ) :
    (symCvpProgram c).CodeAt L_kSetup
      (kSetupBlock L_kSetup ++
      (driverBlock L_driver L_dispatch L_acc L_rej ++
      (dispatchBlock L_dispatch L_driverRet L_apply L_addCh ++
      (applyLeavesBlock L_apply L_popRest L_bump ++
      (bumpTblBlock L_bump L_afterMid ++
      (addChildSumsBlock L_addCh L_pushNext L_popRest L_bump L_accum ++
      (accumLookupBlock L_accum L_addCh ++
      [.halt true, .halt false]))))))) :=
  codeAt_append_right' (codeAt_sym_tail4 c) (by simp [valCABlock, L_valCA, L_kSetup])

private theorem codeAt_sym_kSetup (c : ℕ) :
    (symCvpProgram c).CodeAt L_kSetup (kSetupBlock L_kSetup) :=
  codeAt_append_left (codeAt_sym_tail5 c)

private theorem codeAt_sym_tail6 (c : ℕ) :
    (symCvpProgram c).CodeAt L_driver
      (driverBlock L_driver L_dispatch L_acc L_rej ++
      (dispatchBlock L_dispatch L_driverRet L_apply L_addCh ++
      (applyLeavesBlock L_apply L_popRest L_bump ++
      (bumpTblBlock L_bump L_afterMid ++
      (addChildSumsBlock L_addCh L_pushNext L_popRest L_bump L_accum ++
      (accumLookupBlock L_accum L_addCh ++
      [.halt true, .halt false])))))) :=
  codeAt_append_right' (codeAt_sym_tail5 c) (by simp [kSetupBlock, L_kSetup, L_driver])

private theorem codeAt_sym_driver (c : ℕ) :
    (symCvpProgram c).CodeAt L_driver (driverBlock L_driver L_dispatch L_acc L_rej) :=
  codeAt_append_left (codeAt_sym_tail6 c)

private theorem codeAt_sym_tail7 (c : ℕ) :
    (symCvpProgram c).CodeAt L_dispatch
      (dispatchBlock L_dispatch L_driverRet L_apply L_addCh ++
      (applyLeavesBlock L_apply L_popRest L_bump ++
      (bumpTblBlock L_bump L_afterMid ++
      (addChildSumsBlock L_addCh L_pushNext L_popRest L_bump L_accum ++
      (accumLookupBlock L_accum L_addCh ++
      [.halt true, .halt false]))))) :=
  codeAt_append_right' (codeAt_sym_tail6 c)
    (by simp [driverBlock, readCellBlock, L_driver, L_dispatch])

private theorem codeAt_sym_dispatch (c : ℕ) :
    (symCvpProgram c).CodeAt L_dispatch (dispatchBlock L_dispatch L_driverRet L_apply L_addCh) :=
  codeAt_append_left (codeAt_sym_tail7 c)

private theorem codeAt_sym_tail8 (c : ℕ) :
    (symCvpProgram c).CodeAt L_apply
      (applyLeavesBlock L_apply L_popRest L_bump ++
      (bumpTblBlock L_bump L_afterMid ++
      (addChildSumsBlock L_addCh L_pushNext L_popRest L_bump L_accum ++
      (accumLookupBlock L_accum L_addCh ++
      [.halt true, .halt false])))) :=
  codeAt_append_right' (codeAt_sym_tail7 c) (by simp [dispatchBlock, L_dispatch, L_apply])

private theorem codeAt_sym_apply (c : ℕ) :
    (symCvpProgram c).CodeAt L_apply (applyLeavesBlock L_apply L_popRest L_bump) :=
  codeAt_append_left (codeAt_sym_tail8 c)

private theorem codeAt_sym_tail9 (c : ℕ) :
    (symCvpProgram c).CodeAt L_bump
      (bumpTblBlock L_bump L_afterMid ++
      (addChildSumsBlock L_addCh L_pushNext L_popRest L_bump L_accum ++
      (accumLookupBlock L_accum L_addCh ++
      [.halt true, .halt false]))) :=
  codeAt_append_right' (codeAt_sym_tail8 c)
    (by simp [applyLeavesBlock, symRippleBlock, L_apply, L_bump])

private theorem codeAt_sym_bump (c : ℕ) :
    (symCvpProgram c).CodeAt L_bump (bumpTblBlock L_bump L_afterMid) :=
  codeAt_append_left (codeAt_sym_tail9 c)

private theorem codeAt_sym_tail10 (c : ℕ) :
    (symCvpProgram c).CodeAt L_addCh
      (addChildSumsBlock L_addCh L_pushNext L_popRest L_bump L_accum ++
      (accumLookupBlock L_accum L_addCh ++
      [.halt true, .halt false])) :=
  codeAt_append_right' (codeAt_sym_tail9 c)
    (by simp [bumpTblBlock, readCellBlock, symRippleBlock, L_bump, L_addCh])

private theorem codeAt_sym_addCh (c : ℕ) :
    (symCvpProgram c).CodeAt L_addCh
      (addChildSumsBlock L_addCh L_pushNext L_popRest L_bump L_accum) :=
  codeAt_append_left (codeAt_sym_tail10 c)

private theorem codeAt_sym_tail11 (c : ℕ) :
    (symCvpProgram c).CodeAt L_accum
      (accumLookupBlock L_accum L_addCh ++ [.halt true, .halt false]) :=
  codeAt_append_right' (codeAt_sym_tail10 c)
    (by simp [addChildSumsBlock, addCellBlock, symRippleBlock, L_addCh, L_accum])

private theorem codeAt_sym_accum (c : ℕ) :
    (symCvpProgram c).CodeAt L_accum (accumLookupBlock L_accum L_addCh) :=
  codeAt_append_left (codeAt_sym_tail11 c)

private theorem codeAt_sym_halt (c : ℕ) :
    (symCvpProgram c).CodeAt L_acc [.halt true, .halt false] :=
  codeAt_append_right' (codeAt_sym_tail11 c)
    (by simp [accumLookupBlock, readCellBlock, addCellBlock, symRippleBlock, L_accum, L_acc])

private theorem sym_instr_acc (c : ℕ) : (symCvpProgram c).instr L_acc = .halt true :=
  codeAt_sym_halt c 0 (by decide)

private theorem sym_instr_rej (c : ℕ) : (symCvpProgram c).instr L_rej = .halt false :=
  codeAt_sym_halt c 1 (by decide)

/-! #### Generic single-instruction and loop reachability combinators -/

private theorem pstep_assign {P : CatalyticCounterProgram} {w : List Bool} {B lbl dst next : ℕ}
    {rhs : CounterProgram.Expr} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers) (hlbl : lbl ≤ P.code.length)
    (hi : P.instr lbl = .assign dst rhs next) :
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩ ⟨next, regs.set dst (rhs.eval regs), cat⟩ := by
  have h := CatalyticCounterProgram.Reaches.step (P := P) (w := w) (Inv := P.Running B)
    (c := ⟨lbl, regs, cat⟩) ⟨hB, hlen, hlbl, fun b hb => by rw [hi] at hb; cases hb⟩ (.refl _)
  simpa [CatalyticCounterProgram.exec, hi] using h

private theorem pstep_lt {P : CatalyticCounterProgram} {w : List Bool} {B lbl onT onF : ℕ}
    {a b : CounterProgram.Expr} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers) (hlbl : lbl ≤ P.code.length)
    (hi : P.instr lbl = .lt a b onT onF) :
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩
      ⟨if a.eval regs < b.eval regs then onT else onF, regs, cat⟩ := by
  have h := CatalyticCounterProgram.Reaches.step (P := P) (w := w) (Inv := P.Running B)
    (c := ⟨lbl, regs, cat⟩) ⟨hB, hlen, hlbl, fun b hb => by rw [hi] at hb; cases hb⟩ (.refl _)
  simpa [CatalyticCounterProgram.exec, hi] using h

private theorem pstep_inRead {P : CatalyticCounterProgram} {w : List Bool} {B lbl onT onF onN : ℕ}
    {addr : CounterProgram.Expr} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers) (hlbl : lbl ≤ P.code.length)
    (hi : P.instr lbl = .inRead addr onT onF onN) :
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩
      ⟨match w[addr.eval regs]? with | some true => onT | some false => onF | none => onN,
        regs, cat⟩ := by
  have h := CatalyticCounterProgram.Reaches.step (P := P) (w := w) (Inv := P.Running B)
    (c := ⟨lbl, regs, cat⟩) ⟨hB, hlen, hlbl, fun b hb => by rw [hi] at hb; cases hb⟩ (.refl _)
  rw [CatalyticCounterProgram.exec, hi] at h
  exact h

private theorem pstep_catRead {P : CatalyticCounterProgram} {w : List Bool} {B lbl onT onF onN : ℕ}
    {addr : CounterProgram.Expr} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers) (hlbl : lbl ≤ P.code.length)
    (hi : P.instr lbl = .catRead addr onT onF onN) :
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩
      ⟨match cat[addr.eval regs]? with | some true => onT | some false => onF | none => onN,
        regs, cat⟩ := by
  have h := CatalyticCounterProgram.Reaches.step (P := P) (w := w) (Inv := P.Running B)
    (c := ⟨lbl, regs, cat⟩) ⟨hB, hlen, hlbl, fun b hb => by rw [hi] at hb; cases hb⟩ (.refl _)
  rw [CatalyticCounterProgram.exec, hi] at h
  exact h

private theorem pstep_catFlip {P : CatalyticCounterProgram} {w : List Bool} {B lbl next : ℕ}
    {addr : CounterProgram.Expr} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers) (hlbl : lbl ≤ P.code.length)
    (hi : P.instr lbl = .catFlip addr next) :
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩ ⟨next, regs, flipBitList cat (addr.eval regs)⟩ := by
  have h := CatalyticCounterProgram.Reaches.step (P := P) (w := w) (Inv := P.Running B)
    (c := ⟨lbl, regs, cat⟩) ⟨hB, hlen, hlbl, fun b hb => by rw [hi] at hb; cases hb⟩ (.refl _)
  simpa [CatalyticCounterProgram.exec, hi] using h

private theorem mem_set_le {l : List ℕ} {B i v : ℕ} (hl : ∀ x ∈ l, x ≤ B) (hv : v ≤ B) :
    ∀ x ∈ l.set i v, x ≤ B := fun _ hx =>
  (List.mem_or_eq_of_mem_set hx).elim (hl _) (· ▸ hv)

private theorem pstep_assign_bound {P : CatalyticCounterProgram} {w : List Bool}
    {B lbl r next v : ℕ} {e : Expr} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers) (hlbl : lbl ≤ P.code.length)
    (hi : P.instr lbl = .assign r e next) (he : e.eval regs = v) (hv : v ≤ B) :
    let rg' := regs.set r v
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩ ⟨next, rg', cat⟩ ∧
    (∀ x ∈ rg', x ≤ B) ∧ rg'.length = P.registers ∧
    (∀ i, i ≠ r → rg'.getD i 0 = regs.getD i 0) ∧
    (r < P.registers → rg'.getD r 0 = v) :=
  ⟨by simpa only [he] using pstep_assign hB hlen hlbl hi,
   mem_set_le hB hv, by simp [hlen],
   fun _ hne => List.getD_set_ne hne.symm,
   fun hr => List.getD_set_self (by omega)⟩

private theorem symCvp_assign_step (c : ℕ) {w : List Bool} {B lbl r next v : ℕ} {e : Expr}
    {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 30) (hlbl : lbl ≤ L_codeLen)
    (hi : (symCvpProgram c).instr lbl = .assign r e next) (he : e.eval regs = v) (hv : v ≤ B) :
    let rg' := regs.set r v
    (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨lbl, regs, cat⟩ ⟨next, rg', cat⟩ ∧
    (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
    (∀ i, i ≠ r → rg'.getD i 0 = regs.getD i 0) ∧
    (r < 30 → rg'.getD r 0 = v) :=
  pstep_assign_bound hB hlen ((symCvpProgram_code_length c).symm ▸ hlbl) hi he hv

private theorem symCvp_assign_pair (c : ℕ) {w : List Bool} {B l₁ l₂ l₃ r₁ r₂ v₁ v₂ : ℕ}
    {e₁ e₂ : Expr} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 30)
    (hl₁ : l₁ ≤ L_codeLen) (hl₂ : l₂ ≤ L_codeLen)
    (hi₁ : (symCvpProgram c).instr l₁ = .assign r₁ e₁ l₂)
    (hi₂ : (symCvpProgram c).instr l₂ = .assign r₂ e₂ l₃)
    (he₁ : e₁.eval regs = v₁) (hv₁ : v₁ ≤ B)
    (he₂ : e₂.eval (regs.set r₁ v₁) = v₂) (hv₂ : v₂ ≤ B) :
    let rg' := (regs.set r₁ v₁).set r₂ v₂
    (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨l₁, regs, cat⟩ ⟨l₃, rg', cat⟩ ∧
    (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
    (∀ i, i ≠ r₁ → i ≠ r₂ → rg'.getD i 0 = regs.getD i 0) ∧
    (r₁ ≠ r₂ → r₁ < 30 → rg'.getD r₁ 0 = v₁) ∧
    (r₂ < 30 → rg'.getD r₂ 0 = v₂) := by
  obtain ⟨hs1, hB1, hlen1, hne1, hself1⟩ := symCvp_assign_step c hB hlen hl₁ hi₁ he₁ hv₁
  obtain ⟨hs2, hB2, hlen2, hne2, hself2⟩ := symCvp_assign_step c hB1 hlen1 hl₂ hi₂ he₂ hv₂
  exact ⟨hs1.trans hs2, hB2, hlen2, fun i h1 h2 => (hne2 i h2).trans (hne1 i h1),
    fun h12 hr1 => (hne2 r₁ h12).trans (hself1 hr1), hself2⟩

private theorem rej_halt_cfg (c : ℕ) {w : List Bool} {B : ℕ} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 30) :
    ∃ cEnd, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B) ⟨L_rej, regs, cat⟩ cEnd ∧
      (∀ x ∈ cEnd.regs, x ≤ B) ∧ cEnd.regs.length = 30 ∧ cEnd.label ≤ L_codeLen ∧
      cEnd.cat = cat ∧ (symCvpProgram c).instr cEnd.label = .halt false :=
  ⟨⟨L_rej, regs, cat⟩, .refl _, hB, hlen, Nat.le_succ _, rfl, sym_instr_rej c⟩

/-- Generic counting loop for `P : CatalyticCounterProgram` with expression upper bound `boundE`
preserving registers `< idxReg`. -/
private theorem preaches_forLoop {P : CatalyticCounterProgram} {w : List Bool}
    {B lHead lBody lInc lExit idxReg bound : ℕ} {boundE : Expr}
    (hlHead : lHead ≤ P.code.length) (hlInc : lInc ≤ P.code.length)
    (hHead : P.instr lHead = .lt (reg idxReg) boundE lBody lExit)
    (hInc : P.instr lInc = .assign idxReg (add (reg idxReg) (const 1)) lHead)
    (hidx : idxReg < P.registers) (hboundB : bound ≤ B)
    (RegInv : List ℕ → Prop)
    (hRegInv : ∀ rg rg', (∀ i < idxReg, rg'.getD i 0 = rg.getD i 0) → RegInv rg → RegInv rg')
    (hBoundEval : ∀ rg, RegInv rg → boundE.eval rg = bound)
    (CatInv : List Bool → Prop)
    (Rel : ℕ → List Bool → List Bool → Prop)
    (hRel_done : ∀ ct, CatInv ct → Rel bound ct ct)
    (hbody : ∀ k < bound, ∀ rg ct,
      (∀ x ∈ rg, x ≤ B) → rg.length = P.registers → rg.getD idxReg 0 = k →
      RegInv rg → CatInv ct →
      ∃ rg1 ct1,
        P.Reaches w (P.Running B) ⟨lBody, rg, ct⟩ ⟨lInc, rg1, ct1⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = P.registers ∧
        (∀ i ≤ idxReg, rg1.getD i 0 = rg.getD i 0) ∧
        CatInv ct1 ∧ (∀ ct', Rel (k + 1) ct1 ct' → Rel k ct ct')) :
    ∀ (rem k : ℕ) (rg : List ℕ) (ct : List Bool),
      k + rem = bound → (∀ x ∈ rg, x ≤ B) → rg.length = P.registers →
      rg.getD idxReg 0 = k → RegInv rg → CatInv ct →
      ∃ rg' ct',
        P.Reaches w (P.Running B) ⟨lHead, rg, ct⟩ ⟨lExit, rg', ct'⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = P.registers ∧
        (∀ i < idxReg, rg'.getD i 0 = rg.getD i 0) ∧
        CatInv ct' ∧ Rel k ct ct' := by
  intro rem
  induction rem with
  | zero =>
    intro k rg ct hk hB hlen hix hRI hCI
    obtain rfl : k = bound := by omega
    have hs := pstep_lt (w := w) (cat := ct) hB hlen hlHead hHead
    simp only [eval_reg, hix, hBoundEval rg hRI, Nat.lt_irrefl, ↓reduceIte] at hs
    exact ⟨rg, ct, hs, hB, hlen, fun _ _ => rfl, hCI, hRel_done ct hCI⟩
  | succ rem ih =>
    intro k rg ct hk hB hlen hix hRI hCI
    have hlt : k < bound := by omega
    have hsH := pstep_lt (w := w) (cat := ct) hB hlen hlHead hHead
    simp only [eval_reg, hix, hBoundEval rg hRI, hlt, ↓reduceIte] at hsH
    obtain ⟨rg1, ct1, hrunB, hB1, hlen1, hreg1, hCI1, hstepRel⟩ :=
      hbody k hlt rg ct hB hlen hix hRI hCI
    obtain ⟨hsI, hB2, hlen2, hne2, hself2⟩ := pstep_assign_bound (cat := ct1) (v := k + 1) hB1
      hlen1 hlInc hInc (by simp only [eval_add, eval_reg, eval_const, hreg1 idxReg le_rfl, hix])
      (by omega)
    have hrg2_lt : ∀ i < idxReg, (rg1.set idxReg (k + 1)).getD i 0 = rg.getD i 0 := fun i hi =>
      (hne2 i (by omega)).trans (hreg1 i (by omega))
    obtain ⟨rg', ct', htail, hB', hlen', hreg', hCI', hRel'⟩ :=
      ih (k + 1) (rg1.set idxReg (k + 1)) ct1 (by omega) hB2 hlen2
        (hself2 hidx) (hRegInv rg _ hrg2_lt hRI) hCI1
    exact ⟨rg', ct', ((hsH.trans hrunB).trans hsI).trans htail, hB', hlen',
      fun i hi => by rw [hreg' i hi, hrg2_lt i hi], hCI', hstepRel ct' hRel'⟩

/-- Generic counting loop with `idxReg := 0` entry at `lInit`. -/
private theorem preaches_forLoop_init {P : CatalyticCounterProgram} {w : List Bool}
    {B lInit lHead lBody lInc lExit idxReg bound : ℕ} {boundE : Expr}
    (hlInit : lInit ≤ P.code.length) (hlHead : lHead ≤ P.code.length)
    (hlInc : lInc ≤ P.code.length)
    (hInit : P.instr lInit = .assign idxReg (const 0) lHead)
    (hHead : P.instr lHead = .lt (reg idxReg) boundE lBody lExit)
    (hInc : P.instr lInc = .assign idxReg (add (reg idxReg) (const 1)) lHead)
    (hidx : idxReg < P.registers) (hboundB : bound ≤ B)
    (RegInv : List ℕ → Prop)
    (hRegInv : ∀ rg rg', (∀ i < idxReg, rg'.getD i 0 = rg.getD i 0) → RegInv rg → RegInv rg')
    (hBoundEval : ∀ rg, RegInv rg → boundE.eval rg = bound)
    (CatInv : List Bool → Prop)
    (Rel : ℕ → List Bool → List Bool → Prop)
    (hRel_done : ∀ ct, CatInv ct → Rel bound ct ct)
    (hbody : ∀ k < bound, ∀ rg ct,
      (∀ x ∈ rg, x ≤ B) → rg.length = P.registers → rg.getD idxReg 0 = k →
      RegInv rg → CatInv ct →
      ∃ rg1 ct1,
        P.Reaches w (P.Running B) ⟨lBody, rg, ct⟩ ⟨lInc, rg1, ct1⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = P.registers ∧
        (∀ i ≤ idxReg, rg1.getD i 0 = rg.getD i 0) ∧
        CatInv ct1 ∧ (∀ ct', Rel (k + 1) ct1 ct' → Rel k ct ct'))
    (rg : List ℕ) (ct : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = P.registers)
    (hRI : RegInv rg) (hCI : CatInv ct) :
    ∃ rg' ct',
      P.Reaches w (P.Running B) ⟨lInit, rg, ct⟩ ⟨lExit, rg', ct'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = P.registers ∧
      (∀ i < idxReg, rg'.getD i 0 = rg.getD i 0) ∧
      CatInv ct' ∧ Rel 0 ct ct' := by
  have hs0 := pstep_assign (w := w) (cat := ct) hB hlen hlInit hInit
  let rg0 := rg.set idxReg 0
  have hrg0_lt : ∀ i < idxReg, rg0.getD i 0 = rg.getD i 0 := fun i hi => by
    simp [rg0, List.getD_eq_getElem?_getD, List.getElem?_set_ne (show idxReg ≠ i by omega)]
  have hrg0_idx : rg0.getD idxReg 0 = 0 := by
    simp [rg0, List.getD_eq_getElem?_getD, hlen, hidx]
  obtain ⟨rg', ct', hloop, hB', hlen', hreg', hCI', hRel'⟩ :=
    preaches_forLoop hlHead hlInc hHead hInc hidx hboundB RegInv hRegInv hBoundEval CatInv Rel
      hRel_done hbody bound 0 rg0 ct (Nat.zero_add bound) (mem_set_le hB (Nat.zero_le _))
      (by simp [rg0, hlen]) hrg0_idx (hRegInv rg rg0 hrg0_lt hRI) hCI
  exact ⟨rg', ct', hs0.trans hloop, hB', hlen', fun i hi => by rw [hreg' i hi, hrg0_lt i hi],
    hCI', hRel'⟩

/-! #### Bank-cell bit access, `symRippleBlock`, `readCellBlock`, and `addCellBlock` -/

/-- Slice of `k` bits at `(ℓ, g, slot)` on catalytic tape `cat`. -/
private def cellBits (s k : ℕ) (cat : List Bool) (ℓ g slot : ℕ) : Fin k → Bool :=
  fun b => cat.getD (bankBitAddr s k ℓ g slot b.val) false

private theorem decodeBanks_out_eq (d s k : ℕ) (cat : List Bool) (ℓ : Fin (d + 1)) (g : Fin s) :
    (decodeBanks d s k cat).out ℓ g = ofBits (cellBits s k cat ℓ.val g.val 0) := rfl

private theorem decodeBanks_sum_eq (d s k : ℕ) (cat : List Bool) (ℓ : Fin (d + 1)) (g : Fin s) :
    (decodeBanks d s k cat).sum ℓ g = ofBits (cellBits s k cat ℓ.val g.val 1) := rfl

private theorem decodeBanks_tbl_eq (d s k : ℕ) (cat : List Bool) (ℓ : Fin (d + 1)) (g : Fin s)
    (y : ZMod (2 ^ k)) :
    (decodeBanks d s k cat).tbl ℓ g y = ofBits (cellBits s k cat ℓ.val g.val (2 + y.val)) := rfl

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
    (hbase : base + 6 ≤ P.code.length) (hregLen : P.registers = 30)
    (hℓ : ℓ < d + 1) (hg : g < s) (hslot : slot < 2 ^ k + 2) (hkB : k ≤ B) (sgn : Bool)
    (hℓE : ∀ rg : List ℕ, (∀ i < 29, rg.getD i 0 = rg.getD i 0) →
      rg.getD 1 0 = s → rg.getD 11 0 = k → rg.getD 12 0 = 2 ^ k →
      True) :
    ∀ (RegCtx : List ℕ → Prop),
      (∀ rg rg', (∀ i < 29, rg'.getD i 0 = rg.getD i 0) → RegCtx rg → RegCtx rg') →
      (∀ rg, RegCtx rg → ℓE.eval rg = ℓ ∧ gE.eval rg = g ∧ slotE.eval rg = slot) →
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
  have _ := hℓE
  intro RegCtx hCtxPres hEval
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
    have hs0 := pstep_lt (w := w) (cat := cat) hB (hregLen ▸ hlen) (by omega) hi0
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
    have hs0 := pstep_lt (w := w) (cat := cat) hB (hregLen ▸ hlen) (by omega) hi0
    simp only [eval_reg, h29, h11, hpk, ↓reduceIte] at hs0
    let oldBit := cat.getD (bankBitAddr s k ℓ g slot p) false
    have hcat_get : cat[bankBitAddr s k ℓ g slot p]? = some oldBit := by
      simp [oldBit, List.getD_eq_getElem?_getD, haddr_lt]
    let cat1 := flipBitList cat (bankBitAddr s k ℓ g slot p)
    have hcat1_len : cat1.length = cat.length := length_flipBitList _ _
    have hcat1_other : ∀ idx, (∀ b < k, idx ≠ bankBitAddr s k ℓ g slot b) →
        cat1.getD idx false = cat.getD idx false := fun idx hidx => by
      have hne := hidx p hpk
      simp only [cat1, flipBitList, List.getElem?_eq_getElem haddr_lt, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne hne.symm]
    have hcat1_cell : cellBits s k cat1 ℓ g slot =
        Function.update (cellBits s k cat ℓ g slot) ⟨p, hpk⟩ (!oldBit) :=
      cellBits_flip_self hpk haddr_lt
    have hcont : P.Reaches w (P.Running B) ⟨base, regs, cat⟩ ⟨base + 6, regs, cat1⟩ →
        oldBit = sgn →
        ∃ regs' cat',
          P.Reaches w (P.Running B) ⟨base, regs, cat⟩ ⟨ret, regs', cat'⟩ ∧
          (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 30 ∧
          (∀ i < 29, regs'.getD i 0 = regs.getD i 0) ∧
          cat'.length = cat.length ∧
          cellBits s k cat' ℓ g slot =
            (if sgn then rippleAddBit k p else rippleSubBit k p) (cellBits s k cat ℓ g slot) ∧
          (∀ idx, (∀ b < k, idx ≠ bankBitAddr s k ℓ g slot b) →
            cat'.getD idx false = cat.getD idx false) := by
      intro hto6 heq_s
      have hs6 := pstep_assign (w := w) (cat := cat1) hB (hregLen ▸ hlen) (by omega) hi6
      simp only [eval_add, eval_reg, eval_const, h29] at hs6
      let regs1 := regs.set 29 (p + 1)
      have hlt29 : ∀ i < 29, regs1.getD i 0 = regs.getD i 0 := fun i hi => by
        simp [regs1, List.getD_eq_getElem?_getD, List.getElem?_set_ne (show 29 ≠ i by omega)]
      obtain ⟨regs', cat', hrest, hB', hlen', hreg', hclen', hcell', hoth'⟩ :=
        ih (p + 1) regs1 cat1 (by omega) (mem_set_le hB (by omega)) (by simp [regs1, hlen])
          (by rw [hlt29 1 (by omega), h1]) (by rw [hlt29 11 (by omega), h11])
          (by rw [hlt29 12 (by omega), h12]) (by rw [hlt29 20 (by omega), h20])
          (by simp [regs1, List.getD_eq_getElem?_getD, hlen])
          (hCtxPres regs regs1 hlt29 hCtx) (by omega)
      refine ⟨regs', cat', hto6.trans (hs6.trans hrest), hB', hlen',
        fun i hi => by rw [hreg' i hi, hlt29 i hi], hclen'.trans hcat1_len, ?_,
        fun idx hidx => (hoth' idx hidx).trans (hcat1_other idx hidx)⟩
      have hob : cellBits s k cat ℓ g slot ⟨p, hpk⟩ = sgn := heq_s
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcell' hob heq_s ⊢
        rw [hcell', hcat1_cell, heq_s]; conv_rhs => rw [rippleSubBit.eq_1]
        simp only [hpk, ↓reduceDIte, hob, Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte] at hcell' hob heq_s ⊢
        rw [hcell', hcat1_cell, heq_s]; conv_rhs => rw [rippleAddBit.eq_1]
        simp only [hpk, ↓reduceDIte, hob, ↓reduceIte]
    have hs1 := pstep_catRead (w := w) (cat := cat) hB (hregLen ▸ hlen) (by omega) hi1
    rw [ha_eval, hcat_get] at hs1
    cases hold : oldBit
    · simp only [hold] at hs1
      have hs4 := pstep_catFlip (w := w) (cat := cat) hB (hregLen ▸ hlen) (by omega) hi4
      rw [ha_eval] at hs4
      have hs5 := pstep_lt (w := w) (cat := cat1) hB (hregLen ▸ hlen) (by omega) hi5
      cases sgn
      · simp only [eval_const, eval_reg, h20, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl] at hs5
        exact hcont (((hs0.trans hs1).trans hs4).trans hs5) hold
      · simp only [eval_const, eval_reg, h20, ↓reduceIte, Nat.zero_lt_one] at hs5
        refine ⟨regs, cat1, ((hs0.trans hs1).trans hs4).trans hs5,
          hB, hlen, fun _ _ => rfl, hcat1_len, ?_, hcat1_other⟩
        simp only [↓reduceIte]
        rw [hcat1_cell]; conv_rhs => rw [rippleAddBit.eq_1]
        have hob : cellBits s k cat ℓ g slot ⟨p, hpk⟩ = false := hold
        simp [hpk, hob, hold]
    · simp only [hold] at hs1
      have hs2 := pstep_catFlip (w := w) (cat := cat) hB (hregLen ▸ hlen) (by omega) hi2
      rw [ha_eval] at hs2
      have hs3 := pstep_lt (w := w) (cat := cat1) hB (hregLen ▸ hlen) (by omega) hi3
      cases sgn
      · simp only [eval_const, eval_reg, h20, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl] at hs3
        refine ⟨regs, cat1, ((hs0.trans hs1).trans hs2).trans hs3,
          hB, hlen, fun _ _ => rfl, hcat1_len, ?_, hcat1_other⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hcat1_cell]; conv_rhs => rw [rippleSubBit.eq_1]
        have hob : cellBits s k cat ℓ g slot ⟨p, hpk⟩ = true := hold
        simp [hpk, hob, hold]
      · simp only [eval_const, eval_reg, h20, ↓reduceIte, Nat.zero_lt_one] at hs3
        exact hcont (((hs0.trans hs1).trans hs2).trans hs3) hold

/-- Specification of `readCellBlock base ret ℓE gE slotE`: reads `(ofBits (cellBits ...)).val`
into `r25`, leaving `r0..r24` and `cat` untouched. -/
private theorem reaches_readCellBlock {P : CatalyticCounterProgram} {w : List Bool}
    {B base ret d s k ℓ g slot : ℕ} {ℓE gE slotE : Expr}
    (hcode : P.CodeAt base (readCellBlock base ret ℓE gE slotE))
    (hbase : base + 7 ≤ P.code.length) (hregLen : P.registers = 30)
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
      have h2' : pfxSum (b + 1) = pfxSum b +
          if h : b < k then (if bits ⟨b, h⟩ then 2 ^ b else 0) else 0 := by
        simp only [pfxSum, Finset.sum_range_succ]
      rw [h2', pow_succ]
      split_ifs <;> omega
  have hpfx_k : pfxSum k = (ofBits bits).val := by
    have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
    have hlt : pfxSum k < 2 ^ k := hpfx_lt k le_rfl
    have hcast : ((pfxSum k : ℕ) : ZMod (2 ^ k)) = ofBits bits := by
      simp only [pfxSum, ofBits, Nat.cast_sum]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [i.isLt, ↓reduceDIte]
      cases bits i <;> simp
    rw [← hcast, ZMod.val_natCast_of_lt hlt]
  have hloop : ∀ (rem b : ℕ) (rg : List ℕ),
      b + rem = k → (∀ x ∈ rg, x ≤ B) → rg.length = 30 →
      (∀ i < 25, rg.getD i 0 = regs.getD i 0) →
      rg.getD 25 0 = pfxSum b → rg.getD 26 0 = 2 ^ b → rg.getD 27 0 = b →
      ∃ rg', P.Reaches w (P.Running B) ⟨base + 3, rg, cat⟩ ⟨ret, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
        (∀ i < 25, rg'.getD i 0 = regs.getD i 0) ∧
        rg'.getD 25 0 = pfxSum k := by
    intro rem
    induction rem with
    | zero =>
      intro b rg hb hBg hlg hlt25 h25 _ h27
      have hbk : b = k := by omega
      rw [hbk] at h25 h27
      have hs3 := pstep_lt (w := w) (cat := cat) hBg (hregLen ▸ hlg) (by omega) hi3
      have h11g : rg.getD 11 0 = k := by rw [hlt25 11 (by omega), h11]
      simp only [eval_reg, h27, h11g, Nat.lt_irrefl, ↓reduceIte] at hs3
      exact ⟨rg, hs3, hBg, hlg, hlt25, h25⟩
    | succ rem ih =>
      intro b rg hb hBg hlg hlt25 h25 h26 h27
      have hbk : b < k := by omega
      have h1g : rg.getD 1 0 = s := by rw [hlt25 1 (by omega), h1]
      have h11g : rg.getD 11 0 = k := by rw [hlt25 11 (by omega), h11]
      have h12g : rg.getD 12 0 = 2 ^ k := by rw [hlt25 12 (by omega), h12]
      have hCtxg : RegCtx rg := hCtxPres regs rg hlt25 hCtx
      obtain ⟨heL, heG, heS⟩ := hEval rg hCtxg
      have ha_eval : (bankAddrExpr ℓE gE slotE (reg 27)).eval rg = bankBitAddr s k ℓ g slot b := by
        simp only [bankAddrExpr, bankBitAddr, eval_add, eval_mul, eval_reg, eval_const,
          heL, heG, heS, h1g, h11g, h12g, h27]
      have haddr_lt : bankBitAddr s k ℓ g slot b < cat.length :=
        (bankBitAddr_lt hℓ hg hslot hbk).trans_le hclen
      have hs3 := pstep_lt (w := w) (cat := cat) hBg (hregLen ▸ hlg) (by omega) hi3
      simp only [eval_reg, h27, h11g, hbk, ↓reduceIte] at hs3
      have hs4 := pstep_catRead (w := w) (cat := cat) hBg (hregLen ▸ hlg) (by omega) hi4
      have hget : cat[bankBitAddr s k ℓ g slot b]? = some (bits ⟨b, hbk⟩) := by
        simp [bits, cellBits, List.getD_eq_getElem?_getD, haddr_lt]
      rw [ha_eval, hget] at hs4
      let vNext := pfxSum (b + 1)
      have hvNext : vNext = pfxSum b + if bits ⟨b, hbk⟩ then 2 ^ b else 0 := by
        simp [vNext, pfxSum, Finset.sum_range_succ, hbk]
      have hvNext_B : vNext ≤ B :=
        ((hpfx_lt (b + 1) (by omega)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))).trans
          h2kB
      let rg6 := if bits ⟨b, hbk⟩ then rg.set 25 vNext else rg
      have hto6 : P.Reaches w (P.Running B) ⟨base + 4, rg, cat⟩ ⟨base + 6, rg6, cat⟩ := by
        cases hbb : bits ⟨b, hbk⟩
        · simp only [hbb] at hs4; simp only [rg6, hbb, Bool.false_eq_true, ↓reduceIte]; exact hs4
        · simp only [hbb] at hs4
          have hs5 := pstep_assign (w := w) (cat := cat) hBg (hregLen ▸ hlg) (by omega) hi5
          simp only [eval_add, eval_reg, h25, h26] at hs5
          have hveq : pfxSum b + 2 ^ b = vNext := by simp [hvNext, hbb]
          rw [hveq] at hs5
          simpa only [rg6, hbb, ↓reduceIte] using hs4.trans hs5
      have hB6 : ∀ x ∈ rg6, x ≤ B := by
        dsimp only [rg6]; split_ifs
        · exact mem_set_le hBg hvNext_B
        · exact hBg
      have hlen6 : rg6.length = 30 := by dsimp only [rg6]; split_ifs <;> simp [hlg]
      have h6_lt25 : ∀ i < 25, rg6.getD i 0 = regs.getD i 0 := fun i hi => by
        dsimp only [rg6]; split_ifs
        · rw [List.getD_set_ne (by omega),
            hlt25 i hi]
        · exact hlt25 i hi
      have h6_25 : rg6.getD 25 0 = vNext := by
        cases hbb : bits ⟨b, hbk⟩
        · simp only [rg6, hbb, Bool.false_eq_true, ↓reduceIte, h25, hvNext, add_zero]
        · simp only [rg6, hbb, ↓reduceIte, List.getD_set_self (show 25 < rg.length by omega)]
      have h6_26 : rg6.getD 26 0 = 2 ^ b := by
        dsimp only [rg6]; split_ifs
        · rw [List.getD_set_ne (by decide),
            h26]
        · exact h26
      have h6_27 : rg6.getD 27 0 = b := by
        dsimp only [rg6]; split_ifs
        · rw [List.getD_set_ne (by decide),
            h27]
        · exact h27
      have hs6 := pstep_assign (w := w) (cat := cat) hB6 (hregLen ▸ hlen6) (by omega) hi6
      simp only [eval_mul, eval_const, eval_reg, h6_26, ← pow_succ'] at hs6
      let rg7 := rg6.set 26 (2 ^ (b + 1))
      have h2b1_B : 2 ^ (b + 1) ≤ B :=
        (Nat.pow_le_pow_right (by decide) (by omega)).trans h2kB
      have hB7 : ∀ x ∈ rg7, x ≤ B := mem_set_le hB6 h2b1_B
      have hlen7 : rg7.length = 30 := by simp [rg7, hlen6]
      have hs7 := pstep_assign (w := w) (cat := cat) hB7 (hregLen ▸ hlen7) (by omega) hi7
      have h7_27 : rg7.getD 27 0 = b := by
        simp [-List.getD_eq_getElem?_getD, rg7, List.getD_set_ne (show 26 ≠ 27 by decide),
          h6_27]
      simp only [eval_add, eval_reg, eval_const, h7_27] at hs7
      let rgN := rg7.set 27 (b + 1)
      obtain ⟨rg', htail, hB', hlen', hlt25', h25'⟩ :=
        ih (b + 1) rgN (by omega) (mem_set_le hB7 (by omega)) (by simp [rgN, hlen7])
          (fun i hi => by
            simp only [rgN, rg7, List.getD_set_ne (show 27 ≠ i by omega),
              List.getD_set_ne (show 26 ≠ i by omega), h6_lt25 i hi])
          (by
            rw [show rgN.getD 25 0 = rg7.getD 25 0 from List.getD_set_ne (show 27 ≠ 25 by decide),
              show rg7.getD 25 0 = rg6.getD 25 0 from List.getD_set_ne (show 26 ≠ 25 by decide),
              h6_25])
          (by
            simp only [rgN, rg7, List.getD_eq_getElem?_getD,
              List.getElem?_set_ne (show 27 ≠ 26 by decide), List.getElem?_set_self, hlen6,
              show 26 < 30 by decide, Option.getD_some])
          (by simp [rgN, List.getD_eq_getElem?_getD, hlen7])
      exact ⟨rg', (((hs3.trans hto6).trans hs6).trans hs7).trans htail, hB', hlen', hlt25', h25'⟩
  have hs0 := pstep_assign (w := w) (cat := cat) hB (hregLen ▸ hlen) (by omega) hi0
  let r1 := regs.set 25 0
  have hB1 : ∀ x ∈ r1, x ≤ B := mem_set_le hB (Nat.zero_le _)
  have hlen1 : r1.length = 30 := by simp [r1, hlen]
  have hs1 := pstep_assign (w := w) (cat := cat) hB1 (hregLen ▸ hlen1) (by omega) hi1
  let r2 := r1.set 26 1
  have h1B : 1 ≤ B := (Nat.one_le_two_pow).trans h2kB
  have hB2 : ∀ x ∈ r2, x ≤ B := mem_set_le hB1 h1B
  have hlen2 : r2.length = 30 := by simp [r2, hlen1]
  have hs2 := pstep_assign (w := w) (cat := cat) hB2 (hregLen ▸ hlen2) (by omega) hi2
  let r3 := r2.set 27 0
  obtain ⟨rg', hrun, hB', hlen', hlt25', h25'⟩ :=
    hloop k 0 r3 (Nat.zero_add k) (mem_set_le hB2 (Nat.zero_le _)) (by simp [r3, hlen2])
      (fun i hi => by
        simp [r3, r2, r1, List.getD_eq_getElem?_getD, List.getElem?_set_ne (show 27 ≠ i by omega),
          List.getElem?_set_ne (show 26 ≠ i by omega), List.getElem?_set_ne (show 25 ≠ i by omega)])
      (by simp [r3, r2, r1, List.getD_eq_getElem?_getD, hlen, pfxSum])
      (by simp [r3, r2, List.getD_eq_getElem?_getD, hlen1])
      (by simp [r3, List.getD_eq_getElem?_getD, hlen2])
  exact ⟨rg', ((hs0.trans hs1).trans hs2).trans hrun, hB', hlen', hlt25', h25'.trans hpfx_k⟩

/-- Specification of `addCellBlock base ret sL sG sSlot dL dG dSlot`: adds
`signedOne sgn * ofBits (cellBits s k cat sℓ sg ss)` to disjoint cell `(dℓ, dg, ds)` over
`ZMod (2 ^ k)`, leaving all other catalytic bits and `r0..r27` unchanged. -/
private theorem reaches_addCellBlock {P : CatalyticCounterProgram} {w : List Bool}
    {B base ret d s k sℓ sg ss dℓ dg ds : ℕ} {sL sG sSlot dL dG dSlot : Expr}
    (hcode : P.CodeAt base (addCellBlock base ret sL sG sSlot dL dG dSlot))
    (hbase : base + 11 ≤ P.code.length) (hregLen : P.registers = 30)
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
    codeAt_append_right' (by unfold addCellBlock at hcode; exact hcode) (by simp)
  let srcBits := cellBits s k cat sℓ sg ss
  have hsrc_ne_dst : ∀ b < k, ∀ b' < k,
      bankBitAddr s k sℓ sg ss b ≠ bankBitAddr s k dℓ dg ds b' := fun b hb b' hb' heq => by
    obtain ⟨h1', h2', h3', _⟩ := bankBitAddr_inj hsg hss hb hdg hds hb' heq
    exact hdisj (by simp [h1', h2', h3'])
  let LoopInv (rg : List ℕ) : Prop :=
    rg.getD 1 0 = s ∧ rg.getD 11 0 = k ∧ rg.getD 12 0 = 2 ^ k ∧
      rg.getD 20 0 = (if sgn then 1 else 0) ∧ RegCtx rg
  let CatInv (ct : List Bool) : Prop :=
    ct.length = cat.length ∧
      ∀ (b : ℕ) (hb : b < k), ct.getD (bankBitAddr s k sℓ sg ss b) false = srcBits ⟨b, hb⟩
  let Rel (b : ℕ) (ct ct' : List Bool) : Prop :=
    ct'.length = ct.length ∧
      (ofBits (cellBits s k ct' dℓ dg ds) =
        ofBits (cellBits s k ct dℓ dg ds) +
          ∑ j : Fin k, if b ≤ j.val ∧ srcBits j then
            signedOne sgn * (2 ^ j.val : ZMod (2 ^ k)) else 0) ∧
      (∀ idx, (∀ b' < k, idx ≠ bankBitAddr s k dℓ dg ds b') →
        ct'.getD idx false = ct.getD idx false)
  have hRel_sum : ∀ (b : ℕ) (hb : b < k),
      (if srcBits ⟨b, hb⟩ then signedOne sgn * (2 ^ b : ZMod (2 ^ k)) else 0) +
        (∑ j : Fin k, if b + 1 ≤ j.val ∧ srcBits j then
          signedOne sgn * (2 ^ j.val : ZMod (2 ^ k)) else 0) =
        ∑ j : Fin k, if b ≤ j.val ∧ srcBits j then
          signedOne sgn * (2 ^ j.val : ZMod (2 ^ k)) else 0 := by
    intro b hb
    let j0 : Fin k := ⟨b, hb⟩
    conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
    conv_lhs => arg 2; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
    have hj0 : ¬ (b + 1 ≤ j0.val ∧ srcBits j0) := by simp [j0]
    simp only [hj0, ↓reduceIte, zero_add, show b ≤ j0.val by simp [j0], true_and]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j.val ≠ b := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
    by_cases h1' : b + 1 ≤ j.val
    · have h2' : b ≤ j.val := by omega
      simp [h1', h2']
    · have h2' : ¬ b ≤ j.val := by omega
      simp [h1', h2']
  obtain ⟨regs', cat', hrun, hB', hlen', hreg', _, hcl', hof', hoth'⟩ :=
    preaches_forLoop_init (P := P) (w := w) (B := B) (lInit := base) (lHead := base + 1)
      (lBody := base + 2) (lInc := base + 4) (lExit := ret) (idxReg := 28) (bound := k)
      (boundE := reg 11) (by omega) (by omega) (by omega) hi0 hi1 hi4 (by omega) hkB
      LoopInv
      (fun rg rg' heq ⟨h1_, h11_, h12_, h20_, hC_⟩ =>
        ⟨by rw [heq 1 (by omega), h1_], by rw [heq 11 (by omega), h11_],
         by rw [heq 12 (by omega), h12_], by rw [heq 20 (by omega), h20_],
         hCtxPres rg rg' heq hC_⟩)
      (fun rg hLI => hLI.2.1)
      CatInv Rel
      (fun ct _ => ⟨rfl, by simp [show ∀ j : Fin k, ¬ (k ≤ j.val) by omega], fun _ _ => rfl⟩)
      (fun b hbk rg ct hBg hlg h28 ⟨h1_, h11_, h12_, h20_, hC_⟩ ⟨hcl_, hsrc_⟩ => by
        obtain ⟨hsL, hsG, hsS, hdL, hdG, hdS⟩ := hEval rg hC_
        have hs2 := pstep_catRead (w := w) (cat := ct) hBg hlg (by omega) hi2
        have hsa : (bankAddrExpr sL sG sSlot (reg 28)).eval rg = bankBitAddr s k sℓ sg ss b := by
          simp only [bankAddrExpr, bankBitAddr, eval_add, eval_mul, eval_reg, eval_const,
            hsL, hsG, hsS, h1_, h11_, h12_, h28]
        have hslt : bankBitAddr s k sℓ sg ss b < ct.length :=
          (bankBitAddr_lt hsℓ hsg hss hbk).trans_le (hcl_.symm ▸ hclen)
        have hget : ct[bankBitAddr s k sℓ sg ss b]? = some (srcBits ⟨b, hbk⟩) := by
          have := hsrc_ b hbk
          simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hslt,
            Option.getD_some] using congrArg some this
        rw [hsa, hget] at hs2
        cases hsb : srcBits ⟨b, hbk⟩
        · simp only [hsb] at hs2
          refine ⟨rg, ct, hs2, hBg, hlg, fun _ _ => rfl, ⟨hcl_, hsrc_⟩,
            fun ct' ⟨hcl', hof', hoth'⟩ => ⟨hcl', ?_, hoth'⟩⟩
          rw [hof', ← hRel_sum b hbk]
          simp [hsb]
        · simp only [hsb] at hs2
          have hs3 := pstep_assign (w := w) (cat := ct) hBg hlg (by omega) hi3
          simp only [eval_reg, h28] at hs3
          let rg3 := rg.set 29 b
          have h3_lt29 : ∀ i < 29, rg3.getD i 0 = rg.getD i 0 := fun i hi => by
            simp [rg3, List.getD_eq_getElem?_getD, List.getElem?_set_ne (show 29 ≠ i by omega)]
          obtain ⟨rg1, ct1, hripRun, hB1, hlen1, hreg1, hcl1, hcell1, hoth1⟩ :=
            reaches_symRippleBlock hrip (by omega) hregLen hdℓ hdg hds hkB sgn
              (fun _ _ _ _ _ => trivial) RegCtx
              (fun a b heq h => hCtxPres a b (fun i hi => heq i (by omega)) h)
              (fun a h => ⟨(hEval a h).2.2.2.1, (hEval a h).2.2.2.2.1, (hEval a h).2.2.2.2.2⟩)
              (k - b) b rg3 ct (by omega) (mem_set_le hBg (by omega))
              (by simp [rg3, hregLen ▸ hlg])
              (by rw [h3_lt29 1 (by omega), h1_]) (by rw [h3_lt29 11 (by omega), h11_])
              (by rw [h3_lt29 12 (by omega), h12_]) (by rw [h3_lt29 20 (by omega), h20_])
              (by simp [rg3, List.getD_eq_getElem?_getD, hregLen ▸ hlg])
              (hCtxPres rg rg3 (fun i hi => h3_lt29 i (by omega)) hC_) (hcl_.symm ▸ hclen)
          have hof1 : ofBits (cellBits s k ct1 dℓ dg ds) =
              ofBits (cellBits s k ct dℓ dg ds) + signedOne sgn * (2 ^ b : ZMod (2 ^ k)) := by
            rw [hcell1]
            cases sgn
            · simp [ofBits_rippleSubBit, sub_eq_add_neg]
            · simp [ofBits_rippleAddBit]
          refine ⟨rg1, ct1, (hs2.trans hs3).trans hripRun, hB1, hregLen.symm ▸ hlen1,
            fun i hi => by rw [hreg1 i (by omega), h3_lt29 i (by omega)],
            ⟨hcl1.trans hcl_, fun b' hb' => by
              rw [hoth1 _ (fun b'' hb'' => hsrc_ne_dst b' hb' b'' hb''), hsrc_ b' hb']⟩,
            fun ct' ⟨hcl', hof', hoth'⟩ =>
              ⟨hcl'.trans hcl1, ?_, fun idx hidx => (hoth' idx hidx).trans (hoth1 idx hidx)⟩⟩
          rw [hof', hof1, add_assoc, ← hRel_sum b hbk]
          simp [hsb])
      regs cat hB (hregLen ▸ hlen) ⟨h1, h11, h12, h20, hCtx⟩ ⟨rfl, fun _ _ => rfl⟩
  refine ⟨regs', cat', hrun, hB', hregLen ▸ hlen', hreg', hcl', ?_, hoth'⟩
  rw [hof']
  congr 1
  simp only [Nat.zero_le, true_and, ofBits, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hb : cellBits s k cat sℓ sg ss j = true <;> simp [srcBits, hb]

/-! ### Section 5: Header parsing, setup, and full validation correctness -/

/-- Unary counter loop: starting at `lRead` with `regs[dstReg] = 0`, reads consecutive `true` bits
at `off + regs[dstReg]` until either `false` (exits to `lNext` with `regs[dstReg] = u`) or `none`
(exits to `lRej`). -/
private theorem reaches_unaryRead {P : CatalyticCounterProgram} {w : List Bool}
    {B lRead lInc lNext lRej dstReg off : ℕ} {addrE : Expr}
    (hlRead : lRead ≤ P.code.length) (hlInc : lInc ≤ P.code.length)
    (hRead : P.instr lRead = .inRead addrE lInc lNext lRej)
    (hInc : P.instr lInc = .assign dstReg (add (reg dstReg) (const 1)) lRead)
    (hdst : dstReg < P.registers) (hLB : w.length ≤ B)
    (RegInv : List ℕ → Prop)
    (hRegInv : ∀ rg v, RegInv rg → RegInv (rg.set dstReg v))
    (hAddr : ∀ rg, RegInv rg → addrE.eval rg = off + rg.getD dstReg 0) :
    ∀ (rem j : ℕ) (rg : List ℕ) (cat : List Bool),
      off + j + rem = w.length →
      (∀ x ∈ rg, x ≤ B) → rg.length = P.registers → rg.getD dstReg 0 = j → RegInv rg →
      (∀ t < j, w[off + t]? = some true) →
      (∃ u, off + u < w.length ∧ (∀ t < u, w[off + t]? = some true) ∧
          w[off + u]? = some false ∧
          P.Reaches w (P.Running B) ⟨lRead, rg, cat⟩ ⟨lNext, rg.set dstReg u, cat⟩ ∧
          (∀ x ∈ rg.set dstReg u, x ≤ B)) ∨
      ((∀ t, off + t < w.length → w[off + t]? = some true) ∧
        P.Reaches w (P.Running B) ⟨lRead, rg, cat⟩ ⟨lRej, rg.set dstReg (w.length - off), cat⟩ ∧
        (∀ x ∈ rg.set dstReg (w.length - off), x ≤ B)) := by
  intro rem
  induction rem with
  | zero =>
    intro j rg cat hj hB hlen hjd hRI hprev
    have hge : w.length ≤ off + j := by omega
    have hs := pstep_inRead (w := w) (cat := cat) hB hlen hlRead hRead
    rw [hAddr rg hRI, hjd, List.getElem?_eq_none hge] at hs
    have hj_eq : j = w.length - off := by omega
    have hset : rg.set dstReg (w.length - off) = rg := by
      rw [← hj_eq, ← hjd]
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      by_cases hi : i = dstReg
      · subst hi; simp [List.getD_eq_getElem?_getD, h2]
      · rw [List.getElem_set_ne (Ne.symm hi)]
    refine Or.inr ⟨fun t ht => hprev t (by omega), by rw [hset]; exact hs, by rw [hset]; exact hB⟩
  | succ rem ih =>
    intro j rg cat hj hB hlen hjd hRI hprev
    have hlt : off + j < w.length := by omega
    have hs := pstep_inRead (w := w) (cat := cat) hB hlen hlRead hRead
    rw [hAddr rg hRI, hjd, List.getElem?_eq_getElem hlt] at hs
    cases hb : w[off + j] with
    | false =>
      have hset : rg.set dstReg j = rg := by
        rw [← hjd]
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        by_cases hi : i = dstReg
        · subst hi; simp [List.getD_eq_getElem?_getD, h2]
        · rw [List.getElem_set_ne (Ne.symm hi)]
      simp only [hb] at hs
      refine Or.inl ⟨j, hlt, hprev, by rw [List.getElem?_eq_getElem hlt, hb],
        by rw [hset]; exact hs, by rw [hset]; exact hB⟩
    | true =>
      simp only [hb] at hs
      have hsI := pstep_assign (w := w) (cat := cat) hB hlen hlInc hInc
      simp only [eval_add, eval_reg, eval_const, hjd] at hsI
      let rg1 := rg.set dstReg (j + 1)
      have hB1 : ∀ x ∈ rg1, x ≤ B := mem_set_le hB (by omega)
      have hlen1 : rg1.length = P.registers := by simp [rg1, hlen]
      have h1d : rg1.getD dstReg 0 = j + 1 := by simp [rg1, List.getD_eq_getElem?_getD, hlen, hdst]
      have hprev1 : ∀ t < j + 1, w[off + t]? = some true := fun t ht => by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with h | rfl
        · exact hprev t h
        · rw [List.getElem?_eq_getElem hlt, hb]
      rcases ih (j + 1) rg1 cat (by omega) hB1 hlen1 h1d (hRegInv rg (j + 1) hRI) hprev1 with
        ⟨u, hu, hpt, hpf, hrun, hBu⟩ | ⟨hall, hrun, hBu⟩
      · have hss : rg1.set dstReg u = rg.set dstReg u := List.set_set ..
        exact Or.inl ⟨u, hu, hpt, hpf, (hs.trans hsI).trans (hss ▸ hrun), hss ▸ hBu⟩
      · have hss : rg1.set dstReg (w.length - off) = rg.set dstReg (w.length - off) :=
          List.set_set ..
        exact Or.inr ⟨hall, (hs.trans hsI).trans (hss ▸ hrun), hss ▸ hBu⟩

/-- Compute `Nat.log2 L` in `r22` via the 3-instruction loop at `L_setup + 11` (`r10 = L ≥ 1`). -/
private theorem reaches_log2_loop (c : ℕ) {w : List Bool} {B L : ℕ}
    (hLpos : 1 ≤ L) (h2LB : 2 * L ≤ B) (regs : List ℕ) (cat : List Bool)
    (_hB : ∀ x ∈ regs, x ≤ B) (_hlen : regs.length = 30) (h10 : regs.getD 10 0 = L) :
    ∀ (rem lg : ℕ) (rg : List ℕ),
      lg + rem = Nat.log2 L → (∀ x ∈ rg, x ≤ B) → rg.length = 30 →
      (∀ i < 22, rg.getD i 0 = regs.getD i 0) →
      rg.getD 22 0 = lg → rg.getD 23 0 = 2 ^ (lg + 1) →
      ∃ rg', (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_setup + 11, rg, cat⟩ ⟨L_setup + 14, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
        (∀ i < 22, rg'.getD i 0 = regs.getD i 0) ∧
        rg'.getD 22 0 = Nat.log2 L := by
  have hi11 : (symCvpProgram c).instr (L_setup + 11) =
      .lt (reg 10) (reg 23) (L_setup + 14) (L_setup + 12) :=
    codeAt_sym_setup c 11 (by simp [setupBlock])
  have hi12 : (symCvpProgram c).instr (L_setup + 12) =
      .assign 22 (add (reg 22) (const 1)) (L_setup + 13) :=
    codeAt_sym_setup c 12 (by simp [setupBlock])
  have hi13 : (symCvpProgram c).instr (L_setup + 13) =
      .assign 23 (mul (const 2) (reg 23)) (L_setup + 11) :=
    codeAt_sym_setup c 13 (by simp [setupBlock])
  intro rem
  induction rem with
  | zero =>
    intro lg rg hlg hBg hlg_len hlt22 h22 h23
    obtain rfl : lg = Nat.log2 L := by omega
    have hs11 := pstep_lt (w := w) (cat := cat) hBg hlg_len
      (by rw [symCvpProgram_code_length]; decide) hi11
    have h10g : rg.getD 10 0 = L := by rw [hlt22 10 (by omega), h10]
    have hlt : L < 2 ^ (Nat.log2 L + 1) := Nat.lt_log2_self
    simp only [eval_reg, h10g, h23, hlt, ↓reduceIte] at hs11
    exact ⟨rg, hs11, hBg, hlg_len, hlt22, h22⟩
  | succ rem ih =>
    intro lg rg hlg hBg hlg_len hlt22 h22 h23
    have h10g : rg.getD 10 0 = L := by rw [hlt22 10 (by omega), h10]
    have hle : 2 ^ (lg + 1) ≤ L :=
      (Nat.pow_le_pow_right (by decide) (by omega : lg + 1 ≤ Nat.log2 L)).trans
        (Nat.log2_self_le (by omega))
    have hnlt : ¬ L < 2 ^ (lg + 1) := by omega
    have hs11 := pstep_lt (w := w) (cat := cat) hBg hlg_len
      (by rw [symCvpProgram_code_length]; decide) hi11
    simp only [eval_reg, h10g, h23, hnlt, ↓reduceIte] at hs11
    have hs12 := pstep_assign (w := w) (cat := cat) hBg hlg_len
      (by rw [symCvpProgram_code_length]; decide) hi12
    simp only [eval_add, eval_reg, eval_const, h22] at hs12
    let rg1 := rg.set 22 (lg + 1)
    have hlg1_B : lg + 1 ≤ B :=
      (Nat.lt_two_pow_self.le.trans hle).trans (by omega)
    have hB1 : ∀ x ∈ rg1, x ≤ B := mem_set_le hBg hlg1_B
    have hlen1 : rg1.length = 30 := by simp [rg1, hlg_len]
    have hs13 := pstep_assign (w := w) (cat := cat) hB1 hlen1
      (by rw [symCvpProgram_code_length]; decide) hi13
    have h1_23 : rg1.getD 23 0 = 2 ^ (lg + 1) := by
      simp [-List.getD_eq_getElem?_getD, rg1, List.getD_set_ne (show 22 ≠ 23 by decide),
        h23]
    simp only [eval_mul, eval_const, eval_reg, h1_23, ← pow_succ'] at hs13
    let rg2 := rg1.set 23 (2 ^ (lg + 2))
    have h2lg2_B : 2 ^ (lg + 2) ≤ B := by
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 hle).trans h2LB
    obtain ⟨rg', htail, hB', hlen', hlt22', h22'⟩ :=
      ih (lg + 1) rg2 (by omega) (mem_set_le hB1 h2lg2_B) (by simp [rg2, hlen1])
        (fun i hi => by
          simp [-List.getD_eq_getElem?_getD, rg2, rg1, List.getD_set_ne (show 23 ≠ i by omega),
            List.getD_set_ne (show 22 ≠ i by omega), hlt22 i hi])
        (by
          simp [rg2, rg1, List.getD_eq_getElem?_getD,
            hlg_len])
        (by simp [rg2, List.getD_eq_getElem?_getD, hlen1])
    exact ⟨rg', ((hs11.trans hs12).trans hs13).trans htail, hB', hlen', hlt22', h22'⟩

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
  have hlen_code : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  let hdr := d + s + m + n + out + 5
  have hs0 := pstep_lt (w := w) (cat := τ) hBout' hlenH'
    (by rw [hlen_code]; decide) (codeAt_sym_setup c 0 (by simp [setupBlock]))
  simp only [eval_reg, hH4', hH1'] at hs0
  by_cases hout_s : out < s
  · simp only [hout_s, ↓reduceIte] at hs0
    have hB4 : (w.length + 1) ^ 4 ≤ B :=
      Nat.pow_le_pow_right (by omega) (by omega)
    let offL := hdr + s * d
    let offC := offL + s * (n + 2)
    let offA := offC + s * m * s
    let offI := offA + s * (m + 1)
    let tot := offI + n
    have htot_B : tot ≤ B :=
      (encodedLength_le_pow4 hhdr_le).trans hB4
    have hLB : w.length ≤ B :=
      (Nat.le_succ _).trans ((Nat.le_self_pow (by omega) _).trans hB4)
    have h2LB : 2 * w.length ≤ B := by
      have h1 : 2 * (w.length + 1) ≤ (w.length + 1) * (w.length + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (w.length + 1) ^ 2 ≤ B :=
        (Nat.pow_le_pow_right (by omega) (by decide)).trans hB4
      rw [sq] at h2; omega
    obtain ⟨hs12, hB6, hlen6, hne6, h6_5, h6_6⟩ := symCvp_assign_pair c (cat := τ) (v₁ := hdr)
      (v₂ := offL) hBout' hlenH' (by decide) (by decide)
      (codeAt_sym_setup c 1 (by simp [setupBlock])) (codeAt_sym_setup c 2 (by simp [setupBlock]))
      (by simp only [eval_add, eval_reg, eval_const, hH0', hH1', hH2', hH3', hH4', hdr]) (by omega)
      (by simp only [eval_add, eval_mul, eval_reg, List.getD_set_ne (show 5 ≠ 0 by decide),
            List.getD_set_ne (show 5 ≠ 1 by decide),
            List.getD_set_self (show 5 < rH'.length by omega), hH0', hH1', offL])
      (by dsimp only [tot, offI, offA, offC] at htot_B; omega)
    let r6 := (rH'.set 5 hdr).set 6 offL
    obtain ⟨hs34, hB8, hlen8, hne8, h8_7, h8_8⟩ := symCvp_assign_pair c (cat := τ) (v₁ := offC)
      (v₂ := offA) hB6 hlen6 (by decide) (by decide)
      (codeAt_sym_setup c 3 (by simp [setupBlock])) (codeAt_sym_setup c 4 (by simp [setupBlock]))
      (by simp only [eval_add, eval_mul, eval_reg, eval_const, h6_6 (by decide),
            (hne6 1 (by decide) (by decide)).trans hH1',
            (hne6 3 (by decide) (by decide)).trans hH3', offC])
      (by dsimp only [tot, offI, offA] at htot_B; omega)
      (by simp only [eval_add, eval_mul, eval_reg, List.getD_set_ne (show 7 ≠ 1 by decide),
            List.getD_set_ne (show 7 ≠ 2 by decide),
            List.getD_set_self (show 7 < ((rH'.set 5 hdr).set 6 offL).length by omega),
            (hne6 1 (by decide) (by decide)).trans hH1',
            (hne6 2 (by decide) (by decide)).trans hH2', offA])
      (by dsimp only [tot, offI] at htot_B; omega)
    let r8 := (r6.set 7 offC).set 8 offA
    obtain ⟨hs56, hB10, hlen10, hne10, h10_9, h10_10'⟩ := symCvp_assign_pair c (cat := τ)
      (v₁ := offI) (v₂ := tot) hB8 hlen8 (by decide) (by decide)
      (codeAt_sym_setup c 5 (by simp [setupBlock])) (codeAt_sym_setup c 6 (by simp [setupBlock]))
      (by simp only [eval_add, eval_mul, eval_reg, eval_const, h8_8 (by decide),
            (hne8 1 (by decide) (by decide)).trans ((hne6 1 (by decide) (by decide)).trans hH1'),
            (hne8 2 (by decide) (by decide)).trans ((hne6 2 (by decide) (by decide)).trans hH2'),
            offI])
      (by dsimp only [tot] at htot_B; omega)
      (by simp only [eval_add, eval_reg, List.getD_set_ne (show 9 ≠ 3 by decide),
            List.getD_set_self
              (show 9 < ((((rH'.set 5 hdr).set 6 offL).set 7 offC).set 8 offA).length by
                rw [hlen8]; decide),
            (hne8 3 (by decide) (by decide)).trans ((hne6 3 (by decide) (by decide)).trans hH3'),
            tot]) htot_B
    let r10 := (r8.set 9 offI).set 10 tot
    have h10_10 := h10_10' (by decide)
    have hrun_off := ((hs0.trans hs12).trans hs34).trans hs56
    have hs7 := pstep_inRead (w := w) (cat := τ) hB10 hlen10 (by rw [hlen_code]; decide)
      (codeAt_sym_setup c 7 (by simp [setupBlock]))
    simp only [eval_sub, eval_reg, eval_const, h10_10] at hs7
    have htot_pos : 1 ≤ tot := by dsimp only [tot, offI, offA, offC, offL, hdr]; omega
    by_cases hlen_le : tot ≤ w.length
    · have hlt1 : tot - 1 < w.length := by omega
      rw [List.getElem?_eq_getElem hlt1] at hs7
      have hs7' : (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_setup + 7, r10, τ⟩ ⟨L_setup + 8, r10, τ⟩ := by
        cases hb : w[tot - 1]'hlt1 <;> (simp only [hb] at hs7; exact hs7)
      have hs8 := pstep_inRead (w := w) (cat := τ) hB10 hlen10 (by rw [hlen_code]; decide)
        (codeAt_sym_setup c 8 (by simp [setupBlock]))
      simp only [eval_reg, h10_10] at hs8
      by_cases hlen_eq : w.length = tot
      · rw [List.getElem?_eq_none (by omega)] at hs8
        have h10_lt5 : ∀ i < 5, r10.getD i 0 = rH'.getD i 0 := fun i hi =>
          (hne10 i (by omega) (by omega)).trans
            ((hne8 i (by omega) (by omega)).trans (hne6 i (by omega) (by omega)))
        have h10_0 : r10.getD 0 0 = d := (h10_lt5 0 (by decide)).trans hH0'
        obtain ⟨hs910, hBB, hlenB, hneB, hB22, hB23⟩ := symCvp_assign_pair c (cat := τ) (v₁ := 0)
          (v₂ := 2) hB10 hlen10 (by decide) (by decide)
          (codeAt_sym_setup c 9 (by simp [setupBlock]))
          (codeAt_sym_setup c 10 (by simp [setupBlock])) rfl (Nat.zero_le _) rfl (by omega)
        obtain ⟨rLg, hlgRun, hBLg, hlenLg, hLg_lt22, hLg22⟩ :=
          reaches_log2_loop c (L := w.length) (by omega) h2LB r10 τ hB10 hlen10
            (by rw [h10_10, hlen_eq]) (Nat.log2 w.length) 0 ((r10.set 22 0).set 23 2)
            (Nat.zero_add _) hBB hlenB (fun i hi => hneB i (by omega) (by omega))
            (hB22 (by decide) (by decide)) (hB23 (by decide))
        have hpre14 := (((hrun_off.trans hs7').trans hs8).trans hs910).trans hlgRun
        have hs14 := pstep_lt (w := w) (cat := τ) hBLg hlenLg (by rw [hlen_code]; decide)
          (codeAt_sym_setup c 14 (by simp [setupBlock]))
        have hLg0 : rLg.getD 0 0 = d := by rw [hLg_lt22 0 (by omega), h10_0]
        simp only [eval_mul, eval_const, eval_add, eval_reg, hLg22, hLg0] at hs14
        by_cases hdcap : d ≤ c * (Nat.log2 w.length + 1)
        · have hnlt : ¬ c * (Nat.log2 w.length + 1) < d := by omega
          simp only [hnlt, ↓reduceIte] at hs14
          refine Or.inl ⟨rLg, hpre14.trans hs14, hBLg, hlenLg,
            hout_s, hlen_eq, hhdr_eq, hdcap, hLg0,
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
        · have hlt : c * (Nat.log2 w.length + 1) < d := by omega
          simp only [hlt, ↓reduceIte] at hs14
          obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBLg hlenLg
          refine Or.inr ⟨?_, cEnd, (hpre14.trans hs14).trans hEnd, hrest⟩
          rintro ⟨d', s', m', n', out', hv⟩
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq_hdr d' s' m' n' out' hv
          exact hdcap hv.depth_cap
      · have hlt2 : tot < w.length := by omega
        rw [List.getElem?_eq_getElem hlt2] at hs8
        have hs8' : (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨L_setup + 8, r10, τ⟩ ⟨L_rej, r10, τ⟩ := by
          cases hb : w[tot]'hlt2 <;> (simp only [hb] at hs8; exact hs8)
        obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hB10 hlen10
        refine Or.inr ⟨?_, cEnd, ((hrun_off.trans hs7').trans hs8').trans hEnd, hrest⟩
        rintro ⟨d', s', m', n', out', hv⟩
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq_hdr d' s' m' n' out' hv
        exact hlen_eq hv.len_eq
    · rw [List.getElem?_eq_none (by omega)] at hs7
      obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hB10 hlen10
      refine Or.inr ⟨?_, cEnd, (hrun_off.trans hs7).trans hEnd, hrest⟩
      rintro ⟨d', s', m', n', out', hv⟩
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq_hdr d' s' m' n' out' hv
      exact hlen_le hv.len_eq.symm.le
  · simp only [hout_s, ↓reduceIte] at hs0
    obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBout' hlenH'
    refine Or.inr ⟨?_, cEnd, hs0.trans hEnd, hrest⟩
    rintro ⟨d', s', m', n', out', hv⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq_hdr d' s' m' n' out' hv
    exact hout_s hv.out_lt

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
  have hlen_code : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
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
  have hcount_seg : ∀ (off u : ℕ), off + u < w.length →
      (∀ t < u, w[off + t]? = some true) → w[off + u]? = some false →
      (w.take (off + u + 1)).count false = (w.take off).count false + 1 := by
    intro off u hu hpt hpf
    have h1 : w.take (off + (u + 1)) = w.take off ++ (w.drop off).take (u + 1) :=
      List.take_add
    have hseg : (w.drop off).take (u + 1) = List.replicate u true ++ [false] := by
      refine List.ext_getElem (by simp; omega) fun i h1' h2' => ?_
      simp only [List.length_take, List.length_drop] at h1'
      rw [List.getElem_take, List.getElem_drop]
      by_cases hiu : i < u
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        have := hpt i hiu; rw [List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      · obtain rfl : i = u := by simp at h2'; omega
        rw [List.getElem_append_right (by simp)]
        have := hpf; rw [List.getElem?_eq_getElem (by omega)] at this
        simpa using Option.some.inj this
    rw [show off + u + 1 = off + (u + 1) by omega, h1, List.count_append, hseg]
    simp [List.count_append, List.count_replicate]
  have htake_seg : ∀ (off u : ℕ), off + u < w.length →
      (∀ t < u, w[off + t]? = some true) → w[off + u]? = some false →
      (w.drop off).take (u + 1) = List.replicate u true ++ [false] := by
    intro off u hu hpt hpf
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.length_take, List.length_drop] at h1
    rw [List.getElem_take, List.getElem_drop]
    by_cases hiu : i < u
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have := hpt i hiu
      rw [List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    · obtain rfl : i = u := by simp at h2; omega
      rw [List.getElem_append_right (by simp)]
      have := hpf
      rw [List.getElem?_eq_getElem (by omega)] at this
      simpa using Option.some.inj this
  -- Parse d (r0)
  rcases reaches_unaryRead (P := symCvpProgram c) (w := w) (B := B) (lRead := 0) (lInc := 1)
      (lNext := 2) (lRej := L_rej) (dstReg := 0) (off := 0)
      (by rw [hlen_code]; decide) (by rw [hlen_code]; decide)
      (codeAt_sym_hdr c 0 (by decide)) (codeAt_sym_hdr c 1 (by decide))
      (by simp [symCvpProgram]) hLB (fun _ => True) (fun _ _ _ => trivial) (fun _ _ => by simp)
      w.length 0 r0 τ (by omega) hB0 hlen0 (by simp [r0]) trivial (fun _ h => absurd h (by omega))
    with ⟨d, hdlt, hdT, hdF, hrun_d, hBd⟩ | ⟨hall, hrun_d, hBd⟩
  · -- Parse s (r1)
    let r_d := r0.set 0 d
    have hlen_d : r_d.length = 30 := by simp [r_d, hlen0]
    have hrd0 : r_d.getD 0 0 = d := by simp [r_d, List.getD_eq_getElem?_getD, hlen0]
    rcases reaches_unaryRead (P := symCvpProgram c) (w := w) (B := B) (lRead := 2) (lInc := 3)
        (lNext := 4) (lRej := L_rej) (dstReg := 1) (off := d + 1)
        (by rw [hlen_code]; decide) (by rw [hlen_code]; decide)
        (codeAt_sym_hdr c 2 (by decide)) (codeAt_sym_hdr c 3 (by decide))
        (by simp [symCvpProgram]) hLB (fun rg => rg.getD 0 0 = d)
        (fun rg _ h => by
          simp [-List.getD_eq_getElem?_getD, List.getD_set_ne (show 1 ≠ 0 by decide),
          h])
        (fun rg h => by simp only [eval_add, eval_reg, eval_const, h])
        (w.length - (d + 1)) 0 r_d τ (by omega) hBd hlen_d (by simp [r_d, r0]) hrd0
        (fun _ h => absurd h (by omega))
      with ⟨s, hslt, hsT, hsF, hrun_s, hBs⟩ | ⟨hall, hrun_s, hBs⟩
    · -- Parse m (r2)
      let r_ds := r_d.set 1 s
      have hlen_ds : r_ds.length = 30 := by simp [r_ds, hlen_d]
      have hrds0 : r_ds.getD 0 0 = d := by
        simp [-List.getD_eq_getElem?_getD, r_ds, List.getD_set_ne (show 1 ≠ 0 by decide),
          hrd0]
      have hrds1 : r_ds.getD 1 0 = s := by simp [r_ds, List.getD_eq_getElem?_getD, hlen_d]
      rcases reaches_unaryRead (P := symCvpProgram c) (w := w) (B := B) (lRead := 4) (lInc := 5)
          (lNext := 6) (lRej := L_rej) (dstReg := 2) (off := d + s + 2)
          (by rw [hlen_code]; decide) (by rw [hlen_code]; decide)
          (codeAt_sym_hdr c 4 (by decide)) (codeAt_sym_hdr c 5 (by decide))
          (by simp [symCvpProgram]) hLB (fun rg => rg.getD 0 0 = d ∧ rg.getD 1 0 = s)
          (fun rg _ ⟨h0, h1⟩ => ⟨by
              simp [-List.getD_eq_getElem?_getD, List.getD_set_ne (show 2 ≠ 0 by decide),
                h0], by
              simp [-List.getD_eq_getElem?_getD, List.getD_set_ne (show 2 ≠ 1 by decide),
                h1]⟩)
          (fun rg ⟨h0, h1⟩ => by simp only [eval_add, eval_reg, eval_const, h0, h1])
          (w.length - (d + s + 2)) 0 r_ds τ (by omega) hBs hlen_ds (by simp [r_ds, r_d, r0])
          ⟨hrds0, hrds1⟩ (fun _ h => absurd h (by omega))
        with ⟨m, hmlt, hmT, hmF, hrun_m, hBm⟩ | ⟨hall, hrun_m, hBm⟩
      · -- Parse n (r3)
        let r_dsm := r_ds.set 2 m
        have hlen_dsm : r_dsm.length = 30 := by simp [r_dsm, hlen_ds]
        have hrdsm0 : r_dsm.getD 0 0 = d := by
          simp [-List.getD_eq_getElem?_getD, r_dsm, List.getD_set_ne (show 2 ≠ 0 by decide),
            hrds0]
        have hrdsm1 : r_dsm.getD 1 0 = s := by
          simp [-List.getD_eq_getElem?_getD, r_dsm, List.getD_set_ne (show 2 ≠ 1 by decide),
            hrds1]
        have hrdsm2 : r_dsm.getD 2 0 = m := by simp [r_dsm, List.getD_eq_getElem?_getD, hlen_ds]
        rcases reaches_unaryRead (P := symCvpProgram c) (w := w) (B := B) (lRead := 6) (lInc := 7)
            (lNext := 8) (lRej := L_rej) (dstReg := 3) (off := d + s + m + 3)
            (by rw [hlen_code]; decide) (by rw [hlen_code]; decide)
            (codeAt_sym_hdr c 6 (by decide)) (codeAt_sym_hdr c 7 (by decide))
            (by simp [symCvpProgram]) hLB
            (fun rg => rg.getD 0 0 = d ∧ rg.getD 1 0 = s ∧ rg.getD 2 0 = m)
            (fun rg _ ⟨h0, h1, h2⟩ => ⟨by
                simp [-List.getD_eq_getElem?_getD, List.getD_set_ne (show 3 ≠ 0 by decide),
                  h0], by
                simp [-List.getD_eq_getElem?_getD, List.getD_set_ne (show 3 ≠ 1 by decide),
                  h1], by
                simp [-List.getD_eq_getElem?_getD, List.getD_set_ne (show 3 ≠ 2 by decide),
                  h2]⟩)
            (fun rg ⟨h0, h1, h2⟩ => by simp only [eval_add, eval_reg, eval_const, h0, h1, h2])
            (w.length - (d + s + m + 3)) 0 r_dsm τ (by omega) hBm hlen_dsm
            (by simp [r_dsm, r_ds, r_d, r0]) ⟨hrdsm0, hrdsm1, hrdsm2⟩
            (fun _ h => absurd h (by omega))
          with ⟨n, hnlt, hnT, hnF, hrun_n, hBn⟩ | ⟨hall, hrun_n, hBn⟩
        · -- Parse out (r4)
          let r_dsmn := r_dsm.set 3 n
          have hlen_dsmn : r_dsmn.length = 30 := by simp [r_dsmn, hlen_dsm]
          have h40 : r_dsmn.getD 0 0 = d := by
            simp [-List.getD_eq_getElem?_getD, r_dsmn, List.getD_set_ne (show 3 ≠ 0 by decide),
              hrdsm0]
          have h41 : r_dsmn.getD 1 0 = s := by
            simp [-List.getD_eq_getElem?_getD, r_dsmn, List.getD_set_ne (show 3 ≠ 1 by decide),
              hrdsm1]
          have h42 : r_dsmn.getD 2 0 = m := by
            simp [-List.getD_eq_getElem?_getD, r_dsmn, List.getD_set_ne (show 3 ≠ 2 by decide),
              hrdsm2]
          have h43 : r_dsmn.getD 3 0 = n := by simp [r_dsmn, List.getD_eq_getElem?_getD, hlen_dsm]
          rcases reaches_unaryRead (P := symCvpProgram c) (w := w) (B := B) (lRead := 8) (lInc := 9)
              (lNext := L_setup) (lRej := L_rej) (dstReg := 4) (off := d + s + m + n + 4)
              (by rw [hlen_code]; decide) (by rw [hlen_code]; decide)
              (codeAt_sym_hdr c 8 (by decide)) (codeAt_sym_hdr c 9 (by decide))
              (by simp [symCvpProgram]) hLB
              (fun rg => rg.getD 0 0 = d ∧ rg.getD 1 0 = s ∧ rg.getD 2 0 = m ∧ rg.getD 3 0 = n)
              (fun rg _ ⟨h0, h1, h2, h3⟩ => ⟨by
                  simp [-List.getD_eq_getElem?_getD, List.getD_set_ne (show 4 ≠ 0 by decide),
                    h0], by
                  simp [-List.getD_eq_getElem?_getD, List.getD_set_ne (show 4 ≠ 1 by decide),
                    h1], by
                  simp [-List.getD_eq_getElem?_getD, List.getD_set_ne (show 4 ≠ 2 by decide),
                    h2], by
                  simp [-List.getD_eq_getElem?_getD, List.getD_set_ne (show 4 ≠ 3 by decide),
                    h3]⟩)
              (fun rg ⟨h0, h1, h2, h3⟩ => by
                simp only [eval_add, eval_reg, eval_const, h0, h1, h2, h3])
              (w.length - (d + s + m + n + 4)) 0 r_dsmn τ (by omega) hBn hlen_dsmn
              (by simp [r_dsmn, r_dsm, r_ds, r_d, r0]) ⟨h40, h41, h42, h43⟩
              (fun _ h => absurd h (by omega))
            with ⟨out, houtlt, houtT, houtF, hrun_out, hBout⟩ | ⟨hall, hrun_out, hBout⟩
          · -- All 5 header integers parsed! Reconstruct header prefix equality.
            let hdr := d + s + m + n + out + 5
            have hhdr_le : hdr ≤ w.length := by omega
            have hhdr_eq : w.take hdr = SymCircuitValueInstance.headerBits d s m n out := by
              have t0 := htake_seg 0 d hdlt hdT hdF
              have t1 := htake_seg (d + 1) s hslt hsT hsF
              have t2 := htake_seg (d + s + 2) m hmlt hmT hmF
              have t3 := htake_seg (d + s + m + 3) n hnlt hnT hnF
              have t4 := htake_seg (d + s + m + n + 4) out houtlt houtT houtF
              have hcat : ∀ (a b : ℕ), w.take (a + b) = w.take a ++ (w.drop a).take b :=
                fun a b => by
                rw [List.take_add]
              simp only [List.drop_zero] at t0
              have heq1 : hdr = ((((d + 1) + (s + 1)) + (m + 1)) + (n + 1)) + (out + 1) := by omega
              rw [heq1, hcat, hcat, hcat, hcat]
              have s1 : d + 1 + (s + 1) = d + s + 2 := by omega
              have s2 : d + s + 2 + (m + 1) = d + s + m + 3 := by omega
              have s3 : d + s + m + 3 + (n + 1) = d + s + m + n + 4 := by omega
              rw [s1, s2, s3, t0, t1, t2, t3, t4]
              simp [SymCircuitValueInstance.headerBits, List.append_assoc]
            have huniq_hdr : ∀ d' s' m' n' out', ValidWord c w d' s' m' n' out' →
                d' = d ∧ s' = s ∧ m' = m ∧ n' = n ∧ out' = out := by
              intro d' s' m' n' out' hv
              have h1 : w = SymCircuitValueInstance.headerBits d s m n out ++ w.drop hdr := by
                rw [← hhdr_eq, List.take_append_drop]
              have h2 : w = SymCircuitValueInstance.headerBits d' s' m' n' out' ++
                  w.drop (d' + s' + m' + n' + out' + 5) := by
                rw [← hv.hdr_eq, List.take_append_drop]
              obtain ⟨a, b, c', d_, e, _⟩ :=
                SymCircuitValueInstance.headerBits_prefix_inj (h2.symm.trans h1)
              exact ⟨a, b, c', d_, e⟩
            let rH := r_dsmn.set 4 out
            have hrun_hdr := (((hrun_d.trans hrun_s).trans hrun_m).trans hrun_n).trans hrun_out
            have hlenH : rH.length = 30 := by simp [rH, hlen_dsmn]
            have hH0 : rH.getD 0 0 = d := by
              simp [-List.getD_eq_getElem?_getD, rH, List.getD_set_ne (show 4 ≠ 0 by decide),
                h40]
            have hH1 : rH.getD 1 0 = s := by
              simp [-List.getD_eq_getElem?_getD, rH, List.getD_set_ne (show 4 ≠ 1 by decide),
                h41]
            have hH2 : rH.getD 2 0 = m := by
              simp [-List.getD_eq_getElem?_getD, rH, List.getD_set_ne (show 4 ≠ 2 by decide),
                h42]
            have hH3 : rH.getD 3 0 = n := by
              simp [-List.getD_eq_getElem?_getD, rH, List.getD_set_ne (show 4 ≠ 3 by decide),
                h43]
            have hH4 : rH.getD 4 0 = out := by simp [rH, List.getD_eq_getElem?_getD, hlen_dsmn]
            obtain ⟨rH', hrH'⟩ : ∃ x : List ℕ, x = r_dsmn.set 4 out := ⟨_, rfl⟩
            have hrun_hdr' : (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
                ⟨0, r0, τ⟩ ⟨L_setup, rH', τ⟩ := hrH'.symm ▸ hrun_hdr
            have hBout' : ∀ x ∈ rH', x ≤ B := hrH'.symm ▸ hBout
            have hlenH' : rH'.length = 30 := hrH'.symm ▸ hlenH
            have hH0' : rH'.getD 0 0 = d := hrH'.symm ▸ hH0
            have hH1' : rH'.getD 1 0 = s := hrH'.symm ▸ hH1
            have hH2' : rH'.getD 2 0 = m := hrH'.symm ▸ hH2
            have hH3' : rH'.getD 3 0 = n := hrH'.symm ▸ hH3
            have hH4' : rH'.getD 4 0 = out := hrH'.symm ▸ hH4
            -- Delegate setup checks (out < s, exact length, depth cap) to `reaches_setup_after_hdr`
            rcases reaches_setup_after_hdr c hhdr_le hhdr_eq huniq_hdr rH' hBout' hlenH'
                hH0' hH1' hH2' hH3' hH4' with
              ⟨rLg, hsetup, hrest⟩ | ⟨hnv, cEnd, hsetup, hrest⟩
            · exact Or.inl ⟨rLg, d, s, m, n, out, hrun_hdr'.trans hsetup, hrest⟩
            · exact Or.inr ⟨hnv, cEnd, hrun_hdr'.trans hsetup, hrest⟩
          · obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBout
              (by simp [hlen_dsmn])
            have hc4 : (w.take (d + s + m + n + 4)).count false = 4 := by
              rw [show d + s + m + n + 4 = (d + s + m + 3) + n + 1 by omega,
                hcount_seg _ n hnlt hnT hnF,
                show d + s + m + 3 = (d + s + 2) + m + 1 by omega,
                hcount_seg _ m hmlt hmT hmF,
                show d + s + 2 = (d + 1) + s + 1 by omega,
                hcount_seg _ s hslt hsT hsF,
                show d + 1 = 0 + d + 1 by omega, hcount_seg 0 d hdlt hdT hdF]; simp
            exact Or.inr ⟨fun ⟨d', s', m', n', out', hv⟩ =>
                hfail_hdr (by omega) hall d' s' m' n' out' hv,
              cEnd, ((((hrun_d.trans hrun_s).trans hrun_m).trans hrun_n).trans hrun_out).trans hEnd,
              hrest⟩
        · obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBn (by simp [hlen_dsm])
          have hc3 : (w.take (d + s + m + 3)).count false = 3 := by
            rw [show d + s + m + 3 = (d + s + 2) + m + 1 by omega,
              hcount_seg _ m hmlt hmT hmF,
              show d + s + 2 = (d + 1) + s + 1 by omega,
              hcount_seg _ s hslt hsT hsF,
              show d + 1 = 0 + d + 1 by omega, hcount_seg 0 d hdlt hdT hdF]; simp
          exact Or.inr ⟨fun ⟨d', s', m', n', out', hv⟩ =>
              hfail_hdr (by omega) hall d' s' m' n' out' hv,
            cEnd, (((hrun_d.trans hrun_s).trans hrun_m).trans hrun_n).trans hEnd, hrest⟩
      · obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBm (by simp [hlen_ds])
        have hc2 : (w.take (d + s + 2)).count false = 2 := by
          rw [show d + s + 2 = (d + 1) + s + 1 by omega, hcount_seg _ s hslt hsT hsF,
            show d + 1 = 0 + d + 1 by omega, hcount_seg 0 d hdlt hdT hdF]; simp
        exact Or.inr ⟨fun ⟨d', s', m', n', out', hv⟩ =>
            hfail_hdr (by omega) hall d' s' m' n' out' hv,
          cEnd, ((hrun_d.trans hrun_s).trans hrun_m).trans hEnd, hrest⟩
    · obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBs (by simp [hlen_d])
      have hc1 : (w.take (d + 1)).count false = 1 := by
        rw [show d + 1 = 0 + d + 1 by omega, hcount_seg 0 d hdlt hdT hdF]; simp
      exact Or.inr ⟨fun ⟨d', s', m', n', out', hv⟩ =>
          hfail_hdr (by omega) hall d' s' m' n' out' hv,
        cEnd, (hrun_d.trans hrun_s).trans hEnd, hrest⟩
  · obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBd (by simp [hlen0])
    exact Or.inr ⟨fun ⟨d', s', m', n', out', hv⟩ =>
        hfail_hdr (by simp) hall d' s' m' n' out' hv,
      cEnd, hrun_d.trans hEnd, hrest⟩

/-- Counting loop with early rejection to `lRej`: if each iteration `k < bound` either advances to
`lInc` witnessing `StepProp k` or exits to `lRej` refuting `StepProp k` (without touching `cat`),
then the loop from `lInit` either exits to `lExit` proving `∀ k < bound, StepProp k` or rejects to
`lRej` refuting `∀ k < bound, StepProp k`. -/
private theorem preaches_forLoop_or_rej {P : CatalyticCounterProgram} {w : List Bool}
    {B lInit lHead lBody lInc lExit lRej idxReg bound : ℕ} {boundE : Expr}
    (hlInit : lInit ≤ P.code.length) (hlHead : lHead ≤ P.code.length)
    (hlInc : lInc ≤ P.code.length)
    (hInit : P.instr lInit = .assign idxReg (const 0) lHead)
    (hHead : P.instr lHead = .lt (reg idxReg) boundE lBody lExit)
    (hInc : P.instr lInc = .assign idxReg (add (reg idxReg) (const 1)) lHead)
    (hidx : idxReg < P.registers) (hboundB : bound ≤ B)
    (RegInv : List ℕ → Prop)
    (hRegInv : ∀ rg rg', (∀ i < idxReg, rg'.getD i 0 = rg.getD i 0) → RegInv rg → RegInv rg')
    (hBoundEval : ∀ rg, RegInv rg → boundE.eval rg = bound)
    (StepProp : ℕ → Prop)
    (hbody : ∀ k < bound, ∀ rg cat,
      (∀ x ∈ rg, x ≤ B) → rg.length = P.registers → rg.getD idxReg 0 = k → RegInv rg →
      (StepProp k ∧ ∃ rg1,
          P.Reaches w (P.Running B) ⟨lBody, rg, cat⟩ ⟨lInc, rg1, cat⟩ ∧
          (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = P.registers ∧
          (∀ i ≤ idxReg, rg1.getD i 0 = rg.getD i 0)) ∨
      (¬ StepProp k ∧ ∃ rg1,
          P.Reaches w (P.Running B) ⟨lBody, rg, cat⟩ ⟨lRej, rg1, cat⟩ ∧
          (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = P.registers))
    (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = P.registers) (hRI : RegInv rg) :
    ((∀ k < bound, StepProp k) ∧ ∃ rg',
        P.Reaches w (P.Running B) ⟨lInit, rg, cat⟩ ⟨lExit, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = P.registers ∧
        (∀ i < idxReg, rg'.getD i 0 = rg.getD i 0)) ∨
    ((¬ ∀ k < bound, StepProp k) ∧ ∃ rg',
        P.Reaches w (P.Running B) ⟨lInit, rg, cat⟩ ⟨lRej, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = P.registers) := by
  have hloop : ∀ (rem k : ℕ) (rg0 : List ℕ),
      k + rem = bound → (∀ x ∈ rg0, x ≤ B) → rg0.length = P.registers →
      rg0.getD idxReg 0 = k → RegInv rg0 →
      ((∀ j, k ≤ j → j < bound → StepProp j) ∧ ∃ rg',
          P.Reaches w (P.Running B) ⟨lHead, rg0, cat⟩ ⟨lExit, rg', cat⟩ ∧
          (∀ x ∈ rg', x ≤ B) ∧ rg'.length = P.registers ∧
          (∀ i < idxReg, rg'.getD i 0 = rg0.getD i 0)) ∨
      ((¬ ∀ j, k ≤ j → j < bound → StepProp j) ∧ ∃ rg',
          P.Reaches w (P.Running B) ⟨lHead, rg0, cat⟩ ⟨lRej, rg', cat⟩ ∧
          (∀ x ∈ rg', x ≤ B) ∧ rg'.length = P.registers) := by
    intro rem
    induction rem with
    | zero =>
      intro k rg0 hk hB0 hlen0 hix0 hRI0
      obtain rfl : k = bound := by omega
      have hs := pstep_lt (w := w) (cat := cat) hB0 hlen0 hlHead hHead
      simp only [eval_reg, hix0, hBoundEval rg0 hRI0, Nat.lt_irrefl, ↓reduceIte] at hs
      exact Or.inl ⟨fun j h1 h2 => absurd h1 (not_le_of_gt h2), rg0, hs, hB0, hlen0, fun _ _ => rfl⟩
    | succ rem ih =>
      intro k rg0 hk hB0 hlen0 hix0 hRI0
      have hlt : k < bound := by omega
      have hsH := pstep_lt (w := w) (cat := cat) hB0 hlen0 hlHead hHead
      simp only [eval_reg, hix0, hBoundEval rg0 hRI0, hlt, ↓reduceIte] at hsH
      rcases hbody k hlt rg0 cat hB0 hlen0 hix0 hRI0 with
        ⟨hPk, rg1, hrunB, hB1, hlen1, hreg1⟩ | ⟨hnPk, rg1, hrunB, hB1, hlen1⟩
      · obtain ⟨hsI, hB2, hlen2, hne2, hself2⟩ := pstep_assign_bound (cat := cat) (v := k + 1) hB1
          hlen1 hlInc hInc
          (by simp only [eval_add, eval_reg, eval_const, hreg1 idxReg le_rfl, hix0]) (by omega)
        have hrg2_lt : ∀ i < idxReg, (rg1.set idxReg (k + 1)).getD i 0 = rg0.getD i 0 :=
          fun i hi => (hne2 i (by omega)).trans (hreg1 i (by omega))
        rcases ih (k + 1) (rg1.set idxReg (k + 1)) (by omega) hB2 hlen2
            (hself2 hidx) (hRegInv rg0 _ hrg2_lt hRI0) with
          ⟨hAll, rg', htail, hB', hlen', hreg'⟩ | ⟨hnAll, rg', htail, hB', hlen'⟩
        · refine Or.inl ⟨fun j hkj hj => ?_, rg', ((hsH.trans hrunB).trans hsI).trans htail,
            hB', hlen', fun i hi => by rw [hreg' i hi, hrg2_lt i hi]⟩
          rcases eq_or_lt_of_le hkj with rfl | hgt
          · exact hPk
          · exact hAll j (by omega) hj
        · exact Or.inr ⟨fun h => hnAll fun j h1 h2 => h j (by omega) h2, rg',
            ((hsH.trans hrunB).trans hsI).trans htail, hB', hlen'⟩
      · exact Or.inr ⟨fun h => hnPk (h k le_rfl hlt), rg1, hsH.trans hrunB, hB1, hlen1⟩
  have hs0 := pstep_assign (w := w) (cat := cat) hB hlen hlInit hInit
  let rg0 := rg.set idxReg 0
  have hrg0_lt : ∀ i < idxReg, rg0.getD i 0 = rg.getD i 0 := fun i hi => by
    simp [rg0, List.getD_eq_getElem?_getD, List.getElem?_set_ne (show idxReg ≠ i by omega)]
  have hrg0_ix : rg0.getD idxReg 0 = 0 := by simp [rg0, List.getD_eq_getElem?_getD, hlen, hidx]
  rcases hloop bound 0 rg0 (Nat.zero_add bound) (mem_set_le hB (Nat.zero_le _))
      (by simp [rg0, hlen]) hrg0_ix (hRegInv rg rg0 hrg0_lt hRI) with
    ⟨hAll, rg', hrun, hB', hlen', hreg'⟩ | ⟨hnAll, rg', hrun, hB', hlen'⟩
  · exact Or.inl ⟨fun k hk => hAll k (Nat.zero_le _) hk, rg', hs0.trans hrun, hB', hlen',
      fun i hi => by rw [hreg' i hi, hrg0_lt i hi]⟩
  · exact Or.inr ⟨fun h => hnAll fun j _ hj => h j hj, rg', hs0.trans hrun, hB', hlen'⟩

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

private theorem SetupRegs.of_le22 {d s m n out : ℕ} {rg rg' : List ℕ}
    (heq : ∀ i ≤ 22, rg'.getD i 0 = rg.getD i 0) (h : SetupRegs d s m n out rg) :
    SetupRegs d s m n out rg' :=
  h.of_eq (k := 23) (by omega) fun i hi => heq i (by omega)

private theorem symCvp_branch_isLeaf (c : ℕ) {w : List Bool}
    {B d s m n out g lLt lRd lLeaf lInt lOob : ℕ}
    (hlenW : w.length = SymCircuitValueInstance.encodedLength d s m n out) (hg : g < s)
    (hlLt : lLt ≤ L_codeLen) (hlRd : lRd ≤ L_codeLen)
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
  have hcodeLen := symCvpProgram_code_length c
  have hs0 := pstep_lt (w := w) (cat := ct) hB hlen (hcodeLen.symm ▸ hlLt) hiLt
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
    have hs1 := pstep_inRead (w := w) (cat := ct) hB hlen (hcodeLen.symm ▸ hlRd) hiRd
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
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  let offD := d + s + m + n + out + 5
  have hinner : ∀ g < s, ∀ (rgG : List ℕ) (ct : List Bool),
      (∀ x ∈ rgG, x ≤ B) → rgG.length = 30 → rgG.getD 22 0 = g → SetupRegs d s m n out rgG →
      ((∀ j, j + 1 < d → w.getD (offD + g * d + (j + 1)) false = true →
          w.getD (offD + g * d + j) false = true) ∧
        ∃ rg1, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_valDepth + 2, rgG, ct⟩ ⟨L_valDepth + 7, rg1, ct⟩ ∧
          (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧ (∀ i ≤ 22, rg1.getD i 0 = rgG.getD i 0)) ∨
      ((¬ ∀ j, j + 1 < d → w.getD (offD + g * d + (j + 1)) false = true →
          w.getD (offD + g * d + j) false = true) ∧
        ∃ rg1, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_valDepth + 2, rgG, ct⟩ ⟨L_rej, rg1, ct⟩ ∧
          (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30) := by
    intro g hg rgG ct hBG hlenG h22G hSG
    obtain ⟨hs2, hB0, hlen0, h0_ne, h0_23⟩ := symCvp_assign_step c (cat := ct) hBG hlenG
      (by decide) (codeAt_sym_valDepth c 2 (by decide)) rfl (Nat.zero_le _)
    let rg0 := rgG.set 23 0
    have h0_lt23 : ∀ i < 23, rg0.getD i 0 = rgG.getD i 0 := fun i hi => h0_ne i (by omega)
    have hloop : ∀ (rem j : ℕ) (rgJ : List ℕ),
        j + rem = d - 1 → (∀ x ∈ rgJ, x ≤ B) → rgJ.length = 30 →
        (∀ i ≤ 22, rgJ.getD i 0 = rgG.getD i 0) → rgJ.getD 23 0 = j →
        ((∀ j', j ≤ j' → j' + 1 < d → w.getD (offD + g * d + (j' + 1)) false = true →
            w.getD (offD + g * d + j') false = true) ∧
          ∃ rg1, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨L_valDepth + 3, rgJ, ct⟩ ⟨L_valDepth + 7, rg1, ct⟩ ∧
            (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧ (∀ i ≤ 22, rg1.getD i 0 = rgG.getD i 0)) ∨
        ((¬ ∀ j', j ≤ j' → j' + 1 < d → w.getD (offD + g * d + (j' + 1)) false = true →
            w.getD (offD + g * d + j') false = true) ∧
          ∃ rg1, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨L_valDepth + 3, rgJ, ct⟩ ⟨L_rej, rg1, ct⟩ ∧
            (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30) := by
      intro rem
      induction rem with
      | zero =>
        intro j rgJ hj hBJ hlenJ hle22 h23J
        have hS' : SetupRegs d s m n out rgJ :=
          hSG.of_eq (k := 23) (by omega) (fun i hi => hle22 i (by omega))
        have hs3 := pstep_lt (w := w) (cat := ct) hBJ hlenJ (by rw [hcodeLen]; decide)
          (codeAt_sym_valDepth c 3 (by decide))
        have hnlt : ¬ j + 1 < d := by omega
        simp only [eval_add, eval_reg, eval_const, h23J, hS'.r0, hnlt, ↓reduceIte] at hs3
        exact Or.inl ⟨fun j' h1 h2 => by omega, rgJ, hs3, hBJ, hlenJ, hle22⟩
      | succ rem ih =>
        intro j rgJ hj hBJ hlenJ hle22 h23J
        have hlt : j + 1 < d := by omega
        have hS' := hSG.of_le22 hle22
        have h22' : rgJ.getD 22 0 = g := (hle22 22 le_rfl).trans h22G
        have hs3 := pstep_lt (w := w) (cat := ct) hBJ hlenJ (by rw [hcodeLen]; decide)
          (codeAt_sym_valDepth c 3 (by decide))
        simp only [eval_add, eval_reg, eval_const, h23J, hS'.r0, hlt, ↓reduceIte] at hs3
        have hltW1 : offD + g * d + (j + 1) < w.length := by
          rw [hlenW]; simp only [SymCircuitValueInstance.encodedLength, offD]
          have : g * d + (j + 1) < s * d := by nlinarith
          omega
        have hltW0 : offD + g * d + j < w.length := by omega
        have hs4 := pstep_inRead (w := w) (cat := ct) hBJ hlenJ (by rw [hcodeLen]; decide)
          (codeAt_sym_valDepth c 4 (by decide))
        have heval4 : (add (add (reg 5) (mul (reg 22) (reg 0))) (add (reg 23) (const 1))).eval rgJ =
            offD + g * d + (j + 1) := by
          simp only [eval_add, eval_mul, eval_reg, eval_const, hS'.r5, h22', hS'.r0, h23J, offD]
        rw [heval4, List.getElem?_eq_getElem hltW1] at hs4
        have hnext : (w.getD (offD + g * d + (j + 1)) false = true →
            w.getD (offD + g * d + j) false = true) →
            (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
              ⟨L_valDepth + 3, rgJ, ct⟩ ⟨L_valDepth + 6, rgJ, ct⟩ →
            ((∀ j', j ≤ j' → j' + 1 < d → w.getD (offD + g * d + (j' + 1)) false = true →
                w.getD (offD + g * d + j') false = true) ∧
              ∃ rg1, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
                ⟨L_valDepth + 3, rgJ, ct⟩ ⟨L_valDepth + 7, rg1, ct⟩ ∧
                (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧
                (∀ i ≤ 22, rg1.getD i 0 = rgG.getD i 0)) ∨
            ((¬ ∀ j', j ≤ j' → j' + 1 < d → w.getD (offD + g * d + (j' + 1)) false = true →
                w.getD (offD + g * d + j') false = true) ∧
              ∃ rg1, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
                ⟨L_valDepth + 3, rgJ, ct⟩ ⟨L_rej, rg1, ct⟩ ∧
                (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30) := fun hok hto6 => by
          have hs6 := pstep_assign (w := w) (cat := ct) hBJ hlenJ (by rw [hcodeLen]; decide)
            (codeAt_sym_valDepth c 6 (by decide))
          simp only [eval_add, eval_reg, eval_const, h23J] at hs6
          let rgN := rgJ.set 23 (j + 1)
          have hN_le22 : ∀ i ≤ 22, rgN.getD i 0 = rgG.getD i 0 := fun i hi => by
            simp only [rgN, List.getD_set_ne (show 23 ≠ i by omega)]
            exact hle22 i hi
          rcases ih (j + 1) rgN (by omega) (mem_set_le hBJ (by omega)) (by simp [rgN, hlenJ])
              hN_le22 (by simp [rgN, List.getD_eq_getElem?_getD, hlenJ]) with
            ⟨hAll, rg1, htail, hB1, hlen1, hreg1⟩ | ⟨hnAll, rg1, htail, hB1, hlen1⟩
          · refine Or.inl ⟨fun j' hjj hjd => ?_, rg1, (hto6.trans hs6).trans htail, hB1, hlen1,
              hreg1⟩
            rcases eq_or_lt_of_le hjj with rfl | hgt
            · exact hok
            · exact hAll j' (by omega) hjd
          · exact Or.inr ⟨fun h => hnAll fun j' h1 h2 => h j' (by omega) h2, rg1,
              (hto6.trans hs6).trans htail, hB1, hlen1⟩
        cases hb1 : w[offD + g * d + (j + 1)]'hltW1 with
        | false =>
          simp only [hb1] at hs4
          exact hnext (by simp [List.getD_eq_getElem?_getD, hltW1, hb1]) (hs3.trans hs4)
        | true =>
          simp only [hb1] at hs4
          have hs5 := pstep_inRead (w := w) (cat := ct) hBJ hlenJ (by rw [hcodeLen]; decide)
            (codeAt_sym_valDepth c 5 (by decide))
          have heval5 : (add (add (reg 5) (mul (reg 22) (reg 0))) (reg 23)).eval rgJ =
              offD + g * d + j := by
            simp only [eval_add, eval_mul, eval_reg, hS'.r5, h22', hS'.r0, h23J, offD]
          rw [heval5, List.getElem?_eq_getElem hltW0] at hs5
          cases hb0 : w[offD + g * d + j]'hltW0 with
          | true =>
            simp only [hb0] at hs5
            exact hnext (fun _ => by simp [List.getD_eq_getElem?_getD, hltW0, hb0])
              ((hs3.trans hs4).trans hs5)
          | false =>
            simp only [hb0] at hs5
            refine Or.inr ⟨fun hall => ?_, rgJ, (hs3.trans hs4).trans hs5, hBJ, hlenJ⟩
            have hcontra := hall j le_rfl hlt (by simp [List.getD_eq_getElem?_getD, hltW1, hb1])
            simp [List.getD_eq_getElem?_getD, hltW0, hb0] at hcontra
    rcases hloop (d - 1) 0 rg0 (Nat.zero_add _) (mem_set_le hBG (Nat.zero_le _))
        (by simp [rg0, hlenG]) (fun i hi => h0_lt23 i (by omega))
        (by simp [rg0, List.getD_eq_getElem?_getD, hlenG]) with
      ⟨hAll, rg1, htail, hB1, hlen1, hreg1⟩ | ⟨hnAll, rg1, htail, hB1, hlen1⟩
    · exact Or.inl ⟨fun j hj => hAll j (Nat.zero_le _) hj, rg1, hs2.trans htail, hB1, hlen1, hreg1⟩
    · exact Or.inr ⟨fun h => hnAll fun j _ hj => h j hj, rg1, hs2.trans htail, hB1, hlen1⟩
  rcases preaches_forLoop_or_rej (P := symCvpProgram c) (w := w) (B := B)
      (lInit := L_valDepth) (lHead := L_valDepth + 1) (lBody := L_valDepth + 2)
      (lInc := L_valDepth + 7) (lExit := L_valLeaf) (lRej := L_rej) (idxReg := 22) (bound := s)
      (boundE := reg 1) (by rw [hcodeLen]; decide) (by rw [hcodeLen]; decide)
      (by rw [hcodeLen]; decide) (codeAt_sym_valDepth c 0 (by decide))
      (codeAt_sym_valDepth c 1 (by decide)) (codeAt_sym_valDepth c 7 (by decide))
      (by simp [symCvpProgram]) hsB (SetupRegs d s m n out)
      (fun _ _ heq h => h.of_eq (by omega) heq) (fun _ h => h.r1)
      (fun g => ∀ j, j + 1 < d → w.getD (offD + g * d + (j + 1)) false = true →
        w.getD (offD + g * d + j) false = true)
      hinner
      rg cat hB hlen hS with
    ⟨hAll, rg', hrun, hB', hlen', hreg'⟩ | ⟨hnAll, rg', hrun, hB', hlen'⟩
  · exact Or.inl ⟨hAll, rg', hrun, hB', hlen', hS.of_eq (by omega) hreg'⟩
  · exact Or.inr ⟨hnAll, rg', hrun, hB', hlen'⟩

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
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  have hbody : ∀ g < s, ∀ rgG ct,
      (∀ x ∈ rgG, x ≤ B) → rgG.length = 30 → rgG.getD 22 0 = g → SetupRegs d s m n out rgG →
      let cnt := ((List.range (n + 2)).filter fun t => w.getD (offL + g * (n + 2) + t) false).length
      let isLeaf := d = 0 ∨ w.getD (offD + g * d) false = false
      (cnt = (if isLeaf then 1 else 0) ∧ ∃ rg1,
          (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨L_valLeaf + 2, rgG, ct⟩ ⟨L_valLeaf + 13, rg1, ct⟩ ∧
          (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧ (∀ i ≤ 22, rg1.getD i 0 = rgG.getD i 0)) ∨
      (cnt ≠ (if isLeaf then 1 else 0) ∧ ∃ rg1,
          (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨L_valLeaf + 2, rgG, ct⟩ ⟨L_rej, rg1, ct⟩ ∧
          (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30) := by
    intro g hg rgG ct hBG hlenG h22G hSG cnt isLeaf
    obtain ⟨hs23, hB4, hlen4, h4_ne, h4_23, h4_24⟩ := symCvp_assign_pair c (cat := ct) (v₁ := 0)
      (v₂ := 0) hBG hlenG (by decide) (by decide) (codeAt_sym_valLeaf c 2 (by decide))
      (codeAt_sym_valLeaf c 3 (by decide)) rfl (Nat.zero_le _) rfl (Nat.zero_le _)
    let r4 := (rgG.set 23 0).set 24 0
    let pfxCnt (t : ℕ) : ℕ :=
      ((List.range t).filter fun t' => w.getD (offL + g * (n + 2) + t') false).length
    have hpfx_le : ∀ t, pfxCnt t ≤ t := fun t =>
      (List.length_filter_le ..).trans (by simp)
    have hcount : ∀ (rem t : ℕ) (rgT : List ℕ),
        t + rem = n + 2 → (∀ x ∈ rgT, x ≤ B) → rgT.length = 30 →
        (∀ i ≤ 22, rgT.getD i 0 = rgG.getD i 0) →
        rgT.getD 23 0 = pfxCnt t → rgT.getD 24 0 = t →
        ∃ rg8, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨L_valLeaf + 4, rgT, ct⟩ ⟨L_valLeaf + 8, rg8, ct⟩ ∧
          (∀ x ∈ rg8, x ≤ B) ∧ rg8.length = 30 ∧
          (∀ i ≤ 22, rg8.getD i 0 = rgG.getD i 0) ∧ rg8.getD 23 0 = cnt := by
      intro rem
      induction rem with
      | zero =>
        intro t rgT ht hBT hlenT hle22 h23T h24T
        obtain rfl : t = n + 2 := by omega
        have hST : SetupRegs d s m n out rgT :=
          hSG.of_eq (k := 23) (by omega) (fun i hi => hle22 i (by omega))
        have hs4 := pstep_lt (w := w) (cat := ct) hBT hlenT (by rw [hcodeLen]; decide)
          (codeAt_sym_valLeaf c 4 (by decide))
        simp only [eval_reg, eval_add, eval_const, h24T, hST.r3, Nat.lt_irrefl, ↓reduceIte] at hs4
        exact ⟨rgT, hs4, hBT, hlenT, hle22, h23T⟩
      | succ rem ih =>
        intro t rgT ht hBT hlenT hle22 h23T h24T
        have hlt : t < n + 2 := by omega
        have hST := hSG.of_le22 hle22
        have h22' : rgT.getD 22 0 = g := (hle22 22 le_rfl).trans h22G
        have hs4 := pstep_lt (w := w) (cat := ct) hBT hlenT (by rw [hcodeLen]; decide)
          (codeAt_sym_valLeaf c 4 (by decide))
        simp only [eval_reg, eval_add, eval_const, h24T, hST.r3, hlt, ↓reduceIte] at hs4
        have hltW : offL + g * (n + 2) + t < w.length := by
          rw [hlenW]; simp only [SymCircuitValueInstance.encodedLength, offL, offD]
          have : g * (n + 2) + t < s * (n + 2) := by nlinarith
          omega
        have hs5 := pstep_inRead (w := w) (cat := ct) hBT hlenT (by rw [hcodeLen]; decide)
          (codeAt_sym_valLeaf c 5 (by decide))
        have heval5 : (add (add (reg 6) (mul (reg 22) (add (reg 3) (const 2)))) (reg 24)).eval rgT =
            offL + g * (n + 2) + t := by
          simp only [eval_add, eval_mul, eval_reg, eval_const, hST.r6, h22', hST.r3, h24T, offL,
            offD]
        rw [heval5, List.getElem?_eq_getElem hltW] at hs5
        have hnext_c : pfxCnt (t + 1) =
            pfxCnt t + if w[offL + g * (n + 2) + t]'hltW then 1 else 0 := by
          simp only [pfxCnt, List.range_succ, List.filter_append, List.length_append,
            List.filter_cons, List.filter_nil, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hltW, Option.getD_some]
          cases w[offL + g * (n + 2) + t]'hltW <;> simp
        let rg7 := if w[offL + g * (n + 2) + t]'hltW then rgT.set 23 (pfxCnt (t + 1)) else rgT
        have hto7 : (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨L_valLeaf + 5, rgT, ct⟩ ⟨L_valLeaf + 7, rg7, ct⟩ := by
          cases hb : w[offL + g * (n + 2) + t]'hltW
          · simp only [hb] at hs5; simp only [rg7, hb, Bool.false_eq_true, ↓reduceIte]; exact hs5
          · simp only [hb] at hs5
            have hs6 := pstep_assign (w := w) (cat := ct) hBT hlenT (by rw [hcodeLen]; decide)
              (codeAt_sym_valLeaf c 6 (by decide))
            simp only [eval_add, eval_reg, eval_const, h23T] at hs6
            have hce : pfxCnt t + 1 = pfxCnt (t + 1) := by simp [hnext_c, hb]
            rw [hce] at hs6
            simpa only [rg7, hb, ↓reduceIte] using hs5.trans hs6
        have hB7 : ∀ x ∈ rg7, x ≤ B := by
          dsimp only [rg7]; split_ifs
          · exact mem_set_le hBT ((hpfx_le (t + 1)).trans (by omega))
          · exact hBT
        have hlen7 : rg7.length = 30 := by dsimp only [rg7]; split_ifs <;> simp [hlenT]
        have h7_le22 : ∀ i ≤ 22, rg7.getD i 0 = rgG.getD i 0 := fun i hi => by
          dsimp only [rg7]; split_ifs
          · simp only [List.getD_set_ne (show 23 ≠ i by omega),
              hle22 i hi]
          · exact hle22 i hi
        have h7_23 : rg7.getD 23 0 = pfxCnt (t + 1) := by
          cases hb : w[offL + g * (n + 2) + t]'hltW
          · simp only [rg7, hb, Bool.false_eq_true, ↓reduceIte, hnext_c, add_zero, h23T]
          · simp only [rg7, hb, ↓reduceIte, List.getD_set_self (show 23 < rgT.length by omega)]
        have h7_24 : rg7.getD 24 0 = t := by
          dsimp only [rg7]; split_ifs
          · simp [-List.getD_eq_getElem?_getD, List.getD_set_ne (show 23 ≠ 24 by decide),
              h24T]
          · exact h24T
        have hs7 := pstep_assign (w := w) (cat := ct) hB7 hlen7 (by rw [hcodeLen]; decide)
          (codeAt_sym_valLeaf c 7 (by decide))
        simp only [eval_add, eval_reg, eval_const, h7_24] at hs7
        let rgN := rg7.set 24 (t + 1)
        obtain ⟨rg8, htail, hB8, hlen8, h8_le22, h8_23⟩ :=
          ih (t + 1) rgN (by omega) (mem_set_le hB7 (by omega)) (by simp [rgN, hlen7])
            (fun i hi => by
              simp [-List.getD_eq_getElem?_getD, rgN, List.getD_set_ne (show 24 ≠ i by omega),
                h7_le22 i hi])
            (by
              simp [-List.getD_eq_getElem?_getD, rgN, List.getD_set_ne (show 24 ≠ 23 by decide),
                h7_23])
            (by simp [rgN, List.getD_eq_getElem?_getD, hlen7])
        exact ⟨rg8, ((hs4.trans hto7).trans hs7).trans htail, hB8, hlen8, h8_le22, h8_23⟩
    obtain ⟨rg8, hcntRun, hB8, hlen8, h8_le22, h8_23⟩ :=
      hcount (n + 2) 0 r4 (Nat.zero_add _) hB4 hlen4
        (fun i hi => h4_ne i (by omega) (by omega))
        (by simpa only [pfxCnt, List.range_zero, List.filter_nil, List.length_nil] using
          h4_23 (by decide) (by decide))
        (h4_24 (by decide))
    have hpre8 := hs23.trans hcntRun
    have hS8 := hSG.of_le22 h8_le22
    have h8_22 : rg8.getD 22 0 = g := (h8_le22 22 le_rfl).trans h22G
    have hcheckLeaf : (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
        ⟨L_valLeaf + 8, rg8, ct⟩ ⟨L_valLeaf + 10, rg8, ct⟩ → isLeaf →
        (cnt = (if isLeaf then 1 else 0) ∧ ∃ rg1,
            (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
              ⟨L_valLeaf + 2, rgG, ct⟩ ⟨L_valLeaf + 13, rg1, ct⟩ ∧
            (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧ (∀ i ≤ 22, rg1.getD i 0 = rgG.getD i 0)) ∨
        (cnt ≠ (if isLeaf then 1 else 0) ∧ ∃ rg1,
            (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
              ⟨L_valLeaf + 2, rgG, ct⟩ ⟨L_rej, rg1, ct⟩ ∧
            (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30) := fun hto10 his => by
      have hs10 := pstep_lt (w := w) (cat := ct) hB8 hlen8 (by rw [hcodeLen]; decide)
        (codeAt_sym_valLeaf c 10 (by decide))
      simp only [eval_const, eval_reg, h8_23] at hs10
      by_cases hc1 : cnt = 1
      · simp only [show 0 < cnt by omega, ↓reduceIte] at hs10
        have hs11 := pstep_lt (w := w) (cat := ct) hB8 hlen8 (by rw [hcodeLen]; decide)
          (codeAt_sym_valLeaf c 11 (by decide))
        simp only [eval_reg, eval_const, h8_23, show cnt < 2 by omega, ↓reduceIte] at hs11
        exact Or.inl ⟨by simp [his, hc1], rg8, ((hpre8.trans hto10).trans hs10).trans hs11,
          hB8, hlen8, h8_le22⟩
      · by_cases hpos : 0 < cnt
        · simp only [hpos, ↓reduceIte] at hs10
          have hs11 := pstep_lt (w := w) (cat := ct) hB8 hlen8 (by rw [hcodeLen]; decide)
            (codeAt_sym_valLeaf c 11 (by decide))
          simp only [eval_reg, eval_const, h8_23, show ¬ cnt < 2 by omega, ↓reduceIte] at hs11
          exact Or.inr ⟨by simp [his, hc1], rg8, ((hpre8.trans hto10).trans hs10).trans hs11,
            hB8, hlen8⟩
        · simp only [hpos, ↓reduceIte] at hs10
          exact Or.inr ⟨by simp [his, hc1], rg8, (hpre8.trans hto10).trans hs10, hB8, hlen8⟩
    rcases symCvp_branch_isLeaf c hlenW hg (by decide) (by decide)
        (codeAt_sym_valLeaf c 8 (by decide)) (codeAt_sym_valLeaf c 9 (by decide))
        rg8 ct hB8 hlen8 hS8 h8_22 with ⟨his, hto10⟩ | ⟨hnis, hto12⟩
    · exact hcheckLeaf hto10 his
    · have hs12 := pstep_lt (w := w) (cat := ct) hB8 hlen8 (by rw [hcodeLen]; decide)
        (codeAt_sym_valLeaf c 12 (by decide))
      simp only [eval_const, eval_reg, h8_23] at hs12
      by_cases hc0 : cnt = 0
      · simp only [show ¬ 0 < cnt by omega, ↓reduceIte] at hs12
        exact Or.inl ⟨by simp [isLeaf, offD, hnis, hc0], rg8, (hpre8.trans hto12).trans hs12,
          hB8, hlen8, h8_le22⟩
      · simp only [show 0 < cnt by omega, ↓reduceIte] at hs12
        exact Or.inr ⟨by simp [isLeaf, offD, hnis, hc0], rg8, (hpre8.trans hto12).trans hs12,
          hB8, hlen8⟩
  rcases preaches_forLoop_or_rej (P := symCvpProgram c) (w := w) (B := B)
      (lInit := L_valLeaf) (lHead := L_valLeaf + 1) (lBody := L_valLeaf + 2)
      (lInc := L_valLeaf + 13) (lExit := L_valCA) (lRej := L_rej) (idxReg := 22) (bound := s)
      (boundE := reg 1) (by rw [hcodeLen]; decide) (by rw [hcodeLen]; decide)
      (by rw [hcodeLen]; decide) (codeAt_sym_valLeaf c 0 (by decide))
      (codeAt_sym_valLeaf c 1 (by decide)) (codeAt_sym_valLeaf c 13 (by decide))
      (by simp [symCvpProgram]) hsB (SetupRegs d s m n out)
      (fun _ _ heq h => h.of_eq (by omega) heq) (fun _ h => h.r1)
      (fun g => ((List.range (n + 2)).filter fun t =>
          w.getD (offL + g * (n + 2) + t) false).length =
        if (d = 0 ∨ w.getD (offD + g * d) false = false) then 1 else 0)
      hbody rg cat hB hlen hS with
    ⟨hAll, rg', hrun, hB', hlen', hreg'⟩ | ⟨hnAll, rg', hrun, hB', hlen'⟩
  · exact Or.inl ⟨hAll, rg', hrun, hB', hlen', hS.of_eq (by omega) hreg'⟩
  · exact Or.inr ⟨hnAll, rg', hrun, hB', hlen'⟩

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
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧ (∀ i ≤ 22, rg1.getD i 0 = rgG.getD i 0)) ∨
    (¬ ValidCAAt w d s m n out g ∧ ∃ rg1,
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_valCA + 12, rgG, ct⟩ ⟨L_rej, rg1, ct⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30) := by
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  let offD := d + s + m + n + out + 5
  let offL := offD + s * d
  let offC := offL + s * (n + 2)
  let offA := offC + s * m * s
  obtain ⟨hs123, hB14, hlen14, h14_ne, h14_23, h14_24⟩ := symCvp_assign_pair c (cat := ct)
    (v₁ := 0) (v₂ := 0) hBG hlenG (by decide) (by decide) (codeAt_sym_valCA c 12 (by decide))
    (codeAt_sym_valCA c 13 (by decide)) rfl (Nat.zero_le _) rfl (Nat.zero_le _)
  let r14 := (rgG.set 23 0).set 24 0
  obtain ⟨hs14, hB15, hlen15, h15_ne, h15_25⟩ := symCvp_assign_step c (cat := ct) (v := 0) hB14
    hlen14 (by decide) (codeAt_sym_valCA c 14 (by decide)) rfl (Nat.zero_le _)
  let r15 := r14.set 25 0
  let slotAny (p : ℕ) : Bool :=
    (List.range s).any fun h => w.getD (offC + (g * m + p) * s + h) false
  let pfxDeg (p : ℕ) : ℕ := ((List.range p).filter slotAny).length
  let SlotOk (p : ℕ) : Prop :=
    ((List.range s).filter fun h => w.getD (offC + (g * m + p) * s + h) false).length ≤ 1 ∧
    (∀ h < s, w.getD (offC + (g * m + p) * s + h) false = true →
      ∀ j < d, w.getD (offD + h * d + j) false = true →
        j + 1 < d ∧ w.getD (offD + g * d + (j + 1)) false = true)
  -- Inner `p` loop from L_valCA + 15 to L_valCA + 34 (or L_rej)
  have hploop : ∀ (rem p : ℕ) (rgP : List ℕ),
      p + rem = m → (∀ x ∈ rgP, x ≤ B) → rgP.length = 30 →
      (∀ i ≤ 22, rgP.getD i 0 = rgG.getD i 0) →
      rgP.getD 23 0 = (if ∃ q < p, slotAny q = false then 1 else 0) →
      rgP.getD 24 0 = pfxDeg p → rgP.getD 25 0 = p →
      ((∀ q, p ≤ q → q < m → SlotOk q ∧
          ((∃ r < q, slotAny r = false) → slotAny q = false)) ∧
        ∃ rg34, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_valCA + 15, rgP, ct⟩ ⟨L_valCA + 34, rg34, ct⟩ ∧
          (∀ x ∈ rg34, x ≤ B) ∧ rg34.length = 30 ∧
          (∀ i ≤ 22, rg34.getD i 0 = rgG.getD i 0) ∧
          rg34.getD 24 0 = pfxDeg m) ∨
      ((¬ ∀ q, p ≤ q → q < m → SlotOk q ∧
          ((∃ r < q, slotAny r = false) → slotAny q = false)) ∧
        ∃ rgR, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_valCA + 15, rgP, ct⟩ ⟨L_rej, rgR, ct⟩ ∧
          (∀ x ∈ rgR, x ≤ B) ∧ rgR.length = 30) := by
    intro rem
    induction rem with
    | zero =>
      intro p rgP hp hBP hlenP hle22 _ h24P h25P
      have hpm : p = m := by omega
      rw [hpm] at h24P h25P
      have hSP : SetupRegs d s m n out rgP :=
        hSG.of_eq (k := 23) (by omega) (fun i hi => hle22 i (by omega))
      have hs15 := pstep_lt (w := w) (cat := ct) hBP hlenP (by rw [hcodeLen]; decide)
        (codeAt_sym_valCA c 15 (by decide))
      simp only [eval_reg, h25P, hSP.r2, Nat.lt_irrefl, ↓reduceIte] at hs15
      exact Or.inl ⟨fun q h1 h2 => by omega, rgP, hs15, hBP, hlenP, hle22, h24P⟩
    | succ rem ih =>
      intro p rgP hp hBP hlenP hle22 h23P h24P h25P
      have hpm : p < m := by omega
      have hSP : SetupRegs d s m n out rgP :=
        hSG.of_eq (k := 23) (by omega) (fun i hi => hle22 i (by omega))
      have hs15 := pstep_lt (w := w) (cat := ct) hBP hlenP (by rw [hcodeLen]; decide)
        (codeAt_sym_valCA c 15 (by decide))
      simp only [eval_reg, h25P, hSP.r2, hpm, ↓reduceIte] at hs15
      obtain ⟨hs167, hB18, hlen18, h18_ne, h18_26, h18_27⟩ := symCvp_assign_pair c (cat := ct)
        (v₁ := 0) (v₂ := 0) hBP hlenP (by decide) (by decide) (codeAt_sym_valCA c 16 (by decide))
        (codeAt_sym_valCA c 17 (by decide)) rfl (Nat.zero_le _) rfl (Nat.zero_le _)
      let r18 := (rgP.set 26 0).set 27 0
      let pfxHas (h : ℕ) : Bool :=
        (List.range h).any fun h' => w.getD (offC + (g * m + p) * s + h') false
      have hhloop : ∀ (remH h : ℕ) (rgH : List ℕ),
          h + remH = s → (∀ x ∈ rgH, x ≤ B) → rgH.length = 30 →
          (∀ i ≤ 25, rgH.getD i 0 = rgP.getD i 0) →
          rgH.getD 26 0 = (if pfxHas h then 1 else 0) → rgH.getD 27 0 = h →
          (((List.range h).filter fun h' => w.getD (offC + (g * m + p) * s + h') false).length
              ≤ 1) →
          ((∀ h', h ≤ h' → h' < s →
              w.getD (offC + (g * m + p) * s + h') false = true →
              (¬ ∃ r < p, slotAny r = false) ∧
              (∀ h'' < h', w.getD (offC + (g * m + p) * s + h'') false = false) ∧
              (∀ j < d, w.getD (offD + h' * d + j) false = true →
                j + 1 < d ∧ w.getD (offD + g * d + (j + 1)) false = true)) ∧
            ∃ rg30, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
              ⟨L_valCA + 18, rgH, ct⟩ ⟨L_valCA + 30, rg30, ct⟩ ∧
              (∀ x ∈ rg30, x ≤ B) ∧ rg30.length = 30 ∧
              (∀ i ≤ 25, rg30.getD i 0 = rgP.getD i 0) ∧
              rg30.getD 26 0 = (if slotAny p then 1 else 0)) ∨
          ((∃ h', h ≤ h' ∧ h' < s ∧
              w.getD (offC + (g * m + p) * s + h') false = true ∧
              ((∃ r < p, slotAny r = false) ∨
                (∃ h'' < h', w.getD (offC + (g * m + p) * s + h'') false = true) ∨
                ¬ ∀ j < d, w.getD (offD + h' * d + j) false = true →
                  j + 1 < d ∧ w.getD (offD + g * d + (j + 1)) false = true)) ∧
            ∃ rgR, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
              ⟨L_valCA + 18, rgH, ct⟩ ⟨L_rej, rgR, ct⟩ ∧
              (∀ x ∈ rgR, x ≤ B) ∧ rgR.length = 30) := by
        intro remH
        induction remH with
        | zero =>
          intro h rgH hh hBH hlenH hle25 h26H h27H _
          have hhs : h = s := by omega
          rw [hhs] at h26H h27H
          have hSH : SetupRegs d s m n out rgH :=
            hSP.of_eq (k := 26) (by omega) (fun i hi => hle25 i (by omega))
          have hs18 := pstep_lt (w := w) (cat := ct) hBH hlenH (by rw [hcodeLen]; decide)
            (codeAt_sym_valCA c 18 (by decide))
          simp only [eval_reg, h27H, hSH.r1, Nat.lt_irrefl, ↓reduceIte] at hs18
          exact Or.inl ⟨fun _ h1 h2 => by omega, rgH, hs18, hBH, hlenH, hle25, h26H⟩
        | succ remH ihH =>
          intro h rgH hh hBH hlenH hle25 h26H h27H hflt1
          have hhs : h < s := by omega
          have hSH : SetupRegs d s m n out rgH :=
            hSP.of_eq (k := 26) (by omega) (fun i hi => hle25 i (by omega))
          have h22H : rgH.getD 22 0 = g :=
            ((hle25 22 (by omega)).trans (hle22 22 le_rfl)).trans h22G
          have h23H : rgH.getD 23 0 = (if ∃ q < p, slotAny q = false then 1 else 0) :=
            (hle25 23 (by omega)).trans h23P
          have h25H : rgH.getD 25 0 = p := (hle25 25 le_rfl).trans h25P
          have hs18 := pstep_lt (w := w) (cat := ct) hBH hlenH (by rw [hcodeLen]; decide)
            (codeAt_sym_valCA c 18 (by decide))
          simp only [eval_reg, h27H, hSH.r1, hhs, ↓reduceIte] at hs18
          have hltC : offC + (g * m + p) * s + h < w.length := by
            rw [hlenW]; simp only [SymCircuitValueInstance.encodedLength, offC, offL, offD]
            have h1 : g * m + p < s * m := by
              calc g * m + p < g * m + m := Nat.add_lt_add_left hpm _
                _ = (g + 1) * m := by rw [Nat.succ_mul]
                _ ≤ s * m := Nat.mul_le_mul_right m hg
            have h2 : (g * m + p) * s + h < s * m * s := by
              calc (g * m + p) * s + h < (g * m + p) * s + s := Nat.add_lt_add_left hhs _
                _ = (g * m + p + 1) * s := by rw [Nat.succ_mul]
                _ ≤ s * m * s := Nat.mul_le_mul_right s h1
            omega
          have hs19 := pstep_inRead (w := w) (cat := ct) hBH hlenH (by rw [hcodeLen]; decide)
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
            have hs29 := pstep_assign (w := w) (cat := ct) hBH hlenH (by rw [hcodeLen]; decide)
              (codeAt_sym_valCA c 29 (by decide))
            simp only [eval_add, eval_reg, eval_const, h27H] at hs29
            let rgN := rgH.set 27 (h + 1)
            have hpfxN : pfxHas (h + 1) = pfxHas h := by
              simp [pfxHas, List.range_succ, List.getD_eq_getElem?_getD, hltC, hcb]
            have hfltN : ((List.range (h + 1)).filter fun h' =>
                w.getD (offC + (g * m + p) * s + h') false).length ≤ 1 := by
              simpa [List.range_succ, List.filter_append, List.getD_eq_getElem?_getD,
                hltC, hcb] using hflt1
            rcases ihH (h + 1) rgN (by omega) (mem_set_le hBH (by omega)) (by simp [rgN, hlenH])
                (fun i hi => by
                  simp [-List.getD_eq_getElem?_getD, rgN,
                    List.getD_set_ne (show 27 ≠ i by omega), hle25 i hi])
                (by
                  simp [-List.getD_eq_getElem?_getD, rgN,
                    List.getD_set_ne (show 27 ≠ 26 by decide), h26H, hpfxN])
                (by simp [rgN, List.getD_eq_getElem?_getD, hlenH]) hfltN with
              ⟨hAll, rg30, htail, hB30, hlen30, h30_le, h30_26⟩ | ⟨hEx, rgR, htail, hBR, hlenR⟩
            · refine Or.inl ⟨fun h' hh' h's htr => ?_, rg30,
                ((hs18.trans hs19).trans hs29).trans htail, hB30, hlen30, h30_le, h30_26⟩
              rcases eq_or_lt_of_le hh' with rfl | hgt
              · simp [List.getD_eq_getElem?_getD, hltC, hcb] at htr
              · exact hAll h' (by omega) h's htr
            · rcases hEx with ⟨h', hh', h's, htr, hbad⟩
              exact Or.inr ⟨⟨h', by omega, h's, htr, hbad⟩, rgR,
                ((hs18.trans hs19).trans hs29).trans htail, hBR, hlenR⟩
          | true =>
            simp only [hcb] at hs19
            have hcbD : w.getD (offC + (g * m + p) * s + h) false = true := by
              simp [List.getD_eq_getElem?_getD, hltC, hcb]
            have hs20 := pstep_lt (w := w) (cat := ct) hBH hlenH (by rw [hcodeLen]; decide)
              (codeAt_sym_valCA c 20 (by decide))
            simp only [eval_const, eval_reg, h23H] at hs20
            by_cases hseen : ∃ q < p, slotAny q = false
            · simp only [hseen, ↓reduceIte, Nat.zero_lt_one] at hs20
              exact Or.inr ⟨⟨h, le_rfl, hhs, hcbD, Or.inl hseen⟩, rgH,
                (hs18.trans hs19).trans hs20, hBH, hlenH⟩
            · simp only [hseen, ↓reduceIte, Nat.lt_irrefl] at hs20
              have hs21 := pstep_lt (w := w) (cat := ct) hBH hlenH (by rw [hcodeLen]; decide)
                (codeAt_sym_valCA c 21 (by decide))
              simp only [eval_const, eval_reg, h26H] at hs21
              cases hprev : pfxHas h with
              | true =>
                simp only [hprev, ↓reduceIte, Nat.zero_lt_one] at hs21
                obtain ⟨h'', hh''m, hh''t⟩ := List.any_eq_true.mp hprev
                exact Or.inr ⟨⟨h, le_rfl, hhs, hcbD,
                    Or.inr (Or.inl ⟨h'', List.mem_range.mp hh''m, hh''t⟩)⟩,
                  rgH, ((hs18.trans hs19).trans hs20).trans hs21, hBH, hlenH⟩
              | false =>
                simp only [hprev, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl] at hs21
                have hprev0 : ∀ h'' < h, w.getD (offC + (g * m + p) * s + h'') false = false := by
                  intro h'' hh''
                  cases hb'' : w.getD (offC + (g * m + p) * s + h'') false with
                  | false => rfl
                  | true =>
                    have : pfxHas h = true := List.any_eq_true.mpr
                      ⟨h'', List.mem_range.mpr hh'', hb''⟩
                    rw [hprev] at this; cases this
                have hs22 := pstep_assign (w := w) (cat := ct) hBH hlenH
                  (by rw [hcodeLen]; decide) (codeAt_sym_valCA c 22 (by decide))
                let r23 := rgH.set 26 1
                have h1B : 1 ≤ B := by omega
                have hB23 : ∀ x ∈ r23, x ≤ B := mem_set_le hBH h1B
                have hlen23 : r23.length = 30 := by simp [r23, hlenH]
                rcases preaches_forLoop_or_rej (P := symCvpProgram c) (w := w) (B := B)
                    (lInit := L_valCA + 23) (lHead := L_valCA + 24) (lBody := L_valCA + 25)
                    (lInc := L_valCA + 28) (lExit := L_valCA + 29) (lRej := L_rej)
                    (idxReg := 28) (bound := d) (boundE := reg 0)
                    (by rw [hcodeLen]; decide) (by rw [hcodeLen]; decide)
                    (by rw [hcodeLen]; decide) (codeAt_sym_valCA c 23 (by decide))
                    (codeAt_sym_valCA c 24 (by decide)) (codeAt_sym_valCA c 28 (by decide))
                    (by simp [symCvpProgram]) hdB
                    (fun rg => SetupRegs d s m n out rg ∧ rg.getD 22 0 = g ∧ rg.getD 27 0 = h)
                    (fun _ _ heq ⟨h1, h2, h3⟩ =>
                      ⟨h1.of_eq (by omega) heq, (heq 22 (by omega)).trans h2,
                       (heq 27 (by omega)).trans h3⟩)
                    (fun _ ⟨h1, _, _⟩ => h1.r0)
                    (fun j => w.getD (offD + h * d + j) false = true →
                      j + 1 < d ∧ w.getD (offD + g * d + (j + 1)) false = true)
                    (fun j hj rgJ ctJ hBJ hlenJ h28J ⟨hSJ, h22J, h27J⟩ => by
                      have hltJh : offD + h * d + j < w.length := by
                        rw [hlenW]; simp only [SymCircuitValueInstance.encodedLength, offD]
                        have : h * d + j < s * d := by
                          calc h * d + j < h * d + d := Nat.add_lt_add_left hj _
                            _ = (h + 1) * d := by rw [Nat.succ_mul]
                            _ ≤ s * d := Nat.mul_le_mul_right d hhs
                        omega
                      have hs25 := pstep_inRead (w := w) (cat := ctJ) hBJ hlenJ
                        (by rw [hcodeLen]; decide) (codeAt_sym_valCA c 25 (by decide))
                      have heval25 : (add (add (reg 5) (mul (reg 27) (reg 0))) (reg 28)).eval rgJ =
                          offD + h * d + j := by
                        simp only [eval_add, eval_mul, eval_reg, hSJ.r5, h27J, hSJ.r0, h28J, offD]
                      rw [heval25, List.getElem?_eq_getElem hltJh] at hs25
                      cases hbj : w[offD + h * d + j]'hltJh with
                      | false =>
                        simp only [hbj] at hs25
                        exact Or.inl ⟨fun ht => by
                          simp [List.getD_eq_getElem?_getD, hltJh, hbj] at ht,
                          rgJ, hs25, hBJ, hlenJ, fun _ _ => rfl⟩
                      | true =>
                        simp only [hbj] at hs25
                        have hs26 := pstep_lt (w := w) (cat := ctJ) hBJ hlenJ
                          (by rw [hcodeLen]; decide) (codeAt_sym_valCA c 26 (by decide))
                        simp only [eval_add, eval_reg, eval_const, h28J, hSJ.r0] at hs26
                        by_cases hj1 : j + 1 < d
                        · simp only [hj1, ↓reduceIte] at hs26
                          have hltJg : offD + g * d + (j + 1) < w.length := by
                            rw [hlenW]; simp only [SymCircuitValueInstance.encodedLength, offD]
                            have : g * d + (j + 1) < s * d := by
                              calc g * d + (j + 1) < g * d + d := Nat.add_lt_add_left hj1 _
                                _ = (g + 1) * d := by rw [Nat.succ_mul]
                                _ ≤ s * d := Nat.mul_le_mul_right d hg
                            omega
                          have hs27 := pstep_inRead (w := w) (cat := ctJ) hBJ hlenJ
                            (by rw [hcodeLen]; decide) (codeAt_sym_valCA c 27 (by decide))
                          have heval27 : (add (add (reg 5) (mul (reg 22) (reg 0)))
                              (add (reg 28) (const 1))).eval rgJ = offD + g * d + (j + 1) := by
                            simp only [eval_add, eval_mul, eval_reg, eval_const, hSJ.r5, h22J,
                              hSJ.r0, h28J, offD]
                          rw [heval27, List.getElem?_eq_getElem hltJg] at hs27
                          cases hbg : w[offD + g * d + (j + 1)]'hltJg with
                          | true =>
                            simp only [hbg] at hs27
                            exact Or.inl ⟨fun _ => ⟨hj1, by
                                simp [List.getD_eq_getElem?_getD, hltJg, hbg]⟩,
                              rgJ, (hs25.trans hs26).trans hs27, hBJ, hlenJ, fun _ _ => rfl⟩
                          | false =>
                            simp only [hbg] at hs27
                            refine Or.inr ⟨fun hok => ?_, rgJ, (hs25.trans hs26).trans hs27,
                              hBJ, hlenJ⟩
                            have h2 := (hok (by
                              simp [List.getD_eq_getElem?_getD, hltJh, hbj])).2
                            simp [List.getD_eq_getElem?_getD, hltJg, hbg] at h2
                        · simp only [hj1, ↓reduceIte] at hs26
                          refine Or.inr ⟨fun hok => hj1 (hok (by
                              simp [List.getD_eq_getElem?_getD, hltJh, hbj])).1,
                            rgJ, hs25.trans hs26, hBJ, hlenJ⟩)
                    r23 ct hB23 hlen23
                    ⟨hSH.of_eq (k := 26) (by omega) (fun i hi => by
                        simp [r23, List.getD_eq_getElem?_getD,
                          List.getElem?_set_ne (show 26 ≠ i by omega)]),
                     by simp [-List.getD_eq_getElem?_getD, r23,
                          List.getD_set_ne (show 26 ≠ 22 by decide), h22H],
                     by simp [-List.getD_eq_getElem?_getD, r23,
                          List.getD_set_ne (show 26 ≠ 27 by decide), h27H]⟩ with
                  ⟨hDep, rg29, hrun29, hB29, hlen29, hreg29⟩ | ⟨hnDep, rgR, hrunR, hBR, hlenR⟩
                · have h29_27 : rg29.getD 27 0 = h := by
                    rw [hreg29 27 (by omega)]
                    simp [-List.getD_eq_getElem?_getD, r23,
                      List.getD_set_ne (show 26 ≠ 27 by decide), h27H]
                  have hs29 := pstep_assign (w := w) (cat := ct) hB29 hlen29
                    (by rw [hcodeLen]; decide) (codeAt_sym_valCA c 29 (by decide))
                  simp only [eval_add, eval_reg, eval_const, h29_27] at hs29
                  let rgN := rg29.set 27 (h + 1)
                  have hpfxN : pfxHas (h + 1) = true := by
                    simp [-List.getD_eq_getElem?_getD, pfxHas, List.range_succ, hcbD]
                  have hfltN : ((List.range (h + 1)).filter fun h' =>
                      w.getD (offC + (g * m + p) * s + h') false).length ≤ 1 := by
                    have hnil : ((List.range h).filter fun h' =>
                        w.getD (offC + (g * m + p) * s + h') false) = [] := by
                      rw [List.filter_eq_nil_iff]
                      intro h'' hh''
                      simp only [hprev0 h'' (List.mem_range.mp hh''), Bool.false_eq_true,
                        not_false_eq_true]
                    simp [-List.getD_eq_getElem?_getD, List.range_succ, List.filter_append, hnil,
                      hcbD]
                  rcases ihH (h + 1) rgN (by omega) (mem_set_le hB29 (by omega))
                      (by simp [rgN, hlen29, symCvpProgram])
                      (fun i hi => by
                        rw [show rgN.getD i 0 = rg29.getD i 0 from
                            List.getD_set_ne (show 27 ≠ i by omega),
                          hreg29 i (by omega),
                          show r23.getD i 0 = rgH.getD i 0 from
                            List.getD_set_ne (show 26 ≠ i by omega), hle25 i hi])
                      (by
                        rw [show rgN.getD 26 0 = rg29.getD 26 0 from
                            List.getD_set_ne (show 27 ≠ 26 by decide),
                          hreg29 26 (by omega),
                          show r23.getD 26 0 = 1 from List.getD_set_self (by omega), hpfxN]
                        rfl)
                      (by simp [rgN, List.getD_eq_getElem?_getD, hlen29, symCvpProgram]) hfltN with
                    ⟨hAll, rg30, htail, hB30, hlen30, h30_le, h30_26⟩ |
                    ⟨hEx, rgR, htail, hBR, hlenR⟩
                  · refine Or.inl ⟨fun h' hh' h's htr => ?_, rg30,
                      ((((((hs18.trans hs19).trans hs20).trans hs21).trans hs22).trans
                        hrun29).trans hs29).trans htail, hB30, hlen30, h30_le, h30_26⟩
                    rcases eq_or_lt_of_le hh' with rfl | hgt
                    · exact ⟨hseen, hprev0, hDep⟩
                    · exact hAll h' (by omega) h's htr
                  · rcases hEx with ⟨h', hh', h's, htr, hbad⟩
                    exact Or.inr ⟨⟨h', by omega, h's, htr, hbad⟩, rgR,
                      ((((((hs18.trans hs19).trans hs20).trans hs21).trans hs22).trans
                        hrun29).trans hs29).trans htail, hBR, hlenR⟩
                · exact Or.inr ⟨⟨h, le_rfl, hhs, hcbD, Or.inr (Or.inr hnDep)⟩, rgR,
                    (((((hs18.trans hs19).trans hs20).trans hs21).trans hs22).trans hrunR),
                    hBR, hlenR⟩
      rcases hhloop s 0 r18 (Nat.zero_add s) hB18 hlen18
          (fun i hi => h18_ne i (by omega) (by omega))
          (by simpa only [pfxHas, List.range_zero, List.any_nil, Bool.false_eq_true, ↓reduceIte]
            using h18_26 (by decide) (by decide))
          (h18_27 (by decide)) (by simp) with
        ⟨hAllH, rg30, hrun30, hB30, hlen30, h30_le25, h30_26⟩ |
        ⟨hExBad, rgR, hrunR, hBR, hlenR⟩
      · have hSlotOk_p : SlotOk p ∧ ((∃ r < p, slotAny r = false) → slotAny p = false) := by
          refine ⟨⟨?_, fun h hh htr => (hAllH h (Nat.zero_le _) hh htr).2.2⟩, fun hex => ?_⟩
          · cases hfl : (List.range s).filter fun h' =>
                w.getD (offC + (g * m + p) * s + h') false with
            | nil => simp
            | cons a rest =>
              cases rest with
              | nil => simp
              | cons b rest' =>
                have ha : a ∈ (List.range s).filter fun h' =>
                    w.getD (offC + (g * m + p) * s + h') false := by rw [hfl]; simp
                have hb : b ∈ (List.range s).filter fun h' =>
                    w.getD (offC + (g * m + p) * s + h') false := by rw [hfl]; simp
                have ha' := List.mem_filter.mp ha
                have hb' := List.mem_filter.mp hb
                have hnd : (a :: b :: rest').Nodup := hfl ▸ List.nodup_range.filter _
                have hab : a ≠ b := by
                  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
                  exact hnd.1.1
                rcases lt_or_gt_of_ne hab with hlt | hgt
                · have := (hAllH b (Nat.zero_le _) (List.mem_range.mp hb'.1) hb'.2).2.1 a hlt
                  rw [ha'.2] at this; cases this
                · have := (hAllH a (Nat.zero_le _) (List.mem_range.mp ha'.1) ha'.2).2.1 b hgt
                  rw [hb'.2] at this; cases this
          · cases hsa : slotAny p with
            | false => rfl
            | true =>
              obtain ⟨h, hh, htr⟩ := List.any_eq_true.mp hsa
              exact absurd hex (hAllH h (Nat.zero_le _) (List.mem_range.mp hh) htr).1
        have hs30 := pstep_lt (w := w) (cat := ct) hB30 hlen30 (by rw [hcodeLen]; decide)
          (codeAt_sym_valCA c 30 (by decide))
        simp only [eval_const, eval_reg, h30_26] at hs30
        have h1B : 1 ≤ B := by omega
        have hpfxN : pfxDeg (p + 1) = pfxDeg p + if slotAny p then 1 else 0 := by
          simp only [pfxDeg, List.range_succ, List.filter_append, List.length_append]
          cases h : slotAny p <;> simp [h]
        have hpfx_le : pfxDeg (p + 1) ≤ m := by
          have h1 : pfxDeg (p + 1) ≤ (List.range (p + 1)).length := List.length_filter_le ..
          rw [List.length_range] at h1; omega
        have hseenN : (∃ q < p + 1, slotAny q = false) ↔
            ((∃ q < p, slotAny q = false) ∨ slotAny p = false) := by
          constructor
          · rintro ⟨q, hq, hqf⟩
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with h | rfl
            · exact Or.inl ⟨q, h, hqf⟩
            · exact Or.inr hqf
          · rintro (⟨q, hq, hqf⟩ | hpf)
            · exact ⟨q, by omega, hqf⟩
            · exact ⟨p, Nat.lt_succ_self p, hpf⟩
        let rg33 := if slotAny p then rg30.set 24 (pfxDeg (p + 1)) else rg30.set 23 1
        have hto33 : (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨L_valCA + 30, rg30, ct⟩ ⟨L_valCA + 33, rg33, ct⟩ := by
          cases hsa : slotAny p with
          | false =>
            simp only [hsa, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl] at hs30
            have hs31 := pstep_assign (w := w) (cat := ct) hB30 hlen30
              (by rw [hcodeLen]; decide) (codeAt_sym_valCA c 31 (by decide))
            simp only [eval_const] at hs31
            simpa only [rg33, hsa, Bool.false_eq_true, ↓reduceIte] using hs30.trans hs31
          | true =>
            simp only [hsa, ↓reduceIte, Nat.zero_lt_one] at hs30
            have hs32 := pstep_assign (w := w) (cat := ct) hB30 hlen30
              (by rw [hcodeLen]; decide) (codeAt_sym_valCA c 32 (by decide))
            have h30_24 : rg30.getD 24 0 = pfxDeg p := (h30_le25 24 (by omega)).trans h24P
            simp only [eval_add, eval_reg, eval_const, h30_24] at hs32
            have heq : pfxDeg p + 1 = pfxDeg (p + 1) := by simp [hpfxN, hsa]
            rw [heq] at hs32
            simpa only [rg33, hsa, ↓reduceIte] using hs30.trans hs32
        have hB33 : ∀ x ∈ rg33, x ≤ B := by
          dsimp only [rg33]; split_ifs
          · exact mem_set_le hB30 (by omega)
          · exact mem_set_le hB30 h1B
        have hlen33 : rg33.length = 30 := by dsimp only [rg33]; split_ifs <;> simp [hlen30]
        have h33_25 : rg33.getD 25 0 = p := by
          dsimp only [rg33]; split_ifs
          · simp [-List.getD_eq_getElem?_getD, List.getD_set_ne (show 24 ≠ 25 by decide),
              h30_le25 25 le_rfl, h25P]
          · simp [-List.getD_eq_getElem?_getD, List.getD_set_ne (show 23 ≠ 25 by decide),
              h30_le25 25 le_rfl, h25P]
        have hs33 := pstep_assign (w := w) (cat := ct) hB33 hlen33 (by rw [hcodeLen]; decide)
          (codeAt_sym_valCA c 33 (by decide))
        simp only [eval_add, eval_reg, eval_const, h33_25] at hs33
        let rgN := rg33.set 25 (p + 1)
        have hN_23 : rgN.getD 23 0 = (if ∃ q < p + 1, slotAny q = false then 1 else 0) := by
          rw [show rgN.getD 23 0 = rg33.getD 23 0 by
            simp [rgN, List.getD_eq_getElem?_getD]]
          cases hsa : slotAny p with
          | false =>
            have hex : ∃ q < p + 1, slotAny q = false := ⟨p, Nat.lt_succ_self p, hsa⟩
            rw [ite_eq_left_iff.mpr (fun h => absurd hex h)]
            dsimp only [rg33]; simp only [hsa, Bool.false_eq_true, ↓reduceIte]
            exact List.getD_set_self (by omega)
          | true =>
            have hiff : (∃ q < p + 1, slotAny q = false) ↔ (∃ q < p, slotAny q = false) := by
              rw [hseenN]; simp [hsa]
            rw [if_congr hiff rfl rfl]
            dsimp only [rg33]; simp only [hsa, ↓reduceIte]
            rw [List.getD_set_ne (show 24 ≠ 23 by decide), h30_le25 23 (by omega), h23P]
        have hN_24 : rgN.getD 24 0 = pfxDeg (p + 1) := by
          rw [show rgN.getD 24 0 = rg33.getD 24 0 by
            simp [rgN, List.getD_eq_getElem?_getD]]
          cases hsa : slotAny p with
          | false =>
            simp [-List.getD_eq_getElem?_getD, rg33, hsa, hpfxN,
              List.getD_set_ne (show 23 ≠ 24 by decide), h30_le25 24 (by omega), h24P]
          | true =>
            simp [rg33, hsa, List.getD_eq_getElem?_getD, hlen30]
        rcases ih (p + 1) rgN (by omega) (mem_set_le hB33 (by omega)) (by simp [rgN, hlen33])
            (fun i hi => by
              dsimp only [rgN, rg33]; split_ifs
              · simp [-List.getD_eq_getElem?_getD, List.getD_set_ne (show 25 ≠ i by omega),
                  List.getD_set_ne (show 24 ≠ i by omega), h30_le25 i (by omega), hle22 i hi]
              · simp [-List.getD_eq_getElem?_getD, List.getD_set_ne (show 25 ≠ i by omega),
                  List.getD_set_ne (show 23 ≠ i by omega), h30_le25 i (by omega), hle22 i hi])
            hN_23 hN_24 (by simp [rgN, List.getD_eq_getElem?_getD, hlen33]) with
          ⟨hAllP, rg34, htail, hB34, hlen34, h34_le, h34_24⟩ |
          ⟨hnAllP, rgR, htail, hBR, hlenR⟩
        · refine Or.inl ⟨fun q hpq hqm => ?_, rg34,
            ((((hs15.trans hs167).trans hrun30).trans hto33).trans hs33).trans htail,
            hB34, hlen34, h34_le, h34_24⟩
          rcases eq_or_lt_of_le hpq with rfl | hgt
          · exact hSlotOk_p
          · exact hAllP q (by omega) hqm
        · exact Or.inr ⟨fun h => hnAllP fun q h1 h2 => h q (by omega) h2, rgR,
            ((((hs15.trans hs167).trans hrun30).trans hto33).trans hs33).trans htail, hBR, hlenR⟩
      · refine Or.inr ⟨fun hall => ?_, rgR, (hs15.trans hs167).trans hrunR, hBR, hlenR⟩
        obtain ⟨h', _, h's, htr, hbad⟩ := hExBad
        have ⟨⟨huniq, hdep⟩, hpref⟩ := hall p le_rfl hpm
        rcases hbad with hseen | ⟨h'', hh'', h''t⟩ | hndep
        · have hsaf := hpref hseen
          have hsat : slotAny p = true := List.any_eq_true.mpr ⟨h', List.mem_range.mpr h's, htr⟩
          rw [hsaf] at hsat; cases hsat
        · have hmem1 : h'' ∈ (List.range s).filter fun x =>
              w.getD (offC + (g * m + p) * s + x) false :=
            List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), h''t⟩
          have hmem2 : h' ∈ (List.range s).filter fun x =>
              w.getD (offC + (g * m + p) * s + x) false :=
            List.mem_filter.mpr ⟨List.mem_range.mpr h's, htr⟩
          set fl := (List.range s).filter fun x => w.getD (offC + (g * m + p) * s + x) false
          cases hfl_eq : fl with
          | nil => rw [hfl_eq] at hmem1; cases hmem1
          | cons a rest =>
            cases rest with
            | nil =>
              rw [hfl_eq, List.mem_singleton] at hmem1 hmem2
              omega
            | cons b rest' =>
              rw [hfl_eq] at huniq; simp at huniq
        · exact hndep (hdep h' h's htr)
  rcases hploop m 0 r15 (Nat.zero_add m) hB15 hlen15
      (fun i hi => (h15_ne i (by omega)).trans (h14_ne i (by omega) (by omega)))
      (by simpa only [Nat.not_lt_zero, false_and, exists_false, ↓reduceIte] using
        (h15_ne 23 (by decide)).trans (h14_23 (by decide) (by decide)))
      (by simpa only [pfxDeg, List.range_zero, List.filter_nil, List.length_nil] using
        (h15_ne 24 (by decide)).trans (h14_24 (by decide)))
      (h15_25 (by decide)) with
    ⟨hAllSlots, rg34, hrun34, hB34, hlen34, h34_le22, h34_24⟩ |
    ⟨hnAllSlots, rgR, hrunR, hBR, hlenR⟩
  · have hpre34 := (hs123.trans hs14).trans hrun34
    have hdeg_le : pfxDeg m ≤ m := (List.length_filter_le ..).trans (by simp)
    have hs34 := pstep_assign (w := w) (cat := ct) hB34 hlen34 (by rw [hcodeLen]; decide)
      (codeAt_sym_valCA c 34 (by decide))
    simp only [eval_add, eval_reg, eval_const, h34_24] at hs34
    let r35 := rg34.set 25 (pfxDeg m + 1)
    have haloop : ∀ (remA a : ℕ) (rgA : List ℕ),
        a + remA = m + 1 → (∀ x ∈ rgA, x ≤ B) → rgA.length = 30 →
        (∀ i ≤ 22, rgA.getD i 0 = rgG.getD i 0) → rgA.getD 25 0 = a →
        ((∀ a', a ≤ a' → a' < m + 1 → w.getD (offA + g * (m + 1) + a') false = false) ∧
          ∃ rg38, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨L_valCA + 35, rgA, ct⟩ ⟨L_valCA + 38, rg38, ct⟩ ∧
            (∀ x ∈ rg38, x ≤ B) ∧ rg38.length = 30 ∧
            (∀ i ≤ 22, rg38.getD i 0 = rgG.getD i 0)) ∨
        ((¬ ∀ a', a ≤ a' → a' < m + 1 → w.getD (offA + g * (m + 1) + a') false = false) ∧
          ∃ rgR, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨L_valCA + 35, rgA, ct⟩ ⟨L_rej, rgR, ct⟩ ∧
            (∀ x ∈ rgR, x ≤ B) ∧ rgR.length = 30) := by
      intro remA
      induction remA with
      | zero =>
        intro a rgA ha hBA hlenA hle22 h25A
        obtain rfl : a = m + 1 := by omega
        have hSA : SetupRegs d s m n out rgA :=
          hSG.of_eq (k := 23) (by omega) (fun i hi => hle22 i (by omega))
        have hs35 := pstep_lt (w := w) (cat := ct) hBA hlenA (by rw [hcodeLen]; decide)
          (codeAt_sym_valCA c 35 (by decide))
        simp only [eval_reg, eval_add, eval_const, h25A, hSA.r2, Nat.lt_irrefl,
          ↓reduceIte] at hs35
        exact Or.inl ⟨fun a' h1 h2 => by omega, rgA, hs35, hBA, hlenA, hle22⟩
      | succ remA ihA =>
        intro a rgA ha hBA hlenA hle22 h25A
        have halt : a < m + 1 := by omega
        have hSA : SetupRegs d s m n out rgA :=
          hSG.of_eq (k := 23) (by omega) (fun i hi => hle22 i (by omega))
        have h22A : rgA.getD 22 0 = g := (hle22 22 le_rfl).trans h22G
        have hs35 := pstep_lt (w := w) (cat := ct) hBA hlenA (by rw [hcodeLen]; decide)
          (codeAt_sym_valCA c 35 (by decide))
        simp only [eval_reg, eval_add, eval_const, h25A, hSA.r2, halt, ↓reduceIte] at hs35
        have hltA : offA + g * (m + 1) + a < w.length := by
          rw [hlenW]; simp only [SymCircuitValueInstance.encodedLength, offA, offC, offL, offD]
          have := symCvp_mul_add_lt hg halt; omega
        have hs36 := pstep_inRead (w := w) (cat := ct) hBA hlenA (by rw [hcodeLen]; decide)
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
          have hs37 := pstep_assign (w := w) (cat := ct) hBA hlenA (by rw [hcodeLen]; decide)
            (codeAt_sym_valCA c 37 (by decide))
          simp only [eval_add, eval_reg, eval_const, h25A] at hs37
          let rgN := rgA.set 25 (a + 1)
          rcases ihA (a + 1) rgN (by omega) (mem_set_le hBA (by omega))
              (by simp [rgN, hlenA])
              (fun i hi => by
                simp [-List.getD_eq_getElem?_getD, rgN,
                  List.getD_set_ne (show 25 ≠ i by omega), hle22 i hi])
              (by simp [rgN, List.getD_eq_getElem?_getD, hlenA]) with
            ⟨hAllA, rg38, htail, hB38, hlen38, h38_le⟩ | ⟨hnAllA, rgR, htail, hBR, hlenR⟩
          · refine Or.inl ⟨fun a' haa' ha'm => ?_, rg38,
              ((hs35.trans hs36).trans hs37).trans htail, hB38, hlen38, h38_le⟩
            rcases eq_or_lt_of_le haa' with rfl | hgt
            · simp [List.getD_eq_getElem?_getD, hltA, hab]
            · exact hAllA a' (by omega) ha'm
          · exact Or.inr ⟨fun h => hnAllA fun a' h1 h2 => h a' (by omega) h2, rgR,
              ((hs35.trans hs36).trans hs37).trans htail, hBR, hlenR⟩
        | true =>
          simp only [hab] at hs36
          refine Or.inr ⟨fun h => ?_, rgA, hs35.trans hs36, hBA, hlenA⟩
          have := h a le_rfl halt
          simp [List.getD_eq_getElem?_getD, hltA, hab] at this
    rcases haloop (m - pfxDeg m) (pfxDeg m + 1) r35 (by omega)
        (mem_set_le hB34 (by omega)) (by simp [r35, hlen34])
        (fun i hi => by
          simp [-List.getD_eq_getElem?_getD, r35, List.getD_set_ne (show 25 ≠ i by omega),
            h34_le22 i hi])
        (by simp [r35, List.getD_eq_getElem?_getD, hlen34]) with
      ⟨hAcc, rg38, hrun38, hB38, hlen38, h38_le⟩ | ⟨hnAcc, rgR, hrunR, hBR, hlenR⟩
    · refine Or.inl ⟨?_, rg38, (hpre34.trans hs34).trans hrun38, hB38, hlen38, h38_le⟩
      simp only [ValidCAAt, hnis, ↓reduceIte]
      refine ⟨fun p hp => (hAllSlots p (Nat.zero_le _) hp).1.1,
        fun p hp ⟨h, hh, htr⟩ => ?_,
        fun p hp => (hAllSlots p (Nat.zero_le _) hp).1.2,
        fun a ha hgt => hAcc a (by change pfxDeg m < a at hgt; omega) ha⟩
      by_contra hnone
      have hsaf : slotAny p = false := by
        cases hsa : slotAny p with
        | false => rfl
        | true =>
          obtain ⟨h0, hh0, ht0⟩ := List.any_eq_true.mp hsa
          exact absurd ⟨h0, List.mem_range.mp hh0, ht0⟩ hnone
      have hnextf := (hAllSlots (p + 1) (Nat.zero_le _) hp).2 ⟨p, Nat.lt_succ_self p, hsaf⟩
      have hnextt : slotAny (p + 1) = true :=
        List.any_eq_true.mpr ⟨h, List.mem_range.mpr hh, htr⟩
      rw [hnextf] at hnextt; cases hnextt
    · refine Or.inr ⟨fun hV => hnAcc fun a h1 h2 => ?_, rgR,
        (hpre34.trans hs34).trans hrunR, hBR, hlenR⟩
      simp only [ValidCAAt, hnis, ↓reduceIte] at hV
      exact hV.2.2.2 a h2 (by change pfxDeg m < a; omega)
  · refine Or.inr ⟨fun hV => hnAllSlots fun q _ hqm => ?_, rgR,
      (hs123.trans hs14).trans hrunR, hBR, hlenR⟩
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
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  let offD := d + s + m + n + out + 5
  let offL := offD + s * d
  let offC := offL + s * (n + 2)
  let offA := offC + s * m * s
  have hbody : ∀ g < s, ∀ rgG ct,
      (∀ x ∈ rgG, x ≤ B) → rgG.length = 30 → rgG.getD 22 0 = g → SetupRegs d s m n out rgG →
      (ValidCAAt w d s m n out g ∧ ∃ rg1,
          (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨L_valCA + 2, rgG, ct⟩ ⟨L_valCA + 38, rg1, ct⟩ ∧
          (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧ (∀ i ≤ 22, rg1.getD i 0 = rgG.getD i 0)) ∨
      (¬ ValidCAAt w d s m n out g ∧ ∃ rg1,
          (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ⟨L_valCA + 2, rgG, ct⟩ ⟨L_rej, rg1, ct⟩ ∧
          (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30) := by
    intro g hg rgG ct hBG hlenG h22G hSG
    have hleafBranch : (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
        ⟨L_valCA + 2, rgG, ct⟩ ⟨L_valCA + 4, rgG, ct⟩ →
        (d = 0 ∨ w.getD (offD + g * d) false = false) →
        (ValidCAAt w d s m n out g ∧ ∃ rg1,
            (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
              ⟨L_valCA + 2, rgG, ct⟩ ⟨L_valCA + 38, rg1, ct⟩ ∧
            (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧ (∀ i ≤ 22, rg1.getD i 0 = rgG.getD i 0)) ∨
        (¬ ValidCAAt w d s m n out g ∧ ∃ rg1,
            (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
              ⟨L_valCA + 2, rgG, ct⟩ ⟨L_rej, rg1, ct⟩ ∧
            (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30) := fun hto4 his => by
      have hVeq : ValidCAAt w d s m n out g ↔
          (∀ idx < m * s, w.getD (offC + g * m * s + idx) false = false) ∧
          (∀ a < m + 1, w.getD (offA + g * (m + 1) + a) false = false) := by
        dsimp only [ValidCAAt]
        rw [ite_eq_left_iff.mpr (fun h => absurd his h)]
        refine and_congr ?_ Iff.rfl
        constructor
        · intro h0 idx hidx
          have hspos : 0 < s := by omega
          have hmpos : 0 < m := by
            by_contra h; have : m = 0 := by omega
            simp [this] at hidx
          have hp : idx / s < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
          have hh : idx % s < s := Nat.mod_lt _ hspos
          have heq : offC + (g * m + idx / s) * s + idx % s = offC + g * m * s + idx := by
            have := Nat.div_add_mod idx s; rw [Nat.mul_comm] at this; ring_nf; omega
          rw [← heq]; exact h0 _ hp _ hh
        · intro h0 p hp h hh
          have hidx : p * s + h < m * s := by nlinarith
          have heq : offC + (g * m + p) * s + h = offC + g * m * s + (p * s + h) := by ring
          rw [heq]; exact h0 _ hidx
      have hzeroLoop : ∀ {l0 lExit bnd base : ℕ} {bndE addrE : Expr},
          l0 ≤ L_codeLen → l0 + 1 ≤ L_codeLen → l0 + 2 ≤ L_codeLen → l0 + 3 ≤ L_codeLen →
          (symCvpProgram c).instr l0 = .assign 23 (const 0) (l0 + 1) →
          (symCvpProgram c).instr (l0 + 1) = .lt (reg 23) bndE (l0 + 2) lExit →
          (symCvpProgram c).instr (l0 + 2) = .inRead addrE L_rej (l0 + 3) L_rej →
          (symCvpProgram c).instr (l0 + 3) = .assign 23 (add (reg 23) (const 1)) (l0 + 1) →
          bnd ≤ B → (∀ i < bnd, base + i < w.length) →
          (∀ rg, SetupRegs d s m n out rg → rg.getD 22 0 = g → bndE.eval rg = bnd) →
          (∀ rg i, SetupRegs d s m n out rg → rg.getD 22 0 = g → rg.getD 23 0 = i →
            addrE.eval rg = base + i) →
          ∀ rg0, (∀ x ∈ rg0, x ≤ B) → rg0.length = 30 →
            SetupRegs d s m n out rg0 → rg0.getD 22 0 = g →
          ((∀ i < bnd, w.getD (base + i) false = false) ∧ ∃ rg1,
              (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
                ⟨l0, rg0, ct⟩ ⟨lExit, rg1, ct⟩ ∧
              (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧ (∀ i < 23, rg1.getD i 0 = rg0.getD i 0)) ∨
          ((¬ ∀ i < bnd, w.getD (base + i) false = false) ∧ ∃ rgR,
              (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
                ⟨l0, rg0, ct⟩ ⟨L_rej, rgR, ct⟩ ∧
              (∀ x ∈ rgR, x ≤ B) ∧ rgR.length = 30) := by
        intro l0 lExit bnd base bndE addrE hl0 hl1 hl2 hl3 hi0 hi1 hi2 hi3 hbB hltA hbEv haEv
          rg0 hB0 hlen0 hS0 h220
        exact preaches_forLoop_or_rej (P := symCvpProgram c) (w := w) (B := B)
          (lInit := l0) (lHead := l0 + 1) (lBody := l0 + 2) (lInc := l0 + 3) (lExit := lExit)
          (lRej := L_rej) (idxReg := 23) (bound := bnd) (boundE := bndE)
          (hcodeLen.symm ▸ hl0) (hcodeLen.symm ▸ hl1) (hcodeLen.symm ▸ hl3) hi0 hi1 hi3
          (by simp [symCvpProgram]) hbB (fun rg => SetupRegs d s m n out rg ∧ rg.getD 22 0 = g)
          (fun _ _ heq ⟨h1, h2⟩ => ⟨h1.of_eq (by omega) heq, (heq 22 (by omega)).trans h2⟩)
          (fun rg ⟨h1, h2⟩ => hbEv rg h1 h2) (fun i => w.getD (base + i) false = false)
          (fun i hi rgI ctI hBI hlenI h23I ⟨hSI, h22I⟩ => by
            have hltW := hltA i hi
            have hs := pstep_inRead (w := w) (cat := ctI) hBI hlenI (hcodeLen.symm ▸ hl2) hi2
            rw [haEv rgI i hSI h22I h23I, List.getElem?_eq_getElem hltW] at hs
            cases hb : w[base + i]'hltW with
            | false =>
              simp only [hb] at hs
              exact Or.inl ⟨by simp [List.getD_eq_getElem?_getD, hltW, hb], rgI, hs, hBI, hlenI,
                fun _ _ => rfl⟩
            | true =>
              simp only [hb] at hs
              exact Or.inr ⟨by simp [List.getD_eq_getElem?_getD, hltW, hb], rgI, hs, hBI, hlenI⟩)
          rg0 ct hB0 hlen0 ⟨hS0, h220⟩
      rcases hzeroLoop (l0 := L_valCA + 4) (lExit := L_valCA + 8) (bnd := m * s)
          (base := offC + g * m * s) (by decide) (by decide) (by decide) (by decide)
          (codeAt_sym_valCA c 4 (by decide)) (codeAt_sym_valCA c 5 (by decide))
          (codeAt_sym_valCA c 6 (by decide)) (codeAt_sym_valCA c 7 (by decide)) hmsB
          (fun idx hidx => by
            rw [hlenW]; simp only [SymCircuitValueInstance.encodedLength, offC, offL, offD]
            have : g * (m * s) + idx < s * (m * s) := symCvp_mul_add_lt hg hidx; linarith)
          (fun rg h1 _ => by simp only [eval_mul, eval_reg, h1.r2, h1.r1])
          (fun rg i h1 h22 h23 => by
            simp only [eval_add, eval_mul, eval_reg, h1.r7, h22, h1.r2, h1.r1, h23, offC, offL,
              offD])
          rgG hBG hlenG hSG h22G with
        ⟨hCh0, rg8, hrun8, hB8, hlen8, hreg8⟩ | ⟨hnCh0, rgR, hrunR, hBR, hlenR⟩
      · rcases hzeroLoop (l0 := L_valCA + 8) (lExit := L_valCA + 38) (bnd := m + 1)
            (base := offA + g * (m + 1)) (by decide) (by decide) (by decide) (by decide)
            (codeAt_sym_valCA c 8 (by decide)) (codeAt_sym_valCA c 9 (by decide))
            (codeAt_sym_valCA c 10 (by decide)) (codeAt_sym_valCA c 11 (by decide)) hm1B
            (fun a ha => by
              rw [hlenW]; simp only [SymCircuitValueInstance.encodedLength, offA, offC, offL, offD]
              have := symCvp_mul_add_lt hg ha; omega)
            (fun rg h1 _ => by simp only [eval_add, eval_reg, eval_const, h1.r2])
            (fun rg a h1 h22 h23 => by
              simp only [eval_add, eval_mul, eval_reg, eval_const, h1.r8, h22, h1.r2, h23, offA,
                offC, offL, offD])
            rg8 hB8 hlen8 (hSG.of_eq (by omega) hreg8) ((hreg8 22 (by omega)).trans h22G) with
          ⟨hAcc0, rgE, hrunE, hBE, hlenE, hregE⟩ | ⟨hnAcc0, rgR, hrunR, hBR, hlenR⟩
        · exact Or.inl ⟨hVeq.mpr ⟨hCh0, hAcc0⟩, rgE, (hto4.trans hrun8).trans hrunE, hBE, hlenE,
            fun i hi => (hregE i (by omega)).trans (hreg8 i (by omega))⟩
        · exact Or.inr ⟨fun h => hnAcc0 (hVeq.mp h).2, rgR, (hto4.trans hrun8).trans hrunR, hBR,
            hlenR⟩
      · exact Or.inr ⟨fun h => hnCh0 (hVeq.mp h).1, rgR, hto4.trans hrunR, hBR, hlenR⟩
    rcases symCvp_branch_isLeaf c hlenW hg (by decide) (by decide)
        (codeAt_sym_valCA c 2 (by decide)) (codeAt_sym_valCA c 3 (by decide))
        rgG ct hBG hlenG hSG h22G with ⟨his, hto4⟩ | ⟨hnis, hpre12⟩
    · exact hleafBranch hto4 his
    · rcases reaches_valCA_internal c hlenW hdB hsB hm1B hg hnis rgG ct hBG hlenG h22G hSG with
        ⟨hOk, rg38, hrun38, hB38, hlen38, hle38⟩ | ⟨hnOk, rgR, hrunR, hBR, hlenR⟩
      · exact Or.inl ⟨hOk, rg38, hpre12.trans hrun38, hB38, hlen38, hle38⟩
      · exact Or.inr ⟨hnOk, rgR, hpre12.trans hrunR, hBR, hlenR⟩
  rcases preaches_forLoop_or_rej (P := symCvpProgram c) (w := w) (B := B)
      (lInit := L_valCA) (lHead := L_valCA + 1) (lBody := L_valCA + 2)
      (lInc := L_valCA + 38) (lExit := L_kSetup) (lRej := L_rej) (idxReg := 22) (bound := s)
      (boundE := reg 1) (by rw [hcodeLen]; decide) (by rw [hcodeLen]; decide)
      (by rw [hcodeLen]; decide) (codeAt_sym_valCA c 0 (by decide))
      (codeAt_sym_valCA c 1 (by decide)) (codeAt_sym_valCA c 38 (by decide))
      (by simp [symCvpProgram]) hsB (SetupRegs d s m n out)
      (fun _ _ heq h => h.of_eq (by omega) heq) (fun _ h => h.r1)
      (ValidCAAt w d s m n out) hbody rg cat hB hlen hS with
    ⟨hAll, rg', hrun, hB', hlen', hreg'⟩ | ⟨hnAll, rg', hrun, hB', hlen'⟩
  · exact Or.inl ⟨hAll, rg', hrun, hB', hlen', hS.of_eq (by omega) hreg'⟩
  · exact Or.inr ⟨hnAll, rg', hrun, hB', hlen'⟩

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
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  have h1B : 1 ≤ B := by omega
  have h2B : 2 ≤ B :=
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le _))).trans h2kB
  obtain ⟨hs01, hB2, hlen2, h2_ne, h2_11, h2_12⟩ := symCvp_assign_pair c (cat := cat)
    (v₁ := 1) (v₂ := 2) hB hlen (by decide) (by decide)
    (codeAt_sym_kSetup c 0 (by decide)) (codeAt_sym_kSetup c 1 (by decide)) rfl h1B rfl h2B
  let r2 := (rg.set 11 1).set 12 2
  have hloop : ∀ (rem j : ℕ) (rgJ : List ℕ),
      j + rem = Nat.log 2 m → (∀ x ∈ rgJ, x ≤ B) → rgJ.length = 30 →
      SetupRegs d s m n out rgJ → rgJ.getD 11 0 = j + 1 → rgJ.getD 12 0 = 2 ^ (j + 1) →
      ∃ rg', (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ⟨L_kSetup + 2, rgJ, cat⟩ ⟨L_driver, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧ SetupRegs d s m n out rg' ∧
        rg'.getD 11 0 = Nat.log 2 m + 1 ∧ rg'.getD 12 0 = 2 ^ (Nat.log 2 m + 1) := by
    intro rem
    induction rem with
    | zero =>
      intro j rgJ hj hBJ hlenJ hSJ h11 h12
      obtain rfl : j = Nat.log 2 m := by omega
      have hs2 := pstep_lt (w := w) (cat := cat) hBJ hlenJ (by rw [hcodeLen]; decide)
        (codeAt_sym_kSetup c 2 (by decide))
      have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
      simp only [eval_reg, hSJ.r2, h12, hlt, ↓reduceIte] at hs2
      exact ⟨rgJ, hs2, hBJ, hlenJ, hSJ, h11, h12⟩
    | succ rem ih =>
      intro j rgJ hj hBJ hlenJ hSJ h11 h12
      have hpos : 0 < Nat.log 2 m := by omega
      have hmne : m ≠ 0 := by rintro rfl; simp at hpos
      have hle : 2 ^ (j + 1) ≤ m :=
        (Nat.pow_le_pow_right (by decide) (by omega : j + 1 ≤ Nat.log 2 m)).trans
          (Nat.pow_log_le_self 2 hmne)
      have hnlt : ¬ m < 2 ^ (j + 1) := by omega
      have hs2 := pstep_lt (w := w) (cat := cat) hBJ hlenJ (by rw [hcodeLen]; decide)
        (codeAt_sym_kSetup c 2 (by decide))
      simp only [eval_reg, hSJ.r2, h12, hnlt, ↓reduceIte] at hs2
      have h2j2B : 2 ^ (j + 2) ≤ B :=
        (Nat.pow_le_pow_right (by decide) (by omega : j + 2 ≤ Nat.log 2 m + 1)).trans h2kB
      obtain ⟨hs34, hB4, hlen4, h4_ne, h4_11, h4_12⟩ := symCvp_assign_pair c (cat := cat)
        (v₁ := j + 2) (v₂ := 2 ^ (j + 2)) hBJ hlenJ (by decide) (by decide)
        (codeAt_sym_kSetup c 3 (by decide)) (codeAt_sym_kSetup c 4 (by decide))
        (by simp only [eval_add, eval_reg, eval_const, h11]) (by omega)
        (by simp only [eval_mul, eval_const, eval_reg, List.getD_set_ne (show 11 ≠ 12 by decide),
              h12, ← pow_succ']) h2j2B
      let r4 := (rgJ.set 11 (j + 2)).set 12 (2 ^ (j + 2))
      obtain ⟨rg', htail, hB', hlen', hS', h11', h12'⟩ :=
        ih (j + 1) r4 (by omega) hB4 hlen4
          (hSJ.of_eq (k := 11) le_rfl fun i hi => h4_ne i (by omega) (by omega))
          (h4_11 (by decide) (by decide)) (h4_12 (by decide))
      exact ⟨rg', (hs2.trans hs34).trans htail, hB', hlen', hS', h11', h12'⟩
  obtain ⟨rg', htail, hB', hlen', hS', h11', h12'⟩ :=
    hloop (Nat.log 2 m) 0 r2 (Nat.zero_add _) hB2 hlen2
      (hS.of_eq (k := 11) le_rfl fun i hi => h2_ne i (by omega) (by omega))
      (h2_11 (by decide) (by decide)) (h2_12 (by decide))
  exact ⟨rg', hs01.trans htail, hB', hlen', hS', h11', h12'⟩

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
    (hlInit : lInit ≤ L_codeLen) (hlHead : lInit + 1 ≤ L_codeLen) (hlInc : lInc ≤ L_codeLen)
    (hInit : (symCvpProgram c).instr lInit = .assign 22 (const 0) (lInit + 1))
    (hHead : (symCvpProgram c).instr (lInit + 1) = .lt (reg 22) (reg 1) (lInit + 2) lExit)
    (hInc : (symCvpProgram c).instr lInc = .assign 22 (add (reg 22) (const 1)) (lInit + 1))
    (Rel : ℕ → List Bool → List Bool → Prop)
    (hRel_done : ∀ ct, flatBitCount I.circuit.maxDepth I.circuit.numGates
      (Nat.log 2 I.circuit.maxFanIn + 1) ≤ ct.length → Rel I.circuit.numGates ct ct)
    (hbody : ∀ g < I.circuit.numGates, ∀ rgG ct,
      (∀ x ∈ rgG, x ≤ B) → rgG.length = 30 → rgG.getD 22 0 = g →
      EvalRegs I rgG → rgG.getD 19 0 = L → rgG.getD 20 0 = (if sgn then 1 else 0) →
      flatBitCount I.circuit.maxDepth I.circuit.numGates
        (Nat.log 2 I.circuit.maxFanIn + 1) ≤ ct.length →
      ∃ rg1 ct1,
        (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨lInit + 2, rgG, ct⟩ ⟨lInc, rg1, ct1⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧
        (∀ i ≤ 22, rg1.getD i 0 = rgG.getD i 0) ∧
        flatBitCount I.circuit.maxDepth I.circuit.numGates
          (Nat.log 2 I.circuit.maxFanIn + 1) ≤ ct1.length ∧
        (∀ ct', Rel (g + 1) ct1 ct' → Rel g ct ct'))
    (rg : List ℕ) (cat : List Bool) (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30)
    (hE : EvalRegs I rg) (h19 : rg.getD 19 0 = L) (h20 : rg.getD 20 0 = if sgn then 1 else 0)
    (hclen : flatBitCount I.circuit.maxDepth I.circuit.numGates
      (Nat.log 2 I.circuit.maxFanIn + 1) ≤ cat.length) :
    ∃ rg' cat',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lInit, rg, cat⟩ ⟨lExit, rg', cat'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
      (∀ i < 22, rg'.getD i 0 = rg.getD i 0) ∧
      flatBitCount I.circuit.maxDepth I.circuit.numGates
        (Nat.log 2 I.circuit.maxFanIn + 1) ≤ cat'.length ∧
      Rel 0 cat cat' := by
  have hcodeLen := symCvpProgram_code_length c
  exact preaches_forLoop_init (P := symCvpProgram c) (w := I.encode) (B := B)
    (lInit := lInit) (lHead := lInit + 1) (lBody := lInit + 2) (lInc := lInc) (lExit := lExit)
    (idxReg := 22) (bound := I.circuit.numGates) (boundE := reg 1)
    (hcodeLen.symm ▸ hlInit) (hcodeLen.symm ▸ hlHead) (hcodeLen.symm ▸ hlInc)
    hInit hHead hInc (by simp [symCvpProgram]) hsB
    (GateLoopInv I L sgn)
    (fun _ _ heq ⟨hE_, h19_, h20_⟩ =>
      ⟨hE_.of_eq (by omega) heq, (heq 19 (by omega)).trans h19_, (heq 20 (by omega)).trans h20_⟩)
    (fun _ ⟨hE_, _, _⟩ => hE_.setup.r1)
    (fun ct => flatBitCount I.circuit.maxDepth I.circuit.numGates
      (Nat.log 2 I.circuit.maxFanIn + 1) ≤ ct.length)
    Rel hRel_done
    (fun g hg rgG ct hBG hlenG h22G ⟨hEG, h19G, h20G⟩ hCG =>
      hbody g hg rgG ct hBG hlenG h22G hEG h19G h20G hCG)
    rg cat hB hlen ⟨hE, h19, h20⟩ hclen

/-- Active internal-gate guard (`2..4`) shared by `bumpTbl`, `addChildSums`, and `accumLookup`:
jumps to `base + 5` iff `1 ≤ gateDepth g ∧ gateDepth g ≤ L`, else jumps to `lSkip`. -/
private theorem reaches_activeGateGuard (c : ℕ) (I : SymCircuitValueInstance)
    {B base lSkip L g : ℕ} (hcode0 : (symCvpProgram c).instr (base + 2) =
      .inRead (add (reg 5) (mul (reg 22) (reg 0))) (base + 3) lSkip lSkip)
    (hcode1 : (symCvpProgram c).instr (base + 3) = .lt (reg 19) (reg 0) (base + 4) (base + 5))
    (hcode2 : (symCvpProgram c).instr (base + 4) =
      .inRead (add (add (reg 5) (mul (reg 22) (reg 0))) (reg 19)) lSkip (base + 5) lSkip)
    (hbase : base + 4 ≤ L_codeLen) (hLpos : 1 ≤ L) (hLle : L ≤ I.circuit.maxDepth)
    (hg : g < I.circuit.numGates) (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hE : EvalRegs I rg)
    (h19 : rg.getD 19 0 = L) (h22 : rg.getD 22 0 = g) :
    (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
      ⟨base + 2, rg, cat⟩
      ⟨if 1 ≤ I.circuit.gateDepth ⟨g, hg⟩ ∧ I.circuit.gateDepth ⟨g, hg⟩ ≤ L
        then base + 5 else lSkip, rg, cat⟩ := by
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  have hs2 := pstep_inRead (w := I.encode) (cat := cat) hB hlen (by rw [hcodeLen]; omega) hcode0
  have hd0 := I.getElem?_encode_depth hg (show 0 < I.circuit.maxDepth by omega)
  simp only [Nat.add_zero] at hd0
  simp only [eval_add, eval_mul, eval_reg, hE.setup.r5, h22, hE.setup.r0, hd0] at hs2
  by_cases hg1 : 1 ≤ I.circuit.gateDepth ⟨g, hg⟩
  · have hpos : decide (0 < I.circuit.gateDepth ⟨g, hg⟩) = true := by simp; omega
    simp only [hpos] at hs2
    have hs3 := pstep_lt (w := I.encode) (cat := cat) hB hlen (by rw [hcodeLen]; omega) hcode1
    simp only [eval_reg, h19, hE.setup.r0] at hs3
    by_cases hLd : L < I.circuit.maxDepth
    · simp only [hLd, ↓reduceIte] at hs3
      have hs4 := pstep_inRead (w := I.encode) (cat := cat) hB hlen (by rw [hcodeLen]; omega) hcode2
      have hdL := I.getElem?_encode_depth hg hLd
      simp only [eval_add, eval_mul, eval_reg, hE.setup.r5, h22, hE.setup.r0, h19, hdL] at hs4
      by_cases hgle : I.circuit.gateDepth ⟨g, hg⟩ ≤ L
      · have hf : decide (L < I.circuit.gateDepth ⟨g, hg⟩) = false := by simp; omega
        simp only [hf] at hs4
        simpa [hg1, hgle] using (hs2.trans hs3).trans hs4
      · have ht : decide (L < I.circuit.gateDepth ⟨g, hg⟩) = true := by simp; omega
        simp only [ht] at hs4
        simpa [hg1, hgle] using (hs2.trans hs3).trans hs4
    · obtain rfl : L = I.circuit.maxDepth := by omega
      have hgle : I.circuit.gateDepth ⟨g, hg⟩ ≤ I.circuit.maxDepth := I.circuit.gateDepth_le _
      simp only [Nat.lt_irrefl, ↓reduceIte] at hs3
      simpa [hg1, hgle] using hs2.trans hs3
  · have hf : decide (0 < I.circuit.gateDepth ⟨g, hg⟩) = false := by simp; omega
    simp only [hf] at hs2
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
  let m := I.circuit.maxFanIn
  let n := I.circuit.numInputs
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  have hrip : (symCvpProgram c).CodeAt (L_apply + 12)
      (symRippleBlock (L_apply + 12) (L_apply + 11) (reg 19) (reg 22) (const 0)) := by
    have h1 := codeAt_append_left (codeAt_sym_apply c)
    have h2 := codeAt_append_right h1
    simpa only [applyLeavesBlock, List.length_cons, List.length_nil] using h2
  let LoopInv := GateLoopInv I L sgn
  let CatOk (ct : List Bool) : Prop := flatBitCount d s k ≤ ct.length
  let GRel (g0 : ℕ) (ct ct' : List Bool) : Prop :=
    ct'.length = ct.length ∧
      (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
        (decodeBanks d s k ct').out ℓ' g' =
          (decodeBanks d s k ct).out ℓ' g' +
            if ℓ'.val = L ∧ g0 ≤ g'.val ∧ I.circuit.gateDepth g' = 0 then
              signedOne sgn * BitString.bitVal (ZMod (2 ^ k)) ((I.circuit.leafSpec g').eval I.input)
            else 0) ∧
      (decodeBanks d s k ct').sum = (decodeBanks d s k ct).sum ∧
      (decodeBanks d s k ct').tbl = (decodeBanks d s k ct).tbl ∧
      (∀ idx, flatBitCount d s k ≤ idx → ct'.getD idx false = ct.getD idx false)
  have hrip_once : ∀ (g : ℕ) (hg : g < s) (rgR : List ℕ) (ctR : List Bool),
      (∀ x ∈ rgR, x ≤ B) → rgR.length = 30 → LoopInv rgR → rgR.getD 22 0 = g → CatOk ctR →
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
    obtain ⟨hs6, hB6, hlen6, h6_ne, h6_29⟩ := symCvp_assign_step c (cat := ctR) hBR hlenR
      (by decide) (codeAt_sym_apply c 6 (by decide)) rfl (Nat.zero_le _)
    let rg6 := rgR.set 29 0
    have h6_lt29 : ∀ i < 29, rg6.getD i 0 = rgR.getD i 0 := fun i hi => h6_ne i (by omega)
    obtain ⟨rg1, ct1, hrunR, hB1, hlen1, hreg1, hcl1, hcell1, hoth1⟩ :=
      reaches_symRippleBlock hrip (by rw [hcodeLen]; decide) rfl
        (slot := 0) (Nat.lt_succ_of_le hL) hg (Nat.zero_lt_succ _) hkB sgn
        (fun _ _ _ _ _ => trivial)
        (fun a => a.getD 19 0 = L ∧ a.getD 22 0 = g)
        (fun _ _ heq ⟨h1, h2⟩ => ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2⟩)
        (fun _ ⟨h1, h2⟩ => ⟨h1, h2, rfl⟩) k 0 rg6 ctR (Nat.zero_add k) hB6 hlen6
        (by rw [h6_lt29 1 (by omega), hER.setup.r1]) (by rw [h6_lt29 11 (by omega), hER.r11])
        (by rw [h6_lt29 12 (by omega), hER.r12]) (by rw [h6_lt29 20 (by omega), h20R])
        (h6_29 (by decide))
        ⟨by rw [h6_lt29 19 (by omega), h19R], by rw [h6_lt29 22 (by omega), h22R]⟩ hCR
    have hcell_ne : ∀ (ℓ' : Fin (d + 1)) (g' : Fin s) (slot' : ℕ), slot' < 2 ^ k + 2 →
        (ℓ'.val, g'.val, slot') ≠ (L, g, 0) →
        cellBits s k ct1 ℓ'.val g'.val slot' = cellBits s k ctR ℓ'.val g'.val slot' := by
      intro ℓ' g' slot' hslot' hne
      funext b
      exact hoth1 _ fun b' hb' heq => by
        obtain ⟨h1, h2, h3, _⟩ := bankBitAddr_inj g'.isLt hslot' b.isLt hg
          (Nat.zero_lt_succ _) hb' heq
        exact hne (by simp [h1, h2, h3])
    refine ⟨rg1, ct1, hs6.trans hrunR, hB1, hlen1,
      fun i hi => (hreg1 i hi).trans (h6_lt29 i hi), hcl1, fun ℓ' g' => ?_, ?_, ?_, fun idx hidx =>
        hoth1 idx fun b hb heq => by
          have hlt := bankBitAddr_lt (d := d) (Nat.lt_succ_of_le hL) hg (Nat.zero_lt_succ _) hb
          exact absurd (heq ▸ hlt) (not_lt_of_ge hidx)⟩
    · by_cases hlg : ℓ'.val = L ∧ g'.val = g
      · rcases hlg with ⟨hℓe, hge⟩
        rw [decodeBanks_out_eq, decodeBanks_out_eq]
        simp only [hℓe, hge, and_self, ↓reduceIte]
        dsimp only [d, s, k]
        rw [hcell1]
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte, ofBits_rippleSubBit, pow_zero, signedOne_false,
            sub_eq_add_neg]; rfl
        · simp only [↓reduceIte, ofBits_rippleAddBit, pow_zero, signedOne_true]; rfl
      · simp only [decodeBanks_out_eq, hlg, ↓reduceIte, add_zero]
        rw [hcell_ne ℓ' g' 0 (Nat.zero_lt_succ _)
          (fun h => hlg ⟨by simpa using congrArg Prod.fst h,
            by simpa using congrArg (fun p => p.2.1) h⟩)]
    · funext ℓ' g'; simp only [decodeBanks_sum_eq]
      rw [hcell_ne ℓ' g' 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)) (by intro h; simp at h)]
    · funext ℓ' g' y; simp only [decodeBanks_tbl_eq]
      have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
      have hy : y.val < 2 ^ k := ZMod.val_lt y
      rw [hcell_ne ℓ' g' (2 + y.val) (by omega) (by intro h; simp at h)]
  obtain ⟨rg', cat', hrun, hB', hlen', hreg', _, hcl', hout', hsum', htbl', hoth'⟩ :=
    symCvp_gateForLoop c I hsB sgn (lInit := L_apply) (lInc := L_apply + 19) (lExit := L_applyExit)
      (by decide) (by decide) (by decide) (codeAt_sym_apply c 0 (by decide))
      (codeAt_sym_apply c 1 (by decide)) (codeAt_sym_apply c 19 (by decide)) GRel
      (fun ct _ =>
        ⟨rfl, fun _ g' => by simp [show ¬ I.circuit.numGates ≤ g'.val from not_le.mpr g'.isLt],
          rfl, rfl, fun _ _ => rfl⟩)
      (fun g hg rgG ct hBG hlenG h22G hEG h19G h20G hCG => by
        -- Guard 2..3: check `gateDepth g = 0`
        have hs2 := pstep_lt (w := I.encode) (cat := ct) hBG hlenG (by rw [hcodeLen]; decide)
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
            have hs3 := pstep_inRead (w := I.encode) (cat := ct) hBG hlenG
              (by rw [hcodeLen]; decide)
              (codeAt_sym_apply c 3 (by decide))
            have hge := I.getElem?_encode_depth hg h0d
            simp only [Nat.add_zero] at hge
            simp only [eval_add, eval_mul, eval_reg, hEG.setup.r5, h22G, hEG.setup.r0, hge] at hs3
            by_cases hg0 : I.circuit.gateDepth ⟨g, hg⟩ = 0
            · simpa [hg0] using hs2.trans hs3
            · have hp : decide (0 < I.circuit.gateDepth ⟨g, hg⟩) = true := by simp; omega
              simpa [hg0, hp] using hs2.trans hs3
        by_cases hg0 : I.circuit.gateDepth ⟨g, hg⟩ = 0
        · simp only [hg0, ↓reduceIte] at hstep_g0
          have hs4 := pstep_inRead (w := I.encode) (cat := ct) hBG hlenG (by rw [hcodeLen]; decide)
            (codeAt_sym_apply c 4 (by decide))
          have hlf1 := I.getElem?_encode_leaf hg (show 1 < n + 2 by omega)
          simp only [eval_add, eval_mul, eval_reg, eval_const, hEG.setup.r6, h22G, hEG.setup.r3,
            hlf1, hg0, ↓reduceIte] at hs4
          cases hls : I.circuit.leafSpec ⟨g, hg⟩ with
          | const b =>
            cases b with
            | true =>
              simp only [hls, SymCircuitValueInstance.leafCode, decide_true] at hs4
              have hs5 := pstep_assign (w := I.encode) (cat := ct) hBG hlenG
                (by rw [hcodeLen]; decide) (codeAt_sym_apply c 5 (by decide))
              simp only [eval_reg, hEG.setup.r3] at hs5
              let rg5 := rgG.set 23 n
              have h5_lt23 : ∀ i < 23, rg5.getD i 0 = rgG.getD i 0 := fun i hi => by
                simp [rg5, List.getD_eq_getElem?_getD,
                  List.getElem?_set_ne (show 23 ≠ i by omega)]
              obtain ⟨rg11, ct1, hrip1, hB11, hlen11, hreg11, hcl1, hout1, hsum1, htbl1, hoth1⟩ :=
                hrip_once g hg rg5 ct (mem_set_le hBG (show n ≤ B by dsimp only [n]; omega))
                  (by simp [rg5, hlenG])
                  ⟨hEG.of_eq (k := 23) (by omega) (fun i hi => h5_lt23 i (by omega)),
                   (h5_lt23 19 (by omega)).trans h19G, (h5_lt23 20 (by omega)).trans h20G⟩
                  ((h5_lt23 22 (by omega)).trans h22G) hCG
              have h11_23 : rg11.getD 23 0 = n := by
                rw [hreg11 23 (by omega)]
                exact List.getD_set_self (by omega)
              have hs11 := pstep_assign (w := I.encode) (cat := ct1) hB11 hlen11
                (by rw [hcodeLen]; decide) (codeAt_sym_apply c 11 (by decide))
              simp only [eval_add, eval_reg, eval_const, h11_23] at hs11
              let rg8 := rg11.set 23 (n + 1)
              have hB8 : ∀ x ∈ rg8, x ≤ B := mem_set_le hB11 hn1B
              have hlen8 : rg8.length = 30 := by simp [rg8, hlen11]
              have hs8 := pstep_lt (w := I.encode) (cat := ct1) hB8 hlen8
                (by rw [hcodeLen]; decide) (codeAt_sym_apply c 8 (by decide))
              have h8_3 : rg8.getD 3 0 = n := by
                rw [List.getD_set_ne (show 23 ≠ 3 by decide), hreg11 3 (by omega),
                  h5_lt23 3 (by omega), hEG.setup.r3]
              have h8_23 : rg8.getD 23 0 = n + 1 := by
                simp [rg8, List.getD_eq_getElem?_getD, hlen11]
              simp only [eval_reg, h8_23, h8_3, show ¬ n + 1 < n by omega, ↓reduceIte] at hs8
              refine ⟨rg8, ct1,
                ((((hstep_g0.trans hs4).trans hs5).trans hrip1).trans hs11).trans hs8,
                hB8, hlen8, fun i hi => by
                  rw [List.getD_set_ne (show 23 ≠ i by omega), hreg11 i (by omega),
                    h5_lt23 i (by omega)],
                show flatBitCount d s k ≤ ct1.length by rw [hcl1]; exact hCG,
                fun ct' ⟨hcl', hout', hsum', htbl', hoth'⟩ =>
                  ⟨hcl'.trans hcl1, fun ℓ' g' => ?_, hsum'.trans hsum1, htbl'.trans htbl1,
                    fun idx hidx => (hoth' idx hidx).trans (hoth1 idx hidx)⟩⟩
              rw [hout', hout1, add_assoc]; congr 1
              by_cases hlg : ℓ'.val = L ∧ g'.val = g
              · rcases hlg with ⟨hℓe, hge⟩
                have hg' : g' = ⟨g, hg⟩ := Fin.ext hge
                subst hg'
                simp [hℓe, hg0, hls, LeafSource.eval, show ¬ g + 1 ≤ g by omega]
              · have hne : ¬ (ℓ'.val = L ∧ g'.val = g) := hlg
                simp only [hne, ↓reduceIte, zero_add]
                have hiff : (ℓ'.val = L ∧ g + 1 ≤ g'.val ∧ I.circuit.gateDepth g' = 0) ↔
                    (ℓ'.val = L ∧ g ≤ g'.val ∧ I.circuit.gateDepth g' = 0) := by
                  refine ⟨fun h => ⟨h.1, by omega, h.2.2⟩, fun h => ⟨h.1, ?_, h.2.2⟩⟩
                  have : g'.val ≠ g := fun heq => hlg ⟨h.1, heq⟩; omega
                exact if_congr hiff rfl rfl
            | false =>
              simp only [hls, SymCircuitValueInstance.leafCode,
                show decide (0 = 1) = false by decide]
                at hs4
              -- Loop 7..11: every `leafBit(g, 2 + i) = false`, so no ripples occur
              obtain ⟨rg19, ct1, hloopI, hB19, hlen19, hreg19, hCI1, hct_eq⟩ :=
                preaches_forLoop_init (P := symCvpProgram c) (w := I.encode) (B := B)
                  (lInit := L_apply + 7) (lHead := L_apply + 8) (lBody := L_apply + 9)
                  (lInc := L_apply + 11) (lExit := L_apply + 19) (idxReg := 23) (bound := n)
                  (boundE := reg 3) (by rw [hcodeLen]; decide) (by rw [hcodeLen]; decide)
                  (by rw [hcodeLen]; decide) (codeAt_sym_apply c 7 (by decide))
                  (codeAt_sym_apply c 8 (by decide)) (codeAt_sym_apply c 11 (by decide))
                  (by simp [symCvpProgram]) (by omega)
                  (fun rg => LoopInv rg ∧ rg.getD 22 0 = g)
                  (fun _ _ heq ⟨⟨hE_, h19_, h20_⟩, h22_⟩ =>
                    ⟨⟨hE_.of_eq (by omega) heq, (heq 19 (by omega)).trans h19_,
                      (heq 20 (by omega)).trans h20_⟩, (heq 22 (by omega)).trans h22_⟩)
                  (fun _ ⟨⟨hE_, _, _⟩, _⟩ => hE_.setup.r3)
                  (fun ct_ => ct_ = ct) (fun _ ct1 ct2 => ct2 = ct1) (fun _ _ => rfl)
                  (fun i hi rgI ctI hBI hlenI h23I ⟨⟨hEI, _, _⟩, h22I⟩ hctI => by
                    have hs9 := pstep_inRead (w := I.encode) (cat := ctI) hBI hlenI
                      (by rw [hcodeLen]; decide) (codeAt_sym_apply c 9 (by decide))
                    have hlf := I.getElem?_encode_leaf hg (show i + 2 < n + 2 by omega)
                    have hcode0 : decide
                        (SymCircuitValueInstance.leafCode (I.circuit.leafSpec ⟨g, hg⟩) =
                        i + 2) = false := by
                      rw [hls]; simp [SymCircuitValueInstance.leafCode]
                    simp only [eval_add, eval_mul, eval_reg, eval_const, hEI.setup.r6, h22I,
                      hEI.setup.r3, h23I, hlf, hg0, ↓reduceIte, hcode0] at hs9
                    exact ⟨rgI, ctI, hs9, hBI, hlenI, fun _ _ => rfl, hctI, fun _ h => h⟩)
                  rgG ct hBG hlenG ⟨⟨hEG, h19G, h20G⟩, h22G⟩ rfl
              rw [hct_eq] at hloopI
              refine ⟨rg19, ct, (hstep_g0.trans hs4).trans hloopI, hB19, hlen19,
                fun i hi => hreg19 i (by omega), hCG,
                fun ct' ⟨hcl', hout', hsum', htbl', hoth'⟩ =>
                  ⟨hcl', fun ℓ' g' => ?_, hsum', htbl', hoth'⟩⟩
              rw [hout']; congr 1
              by_cases hlg : ℓ'.val = L ∧ g'.val = g
              · rcases hlg with ⟨hℓe, hge⟩
                have hg' : g' = ⟨g, hg⟩ := Fin.ext hge
                subst hg'
                simp [hℓe, hg0, hls, LeafSource.eval, show ¬ g + 1 ≤ g by omega]
              · have hiff : (ℓ'.val = L ∧ g + 1 ≤ g'.val ∧ I.circuit.gateDepth g' = 0) ↔
                    (ℓ'.val = L ∧ g ≤ g'.val ∧ I.circuit.gateDepth g' = 0) := by
                  refine ⟨fun h => ⟨h.1, by omega, h.2.2⟩, fun h => ⟨h.1, ?_, h.2.2⟩⟩
                  have : g'.val ≠ g := fun heq => hlg ⟨h.1, heq⟩; omega
                exact if_congr hiff rfl rfl
          | input i0 =>
            have hne1 : decide (SymCircuitValueInstance.leafCode (LeafSource.input i0) = 1) =
                false := by
              change decide (2 + i0.val = 1) = false
              rw [decide_eq_false_iff_not]; omega
            simp only [hls, hne1] at hs4
            let IRel (i : ℕ) (ct1 ct2 : List Bool) : Prop :=
              ct2.length = ct1.length ∧
                (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
                  (decodeBanks d s k ct2).out ℓ' g' =
                    (decodeBanks d s k ct1).out ℓ' g' +
                      if ℓ'.val = L ∧ g'.val = g ∧ i ≤ i0.val then
                        signedOne sgn * BitString.bitVal (ZMod (2 ^ k)) (I.input i0)
                      else 0) ∧
                (decodeBanks d s k ct2).sum = (decodeBanks d s k ct1).sum ∧
                (decodeBanks d s k ct2).tbl = (decodeBanks d s k ct1).tbl ∧
                (∀ idx, flatBitCount d s k ≤ idx → ct2.getD idx false = ct1.getD idx false)
            obtain ⟨rg19, ct1, hloopI, hB19, hlen19, hreg19, hCI1, hcl1, hout1, hsum1, htbl1,
                hoth1⟩ :=
              preaches_forLoop_init (P := symCvpProgram c) (w := I.encode) (B := B)
                (lInit := L_apply + 7) (lHead := L_apply + 8) (lBody := L_apply + 9)
                (lInc := L_apply + 11) (lExit := L_apply + 19) (idxReg := 23) (bound := n)
                (boundE := reg 3) (by rw [hcodeLen]; decide) (by rw [hcodeLen]; decide)
                (by rw [hcodeLen]; decide) (codeAt_sym_apply c 7 (by decide))
                (codeAt_sym_apply c 8 (by decide)) (codeAt_sym_apply c 11 (by decide))
                (by simp [symCvpProgram]) (by omega)
                (fun rg => LoopInv rg ∧ rg.getD 22 0 = g)
                (fun _ _ heq ⟨⟨hE_, h19_, h20_⟩, h22_⟩ =>
                  ⟨⟨hE_.of_eq (by omega) heq, (heq 19 (by omega)).trans h19_,
                    (heq 20 (by omega)).trans h20_⟩, (heq 22 (by omega)).trans h22_⟩)
                (fun _ ⟨⟨hE_, _, _⟩, _⟩ => hE_.setup.r3)
                CatOk IRel
                (fun ct_ _ => ⟨rfl, fun _ _ => by simp [show ¬ n ≤ i0.val by omega], rfl, rfl,
                  fun _ _ => rfl⟩)
                (fun i hi rgI ctI hBI hlenI h23I ⟨hLI, h22I⟩ hCI => by
                  have hs9 := pstep_inRead (w := I.encode) (cat := ctI) hBI hlenI
                    (by rw [hcodeLen]; decide) (codeAt_sym_apply c 9 (by decide))
                  have hlf := I.getElem?_encode_leaf hg (show i + 2 < n + 2 by omega)
                  simp only [eval_add, eval_mul, eval_reg, eval_const, hLI.1.setup.r6, h22I,
                    hLI.1.setup.r3, h23I, hlf, hg0, ↓reduceIte, hls,
                    SymCircuitValueInstance.leafCode] at hs9
                  by_cases hii0 : i = i0.val
                  · subst hii0
                    simp only [show decide (2 + i0.val = i0.val + 2) = true by
                      simp [Nat.add_comm]] at hs9
                    have hs10 := pstep_inRead (w := I.encode) (cat := ctI) hBI hlenI
                      (by rw [hcodeLen]; decide) (codeAt_sym_apply c 10 (by decide))
                    have hin := I.getElem?_encode_input i0.isLt
                    simp only [eval_add, eval_reg, hLI.1.setup.r9, h23I, hin] at hs10
                    cases hx : I.input i0 with
                    | false =>
                      simp only [hx] at hs10
                      refine ⟨rgI, ctI, hs9.trans hs10, hBI, hlenI, fun _ _ => rfl, hCI,
                        fun ct2 ⟨hcl2, hout2, hsum2, htbl2, hoth2⟩ =>
                          ⟨hcl2, fun ℓ' g' => ?_, hsum2, htbl2, hoth2⟩⟩
                      rw [hout2]; simp [hx, show ¬ i0.val + 1 ≤ i0.val by omega]
                    | true =>
                      simp only [hx] at hs10
                      obtain ⟨rg1, ct2, hrip2, hB2, hlen2, hreg2, hcl2, hout2, hsum2, htbl2,
                          hoth2⟩ := hrip_once g hg rgI ctI hBI hlenI hLI h22I hCI
                      refine ⟨rg1, ct2, (hs9.trans hs10).trans hrip2, hB2, hlen2,
                        fun j hj => hreg2 j (by omega),
                        show flatBitCount d s k ≤ ct2.length by rw [hcl2]; exact hCI,
                        fun ct3 ⟨hcl3, hout3, hsum3, htbl3, hoth3⟩ =>
                          ⟨hcl3.trans hcl2, fun ℓ' g' => ?_, hsum3.trans hsum2, htbl3.trans htbl2,
                            fun idx hidx => (hoth3 idx hidx).trans (hoth2 idx hidx)⟩⟩
                      rw [hout3, hout2]; simp [hx, show ¬ i0.val + 1 ≤ i0.val by omega]
                  · have hne : decide (2 + i0.val = i + 2) = false := by simp; omega
                    simp only [hne] at hs9
                    refine ⟨rgI, ctI, hs9, hBI, hlenI, fun _ _ => rfl, hCI,
                      fun ct2 ⟨hcl2, hout2, hsum2, htbl2, hoth2⟩ =>
                        ⟨hcl2, fun ℓ' g' => ?_, hsum2, htbl2, hoth2⟩⟩
                    rw [hout2]; congr 1
                    have hiff : (ℓ'.val = L ∧ g'.val = g ∧ i + 1 ≤ i0.val) ↔
                        (ℓ'.val = L ∧ g'.val = g ∧ i ≤ i0.val) :=
                      ⟨fun h => ⟨h.1, h.2.1, by omega⟩, fun h => ⟨h.1, h.2.1, by omega⟩⟩
                    exact if_congr hiff rfl rfl)
                rgG ct hBG hlenG ⟨⟨hEG, h19G, h20G⟩, h22G⟩ hCG
            refine ⟨rg19, ct1, (hstep_g0.trans hs4).trans hloopI, hB19, hlen19,
              fun i hi => hreg19 i (by omega), hCI1,
              fun ct' ⟨hcl', hout', hsum', htbl', hoth'⟩ =>
                ⟨hcl'.trans hcl1, fun ℓ' g' => ?_, hsum'.trans hsum1, htbl'.trans htbl1,
                  fun idx hidx => (hoth' idx hidx).trans (hoth1 idx hidx)⟩⟩
            rw [hout', hout1, add_assoc]; congr 1
            by_cases hlg : ℓ'.val = L ∧ g'.val = g
            · rcases hlg with ⟨hℓe, hge⟩
              have hg' : g' = ⟨g, hg⟩ := Fin.ext hge
              subst hg'
              simp [hℓe, hg0, hls, LeafSource.eval, show ¬ g + 1 ≤ g by omega]
            · simp only [show ¬ (ℓ'.val = L ∧ g'.val = g ∧ 0 ≤ i0.val) from
                fun h => hlg ⟨h.1, h.2.1⟩, ↓reduceIte, zero_add]
              have hiff : (ℓ'.val = L ∧ g + 1 ≤ g'.val ∧ I.circuit.gateDepth g' = 0) ↔
                  (ℓ'.val = L ∧ g ≤ g'.val ∧ I.circuit.gateDepth g' = 0) := by
                refine ⟨fun h => ⟨h.1, by omega, h.2.2⟩, fun h => ⟨h.1, ?_, h.2.2⟩⟩
                have : g'.val ≠ g := fun heq => hlg ⟨h.1, heq⟩; omega
              exact if_congr hiff rfl rfl
        · simp only [hg0, ↓reduceIte] at hstep_g0
          refine ⟨rgG, ct, hstep_g0, hBG, hlenG, fun _ _ => rfl, hCG,
            fun ct' ⟨hcl', hout', hsum', htbl', hoth'⟩ =>
              ⟨hcl', fun ℓ' g' => ?_, hsum', htbl', hoth'⟩⟩
          rw [hout']; congr 1
          have hiff : (ℓ'.val = L ∧ g + 1 ≤ g'.val ∧ I.circuit.gateDepth g' = 0) ↔
              (ℓ'.val = L ∧ g ≤ g'.val ∧ I.circuit.gateDepth g' = 0) := by
            refine ⟨fun h => ⟨h.1, by omega, h.2.2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, ?_, h3⟩⟩
            by_contra hne
            have hge : g' = ⟨g, hg⟩ := Fin.ext (show g'.val = g by omega)
            subst hge; exact hg0 h3
          exact if_congr hiff rfl rfl)
      rg cat hB hlen hE h19 h20 hclen
  refine ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ?_, hoth'⟩
  refine LayerBankState.ext ?_ hsum' htbl'
  funext ℓ' g'
  rw [hout' ℓ' g']
  simp only [applyLeaves, LayerBankState.addOut, Function.update_apply, Nat.zero_le, true_and]
  by_cases hℓ : ℓ' = ⟨L, Nat.lt_succ_of_le hL⟩
  · subst hℓ; dsimp only [d, s, k]; simp
  · have hne : ℓ'.val ≠ L := fun h => hℓ (Fin.ext h)
    dsimp only [d, s, k]; simp [hℓ, hne]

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
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  have hreadCode : (symCvpProgram c).CodeAt (L_bump + 5)
      (readCellBlock (L_bump + 5) (L_bump + 13) (reg 19) (reg 22) (const 1)) := by
    have h1 := codeAt_sym_bump c
    simp only [bumpTblBlock, List.append_assoc] at h1
    have h2 := codeAt_append_right h1
    exact codeAt_append_left (by simpa only [List.length_cons, List.length_nil] using h2)
  have hripCode : (symCvpProgram c).CodeAt (L_bump + 14)
      (symRippleBlock (L_bump + 14) (L_bump + 21) (reg 19) (reg 22) (add (const 2) (reg 25))) := by
    have h1 := codeAt_sym_bump c
    simp only [bumpTblBlock, List.append_assoc] at h1
    have h2 := codeAt_append_right h1
    have h3 := codeAt_append_right h2
    have h4 := codeAt_append_right h3
    exact codeAt_append_left
      (by simpa only [readCellBlock, List.length_cons, List.length_nil] using h4)
  let GRel (g0 : ℕ) (ct ct' : List Bool) : Prop :=
    ct'.length = ct.length ∧
      (decodeBanks d s k ct').out = (decodeBanks d s k ct).out ∧
      (decodeBanks d s k ct').sum = (decodeBanks d s k ct).sum ∧
      (∀ ℓ' : Fin (d + 1), ∀ (g' : Fin s) (y : ZMod (2 ^ k)),
        (decodeBanks d s k ct').tbl ℓ' g' y =
          (decodeBanks d s k ct).tbl ℓ' g' y +
            if ℓ'.val = L ∧ g0 ≤ g'.val ∧
                (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L) ∧
                y = (decodeBanks d s k ct).sum ℓ' g' then
              signedOne sgn
            else 0) ∧
      (∀ idx, flatBitCount d s k ≤ idx → ct'.getD idx false = ct.getD idx false)
  obtain ⟨rg', cat', hrun, hB', hlen', hreg', _, hcl', hout', hsum', htbl', hoth'⟩ :=
    symCvp_gateForLoop c I hsB sgn (lInit := L_bump) (lInc := L_bump + 21) (lExit := L_afterMid)
      (by decide) (by decide) (by decide) (codeAt_sym_bump c 0 (by decide))
      (codeAt_sym_bump c 1 (by decide)) (codeAt_sym_bump c 21 (by decide)) GRel
      (fun ct _ => ⟨rfl, rfl, rfl, fun _ g' _ => by
        simp [show ¬ I.circuit.numGates ≤ g'.val from not_le.mpr g'.isLt], fun _ _ => rfl⟩)
      (fun g hg rgG ct hBG hlenG h22G hEG h19G h20G hCG => by
        have hg : g < s := hg
        have hgrd := reaches_activeGateGuard c I (base := L_bump) (lSkip := L_bump + 21)
          (codeAt_sym_bump c 2 (by decide)) (codeAt_sym_bump c 3 (by decide))
          (codeAt_sym_bump c 4 (by decide)) (by decide) hLpos hLle hg rgG ct hBG hlenG hEG h19G h22G
        by_cases hact : 1 ≤ I.circuit.gateDepth ⟨g, hg⟩ ∧ I.circuit.gateDepth ⟨g, hg⟩ ≤ L
        · simp only [hact, and_self, ↓reduceIte] at hgrd
          obtain ⟨rg13, hread, hB13, hlen13, h13_lt25, h13_25⟩ :=
            reaches_readCellBlock hreadCode (by rw [hcodeLen]; decide) rfl
              (slot := 1) (Nat.lt_succ_of_le hLle) hg (Nat.succ_lt_succ (Nat.zero_lt_succ _))
              hkB h2kB
              (fun a => a.getD 19 0 = L ∧ a.getD 22 0 = g)
              (fun _ _ heq ⟨h1, h2⟩ => ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2⟩)
              (fun _ ⟨h1, h2⟩ => ⟨h1, h2, rfl⟩)
              rgG ct hBG hlenG hEG.setup.r1 hEG.r11 hEG.r12 ⟨h19G, h22G⟩ hCG
          let sval := (decodeBanks d s k ct).sum ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩
          have hsval_eq : rg13.getD 25 0 = sval.val := h13_25
          have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
          have hsval_lt : sval.val < 2 ^ k := ZMod.val_lt sval
          have hsval_slot : 2 + sval.val < 2 ^ k + 2 := by omega
          have hs13 := pstep_assign (w := I.encode) (cat := ct) hB13 hlen13
            (by rw [hcodeLen]; decide) (codeAt_sym_bump c 13 (by decide))
          let rg14 := rg13.set 29 0
          have h14_lt29 : ∀ i < 29, rg14.getD i 0 = rg13.getD i 0 := fun i hi => by
            simp [rg14, List.getD_eq_getElem?_getD, List.getElem?_set_ne (show 29 ≠ i by omega)]
          obtain ⟨rg1, ct1, hrip, hB1, hlen1, hreg1, hcl1, hcell1, hoth1⟩ :=
            reaches_symRippleBlock hripCode (by rw [hcodeLen]; decide) rfl
              (slot := 2 + sval.val) (Nat.lt_succ_of_le hLle) hg hsval_slot hkB sgn
              (fun _ _ _ _ _ => trivial)
              (fun a => a.getD 19 0 = L ∧ a.getD 22 0 = g ∧ a.getD 25 0 = sval.val)
              (fun _ _ heq ⟨h1, h2, h3⟩ =>
                ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2,
                 (heq 25 (by omega)).trans h3⟩)
              (fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, by simp only [eval_add, eval_const, eval_reg, h3]⟩)
              k 0 rg14 ct (Nat.zero_add k) (mem_set_le hB13 (Nat.zero_le _))
              (by simp [rg14, hlen13])
              (by rw [h14_lt29 1 (by omega), h13_lt25 1 (by omega), hEG.setup.r1])
              (by rw [h14_lt29 11 (by omega), h13_lt25 11 (by omega), hEG.r11])
              (by rw [h14_lt29 12 (by omega), h13_lt25 12 (by omega), hEG.r12])
              (by rw [h14_lt29 20 (by omega), h13_lt25 20 (by omega), h20G])
              (by simp [rg14, List.getD_eq_getElem?_getD, hlen13])
              ⟨by rw [h14_lt29 19 (by omega), h13_lt25 19 (by omega), h19G],
               by rw [h14_lt29 22 (by omega), h13_lt25 22 (by omega), h22G],
               by rw [h14_lt29 25 (by omega), hsval_eq]⟩ hCG
          have hcell_ne : ∀ (ℓ' : Fin (d + 1)) (g' : Fin s) (slot' : ℕ), slot' < 2 ^ k + 2 →
              (ℓ'.val, g'.val, slot') ≠ (L, g, 2 + sval.val) →
              cellBits s k ct1 ℓ'.val g'.val slot' = cellBits s k ct ℓ'.val g'.val slot' := by
            intro ℓ' g' slot' hslot' hne
            funext b
            exact hoth1 _ fun b' hb' heq => by
              obtain ⟨h1, h2, h3, _⟩ := bankBitAddr_inj g'.isLt hslot' b.isLt hg hsval_slot hb' heq
              exact hne (by simp [h1, h2, h3])
          have hout1 : (decodeBanks d s k ct1).out = (decodeBanks d s k ct).out := by
            funext ℓ' g'; simp only [decodeBanks_out_eq]
            rw [hcell_ne ℓ' g' 0 (Nat.zero_lt_succ _) (by intro h; simp at h; omega)]
          have hsum1 : (decodeBanks d s k ct1).sum = (decodeBanks d s k ct).sum := by
            funext ℓ' g'; simp only [decodeBanks_sum_eq]
            rw [hcell_ne ℓ' g' 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))
              (by intro h; simp at h; omega)]
          refine ⟨rg1, ct1, ((hgrd.trans hread).trans hs13).trans hrip, hB1, hlen1,
            fun i hi => by
              rw [hreg1 i (by omega), h14_lt29 i (by omega), h13_lt25 i (by omega)],
            show flatBitCount d s k ≤ ct1.length by rw [hcl1]; exact hCG,
            fun ct' ⟨hcl', hout', hsum', htbl', hoth'⟩ =>
              ⟨hcl'.trans hcl1, hout'.trans hout1, hsum'.trans hsum1, fun ℓ' g' y => ?_,
                fun idx hidx => (hoth' idx hidx).trans (hoth1 idx fun b hb heq => by
                  have hlt := bankBitAddr_lt (d := d) (Nat.lt_succ_of_le hLle) hg hsval_slot hb
                  exact absurd (heq ▸ hlt) (not_lt_of_ge hidx))⟩⟩
          rw [htbl', hsum1]
          by_cases hlg : ℓ'.val = L ∧ g'.val = g
          · rcases hlg with ⟨hℓe, hge⟩
            have hℓf : ℓ' = ⟨L, Nat.lt_succ_of_le hLle⟩ := Fin.ext hℓe
            have hgf : g' = ⟨g, hg⟩ := Fin.ext hge
            subst hℓf hgf
            simp only [show ¬ g + 1 ≤ g by omega, and_false, false_and, ↓reduceIte, add_zero,
              le_refl, hact, and_self, true_and]
            by_cases hy : y = sval
            · rw [hy]
              have hss :
                  sval = (decodeBanks d s k ct).sum ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩ := rfl
              rw [decodeBanks_tbl_eq, decodeBanks_tbl_eq]
              simp only [hss, ↓reduceIte]
              change ofBits (cellBits s k ct1 L g (2 + sval.val)) =
                ofBits (cellBits s k ct L g (2 + sval.val)) + signedOne sgn
              rw [hcell1]
              cases sgn
              · simp only [Bool.false_eq_true, ↓reduceIte, ofBits_rippleSubBit, pow_zero,
                  signedOne_false, sub_eq_add_neg]
              · simp only [↓reduceIte, ofBits_rippleAddBit, pow_zero, signedOne_true]
            · have hne' : y ≠ (decodeBanks d s k ct).sum ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩ := hy
              simp only [hne', ↓reduceIte, add_zero, decodeBanks_tbl_eq]
              have hyne : y.val ≠ sval.val := fun h => hy (ZMod.val_injective _ h)
              rw [hcell_ne ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩ (2 + y.val)
                (by have := ZMod.val_lt y; omega) (by intro h; simp at h; omega)]
          · have htbl_eq :
                (decodeBanks d s k ct1).tbl ℓ' g' y = (decodeBanks d s k ct).tbl ℓ' g' y := by
              simp only [decodeBanks_tbl_eq]
              rw [hcell_ne ℓ' g' (2 + y.val) (by have := ZMod.val_lt y; omega)
                (fun h => hlg ⟨by simpa using congrArg Prod.fst h,
                  by simpa using congrArg (fun p => p.2.1) h⟩)]
            rw [htbl_eq]; congr 1
            have hiff : (ℓ'.val = L ∧ g + 1 ≤ g'.val ∧
                (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L) ∧
                y = (decodeBanks d s k ct).sum ℓ' g') ↔
                (ℓ'.val = L ∧ g ≤ g'.val ∧
                (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L) ∧
                y = (decodeBanks d s k ct).sum ℓ' g') := by
              refine ⟨fun h => ⟨h.1, by omega, h.2.2⟩, fun h => ⟨h.1, ?_, h.2.2⟩⟩
              have : g'.val ≠ g := fun heq => hlg ⟨h.1, heq⟩; omega
            exact if_congr hiff rfl rfl
        · simp only [hact, ↓reduceIte] at hgrd
          refine ⟨rgG, ct, hgrd, hBG, hlenG, fun _ _ => rfl, hCG,
            fun ct' ⟨hcl', hout', hsum', htbl', hoth'⟩ =>
              ⟨hcl', hout', hsum', fun ℓ' g' y => ?_, hoth'⟩⟩
          rw [htbl']; congr 1
          have hiff : (ℓ'.val = L ∧ g + 1 ≤ g'.val ∧
              (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L) ∧
              y = (decodeBanks d s k ct).sum ℓ' g') ↔
              (ℓ'.val = L ∧ g ≤ g'.val ∧
              (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L) ∧
              y = (decodeBanks d s k ct).sum ℓ' g') := by
            refine ⟨fun h => ⟨h.1, by omega, h.2.2⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ?_, h3, h4⟩⟩
            by_contra hne
            have hgf : g' = ⟨g, hg⟩ := Fin.ext (show g'.val = g by omega)
            subst hgf; exact hact h3
          exact if_congr hiff rfl rfl)
      rg cat hB hlen hE h19 h20 hclen
  refine ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ?_, hoth'⟩
  refine LayerBankState.ext hout' hsum' ?_
  funext ℓ' g' y
  rw [htbl' ℓ' g' y]
  simp only [bumpTbl, Function.update_apply, Nat.zero_le, true_and]
  by_cases hℓ : ℓ' = ⟨L, Nat.lt_succ_of_le hLle⟩
  · subst hℓ
    dsimp only [d, s, k]
    simp only [↓reduceIte, true_and]
    by_cases hact : 1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L
    · simp only [hact, and_self, ↓reduceIte, true_and, Function.update_apply]
      by_cases hy : y = (decodeBanks I.circuit.maxDepth I.circuit.numGates
          (Nat.log 2 I.circuit.maxFanIn + 1) cat).sum ⟨L, Nat.lt_succ_of_le hLle⟩ g'
      · rw [hy]; simp
      · simp [hy]
    · simp [hact]
  · have hne : ℓ'.val ≠ L := fun h => hℓ (Fin.ext h)
    dsimp only [d, s, k]; simp [hℓ, hne]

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
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  have haddCode : (symCvpProgram c).CodeAt (L_addCh + 10)
      (addCellBlock (L_addCh + 10) (L_addCh + 22) (sub (reg 19) (const 1)) (reg 24) (const 0)
        (reg 19) (reg 22) (const 1)) := by
    have h1 := codeAt_sym_addCh c
    simp only [addChildSumsBlock, List.append_assoc] at h1
    have h2 := codeAt_append_right h1
    exact codeAt_append_left (by simpa only [List.length_cons, List.length_nil] using h2)
  let LoopInv := GateLoopInv I L sgn
  let CatOk (ct : List Bool) : Prop := flatBitCount d s k ≤ ct.length
  let GRel (g0 : ℕ) (ct ct' : List Bool) : Prop :=
    ct'.length = ct.length ∧
      (decodeBanks d s k ct').out = (decodeBanks d s k ct).out ∧
      (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
        (decodeBanks d s k ct').sum ℓ' g' =
          (decodeBanks d s k ct).sum ℓ' g' +
            if ℓ'.val = L ∧ g0 ≤ g'.val ∧
                (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L) then
              signedOne sgn * ((I.circuit.children g').map
                ((decodeBanks d s k ct).out ⟨L - 1, by omega⟩)).sum
            else 0) ∧
      (decodeBanks d s k ct').tbl = (decodeBanks d s k ct).tbl ∧
      (∀ idx, flatBitCount d s k ≤ idx → ct'.getD idx false = ct.getD idx false)
  obtain ⟨rg', cat', hrun, hB', hlen', hreg', _, hcl', hout', hsum', htbl', hoth'⟩ :=
    symCvp_gateForLoop c I hsB sgn (lInit := L_addCh) (lInc := L_addCh + 24) (lExit := L_addChExit)
      (by decide) (by decide) (by decide) (codeAt_sym_addCh c 0 (by decide))
      (codeAt_sym_addCh c 1 (by decide)) (codeAt_sym_addCh c 24 (by decide)) GRel
      (fun ct _ => ⟨rfl, rfl, fun _ g' => by
        simp [show ¬ I.circuit.numGates ≤ g'.val from not_le.mpr g'.isLt], rfl, fun _ _ => rfl⟩)
      (fun g hg rgG ct hBG hlenG h22G hEG h19G h20G hCG => by
        have hgrd := reaches_activeGateGuard c I (base := L_addCh) (lSkip := L_addCh + 24)
          (codeAt_sym_addCh c 2 (by decide)) (codeAt_sym_addCh c 3 (by decide))
          (codeAt_sym_addCh c 4 (by decide)) (by decide) hLpos hLle hg rgG ct hBG hlenG
          hEG h19G h22G
        by_cases hact : 1 ≤ I.circuit.gateDepth ⟨g, hg⟩ ∧ I.circuit.gateDepth ⟨g, hg⟩ ≤ L
        · simp only [hact, and_self, ↓reduceIte] at hgrd
          let ch := I.circuit.children ⟨g, hg⟩
          have hch_le : ch.length ≤ m := I.circuit.children_length_le ⟨g, hg⟩ hact.1
          let slotTerm (p : ℕ) (ct0 : List Bool) : ZMod (2 ^ k) :=
            match ch[p]? with
            | some h => signedOne sgn * (decodeBanks d s k ct0).out ⟨L - 1, by omega⟩ h
            | none => 0
          let PRel (p0 : ℕ) (ct1 ct2 : List Bool) : Prop :=
            ct2.length = ct1.length ∧
              (decodeBanks d s k ct2).out = (decodeBanks d s k ct1).out ∧
              (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
                (decodeBanks d s k ct2).sum ℓ' g' =
                  (decodeBanks d s k ct1).sum ℓ' g' +
                    if ℓ'.val = L ∧ g'.val = g then
                      ∑ p : Fin m, if p0 ≤ p.val then slotTerm p.val ct1 else 0
                    else 0) ∧
              (decodeBanks d s k ct2).tbl = (decodeBanks d s k ct1).tbl ∧
              (∀ idx, flatBitCount d s k ≤ idx → ct2.getD idx false = ct1.getD idx false)
          obtain ⟨rg24, ct1, hloopP, hB24, hlen24, hreg24, hCI1,
              hcl1, hout1, hsum1, htbl1, hoth1⟩ :=
            preaches_forLoop_init (P := symCvpProgram c) (w := I.encode) (B := B)
              (lInit := L_addCh + 5) (lHead := L_addCh + 6) (lBody := L_addCh + 7)
              (lInc := L_addCh + 23) (lExit := L_addCh + 24) (idxReg := 23) (bound := m)
              (boundE := reg 2) (by rw [hcodeLen]; decide) (by rw [hcodeLen]; decide)
              (by rw [hcodeLen]; decide) (codeAt_sym_addCh c 5 (by decide))
              (codeAt_sym_addCh c 6 (by decide)) (codeAt_sym_addCh c 23 (by decide))
              (by simp [symCvpProgram]) hmB
              (fun rg => LoopInv rg ∧ rg.getD 22 0 = g)
              (fun _ _ heq ⟨⟨hE_, h19_, h20_⟩, h22_⟩ =>
                ⟨⟨hE_.of_eq (by omega) heq, (heq 19 (by omega)).trans h19_,
                  (heq 20 (by omega)).trans h20_⟩, (heq 22 (by omega)).trans h22_⟩)
              (fun _ ⟨⟨hE_, _, _⟩, _⟩ => hE_.setup.r2)
              CatOk PRel
              (fun ct_ _ => ⟨rfl, rfl, fun _ _ => by
                simp [show ∀ p : Fin m, ¬ m ≤ p.val by omega], rfl, fun _ _ => rfl⟩)
              (fun p hp rgP ctP hBP hlenP h23P ⟨hLP, h22P⟩ hCP => by
                let HRel (h0 : ℕ) (ct1 ct2 : List Bool) : Prop :=
                  ct2.length = ct1.length ∧
                    (decodeBanks d s k ct2).out = (decodeBanks d s k ct1).out ∧
                    (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
                      (decodeBanks d s k ct2).sum ℓ' g' =
                        (decodeBanks d s k ct1).sum ℓ' g' +
                          if ℓ'.val = L ∧ g'.val = g then
                            match ch[p]? with
                            | some v => if h0 ≤ v.val then
                                signedOne sgn * (decodeBanks d s k ct1).out ⟨L - 1, by omega⟩ v
                              else 0
                            | none => 0
                          else 0) ∧
                    (decodeBanks d s k ct2).tbl = (decodeBanks d s k ct1).tbl ∧
                    (∀ idx, flatBitCount d s k ≤ idx → ct2.getD idx false = ct1.getD idx false)
                obtain ⟨rg23, ct2, hloopH, hB23, hlen23, hreg23, hCI2, hcl2, hout2, hsum2, htbl2,
                    hoth2⟩ :=
                  preaches_forLoop_init (P := symCvpProgram c) (w := I.encode) (B := B)
                    (lInit := L_addCh + 7) (lHead := L_addCh + 8) (lBody := L_addCh + 9)
                    (lInc := L_addCh + 22) (lExit := L_addCh + 23) (idxReg := 24) (bound := s)
                    (boundE := reg 1) (by rw [hcodeLen]; decide) (by rw [hcodeLen]; decide)
                    (by rw [hcodeLen]; decide) (codeAt_sym_addCh c 7 (by decide))
                    (codeAt_sym_addCh c 8 (by decide)) (codeAt_sym_addCh c 22 (by decide))
                    (by simp [symCvpProgram]) hsB
                    (fun rg => LoopInv rg ∧ rg.getD 22 0 = g ∧ rg.getD 23 0 = p)
                    (fun _ _ heq ⟨⟨hE_, h19_, h20_⟩, h22_, h23_⟩ =>
                      ⟨⟨hE_.of_eq (by omega) heq, (heq 19 (by omega)).trans h19_,
                        (heq 20 (by omega)).trans h20_⟩, (heq 22 (by omega)).trans h22_,
                       (heq 23 (by omega)).trans h23_⟩)
                    (fun _ ⟨⟨hE_, _, _⟩, _, _⟩ => hE_.setup.r1)
                    CatOk HRel
                    (fun ct_ _ => ⟨rfl, rfl, fun _ _ => by
                      cases ch[p]? with
                      | none => simp
                      | some v => simp [show ¬ s ≤ v.val by omega], rfl, fun _ _ => rfl⟩)
                    (fun h hh rgH ctH hBH hlenH h24H ⟨hLH, h22H, h23H⟩ hCH => by
                      have hs9 := pstep_inRead (w := I.encode) (cat := ctH) hBH hlenH
                        (by rw [hcodeLen]; decide) (codeAt_sym_addCh c 9 (by decide))
                      have hcb := I.getElem?_encode_child hg hp hh
                      simp only [eval_add, eval_mul, eval_reg, hLH.1.setup.r7, h22H,
                        hLH.1.setup.r2, h23H, hLH.1.setup.r1, h24H, hcb] at hs9
                      by_cases hmatch : ch[p]? = some ⟨h, hh⟩
                      · simp only [ch] at hmatch
                        simp only [hmatch, decide_true] at hs9
                        obtain ⟨rg22, ct3, haddRun, hB22, hlen22, hreg22, hcl3, hof3, hoth3⟩ :=
                          reaches_addCellBlock haddCode (by rw [hcodeLen]; decide) rfl
                            (ss := 0) (ds := 1)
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
                            rgH ctH hBH hlenH hLH.1.setup.r1 hLH.1.r11 hLH.1.r12 hLH.2.2
                            ⟨hLH.2.1, h22H, h24H⟩ hCH
                        have hcell_ne : ∀ (ℓ' : Fin (d + 1)) (g' : Fin s) (slot' : ℕ),
                            slot' < 2 ^ k + 2 → (ℓ'.val, g'.val, slot') ≠ (L, g, 1) →
                            cellBits s k ct3 ℓ'.val g'.val slot' =
                              cellBits s k ctH ℓ'.val g'.val slot' := by
                          intro ℓ' g' slot' hslot' hne
                          funext b
                          exact hoth3 _ fun b' hb' heq => by
                            obtain ⟨h1, h2, h3, _⟩ :=
                              bankBitAddr_inj g'.isLt hslot' b.isLt hg
                                (Nat.succ_lt_succ (Nat.zero_lt_succ _)) hb' heq
                            exact hne (by simp [h1, h2, h3])
                        have hout3 : (decodeBanks d s k ct3).out = (decodeBanks d s k ctH).out := by
                          funext ℓ' g'; simp only [decodeBanks_out_eq]
                          rw [hcell_ne ℓ' g' 0 (Nat.zero_lt_succ _) (by intro h; simp at h)]
                        have htbl3 : (decodeBanks d s k ct3).tbl = (decodeBanks d s k ctH).tbl := by
                          funext ℓ' g' y; simp only [decodeBanks_tbl_eq]
                          have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
                          have hylt : 2 + y.val < 2 ^ k + 2 := by have := ZMod.val_lt y; omega
                          rw [hcell_ne ℓ' g' (2 + y.val) hylt (by intro heq; simp at heq; omega)]
                        refine ⟨rg22, ct3, hs9.trans haddRun, hB22, hlen22,
                          fun j hj => hreg22 j (by omega),
                          show flatBitCount d s k ≤ ct3.length by rw [hcl3]; exact hCH,
                          fun ct' ⟨hcl', hout', hsum', htbl', hoth'⟩ =>
                            ⟨hcl'.trans hcl3, hout'.trans hout3, fun ℓ' g' => ?_,
                              htbl'.trans htbl3,
                              fun idx hidx => (hoth' idx hidx).trans (hoth3 idx fun b hb heq => by
                                have hlt := bankBitAddr_lt (d := d) (Nat.lt_succ_of_le hLle) hg
                                  (Nat.succ_lt_succ (Nat.zero_lt_succ _)) hb
                                exact absurd (heq ▸ hlt) (not_lt_of_ge hidx))⟩⟩
                        rw [hsum', hout3]
                        by_cases hlg : ℓ'.val = L ∧ g'.val = g
                        · rcases hlg with ⟨hℓe, hge⟩
                          simp only [hℓe, hge, and_self, ↓reduceIte, ch, hmatch,
                            show ¬ h + 1 ≤ h by omega, add_zero, le_refl, decodeBanks_sum_eq,
                            decodeBanks_out_eq]
                          exact hof3
                        · have hsum_eq : (decodeBanks d s k ct3).sum ℓ' g' =
                              (decodeBanks d s k ctH).sum ℓ' g' := by
                            simp only [decodeBanks_sum_eq]
                            rw [hcell_ne ℓ' g' 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))
                              (fun heq => hlg ⟨by simpa using congrArg Prod.fst heq,
                                by simpa using congrArg (fun p => p.2.1) heq⟩)]
                          simp [hlg, hsum_eq]
                      · simp only [ch] at hmatch
                        simp only [hmatch, decide_false] at hs9
                        refine ⟨rgH, ctH, hs9, hBH, hlenH, fun _ _ => rfl, hCH,
                          fun ct' ⟨hcl', hout', hsum', htbl', hoth'⟩ =>
                            ⟨hcl', hout', fun ℓ' g' => ?_, htbl', hoth'⟩⟩
                        rw [hsum']; congr 1
                        by_cases hlg : ℓ'.val = L ∧ g'.val = g
                        · simp only [hlg, and_self, ↓reduceIte]
                          cases hchp : ch[p]? with
                          | none => rfl
                          | some v =>
                            have hvne : v.val ≠ h := fun heq =>
                              hmatch (by
                                simpa only [ch] using hchp.trans (congrArg some (Fin.ext heq)))
                            have hiff : (h + 1 ≤ v.val) ↔ (h ≤ v.val) := by omega
                            exact if_congr hiff rfl rfl
                        · simp [hlg])
                    rgP ctP hBP hlenP ⟨hLP, h22P, h23P⟩ hCP
                refine ⟨rg23, ct2, hloopH, hB23, hlen23, fun i hi => hreg23 i (by omega), hCI2,
                  fun ct' ⟨hcl', hout', hsum', htbl', hoth'⟩ =>
                    ⟨hcl'.trans hcl2, hout'.trans hout2, fun ℓ' g' => ?_, htbl'.trans htbl2,
                      fun idx hidx => (hoth' idx hidx).trans (hoth2 idx hidx)⟩⟩
                have hslot_eq : ∀ q, slotTerm q ct2 = slotTerm q ctP := fun q => by
                  simp only [slotTerm, hout2]
                rw [hsum', hsum2]; simp only [hslot_eq]; rw [add_assoc]; congr 1
                by_cases hlg : ℓ'.val = L ∧ g'.val = g
                · simp only [hlg, and_self, ↓reduceIte]
                  let pFin : Fin m := ⟨p, hp⟩
                  conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pFin)]
                  conv_lhs =>
                    arg 2; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pFin)]
                  have hp1 : ¬ p + 1 ≤ pFin.val := by simp [pFin]
                  simp only [hp1, ↓reduceIte, zero_add, show p ≤ pFin.val by simp [pFin]]
                  have hterm : (match ch[p]? with
                      | some v => if 0 ≤ v.val then signedOne sgn *
                          (decodeBanks d s k ctP).out ⟨L - 1, by omega⟩ v else 0
                      | none => 0) = slotTerm pFin.val ctP := by
                    cases hchp : ch[p]? <;> simp [slotTerm, pFin, ch, hchp]
                  rw [hterm]; congr 1
                  refine Finset.sum_congr rfl fun q hq => ?_
                  have hne : q.val ≠ p := fun h => Finset.ne_of_mem_erase hq (Fin.ext h)
                  have hiff : (p + 1 ≤ q.val) ↔ (p ≤ q.val) := by omega
                  exact if_congr hiff rfl rfl
                · simp [hlg])
              rgG ct hBG hlenG ⟨⟨hEG, h19G, h20G⟩, h22G⟩ hCG
          have hsum_ch : (∑ p : Fin m, if 0 ≤ p.val then slotTerm p.val ct else 0) =
              signedOne sgn * (ch.map ((decodeBanks d s k ct).out ⟨L - 1, by omega⟩)).sum := by
            simp only [Nat.zero_le, ↓reduceIte]
            have h1 : (ch.map ((decodeBanks d s k ct).out ⟨L - 1, by omega⟩)).sum =
                ∑ i : Fin ch.length, (decodeBanks d s k ct).out ⟨L - 1, by omega⟩ ch[i.val] := by
              rw [Fin.sum_univ_def]
              congr 1
              refine List.ext_getElem (by simp) fun i h1 h2 => by simp
            rw [h1, Finset.mul_sum]
            have h2 : ∑ p : Fin m, slotTerm p.val ct =
                ∑ p ∈ Finset.range m, slotTerm p ct :=
              Fin.sum_univ_eq_sum_range (fun p => slotTerm p ct) m
            rw [h2, ← Finset.sum_range_add_sum_Ico _ hch_le]
            have htail0 : ∑ p ∈ Finset.Ico ch.length m, slotTerm p ct = 0 :=
              Finset.sum_eq_zero fun p hp => by
                simp only [slotTerm, List.getElem?_eq_none (Finset.mem_Ico.mp hp).1]
            rw [htail0, add_zero, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [slotTerm]
          refine ⟨rg24, ct1, hgrd.trans hloopP, hB24, hlen24, fun i hi => hreg24 i (by omega), hCI1,
            fun ct' ⟨hcl', hout', hsum', htbl', hoth'⟩ =>
              ⟨hcl'.trans hcl1, hout'.trans hout1, fun ℓ' g' => ?_, htbl'.trans htbl1,
                fun idx hidx => (hoth' idx hidx).trans (hoth1 idx hidx)⟩⟩
          rw [hsum', hsum1, hout1, add_assoc]; congr 1
          by_cases hlg : ℓ'.val = L ∧ g'.val = g
          · rcases hlg with ⟨hℓe, hge⟩
            have hgf : g' = ⟨g, hg⟩ := Fin.ext hge
            subst hgf
            simp only [hℓe, show ¬ g + 1 ≤ g by omega, and_false, false_and, ↓reduceIte, add_zero,
              le_refl, hact, and_self]
            exact hsum_ch
          · simp only [hlg, ↓reduceIte, zero_add]
            have hiff : (ℓ'.val = L ∧ g + 1 ≤ g'.val ∧
                (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L)) ↔
                (ℓ'.val = L ∧ g ≤ g'.val ∧
                (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L)) := by
              refine ⟨fun h => ⟨h.1, by omega, h.2.2⟩, fun h => ⟨h.1, ?_, h.2.2⟩⟩
              have : g'.val ≠ g := fun heq => hlg ⟨h.1, heq⟩; omega
            exact if_congr hiff rfl rfl
        · simp only [hact, ↓reduceIte] at hgrd
          refine ⟨rgG, ct, hgrd, hBG, hlenG, fun _ _ => rfl, hCG,
            fun ct' ⟨hcl', hout', hsum', htbl', hoth'⟩ =>
              ⟨hcl', hout', fun ℓ' g' => ?_, htbl', hoth'⟩⟩
          rw [hsum']; congr 1
          have hiff : (ℓ'.val = L ∧ g + 1 ≤ g'.val ∧
              (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L)) ↔
              (ℓ'.val = L ∧ g ≤ g'.val ∧
              (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L)) := by
            refine ⟨fun h => ⟨h.1, by omega, h.2.2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, ?_, h3⟩⟩
            by_contra hne
            have hgf : g' = ⟨g, hg⟩ := Fin.ext (show g'.val = g by omega)
            subst hgf; exact hact h3
          exact if_congr hiff rfl rfl)
      rg cat hB hlen hE h19 h20 hclen
  refine ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ?_, hoth'⟩
  refine LayerBankState.ext hout' ?_ htbl'
  funext ℓ' g'
  rw [hsum' ℓ' g']
  simp only [addChildSums, Function.update_apply, Nat.zero_le, true_and]
  by_cases hℓ : ℓ' = ⟨L, Nat.lt_succ_of_le hLle⟩
  · subst hℓ; dsimp only [d, s, k]; simp only [↓reduceIte, true_and]; split_ifs <;> simp
  · have hne : ℓ'.val ≠ L := fun h => hℓ (Fin.ext h)
    dsimp only [d, s, k]; simp [hℓ, hne]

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
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  have hreadCode : (symCvpProgram c).CodeAt (L_accum + 5)
      (readCellBlock (L_accum + 5) (L_accum + 13) (reg 19) (reg 22) (const 1)) := by
    have h1 := codeAt_sym_accum c
    simp only [accumLookupBlock, List.append_assoc] at h1
    have h2 := codeAt_append_right h1
    exact codeAt_append_left (by simpa only [List.length_cons, List.length_nil] using h2)
  have haddCode : (symCvpProgram c).CodeAt (L_accum + 17)
      (addCellBlock (L_accum + 17) (L_accum + 29) (reg 19) (reg 22) (reg 27)
        (reg 19) (reg 22) (const 0)) := by
    have h1 := codeAt_sym_accum c
    simp only [accumLookupBlock, List.append_assoc] at h1
    have h2 := codeAt_append_right h1
    have h3 := codeAt_append_right h2
    have h4 := codeAt_append_right h3
    exact codeAt_append_left
      (by simpa only [readCellBlock, List.length_cons, List.length_nil] using h4)
  let LoopInv := GateLoopInv I L sgn
  let CatOk (ct : List Bool) : Prop := flatBitCount d s k ≤ ct.length
  let GRel (g0 : ℕ) (ct ct' : List Bool) : Prop :=
    ct'.length = ct.length ∧
      (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
        (decodeBanks d s k ct').out ℓ' g' =
          (decodeBanks d s k ct).out ℓ' g' +
            if ℓ'.val = L ∧ g0 ≤ g'.val ∧
                (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L) then
              signedOne sgn * ∑ a ∈ I.circuit.acceptSet g',
                (decodeBanks d s k ct).tbl ℓ' g'
                  ((decodeBanks d s k ct).sum ℓ' g' - (a : ZMod (2 ^ k)))
            else 0) ∧
      (decodeBanks d s k ct').sum = (decodeBanks d s k ct).sum ∧
      (decodeBanks d s k ct').tbl = (decodeBanks d s k ct).tbl ∧
      (∀ idx, flatBitCount d s k ≤ idx → ct'.getD idx false = ct.getD idx false)
  obtain ⟨rg', cat', hrun, hB', hlen', hreg', _, hcl', hout', hsum', htbl', hoth'⟩ :=
    symCvp_gateForLoop c I hsB sgn (lInit := L_accum) (lInc := L_accum + 30) (lExit := L_afterMid)
      (by decide) (by decide) (by decide) (codeAt_sym_accum c 0 (by decide))
      (codeAt_sym_accum c 1 (by decide)) (codeAt_sym_accum c 30 (by decide)) GRel
      (fun ct _ => ⟨rfl, fun _ g' => by
        simp [show ¬ I.circuit.numGates ≤ g'.val from not_le.mpr g'.isLt], rfl, rfl,
        fun _ _ => rfl⟩)
      (fun g hg rgG ct hBG hlenG h22G hEG h19G h20G hCG => by
        have hg : g < s := hg
        have hgrd := reaches_activeGateGuard c I (base := L_accum) (lSkip := L_accum + 30)
          (codeAt_sym_accum c 2 (by decide)) (codeAt_sym_accum c 3 (by decide))
          (codeAt_sym_accum c 4 (by decide)) (by decide) hLpos hLle hg rgG ct hBG hlenG
          hEG h19G h22G
        by_cases hact : 1 ≤ I.circuit.gateDepth ⟨g, hg⟩ ∧ I.circuit.gateDepth ⟨g, hg⟩ ≤ L
        · simp only [hact, and_self, ↓reduceIte] at hgrd
          obtain ⟨rg13, hread, hB13, hlen13, h13_lt25, h13_25⟩ :=
            reaches_readCellBlock hreadCode (by rw [hcodeLen]; decide) rfl
              (slot := 1) (Nat.lt_succ_of_le hLle) hg (Nat.succ_lt_succ (Nat.zero_lt_succ _))
              hkB (by omega)
              (fun a => a.getD 19 0 = L ∧ a.getD 22 0 = g)
              (fun _ _ heq ⟨h1, h2⟩ => ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2⟩)
              (fun _ ⟨h1, h2⟩ => ⟨h1, h2, rfl⟩)
              rgG ct hBG hlenG hEG.setup.r1 hEG.r11 hEG.r12 ⟨h19G, h22G⟩ hCG
          let sval := (decodeBanks d s k ct).sum ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩
          have hsval_eq : rg13.getD 25 0 = sval.val := h13_25
          have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
          let ARel (a0 : ℕ) (ct1 ct2 : List Bool) : Prop :=
            ct2.length = ct1.length ∧
              (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
                (decodeBanks d s k ct2).out ℓ' g' =
                  (decodeBanks d s k ct1).out ℓ' g' +
                    if ℓ'.val = L ∧ g'.val = g then
                      ∑ a : Fin (m + 1), if a0 ≤ a.val ∧ a.val ∈ I.circuit.acceptSet ⟨g, hg⟩ then
                        signedOne sgn *
                          (decodeBanks d s k ct1).tbl ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩
                            (sval - (a.val : ZMod (2 ^ k)))
                      else 0
                    else 0) ∧
              (decodeBanks d s k ct2).sum = (decodeBanks d s k ct1).sum ∧
              (decodeBanks d s k ct2).tbl = (decodeBanks d s k ct1).tbl ∧
              (∀ idx, flatBitCount d s k ≤ idx → ct2.getD idx false = ct1.getD idx false)
          obtain ⟨rg30, ct1, hloopA, hB30, hlen30, hreg30, hCI1,
              hcl1, hout1, hsum1, htbl1, hoth1⟩ :=
            preaches_forLoop_init (P := symCvpProgram c) (w := I.encode) (B := B)
              (lInit := L_accum + 13) (lHead := L_accum + 14) (lBody := L_accum + 15)
              (lInc := L_accum + 29) (lExit := L_accum + 30) (idxReg := 26) (bound := m + 1)
              (boundE := add (reg 2) (const 1)) (by rw [hcodeLen]; decide)
              (by rw [hcodeLen]; decide) (by rw [hcodeLen]; decide)
              (codeAt_sym_accum c 13 (by decide)) (codeAt_sym_accum c 14 (by decide))
              (codeAt_sym_accum c 29 (by decide)) (by simp [symCvpProgram]) hm1B
              (fun rg => LoopInv rg ∧ rg.getD 22 0 = g ∧ rg.getD 25 0 = sval.val)
              (fun _ _ heq ⟨⟨hE_, h19_, h20_⟩, h22_, h25_⟩ =>
                ⟨⟨hE_.of_eq (by omega) heq, (heq 19 (by omega)).trans h19_,
                  (heq 20 (by omega)).trans h20_⟩, (heq 22 (by omega)).trans h22_,
                 (heq 25 (by omega)).trans h25_⟩)
              (fun _ ⟨⟨hE_, _, _⟩, _, _⟩ => by
                simp only [eval_add, eval_reg, eval_const, hE_.setup.r2]; rfl)
              CatOk ARel
              (fun ct_ _ => ⟨rfl, fun _ _ => by
                simp [show ∀ a : Fin (m + 1), ¬ m + 1 ≤ a.val by omega], rfl, rfl,
                fun _ _ => rfl⟩)
              (fun a ha rgA ctA hBA hlenA h26A ⟨hLA, h22A, h25A⟩ hCA => by
                have hs15 := pstep_inRead (w := I.encode) (cat := ctA) hBA hlenA
                  (by rw [hcodeLen]; decide) (codeAt_sym_accum c 15 (by decide))
                have hab := I.getElem?_encode_accept hg ha
                simp only [eval_add, eval_mul, eval_reg, eval_const, hLA.1.setup.r8, h22A,
                  hLA.1.setup.r2, h26A, hab] at hs15
                by_cases hmem : a ∈ I.circuit.acceptSet ⟨g, hg⟩
                · simp only [hmem, decide_true] at hs15
                  have ha_lt_2k : a < 2 ^ k := by
                    have hlt : m < 2 ^ k := Nat.lt_pow_succ_log_self (b := 2) (by decide) m
                    omega
                  have hsub_val : (sval.val + 2 ^ k - a) % 2 ^ k =
                      (sval - (a : ZMod (2 ^ k))).val := by
                    have hcast : (((sval.val + 2 ^ k - a) % 2 ^ k : ℕ) : ZMod (2 ^ k)) =
                        sval - (a : ZMod (2 ^ k)) := by
                      rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
                        ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
                    rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k))]
                  let diffVal := (sval - (a : ZMod (2 ^ k))).val
                  have hdiff_lt : diffVal < 2 ^ k := ZMod.val_lt _
                  have hdiff_slot : 2 + diffVal < 2 ^ k + 2 := by omega
                  have hdiff_B : 2 + diffVal ≤ B := by
                    dsimp only [k, m] at hdiff_lt; omega
                  have hs16 := pstep_assign (w := I.encode) (cat := ctA) hBA hlenA
                    (by rw [hcodeLen]; decide) (codeAt_sym_accum c 16 (by decide))
                  have hsub_val' : (sval.val + 2 ^ (Nat.log 2 I.circuit.maxFanIn + 1) - a) %
                      2 ^ (Nat.log 2 I.circuit.maxFanIn + 1) = diffVal := hsub_val
                  simp only [eval_add, eval_const, eval_mod, eval_sub, eval_reg, h25A, hLA.1.r12,
                    h26A, hsub_val'] at hs16
                  let rg17 := rgA.set 27 (2 + diffVal)
                  have h17_lt27 : ∀ i < 27, rg17.getD i 0 = rgA.getD i 0 := fun i hi => by
                    simp [rg17, List.getD_eq_getElem?_getD,
                      List.getElem?_set_ne (show 27 ≠ i by omega)]
                  obtain ⟨rg29, ct2, haddRun, hB29, hlen29, hreg29, hcl2, hof2, hoth2⟩ :=
                    reaches_addCellBlock haddCode (by rw [hcodeLen]; decide) rfl
                      (ss := 2 + diffVal) (ds := 0)
                      (Nat.lt_succ_of_le hLle) hg hdiff_slot
                      (Nat.lt_succ_of_le hLle) hg (Nat.zero_lt_succ _)
                      (by intro heq; simp at heq) hkB sgn
                      (fun x => x.getD 19 0 = L ∧ x.getD 22 0 = g ∧ x.getD 27 0 = 2 + diffVal)
                      (fun _ _ heq ⟨h1, h2, h3⟩ =>
                        ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2,
                         (heq 27 (by omega)).trans h3⟩)
                      (fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, h1, h2, rfl⟩)
                      rg17 ctA (mem_set_le hBA hdiff_B) (by simp [rg17, hlenA, symCvpProgram])
                      (by rw [h17_lt27 1 (by omega), hLA.1.setup.r1])
                      (by rw [h17_lt27 11 (by omega), hLA.1.r11])
                      (by rw [h17_lt27 12 (by omega), hLA.1.r12])
                      (by rw [h17_lt27 20 (by omega), hLA.2.2])
                      ⟨by rw [h17_lt27 19 (by omega), hLA.2.1],
                       by rw [h17_lt27 22 (by omega), h22A],
                       List.getD_set_self (show 27 < rgA.length by simp [hlenA, symCvpProgram])⟩ hCA
                  have hcell_ne : ∀ (ℓ' : Fin (d + 1)) (g' : Fin s) (slot' : ℕ),
                      slot' < 2 ^ k + 2 → (ℓ'.val, g'.val, slot') ≠ (L, g, 0) →
                      cellBits s k ct2 ℓ'.val g'.val slot' =
                        cellBits s k ctA ℓ'.val g'.val slot' := by
                    intro ℓ' g' slot' hslot' hne
                    funext b
                    exact hoth2 _ fun b' hb' heq => by
                      obtain ⟨h1, h2, h3, _⟩ :=
                        bankBitAddr_inj g'.isLt hslot' b.isLt hg (Nat.zero_lt_succ _) hb' heq
                      exact hne (by simp [h1, h2, h3])
                  have hsum2 : (decodeBanks d s k ct2).sum = (decodeBanks d s k ctA).sum := by
                    funext ℓ' g'; simp only [decodeBanks_sum_eq]
                    rw [hcell_ne ℓ' g' 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))
                      (by intro h; simp at h)]
                  have htbl2 : (decodeBanks d s k ct2).tbl = (decodeBanks d s k ctA).tbl := by
                    funext ℓ' g' y; simp only [decodeBanks_tbl_eq]
                    have hylt : 2 + y.val < 2 ^ k + 2 := by have := ZMod.val_lt y; omega
                    rw [hcell_ne ℓ' g' (2 + y.val) hylt (by intro heq; simp at heq)]
                  refine ⟨rg29, ct2, (hs15.trans hs16).trans haddRun, hB29, hlen29,
                    fun i hi => by rw [hreg29 i (by omega), h17_lt27 i (by omega)],
                    show flatBitCount d s k ≤ ct2.length by rw [hcl2]; exact hCA,
                    fun ct' ⟨hcl', hout', hsum', htbl', hoth'⟩ =>
                      ⟨hcl'.trans hcl2, fun ℓ' g' => ?_, hsum'.trans hsum2, htbl'.trans htbl2,
                        fun idx hidx => (hoth' idx hidx).trans (hoth2 idx fun b hb heq => by
                          have hlt := bankBitAddr_lt (d := d) (Nat.lt_succ_of_le hLle) hg
                            (Nat.zero_lt_succ _) hb
                          exact absurd (heq ▸ hlt) (not_lt_of_ge hidx))⟩⟩
                  rw [hout', htbl2]
                  by_cases hlg : ℓ'.val = L ∧ g'.val = g
                  · rcases hlg with ⟨hℓe, hge⟩
                    simp only [hℓe, hge, and_self, ↓reduceIte, decodeBanks_out_eq, hof2, add_assoc]
                    congr 1
                    let aFin : Fin (m + 1) := ⟨a, ha⟩
                    conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ aFin)]
                    conv_lhs =>
                      arg 2; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ aFin)]
                    simp only [Nat.not_succ_le_self, false_and, ↓reduceIte, zero_add,
                      show a ≤ aFin.val by simp [aFin], hmem, and_self, decodeBanks_tbl_eq,
                      diffVal, aFin]
                    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun b hb => ?_)
                    have hne : b.val ≠ a := fun h => Finset.ne_of_mem_erase hb (Fin.ext h)
                    have hiff : (a + 1 ≤ b.val ∧ b.val ∈ I.circuit.acceptSet ⟨g, hg⟩) ↔
                        (a ≤ b.val ∧ b.val ∈ I.circuit.acceptSet ⟨g, hg⟩) :=
                      ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
                    exact if_congr hiff rfl rfl
                  · have hout_eq : (decodeBanks d s k ct2).out ℓ' g' =
                        (decodeBanks d s k ctA).out ℓ' g' := by
                      simp only [decodeBanks_out_eq]
                      rw [hcell_ne ℓ' g' 0 (Nat.zero_lt_succ _)
                        (fun heq => hlg ⟨by simpa using congrArg Prod.fst heq,
                          by simpa using congrArg (fun p => p.2.1) heq⟩)]
                    simp [hlg, hout_eq]
                · simp only [hmem, decide_false] at hs15
                  refine ⟨rgA, ctA, hs15, hBA, hlenA, fun _ _ => rfl, hCA,
                    fun ct' ⟨hcl', hout', hsum', htbl', hoth'⟩ =>
                      ⟨hcl', fun ℓ' g' => ?_, hsum', htbl', hoth'⟩⟩
                  rw [hout']; congr 1
                  by_cases hlg : ℓ'.val = L ∧ g'.val = g
                  · simp only [hlg, and_self, ↓reduceIte]
                    refine Finset.sum_congr rfl fun b _ => ?_
                    by_cases hba : b.val = a
                    · simp [hba, hmem]
                    · have hiff : (a + 1 ≤ b.val ∧ b.val ∈ I.circuit.acceptSet ⟨g, hg⟩) ↔
                          (a ≤ b.val ∧ b.val ∈ I.circuit.acceptSet ⟨g, hg⟩) :=
                        ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
                      exact if_congr hiff rfl rfl
                  · simp [hlg])
              rg13 ct hB13 hlen13
              ⟨⟨hEG.of_eq (by omega) h13_lt25, (h13_lt25 19 (by omega)).trans h19G,
                (h13_lt25 20 (by omega)).trans h20G⟩, (h13_lt25 22 (by omega)).trans h22G, hsval_eq⟩
              hCG
          have hsum_acc :
              (∑ a : Fin (m + 1), if 0 ≤ a.val ∧ a.val ∈ I.circuit.acceptSet ⟨g, hg⟩ then
                signedOne sgn * (decodeBanks d s k ct).tbl ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩
                  (sval - (a.val : ZMod (2 ^ k))) else 0) =
              signedOne sgn * ∑ a ∈ I.circuit.acceptSet ⟨g, hg⟩,
                (decodeBanks d s k ct).tbl ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩
                  (sval - (a : ZMod (2 ^ k))) := by
            simp only [Nat.zero_le, true_and]
            rw [Fin.sum_univ_eq_sum_range (fun a => if a ∈ I.circuit.acceptSet ⟨g, hg⟩ then
              signedOne sgn * (decodeBanks d s k ct).tbl ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩
                (sval - (a : ZMod (2 ^ k))) else 0) (m + 1), ← Finset.sum_filter, Finset.mul_sum]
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
            fun i hi => by rw [hreg30 i (by omega), h13_lt25 i (by omega)], hCI1,
            fun ct' ⟨hcl', hout', hsum', htbl', hoth'⟩ =>
              ⟨hcl'.trans hcl1, fun ℓ' g' => ?_, hsum'.trans hsum1, htbl'.trans htbl1,
                fun idx hidx => (hoth' idx hidx).trans (hoth1 idx hidx)⟩⟩
          rw [hout', hout1, hsum1, htbl1, add_assoc]; congr 1
          by_cases hlg : ℓ'.val = L ∧ g'.val = g
          · rcases hlg with ⟨hℓe, hge⟩
            have hℓf : ℓ' = ⟨L, Nat.lt_succ_of_le hLle⟩ := Fin.ext hℓe
            have hgf : g' = ⟨g, hg⟩ := Fin.ext hge
            subst hℓf hgf
            simp only [show ¬ g + 1 ≤ g by omega, and_false, false_and, ↓reduceIte, add_zero,
              le_refl, hact, and_self]
            exact hsum_acc
          · simp only [hlg, ↓reduceIte, zero_add]
            have hiff : (ℓ'.val = L ∧ g + 1 ≤ g'.val ∧
                (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L)) ↔
                (ℓ'.val = L ∧ g ≤ g'.val ∧
                (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L)) := by
              refine ⟨fun h => ⟨h.1, by omega, h.2.2⟩, fun h => ⟨h.1, ?_, h.2.2⟩⟩
              have : g'.val ≠ g := fun heq => hlg ⟨h.1, heq⟩; omega
            exact if_congr hiff rfl rfl
        · simp only [hact, ↓reduceIte] at hgrd
          refine ⟨rgG, ct, hgrd, hBG, hlenG, fun _ _ => rfl, hCG,
            fun ct' ⟨hcl', hout', hsum', htbl', hoth'⟩ =>
              ⟨hcl', fun ℓ' g' => ?_, hsum', htbl', hoth'⟩⟩
          rw [hout']; congr 1
          have hiff : (ℓ'.val = L ∧ g + 1 ≤ g'.val ∧
              (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L)) ↔
              (ℓ'.val = L ∧ g ≤ g'.val ∧
              (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L)) := by
            refine ⟨fun h => ⟨h.1, by omega, h.2.2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, ?_, h3⟩⟩
            by_contra hne
            have hgf : g' = ⟨g, hg⟩ := Fin.ext (show g'.val = g by omega)
            subst hgf; exact hact h3
          exact if_congr hiff rfl rfl)
      rg cat hB hlen hE h19 h20 hclen
  refine ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ?_, hoth'⟩
  refine LayerBankState.ext ?_ hsum' htbl'
  funext ℓ' g'
  rw [hout' ℓ' g']
  simp only [accumLookup, LayerBankState.addOut, Function.update_apply, Nat.zero_le, true_and]
  by_cases hℓ : ℓ' = ⟨L, Nat.lt_succ_of_le hLle⟩
  · subst hℓ; dsimp only [d, s, k]; simp
  · have hne : ℓ'.val ≠ L := fun h => hℓ (Fin.ext h)
    dsimp only [d, s, k]; simp [hℓ, hne]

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
    (hl₁ : l₁ ≤ L_codeLen) (hl₂ : l₂ ≤ L_codeLen)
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
  obtain ⟨hs12, hBC, hlenC, hC_ne, hC_20, hC_21⟩ := symCvp_assign_pair c (cat := ct)
    (v₁ := if sgn then 1 else 0) (v₂ := tag) hB hlen hl₁ hl₂ hi₁ hi₂ he₁ hsgnB he₂ htagB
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
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  have hLpos : 1 ≤ k' + 1 := by omega
  have hdir_div := encodeSymFrame_div9 dir hph
  have hph_mod := encodeSymFrame_mod9 dir hph
  have hs7 := pstep_lt (w := I.encode) (cat := cat) hB4 hlen4 (by rw [hcodeLen]; decide)
    (codeAt_sym_dispatch c 7 (by decide))
  simp only [eval_mod, eval_reg, eval_const, h4_18, hph_mod, hph8, ↓reduceIte] at hs7
  have hs10 := pstep_lt (w := I.encode) (cat := cat) hB4 hlen4 (by rw [hcodeLen]; decide)
    (codeAt_sym_dispatch c 10 (by decide))
  simp only [eval_const, eval_mod, eval_reg, h4_18, hph_mod, heven,
    Nat.lt_irrefl, ↓reduceIte] at hs10
  have hs11 := pstep_lt (w := I.encode) (cat := cat) hB4 hlen4 (by rw [hcodeLen]; decide)
    (codeAt_sym_dispatch c 11 (by decide))
  simp only [eval_const, eval_mod, eval_reg, h4_18, hph_mod, hphpos, ↓reduceIte] at hs11
  obtain ⟨rgX, ct1, hadd1, hBX, hlenX, hX_lt20, hX21, hcl1, hdec1', hoth1⟩ :=
    symCvp_addChildSums_call c I (tag := ph / 2) hLle hsB hm1B hkB true (by decide) (by decide)
      (codeAt_sym_dispatch c 14 (by decide)) (codeAt_sym_dispatch c 15 (by decide)) r4 cat hB4
      hlen4 hE4 h4_19 rfl (by simp only [↓reduceIte]; omega)
      (by simp only [eval_div, eval_mod, eval_reg, eval_const,
            List.getD_set_ne (show 20 ≠ 18 by decide), h4_18, hph_mod])
      (by omega) hclen
  have hpreX := ((hs7.trans hs10).trans hs11).trans hadd1
  have hs25 := pstep_lt (w := I.encode) (cat := ct1) hBX hlenX (by rw [hcodeLen]; decide)
    (codeAt_sym_addCh c 25 (by decide))
  simp only [eval_const, eval_reg, hX21, show 0 < ph / 2 by omega, ↓reduceIte] at hs25
  have hs26 := pstep_lt (w := I.encode) (cat := ct1) hBX hlenX (by rw [hcodeLen]; decide)
    (codeAt_sym_addCh c 26 (by decide))
  simp only [eval_reg, eval_const, hX21] at hs26
  have hdiv3 : ph / 2 = 1 ∨ ph / 2 = 2 ∨ ph / 2 = 3 := by omega
  rcases hdiv3 with h1 | h2 | h3
  · simp only [h1, show 1 < 2 by decide, ↓reduceIte] at hs26
    obtain ⟨hs29, hBM0, hlenM0, hM_ne, hM_20⟩ := symCvp_assign_step c (cat := ct1)
      (v := if dir then 1 else 0) hBX hlenX (by decide) (codeAt_sym_addCh c 29 (by decide))
      (by simp only [eval_div, eval_reg, eval_const, hX_lt20 18 (by omega), h4_18, hdir_div])
      (by split_ifs <;> omega)
    have hM_lt20 : ∀ i < 20, (rgX.set 20 (if dir then 1 else 0)).getD i 0 = r4.getD i 0 :=
      fun i hi => (hM_ne i (by omega)).trans (hX_lt20 i hi)
    obtain ⟨rgM, ct2, hmid, hBM, hlenM, hregM, hcl2, hdec2, hoth2⟩ :=
      reaches_accumLookup c I hLpos hLle hsB hm1B hkB h2k2B dir _ ct1 hBM0 hlenM0
        (hE4.of_eq (k := 13) le_rfl fun i hi => hM_lt20 i (by omega))
        ((hM_lt20 19 (by omega)).trans h4_19) (hM_20 (by decide)) (hcl1.symm ▸ hclen)
    refine ⟨rgM, ct2, (((hpreX.trans hs25).trans hs26).trans hs29).trans hmid, hBM, hlenM,
      fun i hi => (hregM i (by omega)).trans (hM_lt20 i hi), hcl2.trans hcl1, ?_,
      fun idx hidx => (hoth2 idx hidx).trans (hoth1 idx hidx)⟩
    rw [hdec2, hdec1']; dsimp only [midOp]; simp only [h1, ↓reduceIte]; rfl
  · simp only [h2, show ¬ 2 < 2 by decide, ↓reduceIte] at hs26
    have hs27 := pstep_lt (w := I.encode) (cat := ct1) hBX hlenX (by rw [hcodeLen]; decide)
      (codeAt_sym_addCh c 27 (by decide))
    simp only [eval_reg, eval_const, hX21, h2, show 2 < 3 by decide, ↓reduceIte] at hs27
    obtain ⟨hs30, hBM0, hlenM0, hM_ne, hM_20⟩ := symCvp_assign_step c (cat := ct1) (v := 0) hBX
      hlenX (by decide) (codeAt_sym_addCh c 30 (by decide)) rfl (Nat.zero_le _)
    have hM_lt20 : ∀ i < 20, (rgX.set 20 0).getD i 0 = r4.getD i 0 :=
      fun i hi => (hM_ne i (by omega)).trans (hX_lt20 i hi)
    obtain ⟨rgM, ct2, hmid, hBM, hlenM, hregM, hcl2, hdec2, hoth2⟩ :=
      reaches_bumpTbl c I hLpos hLle hsB hkB (by omega) false _ ct1 hBM0 hlenM0
        (hE4.of_eq (k := 13) le_rfl fun i hi => hM_lt20 i (by omega))
        ((hM_lt20 19 (by omega)).trans h4_19) (hM_20 (by decide)) (hcl1.symm ▸ hclen)
    refine ⟨rgM, ct2, ((((hpreX.trans hs25).trans hs26).trans hs27).trans hs30).trans hmid, hBM,
      hlenM, fun i hi => (hregM i (by omega)).trans (hM_lt20 i hi), hcl2.trans hcl1, ?_,
      fun idx hidx => (hoth2 idx hidx).trans (hoth1 idx hidx)⟩
    rw [hdec2, hdec1']; dsimp only [midOp]
    simp only [h2, show ¬ (2 = 1) by decide, ↓reduceIte]; rfl
  · simp only [h3, show ¬ 3 < 2 by decide, ↓reduceIte] at hs26
    have hs27 := pstep_lt (w := I.encode) (cat := ct1) hBX hlenX (by rw [hcodeLen]; decide)
      (codeAt_sym_addCh c 27 (by decide))
    simp only [eval_reg, eval_const, hX21, h3, show ¬ 3 < 3 by decide, ↓reduceIte] at hs27
    have hs28 := pstep_lt (w := I.encode) (cat := ct1) hBX hlenX (by rw [hcodeLen]; decide)
      (codeAt_sym_addCh c 28 (by decide))
    simp only [eval_reg, eval_const, hX21, h3, show 3 < 4 by decide, ↓reduceIte] at hs28
    have hnotd : 1 - (if dir then 1 else 0) = if !dir then 1 else 0 := by cases dir <;> rfl
    obtain ⟨hs31, hBM0, hlenM0, hM_ne, hM_20⟩ := symCvp_assign_step c (cat := ct1)
      (v := if !dir then 1 else 0) hBX hlenX (by decide) (codeAt_sym_addCh c 31 (by decide))
      (by simp only [eval_sub, eval_const, eval_div, eval_reg, hX_lt20 18 (by omega), h4_18,
            hdir_div, hnotd])
      (by split_ifs <;> omega)
    have hM_lt20 : ∀ i < 20, (rgX.set 20 (if !dir then 1 else 0)).getD i 0 = r4.getD i 0 :=
      fun i hi => (hM_ne i (by omega)).trans (hX_lt20 i hi)
    obtain ⟨rgM, ct2, hmid, hBM, hlenM, hregM, hcl2, hdec2, hoth2⟩ :=
      reaches_accumLookup c I hLpos hLle hsB hm1B hkB h2k2B (!dir) _ ct1 hBM0 hlenM0
        (hE4.of_eq (k := 13) le_rfl fun i hi => hM_lt20 i (by omega))
        ((hM_lt20 19 (by omega)).trans h4_19) (hM_20 (by decide)) (hcl1.symm ▸ hclen)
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
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  have hLpos : 1 ≤ k' + 1 := by omega
  have hdir_div := encodeSymFrame_div9 dir (by decide : 0 < 9)
  have hph_mod := encodeSymFrame_mod9 dir (by decide : 0 < 9)
  have hs7 := pstep_lt (w := I.encode) (cat := cat) hB4 hlen4 (by rw [hcodeLen]; decide)
    (codeAt_sym_dispatch c 7 (by decide))
  simp only [eval_mod, eval_reg, eval_const, h4_18, hph_mod,
    show 0 < 8 by decide, ↓reduceIte] at hs7
  have hs10 := pstep_lt (w := I.encode) (cat := cat) hB4 hlen4 (by rw [hcodeLen]; decide)
    (codeAt_sym_dispatch c 10 (by decide))
  simp only [eval_const, eval_mod, eval_reg, h4_18, hph_mod, show ¬ 0 < 0 % 2 by decide,
    ↓reduceIte] at hs10
  have hs11 := pstep_lt (w := I.encode) (cat := cat) hB4 hlen4 (by rw [hcodeLen]; decide)
    (codeAt_sym_dispatch c 11 (by decide))
  simp only [eval_const, eval_mod, eval_reg, h4_18, hph_mod, Nat.lt_irrefl, ↓reduceIte] at hs11
  obtain ⟨hs123, hBA, hlenA, hA_ne, hA_20, hA_21⟩ := symCvp_assign_pair c (cat := cat)
    (v₁ := if dir then 1 else 0) (v₂ := 1) hB4 hlen4 (by decide) (by decide)
    (codeAt_sym_dispatch c 12 (by decide)) (codeAt_sym_dispatch c 13 (by decide))
    (by simp only [eval_div, eval_reg, eval_const, h4_18, hdir_div])
    (by split_ifs <;> omega) rfl (by omega)
  have hA_lt20 : ∀ i < 20, ((r4.set 20 (if dir then 1 else 0)).set 21 1).getD i 0 = r4.getD i 0 :=
    fun i hi => hA_ne i (by omega) (by omega)
  obtain ⟨rgE, ct1, happ, hBE, hlenE, hregE, hcl1, hdec1, hoth1⟩ :=
    reaches_applyLeaves c I hLle hsB hn1B hkB dir _ cat hBA hlenA
      (hE4.of_eq (k := 13) le_rfl fun i hi => hA_lt20 i (by omega))
      ((hA_lt20 19 (by omega)).trans h4_19) (hA_20 (by decide) (by decide)) hclen
  have hE21 : rgE.getD 21 0 = 1 := (hregE 21 (by omega)).trans (hA_21 (by decide))
  have hsE20 := pstep_lt (w := I.encode) (cat := ct1) hBE hlenE (by rw [hcodeLen]; decide)
    (codeAt_sym_apply c 20 (by decide))
  simp only [eval_const, eval_reg, hE21, Nat.zero_lt_one, ↓reduceIte] at hsE20
  obtain ⟨hsE21, hBB, hlenB, hB_ne, hB_20⟩ := symCvp_assign_step c (cat := ct1) (v := 1) hBE
    hlenE (by decide) (codeAt_sym_apply c 21 (by decide)) rfl (by omega)
  have hB_lt20 : ∀ i < 20, (rgE.set 20 1).getD i 0 = r4.getD i 0 :=
    fun i hi => (hB_ne i (by omega)).trans ((hregE i (by omega)).trans (hA_lt20 i hi))
  obtain ⟨rgM, ct2, hbmp, hBM, hlenM, hregM, hcl2, hdec2, hoth2⟩ :=
    reaches_bumpTbl c I hLpos hLle hsB hkB (by omega) true _ ct1 hBB hlenB
      (hE4.of_eq (k := 13) le_rfl fun i hi => hB_lt20 i (by omega))
      ((hB_lt20 19 (by omega)).trans h4_19) (hB_20 (by decide)) (hcl1.symm ▸ hclen)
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
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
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
  have hs7 := pstep_lt (w := I.encode) (cat := cat) hB4 hlen4 (by rw [hcodeLen]; decide)
    (codeAt_sym_dispatch c 7 (by decide))
  simp only [eval_mod, eval_reg, eval_const, h4_18, hph_mod, hph8, ↓reduceIte] at hs7
  have hs10 := pstep_lt (w := I.encode) (cat := cat) hB4 hlen4 (by rw [hcodeLen]; decide)
    (codeAt_sym_dispatch c 10 (by decide))
  simp only [eval_const, eval_mod, eval_reg, h4_18, hph_mod, hodd, Nat.zero_lt_one,
    ↓reduceIte] at hs10
  let s1 := encodeSymStack (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest)
  obtain ⟨hs16, hB17, hlen17, h17_ne, h17_16'⟩ := symCvp_assign_step c (cat := cat) (v := s1) hB4
    hlen4 (by decide) (codeAt_sym_dispatch c 16 (by decide))
    (by simp only [eval_add, eval_mul, eval_reg, eval_const, h4_16, h4_18, hnext_enc, s1]) hpush1_B
  have h17_18 : (r4.set 16 s1).getD 18 0 = encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩ :=
    (h17_ne 18 (by decide)).trans h4_18
  have h17_16 : (r4.set 16 s1).getD 16 0 = s1 := h17_16' (by decide)
  have hs17 := pstep_lt (w := I.encode) (cat := cat) hB17 hlen17 (by rw [hcodeLen]; decide)
    (codeAt_sym_dispatch c 17 (by decide))
  simp only [eval_const, eval_mod, eval_div, eval_reg, h17_18, hph_mod] at hs17
  let s2 := encodeSymStack (⟨cd, ⟨0, by decide⟩⟩ :: ⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest)
  let r20 := (r4.set 16 s1).set 16 s2
  have hto20 : (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
      ⟨L_dispatch + 17, r4.set 16 s1, cat⟩ ⟨L_dispatch + 20, r20, cat⟩ := by
    have hpush_step : ∀ {l δ : ℕ}, l ≤ L_codeLen →
        (symCvpProgram c).instr l = .assign 16 (add (mul (reg 16) (const 19)) (const δ))
          (L_dispatch + 20) →
        s1 * 19 + δ = s2 →
        (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨l, r4.set 16 s1, cat⟩ ⟨L_dispatch + 20, r20, cat⟩ := fun hl hi hδ =>
      (symCvp_assign_step c (cat := cat) (v := s2) hB17 hlen17 hl hi
        (by simp only [eval_add, eval_mul, eval_reg, eval_const, h17_16, hδ]) hpush2_B).1
    by_cases hdiv0 : ph / 2 % 2 = 0
    · simp only [hdiv0, Nat.lt_irrefl, ↓reduceIte] at hs17
      exact hs17.trans (hpush_step (by decide) (codeAt_sym_dispatch c 18 (by decide))
        (by simp [s2, s1, cd, hdiv0, encodeStackBase, encodeSymFrame]))
    · simp only [show 0 < ph / 2 % 2 by omega, ↓reduceIte] at hs17
      exact hs17.trans (hpush_step (by decide) (codeAt_sym_dispatch c 19 (by decide))
        (by simp [s2, s1, cd, hdiv0, encodeStackBase, encodeSymFrame]))
  have hB20 : ∀ x ∈ r20, x ≤ B := mem_set_le hB17 hpush2_B
  have hlen20 : r20.length = 30 := by simpa [r20] using hlen17
  obtain ⟨hs20, hB', hlen', h20_ne, h20_17'⟩ := symCvp_assign_step c (cat := cat)
    (v := rest.length + 1) hB20 hlen20 (by decide) (codeAt_sym_dispatch c 20 (by decide))
    (by simp only [eval_add, eval_reg, eval_const, r20, List.getD_set_ne (show 16 ≠ 17 by decide),
          h4_17]) hlen_B
  exact ⟨r20.set 17 (rest.length + 1), (((hs7.trans hs10).trans hs16).trans hto20).trans hs20,
    hB', hlen', fun i hi => (h20_ne i (by omega)).trans
      ((List.getD_set_ne (show 16 ≠ i by omega)).trans (h17_ne i (by omega))),
    (h20_ne 16 (by decide)).trans (List.getD_set_self (show 16 < (r4.set 16 s1).length by omega)),
    h20_17' (by decide)⟩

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
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  have hph_mod := encodeSymFrame_mod9 dir (by decide : 8 < 9)
  have hs7 := pstep_lt (w := I.encode) (cat := cat) hB4 hlen4 (by rw [hcodeLen]; decide)
    (codeAt_sym_dispatch c 7 (by decide))
  simp only [eval_mod, eval_reg, eval_const, h4_18, hph_mod, Nat.lt_irrefl, ↓reduceIte] at hs7
  obtain ⟨rgX, ct1, hadd, hBX, hlenX, hX_lt20, hX21, hcl1, hdec1, hoth1⟩ :=
    symCvp_addChildSums_call c I (tag := 4) hLle hsB hm1B hkB true (by decide) (by decide)
      (codeAt_sym_dispatch c 8 (by decide)) (codeAt_sym_dispatch c 9 (by decide)) r4 cat hB4 hlen4
      hE4 h4_19 rfl (by simp only [↓reduceIte]; omega) rfl (by omega) hclen
  have hs25 := pstep_lt (w := I.encode) (cat := ct1) hBX hlenX (by rw [hcodeLen]; decide)
    (codeAt_sym_addCh c 25 (by decide))
  simp only [eval_const, eval_reg, hX21, show 0 < 4 by decide, ↓reduceIte] at hs25
  have hs26 := pstep_lt (w := I.encode) (cat := ct1) hBX hlenX (by rw [hcodeLen]; decide)
    (codeAt_sym_addCh c 26 (by decide))
  simp only [eval_reg, eval_const, hX21, show ¬ 4 < 2 by decide, ↓reduceIte] at hs26
  have hs27 := pstep_lt (w := I.encode) (cat := ct1) hBX hlenX (by rw [hcodeLen]; decide)
    (codeAt_sym_addCh c 27 (by decide))
  simp only [eval_reg, eval_const, hX21, show ¬ 4 < 3 by decide, ↓reduceIte] at hs27
  have hs28 := pstep_lt (w := I.encode) (cat := ct1) hBX hlenX (by rw [hcodeLen]; decide)
    (codeAt_sym_addCh c 28 (by decide))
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
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  obtain ⟨hnext_enc, hpush1_B⟩ := encodeSymStack_push_next h19B dir hph hph8 rest hrest_lt
  obtain ⟨rgX, ct', hadd, hBX, hlenX, hX_lt20, hX21, hcl', hdec', hoth'⟩ :=
    symCvp_addChildSums_call c I hLle hsB hm1B hkB false (by decide) (by decide)
      (codeAt_sym_accum c 31 (by decide)) (codeAt_sym_accum c 32 (by decide)) rgM ctM hBM hlenM
      hEM hM19 rfl (Nat.zero_le _) rfl (Nat.zero_le _) hCM
  have hsX := pstep_lt (w := I.encode) (cat := ct') hBX hlenX (by rw [hcodeLen]; decide)
    (codeAt_sym_addCh c 25 (by decide))
  simp only [eval_const, eval_reg, hX21, Nat.lt_irrefl, ↓reduceIte] at hsX
  obtain ⟨hsP, hB', hlen', hne', hself'⟩ := symCvp_assign_step c (cat := ct') hBX hlenX
    (by decide) (codeAt_sym_dispatch c 21 (by decide))
    (by simp only [eval_add, eval_mul, eval_reg, eval_const, (hX_lt20 16 (by omega)).trans hM16,
          (hX_lt20 18 (by omega)).trans hM18, hnext_enc]) hpush1_B
  exact ⟨_, ct', (hadd.trans hsX).trans hsP, hB', hlen',
    fun i hi => (hne' i (by omega)).trans (hX_lt20 i (by omega)), hself' (by decide),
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
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  have hpos : 0 < encodeSymStack (f :: rest) := encodeStackBase_cons_pos 19 encodeSymFrame f rest
  have hflt : encodeSymFrame f < 18 := encodeSymFrame_lt f
  have h19B' : 19 ^ (d + 1) ≤ B := h19B
  have h19_ge : 19 ≤ B :=
    (calc 19 = 19 ^ 1 := (pow_one 19).symm
      _ ≤ 19 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)).trans h19B'
  have hfB : encodeSymFrame f ≤ B := by omega
  have hrest_B : encodeSymStack rest ≤ B :=
    ((encodeSymStack_lt_pow rest).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))).trans h19B
  -- Steps 0..3: decode `f` into r18, pop stack into r16, compute curL = d - restLen into r19
  have hs0 := pstep_lt (w := I.encode) (cat := cat) hB hlen (by rw [hcodeLen]; decide)
    (codeAt_sym_dispatch c 0 (by decide))
  simp only [eval_const, eval_reg, h16, hpos, ↓reduceIte] at hs0
  have hs1 := pstep_assign (w := I.encode) (cat := cat) hB hlen (by rw [hcodeLen]; decide)
    (codeAt_sym_dispatch c 1 (by decide))
  have hmod : encodeSymStack (f :: rest) % 19 - 1 = encodeSymFrame f :=
    encodeStackBase_cons_mod (by omega) rest
  simp only [eval_sub, eval_mod, eval_reg, eval_const, h16, hmod] at hs1
  let r2 := regs.set 18 (encodeSymFrame f)
  have hB2 : ∀ x ∈ r2, x ≤ B := mem_set_le hB hfB
  have hlen2 : r2.length = 30 := by simp [r2, hlen]
  have hs2 := pstep_assign (w := I.encode) (cat := cat) hB2 hlen2 (by rw [hcodeLen]; decide)
    (codeAt_sym_dispatch c 2 (by decide))
  have hdiv : encodeSymStack (f :: rest) / 19 = encodeSymStack rest :=
    encodeStackBase_cons_div (by omega) rest
  have h2_16 : r2.getD 16 0 = encodeSymStack (f :: rest) := by
    simp [-List.getD_eq_getElem?_getD, r2, List.getD_set_ne (show 18 ≠ 16 by decide),
      h16]
  simp only [eval_div, eval_reg, eval_const, h2_16, hdiv] at hs2
  let r3 := r2.set 16 (encodeSymStack rest)
  have hB3 : ∀ x ∈ r3, x ≤ B := mem_set_le hB2 hrest_B
  have hlen3 : r3.length = 30 := by simp [r3, hlen2]
  have hs3 := pstep_assign (w := I.encode) (cat := cat) hB3 hlen3 (by rw [hcodeLen]; decide)
    (codeAt_sym_dispatch c 3 (by decide))
  have h3_lt16 : ∀ i < 16, r3.getD i 0 = regs.getD i 0 := fun i hi => by
    simp [r3, r2, List.getD_eq_getElem?_getD, List.getElem?_set_ne (show 16 ≠ i by omega),
      List.getElem?_set_ne (show 18 ≠ i by omega)]
  have h3_0 : r3.getD 0 0 = d := (h3_lt16 0 (by omega)).trans hE.setup.r0
  have h3_17 : r3.getD 17 0 = rest.length := by
    simp [-List.getD_eq_getElem?_getD, r3, r2, List.getD_set_ne (show 16 ≠ 17 by decide),
      List.getD_set_ne (show 18 ≠ 17 by decide), h17]
  simp only [eval_sub, eval_reg, h3_0, h3_17] at hs3
  let r4 := r3.set 19 (d - rest.length)
  have hB4 : ∀ x ∈ r4, x ≤ B := mem_set_le hB3 (by omega)
  have hlen4 : r4.length = 30 := by simp [r4, hlen3]
  have h4_lt16 : ∀ i < 16, r4.getD i 0 = regs.getD i 0 := fun i hi => by
    simp [-List.getD_eq_getElem?_getD, r4, List.getD_set_ne (show 19 ≠ i by omega),
      h3_lt16 i hi]
  have h4_16 : r4.getD 16 0 = encodeSymStack rest := by
    simp [r4, r3, List.getD_eq_getElem?_getD, hlen2]
  have h4_17 : r4.getD 17 0 = rest.length := by
    simp [-List.getD_eq_getElem?_getD, r4, List.getD_set_ne (show 19 ≠ 17 by decide),
      h3_17]
  have h4_18 : r4.getD 18 0 = encodeSymFrame f := by
    simp [r4, r3, r2, List.getD_eq_getElem?_getD, hlen]
  have h4_19 : r4.getD 19 0 = d - rest.length := by simp [r4, List.getD_eq_getElem?_getD, hlen3]
  have hpre4 := ((hs0.trans hs1).trans hs2).trans hs3
  have hdir_div : encodeSymFrame f / 9 = if f.dir then 1 else 0 := by
    have := f.phase.isLt; unfold encodeSymFrame; cases f.dir <;> simp
  have hph_mod : encodeSymFrame f % 9 = f.phase.val := by
    have := f.phase.isLt; unfold encodeSymFrame; cases f.dir <;> simp
  have hs4 := pstep_lt (w := I.encode) (cat := cat) hB4 hlen4 (by rw [hcodeLen]; decide)
    (codeAt_sym_dispatch c 4 (by decide))
  simp only [eval_const, eval_reg, h4_19] at hs4
  -- Shared epilogue helpers: L_popRest → L_dispatch and L_pushNext → L_dispatch
  have hdoPop : ∀ (rgP : List ℕ) (ctP : List Bool),
      (∀ x ∈ rgP, x ≤ B) → rgP.length = 30 → (∀ i < 16, rgP.getD i 0 = regs.getD i 0) →
      rgP.getD 16 0 = encodeSymStack rest → rgP.getD 17 0 = rest.length →
      ∃ rg', (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨L_popRest, rgP, ctP⟩ ⟨L_dispatch, rg', ctP⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
        (∀ i < 16, rg'.getD i 0 = regs.getD i 0) ∧
        rg'.getD 16 0 = encodeSymStack rest ∧ (rest ≠ [] → rg'.getD 17 0 = rest.length - 1) := by
    intro rgP ctP hBP hlenP hPlt hP16 hP17
    have hsP := pstep_assign (w := I.encode) (cat := ctP) hBP hlenP (by rw [hcodeLen]; decide)
      (codeAt_sym_dispatch c 22 (by decide))
    simp only [eval_sub, eval_reg, eval_const, hP17] at hsP
    let rg' := rgP.set 17 (rest.length - 1)
    exact ⟨rg', hsP, mem_set_le hBP (by omega), by simp [rg', hlenP],
      fun i hi => by
        simp [-List.getD_eq_getElem?_getD, rg', List.getD_set_ne (show 17 ≠ i by omega),
          hPlt i hi],
      by simp [-List.getD_eq_getElem?_getD, rg', List.getD_set_ne (show 17 ≠ 16 by decide),
        hP16],
      fun _ => by simp [rg', List.getD_eq_getElem?_getD, hlenP]⟩
  cases hk : d - rest.length with
  | zero =>
    have hres_eq : res = (rest, applyLeaves I.circuit I.input ⟨0, Nat.zero_lt_succ _⟩ f.dir
        (decodeBanks d s k cat)) := by
      dsimp only [res, symLayerIterStep]; split
      · rfl
      · omega
    simp only [hk, Nat.lt_irrefl, ↓reduceIte] at hs4
    obtain ⟨hs56, hBA, hlenA, hA_ne, hA_20, hA_21⟩ := symCvp_assign_pair c (cat := cat)
      (v₁ := if f.dir then 1 else 0) (v₂ := 0) hB4 hlen4 (by decide) (by decide)
      (codeAt_sym_dispatch c 5 (by decide)) (codeAt_sym_dispatch c 6 (by decide))
      (by simp only [eval_div, eval_reg, eval_const, h4_18, hdir_div])
      (by split_ifs <;> omega) rfl (Nat.zero_le _)
    have hA_lt20 : ∀ i < 20,
        ((r4.set 20 (if f.dir then 1 else 0)).set 21 0).getD i 0 = r4.getD i 0 :=
      fun i hi => hA_ne i (by omega) (by omega)
    obtain ⟨rgE, cat1, happ, hBE, hlenE, hregE, hcl1, hdec1, hoth1⟩ :=
      reaches_applyLeaves c I (Nat.zero_le d) hsB hn1B hkB f.dir _ cat hBA hlenA
        (hE.of_eq (k := 13) le_rfl fun i hi => (hA_lt20 i (by omega)).trans (h4_lt16 i (by omega)))
        (by rw [hA_lt20 19 (by omega), h4_19, hk]) (hA_20 (by decide) (by decide)) hclen
    have hE21 : rgE.getD 21 0 = 0 := (hregE 21 (by omega)).trans (hA_21 (by decide))
    have hsE := pstep_lt (w := I.encode) (cat := cat1) hBE hlenE (by rw [hcodeLen]; decide)
      (codeAt_sym_apply c 20 (by decide))
    simp only [eval_const, eval_reg, hE21, Nat.lt_irrefl, ↓reduceIte] at hsE
    obtain ⟨rg', hpop, hB', hlen', hlt16', h16', h17'⟩ :=
      hdoPop rgE cat1 hBE hlenE
        (fun i hi => by rw [hregE i (by omega), hA_lt20 i (by omega), h4_lt16 i hi])
        (by rw [hregE 16 (by omega), hA_lt20 16 (by omega), h4_16])
        (by rw [hregE 17 (by omega), hA_lt20 17 (by omega), h4_17])
    rw [hres_eq]
    exact ⟨rg', cat1, ((((hpre4.trans hs4).trans hs56).trans happ).trans hsE).trans hpop,
      hB', hlen', hlt16', h16', h17', hcl1, hdec1, hoth1⟩
  | succ k' =>
    have hLle : k' + 1 ≤ d := by omega
    simp only [hk, Nat.zero_lt_succ, ↓reduceIte] at hs4
    have hpre7 := hpre4.trans hs4
    rcases f with ⟨dir, ⟨ph, hph⟩⟩
    have hE4 : EvalRegs I r4 := hE.of_eq (k := 13) le_rfl (fun i hi => h4_lt16 i (by omega))
    have h4_19' : r4.getD 19 0 = k' + 1 := h4_19.trans hk
    -- Helper: L_afterMid → L_dispatch via `reaches_symIter_finishEven`
    have hfinishEven : ∀ (hph8 : ph < 8) (rgM : List ℕ) (ctM : List Bool),
        (∀ x ∈ rgM, x ≤ B) → rgM.length = 30 → (∀ i < 20, rgM.getD i 0 = r4.getD i 0) →
        flatBitCount d s k ≤ ctM.length →
        ∃ rg' ct',
          (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
            ⟨L_afterMid, rgM, ctM⟩ ⟨L_dispatch, rg', ct'⟩ ∧
          (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
          (∀ i < 16, rg'.getD i 0 = regs.getD i 0) ∧
          rg'.getD 16 0 = encodeSymStack (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
          rg'.getD 17 0 = rest.length ∧
          ct'.length = ctM.length ∧
          decodeBanks d s k ct' =
            addChildSums I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ ⟨k', by omega⟩ false
              (decodeBanks d s k ctM) ∧
          (∀ idx, flatBitCount d s k ≤ idx → ct'.getD idx false = ctM.getD idx false) := by
      intro hph8 rgM ctM hBM hlenM hMlt hCM
      obtain ⟨rg', ct', hrun, hB', hlen', hlt16', h16', h17', hcl', hdec', hoth'⟩ :=
        reaches_symIter_finishEven c I hLle hsB hm1B hkB h19B dir hph hph8 rest (by omega)
          rgM ctM hBM hlenM (hE4.of_eq (k := 13) le_rfl (fun i hi => hMlt i (by omega)))
          ((hMlt 16 (by omega)).trans h4_16) ((hMlt 17 (by omega)).trans h4_17)
          ((hMlt 18 (by omega)).trans h4_18) ((hMlt 19 (by omega)).trans h4_19') hCM
      exact ⟨rg', ct', hrun, hB', hlen',
        fun i hi => (hlt16' i hi).trans ((hMlt i (by omega)).trans (h4_lt16 i hi)),
        h16', h17', hcl', hdec', hoth'⟩
    -- Helper for odd phases `1, 3, 5, 7`
    have hdoOdd : ∀ (hph8 : ph < 8) (hodd : ph % 2 = 1),
        let cd : Bool := decide (ph / 2 % 2 = 0)
        ∃ rg', (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
            ⟨L_dispatch + 7, r4, cat⟩ ⟨L_dispatch, rg', cat⟩ ∧
          (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
          (∀ i < 16, rg'.getD i 0 = regs.getD i 0) ∧
          rg'.getD 16 0 =
            encodeSymStack (⟨cd, ⟨0, by decide⟩⟩ :: ⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
          rg'.getD 17 0 = rest.length + 1 := by
      intro hph8 hodd cd
      obtain ⟨rg', hrun, hB', hlen', hlt, h16', h17'⟩ :=
        reaches_symIter_odd c I h19B dir hph hph8 hodd rest (by omega) r4 cat hB4 hlen4
          h4_16 h4_17 h4_18
      exact ⟨rg', hrun, hB', hlen', fun i hi => (hlt i hi).trans (h4_lt16 i hi), h16', h17'⟩
    -- Helper for phases `2, 4, 6`: delegate `L_dispatch + 7 → L_afterMid` to `reaches_symIter_mid`
    have hdoMid : ∀ (hph8 : ph < 8) (heven : ph % 2 = 0) (hphpos : 0 < ph),
        let midOp :=
          if ph / 2 = 1 then accumLookup I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ dir
          else if ph / 2 = 2 then bumpTbl I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ false
          else accumLookup I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ (!dir)
        ∃ rg' ct',
          (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
            ⟨L_dispatch + 7, r4, cat⟩ ⟨L_dispatch, rg', ct'⟩ ∧
          (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
          (∀ i < 16, rg'.getD i 0 = regs.getD i 0) ∧
          rg'.getD 16 0 = encodeSymStack (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
          rg'.getD 17 0 = rest.length ∧
          ct'.length = cat.length ∧
          decodeBanks d s k ct' =
            addChildSums I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ ⟨k', by omega⟩ false
              (midOp (addChildSums I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ ⟨k', by omega⟩ true
                (decodeBanks d s k cat))) ∧
          (∀ idx, flatBitCount d s k ≤ idx → ct'.getD idx false = cat.getD idx false) := by
      intro hph8 heven hphpos midOp
      obtain ⟨rgM, ct2, hmid, hBM, hlenM, hM_lt20, hcl2, hdec2, hoth2⟩ :=
        reaches_symIter_mid c I hLle hsB hm1B hkB h2k2B h19_ge dir hph hph8 heven hphpos r4 cat
          hB4 hlen4 hE4 h4_18 h4_19' hclen
      obtain ⟨rg', ct', hfin, hB', hlen', hlt16', h16', h17', hcl', hdec', hoth'⟩ :=
        hfinishEven hph8 rgM ct2 hBM hlenM hM_lt20 (by rw [hcl2]; exact hclen)
      exact ⟨rg', ct', hmid.trans hfin, hB', hlen', hlt16', h16', h17', hcl'.trans hcl2,
        by rw [hdec', hdec2], fun idx hidx => (hoth' idx hidx).trans (hoth2 idx hidx)⟩
    -- Unfold `res` on `k' + 1` and dispatch the 9 phases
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
      dsimp only [res, symLayerIterStep]
      split
      · omega
      · rename_i k'' hk''
        have heq : k'' = k' := by omega
        subst heq; rfl
    clear hs0 hs1 hs2 hs3 hs4 hpre4 hmod hdiv hdir_div hph_mod
      hpos hflt hfB hrest_B
    rcases (by omega : ph = 0 ∨ (ph = 1 ∨ ph = 3 ∨ ph = 5 ∨ ph = 7) ∨
        (ph = 2 ∨ ph = 4 ∨ ph = 6) ∨ ph = 8) with h0 | hodd | hmid | h8
    · subst h0
      obtain ⟨rgM, ct2, hp0, hBM, hlenM, hM_lt20, hcl2, hdec2, hoth2⟩ :=
        reaches_symIter_phase0 c I hLle hsB hn1B hkB h2k2B h19_ge dir r4 cat hB4 hlen4
          hE4 h4_18 h4_19' hclen
      obtain ⟨rg', ct', hfin, hB', hlen', hlt16', h16', h17', hcl', hdec', hoth'⟩ :=
        hfinishEven (by decide) rgM ct2 hBM hlenM hM_lt20 (by rw [hcl2]; exact hclen)
      rw [hres_succ]; dsimp only
      exact ⟨rg', ct', (hpre7.trans hp0).trans hfin,
        hB', hlen', hlt16', h16', fun _ => h17', hcl'.trans hcl2,
        by rw [hdec', hdec2], fun idx hidx => (hoth' idx hidx).trans (hoth2 idx hidx)⟩
    · rcases hodd with rfl | rfl | rfl | rfl <;>
      · obtain ⟨rg', hrun, hB', hlen', hlt16', h16', h17'⟩ := hdoOdd (by decide) rfl
        rw [hres_succ]; dsimp only
        exact ⟨rg', cat, hpre7.trans hrun, hB', hlen', hlt16', h16',
          fun _ => h17', rfl, rfl, fun _ _ => rfl⟩
    · rcases hmid with rfl | rfl | rfl <;>
      · obtain ⟨rg', ct', hrun, hB', hlen', hlt16', h16', h17', hcl', hdec', hoth'⟩ :=
          hdoMid (by decide) rfl (by decide)
        rw [hres_succ]; dsimp only
        exact ⟨rg', ct', hpre7.trans hrun, hB', hlen', hlt16', h16',
          fun _ => h17', hcl', by simpa using hdec', hoth'⟩
    · subst h8
      -- phase 8: addChildSums true → L_popRest → L_dispatch
      obtain ⟨rgX, ct1, hp8, hBX, hlenX, hX_lt20, hcl1, hdec1, hoth1⟩ :=
        reaches_symIter_phase8 c I hLle hsB hm1B hkB h19_ge dir r4 cat hB4 hlen4
          hE4 h4_18 h4_19' hclen
      obtain ⟨rg', hpop, hB', hlen', hlt16', h16', h17'⟩ :=
        hdoPop rgX ct1 hBX hlenX
          (fun i hi => (hX_lt20 i (by omega)).trans (h4_lt16 i hi))
          ((hX_lt20 16 (by omega)).trans h4_16)
          ((hX_lt20 17 (by omega)).trans h4_17)
      rw [hres_succ]; dsimp only
      exact ⟨rg', ct1, (hpre7.trans hp8).trans hpop,
        hB', hlen', hlt16', h16', h17', hcl1, hdec1, hoth1⟩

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
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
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
  have hs0 := pstep_lt (w := I.encode) (cat := ct1) hB1 hlen1 (by rw [hcodeLen]; decide)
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
  have hcodeLen : (symCvpProgram c).code.length = L_codeLen := symCvpProgram_code_length c
  have hread0Code : (symCvpProgram c).CodeAt L_driver
      (readCellBlock L_driver (L_driver + 8) (reg 0) (reg 4) (const 0)) := by
    have h1 := codeAt_sym_driver c
    simp only [driverBlock, List.append_assoc] at h1
    exact codeAt_append_left h1
  have hread1Code : (symCvpProgram c).CodeAt (L_driver + 14)
      (readCellBlock (L_driver + 14) (L_driver + 22) (reg 0) (reg 4) (const 0)) := by
    have h1 := codeAt_sym_driver c
    simp only [driverBlock, List.append_assoc] at h1
    have h2 : (symCvpProgram c).CodeAt (L_driver + 8) _ :=
      codeAt_append_right' h1 (by simp [readCellBlock])
    have h3 : (symCvpProgram c).CodeAt (L_driver + 14) _ :=
      codeAt_append_right' h2 (by simp)
    exact codeAt_append_left h3
  have h19B' : 19 ^ (d + 1) ≤ B := h19B
  have h19_ge : 19 ≤ B :=
    (calc 19 = 19 ^ 1 := (pow_one 19).symm
      _ ≤ 19 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)).trans h19B'
  have hreadOut : ∀ {l₀ lExit : ℕ} (rg0 : List ℕ) (ct0 : List Bool),
      (symCvpProgram c).CodeAt l₀ (readCellBlock l₀ lExit (reg 0) (reg 4) (const 0)) →
      l₀ + 7 ≤ L_codeLen → (∀ x ∈ rg0, x ≤ B) → rg0.length = 30 → EvalRegs I rg0 →
      flatBitCount d s k ≤ ct0.length →
      ∃ rg', (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨l₀, rg0, ct0⟩ ⟨lExit, rg', ct0⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧ (∀ i < 25, rg'.getD i 0 = rg0.getD i 0) ∧
        rg'.getD 25 0 = ((decodeBanks d s k ct0).out ⟨d, Nat.lt_succ_self d⟩ I.outGate).val :=
    fun rg0 ct0 hcode hl hB0 hlen0 hE0 hcl0 =>
      reaches_readCellBlock hcode (hcodeLen.symm ▸ hl) rfl (slot := 0) (Nat.lt_succ_self d)
        I.outGate.isLt (Nat.zero_lt_succ _) hkB (by omega)
        (fun a => a.getD 0 0 = d ∧ a.getD 4 0 = I.outGate.val)
        (fun _ _ heq ⟨h1, h2⟩ => ⟨(heq 0 (by omega)).trans h1, (heq 4 (by omega)).trans h2⟩)
        (fun _ ⟨h1, h2⟩ => ⟨h1, h2, rfl⟩)
        rg0 ct0 hB0 hlen0 hE0.setup.r1 hE0.r11 hE0.r12 ⟨hE0.setup.r0, hE0.setup.r4⟩ hcl0
  -- Step 1: Read initial `rho = (out d outGate).val`
  obtain ⟨rg8, hread0, hB8, hlen8, h8_lt25, h8_25⟩ :=
    hreadOut regs τ hread0Code (by decide) hB hlen hE hclen
  let st0 := decodeBanks d s k τ
  let top : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  let rho := st0.out top I.outGate
  have hrho_eq : rg8.getD 25 0 = rho.val := h8_25
  have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
  have hrho_B : rho.val ≤ B := by
    have hlt := ZMod.val_lt rho
    dsimp only [k, m] at hlt
    omega
  -- Helper for 3 constant assignments `(r15 := p, r16 := stk, r17 := 0)` before `symPass`
  have hsetPass : ∀ {l₀ pVal stkVal : ℕ} (rg0 : List ℕ) (ct0 : List Bool),
      l₀ ≤ L_codeLen → l₀ + 1 ≤ L_codeLen → l₀ + 2 ≤ L_codeLen →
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
    intro l₀ pVal stkVal rg0 ct0 hl0 hl1 hl2 hi0 hi1 hi2 hB0 hlen0 hpB hsB'
    obtain ⟨h01, hB2, hlen2, h2_ne, h2_15, h2_16⟩ := symCvp_assign_pair c (cat := ct0)
      (v₁ := pVal) (v₂ := stkVal) hB0 hlen0 hl0 hl1 hi0 hi1 rfl hpB rfl hsB'
    obtain ⟨h2, hB3, hlen3, h3_ne, h3_17⟩ :=
      symCvp_assign_step c (cat := ct0) (v := 0) hB2 hlen2 hl2 hi2 rfl (Nat.zero_le _)
    exact ⟨h01.trans h2, hB3, hlen3,
      fun i hi => (h3_ne i (by omega)).trans (h2_ne i (by omega) (by omega)),
      (h3_ne 15 (by decide)).trans (h2_15 (by decide) (by decide)),
      (h3_ne 16 (by decide)).trans (h2_16 (by decide)), h3_17 (by decide)⟩
  -- Steps 8..12: set rho, ans := 0, pass := 0, stk := 10, restLen := 0 → L_dispatch
  obtain ⟨hs89, hB10, hlen10, h10_ne, h10_13, h10_14⟩ := symCvp_assign_pair c (cat := τ)
    (v₁ := rho.val) (v₂ := 0) hB8 hlen8 (by decide) (by decide)
    (codeAt_sym_driver c 8 (by decide)) (codeAt_sym_driver c 9 (by decide))
    (by simp only [eval_reg, hrho_eq]) hrho_B rfl (Nat.zero_le _)
  obtain ⟨hs1012, hBF0, hlenF0, hF0_lt15, hF0_15, hF0_16, hF0_17⟩ :=
    hsetPass ((rg8.set 13 rho.val).set 14 0) τ (l₀ := L_driver + 10) (by decide) (by decide)
      (by decide) (codeAt_sym_driver c 10 (by decide)) (codeAt_sym_driver c 11 (by decide))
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
  have hs13 := pstep_lt (w := I.encode) (cat := catPlus) hBF hlenF (by rw [hcodeLen]; decide)
    (codeAt_sym_driver c 13 (by decide))
  simp only [eval_const, eval_reg, hF15, Nat.lt_irrefl, ↓reduceIte] at hs13
  have hEF : EvalRegs I rgF :=
    hE.of_eq le_rfl (fun i hi => (hFlt16 i (by omega)).trans (hF_lt13 i hi))
  obtain ⟨rg22, hread1, hB22, hlen22, h22_lt25, h22_25⟩ :=
    hreadOut rgF catPlus hread1Code (by decide) hBF hlenF hEF (hclPlus.symm ▸ hclen)
  let rho' := (decodeBanks d s k catPlus).out top I.outGate
  have hrho'_eq : rg22.getD 25 0 = rho'.val := h22_25
  have h22_13 : rg22.getD 13 0 = rho.val := (h22_lt25 13 (by omega)).trans hF13
  have h22_14 : rg22.getD 14 0 = 0 := (h22_lt25 14 (by omega)).trans hF14
  have hdiff_iff : rho'.val ≠ rho.val ↔ I.eval = true := by
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le _))
    have hm : I.circuit.maxFanIn < 2 ^ k := Nat.lt_pow_succ_log_self (b := 2) (by decide) m
    have htop :=
      congrArg Prod.fst (evalTopBank_eq (N := 2 ^ k) I.circuit h2 hm I.input I.outGate st0)
    simp only [evalTopBank] at htop
    have hne_iff : rho'.val ≠ rho.val ↔ rho' ≠ rho := not_congr ⟨fun h => ZMod.val_injective _ h,
      fun h => congrArg ZMod.val h⟩
    have hrp : rho' = (layerExec I.circuit I.input d le_rfl true st0).out top I.outGate := by
      dsimp only [rho', st0]; rw [hdecPlus]
    have htop' : decide ((layerExec I.circuit I.input d le_rfl true st0).out top I.outGate ≠ rho) =
        I.eval := by
      simpa only [evalTopBank, SymCircuitValueInstance.eval, rho, top, d] using htop
    rw [hne_iff, hrp, ← htop', decide_eq_true_eq]
  let rg25 := if rho'.val ≠ rho.val then rg22.set 14 1 else rg22
  have hto25 : (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
      ⟨L_driver + 22, rg22, catPlus⟩ ⟨L_driver + 25, rg25, catPlus⟩ := by
    have hs22 := pstep_lt (w := I.encode) (cat := catPlus) hB22 hlen22 (by rw [hcodeLen]; decide)
      (codeAt_sym_driver c 22 (by decide))
    simp only [eval_reg, hrho'_eq, h22_13] at hs22
    by_cases hlt1 : rho'.val < rho.val
    · have hne : rho'.val ≠ rho.val := by omega
      simp only [hlt1, ↓reduceIte] at hs22
      have hs24 := pstep_assign (w := I.encode) (cat := catPlus) hB22 hlen22
        (by rw [hcodeLen]; decide)
        (codeAt_sym_driver c 24 (by decide))
      simp only [eval_const] at hs24
      dsimp only [rg25]; rw [ite_eq_left_iff.mpr (fun h => absurd hne h)]
      exact hs22.trans hs24
    · simp only [hlt1, ↓reduceIte] at hs22
      have hs23 := pstep_lt (w := I.encode) (cat := catPlus) hB22 hlen22 (by rw [hcodeLen]; decide)
        (codeAt_sym_driver c 23 (by decide))
      simp only [eval_reg, h22_13, hrho'_eq] at hs23
      by_cases hlt2 : rho.val < rho'.val
      · have hne : rho'.val ≠ rho.val := by omega
        simp only [hlt2, ↓reduceIte] at hs23
        have hs24 := pstep_assign (w := I.encode) (cat := catPlus) hB22 hlen22
          (by rw [hcodeLen]; decide) (codeAt_sym_driver c 24 (by decide))
        simp only [eval_const] at hs24
        dsimp only [rg25]; rw [ite_eq_left_iff.mpr (fun h => absurd hne h)]
        exact (hs22.trans hs23).trans hs24
      · have heq : ¬ rho'.val ≠ rho.val := by omega
        simp only [hlt2, ↓reduceIte] at hs23
        dsimp only [rg25]; rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]
        exact hs22.trans hs23
  have hB25 : ∀ x ∈ rg25, x ≤ B := by
    dsimp only [rg25]; split_ifs
    · exact mem_set_le hB22 (by omega)
    · exact hB22
  have hlen25 : rg25.length = 30 := by dsimp only [rg25]; split_ifs <;> simp [hlen22]
  have h25_lt13 : ∀ i < 13, rg25.getD i 0 = regs.getD i 0 := fun i hi => by
    dsimp only [rg25]; split_ifs
    · simp [-List.getD_eq_getElem?_getD, List.getD_set_ne (show 14 ≠ i by omega),
        h22_lt25 i (by omega), hFlt16 i (by omega), hF_lt13 i hi]
    · exact (h22_lt25 i (by omega)).trans ((hFlt16 i (by omega)).trans (hF_lt13 i hi))
  have h25_14 : rg25.getD 14 0 = if I.eval then 1 else 0 := by
    cases hev : I.eval with
    | true =>
      have hne : rho'.val ≠ rho.val := hdiff_iff.mpr hev
      dsimp only [rg25]; rw [ite_eq_left_iff.mpr (fun h => absurd hne h)]
      exact List.getD_set_self (by omega)
    | false =>
      have hne : ¬ rho'.val ≠ rho.val := fun h => by
        have := hdiff_iff.mp h; rw [hev] at this; cases this
      dsimp only [rg25]; rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
      exact h22_14
  -- Step 4: Backward pass (`pass := 1`, `stk := 1`, `restLen := 0`) restoring `τ` bit-for-bit
  obtain ⟨hs2527, hBB0, hlenB0, hB0_lt15, hB0_15, hB0_16, hB0_17⟩ :=
    hsetPass rg25 catPlus (l₀ := L_driver + 25) (by decide) (by decide) (by decide)
      (codeAt_sym_driver c 25 (by decide)) (codeAt_sym_driver c 26 (by decide))
      (codeAt_sym_driver c 27 (by decide)) hB25 hlen25 (by omega) (by omega)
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
  have hs13b := pstep_lt (w := I.encode) (cat := catRest) hBB hlenB (by rw [hcodeLen]; decide)
    (codeAt_sym_driver c 13 (by decide))
  simp only [eval_const, eval_reg, hB15, Nat.zero_lt_one, ↓reduceIte] at hs13b
  have hs28 := pstep_lt (w := I.encode) (cat := catRest) hBB hlenB (by rw [hcodeLen]; decide)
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
  have hB6 : (L + 1) ^ 6 ≤ (L + 1) ^ (10 * c + 6) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB2 : (L + 1) ^ 2 ≤ (L + 1) ^ (10 * c + 6) :=
    (Nat.pow_le_pow_right (by omega) (by decide)).trans hB6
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
    have h19_32 : 19 ^ (d + 1) ≤ 32 ^ (d + 1) := Nat.pow_le_pow_left (by decide) _
    have h32_cap : 32 ^ (d + 1) ≤ 32 * (2 ^ (Nat.log2 L + 1)) ^ (5 * c) := by
      calc 32 ^ (d + 1) = 32 * 32 ^ d := by rw [pow_succ, mul_comm]
        _ ≤ 32 * 32 ^ (c * (Nat.log2 L + 1)) :=
            Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by decide) hVW.depth_cap)
        _ = 32 * (2 ^ 5) ^ (c * (Nat.log2 L + 1)) := by rfl
        _ = 32 * (2 ^ (Nat.log2 L + 1)) ^ (5 * c) := by
            rw [← pow_mul, ← pow_mul]; congr 2; ring
    have h2log : 2 ^ (Nat.log2 L + 1) ≤ (L + 1) ^ 2 := by
      have h1 : 2 ^ (Nat.log2 L + 1) ≤ 2 * (L + 1) := Nat.two_pow_log2_succ_le L
      rw [sq]; dsimp only [L] at h1 ⊢; omega
    have h32_sq : 32 ≤ (L + 1) ^ 2 := by
      have h6 : 6 * 6 ≤ (L + 1) * (L + 1) := Nat.mul_le_mul (by omega) (by omega)
      rw [sq]; omega
    calc 19 ^ (d + 1) ≤ 32 * (2 ^ (Nat.log2 L + 1)) ^ (5 * c) := h19_32.trans h32_cap
      _ ≤ (L + 1) ^ 2 * ((L + 1) ^ 2) ^ (5 * c) :=
          Nat.mul_le_mul h32_sq (Nat.pow_le_pow_left h2log _)
      _ = (L + 1) ^ (10 * c + 2) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ (L + 1) ^ (10 * c + 6) := Nat.pow_le_pow_right (by omega) (by omega)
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
        d' = d ∧ s' = s ∧ m' = m ∧ n' = n ∧ out' = out := by
      intro d' s' m' n' out' hv
      have h1 : w = SymCircuitValueInstance.headerBits d s m n out ++
          w.drop (d + s + m + n + out + 5) := by rw [← hhdrW, List.take_append_drop]
      have h2 : w = SymCircuitValueInstance.headerBits d' s' m' n' out' ++
          w.drop (d' + s' + m' + n' + out' + 5) := by rw [← hv.hdr_eq, List.take_append_drop]
      obtain ⟨a, b, c', d_, e, _⟩ :=
        SymCircuitValueInstance.headerBits_prefix_inj (h2.symm.trans h1)
      exact ⟨a, b, c', d_, e⟩
    -- Validate depthBits
    rcases reaches_valDepth c hlenW hsB hdB rgV τ hBV hlenV hS with
      ⟨hDMono, rgL, hrunD, hBL, hlenL, hSL⟩ | ⟨hnD, rgR, hrunD, hBR, hlenR⟩
    · -- Validate leafBits
      rcases reaches_valLeaf c hlenW hsB hn2B rgL τ hBL hlenL hSL with
        ⟨hLeafCnt, rgCA, hrunL, hBCA, hlenCA, hSCA⟩ | ⟨hnL, rgR, hrunL, hBR, hlenR⟩
      · -- Validate childBits and acceptBits
        rcases reaches_valCA c hlenW hdB hsB hm1B hmsB rgCA τ hBCA hlenCA hSCA with
          ⟨hCAOk, rgK, hrunCA, hBK, hlenK, hSK⟩ | ⟨hnCA, rgR, hrunCA, hBR, hlenR⟩
        · -- Assemble ValidWord and reconstruct unique I : SymCircuitValueInstance
          have hCA_pos : ∀ {g}, g < s →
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
            have h := hCAOk g hg
            have hni : ¬ (d = 0 ∨ w.getD ((d + s + m + n + out + 5) + g * d) false = false) := by
              simp only [show d ≠ 0 by omega, hpos.2, false_or, Bool.true_eq_false,
                not_false_eq_true]
            simpa only [ValidCAAt, hni, ↓reduceIte] using h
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
            hBEnd, hlenEnd, by rw [hcodeLen]; exact hlblEnd, hcatEnd, hhaltEnd⟩
        · obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBR hlenR
          have hnv : ¬ ∃ d' s' m' n' out', ValidWord c w d' s' m' n' out' := by
            rintro ⟨d', s', m', n', out', hv⟩
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq d' s' m' n' out' hv
            apply hnCA; intro g hg
            dsimp only [ValidCAAt]; split_ifs with h0
            · exact ⟨hv.child_zero g hg h0, hv.acc_zero g hg h0⟩
            · have hpos :
                  0 < d' ∧ w.getD ((d' + s' + m' + n' + out' + 5) + g * d') false = true := by
                push Not at h0
                refine ⟨Nat.pos_of_ne_zero h0.1, ?_⟩
                cases hb : w.getD ((d' + s' + m' + n' + out' + 5) + g * d') false
                · exact absurd hb h0.2
                · rfl
              exact ⟨hv.child_pos_unique g hg hpos, hv.child_pos_prefix g hg hpos,
                hv.child_pos_depth g hg hpos, hv.acc_pos_le g hg hpos⟩
          exact ⟨cEnd, (((hrunH.trans hrunD).trans hrunL).trans hrunCA).trans hEnd, hrest.1,
            hrest.2.1, by rw [hcodeLen]; exact hrest.2.2.1, hrest.2.2.2.1,
            by rw [hrej_of_notValid hnv]; exact hrest.2.2.2.2⟩
      · obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBR hlenR
        have hnv : ¬ ∃ d' s' m' n' out', ValidWord c w d' s' m' n' out' :=
          fun ⟨d', s', m', n', out', hv⟩ => by
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq d' s' m' n' out' hv
            exact hnL hv.leaf_count
        exact ⟨cEnd, ((hrunH.trans hrunD).trans hrunL).trans hEnd, hrest.1, hrest.2.1,
          by rw [hcodeLen]; exact hrest.2.2.1, hrest.2.2.2.1,
          by rw [hrej_of_notValid hnv]; exact hrest.2.2.2.2⟩
    · obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBR hlenR
      have hnv : ¬ ∃ d' s' m' n' out', ValidWord c w d' s' m' n' out' :=
        fun ⟨d', s', m', n', out', hv⟩ => by
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq d' s' m' n' out' hv
          exact hnD hv.depth_mono
      exact ⟨cEnd, (hrunH.trans hrunD).trans hEnd, hrest.1, hrest.2.1,
        by rw [hcodeLen]; exact hrest.2.2.1, hrest.2.2.2.1,
        by rw [hrej_of_notValid hnv]; exact hrest.2.2.2.2⟩
  · refine ⟨cEnd, hrunR, hBR, hlenR, by rw [hcodeLen]; exact hlblR, hcatR, ?_⟩
    rw [hrej_of_notValid hnv]; exact hhaltR

end Cslib.Complexity
