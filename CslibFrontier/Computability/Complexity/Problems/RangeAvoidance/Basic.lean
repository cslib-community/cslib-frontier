/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
public import CslibFrontier.Computability.Complexity.Classes.NP.Image
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Monotone
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.Nat.PairIdx
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.DependsOn

/-!
# Core definitions for the Range Avoidance problem (`CircuitAvoid`, `NCᵏ-Avoid`, `TC⁰-Avoid`)

This module defines the instance structures, binary encodings, pigeonhole totality theorems, and
oracle complexity predicates for Range Avoidance [Korten2021], [RenSanthanamWang2022],
[GuruswamiLyuWang2022]:

* `Cslib.Complexity.RangeAvoidance.AvoidInstance` and `encAvoidInstance`: expanding De Morgan
  Boolean circuits (`numInputs < numOutputs`) with unary input/output widths and binary gate codes.
* `Cslib.Complexity.RangeAvoidance.CircuitAvoidInFPNP`: existence of a polynomial-time
  `NP`-oracle solver (`FP^NP`) outputting a non-range string for every valid expanding De Morgan
  circuit, proved equivalent to fixing the oracle to `encCNF '' SAT`
  (`circuitAvoidInFPNP_iff_sat`).
* `Cslib.Complexity.RangeAvoidance.NCAvoidInFPNP`: `FP^NP` solvability of Range Avoidance on
  expanding De Morgan circuits of depth at most `c * (⌊log₂ n⌋ + 1) ^ k`.
* `Cslib.Complexity.RangeAvoidance.TC0AvoidInstance`, `encTC0AvoidInstance`, and
  `TC0AvoidInFPNP`: constant-depth expanding majority circuits (`Unbounded.extSignature`).
* `Cslib.Complexity.RangeAvoidance.AvoidInstance.IsTwoLocal`: syntactic `NC⁰₂` locality (every
  output wire's backward cone contains at most two input wires), together with semantic
  `Function.DependsOn` soundness (`AvoidInstance.dependsOn_of_isTwoLocal`).
* `Cslib.Complexity.RangeAvoidance.IsRamseyAvoidGraph`: undirected graphs on `N` vertices encoded
  by their `N * (N - 1) / 2` upper-triangular edge bits with no `k`-clique and no
  `k`-independent set.
* `Cslib.Complexity.RangeAvoidance.computableInO_pair_two_pow`: exponential-time deterministic
  preparation `x ↦ (x, 2 ^ |x|)` (unary power of two), shared by all `Avoid → E^NP` lower-bound
  reductions via `Cslib.Complexity.preimage_mem_EWithOracle`.

## References

* [O. Korten, *The Hardest Explicit Construction*][Korten2021]
* [H. Ren, R. Santhanam, Z. Wang, *On the Range Avoidance Problem for
  Circuits*][RenSanthanamWang2022]
* [V. Guruswami, X. Lyu, X. Wang, *Range Avoidance for Low-Depth Circuits and Connections to
  Pseudorandomness*][GuruswamiLyuWang2022]
-/

public section

namespace Cslib.Complexity.RangeAvoidance

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-! ### Expanding De Morgan circuit instances -/

/-- An instance of the Range Avoidance problem (`CircuitAvoid`): a De Morgan Boolean circuit with
`numInputs` inputs, `numOutputs` outputs, and raw serialized code `(gates, outputWires)`. -/
@[ext] structure AvoidInstance where
  /-- Number of input bits `n` (encoded in unary). -/
  numInputs : ℕ
  /-- Number of output bits `m` (encoded in unary). -/
  numOutputs : ℕ
  /-- Serialized De Morgan circuit code `(gates, outputWires)`. -/
  code : CircuitCode
  deriving DecidableEq

/-- Binary encoding of `AvoidInstance`: unary input and output counts followed by `Boolean.encCode`.
Writing both widths in unary ensures the encoding length is at least `numInputs + numOutputs`. -/
enc_structure encAvoidInstance : AvoidInstance where
  numInputs : encUnary, numOutputs : encUnary, code : Boolean.encCode

/-- A well-formed expanding Range Avoidance instance: strictly more outputs than inputs
(`numInputs < numOutputs`) and a valid De Morgan circuit code. -/
@[expose] def AvoidInstance.IsValid (inst : AvoidInstance) : Prop :=
  inst.numInputs < inst.numOutputs ∧
    (Circuit.ofCode (σ := Boolean.signature) inst.numInputs inst.numOutputs inst.code).isSome

/-- The typed De Morgan circuit decoded from a valid `AvoidInstance`. -/
@[expose] def AvoidInstance.toCircuit (inst : AvoidInstance) (h : inst.IsValid) :
    Circuit Boolean.signature inst.numInputs inst.numOutputs :=
  (Circuit.ofCode inst.numInputs inst.numOutputs inst.code).get h.2

/-- The serialized code of `inst.toCircuit h` equals `inst.code`. -/
theorem AvoidInstance.code_toCircuit (inst : AvoidInstance) (h : inst.IsValid) :
    (inst.toCircuit h).code = inst.code :=
  Circuit.code_of_ofCode_eq_some (Option.some_get h.2).symm

/-- On a valid instance, `evalCircuitOutputs` agrees with typed circuit evaluation. -/
theorem AvoidInstance.evalCircuitOutputs_eq_toCircuit (inst : AvoidInstance) (h : inst.IsValid)
    (x : BitString inst.numInputs) :
    evalCircuitOutputs inst.code (List.ofFn x) =
      List.ofFn ((inst.toCircuit h).eval Boolean.interpretation x) := by
  rw [← inst.code_toCircuit h, evalCircuitOutputs_code]

/-- A bit string `y` solves Range Avoidance for `inst` when `y` has length `inst.numOutputs` and
lies outside the range of `inst` on all `inst.numInputs`-bit inputs. -/
@[expose] def AvoidInstance.IsAvoidSolution (inst : AvoidInstance) (y : List Bool) : Prop :=
  y.length = inst.numOutputs ∧
    ∀ x : BitString inst.numInputs, evalCircuitOutputs inst.code (List.ofFn x) ≠ y

/-- On a valid instance, `y` is a Range Avoidance solution iff `y` has length `numOutputs` and is
missed by `(inst.toCircuit h).eval`. -/
theorem AvoidInstance.isAvoidSolution_iff_toCircuit (inst : AvoidInstance) (h : inst.IsValid)
    (y : List Bool) :
    inst.IsAvoidSolution y ↔
      y.length = inst.numOutputs ∧
        ∀ x : BitString inst.numInputs,
          List.ofFn ((inst.toCircuit h).eval Boolean.interpretation x) ≠ y := by
  simp only [IsAvoidSolution, inst.evalCircuitOutputs_eq_toCircuit h]

/-- Shared pigeonhole helper: any map from `BitString n` to `List Bool` misses at least one
length-`m` bit string whenever `n < m`. -/
private theorem exists_nonrange_of_lt {n m : ℕ} (hlt : n < m) (f : BitString n → List Bool) :
    ∃ y : List Bool, y.length = m ∧ ∀ x : BitString n, f x ≠ y := by
  classical
  let rangeSet : Finset (List Bool) := Finset.univ.image f
  let allOut : Finset (List Bool) := Finset.univ.image (List.ofFn : BitString m → List Bool)
  have hcard_range : rangeSet.card ≤ 2 ^ n := by
    calc rangeSet.card
        ≤ (Finset.univ : Finset (BitString n)).card := Finset.card_image_le
      _ = 2 ^ n := by simp
  have hcard_out : allOut.card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ List.ofFn_injective]
    simp
  have hlt_card : rangeSet.card < allOut.card := by
    rw [hcard_out]
    exact lt_of_le_of_lt hcard_range (Nat.pow_lt_pow_right one_lt_two hlt)
  obtain ⟨y, hy_out, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy_out
  refine ⟨List.ofFn v, List.length_ofFn, fun x hx => hy_not ?_⟩
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩

/-- **Pigeonhole totality of Range Avoidance**: every instance with `numInputs < numOutputs` has at
least one non-range output string. -/
theorem AvoidInstance.exists_isAvoidSolution (inst : AvoidInstance)
    (hlt : inst.numInputs < inst.numOutputs) :
    ∃ y : List Bool, inst.IsAvoidSolution y :=
  exists_nonrange_of_lt hlt fun x => evalCircuitOutputs inst.code (List.ofFn x)

/-- Encoding-length lower bounds for `AvoidInstance`. -/
theorem AvoidInstance.numInputs_le_length_enc (inst : AvoidInstance) :
    inst.numInputs ≤ (encAvoidInstance inst).length := by
  enc_len [encAvoidInstance_apply]

theorem AvoidInstance.numOutputs_le_length_enc (inst : AvoidInstance) :
    inst.numOutputs ≤ (encAvoidInstance inst).length := by
  enc_len [encAvoidInstance_apply]

theorem AvoidInstance.gates_length_le_length_enc (inst : AvoidInstance) :
    inst.code.1.length ≤ (encAvoidInstance inst).length := by
  have h1 : inst.code.1.length ≤ (encList (Circuit.encGate Boolean.encOp) inst.code.1).length :=
    SizedListEncoding.length_le (encA := Circuit.encGate Boolean.encOp)
      (encL := encList (Circuit.encGate Boolean.encOp)) inst.code.1
  enc_len [encAvoidInstance_apply, encCode]

/-- **`CircuitAvoid ∈ FP^NP`**: there exists an oracle language `A ∈ NP` and an `FP^A` function
outputting a non-range string for every valid expanding De Morgan circuit instance. -/
@[expose] def CircuitAvoidInFPNP : Prop :=
  ∃ (A : Set (List Bool)), A ∈ NP encBits ∧
    ∃ f : AvoidInstance → List Bool,
      ComputableInPolyTimeWithOracle A f encAvoidInstance encBits ∧
      ∀ inst : AvoidInstance, inst.IsValid → inst.IsAvoidSolution (f inst)

/-- Every `A ∈ NP encBits` is polynomial-time many-one reducible to `encCNF '' SAT`. -/
theorem polyTimeReducible_satImage_of_mem_NP {A : Set (List Bool)} (hA : A ∈ NP encBits) :
    PolyTimeReducible encBits encBits A (encCNF '' SAT) := by
  obtain ⟨g, hg, hgiff⟩ := CookLevin.SAT_npHard encBits A hA
  refine ⟨fun w => encCNF (g w), hg.of_enc_eq fun _ => rfl, fun w => ?_⟩
  rw [hgiff w]
  exact ⟨fun h => ⟨g w, h, rfl⟩, fun ⟨ψ, hψ, heq⟩ => encCNF.injective heq ▸ hψ⟩

/-- **`CircuitAvoid ∈ FP^NP` is equivalent to `CircuitAvoid ∈ FP^{SAT}`** via Cook–Levin
completeness of `SAT` and oracle monotonicity. -/
theorem circuitAvoidInFPNP_iff_sat :
    CircuitAvoidInFPNP ↔
      ∃ f : AvoidInstance → List Bool,
        ComputableInPolyTimeWithOracle (encCNF '' SAT) f encAvoidInstance encBits ∧
        ∀ inst : AvoidInstance, inst.IsValid → inst.IsAvoidSolution (f inst) := by
  constructor
  · rintro ⟨A, hA, f, hf, hsol⟩
    exact ⟨f, hf.of_polyTimeReducible (polyTimeReducible_satImage_of_mem_NP hA), hsol⟩
  · rintro ⟨f, hf, hsol⟩
    exact ⟨encCNF '' SAT, image_SAT_mem_NP, f, hf, hsol⟩

/-! ### Depth-restricted `NCᵏ-Avoid` and `TC⁰-Avoid` -/

/-- **`NCᵏ-Avoid ∈ FP^NP`**: for every depth constant `c : ℕ`, there is an `FP^NP` algorithm
solving Range Avoidance on all valid expanding De Morgan circuits of depth at most
`c * (⌊log₂ n⌋ + 1) ^ k`. -/
@[expose] def NCAvoidInFPNP (k : ℕ) : Prop :=
  ∀ c : ℕ, ∃ (A : Set (List Bool)), A ∈ NP encBits ∧
    ∃ f : AvoidInstance → List Bool,
      ComputableInPolyTimeWithOracle A f encAvoidInstance encBits ∧
      ∀ (inst : AvoidInstance) (h : inst.IsValid),
        (inst.toCircuit h).depth ≤ c * (Nat.log 2 inst.numInputs + 1) ^ k →
        inst.IsAvoidSolution (f inst)

/-- An instance of `TC⁰-Avoid`: an expanding circuit over the extended unbounded-fan-in majority
signature `Unbounded.extSignature`. -/
@[ext] structure TC0AvoidInstance where
  /-- Number of input bits `n` (encoded in unary). -/
  numInputs : ℕ
  /-- Number of output bits `m` (encoded in unary). -/
  numOutputs : ℕ
  /-- Serialized circuit code over `Unbounded.ExtOp`. -/
  code : List (Unbounded.ExtOp × List ℕ) × List ℕ
  deriving DecidableEq

/-- Binary encoding of raw circuit codes over `Unbounded.ExtOp`. -/
abbrev encExtCode : List (Unbounded.ExtOp × List ℕ) × List ℕ ↪ List Bool :=
  Circuit.encCode Unbounded.encExtOp

/-- Binary encoding of `TC0AvoidInstance`: unary widths followed by `encExtCode`. -/
enc_structure encTC0AvoidInstance : TC0AvoidInstance where
  numInputs : encUnary, numOutputs : encUnary, code : encExtCode

/-- Well-formedness and expansion (`numInputs < numOutputs`) for a `TC⁰-Avoid` instance. -/
@[expose] def TC0AvoidInstance.IsValid (inst : TC0AvoidInstance) : Prop :=
  inst.numInputs < inst.numOutputs ∧
    (Circuit.ofCode (σ := Unbounded.extSignature) inst.numInputs inst.numOutputs inst.code).isSome

/-- The typed majority circuit decoded from a valid `TC0AvoidInstance`. -/
@[expose] def TC0AvoidInstance.toCircuit (inst : TC0AvoidInstance) (h : inst.IsValid) :
    Circuit Unbounded.extSignature inst.numInputs inst.numOutputs :=
  (Circuit.ofCode (σ := Unbounded.extSignature) inst.numInputs inst.numOutputs inst.code).get h.2

/-- The serialized code of `inst.toCircuit h` equals `inst.code`. -/
theorem TC0AvoidInstance.code_toCircuit (inst : TC0AvoidInstance) (h : inst.IsValid) :
    (inst.toCircuit h).code = inst.code :=
  Circuit.code_of_ofCode_eq_some (Option.some_get h.2).symm

/-- A bit string `y` solves Range Avoidance for a `TC⁰` circuit instance `inst`. -/
@[expose] def TC0AvoidInstance.IsAvoidSolution (inst : TC0AvoidInstance) (y : List Bool) : Prop :=
  y.length = inst.numOutputs ∧
    ∀ x : BitString inst.numInputs,
      evalOutputs (Unbounded.extInterpretation majority) false inst.code (List.ofFn x) ≠ y

/-- On a valid `TC0AvoidInstance`, `evalOutputs` agrees with typed majority-circuit evaluation. -/
theorem TC0AvoidInstance.evalOutputs_eq_toCircuit (inst : TC0AvoidInstance) (h : inst.IsValid)
    (x : BitString inst.numInputs) :
    evalOutputs (Unbounded.extInterpretation majority) false inst.code (List.ofFn x) =
      List.ofFn ((inst.toCircuit h).eval (Unbounded.extInterpretation majority) x) := by
  rw [← inst.code_toCircuit h, Circuit.evalOutputs_code]

/-- **Pigeonhole totality of `TC⁰-Avoid`**: every expanding `TC0AvoidInstance` has a non-range
output string. -/
theorem TC0AvoidInstance.exists_isAvoidSolution (inst : TC0AvoidInstance)
    (hlt : inst.numInputs < inst.numOutputs) :
    ∃ y : List Bool, inst.IsAvoidSolution y :=
  exists_nonrange_of_lt hlt fun x =>
    evalOutputs (Unbounded.extInterpretation majority) false inst.code (List.ofFn x)

/-- **`TC⁰-Avoid ∈ FP^NP`**: for every constant depth `d : ℕ`, there is an `FP^NP` algorithm
solving Range Avoidance on all valid expanding majority circuits of depth at most `d`. -/
@[expose] def TC0AvoidInFPNP : Prop :=
  ∀ d : ℕ, ∃ (A : Set (List Bool)), A ∈ NP encBits ∧
    ∃ f : TC0AvoidInstance → List Bool,
      ComputableInPolyTimeWithOracle A f encTC0AvoidInstance encBits ∧
      ∀ (inst : TC0AvoidInstance) (h : inst.IsValid),
        (inst.toCircuit h).depth ≤ d → inst.IsAvoidSolution (f inst)

/-! ### Syntactic `t`-locality (`NC⁰_t`) and `2`-locality (`NC⁰₂`) -/

/-- Insert `x` into a deduplicated list of length capped at `cap`. -/
@[expose] def insertCap (cap : ℕ) (acc : List ℕ) (x : ℕ) : List ℕ :=
  if x ∈ acc then acc
  else if acc.length < cap then acc ++ [x]
  else acc

/-- Union of two lists, deduplicated and capped at length `cap`. -/
@[expose] def unionCap (cap : ℕ) (a b : List ℕ) : List ℕ :=
  b.foldl (insertCap cap) a

/-- Forward syntactic input-cone table capped at length `cap` (set `cap = t + 1` to decide
`≤ t` input wires per output). -/
@[expose] def coneInputsCap (cap n : ℕ) (gates : List (Boolean.Op × List ℕ)) : List (List ℕ) :=
  gates.foldl
    (fun tbl g =>
      let cone := g.2.foldl (fun acc w => unionCap cap acc (tbl.getD w [])) []
      tbl ++ [cone])
    ((List.range n).map fun i => [i])

/-- **Syntactic `t`-locality (`NC⁰_t`):** every output wire of `inst` has at most `t` input wires
in its backward DAG cone (computed with cap `t + 1`). -/
@[expose] def AvoidInstance.IsKLocal (t : ℕ) (inst : AvoidInstance) : Prop :=
  ∀ o ∈ inst.code.2, ((coneInputsCap (t + 1) inst.numInputs inst.code.1).getD o []).length ≤ t

/-- Insert `x` into a deduplicated list of length capped at `3`. -/
@[expose] def insertCap3 (acc : List ℕ) (x : ℕ) : List ℕ :=
  insertCap 3 acc x

/-- Union of two lists, deduplicated and capped at length `3`. -/
@[expose] def unionCap3 (a b : List ℕ) : List ℕ :=
  unionCap 3 a b

/-- Forward syntactic input-cone table: entry `w` lists the input wires `< n` reachable in the
backward cone of wire `w`, capped at length `3` (sufficient to decide `≤ 2` inputs). -/
@[expose] def coneInputs (n : ℕ) (gates : List (Boolean.Op × List ℕ)) : List (List ℕ) :=
  coneInputsCap 3 n gates

/-- **Syntactic 2-locality (`NC⁰₂`)**: every output wire of `inst` has at most `2` input wires in
its backward DAG cone. This covers arbitrary 2-local Boolean functions (`XOR`, `AND`, `OR`, `NAND`,
constants, projections) represented by De Morgan circuits whose outputs each touch at most two
inputs. -/
@[expose] def AvoidInstance.IsTwoLocal (inst : AvoidInstance) : Prop :=
  ∀ o ∈ inst.code.2, ((coneInputs inst.numInputs inst.code.1).getD o []).length ≤ 2

/-- Exact compatibility between `AvoidInstance.IsKLocal 2` and `AvoidInstance.IsTwoLocal`. -/
theorem AvoidInstance.isKLocal_two_iff_isTwoLocal (inst : AvoidInstance) :
    inst.IsKLocal 2 ↔ inst.IsTwoLocal :=
  Iff.rfl

/-! ### Explicit Ramsey graph predicate -/

/-- Upper-triangular edge index for `u < v`: `v * (v - 1) / 2 + u`. -/
@[expose] def pairEdgeIdx (u v : ℕ) : ℕ :=
  v * (v - 1) / 2 + u

/-- For `u < v < N`, `pairEdgeIdx u v < N * (N - 1) / 2`. -/
theorem pairEdgeIdx_lt {N u v : ℕ} (huv : u < v) (hv : v < N) :
    pairEdgeIdx u v < N * (N - 1) / 2 :=
  Nat.pairIdx_lt huv hv

/-- Injectivity of `pairEdgeIdx` on ordered pairs `u < v`. -/
theorem pairEdgeIdx_inj {u₁ v₁ u₂ v₂ : ℕ} (h₁ : u₁ < v₁) (h₂ : u₂ < v₂)
    (heq : pairEdgeIdx u₁ v₁ = pairEdgeIdx u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ :=
  Nat.pairIdx_inj h₁ h₂ heq

/-- Edge indicator read from an upper-triangular bit vector `edges` of length `N * (N - 1) / 2`. -/
@[expose] def ramseyEdgeBit (N : ℕ) (edges : List Bool) (u v : Fin N) : Bool :=
  if u.val < v.val then edges.getD (pairEdgeIdx u.val v.val) false
  else if v.val < u.val then edges.getD (pairEdgeIdx v.val u.val) false
  else false

/-- `ramseyEdgeBit` is symmetric in `u` and `v`. -/
theorem ramseyEdgeBit_symm (N : ℕ) (edges : List Bool) (u v : Fin N) :
    ramseyEdgeBit N edges u v = ramseyEdgeBit N edges v u := by
  unfold ramseyEdgeBit
  by_cases h1 : u.val < v.val
  · have h2 : ¬ v.val < u.val := by omega
    simp only [h1, h2, ↓reduceIte]
  · by_cases h2 : v.val < u.val
    · simp only [h1, h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]

/-- **Explicit Ramsey graph predicate**: `edges` has length `N * (N - 1) / 2` and defines an
undirected graph on `Fin N` containing no monochromatic `k`-clique (neither a `k`-clique nor a
`k`-independent set). -/
@[expose] def IsRamseyAvoidGraph (N k : ℕ) (edges : List Bool) : Prop :=
  edges.length = N * (N - 1) / 2 ∧
    ∀ (S : Finset (Fin N)), S.card = k →
      (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ramseyEdgeBit N edges u v = false) ∧
      (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ramseyEdgeBit N edges u v = true)

/-! ### Shared exponential-padding preparation `x ↦ (x, 2 ^ |x|)` -/

/-- Pairing a bit string `x` with `2 ^ x.length` in unary is deterministically computable in time
`O(2 ^ (3 * x.length))`. Composing this preparation with any polynomial-time oracle predicate on
`(x, pad)` via `Cslib.Complexity.preimage_mem_EWithOracle` directly places languages in `E^A`. -/
theorem computableInO_pair_two_pow :
    ∃ S : List Bool → ℕ,
      ComputableInO (fun x : List Bool => (x, 2 ^ x.length)) encBits (encProd encBits encUnary)
        (fun x => 2 ^ (3 * x.length)) S := by
  have hid : ComputableInO (fun x : List Bool => x) encBits encBits
      (fun x => x.length) (fun x => x.length) :=
    ComputableInO.of_linear (.of_eq (f := id) fun _ => rfl)
  have hpow : ComputableInO (fun x : List Bool => 2 ^ x.length) encBits encUnary
      (fun x => x.length + (x.length + 1) * 2 ^ x.length)
      (fun x => x.length + 2 ^ x.length) :=
    (ComputableInO.unary_two_pow.comp ComputableInO.lengthUnary).mono_le
      (fun _ => le_rfl) (fun _ => le_rfl)
  have hprod := hid.prod hpow
  refine ⟨_, hprod.mono_time 4 fun x => ?_⟩
  set n := x.length
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hpow2 : (n + 1) * 2 ^ n ≤ 2 ^ (2 * n) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul_right _ hn
  have hle1 : 2 ^ n ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right two_pos (by omega)
  have hle2 : 2 ^ (2 * n) ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right two_pos (by omega)
  omega

end Cslib.Complexity.RangeAvoidance
