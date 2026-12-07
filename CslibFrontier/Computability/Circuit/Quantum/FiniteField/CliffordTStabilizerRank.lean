/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.FiniteField.GaloisUnitarity
public import CslibFrontier.Computability.Circuit.Quantum.FiniteField.KetBraCompilation
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pair stabilizer-rank decomposition and exact Clifford+T amplitude sums

This module formalizes the explicit 2-term pair stabilizer decomposition of magic states
`|T⟩^{\otimes t}` over `cliffordRing = ℤ[1/2, ζ₈]` and lifts it via exact `T`-gadget
post-selection to every circuit over `Cslib.Quantum.Circuit`, supporting bounded-`T`-count
simulation arguments. Its scope is the algebraic and circuit-level stabilizer-rank decomposition
and phase-free, ancilla-clean single-amplitude uniform-count identity:

1. **Explicit 2-term magic-state pair stabilizer decomposition (`χ(|T⟩^{\otimes 2}) ≤ 2`):**
   For `|T⟩ = (|0⟩ + ζ₈ |1⟩) / √2`, the two-qubit tensor product `|T⟩^{\otimes 2}` decomposes
   identically over `cliffordRing` into two explicit pure-Clifford stabilizer states
   `pairStabPhi0 = (|00⟩ + i |11⟩) / √2` (`prepPhi0 = [H[0], CNOT[0,1], S[0]]`) and
   `pairStabPhi1 = (|01⟩ + |10⟩) / √2` (`prepPhi1 = [H[0], CNOT[0,1], X[1]]`):
   `tensorQubits magicStateT magicStateT = (1/√2) • pairStabPhi0 + (ζ₈/√2) • pairStabPhi1`
   (`magicStateT_tensor_two_eq_pairStab`).
2. **Inductive `2 ^ ⌈t / 2⌉` stabilizer decomposition of `|T⟩^{\otimes t}`:**
   Pairing adjacent magic states gives an explicit `2 ^ ((t + 1) / 2)`-term expansion
   `tensorMagicState_eq_sum_pairStab` of `|T⟩^{\otimes t}` into pure-Clifford circuits
   (`pairStabCircuit_isOver_cliffordPure`, each of length `≤ 3 * ((t + 1) / 2)`) with coefficients
   in `cliffordRing`.
3. **Exact `T`-gadget post-selection and `2 ^ ⌈t / 2⌉` amplitude sums on `Cslib.Quantum.Circuit`:**
   Replacing every `T` and `T† = Z S T` gate in any circuit `Q : Circuit n` with a `CNOT` to a
   fresh magic ancilla (and `S, Z` for `T†`) yields `gadgetizeCliffordT Q` on `n + tGateCount Q`
   qubits (`length ≤ Q.length + 2 * tGateCount Q`, pure-Clifford whenever
   `Q.IsOver cliffordSingleTGateSet`, `gadgetizeCliffordT_isOver_cliffordPure`) whose
   post-selection onto `|0^t⟩` recovers `(1 / √2)^t • Q.eval ψ`
   (`postselectAncillaZero_gadgetizeCliffordT`), expanding `Q.eval (ket x)` into an exact sum of
   `2 ^ ((tGateCount Q + 1) / 2)` post-selected states (`cliffordT_eval_eq_sum_stabilizer`) and
   expanding `projProb Q x O target` into an exact `2 ^ (2 * ((tGateCount Q + 1) / 2))`-term
   doubled sum (`cliffordT_projProb_eq_double_sum`).
4. **Phase-free, ancilla-clean uniform count (`0` extra `T`-gates):**
   Sandwiching any phase-free, ancilla-clean circuit `Q` satisfying
   `Q.eval |x, 0, 0^a⟩ = |x, f(x), 0^a⟩` by `hadamardInputLayer n (1 + a)` adds `0` `T`-gates
   (`tGateCount_hadamardSandwich`, `hadamardInputLayer_isOver_cliffordPure`) and expresses the exact
   uniform average `2⁻ⁿ ∑_x [f(x) = true]` as a single amplitude
   (`cleanEQP_uniform_avg_eq_single_amp`; general clean-ancilla circuits with input-dependent
   phases `e^{i θ(x)}` require uncomputation, doubling `t` to `2t`).

## Main definitions

* `Cslib.Quantum.FiniteField.cliffordPureGateSet`,
  `Cslib.Quantum.FiniteField.cliffordSingleTGateSet`: the pure Clifford gate set
  `{H, S, X, Z, CNOT, CZ, SWAP}` and its extension by `{T, T†}`.
* `Cslib.Quantum.FiniteField.magicStateT`,
  `Cslib.Quantum.FiniteField.prepPhi0`, `Cslib.Quantum.FiniteField.prepPhi1`,
  `Cslib.Quantum.FiniteField.pairStabPhi0`, `Cslib.Quantum.FiniteField.pairStabPhi1`:
  the single-qubit magic state `|T⟩` and the two pure-Clifford 2-qubit stabilizer states.
* `Cslib.Quantum.FiniteField.tensorQubits`, `Cslib.Quantum.FiniteField.tensorMagicState`,
  `Cslib.Quantum.FiniteField.pairStabCircuit`, `Cslib.Quantum.FiniteField.pairStabCoeff`:
  qubit tensor product and the inductive `2 ^ ((t + 1) / 2)`-term stabilizer decomposition.
* `Cslib.Quantum.FiniteField.tGateCount`, `Cslib.Quantum.FiniteField.postselectAncillaZero`,
  `Cslib.Quantum.FiniteField.gadgetizeCliffordT`, `Cslib.Quantum.FiniteField.hadamardInputLayer`:
  `T`-gate count, zero-ancilla post-selection, pure-Clifford `T`-gadget compilation, and input
  Hadamard layer.

## Main results

* `Cslib.Quantum.FiniteField.magicStateT_tensor_two_eq_pairStab`: explicit 2-term stabilizer
  decomposition (`χ(|T⟩^{\otimes 2}) ≤ 2`) of `|T⟩^{\otimes 2}` over `cliffordRing`.
* `Cslib.Quantum.FiniteField.tensorMagicState_eq_sum_pairStab`,
  `Cslib.Quantum.FiniteField.pairStabCircuit_isOver_cliffordPure`,
  `Cslib.Quantum.FiniteField.length_pairStabCircuit_le`: inductive `2 ^ ((t + 1) / 2)` stabilizer
  decomposition of `|T⟩^{\otimes t}` and gate-count bound.
* `Cslib.Quantum.FiniteField.gadgetizeCliffordT_isOver_cliffordPure`,
  `Cslib.Quantum.FiniteField.length_gadgetizeCliffordT_le`,
  `Cslib.Quantum.FiniteField.postselectAncillaZero_gadgetizeCliffordT`,
  `Cslib.Quantum.FiniteField.cliffordT_eval_eq_sum_stabilizer`,
  `Cslib.Quantum.FiniteField.cliffordT_projProb_eq_double_sum`: pure-Clifford `T`-gadget
  compilation, exact `2 ^ ((t + 1) / 2)` amplitude sum, and exact `2 ^ (2 * ((t + 1) / 2))`
  doubled Born-probability sum.
* `Cslib.Quantum.FiniteField.cleanEQP_uniform_avg_eq_single_amp`,
  `Cslib.Quantum.FiniteField.hadamardInputLayer_isOver_cliffordPure`,
  `Cslib.Quantum.FiniteField.tGateCount_hadamardSandwich`: phase-free, ancilla-clean exact
  single-amplitude uniform count with zero extra `T`-gates.

## References

* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
-/

public section

namespace Cslib.Quantum.FiniteField

open Matrix Cslib.Quantum
open scoped Finset

/-! ### 1. Pure Clifford and single-`T` Clifford+T gate sets -/

/-- The pure Clifford gate set `{H, S, NOT, Z, CNOT, CZ, SWAP}`. -/
@[expose] noncomputable def cliffordPureGateSet : Set (Σ k, Gate k) :=
  { ⟨1, Gate.hadamard⟩, ⟨1, phaseS⟩, ⟨1, Gate.not⟩, ⟨1, Gate.pauliZ⟩,
    ⟨2, Gate.cnot⟩, ⟨2, gateCZ⟩, ⟨2, gateSWAP⟩ }

/-- The single-`T` Clifford+T gate set `{H, S, T, T†, NOT, Z, CNOT, CZ, SWAP}`. -/
@[expose] noncomputable def cliffordSingleTGateSet : Set (Σ k, Gate k) :=
  insert ⟨1, Gate.phaseT⟩ (insert ⟨1, star Gate.phaseT⟩ cliffordPureGateSet)

theorem cliffordPureGateSet_subset_cliffordSingleTGateSet :
    cliffordPureGateSet ⊆ cliffordSingleTGateSet := fun _ hg =>
  Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg)

theorem cliffordSingleTGateSet_subset_cliffordTGateSet :
    cliffordSingleTGateSet ⊆ cliffordTGateSet := by
  intro g hg
  simp only [cliffordSingleTGateSet, cliffordPureGateSet, cliffordTGateSet,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-! ### 2. Tensor products, embeddings, and elementary algebra helpers -/

/-- Tensor product of an `m`-qubit state and an `n`-qubit state on `m + n` qubits. -/
noncomputable def tensorQubits {m n : ℕ} (ψ : Qubits m) (φ : Qubits n) : Qubits (m + n) :=
  WithLp.toLp 2 fun z =>
    ψ.ofLp (fun i => z ⟨i.val, by omega⟩) * φ.ofLp (fun j => z ⟨m + j.val, by omega⟩)

@[simp] theorem tensorQubits_apply {m n : ℕ} (ψ : Qubits m) (φ : Qubits n)
    (z : Fin (m + n) → Bool) :
    (tensorQubits ψ φ).ofLp z =
      ψ.ofLp (fun i => z ⟨i.val, by omega⟩) * φ.ofLp (fun j => z ⟨m + j.val, by omega⟩) := by
  rfl

private theorem tensorQubits_add_right {m n : ℕ} (ψ : Qubits m) (φ₁ φ₂ : Qubits n) :
    tensorQubits ψ (φ₁ + φ₂) = tensorQubits ψ φ₁ + tensorQubits ψ φ₂ := by
  ext z; simp [tensorQubits_apply, mul_add]

private theorem tensorQubits_smul_right {m n : ℕ} (c : ℂ) (ψ : Qubits m) (φ : Qubits n) :
    tensorQubits ψ (c • φ) = c • tensorQubits ψ φ := by
  ext z; simp [tensorQubits_apply]; ring

private theorem tensorQubits_sum_right {m n : ℕ} {ι : Type*} (s : Finset ι)
    (ψ : Qubits m) (φ : ι → Qubits n) :
    tensorQubits ψ (∑ i ∈ s, φ i) = ∑ i ∈ s, tensorQubits ψ (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext z; simp [tensorQubits_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorQubits_add_right, ih]

private theorem tensorQubits_add_left {m n : ℕ} (ψ₁ ψ₂ : Qubits m) (φ : Qubits n) :
    tensorQubits (ψ₁ + ψ₂) φ = tensorQubits ψ₁ φ + tensorQubits ψ₂ φ := by
  ext z; simp [tensorQubits_apply, add_mul]

private theorem tensorQubits_smul_left {m n : ℕ} (c : ℂ) (ψ : Qubits m) (φ : Qubits n) :
    tensorQubits (c • ψ) φ = c • tensorQubits ψ φ := by
  ext z; simp [tensorQubits_apply]; ring

private theorem tensorQubits_sum_left {m n : ℕ} {ι : Type*} (s : Finset ι)
    (ψ : ι → Qubits m) (φ : Qubits n) :
    tensorQubits (∑ i ∈ s, ψ i) φ = ∑ i ∈ s, tensorQubits (ψ i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => ext z; simp [tensorQubits_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorQubits_add_left, ih]

/-- Left register embedding `Fin m ↪ Fin (m + n)`. -/
@[expose] def leftEmb (m n : ℕ) : Fin m ↪ Fin (m + n) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Right register embedding `Fin n ↪ Fin (m + n)`. -/
@[expose] def rightEmb (m n : ℕ) : Fin n ↪ Fin (m + n) :=
  ⟨fun j => ⟨m + j.val, by omega⟩, fun _ _ h => Fin.ext (by
    have hv := congrArg Fin.val h; simp only at hv; omega)⟩

/-- Coordinate value of the left register embedding `leftEmb m n i`. -/
@[simp] theorem leftEmb_val (m n : ℕ) (i : Fin m) : (leftEmb m n i).val = i.val := rfl

/-- Coordinate value of the right register embedding `rightEmb m n j`. -/
@[simp] theorem rightEmb_val (m n : ℕ) (j : Fin n) : (rightEmb m n j).val = m + j.val := rfl

private theorem mapWires_isOver {m N : ℕ} {B : Set (Σ k, Gate k)}
    (e : Fin m ↪ Fin N) {C : Circuit m} (hC : Circuit.IsOver B C) :
    Circuit.IsOver B (C.mapWires e) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  exact hC g' hg'

private theorem eval_mapWires_apply {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m)
    (ψ : Qubits N) (z : Fin N → Bool) :
    ((C.mapWires e).eval ψ).ofLp z =
      ∑ a : Fin m → Bool,
        (Circuit.matrix C : Matrix _ _ ℂ) (z ∘ e) a * ψ.ofLp (glue e a z) := by
  have hsum : ((C.mapWires e).eval ψ).ofLp z =
      ∑ x : Fin N → Bool,
        (if AgreeOff e x z then
          (Circuit.matrix C : Matrix _ _ ℂ) (z ∘ e) (x ∘ e) * ψ.ofLp x else 0) := by
    simp only [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      Circuit.matrix_mapWires, ite_mul, zero_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact if_congr ⟨AgreeOff.symm, AgreeOff.symm⟩ rfl rfl
  rw [hsum, sum_agreeOff]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [glue_comp]

/-- Left and right register embeddings have disjoint ranges. -/
theorem leftEmb_ne_rightEmb {m n : ℕ} (i : Fin m) (j : Fin n) :
    leftEmb m n i ≠ rightEmb m n j := by
  intro h
  have hv := congrArg Fin.val h
  have hi := i.isLt
  simp only [leftEmb_val, rightEmb_val] at hv
  omega

/-- Evaluating `C.mapWires (leftEmb m n)` on a product state `ψ ⊗ φ` acts only on `ψ`. -/
theorem eval_mapWires_left {m n : ℕ} (C : Circuit m) (ψ : Qubits m) (φ : Qubits n) :
    (C.mapWires (leftEmb m n)).eval (tensorQubits ψ φ) = tensorQubits (C.eval ψ) φ := by
  ext z
  rw [eval_mapWires_apply, tensorQubits_apply]
  have hterm : ∀ a : Fin m → Bool,
      (Circuit.matrix C : Matrix _ _ ℂ) (z ∘ leftEmb m n) a *
        (tensorQubits ψ φ).ofLp (glue (leftEmb m n) a z) =
      ((Circuit.matrix C : Matrix _ _ ℂ) (z ∘ leftEmb m n) a * ψ.ofLp a) *
        φ.ofLp (fun j => z ⟨m + j.val, by omega⟩) := by
    intro a
    rw [tensorQubits_apply]
    have hL : (fun i : Fin m => glue (leftEmb m n) a z ⟨i.val, by omega⟩) = a :=
      funext fun i => glue_apply_emb (leftEmb m n) a z i
    have hR : (fun j : Fin n => glue (leftEmb m n) a z ⟨m + j.val, by omega⟩) =
        fun j : Fin n => z ⟨m + j.val, by omega⟩ :=
      funext fun j => glue_of_not (leftEmb m n) a z fun i => leftEmb_ne_rightEmb i j
    rw [hL, hR, mul_assoc]
  simp_rw [hterm, ← Finset.sum_mul]
  rfl

/-- Evaluating `C.mapWires (rightEmb m n)` on a product state `ψ ⊗ φ` acts only on `φ`. -/
theorem eval_mapWires_right {m n : ℕ} (C : Circuit n) (ψ : Qubits m) (φ : Qubits n) :
    (C.mapWires (rightEmb m n)).eval (tensorQubits ψ φ) = tensorQubits ψ (C.eval φ) := by
  ext z
  rw [eval_mapWires_apply, tensorQubits_apply]
  have hterm : ∀ b : Fin n → Bool,
      (Circuit.matrix C : Matrix _ _ ℂ) (z ∘ rightEmb m n) b *
        (tensorQubits ψ φ).ofLp (glue (rightEmb m n) b z) =
      ψ.ofLp (fun i => z ⟨i.val, by omega⟩) *
        ((Circuit.matrix C : Matrix _ _ ℂ) (z ∘ rightEmb m n) b * φ.ofLp b) := by
    intro b
    rw [tensorQubits_apply]
    have hL : (fun i : Fin m => glue (rightEmb m n) b z ⟨i.val, by omega⟩) =
        fun i : Fin m => z ⟨i.val, by omega⟩ :=
      funext fun i => glue_of_not (rightEmb m n) b z fun j => (leftEmb_ne_rightEmb i j).symm
    have hR : (fun j : Fin n => glue (rightEmb m n) b z ⟨m + j.val, by omega⟩) = b :=
      funext fun j => glue_apply_emb (rightEmb m n) b z j
    rw [hL, hR]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rfl

private theorem eval_mapWires_gate_left {m n : ℕ} (g : PlacedGate m)
    (ψ : Qubits m) (φ : Qubits n) :
    (PlacedGate.mk g.arity g.gate (g.wires.trans (leftEmb m n))).eval (tensorQubits ψ φ) =
      tensorQubits (g.eval ψ) φ := by
  simpa [Circuit.mapWires, PlacedGate.mapWires] using eval_mapWires_left [g] ψ φ

private lemma invSqrtTwo_mul_invSqrtTwo :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  rfl

private lemma sqrtTwo_mul_invSqrtTwo :
    (Real.sqrt 2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
    Complex.ofReal_one]

private lemma phaseT_eq_zeta8_diag (y x : Fin 1 → Bool) :
    (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then zeta8 else 1) else 0 := by
  rw [Gate.phaseT_apply, ← zeta8_def]

private lemma star_phaseT_eq_pauliZ_mul_phaseS_mul_phaseT :
    star Gate.phaseT = Gate.pauliZ * phaseS * Gate.phaseT := by
  apply Subtype.ext
  ext y x
  change (star (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) y x =
    ((Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) y x
  rw [Matrix.star_apply, Matrix.mul_apply]
  have hsum : ∀ (f : (Fin 1 → Bool) → ℂ),
      (∑ z : Fin 1 → Bool, f z) = f (fun _ => false) + f (fun _ => true) := fun f => by
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp,
      Fintype.sum_bool (fun b => f ((Equiv.funUnique (Fin 1) Bool).symm b)), add_comm]
    rfl
  rw [hsum]
  simp only [Matrix.mul_apply, hsum, Gate.pauliZ_apply, phaseS_apply, phaseT_eq_zeta8_diag]
  have hz7 : star zeta8 = -Complex.I * zeta8 := by
    have h1 := star_zeta8
    rw [show zeta8 ^ 3 = zeta8 ^ 2 * zeta8 by ring, zeta8_sq] at h1
    linear_combination h1
  cases hy : y 0 <;> cases hx : x 0 <;> simp [hz7]

/-! ### 3. Magic state `|T⟩` and explicit 2-term pair stabilizer decomposition (`χ ≤ 2`) -/

/-- The single-qubit magic state `|T⟩ = (|0⟩ + ζ₈ |1⟩) / √2`. -/
noncomputable def magicStateT : Qubits 1 :=
  WithLp.toLp 2 fun b => (if b 0 then zeta8 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

@[simp] theorem magicStateT_apply (b : Fin 1 → Bool) :
    magicStateT.ofLp b = (if b 0 then zeta8 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rfl

private def wire1 {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

@[simp] private lemma wire1_apply {n : ℕ} (i : Fin n) (k : Fin 1) : wire1 i k = i := rfl

private def wire2 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Fin 2 ↪ Fin n :=
  ⟨fun k => if k = 0 then i else j, fun a b h => by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hij
    · exact absurd h.symm hij
    · rfl⟩

@[simp] private lemma wire2_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 0 = i := rfl

@[simp] private lemma wire2_one {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 1 = j := rfl

private def fin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun x := (x 0, x 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

/-- Pure-Clifford prep circuit `[H[0], CNOT[0, 1], S[0]]` for `|φ₀⟩ = (|00⟩ + i|11⟩) / √2`. -/
noncomputable def prepPhi0 : Circuit 2 :=
  [ ⟨1, Gate.hadamard, wire1 0⟩,
    ⟨2, Gate.cnot, wire2 0 1 (by decide)⟩,
    ⟨1, phaseS, wire1 0⟩ ]

/-- Pure-Clifford preparation circuit `[H[0], CNOT[0, 1], X[1]]` for `|φ₁⟩ = (|01⟩ + |10⟩) / √2`. -/
noncomputable def prepPhi1 : Circuit 2 :=
  [ ⟨1, Gate.hadamard, wire1 0⟩,
    ⟨2, Gate.cnot, wire2 0 1 (by decide)⟩,
    ⟨1, Gate.not, wire1 1⟩ ]

theorem prepPhi0_isOver_cliffordPure : prepPhi0.IsOver cliffordPureGateSet := by
  intro g hg
  simp only [prepPhi0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp [cliffordPureGateSet]

theorem prepPhi1_isOver_cliffordPure : prepPhi1.IsOver cliffordPureGateSet := by
  intro g hg
  simp only [prepPhi1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp [cliffordPureGateSet]

/-- `prepPhi0` uses `3` pure-Clifford gates. -/
@[simp] theorem length_prepPhi0 : prepPhi0.length = 3 := by rfl

/-- `prepPhi1` uses `3` pure-Clifford gates. -/
@[simp] theorem length_prepPhi1 : prepPhi1.length = 3 := by rfl

/-- First 2-qubit stabilizer basis state `|φ₀⟩ = (|00⟩ + i|11⟩) / √2`. -/
noncomputable def pairStabPhi0 : Qubits 2 := prepPhi0.run (fun _ => false)

/-- Second 2-qubit stabilizer basis state `|φ₁⟩ = (|01⟩ + |10⟩) / √2`. -/
noncomputable def pairStabPhi1 : Qubits 2 := prepPhi1.run (fun _ => false)

/-- Defining circuit-run equation for `pairStabPhi0`. -/
theorem pairStabPhi0_def : pairStabPhi0 = prepPhi0.run (fun _ => false) := by rfl

/-- Defining circuit-run equation for `pairStabPhi1`. -/
theorem pairStabPhi1_def : pairStabPhi1 = prepPhi1.run (fun _ => false) := by rfl

private lemma eval_hadamard_wire0_zero :
    (PlacedGate.mk 1 Gate.hadamard (wire1 (0 : Fin 2))).eval (ket (fun _ : Fin 2 => false)) =
      WithLp.toLp 2 fun y : Fin 2 → Bool =>
        if y 1 = false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  have hcond : (∀ j : Fin 2, (¬∃ i : Fin 1, wire1 (0 : Fin 2) i = j) → y j = false) ↔
      y 1 = false := by
    constructor
    · intro h
      exact h 1 (by rintro ⟨i, hi⟩; exact absurd (congrArg Fin.val hi) (by simp))
    · intro h j hj
      fin_cases j
      · exact absurd ⟨0, rfl⟩ hj
      · exact h
  by_cases hy1 : y 1 = false
  · dsimp only
    rw [ite_eq_left (hcond.mpr hy1),
      ite_eq_left hy1, Gate.hadamard_apply]
    simp
  · dsimp only
    rw [ite_eq_right (fun h => hy1 (hcond.mp h)),
      ite_eq_right hy1]

private lemma eval_cnot_bell :
    (PlacedGate.mk 2 Gate.cnot (wire2 (0 : Fin 2) 1 (by decide))).eval
      (WithLp.toLp 2 fun y : Fin 2 → Bool =>
        if y 1 = false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) =
      WithLp.toLp 2 fun y : Fin 2 → Bool =>
        if y 0 = y 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  ext y
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [← fin2BoolEquiv.symm.sum_comp, Fintype.sum_prod_type]
  have hcnot : ∀ a b : Bool,
      (PlacedGate.mk 2 Gate.cnot (wire2 (0 : Fin 2) 1 (by decide))).matrix y
        (fin2BoolEquiv.symm (a, b)) =
        if y 0 = a ∧ y 1 = (b ^^ a) then 1 else 0 := fun a b => by
    rw [PlacedGate.matrix_apply]
    have htriv : ∀ j : Fin 2, (¬∃ i : Fin 2, wire2 (0 : Fin 2) 1 (by decide) i = j) →
        y j = fin2BoolEquiv.symm (a, b) j := fun j hj => by
      fin_cases j
      · exact absurd ⟨0, rfl⟩ hj
      · exact absurd ⟨1, rfl⟩ hj
    rw [ite_eq_left htriv, Gate.cnot_apply]
    have hiff :
        (y ∘ wire2 (0 : Fin 2) 1 (by decide) =
          Function.update (fin2BoolEquiv.symm (a, b) ∘ wire2 (0 : Fin 2) 1 (by decide)) 1
            ((fin2BoolEquiv.symm (a, b) ∘ wire2 (0 : Fin 2) 1 (by decide)) 1 ^^
              (fin2BoolEquiv.symm (a, b) ∘ wire2 (0 : Fin 2) 1 (by decide)) 0)) ↔
        (y 0 = a ∧ y 1 = (b ^^ a)) := by
      rw [funext_iff]
      constructor
      · intro h
        exact ⟨by simpa [fin2BoolEquiv] using h 0,
               by simpa [fin2BoolEquiv] using h 1⟩
      · rintro ⟨h0, h1⟩ k
        fin_cases k <;> simp [fin2BoolEquiv, h0, h1]
    simp only [hiff]
  simp_rw [hcnot]
  simp only [fin2BoolEquiv, Fintype.sum_bool]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp

theorem pairStabPhi0_apply (y : Fin 2 → Bool) :
    pairStabPhi0.ofLp y =
      (if y 0 = false ∧ y 1 = false then (1 : ℂ)
       else if y 0 = true ∧ y 1 = true then Complex.I else 0) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  unfold pairStabPhi0 prepPhi0 Circuit.run
  rw [Circuit.eval_cons, eval_hadamard_wire0_zero, Circuit.eval_cons, eval_cnot_bell,
    Circuit.eval_cons, Circuit.eval_nil]
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [← fin2BoolEquiv.symm.sum_comp, Fintype.sum_prod_type]
  have hS : ∀ a b : Bool,
      (PlacedGate.mk 1 phaseS (wire1 (0 : Fin 2))).matrix y (fin2BoolEquiv.symm (a, b)) =
        if y 1 = b ∧ y 0 = a then (if a then Complex.I else 1) else 0 := fun a b => by
    rw [PlacedGate.matrix_apply]
    have hcond : (∀ j : Fin 2, (¬∃ i : Fin 1, wire1 (0 : Fin 2) i = j) →
        y j = fin2BoolEquiv.symm (a, b) j) ↔ y 1 = b := by
      constructor
      · intro h
        simpa [fin2BoolEquiv] using h 1
          (by rintro ⟨i, hi⟩; exact absurd (congrArg Fin.val hi) (by simp))
      · intro h j hj; fin_cases j
        · exact absurd ⟨0, rfl⟩ hj
        · simpa [fin2BoolEquiv] using h
    rw [phaseS_apply]
    by_cases hy1 : y 1 = b
    · rw [ite_eq_left (hcond.mpr hy1)]
      simp [hy1, fin2BoolEquiv]
    · rw [ite_eq_right (fun h => hy1 (hcond.mp h))]
      simp [hy1]
  simp_rw [hS]
  simp only [fin2BoolEquiv, Fintype.sum_bool]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp

theorem pairStabPhi1_apply (y : Fin 2 → Bool) :
    pairStabPhi1.ofLp y =
      (if y 0 ≠ y 1 then (1 : ℂ) else 0) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  unfold pairStabPhi1 prepPhi1 Circuit.run
  rw [Circuit.eval_cons, eval_hadamard_wire0_zero, Circuit.eval_cons, eval_cnot_bell,
    Circuit.eval_cons, Circuit.eval_nil]
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [← fin2BoolEquiv.symm.sum_comp, Fintype.sum_prod_type]
  have hX : ∀ a b : Bool,
      (PlacedGate.mk 1 Gate.not (wire1 (1 : Fin 2))).matrix y (fin2BoolEquiv.symm (a, b)) =
        if y 0 = a ∧ y 1 = !b then 1 else 0 := fun a b => by
    rw [PlacedGate.matrix_apply]
    have hcond : (∀ j : Fin 2, (¬∃ i : Fin 1, wire1 (1 : Fin 2) i = j) →
        y j = fin2BoolEquiv.symm (a, b) j) ↔ y 0 = a := by
      constructor
      · intro h
        simpa [fin2BoolEquiv] using h 0
          (by rintro ⟨i, hi⟩; exact absurd (congrArg Fin.val hi) (by simp))
      · intro h j hj; fin_cases j
        · simpa [fin2BoolEquiv] using h
        · exact absurd ⟨0, rfl⟩ hj
    rw [Gate.not_apply]
    have hiff :
        (y ∘ wire1 (1 : Fin 2) = fun _ => !(fin2BoolEquiv.symm (a, b) ∘ wire1 (1 : Fin 2)) 0) ↔
          y 1 = !b := by
      rw [funext_iff]
      constructor
      · intro h; simpa [fin2BoolEquiv] using h 0
      · intro h k; fin_cases k; simpa [fin2BoolEquiv] using h
    by_cases hy0 : y 0 = a
    · rw [ite_eq_left (hcond.mpr hy0)]
      simp only [hy0, true_and, hiff]
    · rw [ite_eq_right (fun h => hy0 (hcond.mp h))]
      simp [hy0]
  simp_rw [hX]
  simp only [fin2BoolEquiv, Fintype.sum_bool]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp

/-- **Explicit 2-term magic-state pair stabilizer decomposition (`χ(|T⟩^{\otimes 2}) ≤ 2`):**
`|T⟩^{\otimes 2} = (1/√2) • |φ₀⟩ + (ζ₈/√2) • |φ₁⟩` over `cliffordRing`. -/
theorem magicStateT_tensor_two_eq_pairStab :
    tensorQubits magicStateT magicStateT =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pairStabPhi0 +
      (zeta8 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • pairStabPhi1 := by
  ext y
  simp only [tensorQubits_apply, magicStateT_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, pairStabPhi0_apply, pairStabPhi1_apply]
  have h0 : (⟨(0 : Fin 1).val, by omega⟩ : Fin 2) = 0 := rfl
  have h1 : (⟨1 + (0 : Fin 1).val, by omega⟩ : Fin 2) = 1 := rfl
  rw [h0, h1]
  have hsq : zeta8 * zeta8 = Complex.I := by rw [← sq]; exact zeta8_sq
  cases hy0 : y 0 <;> cases hy1 : y 1
  · simp
  · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, ne_eq, not_false_eq_true,
      and_false, false_and, zero_mul, mul_zero, zero_add, one_mul]
    ring
  · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_false_eq_true,
      and_false, false_and, zero_mul, mul_zero, zero_add, one_mul]
  · simp only [Bool.true_eq_false, ↓reduceIte, ne_eq, not_true_eq_false, and_self,
      zero_mul, add_zero, mul_zero]
    linear_combination (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 * hsq

/-! ### 4. Inductive `2 ^ ((t + 1) / 2)` stabilizer decomposition of `|T⟩^{\otimes t}` -/

/-- The `t`-qubit tensor power `|T⟩^{\otimes t}`. -/
noncomputable def tensorMagicState (t : ℕ) : Qubits t :=
  WithLp.toLp 2 fun x => ∏ i : Fin t, magicStateT.ofLp (fun _ => x i)

@[simp] theorem tensorMagicState_apply (t : ℕ) (x : Fin t → Bool) :
    (tensorMagicState t).ofLp x = ∏ i : Fin t, magicStateT.ofLp (fun _ => x i) := by
  rfl

private theorem tensorMagicState_add (m n : ℕ) :
    tensorMagicState (m + n) = tensorQubits (tensorMagicState m) (tensorMagicState n) := by
  ext z
  simp only [tensorMagicState_apply, tensorQubits_apply]
  rw [Fin.prod_univ_add]
  rfl

private noncomputable def pairStabCoeff0 : cliffordRing :=
  ⟨(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), invSqrtTwo_mem_cliffordRing⟩

private noncomputable def pairStabCoeff1 : cliffordRing :=
  ⟨zeta8 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ),
    mul_mem zeta8_mem_cliffordRing invSqrtTwo_mem_cliffordRing⟩

private lemma pairStabIndex_succ_succ (t : ℕ) :
    2 ^ ((t + 2 + 1) / 2) = 2 ^ ((t + 1) / 2) * 2 := by
  have h : (t + 2 + 1) / 2 = (t + 1) / 2 + 1 := by omega
  rw [h, pow_succ]

/-- Recursive pure-Clifford stabilizer circuit family preparing the `2 ^ ((t + 1) / 2)`
terms of `|T⟩^{\otimes t}`. -/
noncomputable def pairStabCircuit : (t : ℕ) → Fin (2 ^ ((t + 1) / 2)) → Circuit t
  | 0, _ => []
  | 1, b => if b.val = 0 then [] else [⟨1, Gate.not, wire1 0⟩]
  | t + 2, b =>
    let b' : Fin (2 ^ ((t + 1) / 2) * 2) := b.cast (pairStabIndex_succ_succ t)
    let p := finProdFinEquiv.symm b'
    (pairStabCircuit t p.1).mapWires (leftEmb t 2) ++
      (if p.2 = 0 then prepPhi0 else prepPhi1).mapWires (rightEmb t 2)

/-- Exact `cliffordRing` coefficients of the `2 ^ ((t + 1) / 2)` stabilizer terms of
`|T⟩^{\otimes t}`. -/
noncomputable def pairStabCoeff : (t : ℕ) → Fin (2 ^ ((t + 1) / 2)) → cliffordRing
  | 0, _ => 1
  | 1, b => if b.val = 0 then pairStabCoeff0 else pairStabCoeff1
  | t + 2, b =>
    let b' : Fin (2 ^ ((t + 1) / 2) * 2) := b.cast (pairStabIndex_succ_succ t)
    let p := finProdFinEquiv.symm b'
    pairStabCoeff t p.1 * (if p.2 = 0 then pairStabCoeff0 else pairStabCoeff1)

/-- At `t = 0`, the unique stabilizer preparation circuit is empty. -/
@[simp] theorem pairStabCircuit_zero (b : Fin (2 ^ ((0 + 1) / 2))) :
    pairStabCircuit 0 b = [] := by rfl

/-- At `t = 0`, the unique stabilizer coefficient is `1`. -/
@[simp] theorem pairStabCoeff_zero (b : Fin (2 ^ ((0 + 1) / 2))) :
    pairStabCoeff 0 b = 1 := by rfl

/-- Each `t`-qubit stabilizer preparation circuit in `pairStabCircuit t` has at most
`3 * ((t + 1) / 2)` pure-Clifford gates. -/
theorem length_pairStabCircuit_le :
    ∀ (t : ℕ) (b : Fin (2 ^ ((t + 1) / 2))),
      (pairStabCircuit t b).length ≤ 3 * ((t + 1) / 2)
  | 0, _ => by simp [pairStabCircuit]
  | 1, b => by
    dsimp only [pairStabCircuit]
    split_ifs <;> decide
  | t + 2, b => by
    dsimp only [pairStabCircuit]
    rw [List.length_append, Circuit.mapWires, Circuit.mapWires, List.length_map, List.length_map]
    set p := finProdFinEquiv.symm (b.cast (pairStabIndex_succ_succ t))
    have ih := length_pairStabCircuit_le t p.1
    have hphi : (if p.2 = 0 then prepPhi0 else prepPhi1).length ≤ 3 := by
      split_ifs <;> simp [prepPhi0, prepPhi1]
    omega

/-- Every circuit in `pairStabCircuit t` uses only pure Clifford gates. -/
theorem pairStabCircuit_isOver_cliffordPure :
    ∀ (t : ℕ) (b : Fin (2 ^ ((t + 1) / 2))),
      (pairStabCircuit t b).IsOver cliffordPureGateSet
  | 0, _ => fun _ hg => by simp [pairStabCircuit] at hg
  | 1, b => by
    intro g hg
    dsimp [pairStabCircuit] at hg
    split_ifs at hg
    · simp at hg
    · simp only [List.mem_singleton] at hg
      subst hg
      simp [cliffordPureGateSet]
  | t + 2, b => by
    intro g hg
    dsimp [pairStabCircuit] at hg
    rw [List.mem_append] at hg
    rcases hg with hL | hR
    · exact mapWires_isOver (leftEmb t 2) (pairStabCircuit_isOver_cliffordPure t _) g hL
    · apply mapWires_isOver (rightEmb t 2) _ g hR
      split_ifs
      · exact prepPhi0_isOver_cliffordPure
      · exact prepPhi1_isOver_cliffordPure

private lemma magicStateT_eq_sum_one :
    tensorMagicState 1 =
      ∑ b : Fin (2 ^ ((1 + 1) / 2)),
        (pairStabCoeff 1 b : ℂ) • (pairStabCircuit 1 b).run (fun _ => false) := by
  let e : Fin (2 ^ ((1 + 1) / 2)) ≃ Fin 2 := finCongr (by decide)
  rw [← e.symm.sum_comp, Fin.sum_univ_two]
  ext x
  have hnot : Circuit.run ([⟨1, Gate.not, wire1 (0 : Fin 1)⟩] : Circuit 1) (fun _ => false) =
      ket (fun _ : Fin 1 => true) := by
    unfold Circuit.run
    rw [Circuit.eval_cons, Circuit.eval_nil]
    ext y
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
    have htriv : ∀ j : Fin 1, (¬∃ i : Fin 1, wire1 (0 : Fin 1) i = j) → y j = false :=
      fun j hj => absurd ⟨0, Fin.eq_zero j ▸ rfl⟩ hj
    rw [ite_eq_left htriv, Gate.not_apply]
    have hiff :
        (y ∘ wire1 (0 : Fin 1) = fun _ => !((fun _ : Fin 1 => false) ∘ wire1 (0 : Fin 1)) 0) ↔
          y = fun _ => true := by
      rw [funext_iff, funext_iff]
      constructor
      · intro h i; rw [Fin.eq_zero i]; simpa using h 0
      · intro h i; rw [Fin.eq_zero i]; simpa using h 0
    simp only [hiff]
  have h0val : (e.symm 0).val = 0 := rfl
  have h1val : (e.symm 1).val = 1 := rfl
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pairStabCoeff, pairStabCircuit,
    h0val, h1val, Nat.one_ne_zero, ↓reduceIte]
  rw [hnot]
  simp only [tensorMagicState_apply, Fin.prod_univ_one, magicStateT_apply, Circuit.run,
    Circuit.eval_nil, ket_apply, pairStabCoeff0, pairStabCoeff1]
  have hx0 : (x = fun _ => false) ↔ x 0 = false := by
    rw [funext_iff]; exact ⟨fun h => h 0, fun h i => by rw [Fin.eq_zero i]; exact h⟩
  have hx1 : (x = fun _ => true) ↔ x 0 = true := by
    rw [funext_iff]; exact ⟨fun h => h 0, fun h i => by rw [Fin.eq_zero i]; exact h⟩
  cases h : x 0 <;> simp [hx0, hx1, h]

/-- **Inductive `2 ^ ⌈t / 2⌉` stabilizer decomposition of `|T⟩^{\otimes t}`:**
every `t`-qubit tensor power of magic states is an explicit `cliffordRing`-linear combination of
`2 ^ ((t + 1) / 2)` pure-Clifford stabilizer states. -/
theorem tensorMagicState_eq_sum_pairStab :
    ∀ t : ℕ,
      tensorMagicState t =
        ∑ b : Fin (2 ^ ((t + 1) / 2)),
          (pairStabCoeff t b : ℂ) • (pairStabCircuit t b).run (fun _ => false)
  | 0 => by
    ext x
    simp [tensorMagicState_apply, pairStabCoeff, pairStabCircuit, Circuit.run, ket_apply,
      Subsingleton.elim x (fun _ => false)]
  | 1 => magicStateT_eq_sum_one
  | t + 2 => by
    have hzero : (ket (fun _ : Fin (t + 2) => false)) =
        tensorQubits (ket (fun _ : Fin t => false)) (ket (fun _ : Fin 2 => false)) := by
      ext z
      simp only [ket_apply, tensorQubits_apply]
      have hiff : (z = fun _ => false) ↔
          ((fun i : Fin t => z ⟨i.val, by omega⟩) = fun _ => false) ∧
          ((fun j : Fin 2 => z ⟨t + j.val, by omega⟩) = fun _ => false) := by
        simp only [funext_iff]
        constructor
        · intro h; exact ⟨fun i => h _, fun j => h _⟩
        · rintro ⟨h1, h2⟩ k
          have hklt := k.isLt
          by_cases hk : k.val < t
          · exact h1 ⟨k.val, hk⟩
          · have hk2 := h2 ⟨k.val - t, by omega⟩
            have heq : (⟨t + (k.val - t), by omega⟩ : Fin (t + 2)) = k :=
              Fin.ext (by dsimp only; omega)
            rwa [heq] at hk2
      by_cases hz : z = fun _ => false
      · rcases hiff.mp hz with ⟨h1, h2⟩; simp [hz]
      · simp only [hz, ↓reduceIte]
        by_cases h1 : (fun i : Fin t => z ⟨i.val, by omega⟩) = fun _ => false
        · have h2 : (fun j : Fin 2 => z ⟨t + j.val, by omega⟩) ≠ fun _ => false :=
            fun h2 => hz (hiff.mpr ⟨h1, h2⟩)
          simp [h1, h2]
        · simp [h1]
    have hpair : tensorMagicState 2 = tensorQubits magicStateT magicStateT := by
      ext z
      simp [tensorMagicState_apply, Fin.prod_univ_two, tensorQubits_apply]
    rw [tensorMagicState_add t 2, hpair, magicStateT_tensor_two_eq_pairStab,
      tensorMagicState_eq_sum_pairStab t]
    have hcast :
        (∑ b : Fin (2 ^ ((t + 2 + 1) / 2)),
            (pairStabCoeff (t + 2) b : ℂ) • (pairStabCircuit (t + 2) b).run (fun _ => false)) =
        ∑ p : Fin (2 ^ ((t + 1) / 2)) × Fin 2,
          ((pairStabCoeff t p.1 : ℂ) *
              (if p.2 = 0 then (pairStabCoeff0 : ℂ) else (pairStabCoeff1 : ℂ))) •
            tensorQubits ((pairStabCircuit t p.1).run (fun _ => false))
              ((if p.2 = 0 then prepPhi0 else prepPhi1).run (fun _ => false)) := by
      let eqv := (finCongr (pairStabIndex_succ_succ t)).trans finProdFinEquiv.symm
      rw [← eqv.symm.sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      have heqv : finProdFinEquiv.symm ((eqv.symm p).cast (pairStabIndex_succ_succ t)) = p := by
        simp [eqv]
      simp only [pairStabCoeff, pairStabCircuit, heqv, Circuit.run, Circuit.eval_append,
        hzero, eval_mapWires_left, eval_mapWires_right]
      push_cast
      split_ifs <;> rfl
    rw [hcast, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    rw [tensorQubits_sum_left]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      tensorQubits_add_right, tensorQubits_smul_left, tensorQubits_smul_right,
      pairStabCoeff0, pairStabCoeff1, pairStabPhi0, pairStabPhi1, smul_smul]
    simp only [mul_comm]

/-! ### 5. Exact `T`-gadget post-selection and `2 ^ ((t + 1) / 2)` circuit amplitude sums -/

/-- Predicate recognizing a non-Clifford `T` or `T†` placed gate. -/
@[expose] def isNonCliffordT {n : ℕ} (g : PlacedGate n) : Prop :=
  (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, Gate.phaseT⟩ ∨
    (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, star Gate.phaseT⟩

/-- Number of `T` and `T†` gates in a quantum circuit `Q`. -/
noncomputable def tGateCount {n : ℕ} (Q : Circuit n) : ℕ :=
  open Classical in Q.countP (fun g => decide (isNonCliffordT g))

/-- The empty circuit has zero `T`/`T†` gates. -/
@[simp] theorem tGateCount_nil {n : ℕ} : tGateCount ([] : Circuit n) = 0 := by
  classical
  simp [tGateCount]

/-- Prepending a non-Clifford `T` or `T†` gate increments `tGateCount` by `1`. -/
theorem tGateCount_cons_of_isNonCliffordT {n : ℕ} {g : PlacedGate n} (hg : isNonCliffordT g)
    (C : Circuit n) :
    tGateCount (g :: C) = tGateCount C + 1 := by
  classical
  simp [tGateCount, hg]

/-- Prepending any gate other than `T` or `T†` leaves `tGateCount` unchanged. -/
theorem tGateCount_cons_of_not_isNonCliffordT {n : ℕ} {g : PlacedGate n} (hg : ¬ isNonCliffordT g)
    (C : Circuit n) :
    tGateCount (g :: C) = tGateCount C := by
  classical
  simp [tGateCount, hg]

/-- `tGateCount` is additive under circuit concatenation. -/
@[simp] theorem tGateCount_append {n : ℕ} (C D : Circuit n) :
    tGateCount (C ++ D) = tGateCount C + tGateCount D := by
  classical
  simp [tGateCount, List.countP_append]

/-- The `T`-gate count never exceeds the total gate count of `Q`. -/
theorem tGateCount_le_length {n : ℕ} (Q : Circuit n) :
    tGateCount Q ≤ Q.length := by
  classical
  exact List.countP_le_length

private lemma not_isNonCliffordT_of_mem_cliffordPure {n : ℕ} {g : PlacedGate n}
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ cliffordPureGateSet) :
    ¬ isNonCliffordT g := by
  rcases g with ⟨arity, gate, wires⟩
  simp only [cliffordPureGateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [isNonCliffordT]
  have hre_pos : (0 : ℝ) < zeta8.re := by
    rw [zeta8_eq]
    have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul]
    positivity
  have hre_star : (0 : ℝ) < (star zeta8).re := by
    simpa only [Complex.star_def, Complex.conj_re] using hre_pos
  have hdiag_ne : ∀ (U : Gate 1), (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ => true) (fun _ => true) ≠ zeta8 →
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ => true) (fun _ => true) ≠ star zeta8 →
      ¬ ((⟨1, U⟩ : Σ k, Gate k) = ⟨1, Gate.phaseT⟩ ∨
        (⟨1, U⟩ : Σ k, Gate k) = ⟨1, star Gate.phaseT⟩) := by
    intro U h1 h2
    rintro (heq | heq)
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at heq
      apply h1; rw [heq, phaseT_eq_zeta8_diag]; simp
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at heq
      apply h2; rw [heq]
      change star ((Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ => true) (fun _ => true)) = star zeta8
      rw [phaseT_eq_zeta8_diag]; simp
  rcases hg with h | h | h | h | h | h | h
  · rw [h]
    rintro (heq | heq)
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at heq
      have h0 : (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => false) (fun _ => true) =
        (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => false) (fun _ => true) := by rw [heq]
      rw [Gate.hadamard_apply, phaseT_eq_zeta8_diag] at h0; simp at h0
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at heq
      have h0 : (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => false) (fun _ => true) =
        ((star Gate.phaseT : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ => false) (fun _ => true) := by rw [heq]
      rw [Gate.hadamard_apply] at h0
      change _ = star ((Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ => true) (fun _ => false)) at h0
      rw [phaseT_eq_zeta8_diag] at h0; simp at h0
  · rw [h]
    apply hdiag_ne phaseS
    · intro heq
      have hre := congrArg Complex.re heq
      rw [phaseS_apply] at hre
      simp only [↓reduceIte, Complex.I_re] at hre
      linarith
    · intro heq
      have hre := congrArg Complex.re heq
      rw [phaseS_apply] at hre
      simp only [↓reduceIte, Complex.I_re] at hre
      linarith
  · rw [h]
    apply hdiag_ne Gate.not
    · intro heq
      have hre := congrArg Complex.re heq
      rw [Gate.not_apply] at hre
      have hne : ¬((fun _ : Fin 1 => true) = fun _ => !true) := fun hc =>
        Bool.noConfusion (congrFun hc 0)
      rw [ite_eq_right hne, Complex.zero_re] at hre
      linarith
    · intro heq
      have hre := congrArg Complex.re heq
      rw [Gate.not_apply] at hre
      have hne : ¬((fun _ : Fin 1 => true) = fun _ => !true) := fun hc =>
        Bool.noConfusion (congrFun hc 0)
      rw [ite_eq_right hne, Complex.zero_re] at hre
      linarith
  · rw [h]
    apply hdiag_ne Gate.pauliZ
    · intro heq
      have hre := congrArg Complex.re heq
      rw [Gate.pauliZ_apply] at hre
      simp only [↓reduceIte, Complex.neg_re, Complex.one_re] at hre
      linarith
    · intro heq
      have hre := congrArg Complex.re heq
      rw [Gate.pauliZ_apply] at hre
      simp only [↓reduceIte, Complex.neg_re, Complex.one_re] at hre
      linarith
  · rw [h]; rintro (heq | heq) <;> exact absurd (congrArg Sigma.fst heq) (by decide)
  · rw [h]; rintro (heq | heq) <;> exact absurd (congrArg Sigma.fst heq) (by decide)
  · rw [h]; rintro (heq | heq) <;> exact absurd (congrArg Sigma.fst heq) (by decide)

/-- Every pure-Clifford circuit has `tGateCount Q = 0`. -/
theorem tGateCount_eq_zero_of_isOver_cliffordPure {n : ℕ} {Q : Circuit n}
    (hQ : Q.IsOver cliffordPureGateSet) :
    tGateCount Q = 0 := by
  classical
  unfold tGateCount
  rw [List.countP_eq_zero]
  intro g hg
  simp only [decide_eq_true_eq]
  exact not_isNonCliffordT_of_mem_cliffordPure (hQ g hg)

/-- Post-selecting the `t` trailing ancilla qubits of an `(n + t)`-qubit state onto `|0^t⟩`. -/
noncomputable def postselectAncillaZero {n t : ℕ} (ψ : Qubits (n + t)) : Qubits n :=
  WithLp.toLp 2 fun y => ψ.ofLp (padAncilla n t y)

@[simp] theorem postselectAncillaZero_apply {n t : ℕ} (ψ : Qubits (n + t)) (y : Fin n → Bool) :
    (postselectAncillaZero ψ).ofLp y = ψ.ofLp (padAncilla n t y) := by
  rfl

theorem postselectAncillaZero_add {n t : ℕ} (ψ φ : Qubits (n + t)) :
    postselectAncillaZero (ψ + φ) = postselectAncillaZero ψ + postselectAncillaZero φ := by
  ext y; simp

theorem postselectAncillaZero_smul {n t : ℕ} (c : ℂ) (ψ : Qubits (n + t)) :
    postselectAncillaZero (c • ψ) = c • postselectAncillaZero ψ := by
  ext y; simp

theorem postselectAncillaZero_sum {n t : ℕ} {ι : Type*} (s : Finset ι) (ψ : ι → Qubits (n + t)) :
    postselectAncillaZero (∑ i ∈ s, ψ i) = ∑ i ∈ s, postselectAncillaZero (ψ i) := by
  ext y; simp [postselectAncillaZero_apply]

private lemma placedGate_eq_wire1 {n : ℕ} {g : PlacedGate n} {U : Gate 1}
    (h : (⟨g.arity, g.gate⟩ : Σ m, Gate m) = ⟨1, U⟩) :
    g = PlacedGate.mk 1 U
      (wire1 (g.wires ⟨0, by have := congrArg Sigma.fst h; dsimp at this; omega⟩)) := by
  rcases g with ⟨arity, gate, wires⟩
  simp only [Sigma.mk.inj_iff] at h
  rcases h with ⟨rfl, hgate⟩
  simp only [heq_eq_eq] at hgate
  subst hgate
  congr 1; ext i; fin_cases i; rfl

/-- Recursive pure-Clifford `T`-gadget compilation helper consuming magic ancillas starting at
index `k` within an `(n + t)`-qubit register. -/
private noncomputable def gadgetizeAux {n t : ℕ} : (k : ℕ) → (Q : Circuit n) → Circuit (n + t)
  | _, [] => []
  | k, g :: C =>
    open Classical in
    if hT : (⟨g.arity, g.gate⟩ : Σ m, Gate m) = ⟨1, Gate.phaseT⟩ then
      if hk : k < t then
        let w : Fin n := g.wires ⟨0, by have h := congrArg Sigma.fst hT; dsimp at h; omega⟩
        ⟨2, Gate.cnot, wire2 (leftEmb n t w) (rightEmb n t ⟨k, hk⟩)
          (leftEmb_ne_rightEmb w ⟨k, hk⟩)⟩ :: gadgetizeAux (k + 1) C
      else gadgetizeAux (k + 1) C
    else if hTD : (⟨g.arity, g.gate⟩ : Σ m, Gate m) = ⟨1, star Gate.phaseT⟩ then
      if hk : k < t then
        let w : Fin n := g.wires ⟨0, by have h := congrArg Sigma.fst hTD; dsimp at h; omega⟩
        ⟨2, Gate.cnot, wire2 (leftEmb n t w) (rightEmb n t ⟨k, hk⟩)
          (leftEmb_ne_rightEmb w ⟨k, hk⟩)⟩ ::
          ⟨1, phaseS, wire1 (leftEmb n t w)⟩ ::
          ⟨1, Gate.pauliZ, wire1 (leftEmb n t w)⟩ :: gadgetizeAux (k + 1) C
      else gadgetizeAux (k + 1) C
    else
      ⟨g.arity, g.gate, g.wires.trans (leftEmb n t)⟩ :: gadgetizeAux k C

/-- Pure-Clifford `T`-gadget compilation of `Q : Circuit n` onto `n + tGateCount Q` qubits. -/
noncomputable def gadgetizeCliffordT {n : ℕ} (Q : Circuit n) : Circuit (n + tGateCount Q) :=
  gadgetizeAux 0 Q

private theorem length_gadgetizeAux_le {n t : ℕ} :
    ∀ (k : ℕ) (Q : Circuit n),
      (gadgetizeAux (t := t) k Q).length ≤ Q.length + 2 * tGateCount Q
  | _, [] => by simp [gadgetizeAux]
  | k, g :: C => by
    classical
    unfold gadgetizeAux
    by_cases hT : (⟨g.arity, g.gate⟩ : Σ m, Gate m) = ⟨1, Gate.phaseT⟩
    · have hgT : isNonCliffordT g := Or.inl hT
      have ih := length_gadgetizeAux_le (t := t) (k + 1) C
      rw [dite_eq_left hT, tGateCount_cons_of_isNonCliffordT hgT, List.length_cons]
      split_ifs
      · simp only [List.length_cons]; omega
      · omega
    · by_cases hTD : (⟨g.arity, g.gate⟩ : Σ m, Gate m) = ⟨1, star Gate.phaseT⟩
      · have hgTD : isNonCliffordT g := Or.inr hTD
        have ih := length_gadgetizeAux_le (t := t) (k + 1) C
        rw [dite_eq_right hT, dite_eq_left hTD, tGateCount_cons_of_isNonCliffordT hgTD,
          List.length_cons]
        split_ifs
        · simp only [List.length_cons]; omega
        · omega
      · have hnot : ¬ isNonCliffordT g := fun h => h.elim hT hTD
        have ih := length_gadgetizeAux_le (t := t) k C
        rw [dite_eq_right hT, dite_eq_right hTD, tGateCount_cons_of_not_isNonCliffordT hnot,
          List.length_cons, List.length_cons]
        omega

/-- Pure-Clifford `T`-gadget compilation increases gate count by at most `2 * tGateCount Q`
(each `T` compiles to `1` CNOT, each `T†` to `3` pure-Clifford gates `[CNOT, S, Z]`, and every
other gate stays `1` gate). -/
theorem length_gadgetizeCliffordT_le {n : ℕ} (Q : Circuit n) :
    (gadgetizeCliffordT Q).length ≤ Q.length + 2 * tGateCount Q :=
  length_gadgetizeAux_le 0 Q

private theorem gadgetizeAux_isOver_cliffordPure {n t : ℕ} (k : ℕ) (Q : Circuit n)
    (hQ : Circuit.IsOver cliffordSingleTGateSet Q) :
    Circuit.IsOver cliffordPureGateSet (gadgetizeAux (t := t) k Q) := by
  classical
  induction Q generalizing k with
  | nil => intro g hg; simp [gadgetizeAux] at hg
  | cons g C ih =>
    have hg : ⟨g.arity, g.gate⟩ ∈ cliffordSingleTGateSet := hQ g (List.mem_cons_self ..)
    have hC : Circuit.IsOver cliffordSingleTGateSet C :=
      fun g' hg' => hQ g' (List.mem_cons_of_mem _ hg')
    intro u hu
    by_cases hT : (⟨g.arity, g.gate⟩ : Σ m, Gate m) = ⟨1, Gate.phaseT⟩
    · by_cases hk : k < t
      · rw [gadgetizeAux, dite_eq_left hT, dite_eq_left hk] at hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · simp [cliffordPureGateSet]
        · exact ih (k + 1) hC u hu'
      · rw [gadgetizeAux, dite_eq_left hT, dite_eq_right hk] at hu
        exact ih (k + 1) hC u hu
    · by_cases hTD : (⟨g.arity, g.gate⟩ : Σ m, Gate m) = ⟨1, star Gate.phaseT⟩
      · by_cases hk : k < t
        · rw [gadgetizeAux, dite_eq_right hT, dite_eq_left hTD, dite_eq_left hk] at hu
          rcases List.mem_cons.mp hu with rfl | hu1
          · simp [cliffordPureGateSet]
          · rcases List.mem_cons.mp hu1 with rfl | hu2
            · simp [cliffordPureGateSet]
            · rcases List.mem_cons.mp hu2 with rfl | hu3
              · simp [cliffordPureGateSet]
              · exact ih (k + 1) hC u hu3
        · rw [gadgetizeAux, dite_eq_right hT, dite_eq_left hTD, dite_eq_right hk] at hu
          exact ih (k + 1) hC u hu
      · rw [gadgetizeAux, dite_eq_right hT, dite_eq_right hTD] at hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · simp only [cliffordSingleTGateSet, Set.mem_insert_iff] at hg
          rcases hg with h1 | h2 | h3
          · exact absurd h1 hT
          · exact absurd h2 hTD
          · exact h3
        · exact ih k hC u hu'

/-- `gadgetizeCliffordT Q` uses exclusively pure Clifford gates. -/
theorem gadgetizeCliffordT_isOver_cliffordPure {n : ℕ} {Q : Circuit n}
    (hQ : Q.IsOver cliffordSingleTGateSet) :
    (gadgetizeCliffordT Q).IsOver cliffordPureGateSet :=
  gadgetizeAux_isOver_cliffordPure 0 Q hQ

/-- Partially post-selected ancilla suffix: coordinates `< k` are fixed to `false` (already
projected), while coordinates `≥ k` remain in `|T⟩`. -/
private noncomputable def suffixMagic (t k : ℕ) : Qubits t :=
  WithLp.toLp 2 fun x =>
    if ∀ j : Fin t, j.val < k → x j = false then
      ∏ j : Fin t, if k ≤ j.val then magicStateT.ofLp (fun _ => x j) else 1
    else 0

private lemma suffixMagic_zero (t : ℕ) : suffixMagic t 0 = tensorMagicState t := by
  ext x; simp [suffixMagic, tensorMagicState_apply]

private lemma suffixMagic_self (t : ℕ) : suffixMagic t t = ket (fun _ : Fin t => false) := by
  ext x
  simp only [suffixMagic, ket_apply]
  have hiff : (∀ j : Fin t, j.val < t → x j = false) ↔ x = fun _ => false := by
    rw [funext_iff]; exact ⟨fun h j => h j j.isLt, fun h j _ => h j⟩
  simp only [hiff]
  split_ifs with hx
  · refine Finset.prod_eq_one fun j _ => ?_
    have hj := j.isLt
    simp [show ¬(t ≤ j.val) by omega]
  · rfl

private lemma postselectAncillaZero_tensorQubits_ket_zero {n t : ℕ} (ψ : Qubits n) :
    postselectAncillaZero (tensorQubits ψ (ket (fun _ : Fin t => false))) = ψ := by
  ext y
  simp only [postselectAncillaZero_apply, tensorQubits_apply, ket_apply]
  have hL : (fun i : Fin n => padAncilla n t y ⟨i.val, by omega⟩) = y := by
    funext i; simp [padAncilla_apply, i.isLt]
  have hR : (fun j : Fin t => padAncilla n t y ⟨n + j.val, by omega⟩) = fun _ => false := by
    funext j; simp [padAncilla_apply, show ¬(n + j.val < n) by omega]
  simp [hL, hR]

/-- Core `T`-gadget step: applying `CNOT(w → anc k)` to `ψ ⊗ suffixMagic t k` at any basis
coordinate `z` with `z (n + k) = false` yields `(1/√2) * (T[w] ψ ⊗ suffixMagic t (k + 1)) z`. -/
private theorem cnot_suffixMagic_step {n t k : ℕ} (hk : k < t) (w : Fin n) (ψ : Qubits n)
    (z : Fin (n + t) → Bool) (hz : z ⟨n + k, by omega⟩ = false) :
    ((PlacedGate.mk 2 Gate.cnot
        (wire2 (leftEmb n t w) (rightEmb n t ⟨k, hk⟩) (leftEmb_ne_rightEmb w ⟨k, hk⟩))).eval
      (tensorQubits ψ (suffixMagic t k))).ofLp z =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (tensorQubits ((PlacedGate.mk 1 Gate.phaseT (wire1 w)).eval ψ)
        (suffixMagic t (k + 1))).ofLp z := by
  let w' : Fin (n + t) := leftEmb n t w
  let a : Fin (n + t) := rightEmb n t ⟨k, hk⟩
  have hwa : w' ≠ a := leftEmb_ne_rightEmb w ⟨k, hk⟩
  have hcnot_apply :
      ((PlacedGate.mk 2 Gate.cnot (wire2 w' a hwa)).eval
        (tensorQubits ψ (suffixMagic t k))).ofLp z =
      (tensorQubits ψ (suffixMagic t k)).ofLp (Function.update z a (z a ^^ z w')) := by
    simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    have hentry : ∀ x : Fin (n + t) → Bool,
        (PlacedGate.mk 2 Gate.cnot (wire2 w' a hwa)).matrix z x =
          if x = Function.update z a (z a ^^ z w') then 1 else 0 := fun x => by
      rw [PlacedGate.matrix_apply, Gate.cnot_apply]
      have hiff :
          ((∀ j : Fin (n + t), (¬∃ i : Fin 2, wire2 w' a hwa i = j) → z j = x j) ∧
            z ∘ wire2 w' a hwa =
              Function.update (x ∘ wire2 w' a hwa) 1
                ((x ∘ wire2 w' a hwa) 1 ^^ (x ∘ wire2 w' a hwa) 0)) ↔
          x = Function.update z a (z a ^^ z w') := by
        constructor
        · rintro ⟨hoff, hon⟩
          have hw0 : z w' = x w' := by simpa using congrFun hon 0
          have ha1 : z a = (x a ^^ x w') := by simpa using congrFun hon 1
          funext j
          by_cases hja : j = a
          · subst hja
            simp only [Function.update_self]
            rw [hw0, ha1]
            cases x a <;> cases x w' <;> rfl
          · by_cases hjw : j = w'
            · subst hjw; rw [Function.update_of_ne hwa, hw0]
            · rw [Function.update_of_ne hja]
              exact (hoff j (by
                rintro ⟨i, hi⟩
                fin_cases i
                · exact hjw (by simpa using hi.symm)
                · exact hja (by simpa using hi.symm))).symm
        · rintro rfl
          refine ⟨fun j hj => ?_, ?_⟩
          · rw [Function.update_of_ne (fun h => hj ⟨1, by simpa using h.symm⟩)]
          · funext i
            fin_cases i
            · simp [Function.update_of_ne hwa]
            · simp only [Fin.mk_one, Function.comp_apply, wire2_one, wire2_zero,
                Function.update_self, Function.update_of_ne hwa]
              cases z a <;> cases z w' <;> rfl
      by_cases hx : x = Function.update z a (z a ^^ z w')
      · rcases hiff.mpr hx with ⟨h1, h2⟩
        rw [ite_eq_left hx, ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right hx]
        by_cases h1 : ∀ j : Fin (n + t), (¬∃ i : Fin 2, wire2 w' a hwa i = j) → z j = x j
        · have h2 : z ∘ wire2 w' a hwa ≠
              Function.update (x ∘ wire2 w' a hwa) 1
                ((x ∘ wire2 w' a hwa) 1 ^^ (x ∘ wire2 w' a hwa) 0) :=
            fun h2 => hx (hiff.mp ⟨h1, h2⟩)
          rw [ite_eq_left h1, ite_eq_right h2]
        · rw [ite_eq_right h1]
    simp_rw [hentry]
    simp
  have hT_apply :
      ((PlacedGate.mk 1 Gate.phaseT (wire1 w)).eval ψ).ofLp (fun i => z ⟨i.val, by omega⟩) =
      (if z w' then zeta8 else 1) * ψ.ofLp (fun i => z ⟨i.val, by omega⟩) := by
    simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    have hentry : ∀ x : Fin n → Bool,
        (PlacedGate.mk 1 Gate.phaseT (wire1 w)).matrix (fun i => z ⟨i.val, by omega⟩) x =
          if x = (fun i => z ⟨i.val, by omega⟩) then (if z w' then zeta8 else 1) else 0 :=
      fun x => by
        rw [PlacedGate.matrix_apply, phaseT_eq_zeta8_diag]
        have hiff :
            ((∀ j : Fin n, (¬∃ i : Fin 1, wire1 w i = j) → z ⟨j.val, by omega⟩ = x j) ∧
              z ⟨w.val, by omega⟩ = x w) ↔
            x = (fun i => z ⟨i.val, by omega⟩) := by
          constructor
          · rintro ⟨hoff, hon⟩
            funext j
            by_cases hjw : j = w
            · subst hjw; exact hon.symm
            · exact (hoff j (by rintro ⟨i, hi⟩; exact hjw (by simpa using hi.symm))).symm
          · rintro rfl
            exact ⟨fun _ _ => rfl, rfl⟩
        by_cases hx : x = (fun i => z ⟨i.val, by omega⟩)
        · rcases hiff.mpr hx with ⟨h1, h2⟩
          rw [ite_eq_left hx, ite_eq_left h1]
          simp only [Function.comp_apply, wire1_apply, h2, ↓reduceIte]
          have hzw : x w = z w' := by
            rw [← h2]; rfl
          simp only [hzw]
        · rw [ite_eq_right hx]
          by_cases h1 : ∀ j : Fin n, (¬∃ i : Fin 1, wire1 w i = j) → z ⟨j.val, by omega⟩ = x j
          · have h2 : z ⟨w.val, by omega⟩ ≠ x w := fun h2 => hx (hiff.mp ⟨h1, h2⟩)
            rw [ite_eq_left h1]
            simp only [Function.comp_apply, wire1_apply, h2, ↓reduceIte]
          · rw [ite_eq_right h1]
    simp_rw [hentry]
    simp
  rw [hcnot_apply, tensorQubits_apply, tensorQubits_apply, hT_apply]
  have hL : (fun i : Fin n => Function.update z a (z a ^^ z w') ⟨i.val, by omega⟩) =
      fun i : Fin n => z ⟨i.val, by omega⟩ := by
    funext i
    exact Function.update_of_ne (leftEmb_ne_rightEmb i ⟨k, hk⟩) (z a ^^ z w') z
  rw [hL]
  simp only [suffixMagic]
  have hz_a : z a = false := hz
  have hcond_eq :
      (∀ j : Fin t, j.val < k → Function.update z a (z a ^^ z w') ⟨n + j.val, by omega⟩ = false) ↔
      (∀ j : Fin t, j.val < k + 1 → z ⟨n + j.val, by omega⟩ = false) := by
    constructor
    · intro h j hj
      by_cases hjk : j.val = k
      · have heq : (⟨n + j.val, by omega⟩ : Fin (n + t)) = a :=
          Fin.ext (by simp only [a, rightEmb_val]; omega)
        rw [heq]; exact hz_a
      · have hne : (⟨n + j.val, by omega⟩ : Fin (n + t)) ≠ a := by
          intro he
          have hv := congrArg Fin.val he
          simp only [a, rightEmb_val] at hv
          omega
        have := h j (by omega)
        rwa [Function.update_of_ne hne] at this
    · intro h j hj
      have hne : (⟨n + j.val, by omega⟩ : Fin (n + t)) ≠ a := by
        intro he
        have hv := congrArg Fin.val he
        simp only [a, rightEmb_val] at hv
        omega
      rw [Function.update_of_ne hne]
      exact h j (by omega)
  by_cases hcond : ∀ j : Fin t, j.val < k + 1 → z ⟨n + j.val, by omega⟩ = false
  · rw [ite_eq_left (hcond_eq.mpr hcond), ite_eq_left hcond]
    let jk : Fin t := ⟨k, hk⟩
    have hsplit :
        (∏ j : Fin t,
          if k ≤ j.val then
            magicStateT.ofLp (fun _ => Function.update z a (z a ^^ z w') ⟨n + j.val, by omega⟩)
          else 1) =
        magicStateT.ofLp (fun _ => z w') *
          (∏ j : Fin t, if k + 1 ≤ j.val then magicStateT.ofLp (fun _ => z ⟨n + j.val, by omega⟩)
            else 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jk),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jk)]
      have hjk1 :
          (if k ≤ jk.val then
            magicStateT.ofLp (fun _ => Function.update z a (z a ^^ z w') ⟨n + jk.val, by omega⟩)
          else 1) = magicStateT.ofLp (fun _ => z w') := by
        simp only [jk, le_refl, ↓reduceIte]
        have ha_eq : (⟨n + k, by omega⟩ : Fin (n + t)) = a := rfl
        rw [ha_eq, Function.update_self, hz_a, Bool.false_xor]
      have hjk2 :
          (if k + 1 ≤ jk.val then magicStateT.ofLp (fun _ => z ⟨n + jk.val, by omega⟩)
            else 1) = 1 := by
        simp [jk]
      rw [hjk1, hjk2, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne_jk : j ≠ jk := (Finset.mem_erase.mp hj).1
      have hne_val : j.val ≠ k := fun h => hne_jk (Fin.ext h)
      have hne_a : (⟨n + j.val, by omega⟩ : Fin (n + t)) ≠ a := by
        intro h
        have hv := congrArg Fin.val h
        simp only [a, rightEmb_val] at hv
        omega
      rw [Function.update_of_ne hne_a]
      have hle_iff : k ≤ j.val ↔ k + 1 ≤ j.val := by omega
      simp [hle_iff]
    rw [hsplit, magicStateT_apply]
    ring
  · rw [ite_eq_right (fun h => hcond (hcond_eq.mp h)), ite_eq_right hcond]
    ring

private theorem gadgetizeAux_unused {n t : ℕ} (k0 k' : ℕ) (D : Circuit n) (hlt : k' < k0) :
    ∀ u ∈ gadgetizeAux (t := t) k0 D, ∀ i : Fin u.arity, (u.wires i).val ≠ n + k' := by
  classical
  induction D generalizing k0 with
  | nil => intro u hu; simp [gadgetizeAux] at hu
  | cons g' D' ihD' =>
    intro u hu i
    by_cases h1 : (⟨g'.arity, g'.gate⟩ : Σ m, Gate m) = ⟨1, Gate.phaseT⟩
    · by_cases h2 : k0 < t
      · rw [gadgetizeAux, dite_eq_left h1, dite_eq_left h2] at hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · fin_cases i
          · simp only [Fin.mk_zero, wire2_zero, leftEmb_val]
            have hw := (g'.wires ⟨0, by have h := congrArg Sigma.fst h1; dsimp at h; omega⟩).isLt
            omega
          · simp only [Fin.mk_one, wire2_one, rightEmb_val]
            omega
        · exact ihD' (k0 + 1) (by omega) u hu' i
      · rw [gadgetizeAux, dite_eq_left h1, dite_eq_right h2] at hu
        exact ihD' (k0 + 1) (by omega) u hu i
    · by_cases h3 : (⟨g'.arity, g'.gate⟩ : Σ m, Gate m) = ⟨1, star Gate.phaseT⟩
      · by_cases h4 : k0 < t
        · rw [gadgetizeAux, dite_eq_right h1, dite_eq_left h3, dite_eq_left h4] at hu
          rcases List.mem_cons.mp hu with rfl | hu1
          · fin_cases i
            · simp only [Fin.mk_zero, wire2_zero, leftEmb_val]
              have hw := (g'.wires ⟨0, by have h := congrArg Sigma.fst h3; dsimp at h; omega⟩).isLt
              omega
            · simp only [Fin.mk_one, wire2_one, rightEmb_val]
              omega
          · rcases List.mem_cons.mp hu1 with rfl | hu2
            · rw [wire1_apply, leftEmb_val]
              have hw := (g'.wires ⟨0, by have h := congrArg Sigma.fst h3; dsimp at h; omega⟩).isLt
              omega
            · rcases List.mem_cons.mp hu2 with rfl | hu3
              · rw [wire1_apply, leftEmb_val]
                have h3' := congrArg Sigma.fst h3
                dsimp at h3'
                have hw := (g'.wires ⟨0, by omega⟩).isLt
                omega
              · exact ihD' (k0 + 1) (by omega) u hu3 i
        · rw [gadgetizeAux, dite_eq_right h1, dite_eq_left h3, dite_eq_right h4] at hu
          exact ihD' (k0 + 1) (by omega) u hu i
      · rw [gadgetizeAux, dite_eq_right h1, dite_eq_right h3] at hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · simp only [Function.Embedding.trans_apply, leftEmb_val]
          have hw := (g'.wires i).isLt
          omega
        · exact ihD' k0 hlt u hu' i

private theorem circuit_eval_eq_of_unused_wire {N : ℕ} (q : Fin N) (D : Circuit N)
    (hD : ∀ u ∈ D, ∀ i : Fin u.arity, u.wires i ≠ q)
    (φ₁ φ₂ : Qubits N)
    (hagree : ∀ x : Fin N → Bool, x q = false → φ₁.ofLp x = φ₂.ofLp x)
    (z : Fin N → Bool) (hz : z q = false) :
    (Circuit.eval D φ₁).ofLp z = (Circuit.eval D φ₂).ofLp z := by
  induction D generalizing φ₁ φ₂ with
  | nil => simpa using hagree z hz
  | cons u D ihD =>
    rw [Circuit.eval_cons, Circuit.eval_cons]
    apply ihD (fun u' hu' => hD u' (List.mem_cons_of_mem _ hu'))
    intro x hx
    simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y q = false
    · rw [hagree y hy]
    · have hzero : u.matrix x y = 0 := by
        rw [PlacedGate.matrix_apply, ite_eq_right]
        intro hall
        have hneq := hall q (by rintro ⟨i, hi⟩; exact hD u (List.mem_cons_self ..) i hi)
        exact hy (hneq.symm.trans hx)
      rw [hzero, zero_mul, zero_mul]

/-- Auxiliary invariance lemma for `gadgetizeAux` tracking the remaining magic ancillas `k..t-1`. -/
private theorem gadgetizeAux_eval_proj {n t : ℕ} (k : ℕ) (Q : Circuit n)
    (hkt : k + tGateCount Q = t)
    (ψ : Qubits n) (z : Fin (n + t) → Bool)
    (hz : ∀ j : Fin t, k ≤ j.val → z ⟨n + j.val, by omega⟩ = false) :
    (Circuit.eval (gadgetizeAux (t := t) k Q) (tensorQubits ψ (suffixMagic t k))).ofLp z =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (tGateCount Q) *
        (tensorQubits (Circuit.eval Q ψ) (suffixMagic t t)).ofLp z := by
  classical
  induction Q generalizing k ψ with
  | nil =>
    have hkt' : k = t := by simpa [tGateCount] using hkt
    subst hkt'
    simp [gadgetizeAux, tGateCount]
  | cons g C ih =>
    by_cases hT : (⟨g.arity, g.gate⟩ : Σ m, Gate m) = ⟨1, Gate.phaseT⟩
    · have hcount : tGateCount (g :: C) = tGateCount C + 1 := by
        unfold tGateCount
        exact List.countP_cons_of_pos (by simp [isNonCliffordT, hT])
      have hk : k < t := by omega
      have hktC : (k + 1) + tGateCount C = t := by omega
      let w : Fin n := g.wires ⟨0, by have h := congrArg Sigma.fst hT; dsimp at h; omega⟩
      have hg_eq : g = PlacedGate.mk 1 Gate.phaseT (wire1 w) := placedGate_eq_wire1 hT
      rw [gadgetizeAux, dite_eq_left hT, dite_eq_left hk, Circuit.eval_cons]
      have hstep := circuit_eval_eq_of_unused_wire ⟨n + k, by omega⟩
        (gadgetizeAux (t := t) (k + 1) C)
        (fun u hu i h => gadgetizeAux_unused (k + 1) k C (by omega) u hu i (congrArg Fin.val h))
        ((PlacedGate.mk 2 Gate.cnot
            (wire2 (leftEmb n t w) (rightEmb n t ⟨k, hk⟩) (leftEmb_ne_rightEmb w ⟨k, hk⟩))).eval
          (tensorQubits ψ (suffixMagic t k)))
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          tensorQubits ((PlacedGate.mk 1 Gate.phaseT (wire1 w)).eval ψ) (suffixMagic t (k + 1)))
        (fun x hx => by
          simpa [PiLp.smul_apply, smul_eq_mul] using cnot_suffixMagic_step hk w ψ x hx)
        z (hz ⟨k, hk⟩ (le_refl k))
      rw [hstep, map_smul, PiLp.smul_apply, smul_eq_mul]
      rw [ih (k + 1) hktC _ (fun j hj => hz j (by omega)), ← hg_eq, Circuit.eval_cons,
        hcount, pow_succ]
      ring
    · by_cases hTD : (⟨g.arity, g.gate⟩ : Σ m, Gate m) = ⟨1, star Gate.phaseT⟩
      · have hcount : tGateCount (g :: C) = tGateCount C + 1 := by
          unfold tGateCount
          exact List.countP_cons_of_pos (by simp [isNonCliffordT, hTD])
        have hk : k < t := by omega
        have hktC : (k + 1) + tGateCount C = t := by omega
        let w : Fin n := g.wires ⟨0, by have h := congrArg Sigma.fst hTD; dsimp at h; omega⟩
        have hg_eq : g = PlacedGate.mk 1 (star Gate.phaseT) (wire1 w) := placedGate_eq_wire1 hTD
        have hTD_eval : g.eval ψ =
            (PlacedGate.mk 1 Gate.pauliZ (wire1 w)).eval
              ((PlacedGate.mk 1 phaseS (wire1 w)).eval
                ((PlacedGate.mk 1 Gate.phaseT (wire1 w)).eval ψ)) := by
          rw [hg_eq]
          change unitaryEquiv (place (wire1 w) (star Gate.phaseT)) ψ =
            unitaryEquiv (place (wire1 w) Gate.pauliZ)
              (unitaryEquiv (place (wire1 w) phaseS)
                (unitaryEquiv (place (wire1 w) Gate.phaseT) ψ))
          rw [star_phaseT_eq_pauliZ_mul_phaseS_mul_phaseT, map_mul, map_mul,
            unitaryEquiv_mul, unitaryEquiv_mul]
        rw [gadgetizeAux, dite_eq_right hT, dite_eq_left hTD, dite_eq_left hk,
          Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons]
        have hSZ_unused : ∀ u ∈ ([⟨1, phaseS, wire1 (leftEmb n t w)⟩,
            ⟨1, Gate.pauliZ, wire1 (leftEmb n t w)⟩] ++ gadgetizeAux (t := t) (k + 1) C),
            ∀ i : Fin u.arity, u.wires i ≠ ⟨n + k, by omega⟩ := by
          intro u hu i heq
          rw [List.mem_append] at hu
          rcases hu with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl <;> (
              have hv := congrArg Fin.val heq
              have hw := w.isLt
              simp only [wire1_apply, leftEmb_val] at hv
              omega)
          · exact gadgetizeAux_unused (k + 1) k C (by omega) u h2 i (congrArg Fin.val heq)
        have hstep := circuit_eval_eq_of_unused_wire ⟨n + k, by omega⟩
          ([⟨1, phaseS, wire1 (leftEmb n t w)⟩, ⟨1, Gate.pauliZ, wire1 (leftEmb n t w)⟩] ++
            gadgetizeAux (t := t) (k + 1) C)
          hSZ_unused
          ((PlacedGate.mk 2 Gate.cnot
              (wire2 (leftEmb n t w) (rightEmb n t ⟨k, hk⟩) (leftEmb_ne_rightEmb w ⟨k, hk⟩))).eval
            (tensorQubits ψ (suffixMagic t k)))
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            tensorQubits ((PlacedGate.mk 1 Gate.phaseT (wire1 w)).eval ψ) (suffixMagic t (k + 1)))
          (fun x hx => by
            simpa [PiLp.smul_apply, smul_eq_mul] using cnot_suffixMagic_step hk w ψ x hx)
          z (hz ⟨k, hk⟩ (le_refl k))
        simp only [List.cons_append, List.nil_append, Circuit.eval_cons] at hstep
        have hwire_eq : wire1 (leftEmb n t w) = (wire1 w).trans (leftEmb n t) := by
          ext i; rfl
        rw [hstep, map_smul, map_smul, map_smul, PiLp.smul_apply, smul_eq_mul]
        rw [hwire_eq,
          eval_mapWires_gate_left (PlacedGate.mk 1 phaseS (wire1 w)),
          eval_mapWires_gate_left (PlacedGate.mk 1 Gate.pauliZ (wire1 w)),
          ← hTD_eval]
        rw [ih (k + 1) hktC _ (fun j hj => hz j (by omega)), Circuit.eval_cons, hcount, pow_succ]
        ring
      · have hnotT : ¬isNonCliffordT g := by
          rintro (h | h)
          · exact hT h
          · exact hTD h
        have hcount : tGateCount (g :: C) = tGateCount C := by
          unfold tGateCount
          exact List.countP_cons_of_neg (by simp [hnotT])
        have hktC : k + tGateCount C = t := by omega
        rw [gadgetizeAux, dite_eq_right hT, dite_eq_right hTD, Circuit.eval_cons]
        rw [eval_mapWires_gate_left, ih k hktC _ hz, Circuit.eval_cons, hcount]

/-- **Exact `T`-gadget post-selection identity on `Cslib.Quantum.Circuit`:**
running `gadgetizeCliffordT Q` on `ψ ⊗ |T⟩^{\otimes t}` and post-selecting the `t` magic ancillas
onto `|0^t⟩` recovers `(1 / √2)^t • Q.eval ψ` for every circuit `Q : Circuit n`. -/
theorem postselectAncillaZero_gadgetizeCliffordT {n : ℕ} (Q : Circuit n) (ψ : Qubits n) :
    postselectAncillaZero
      ((gadgetizeCliffordT Q).eval (tensorQubits ψ (tensorMagicState (tGateCount Q)))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (tGateCount Q) • Q.eval ψ := by
  ext y
  rw [postselectAncillaZero_apply, gadgetizeCliffordT, ← suffixMagic_zero (tGateCount Q)]
  have hz : ∀ j : Fin (tGateCount Q), 0 ≤ j.val →
      padAncilla n (tGateCount Q) y ⟨n + j.val, by omega⟩ = false := fun j _ => by
    simp [padAncilla_apply, show ¬(n + j.val < n) by omega]
  rw [gadgetizeAux_eval_proj 0 Q (by omega) ψ (padAncilla n (tGateCount Q) y) hz,
    suffixMagic_self]
  have h1 := congrArg (fun v : Qubits n => v.ofLp y)
    (postselectAncillaZero_tensorQubits_ket_zero (t := tGateCount Q) (Q.eval ψ))
  simp only [postselectAncillaZero_apply] at h1
  rw [h1]
  rfl

/-- **Exact `2 ^ ⌈t / 2⌉`-term stabilizer amplitude sum on `Cslib.Quantum.Circuit`:**
for every circuit `Q : Circuit n` with `t = tGateCount Q`, `Q.eval (ket x)` is an explicit
`2 ^ ((t + 1) / 2)`-term linear combination of post-selected gadgetized states (which are
pure-Clifford whenever `Q.IsOver cliffordSingleTGateSet`). -/
theorem cliffordT_eval_eq_sum_stabilizer {n : ℕ} (Q : Circuit n) (x : Fin n → Bool) :
    Q.eval (ket x) =
      ∑ b : Fin (2 ^ ((tGateCount Q + 1) / 2)),
        ((Real.sqrt 2 : ℂ) ^ (tGateCount Q) * (pairStabCoeff (tGateCount Q) b : ℂ)) •
          postselectAncillaZero ((gadgetizeCliffordT Q).eval
            (tensorQubits (ket x) ((pairStabCircuit (tGateCount Q) b).run (fun _ => false)))) := by
  have hpost := postselectAncillaZero_gadgetizeCliffordT Q (ket x)
  rw [tensorMagicState_eq_sum_pairStab (tGateCount Q), tensorQubits_sum_right, map_sum,
    postselectAncillaZero_sum] at hpost
  have hscale := congrArg (fun v : Qubits n => ((Real.sqrt 2 : ℂ) ^ (tGateCount Q)) • v) hpost
  simp only [smul_smul, ← mul_pow, sqrtTwo_mul_invSqrtTwo, one_pow, one_smul] at hscale
  rw [← hscale, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tensorQubits_smul_right, map_smul, postselectAncillaZero_smul, smul_smul]

/-- **Exact `2 ^ (2 * ⌈t / 2⌉)`-term doubled Born-probability sum on `Cslib.Quantum.Circuit`:**
for any output-wire projection `(O, target)`, `projProb Q x O target` equals the exact double sum
over `Fin (2 ^ ((t + 1) / 2)) × Fin (2 ^ ((t + 1) / 2))` of projected post-selected inner
products. -/
theorem cliffordT_projProb_eq_double_sum {n : ℕ} (Q : Circuit n) (x : Fin n → Bool)
    (O : Finset (Fin n)) (target : Fin n → Bool) :
    projProb Q x O target =
      ∑ a : Fin (2 ^ ((tGateCount Q + 1) / 2)),
      ∑ b : Fin (2 ^ ((tGateCount Q + 1) / 2)),
        star ((Real.sqrt 2 : ℂ) ^ (tGateCount Q) * (pairStabCoeff (tGateCount Q) a : ℂ)) *
          ((Real.sqrt 2 : ℂ) ^ (tGateCount Q) * (pairStabCoeff (tGateCount Q) b : ℂ)) *
          ∑ z : Fin n → Bool,
            if ∀ q ∈ O, z q = target q then
              star ((postselectAncillaZero ((gadgetizeCliffordT Q).eval
                (tensorQubits (ket x)
                  ((pairStabCircuit (tGateCount Q) a).run (fun _ => false))))).ofLp z) *
              (postselectAncillaZero ((gadgetizeCliffordT Q).eval
                (tensorQubits (ket x)
                  ((pairStabCircuit (tGateCount Q) b).run (fun _ => false))))).ofLp z
            else 0 := by
  let ψ : Fin (2 ^ ((tGateCount Q + 1) / 2)) → Qubits n := fun b =>
    postselectAncillaZero ((gadgetizeCliffordT Q).eval
      (tensorQubits (ket x) ((pairStabCircuit (tGateCount Q) b).run (fun _ => false))))
  let c : Fin (2 ^ ((tGateCount Q + 1) / 2)) → ℂ := fun b =>
    (Real.sqrt 2 : ℂ) ^ (tGateCount Q) * (pairStabCoeff (tGateCount Q) b : ℂ)
  have heval : ∀ z : Fin n → Bool,
      (Circuit.matrix Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x =
        ∑ b : Fin (2 ^ ((tGateCount Q + 1) / 2)), c b * (ψ b).ofLp z := fun z => by
    have h := congrArg (fun v : Qubits n => v.ofLp z) (cliffordT_eval_eq_sum_stabilizer Q x)
    rw [Circuit.eval_ket_apply] at h
    simpa [c, ψ] using h
  rw [projProb_eq]
  have hterm : ∀ z : Fin n → Bool,
      (if ∀ q ∈ O, z q = target q then
        star ((Circuit.matrix Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x) *
          (Circuit.matrix Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x
      else 0) =
      ∑ a : Fin (2 ^ ((tGateCount Q + 1) / 2)),
      ∑ b : Fin (2 ^ ((tGateCount Q + 1) / 2)),
        star (c a) * c b *
          (if ∀ q ∈ O, z q = target q then star ((ψ a).ofLp z) * (ψ b).ofLp z else 0) := by
    intro z
    by_cases hz : ∀ q ∈ O, z q = target q
    · rw [ite_eq_left hz, heval z, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ite_eq_left hz, star_mul']
      ring
    · simp [hz]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum]

/-! ### 6. Clean-ancilla exact single-amplitude uniform count and `2^n` crossover bounds -/

/-- Hadamard layer on the first `n` qubits of an `(n + m)`-qubit register. -/
noncomputable def hadamardInputLayer (n m : ℕ) : Circuit (n + m) :=
  (List.finRange n).map fun i => ⟨1, Gate.hadamard, wire1 (leftEmb n m i)⟩

/-- `hadamardInputLayer n m` contains `n` Hadamard gates. -/
@[simp] theorem length_hadamardInputLayer (n m : ℕ) :
    (hadamardInputLayer n m).length = n := by
  simp [hadamardInputLayer]

/-- Every gate in `hadamardInputLayer n m` is a pure Clifford gate (`Gate.hadamard`). -/
theorem hadamardInputLayer_isOver_cliffordPure (n m : ℕ) :
    (hadamardInputLayer n m).IsOver cliffordPureGateSet := by
  intro g hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  simp [cliffordPureGateSet]

/-- `hadamardInputLayer n m` contains zero `T`/`T†` gates. -/
@[simp] theorem tGateCount_hadamardInputLayer (n m : ℕ) :
    tGateCount (hadamardInputLayer n m) = 0 :=
  tGateCount_eq_zero_of_isOver_cliffordPure (hadamardInputLayer_isOver_cliffordPure n m)

/-- Sandwiching a circuit `Q` by `hadamardInputLayer n m` adds zero `T`-gates. -/
theorem tGateCount_hadamardSandwich {n m : ℕ} (Q : Circuit (n + m)) :
    tGateCount (hadamardInputLayer n m ++ Q ++ hadamardInputLayer n m) = tGateCount Q := by
  simp [tGateCount_append, tGateCount_hadamardInputLayer]

private theorem eval_hadamardInputLayer_ket {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    (hadamardInputLayer n m).eval (ket (fun k : Fin (n + m) =>
      if hk : k.val < n then x ⟨k.val, hk⟩ else y ⟨k.val - n, by omega⟩)) =
      ∑ r : Fin n → Bool,
        ((∏ i : Fin n, if r i && x i then (-1 : ℂ) else 1) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) •
          ket (fun k : Fin (n + m) =>
            if hk : k.val < n then r ⟨k.val, hk⟩ else y ⟨k.val - n, by omega⟩) := by
  have haux : ∀ (l : List (Fin n)) (hl : l.Nodup) (s : Fin n → Bool),
      Circuit.eval (l.map fun i => (⟨1, Gate.hadamard, wire1 (leftEmb n m i)⟩ : PlacedGate (n + m)))
        (ket (fun k : Fin (n + m) =>
          if hk : k.val < n then s ⟨k.val, hk⟩ else y ⟨k.val - n, by omega⟩)) =
      ∑ r : Fin n → Bool,
        (if ∀ i : Fin n, i ∉ l → r i = s i then
          (∏ i ∈ l.toFinset, if r i && s i then (-1 : ℂ) else 1) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ l.length
        else 0) •
          ket (fun k : Fin (n + m) =>
            if hk : k.val < n then r ⟨k.val, hk⟩ else y ⟨k.val - n, by omega⟩) := by
    intro l hl s
    induction l generalizing s with
    | nil =>
      simp only [List.map_nil, Circuit.eval_nil, List.not_mem_nil, not_false_eq_true,
        forall_const, List.toFinset_nil, Finset.prod_empty, List.length_nil, pow_zero, mul_one]
      have hiff : ∀ r : Fin n → Bool, (∀ i, r i = s i) ↔ r = s := fun r => funext_iff.symm
      simp [hiff]
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, Circuit.eval_cons]
      have hcond_upd : ∀ (b : Bool) (z : Fin (n + m) → Bool),
          (z = fun k => if hk : k.val < n then Function.update s a b ⟨k.val, hk⟩
            else y ⟨k.val - n, by omega⟩) ↔
          (∀ j : Fin (n + m), (¬∃ i : Fin 1, wire1 (leftEmb n m a) i = j) →
            z j = (if hk : j.val < n then s ⟨j.val, hk⟩ else y ⟨j.val - n, by omega⟩)) ∧
          z (leftEmb n m a) = b := fun b z => by
        constructor
        · rintro rfl
          refine ⟨fun j hj => ?_, ?_⟩
          · have hja : j ≠ leftEmb n m a := fun h => hj ⟨0, h.symm⟩
            by_cases hjn : j.val < n
            · have hja' : (⟨j.val, hjn⟩ : Fin n) ≠ a := fun h =>
                hja (Fin.ext (by simp [leftEmb_val, ← congrArg Fin.val h]))
              simp [hjn, Function.update_of_ne hja']
            · simp [hjn]
          · simp [a.isLt]
        · rintro ⟨hoff, hon⟩
          funext j
          by_cases hja : j = leftEmb n m a
          · subst hja
            simp only [leftEmb_val, a.isLt, ↓reduceDIte, Fin.eta, Function.update_self]
            exact hon
          · have h1 := hoff j (by rintro ⟨i, hi⟩; exact hja hi.symm)
            by_cases hjn : j.val < n
            · have hja' : (⟨j.val, hjn⟩ : Fin n) ≠ a := fun h =>
                hja (Fin.ext (by simp [leftEmb_val, ← congrArg Fin.val h]))
              simpa [hjn, Function.update_of_ne hja'] using h1
            · simpa [hjn] using h1
      have h1 :
          (PlacedGate.mk 1 Gate.hadamard (wire1 (leftEmb n m a))).eval
            (ket (fun k : Fin (n + m) =>
              if hk : k.val < n then s ⟨k.val, hk⟩ else y ⟨k.val - n, by omega⟩)) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            ket (fun k : Fin (n + m) =>
              if hk : k.val < n then Function.update s a false ⟨k.val, hk⟩
              else y ⟨k.val - n, by omega⟩) +
          ((if s a then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
            ket (fun k : Fin (n + m) =>
              if hk : k.val < n then Function.update s a true ⟨k.val, hk⟩
              else y ⟨k.val - n, by omega⟩) := by
        ext z
        rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, PiLp.add_apply,
          PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ket_apply, ket_apply]
        simp_rw [hcond_upd]
        by_cases hoff : ∀ j : Fin (n + m), (¬∃ i : Fin 1, wire1 (leftEmb n m a) i = j) →
            z j = (if hk : j.val < n then s ⟨j.val, hk⟩ else y ⟨j.val - n, by omega⟩)
        · simp only [Gate.hadamard_apply, Function.comp_apply,
            wire1_apply, leftEmb_val, a.isLt, ↓reduceDIte, Fin.eta]
          cases hza : z (leftEmb n m a) <;> cases hsa : s a <;> simp
        · simp only [hoff, ↓reduceIte, false_and, mul_zero, add_zero]
      rw [h1, map_add, map_smul, map_smul, ih hl.2 (Function.update s a false),
        ih hl.2 (Function.update s a true), Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      have hprod_upd : ∀ (b : Bool),
          (∏ i ∈ l.toFinset, if r i && Function.update s a b i then (-1 : ℂ) else 1) =
            ∏ i ∈ l.toFinset, if r i && s i then (-1 : ℂ) else 1 := fun b =>
        Finset.prod_congr rfl fun i hi => by
          have hia : i ≠ a := fun h => hl.1 (h ▸ List.mem_toFinset.mp hi)
          rw [Function.update_of_ne hia]
      have hcond_r : ∀ (b : Bool),
          (∀ i, i ∉ l → r i = Function.update s a b i) ↔
          (∀ i, i ∉ a :: l → r i = s i) ∧ r a = b := fun b => by
        constructor
        · intro h
          refine ⟨fun i hi => ?_, by simpa using h a hl.1⟩
          have hia : i ≠ a := fun he => hi (he ▸ List.mem_cons_self)
          have hil : i ∉ l := fun he => hi (List.mem_cons_of_mem _ he)
          simpa [Function.update_of_ne hia] using h i hil
        · rintro ⟨h, hra⟩ i hil
          by_cases hia : i = a
          · subst hia; simp [hra]
          · rw [Function.update_of_ne hia]
            exact h i (by simp [hia, hil])
      rw [hprod_upd false, hprod_upd true]
      by_cases hall : ∀ i, i ∉ a :: l → r i = s i
      · have hcf : (∀ i, i ∉ l → r i = Function.update s a false i) ↔ r a = false := by
          rw [hcond_r false]; exact ⟨And.right, fun h => ⟨hall, h⟩⟩
        have hct : (∀ i, i ∉ l → r i = Function.update s a true i) ↔ r a = true := by
          rw [hcond_r true]; exact ⟨And.right, fun h => ⟨hall, h⟩⟩
        rw [ite_eq_left hall, List.toFinset_cons, Finset.prod_insert (by simpa using hl.1),
          List.length_cons, pow_succ]
        simp only [hcf, hct]
        cases hra : r a <;> cases hsa : s a <;> simp <;> ring
      · have hnf : ¬∀ i, i ∉ l → r i = Function.update s a false i :=
          fun h => hall ((hcond_r false).mp h).1
        have hnt : ¬∀ i, i ∉ l → r i = Function.update s a true i :=
          fun h => hall ((hcond_r true).mp h).1
        rw [ite_eq_right hall, ite_eq_right hnf, ite_eq_right hnt]
        ring
  have h := haux (List.finRange n) (List.nodup_finRange n) x
  simpa [hadamardInputLayer, List.toFinset_finRange, List.length_finRange,
    List.mem_finRange] using h

/-- Input-output basis string `|x, b, 0^a⟩` on `n + (1 + a)` qubits. -/
@[expose] def padCleanIO (n a : ℕ) (x : Fin n → Bool) (b : Bool) : Fin (n + (1 + a)) → Bool :=
  fun k => if hk : k.val < n then x ⟨k.val, hk⟩ else if k.val = n then b else false

private def outBitVec (a : ℕ) (b : Bool) : Fin (1 + a) → Bool :=
  fun j => if j.val = 0 then b else false

/-- **Phase-free, ancilla-clean exact single-amplitude uniform count (`0` extra `T`-gates):**
if `Q : Circuit (n + (1 + a))` computes `f : (Fin n → Bool) → Bool` cleanly and without
input-dependent phases (`Q.eval |x, 0, 0^a⟩ = |x, f(x), 0^a⟩`), then sandwiching `Q` with
`hadamardInputLayer n (1 + a)` gives a single amplitude equal to `2⁻ⁿ ∑_x [f(x) = true]`.
Combined with `cliffordT_eval_eq_sum_stabilizer`, `hadamardInputLayer_isOver_cliffordPure`, and
`tGateCount_hadamardSandwich`, this expresses the exact uniform acceptance probability as a single
`2 ^ ((tGateCount Q + 1) / 2)`-term stabilizer sum. (General clean-ancilla circuits introducing
input-dependent phases `e^{i θ(x)}` require uncomputation, doubling `t`.) -/
theorem cleanEQP_uniform_avg_eq_single_amp {n a : ℕ} (Q : Circuit (n + (1 + a)))
    (f : (Fin n → Bool) → Bool)
    (hQ : ∀ x : Fin n → Bool,
      Q.eval (ket (padCleanIO n a x false)) = ket (padCleanIO n a x (f x))) :
    ((hadamardInputLayer n (1 + a) ++ Q ++ hadamardInputLayer n (1 + a)).eval
      (ket (fun _ => false))).ofLp (padCleanIO n a (fun _ => false) true) =
      ((2 : ℂ)⁻¹ ^ n) * ∑ x : Fin n → Bool, if f x then (1 : ℂ) else 0 := by
  have hinit : (fun _ : Fin (n + (1 + a)) => false) =
      fun k => if hk : k.val < n then (fun _ : Fin n => false) ⟨k.val, hk⟩
        else (fun _ : Fin (1 + a) => false) ⟨k.val - n, by omega⟩ := by
    funext k; split_ifs <;> rfl
  have hpad : ∀ (x : Fin n → Bool) (b : Bool),
      padCleanIO n a x b =
        fun k : Fin (n + (1 + a)) =>
          if hk : k.val < n then x ⟨k.val, hk⟩
          else outBitVec a b ⟨k.val - n, by omega⟩ := by
    intro x b
    funext k
    unfold padCleanIO outBitVec
    by_cases hk : k.val < n
    · simp [hk]
    · by_cases hkn : k.val = n
      · simp [hkn]
      · simp [hk, hkn, show k.val - n ≠ 0 by omega]
  rw [Circuit.eval_append, Circuit.eval_append, hinit,
    eval_hadamardInputLayer_ket (n := n) (m := 1 + a) (fun _ => false) (fun _ => false)]
  simp only [Bool.and_false, map_sum, map_smul]
  have hQ_step : ∀ r : Fin n → Bool,
      Q.eval (ket (fun k : Fin (n + (1 + a)) =>
        if hk : k.val < n then r ⟨k.val, hk⟩ else false)) =
      ket (padCleanIO n a r (f r)) := fun r => by
    have heq : (fun k : Fin (n + (1 + a)) =>
        if hk : k.val < n then r ⟨k.val, hk⟩ else false) = padCleanIO n a r false := by
      funext k; unfold padCleanIO; split_ifs <;> rfl
    rw [heq, hQ r]
  simp_rw [hQ_step, hpad, eval_hadamardInputLayer_ket]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  have hpow :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n = (2 : ℂ)⁻¹ ^ n := by
    rw [← mul_pow, invSqrtTwo_mul_invSqrtTwo]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hiff : ∀ r : Fin n → Bool,
      ((fun k : Fin (n + (1 + a)) =>
          if hk : k.val < n then false else outBitVec a true ⟨k.val - n, by omega⟩) =
        (fun k : Fin (n + (1 + a)) =>
          if hk : k.val < n then r ⟨k.val, hk⟩
          else outBitVec a (f x) ⟨k.val - n, by omega⟩)) ↔
      (r = fun _ => false) ∧ f x = true := by
    intro r
    rw [funext_iff, funext_iff]
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · have hi := h ⟨i.val, by omega⟩
        simpa [i.isLt] using hi.symm
      · have hn := h ⟨n, by omega⟩
        simpa [outBitVec] using hn.symm
    · rintro ⟨hr, hfx⟩ k
      by_cases hk : k.val < n
      · simp [hk, hr ⟨k.val, hk⟩]
      · simp [hk, hfx]
  have hinner :
      (∑ r : Fin n → Bool,
        ((∏ i : Fin n, if r i && x i then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) *
          if (fun k : Fin (n + (1 + a)) =>
              if hk : k.val < n then false else outBitVec a true ⟨k.val - n, by omega⟩) =
            (fun k : Fin (n + (1 + a)) =>
              if hk : k.val < n then r ⟨k.val, hk⟩
              else outBitVec a (f x) ⟨k.val - n, by omega⟩)
          then (1 : ℂ) else 0) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (if f x then (1 : ℂ) else 0) := by
    simp_rw [hiff]
    by_cases hfx : f x = true
    · simp [hfx]
    · simp [hfx]
  rw [hinner]
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, one_mul, ← mul_assoc, hpow]

/-! ### 7. Sharp arithmetic crossovers against `2^n` brute force -/

/-- **Phase-free, ancilla-clean crossover (`t + 2k ≤ 2n`):** whenever `t + 2 * k ≤ 2 * n`, the
single-amplitude pair stabilizer sum size `2 ^ ((t + 1) / 2)` beats `2^n` by a factor of `2^k`. -/
theorem pair_stabilizer_rank_le_two_pow {n t k : ℕ} (h : t + 2 * k ≤ 2 * n) :
    2 ^ ((t + 1) / 2) * 2 ^ k ≤ 2 ^ n := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- **General doubled-sum crossover (`2 * ((t + 1) / 2) + k ≤ n`):** whenever
`2 * ((t + 1) / 2) + k ≤ n` (sharp for both even and odd `t`), the doubled pair stabilizer sum
size `(2 ^ ((t + 1) / 2)) ^ 2` beats `2^n` by a factor of `2^k`. -/
theorem general_pair_rank_sq_le_two_pow {n t k : ℕ} (h : 2 * ((t + 1) / 2) + k ≤ n) :
    (2 ^ ((t + 1) / 2)) ^ 2 * 2 ^ k ≤ 2 ^ n := by
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Cslib.Quantum.FiniteField
