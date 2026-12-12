/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
import Mathlib.Tactic.Ring

/-!
# Exact quantum SWAP test circuit on canonical `Cslib.Quantum.Circuit`

Constructs the 3-gate SWAP-test circuit `[H_0, cSWAP, H_0]` on `1 + d + d` qubits and computes its
exact post-circuit amplitudes on `|0⟩ ⊗ |φ⟩ ⊗ |ψ⟩` [BuhrmanCleveWatrousDeWolf2001], [deWolf2019].

## Main definitions

* `Cslib.Communication.swapTestCircuit`, `Cslib.Communication.swapInitState`,
  `Cslib.Communication.swapAcceptSet`: the 3-gate SWAP-test circuit, initial state
  `|0⟩ ⊗ |φ⟩ ⊗ |ψ⟩`, and control-qubit acceptance event on `1 + d + d` qubits.

## Main results

* `Cslib.Communication.swapTestCircuit_eval_apply`: exact post-circuit amplitudes on
  `|0⟩ ⊗ |φ⟩ ⊗ |ψ⟩`.
* `Cslib.Communication.norm_sq_swapInitState`: `‖|0⟩ ⊗ |φ⟩ ⊗ |ψ⟩‖² = ‖φ‖² * ‖ψ‖²`.

## References

* [H. Buhrman, R. Cleve, J. Watrous, R. de Wolf, *Quantum Fingerprinting*]
  [BuhrmanCleveWatrousDeWolf2001]
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
-/

public section

namespace Cslib.Communication

open Cslib.Quantum Finset
open scoped BigOperators

section SwapTest

/-- Split a `(1 + d + d)`-bit string into `(control, first register, second register)`. -/
@[expose] def swapSplitEquiv (d : ℕ) :
    (Fin (1 + d + d) → Bool) ≃ Bool × (Fin d → Bool) × (Fin d → Bool) where
  toFun x :=
    (x ⟨0, by omega⟩,
      fun i => x ⟨1 + i.val, by omega⟩,
      fun i => x ⟨1 + d + i.val, by omega⟩)
  invFun := fun (c, u, v) j =>
    if h0 : j.val = 0 then c
    else if h1 : j.val < 1 + d then u ⟨j.val - 1, by omega⟩
    else v ⟨j.val - (1 + d), by omega⟩
  left_inv x := by
    funext j
    have hj := j.isLt
    by_cases h0 : j.val = 0
    · dsimp only
      rw [dite_eq_left h0]
      exact congrArg x (Fin.ext (by dsimp only; omega))
    · by_cases h1 : j.val < 1 + d
      · dsimp only
        rw [dite_eq_right h0, dite_eq_left h1]
        exact congrArg x (Fin.ext (by dsimp only; omega))
      · dsimp only
        rw [dite_eq_right h0, dite_eq_right h1]
        exact congrArg x (Fin.ext (by dsimp only; omega))
  right_inv p := by
    rcases p with ⟨c, u, v⟩
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · funext i
      have hi := i.isLt
      have h0 : ¬(1 + i.val = 0) := by omega
      have h1 : 1 + i.val < 1 + d := by omega
      dsimp only
      rw [dite_eq_right h0, dite_eq_left h1]
      exact congrArg u (Fin.ext (by dsimp only; omega))
    · funext i
      have hi := i.isLt
      have h0 : ¬(1 + d + i.val = 0) := by omega
      have h1 : ¬(1 + d + i.val < 1 + d) := by omega
      dsimp only
      rw [dite_eq_right h0, dite_eq_right h1]
      exact congrArg v (Fin.ext (by dsimp only; omega))

/-- Controlled-SWAP involution on `Fin (1 + d + d) → Bool`: swaps the two `d`-qubit registers iff
the control qubit `0` is `true`. -/
private def cswapFun (d : ℕ) (x : Fin (1 + d + d) → Bool) : Fin (1 + d + d) → Bool :=
  let (c, u, v) := swapSplitEquiv d x
  (swapSplitEquiv d).symm (c, if c then v else u, if c then u else v)

private theorem cswapFun_involutive (d : ℕ) : Function.Involutive (cswapFun d) := by
  intro x
  unfold cswapFun
  rcases h : swapSplitEquiv d x with ⟨c, u, v⟩
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.apply_symm_apply]
    rw [← h, Equiv.symm_apply_apply]
  · simp only [↓reduceIte, Equiv.apply_symm_apply]
    rw [← h, Equiv.symm_apply_apply]

/-- The controlled-SWAP gate on `1 + d + d` qubits as a canonical `Cslib.Quantum.Gate`. -/
private noncomputable def cswapGate (d : ℕ) : Gate (1 + d + d) :=
  Gate.ofInvolutive (cswapFun d) (cswapFun_involutive d)

/-- The Hadamard gate placed on the control qubit `0` of a `(1 + d + d)`-qubit register. -/
private noncomputable def hadamardOnZero (d : ℕ) : PlacedGate (1 + d + d) :=
  ⟨1, Gate.hadamard, ⟨fun _ => ⟨0, by omega⟩, fun a b _ => Subsingleton.elim a b⟩⟩

/-- The 3-gate **SWAP-test circuit** `[H_0, cSWAP, H_0]` on `1 + d + d` qubits
[BuhrmanCleveWatrousDeWolf2001], [deWolf2019]. -/
noncomputable def swapTestCircuit (d : ℕ) : Circuit (1 + d + d) :=
  [hadamardOnZero d,
    ⟨1 + d + d, cswapGate d, Function.Embedding.refl _⟩,
    hadamardOnZero d]

/-- Initial SWAP-test register state `|0⟩ ⊗ |φ⟩ ⊗ |ψ⟩` on `1 + d + d` qubits. -/
noncomputable def swapInitState {d : ℕ} (φ ψ : Qubits d) : Qubits (1 + d + d) :=
  WithLp.toLp 2 fun x =>
    let (c, u, v) := swapSplitEquiv d x
    if c = false then φ.ofLp u * ψ.ofLp v else 0

/-- Acceptance event of the SWAP test: control qubit `0` measures `false` (`|0⟩`). -/
@[expose] def swapAcceptSet (d : ℕ) : Finset (Fin (1 + d + d) → Bool) :=
  Finset.univ.filter fun x => x ⟨0, by omega⟩ = false

private theorem hadamardOnZero_eval_apply (d : ℕ) (ψ : Qubits (1 + d + d))
    (y : Fin (1 + d + d) → Bool) :
    ((hadamardOnZero d).eval ψ).ofLp y =
      ((Real.sqrt 2)⁻¹ : ℝ) *
        (ψ.ofLp ((swapSplitEquiv d).symm (false, (swapSplitEquiv d y).2)) +
          (if y ⟨0, by omega⟩ then (-1 : ℂ) else 1) *
            ψ.ofLp ((swapSplitEquiv d).symm (true, (swapSplitEquiv d y).2))) := by
  let x₀ := (swapSplitEquiv d).symm (false, (swapSplitEquiv d y).2)
  let x₁ := (swapSplitEquiv d).symm (true, (swapSplitEquiv d y).2)
  have hx01 : x₀ ≠ x₁ := fun h => by
    have h1 := congrArg (fun z => (swapSplitEquiv d z).1) h
    simp [x₀, x₁] at h1
  have hagree : ∀ z : Fin (1 + d + d) → Bool,
      (∀ j : Fin (1 + d + d), (¬∃ i : Fin 1, (⟨0, by omega⟩ : Fin (1 + d + d)) = j) →
        y j = z j) ↔ z = x₀ ∨ z = x₁ := by
    intro z
    constructor
    · intro hz
      have hsnd : (swapSplitEquiv d z).2 = (swapSplitEquiv d y).2 := by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · exact (hz ⟨1 + i.val, by omega⟩ (by rintro ⟨_, h⟩; simp [Fin.ext_iff] at h; omega)).symm
        · exact (hz ⟨1 + d + i.val, by omega⟩
            (by rintro ⟨_, h⟩; simp [Fin.ext_iff] at h; omega)).symm
      cases hcz : (swapSplitEquiv d z).1
      · left
        apply (swapSplitEquiv d).injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext hcz hsnd
      · right
        apply (swapSplitEquiv d).injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext hcz hsnd
    · have htail (b : Bool) (j : Fin (1 + d + d))
          (hj : ¬∃ i : Fin 1, (⟨0, by omega⟩ : Fin (1 + d + d)) = j) :
          y j = (swapSplitEquiv d).symm (b, (swapSplitEquiv d y).2) j := by
        have hjlt := j.isLt
        have hj0 : j.val ≠ 0 := fun h => hj ⟨0, Fin.ext h.symm⟩
        by_cases hj1 : j.val < 1 + d
        · dsimp only [swapSplitEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          rw [dite_eq_right hj0, dite_eq_left hj1]
          exact congrArg y (Fin.ext (by dsimp only; omega))
        · dsimp only [swapSplitEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          rw [dite_eq_right hj0, dite_eq_right hj1]
          exact congrArg y (Fin.ext (by dsimp only; omega))
      rintro (rfl | rfl) j hj
      · exact htail false j hj
      · exact htail true j hj
  have hmat (z : Fin (1 + d + d) → Bool) :
      ((hadamardOnZero d).matrix : Matrix _ _ ℂ) y z =
        if z = x₀ ∨ z = x₁ then
          (if y ⟨0, by omega⟩ && z ⟨0, by omega⟩ then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ)
        else 0 := by
    rw [PlacedGate.matrix_apply]
    have hcond : (∀ j : Fin (1 + d + d),
        (¬∃ i, (hadamardOnZero d).wires i = j) → y j = z j) ↔ z = x₀ ∨ z = x₁ :=
      hagree z
    rw [if_congr hcond rfl rfl]
    rfl
  rw [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  have hsum : (∑ z : Fin (1 + d + d) → Bool,
      ((hadamardOnZero d).matrix : Matrix _ _ ℂ) y z * ψ.ofLp z) =
      ((hadamardOnZero d).matrix : Matrix _ _ ℂ) y x₀ * ψ.ofLp x₀ +
      ((hadamardOnZero d).matrix : Matrix _ _ ℂ) y x₁ * ψ.ofLp x₁ := by
    rw [← Finset.sum_subset (Finset.subset_univ ({x₀, x₁} : Finset _))]
    · rw [Finset.sum_pair hx01]
    · intro z _ hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rw [hmat z, ite_eq_right (by tauto), zero_mul]
  rw [hsum, hmat x₀, hmat x₁, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
  have hx0_0 : x₀ ⟨0, by omega⟩ = false := by simp [x₀, swapSplitEquiv]
  have hx1_0 : x₁ ⟨0, by omega⟩ = true := by simp [x₁, swapSplitEquiv]
  rw [hx0_0, hx1_0]
  cases hy0 : y ⟨0, by omega⟩ <;> simp <;> ring

private theorem cswapPlaced_eval_apply (d : ℕ) (ψ : Qubits (1 + d + d))
    (y : Fin (1 + d + d) → Bool) :
    ((PlacedGate.mk (1 + d + d) (cswapGate d) (Function.Embedding.refl _)).eval ψ).ofLp y =
      ψ.ofLp (cswapFun d y) := by
  refine PlacedGate.eval_apply_of_involutive _ (cswapFun_involutive d) (fun x => ?_) ψ y
  rw [cswapGate, Gate.ofInvolutive, PlacedGate.eval_ofPerm_ket]
  congr 1
  ext j
  have hcomp : x ∘ (Function.Embedding.refl (Fin (1 + d + d))) = x := rfl
  have h1 := splitEquiv_symm_apply_wire (Function.Embedding.refl (Fin (1 + d + d)))
    ((cswapFun_involutive d).toPerm (cswapFun d) x) (splitEquiv (Function.Embedding.refl _) x).2 j
  simpa only [Function.Embedding.refl_apply, hcomp, Function.Involutive.coe_toPerm] using h1

/-- Exact post-circuit amplitudes of `swapTestCircuit d` on `|0⟩ ⊗ |φ⟩ ⊗ |ψ⟩`:
the `|0⟩` branch carries `(|φ⟩|ψ⟩ + |ψ⟩|φ⟩) / 2` and the `|1⟩` branch carries
`(|φ⟩|ψ⟩ - |ψ⟩|φ⟩) / 2`. -/
theorem swapTestCircuit_eval_apply {d : ℕ} (φ ψ : Qubits d) (y : Fin (1 + d + d) → Bool) :
    ((swapTestCircuit d).eval (swapInitState φ ψ)).ofLp y =
      let (c, u, v) := swapSplitEquiv d y
      if c = false then (φ.ofLp u * ψ.ofLp v + φ.ofLp v * ψ.ofLp u) / 2
      else (φ.ofLp u * ψ.ofLp v - φ.ofLp v * ψ.ofLp u) / 2 := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsymm0 (b : Bool) (p : (Fin d → Bool) × (Fin d → Bool)) :
      (swapSplitEquiv d).symm (b, p) ⟨0, by omega⟩ = b := by
    simp [swapSplitEquiv]
  simp only [swapTestCircuit, Circuit.eval_cons, Circuit.eval_nil]
  rw [hadamardOnZero_eval_apply, cswapPlaced_eval_apply, cswapPlaced_eval_apply,
    hadamardOnZero_eval_apply, hadamardOnZero_eval_apply]
  simp only [cswapFun, swapInitState, Equiv.apply_symm_apply, hsymm0, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, WithLp.ofLp_toLp, add_zero, mul_zero]
  have hy0 : y ⟨0, by omega⟩ = (swapSplitEquiv d y).1 := rfl
  rw [hy0]
  cases hc : (swapSplitEquiv d y).1
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    have hmul : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (φ.ofLp (swapSplitEquiv d y).2.1 *
          ψ.ofLp (swapSplitEquiv d y).2.2) +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (φ.ofLp (swapSplitEquiv d y).2.2 *
            ψ.ofLp (swapSplitEquiv d y).2.1)) =
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (φ.ofLp (swapSplitEquiv d y).2.1 * ψ.ofLp (swapSplitEquiv d y).2.2 +
            φ.ofLp (swapSplitEquiv d y).2.2 * ψ.ofLp (swapSplitEquiv d y).2.1) := by ring
    rw [hmul, h2]
    ring
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have hmul : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (φ.ofLp (swapSplitEquiv d y).2.1 *
          ψ.ofLp (swapSplitEquiv d y).2.2) +
          -1 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (φ.ofLp (swapSplitEquiv d y).2.2 *
            ψ.ofLp (swapSplitEquiv d y).2.1))) =
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (φ.ofLp (swapSplitEquiv d y).2.1 * ψ.ofLp (swapSplitEquiv d y).2.2 -
            φ.ofLp (swapSplitEquiv d y).2.2 * ψ.ofLp (swapSplitEquiv d y).2.1) := by ring
    rw [hmul, h2]
    ring

/-- The initial SWAP-test state `|0⟩ ⊗ |φ⟩ ⊗ |ψ⟩` has squared norm `‖φ‖² * ‖ψ‖²`. -/
theorem norm_sq_swapInitState {d : ℕ} (φ ψ : Qubits d) :
    ‖swapInitState φ ψ‖ ^ 2 = ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [← (swapSplitEquiv d).symm.sum_comp]
  simp only [swapInitState, WithLp.ofLp_toLp, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Bool.true_eq_false, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type]
  simp only [norm_mul, mul_pow, ← mul_sum, ← sum_mul]

end SwapTest

end Cslib.Communication
