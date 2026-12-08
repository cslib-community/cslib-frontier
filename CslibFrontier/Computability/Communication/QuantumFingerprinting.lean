/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential quantum-vs.-classical SMP separation via quantum fingerprinting

Formalizes the unconditional exponential separation between quantum and classical private-coin
simultaneous-message-passing (SMP) communication complexity for the `n`-bit equality function
`Cslib.Communication.equality` (`O(log n)` qubits vs. `Ω(√n)` classical bits)
[BuhrmanCleveWatrousDeWolf2001], [BabaiKimmel1997], [deWolf2019], [Watrous2018],
[KushilevitzNisan1997]:

1. **Exact quantum SWAP test (`swapTestCircuit`, `swapTest_acceptProb_eq`,
   `swapTest_rejectProb_eq`):** On canonical `Cslib.Quantum.Circuit (1 + d + d)`, the 3-gate
   circuit `[H_0, cSWAP, H_0]` applied to `|0⟩ ⊗ |φ⟩ ⊗ |ψ⟩` yields control-qubit outcome `0` with
   exact probability `(1 + ‖⟨φ, ψ⟩‖²) / 2` for arbitrary unit states `φ, ψ : Qubits d`
   [BuhrmanCleveWatrousDeWolf2001], [deWolf2019].
2. **Reed–Solomon basis-index quantum fingerprinting (`rsFingerprint`,
   `rsFingerprint_swapTest_completeness`, `rsFingerprint_swapTest_soundness`,
   `exists_prime_quantumFingerprint_equality`):** Following [BuhrmanCleveWatrousDeWolf2001] and
   [deWolf2019], encoding `x : BitString n` as the `2 * ⌈log₂ p⌉`-qubit basis-index state
   `|h_x⟩ = p^(-1/2) ∑_{a ∈ ZMod p} |a⟩ |p_x(a)⟩` over a prime `p ≥ 2n` (which exists in `[2n, 4n]`
   by Bertrand's postulate) yields nonnegative pairwise inner products
   `⟨h_x, h_y⟩ ≤ (n - 1) / p < 1 / 2` for `x ≠ y` (via
   `Cslib.Code.card_filter_eval_eq_eval_le`), avoiding phase-cancellation traps. Three independent
   SWAP tests use `6 * ⌈log₂ p⌉ ≤ 6 * ⌈log₂ n⌉ + 12` qubits per party with completeness `1` and
   soundness `< (5 / 8) ^ 3 = 125 / 512 < 1 / 4`.
3. **Classical private-coin SMP lower bound (`PrivateCoinSMP`,
   `PrivateCoinSMP.card_image_le_two_pow_mul`, `PrivateCoinSMP.sqrt_lower_bound_equality`,
   `PrivateCoinSMP.sqrt_div_sub_one_le_of_computes_equality`):** Following [BabaiKimmel1997] and
   [KushilevitzNisan1997], applying Hoeffding's inequality [Hoeffding1963]
   (`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`) and a union bound over Bob's message
   alphabet `BitString c` (of size `2 ^ c`, not `2 ^ n`) derandomizes any `c`-bit `ε`-error
   private-coin SMP protocol into a `t * c`-bit one-way message determining all distinct rows of
   `f`, giving `(1 - 2ε)² n ≤ 2 ln 2 · (c + 1)²` and hence
   `c ≥ (1 - 2ε) √(n / (2 ln 2)) - 1` for `equality`.

Scope note: this module proves the exact quantum SWAP-test probability on canonical
`Cslib.Quantum.Circuit`, the `O(log n)`-qubit Reed–Solomon quantum fingerprinting protocol for
`equality`, and the `Ω(√n)` Babai–Kimmel classical private-coin SMP lower bound. It does not
formalize interactive quantum-vs.-classical promise separations (Raz 1999) or classical
birthday-paradox upper bounds.

## Main definitions

* `Cslib.Communication.swapTestCircuit`, `Cslib.Communication.swapInitState`,
  `Cslib.Communication.swapAcceptSet`: the 3-gate SWAP-test circuit on `1 + d + d` qubits.
* `Cslib.Communication.rsEval`, `Cslib.Communication.rsFingerprint`: Reed–Solomon polynomial
  evaluation and basis-index quantum fingerprint state on `2 * Nat.clog 2 p` qubits.
* `Cslib.Communication.PrivateCoinSMP`, `Cslib.Communication.PrivateCoinSMP.acceptProb`,
  `Cslib.Communication.PrivateCoinSMP.Computes`: classical private-coin SMP protocols.

## Main results

* `Cslib.Communication.swapTest_acceptProb_eq`, `Cslib.Communication.swapTest_rejectProb_eq`:
  exact SWAP-test probabilities `(1 ± ‖⟨φ, ψ⟩‖²) / 2`.
* `Cslib.Communication.norm_rsFingerprint`, `Cslib.Communication.inner_rsFingerprint_eq`,
  `Cslib.Communication.norm_inner_rsFingerprint_le_of_ne`: exact Reed–Solomon fingerprint norm and
  overlap bound `≤ (n - 1) / p`.
* `Cslib.Communication.rsFingerprint_swapTest_completeness`,
  `Cslib.Communication.rsFingerprint_swapTest_soundness`,
  `Cslib.Communication.exists_prime_quantumFingerprint_equality`: `O(log n)`-qubit quantum SMP
  protocol for `equality` with one-sided error `< 125 / 512 < 1 / 4`.
* `Cslib.Communication.PrivateCoinSMP.card_image_le_two_pow_mul`,
  `Cslib.Communication.PrivateCoinSMP.sqrt_lower_bound_equality`,
  `Cslib.Communication.PrivateCoinSMP.sqrt_div_sub_one_le_of_computes_equality`:
  Babai–Kimmel `Ω(√n)` classical private-coin SMP lower bound for `equality`.

## References

* [L. Babai, P. G. Kimmel, *Randomized Simultaneous Messages: Solution of a Problem of Yao in
  Communication Complexity*][BabaiKimmel1997]
* [H. Buhrman, R. Cleve, J. Watrous, R. de Wolf, *Quantum Fingerprinting*]
  [BuhrmanCleveWatrousDeWolf2001]
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
* [E. Kushilevitz, N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
* [J. Watrous, *The Theory of Quantum Information*][Watrous2018]
-/

public section

namespace Cslib.Communication

open Cslib.BitString Cslib.Quantum Finset
open scoped BigOperators

/-! ### 1. Exact quantum SWAP test on canonical `Cslib.Quantum` -/

section SwapTest

/-- Split a `(1 + d + d)`-bit string into `(control, first register, second register)`. -/
private def swapSplitEquiv (d : ℕ) :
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
private theorem swapTestCircuit_eval_apply {d : ℕ} (φ ψ : Qubits d) (y : Fin (1 + d + d) → Bool) :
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
  rw [hadamardOnZero_eval_apply]
  rw [cswapPlaced_eval_apply, cswapPlaced_eval_apply]
  rw [hadamardOnZero_eval_apply, hadamardOnZero_eval_apply]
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

/-- **Exact SWAP-test acceptance probability** [deWolf2019]: measuring control qubit `0` as `false`
after `swapTestCircuit d` on unit states `φ, ψ : Qubits d` succeeds with exact probability
`(1 + ‖⟨φ, ψ⟩‖²) / 2`. -/
theorem swapTest_acceptProb_eq {d : ℕ} {φ ψ : Qubits d} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    measureProb ((swapTestCircuit d).eval (swapInitState φ ψ)) (swapAcceptSet d) =
      (1 + ‖@inner ℂ _ _ φ ψ‖ ^ 2) / 2 := by
  rw [measureProb]
  have hsum_eq :
      (∑ x ∈ swapAcceptSet d, ‖((swapTestCircuit d).eval (swapInitState φ ψ)).ofLp x‖ ^ 2) =
      ∑ u : Fin d → Bool, ∑ v : Fin d → Bool,
        ‖(φ.ofLp u * ψ.ofLp v + φ.ofLp v * ψ.ofLp u) / 2‖ ^ 2 := by
    rw [swapAcceptSet, Finset.sum_filter]
    rw [← (swapSplitEquiv d).symm.sum_comp]
    have hfilt : ∀ p : Bool × (Fin d → Bool) × (Fin d → Bool),
        ((swapSplitEquiv d).symm p ⟨0, by omega⟩ = false) ↔ p.1 = false := by
      intro p; simp [swapSplitEquiv]
    simp_rw [hfilt]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.true_eq_false, ↓reduceIte, sum_const_zero, zero_add, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [swapTestCircuit_eval_apply]
    simp
  rw [hsum_eq]
  have hterm (u v : Fin d → Bool) :
      ‖(φ.ofLp u * ψ.ofLp v + φ.ofLp v * ψ.ofLp u) / 2‖ ^ 2 =
        (‖φ.ofLp u‖ ^ 2 * ‖ψ.ofLp v‖ ^ 2 + ‖φ.ofLp v‖ ^ 2 * ‖ψ.ofLp u‖ ^ 2 +
          2 * ((φ.ofLp u * star (ψ.ofLp u)) * (ψ.ofLp v * star (φ.ofLp v))).re) / 4 := by
    have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.normSq z := fun z => (Complex.normSq_eq_norm_sq z).symm
    rw [norm_div, Complex.norm_ofNat, div_pow, hsq, Complex.normSq_add]
    have h1 : Complex.normSq (φ.ofLp u * ψ.ofLp v) = ‖φ.ofLp u‖ ^ 2 * ‖ψ.ofLp v‖ ^ 2 := by
      rw [map_mul, hsq, hsq]
    have h2 : Complex.normSq (φ.ofLp v * ψ.ofLp u) = ‖φ.ofLp v‖ ^ 2 * ‖ψ.ofLp u‖ ^ 2 := by
      rw [map_mul, hsq, hsq]
    have h3 : (φ.ofLp u * ψ.ofLp v * starRingEnd ℂ (φ.ofLp v * ψ.ofLp u)).re =
        ((φ.ofLp u * star (ψ.ofLp u)) * (ψ.ofLp v * star (φ.ofLp v))).re := by
      congr 1; simp only [map_mul, RCLike.star_def]; ring
    rw [h1, h2, h3]
    norm_num
  simp_rw [hterm, ← sum_div, sum_add_distrib, ← mul_sum]
  have hφ2 : ∑ u : Fin d → Bool, ‖φ.ofLp u‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hφ, one_pow]
  have hψ2 : ∑ v : Fin d → Bool, ‖ψ.ofLp v‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have hS2 : (∑ u : Fin d → Bool, ∑ v : Fin d → Bool, ‖φ.ofLp v‖ ^ 2 * ‖ψ.ofLp u‖ ^ 2) = 1 := by
    simp_rw [← sum_mul, hφ2, one_mul, hψ2]
  have hinner :
      (∑ u : Fin d → Bool, ∑ v : Fin d → Bool,
        ((φ.ofLp u * star (ψ.ofLp u)) * (ψ.ofLp v * star (φ.ofLp v))).re) =
        ‖@inner ℂ _ _ φ ψ‖ ^ 2 := by
    simp_rw [← Complex.re_sum, ← mul_sum, ← sum_mul]
    have hA : (∑ v : Fin d → Bool, ψ.ofLp v * star (φ.ofLp v)) = @inner ℂ _ _ φ ψ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine sum_congr rfl fun v _ => ?_
      simp
    have hB : (∑ u : Fin d → Bool, φ.ofLp u * star (ψ.ofLp u)) =
        starRingEnd ℂ (@inner ℂ _ _ φ ψ) := by
      rw [← hA, map_sum]
      refine sum_congr rfl fun u _ => ?_
      simp [RCLike.star_def, mul_comm]
    rw [hA, hB, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hψ2, hS2, hinner]
  simp_rw [mul_one, hφ2]
  ring

/-- **Exact SWAP-test rejection probability**: measuring control qubit `0` as `true` (`|1⟩`)
occurs with probability `(1 - ‖⟨φ, ψ⟩‖²) / 2`. -/
theorem swapTest_rejectProb_eq {d : ℕ} {φ ψ : Qubits d} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    measureProb ((swapTestCircuit d).eval (swapInitState φ ψ)) (swapAcceptSet d)ᶜ =
      (1 - ‖@inner ℂ _ _ φ ψ‖ ^ 2) / 2 := by
  have hcompl := measureProb_compl ((swapTestCircuit d).eval (swapInitState φ ψ)) (swapAcceptSet d)
  rw [Circuit.norm_eval, norm_sq_swapInitState, hφ, hψ, one_pow, mul_one,
    swapTest_acceptProb_eq hφ hψ] at hcompl
  linarith

end SwapTest

/-! ### 2. Reed–Solomon basis-index quantum fingerprinting (`BCWdW 2001`) -/

section QuantumFingerprinting

/-- Reed–Solomon polynomial evaluation `p_x(a) = ∑_{j < n} x_j · a^j` over `ZMod p`. -/
@[expose] def rsEval {n p : ℕ} (x : BitString n) (a : ZMod p) : ZMod p :=
  ∑ j : Fin n, if x j then a ^ (j : ℕ) else 0

/-- Concatenate two `k`-bit strings into a `(2 * k)`-bit string. -/
private def pairBits {k : ℕ} (u v : BitString k) : BitString (2 * k) :=
  fun i => if h : i.val < k then u ⟨i.val, h⟩ else v ⟨i.val - k, by omega⟩

private theorem pairBits_injective {k : ℕ} :
    Function.Injective (fun p : BitString k × BitString k => pairBits p.1 p.2) := by
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have hi := congrFun h ⟨i.val, by omega⟩
    simp only [pairBits, i.isLt, ↓reduceDIte] at hi
    exact hi
  · have hi := congrFun h ⟨k + i.val, by omega⟩
    have hlt : ¬(k + i.val < k) := by omega
    simp only [pairBits, hlt, ↓reduceDIte] at hi
    simpa only [Nat.add_sub_cancel_left] using hi

/-- Encode an element of `ZMod p` as a `(Nat.clog 2 p)`-bit string via `BitString.indexBits`. -/
private def encodeZMod (p : ℕ) [NeZero p] (a : ZMod p) : BitString (Nat.clog 2 p) :=
  BitString.indexBits ⟨a.val, a.val_lt⟩

private theorem encodeZMod_injective (p : ℕ) [NeZero p] : Function.Injective (encodeZMod p) := by
  intro a b h
  have hfin := BitString.indexBits_injective h
  exact ZMod.val_injective p (congrArg Fin.val hfin)

/-- The **Reed–Solomon basis-index quantum fingerprint** of `x : BitString n` over `ZMod p`
(`2 * Nat.clog 2 p` qubits) [BuhrmanCleveWatrousDeWolf2001], [deWolf2019]:
`|h_x⟩ = p^(-1/2) ∑_{a ∈ ZMod p} |a⟩ |p_x(a)⟩`. -/
noncomputable def rsFingerprint {n p : ℕ} [NeZero p] (x : BitString n) :
    Qubits (2 * Nat.clog 2 p) :=
  (((Real.sqrt p)⁻¹ : ℝ) : ℂ) •
    ∑ a : ZMod p, ket (pairBits (encodeZMod p a) (encodeZMod p (rsEval x a)))

/-- **Exact inner product of Reed–Solomon fingerprints**:
`⟨h_x, h_y⟩ = #{a ∈ ZMod p | p_x(a) = p_y(a)} / p` (always real and nonnegative). -/
theorem inner_rsFingerprint_eq {n p : ℕ} [NeZero p] (x y : BitString n) :
    @inner ℂ _ _ (rsFingerprint (p := p) x) (rsFingerprint (p := p) y) =
      ((#{a : ZMod p | rsEval x a = rsEval y a} : ℕ) : ℂ) / (p : ℂ) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (NeZero.pos p)
  have hsqrt : (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * (((Real.sqrt p)⁻¹ : ℝ) : ℂ) = (p : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hp0.le, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  rw [rsFingerprint, rsFingerprint, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, hsqrt]
  rw [sum_inner]
  have hket (a : ZMod p) :
      @inner ℂ _ _ (ket (pairBits (encodeZMod p a) (encodeZMod p (rsEval x a))))
        (∑ b : ZMod p, ket (pairBits (encodeZMod p b) (encodeZMod p (rsEval y b)))) =
        if rsEval x a = rsEval y a then 1 else 0 := by
    rw [inner_sum]
    have hterm (b : ZMod p) :
        @inner ℂ _ _ (ket (pairBits (encodeZMod p a) (encodeZMod p (rsEval x a))))
          (ket (pairBits (encodeZMod p b) (encodeZMod p (rsEval y b)))) =
          if b = a ∧ rsEval x a = rsEval y a then 1 else 0 := by
      rw [ket, EuclideanSpace.inner_single_left, ket_apply]
      simp only [map_one, one_mul]
      have hiff : pairBits (encodeZMod p a) (encodeZMod p (rsEval x a)) =
          pairBits (encodeZMod p b) (encodeZMod p (rsEval y b)) ↔
          b = a ∧ rsEval x a = rsEval y a := by
        constructor
        · intro h
          have hp := pairBits_injective
            (a₁ := (encodeZMod p a, encodeZMod p (rsEval x a)))
            (a₂ := (encodeZMod p b, encodeZMod p (rsEval y b))) h
          have hab := encodeZMod_injective p (congrArg Prod.fst hp)
          have hev := encodeZMod_injective p (congrArg Prod.snd hp)
          exact ⟨hab.symm, by rw [← hab] at hev; exact hev⟩
        · rintro ⟨rfl, h⟩
          rw [h]
      exact if_congr hiff rfl rfl
    simp_rw [hterm]
    by_cases h : rsEval x a = rsEval y a
    · simp [h]
    · simp [h]
  simp_rw [hket]
  rw [Finset.sum_boole, div_eq_inv_mul]

/-- Every Reed–Solomon quantum fingerprint `rsFingerprint x` is a unit vector (`‖|h_x⟩‖ = 1`). -/
theorem norm_rsFingerprint {n p : ℕ} [NeZero p] (x : BitString n) :
    ‖rsFingerprint (p := p) x‖ = 1 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have hinner := inner_rsFingerprint_eq (p := p) x x
  rw [inner_self_eq_norm_sq_to_K] at hinner
  have hcard : #{a : ZMod p | rsEval x a = rsEval x a} = p := by
    simp [ZMod.card]
  rw [hcard, div_self hp0] at hinner
  have hsqR : ‖rsFingerprint (p := p) x‖ ^ 2 = 1 := by
    have hre : ((‖rsFingerprint (p := p) x‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
      rw [Complex.ofReal_pow]
      exact hinner
    exact_mod_cast hre
  nlinarith [norm_nonneg (rsFingerprint (p := p) x)]

private theorem card_filter_rsEval_eq_le {n p : ℕ} [Fact p.Prime] {x y : BitString n}
    (hne : x ≠ y) :
    #{a : ZMod p | rsEval x a = rsEval y a} ≤ n - 1 := by
  let px : Polynomial (ZMod p) := ∑ j : Fin n, if x j then Polynomial.X ^ (j : ℕ) else 0
  let py : Polynomial (ZMod p) := ∑ j : Fin n, if y j then Polynomial.X ^ (j : ℕ) else 0
  have heval (z : BitString n) (a : ZMod p) :
      (∑ j : Fin n, if z j then Polynomial.X ^ (j : ℕ) else (0 : Polynomial (ZMod p))).eval a =
        rsEval z a := by
    change Polynomial.evalRingHom a
        (∑ j : Fin n, if z j then Polynomial.X ^ (j : ℕ) else 0) = rsEval z a
    rw [map_sum, rsEval]
    refine sum_congr rfl fun j _ => ?_
    cases z j <;> simp
  have hcoeff (z : BitString n) (k : ℕ) :
      (∑ j : Fin n, if z j then Polynomial.X ^ (j : ℕ) else (0 : Polynomial (ZMod p))).coeff k =
        if hk : k < n then (if z ⟨k, hk⟩ then 1 else 0) else 0 := by
    change Polynomial.lcoeff (ZMod p) k
        (∑ j : Fin n, if z j then Polynomial.X ^ (j : ℕ) else 0) = _
    rw [map_sum]
    by_cases hk : k < n
    · rw [dite_eq_left hk]
      have hterm (j : Fin n) :
          Polynomial.lcoeff (ZMod p) k
              (if z j then Polynomial.X ^ (j : ℕ) else (0 : Polynomial (ZMod p))) =
            if j = ⟨k, hk⟩ then (if z ⟨k, hk⟩ then 1 else 0) else 0 := by
        by_cases hj : j = ⟨k, hk⟩
        · subst hj; cases z ⟨k, hk⟩ <;> simp
        · have hne' : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
          cases z j <;> simp [hj, Polynomial.coeff_X_pow, Ne.symm hne']
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [dite_eq_right hk]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne' : (j : ℕ) ≠ k := fun h => hk (h ▸ j.isLt)
      cases z j <;> simp [Polynomial.coeff_X_pow, Ne.symm hne']
  have hne_poly : px ≠ py := by
    intro hEq
    apply hne
    funext j
    have hc := congrArg (fun f : Polynomial (ZMod p) => f.coeff j.val) hEq
    rw [hcoeff x j.val, hcoeff y j.val, dite_eq_left j.isLt, dite_eq_left j.isLt] at hc
    cases hx : x j <;> cases hy : y j <;> simp [hx, hy] at hc ⊢
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hne (funext fun j => Fin.elim0 j)
  have hdeg (z : BitString n) :
      (∑ j : Fin n, if z j then Polynomial.X ^ (j : ℕ) else
        (0 : Polynomial (ZMod p))).natDegree ≤ n - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hkn : ¬(k < n) := by omega
    rw [hcoeff z k, dite_eq_right hkn]
  have hfilt : #{a : ZMod p | rsEval x a = rsEval y a} =
      #{a : ZMod p | px.eval (id a) = py.eval (id a)} := by
    congr 1; ext a; simp [px, py, heval]
  rw [hfilt]
  exact Cslib.Code.card_filter_eval_eq_eval_le Function.injective_id (hdeg x) (hdeg y) hne_poly

/-- **Reed–Solomon fingerprint overlap bound**: distinct `n`-bit strings `x ≠ y` have
`‖⟨h_x, h_y⟩‖ ≤ (n - 1) / p`. -/
theorem norm_inner_rsFingerprint_le_of_ne {n p : ℕ} [Fact p.Prime] {x y : BitString n}
    (hne : x ≠ y) :
    ‖@inner ℂ _ _ (rsFingerprint (p := p) x) (rsFingerprint (p := p) y)‖ ≤
      ((n - 1 : ℕ) : ℝ) / (p : ℝ) := by
  rw [inner_rsFingerprint_eq, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (card_filter_rsEval_eq_le hne))
    (Nat.cast_nonneg p)

/-- **Completeness of Reed–Solomon quantum fingerprinting**: on equal inputs `x = y`, the SWAP
test accepts with probability `1`. -/
theorem rsFingerprint_swapTest_completeness {n p : ℕ} [NeZero p] (x : BitString n) :
    measureProb
      ((swapTestCircuit (2 * Nat.clog 2 p)).eval
        (swapInitState (rsFingerprint (p := p) x) (rsFingerprint (p := p) x)))
      (swapAcceptSet (2 * Nat.clog 2 p)) = 1 := by
  have hnorm := norm_rsFingerprint (p := p) x
  rw [swapTest_acceptProb_eq hnorm hnorm, inner_self_eq_norm_sq_to_K, hnorm]
  norm_num

/-- **Soundness of Reed–Solomon quantum fingerprinting (`3` independent copies)**: for any prime
`p ≥ 2n` and distinct `x ≠ y`, a single SWAP test accepts with probability `< 5 / 8`, and `3`
independent SWAP tests accept with probability `< 125 / 512 < 1 / 4`. -/
theorem rsFingerprint_swapTest_soundness {n p : ℕ} [Fact p.Prime] (hp : 2 * n ≤ p)
    {x y : BitString n} (hne : x ≠ y) :
    (measureProb
      ((swapTestCircuit (2 * Nat.clog 2 p)).eval
        (swapInitState (rsFingerprint (p := p) x) (rsFingerprint (p := p) y)))
      (swapAcceptSet (2 * Nat.clog 2 p))) ^ 3 < 125 / 512 := by
  have hnormx := norm_rsFingerprint (p := p) x
  have hnormy := norm_rsFingerprint (p := p) y
  rw [swapTest_acceptProb_eq hnormx hnormy]
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hn1 : ((n - 1 : ℕ) : ℝ) / (p : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)]
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      exact hne (funext fun j => Fin.elim0 j)
    have hnat : (n - 1) * 2 < p := by omega
    have hreal : ((n - 1 : ℕ) : ℝ) * 2 < (p : ℝ) := by exact_mod_cast hnat
    linarith
  have hinner : ‖@inner ℂ _ _ (rsFingerprint (p := p) x) (rsFingerprint (p := p) y)‖ < 1 / 2 :=
    (norm_inner_rsFingerprint_le_of_ne hne).trans_lt hn1
  have hsq : ‖@inner ℂ _ _ (rsFingerprint (p := p) x) (rsFingerprint (p := p) y)‖ ^ 2 < 1 / 4 := by
    nlinarith [norm_nonneg (@inner ℂ _ _ (rsFingerprint (p := p) x) (rsFingerprint (p := p) y))]
  have hsingle :
      (1 + ‖@inner ℂ _ _ (rsFingerprint (p := p) x) (rsFingerprint (p := p) y)‖ ^ 2) / 2 <
        5 / 8 := by
    linarith
  have hnonneg :
      0 ≤ (1 + ‖@inner ℂ _ _ (rsFingerprint (p := p) x) (rsFingerprint (p := p) y)‖ ^ 2) / 2 := by
    positivity
  have hcube :
      ((1 + ‖@inner ℂ _ _ (rsFingerprint (p := p) x) (rsFingerprint (p := p) y)‖ ^ 2) / 2) ^ 3 <
        (5 / 8 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hsingle hnonneg (by decide)
  linarith [show (5 / 8 : ℝ) ^ 3 = 125 / 512 by norm_num]

/-- **Buhrman–Cleve–Watrous–de Wolf `O(log n)`-qubit quantum SMP upper bound for `EQ_n`**:
for every `n ≥ 1`, Bertrand's postulate supplies a prime `p ∈ [2n, 4n]` whose 3-copy Reed–Solomon
quantum fingerprinting protocol uses `6 * Nat.clog 2 p ≤ 6 * Nat.clog 2 n + 12` qubits per party,
accepts `x = y` with probability `1`, and accepts `x ≠ y` with probability `< 125 / 512 < 1 / 4`. -/
theorem exists_prime_quantumFingerprint_equality {n : ℕ} (hn : 1 ≤ n) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      6 * Nat.clog 2 p ≤ 6 * Nat.clog 2 n + 12 ∧
      (∀ x : BitString n,
        measureProb
          ((swapTestCircuit (2 * Nat.clog 2 p)).eval
            (swapInitState (rsFingerprint (p := p) x) (rsFingerprint (p := p) x)))
          (swapAcceptSet (2 * Nat.clog 2 p)) = 1) ∧
      (∀ x y : BitString n, x ≠ y →
        (measureProb
          ((swapTestCircuit (2 * Nat.clog 2 p)).eval
            (swapInitState (rsFingerprint (p := p) x) (rsFingerprint (p := p) y)))
          (swapAcceptSet (2 * Nat.clog 2 p))) ^ 3 < 125 / 512) := by
  obtain ⟨p, hpPrime, hpLt, hpLe⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * n) (by omega)
  have hfact : Fact p.Prime := ⟨hpPrime⟩
  have hclog : Nat.clog 2 p ≤ Nat.clog 2 n + 2 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    calc p ≤ 2 * (2 * n) := hpLe
      _ = 2 ^ 2 * n := by ring
      _ ≤ 2 ^ 2 * 2 ^ Nat.clog 2 n :=
          Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) n)
      _ = 2 ^ (Nat.clog 2 n + 2) := by rw [← pow_add, add_comm]
  exact ⟨p, hfact, by omega, fun x => rsFingerprint_swapTest_completeness x,
    fun x y hne => rsFingerprint_swapTest_soundness hpLt.le hne⟩

end QuantumFingerprinting

/-! ### 3. Classical private-coin SMP lower bound (`Babai–Kimmel 1997`, `Ω(√n)` for `EQ_n`) -/

section PrivateCoinSMPLB

open Cslib.Probability

/-- A **classical private-coin simultaneous-message-passing (SMP) protocol** with `c`-bit messages:
Alice and Bob sample messages independently from private distributions on `BitString c`, and the
referee accepts `(a, b)` with probability `referee a b ∈ [0, 1]` [KushilevitzNisan1997]. -/
structure PrivateCoinSMP (X Y : Type*) (c : ℕ) where
  /-- Alice's private-coin message distribution on `BitString c`. -/
  alice : X → PMF (BitString c)
  /-- Bob's private-coin message distribution on `BitString c`. -/
  bob : Y → PMF (BitString c)
  /-- Referee's acceptance probability `R(a, b) ∈ [0, 1]`. -/
  referee : BitString c → BitString c → ℝ
  /-- Referee probabilities lie in `[0, 1]`. -/
  referee_mem : ∀ a b, referee a b ∈ Set.Icc 0 1

namespace PrivateCoinSMP

variable {X Y : Type*} {c : ℕ}

/-- Acceptance probability `𝔼_{a ~ alice x, b ~ bob y} [referee a b]`. -/
@[expose] noncomputable def acceptProb (P : PrivateCoinSMP X Y c) (x : X) (y : Y) : ℝ :=
  ∑ a : BitString c, ∑ b : BitString c,
    ((P.alice x a).toReal * (P.bob y b).toReal) * P.referee a b

theorem acceptProb_le_one (P : PrivateCoinSMP X Y c) (x : X) (y : Y) :
    P.acceptProb x y ≤ 1 := by
  calc P.acceptProb x y
      ≤ ∑ a : BitString c, ∑ b : BitString c, (P.alice x a).toReal * (P.bob y b).toReal := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        have hmul : 0 ≤ (P.alice x a).toReal * (P.bob y b).toReal := by positivity
        exact mul_le_of_le_one_right hmul (P.referee_mem a b).2
    _ = (∑ a : BitString c, (P.alice x a).toReal) * (∑ b : BitString c, (P.bob y b).toReal) := by
        simp_rw [← mul_sum, ← sum_mul]
    _ = 1 := by rw [PMF.sum_toReal, PMF.sum_toReal, mul_one]

/-- `P` computes `f : X → Y → Bool` with two-sided error at most `ε`. -/
@[expose] def Computes (P : PrivateCoinSMP X Y c) (f : X → Y → Bool) (ε : ℝ) : Prop :=
  ∀ x y, (f x y = true → 1 - ε ≤ P.acceptProb x y) ∧
         (f x y = false → P.acceptProb x y ≤ ε)

/-- **Babai–Kimmel (1997) private-coin SMP row-count lower bound**: if a `c`-bit private-coin SMP
protocol computes `f` with two-sided error `ε < 1 / 2`, then for every `t` satisfying the Hoeffding
union bound `2 ^ (c + 1) * exp (-2 * t * ((1 - 2 * ε) / 2) ^ 2) < 1`, the number of distinct rows
of `f` is at most `2 ^ (t * c)`. -/
theorem card_image_le_two_pow_mul [Fintype X] [DecidableEq (Y → Bool)]
    {t : ℕ} {f : X → Y → Bool} {ε : ℝ}
    (P : PrivateCoinSMP X Y c) (hP : P.Computes f ε) (hε : ε < 1 / 2)
    (ht : (2 : ℝ) ^ (c + 1) * Real.exp (-2 * (t : ℝ) * ((1 - 2 * ε) / 2) ^ 2) < 1) :
    #(Finset.univ.image f) ≤ 2 ^ (t * c) := by
  set δ : ℝ := (1 - 2 * ε) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    subst ht0
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (c + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have ht' : (2 : ℝ) ^ (c + 1) < 1 := by simpa using ht
    linarith
  -- For each x : X, Hoeffding + union bound over Bob's alphabet `BitString c` gives a good tuple.
  have hgood (x : X) :
      ∃ S : Fin t → BitString c, ∀ b : BitString c,
        |(∑ i : Fin t, P.referee (S i) b) -
          (t : ℝ) * (∑ a : BitString c, (P.alice x a).toReal * P.referee a b)| < (t : ℝ) * δ := by
    let μ := PMF.pi (fun _ : Fin t => P.alice x)
    let bad (b : BitString c) : Set (Fin t → BitString c) :=
      {ω | (t : ℝ) * δ ≤ |(∑ i : Fin t, P.referee (ω i) b) -
        ∑ _ : Fin t, ∑ a : BitString c, (P.alice x a).toReal * P.referee a b|}
    have hbad_le (b : BitString c) :
        (μ.toOuterMeasure (bad b)).toReal ≤ 2 * Real.exp (-2 * (t : ℝ) * δ ^ 2) := by
      have h := PMF.pi_sum_abs_sub_mean_ge_card_mul (fun _ : Fin t => P.alice x)
        (fun _ a => P.referee a b) (fun _ a _ => P.referee_mem a b) hδ.le
      simpa only [Fintype.card_fin] using h
    have hunion :
        (μ.toOuterMeasure (⋃ b ∈ (Finset.univ : Finset (BitString c)), bad b)).toReal < 1 := by
      calc (μ.toOuterMeasure (⋃ b ∈ (Finset.univ : Finset (BitString c)), bad b)).toReal
          ≤ ∑ b : BitString c, (μ.toOuterMeasure (bad b)).toReal :=
            PMF.toOuterMeasure_toReal_biUnion_finset_le μ Finset.univ bad
        _ ≤ ∑ _ : BitString c, (2 * Real.exp (-2 * (t : ℝ) * δ ^ 2)) :=
            sum_le_sum fun b _ => hbad_le b
        _ = (2 : ℝ) ^ (c + 1) * Real.exp (-2 * (t : ℝ) * δ ^ 2) := by
            rw [sum_const, card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
              pow_succ']
            ring
        _ < 1 := ht
    have hcompl_pos :
        0 < (μ.toOuterMeasure (⋃ b ∈ (Finset.univ : Finset (BitString c)), bad b)ᶜ).toReal := by
      have hadd := PMF.toOuterMeasure_toReal_add_compl μ
        (⋃ b ∈ (Finset.univ : Finset (BitString c)), bad b)
      linarith
    obtain ⟨S, hS, _⟩ := (PMF.toOuterMeasure_toReal_pos_iff μ _).mp hcompl_pos
    refine ⟨S, fun b => ?_⟩
    have hnot : S ∉ bad b := fun hb => hS (Set.mem_biUnion (Finset.mem_univ b) hb)
    simp only [bad, Set.mem_ofPred_eq, not_le, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hnot
    exact hnot
  choose S hS using hgood
  -- Two inputs with the same tuple S_x agree on every y : Y (via convex combination over `bob y`).
  have hdet (x x' : X) (heq : S x = S x') : f x = f x' := by
    have hscore (z : X) (y : Y) :
        |(∑ i : Fin t, ∑ b : BitString c, (P.bob y b).toReal * P.referee (S z i) b) -
          (t : ℝ) * P.acceptProb z y| < (t : ℝ) * δ := by
      have hrew :
          (∑ i : Fin t, ∑ b : BitString c, (P.bob y b).toReal * P.referee (S z i) b) -
            (t : ℝ) * P.acceptProb z y =
          ∑ b : BitString c, (P.bob y b).toReal *
            ((∑ i : Fin t, P.referee (S z i) b) -
              (t : ℝ) * (∑ a : BitString c, (P.alice z a).toReal * P.referee a b)) := by
        rw [Finset.sum_comm]
        simp only [acceptProb, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
        refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
        ring
      rw [hrew]
      have htri := Finset.abs_sum_le_sum_abs
        (fun b : BitString c => (P.bob y b).toReal *
          ((∑ i : Fin t, P.referee (S z i) b) -
            (t : ℝ) * (∑ a : BitString c, (P.alice z a).toReal * P.referee a b)))
        Finset.univ
      have hstrict :
          (∑ b : BitString c, |(P.bob y b).toReal *
            ((∑ i : Fin t, P.referee (S z i) b) -
              (t : ℝ) * (∑ a : BitString c, (P.alice z a).toReal * P.referee a b))|) <
            ∑ b : BitString c, (P.bob y b).toReal * ((t : ℝ) * δ) := by
        obtain ⟨b₀, hb₀⟩ := (P.bob y).support_nonempty
        have hb₀_pos : 0 < (P.bob y b₀).toReal :=
          ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hb₀) (PMF.apply_ne_top _ _)
        refine Finset.sum_lt_sum (fun b _ => ?_) ⟨b₀, Finset.mem_univ b₀, ?_⟩
        · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hS z b).le ENNReal.toReal_nonneg
        · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_lt_mul_of_pos_left (hS z b₀) hb₀_pos
      calc |∑ b : BitString c, (P.bob y b).toReal *
              ((∑ i : Fin t, P.referee (S z i) b) -
                (t : ℝ) * (∑ a : BitString c, (P.alice z a).toReal * P.referee a b))|
          ≤ ∑ b : BitString c, |(P.bob y b).toReal *
              ((∑ i : Fin t, P.referee (S z i) b) -
                (t : ℝ) * (∑ a : BitString c, (P.alice z a).toReal * P.referee a b))| := htri
        _ < ∑ b : BitString c, (P.bob y b).toReal * ((t : ℝ) * δ) := hstrict
        _ = (t : ℝ) * δ := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    funext y
    have h1 := hscore x y
    have h2 := hscore x' y
    rw [heq] at h1
    have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 ht_pos
    cases hfx : f x y <;> cases hfx' : f x' y
    · rfl
    · exfalso
      have ha : P.acceptProb x y ≤ ε := (hP x y).2 hfx
      have hb : 1 - ε ≤ P.acceptProb x' y := (hP x' y).1 hfx'
      have h1' := (abs_lt.mp h1).2
      have h2' := (abs_lt.mp h2).1
      dsimp only [δ] at h1' h2'
      nlinarith
    · exfalso
      have ha : 1 - ε ≤ P.acceptProb x y := (hP x y).1 hfx
      have hb : P.acceptProb x' y ≤ ε := (hP x' y).2 hfx'
      have h1' := (abs_lt.mp h1).1
      have h2' := (abs_lt.mp h2).2
      dsimp only [δ] at h1' h2'
      nlinarith
    · rfl
  -- Count distinct rows by factoring `f` through `S` via `Function.extend`.
  let decode : (Fin t → BitString c) → (Y → Bool) := Function.extend S f (fun _ _ => false)
  have hdecode (x : X) : decode (S x) = f x := by
    have hex : ∃ x' : X, S x' = S x := ⟨x, rfl⟩
    simpa only [decode, Function.extend_def, dite_eq_left hex] using hdet _ x hex.choose_spec
  have himg : Finset.univ.image f = (Finset.univ.image S).image decode := by
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ => (hdecode x).symm
  calc #(Finset.univ.image f)
      ≤ #(Finset.univ.image S) := by rw [himg]; exact Finset.card_image_le
    _ ≤ #(Finset.univ : Finset (Fin t → BitString c)) := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ (t * c) := by
        rw [Finset.card_univ, Fintype.card_fun, BitString.card, Fintype.card_fin, ← pow_mul,
          mul_comm]

/-- Specialization of Babai–Kimmel [BabaiKimmel1997] to `equality`: any `t` satisfying the
Hoeffding union bound satisfies `n ≤ t * c`. -/
theorem le_mul_of_computes_equality {n t : ℕ} {ε : ℝ}
    (P : PrivateCoinSMP (BitString n) (BitString n) c)
    (hP : P.Computes equality ε) (hε : ε < 1 / 2)
    (ht : (2 : ℝ) ^ (c + 1) * Real.exp (-2 * (t : ℝ) * ((1 - 2 * ε) / 2) ^ 2) < 1) :
    n ≤ t * c := by
  have hcard := P.card_image_le_two_pow_mul hP hε ht
  have hinj :
      Function.Injective (equality (X := BitString n)) := by
    intro x₁ x₂ h
    have h1 := congrFun h x₁
    exact (by simpa [equality] using h1 : x₂ = x₁).symm
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, BitString.card] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

/-- **Babai–Kimmel (1997) `Ω(√n)` classical private-coin SMP lower bound for `equality`** (squared
form) [BabaiKimmel1997], [KushilevitzNisan1997]: every `c`-bit private-coin SMP protocol computing
`equality` with error `ε < 1 / 2` satisfies
`(1 - 2 * ε) ^ 2 * n ≤ 2 * Real.log 2 * (c + 1) ^ 2`. -/
theorem sqrt_lower_bound_equality {n : ℕ} {ε : ℝ}
    (P : PrivateCoinSMP (BitString n) (BitString n) c)
    (hP : P.Computes equality ε) (hε : ε < 1 / 2) :
    (1 - 2 * ε) ^ 2 * (n : ℝ) ≤ 2 * Real.log 2 * ((c + 1 : ℝ) ^ 2) := by
  have hε0 : 0 ≤ ε := by
    have hx := (hP (fun _ => false) (fun _ => false)).1 (by simp [equality])
    linarith [P.acceptProb_le_one (fun _ => false) (fun _ => false)]
  have hgap_pos : 0 < 1 - 2 * ε := by linarith
  have hgap_le : 1 - 2 * ε ≤ 1 := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have htwo_log2 : (1 : ℝ) < 2 * Real.log 2 := by
    have h4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) h4
    have heq4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  set B : ℝ := 2 * ((c + 1 : ℝ)) * Real.log 2 / (1 - 2 * ε) ^ 2
  have hB0 : 0 ≤ B := by positivity
  let t : ℕ := Nat.floor B + 1
  have ht_gt : B < (t : ℝ) := by
    simp only [t, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one B
  have ht_le : (t : ℝ) ≤ B + 1 := by
    simp only [t, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hB0]
  have hhoeff :
      (2 : ℝ) ^ (c + 1) * Real.exp (-2 * (t : ℝ) * ((1 - 2 * ε) / 2) ^ 2) < 1 := by
    have hexp_gt : ((c + 1 : ℝ)) * Real.log 2 < 2 * (t : ℝ) * ((1 - 2 * ε) / 2) ^ 2 := by
      have hmul := mul_lt_mul_of_pos_right ht_gt (by positivity : 0 < (1 - 2 * ε) ^ 2 / 2)
      have hBmul : B * ((1 - 2 * ε) ^ 2 / 2) = ((c + 1 : ℝ)) * Real.log 2 := by
        simp only [B]; field_simp
      linarith [show 2 * (t : ℝ) * ((1 - 2 * ε) / 2) ^ 2 = (t : ℝ) * ((1 - 2 * ε) ^ 2 / 2) by ring]
    have hpow_eq : (2 : ℝ) ^ (c + 1) = Real.exp (((c + 1 : ℝ)) * Real.log 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast]
      norm_cast
    rw [hpow_eq, ← Real.exp_add]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hntc : (n : ℝ) ≤ (t : ℝ) * (c : ℝ) := by
    exact_mod_cast P.le_mul_of_computes_equality hP hε hhoeff
  have hstep : (n : ℝ) ≤ (B + 1) * (c : ℝ) :=
    hntc.trans (mul_le_mul_of_nonneg_right ht_le (Nat.cast_nonneg c))
  have hmul_gap : (1 - 2 * ε) ^ 2 * (n : ℝ) ≤
      (1 - 2 * ε) ^ 2 * ((B + 1) * (c : ℝ)) :=
    mul_le_mul_of_nonneg_left hstep (by positivity)
  have hsimp : (1 - 2 * ε) ^ 2 * ((B + 1) * (c : ℝ)) =
      2 * Real.log 2 * ((c + 1 : ℝ) * (c : ℝ)) + (1 - 2 * ε) ^ 2 * (c : ℝ) := by
    simp only [B]; field_simp
  rw [hsimp] at hmul_gap
  have hgap2_le : (1 - 2 * ε) ^ 2 ≤ 1 := by nlinarith
  have hlast : (1 - 2 * ε) ^ 2 * (c : ℝ) ≤ 2 * Real.log 2 * (c + 1 : ℝ) := by nlinarith
  nlinarith

/-- Explicit square-root corollary of Babai–Kimmel [BabaiKimmel1997]:
`(1 - 2 * ε) * √(n / (2 * log 2)) - 1 ≤ c`. -/
theorem sqrt_div_sub_one_le_of_computes_equality {n : ℕ} {ε : ℝ}
    (P : PrivateCoinSMP (BitString n) (BitString n) c)
    (hP : P.Computes equality ε) (hε : ε < 1 / 2) :
    (1 - 2 * ε) * Real.sqrt ((n : ℝ) / (2 * Real.log 2)) - 1 ≤ (c : ℝ) := by
  have hlog2 : (0 : ℝ) < 2 * Real.log 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  have hsq := P.sqrt_lower_bound_equality hP hε
  have hdiv : ((1 - 2 * ε) * Real.sqrt ((n : ℝ) / (2 * Real.log 2))) ^ 2 ≤ ((c + 1 : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ hlog2]
    linarith
  have hc1 : (0 : ℝ) ≤ (c + 1 : ℝ) := by positivity
  have hlhs : 0 ≤ (1 - 2 * ε) * Real.sqrt ((n : ℝ) / (2 * Real.log 2)) := by
    have : 0 < 1 - 2 * ε := by linarith
    positivity
  have hle : (1 - 2 * ε) * Real.sqrt ((n : ℝ) / (2 * Real.log 2)) ≤ (c + 1 : ℝ) := by
    nlinarith
  linarith

end PrivateCoinSMP

end PrivateCoinSMPLB

end Cslib.Communication
