/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.MOSJuntaTime
public import CslibFrontier.MachineLearning.UniformLearning.CircuitLearner
public import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform Mossel–O'Donnell–Servedio `k`-Junta Learner (O'Donnell Theorem 6.36)

This module closes the end-to-end formalization of the Mossel–O'Donnell–Servedio (MOS) exact
`k`-junta learning algorithm [O'Donnell, Theorem 6.36, p. 156][ODonnell2014] by:

1. **Circuit output (`decisionTreeToCircuit`)**: compiling the decoded `DecisionTree (Fin n) Bool`
   into a single-output De Morgan `Circuit Boolean.signature n 1` so the learner instantiates
   `SampleCircuitLearner` [O'Donnell, Definition 3.27, p. 78][ODonnell2014].
2. **On-machine computable integer budgets (`mosBudgets`, `computableInPolyTime_mosBudgets`)**:
   computing integer sample budgets `(m₀, m₁, m₂, N_node, M_total)` directly on a multi-tape
   Turing machine from `(n, k, r)` (with `n, k` in unary and `r` in binary for confidence
   `δ = 1 / r`), removing any need for pre-supplied sample budgets on the input tape.
3. **End-to-end TM complexity and exact learning (`computableInO_mosUniformTreeNodes`,
   `mosUniformCircuitLearner_learns`, `mosUniformCircuitLearner_learns_default`,
   `mosUniformTime_le_of_log_bound`)**: proving exact learning (uniform error `0`) for
   `juntaClass n k` at confidence `1 - 1 / r` (in particular O'Donnell's default `δ = 1 / 10` at
   `r = 10`) in native multi-tape TM time `O(n ^ ((3/4) * k) * poly(n, log r))` whenever
   `2 ^ k ≤ n ^ c` (`k ≤ O(log n)`).

## Main definitions

* `Cslib.MachineLearning.UniformLearning.decisionTreeToFormula`,
  `Cslib.MachineLearning.UniformLearning.decisionTreeToCircuit`: De Morgan formula and circuit
  realizing a `DecisionTree (Fin n) Bool`.
* `Cslib.MachineLearning.UniformLearning.MOSBudgetQuery`,
  `Cslib.MachineLearning.UniformLearning.MOSBudgets`,
  `Cslib.MachineLearning.UniformLearning.mosBudgets`: computable integer sample budgets.
* `Cslib.MachineLearning.UniformLearning.MOSUniformInput`,
  `Cslib.MachineLearning.UniformLearning.mosUniformTreeNodes`,
  `Cslib.MachineLearning.UniformLearning.mosUniformTime`: end-to-end heap-encoded learner taking
  only `(n, k, r)` and the labeled sample rows.
* `Cslib.MachineLearning.UniformLearning.mosUniformCircuitLearner`: `SampleCircuitLearner`
  instantiation of the MOS algorithm.

## Main results

* `Cslib.MachineLearning.UniformLearning.eval_decisionTreeToCircuit`: exact evaluation equivalence.
* `Cslib.MachineLearning.UniformLearning.computableInPolyTime_mosBudgets`: polynomial-time
  on-machine computation of integer budgets from `(n, k, r)`.
* `Cslib.MachineLearning.UniformLearning.computableInO_mosUniformTreeNodes`: end-to-end native
  multi-tape TM complexity of `mosUniformTreeNodes`.
* `Cslib.MachineLearning.UniformLearning.mosUniformCircuitLearner_learns`,
  `Cslib.MachineLearning.UniformLearning.mosUniformCircuitLearner_learns_default`: exact learning
  in the `SampleCircuitLearner` model (Definition 3.27).
* `Cslib.MachineLearning.UniformLearning.mosUniformTime_le_of_log_bound`,
  `Cslib.MachineLearning.UniformLearning.mosUniformTime_le_default`: asymptotic running time
  `O(n ^ ((3/4) * k) * poly(n, log r))` (and `O(n ^ ((3/4) * k) * poly(n))` at `δ = 1 / 10`).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Definition 3.27 (p. 78),
  Theorem 6.36 (p. 156), citing E. Mossel, R. O'Donnell, and R. A. Servedio (2004),
  *Learning functions of `k` relevant variables*.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Turing.MultiTapeTM Complexity.XORSAT Encoding
open Cslib.Circuits Cslib.Probability

/-! ### Section 1: Decision-tree to De Morgan circuit conversion -/

/-- Compile a `DecisionTree (Fin n) Bool` into an equivalent De Morgan formula. -/
@[expose] def decisionTreeToFormula {n : ℕ} :
    DecisionTree (Fin n) Bool → Formula Boolean.signature n
  | .leaf b => .const b
  | .node i t₀ t₁ =>
      ((Formula.input i).not.and (decisionTreeToFormula t₀)).or
        ((Formula.input i).and (decisionTreeToFormula t₁))

/-- Compile a `DecisionTree (Fin n) Bool` into a single-output De Morgan circuit. -/
@[expose] def decisionTreeToCircuit {n : ℕ} (t : DecisionTree (Fin n) Bool) :
    Circuit Boolean.signature n 1 :=
  (decisionTreeToFormula t).toCircuit

/-- Evaluating `decisionTreeToFormula t` agrees with `t.eval` on every bit string. -/
@[simp] theorem eval_decisionTreeToFormula {n : ℕ} (t : DecisionTree (Fin n) Bool)
    (x : BitString n) :
    (decisionTreeToFormula t).eval Boolean.interpretation x = t.eval x := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [decisionTreeToFormula, DecisionTree.eval, Formula.eval_or, Formula.eval_and,
      Formula.eval_not, Formula.eval_input, ih₀, ih₁]
    cases x i <;> simp

/-- Evaluating `decisionTreeToCircuit t` agrees with `t.eval` on every bit string. -/
@[simp] theorem eval_decisionTreeToCircuit {n : ℕ} (t : DecisionTree (Fin n) Bool)
    (x : BitString n) :
    (decisionTreeToCircuit t).eval Boolean.interpretation x 0 = t.eval x := by
  rw [decisionTreeToCircuit, Formula.eval_toCircuit, eval_decisionTreeToFormula]

/-! ### Section 2: Computable integer sample budgets -/

/-- Query parameters for computing MOS sample budgets on-machine: input dimension `dim` (unary),
junta size `juntaSize` (unary), and inverse confidence parameter `invConf` (binary, `δ = 1 / r`). -/
structure MOSBudgetQuery where
  /-- Input dimension `n`. -/
  dim : ℕ
  /-- Junta size `k`. -/
  juntaSize : ℕ
  /-- Inverse confidence `r` (representing `δ = 1 / r`). -/
  invConf : ℕ
  deriving DecidableEq

/-- Integer sample budgets computed on-machine for the MOS algorithm. -/
structure MOSBudgets where
  /-- Constant-test samples per node (`m₀`). -/
  constSamples : ℕ
  /-- Fourier branch samples per node (`m₁`). -/
  fourierSamples : ℕ
  /-- F₂-polynomial branch samples per node (`m₂`). -/
  f2Samples : ℕ
  /-- Total samples allocated per heap node (`N_node`). -/
  nodeSamples : ℕ
  /-- Total samples across the full heap (`(2 ^ (k + 1) - 1) * N_node`). -/
  totalSamples : ℕ
  deriving DecidableEq

/-- Encoding of `MOSBudgetQuery`. -/
enc_structure encMOSBudgetQuery : MOSBudgetQuery where
  dim : encUnary,
  juntaSize : encUnary,
  invConf : encNat

/-- Encoding of `MOSBudgets`. -/
enc_structure encMOSBudgets : MOSBudgets where
  constSamples : encNat,
  fourierSamples : encNat,
  f2Samples : encNat,
  nodeSamples : encNat,
  totalSamples : encNat

/-- Computable integer constant-test budget `m₀` for `(k, r)`. -/
@[expose] def mosBudgetM₀ (k r : ℕ) : ℕ :=
  2 ^ k * (k + r.size + 4) + 1

/-- Computable integer Fourier-branch budget `m₁` for `(n, k, r)`. -/
@[expose] def mosBudgetM₁ (n k r : ℕ) : ℕ :=
  2 * 4 ^ k * (mosDegree k * (n + 1).size + k + r.size + 5) + 1

/-- Computable integer `𝔽₂`-branch budget `m₂` for `(n, k, r)`. -/
@[expose] def mosBudgetM₂ (n k r : ℕ) : ℕ :=
  2 * 2 ^ mosF2Degree k * (n ^ mosF2Degree k + k + r.size + 4) + 1

/-- Computable integer per-node sample budget `N_node` for `(n, k, r)`. -/
@[expose] def mosBudgetNNode (n k r : ℕ) : ℕ :=
  max (2 * 2 ^ k * (mosBudgetM₀ k r + (mosBudgetM₁ n k r + mosBudgetM₂ n k r)))
    (2 * 4 ^ k * (k + r.size + 3)) + 1

/-- Computable integer total sample budget `(2 ^ (k + 1) - 1) * N_node` for `(n, k, r)`. -/
@[expose] def mosBudgetTotal (n k r : ℕ) : ℕ :=
  (2 ^ (k + 1) - 1) * mosBudgetNNode n k r

/-- Full computable integer budget bundle for `(n, k, r)`. -/
@[expose] def mosBudgets (n k r : ℕ) : MOSBudgets :=
  ⟨mosBudgetM₀ k r, mosBudgetM₁ n k r, mosBudgetM₂ n k r,
    mosBudgetNNode n k r, mosBudgetTotal n k r⟩

open ComputableInPolyTime in
/-- **Polynomial-time on-machine budget selection**: `mosBudgets` is computable in polynomial time
from `(n, k, r)` (with `n, k` in unary and `r` in binary). -/
theorem computableInPolyTime_mosBudgets :
    ComputableInPolyTime
      (fun q : MOSBudgetQuery => mosBudgets q.dim q.juntaSize q.invConf)
      encMOSBudgetQuery encMOSBudgets := by
  let e := encMOSBudgetQuery
  have hnU : ComputableInPolyTime (fun q : MOSBudgetQuery => q.dim) e encUnary :=
    encMOSBudgetQuery_dim_polyTime id'
  have hkU : ComputableInPolyTime (fun q : MOSBudgetQuery => q.juntaSize) e encUnary :=
    encMOSBudgetQuery_juntaSize_polyTime id'
  have hrB : ComputableInPolyTime (fun q : MOSBudgetQuery => q.invConf) e encNat :=
    encMOSBudgetQuery_invConf_polyTime id'
  have hnB : ComputableInPolyTime (fun q : MOSBudgetQuery => q.dim) e encNat :=
    unary_to_binary.comp hnU
  have hkB : ComputableInPolyTime (fun q : MOSBudgetQuery => q.juntaSize) e encNat :=
    unary_to_binary.comp hkU
  have hrszB : ComputableInPolyTime (fun q : MOSBudgetQuery => q.invConf.size) e encNat :=
    unary_to_binary.comp (binary_size.comp hrB)
  have hnszB : ComputableInPolyTime (fun q : MOSBudgetQuery => (q.dim + 1).size) e encNat :=
    unary_to_binary.comp (binary_size.comp (unary_to_binary.comp (unary_add' hnU (const 1))))
  have h2k : ComputableInPolyTime (fun q : MOSBudgetQuery => 2 ^ q.juntaSize) e encNat :=
    binary_two_pow.comp hkU
  have h4k : ComputableInPolyTime (fun q : MOSBudgetQuery => 4 ^ q.juntaSize) e encNat :=
    (binary_mul' h2k h2k).of_enc_eq fun q => congrArg encNat <| by
      rw [← mul_pow]
      norm_num
  have hqU : ComputableInPolyTime (fun q : MOSBudgetQuery => mosF2Degree q.juntaSize) e encUnary :=
    (unary_div_const 4).comp hkU
  have hdegB : ComputableInPolyTime (fun q : MOSBudgetQuery => mosDegree q.juntaSize) e encNat :=
    unary_to_binary.comp (unary_sub' hkU hqU)
  have h2q : ComputableInPolyTime (fun q : MOSBudgetQuery => 2 ^ mosF2Degree q.juntaSize)
      e encNat := binary_two_pow.comp hqU
  have hnq : ComputableInPolyTime (fun q : MOSBudgetQuery => q.dim ^ mosF2Degree q.juntaSize)
      e encNat := binary_pow' hnB hqU
  have hm₀ : ComputableInPolyTime (fun q : MOSBudgetQuery => mosBudgetM₀ q.juntaSize q.invConf)
      e encNat := by
    unfold mosBudgetM₀
    exact binary_add'
      (binary_mul' h2k (binary_add' (binary_add' hkB hrszB) (const 4))) (const 1)
  have hm₁ : ComputableInPolyTime
      (fun q : MOSBudgetQuery => mosBudgetM₁ q.dim q.juntaSize q.invConf) e encNat := by
    unfold mosBudgetM₁
    exact binary_add'
      (binary_mul' (binary_mul' (const 2) h4k)
        (binary_add' (binary_add' (binary_add' (binary_mul' hdegB hnszB) hkB) hrszB) (const 5)))
      (const 1)
  have hm₂ : ComputableInPolyTime
      (fun q : MOSBudgetQuery => mosBudgetM₂ q.dim q.juntaSize q.invConf) e encNat := by
    unfold mosBudgetM₂
    exact binary_add'
      (binary_mul' (binary_mul' (const 2) h2q)
        (binary_add' (binary_add' (binary_add' hnq hkB) hrszB) (const 4)))
      (const 1)
  have hN : ComputableInPolyTime
      (fun q : MOSBudgetQuery => mosBudgetNNode q.dim q.juntaSize q.invConf) e encNat := by
    unfold mosBudgetNNode
    exact binary_add'
      (binary_max'
        (binary_mul' (binary_mul' (const 2) h2k) (binary_add' hm₀ (binary_add' hm₁ hm₂)))
        (binary_mul' (binary_mul' (const 2) h4k)
          (binary_add' (binary_add' hkB hrszB) (const 3))))
      (const 1)
  have htot : ComputableInPolyTime
      (fun q : MOSBudgetQuery => mosBudgetTotal q.dim q.juntaSize q.invConf) e encNat := by
    unfold mosBudgetTotal
    exact binary_mul' (binary_sub' (binary_two_pow.comp (unary_add' hkU (const 1))) (const 1)) hN
  exact encMOSBudgets_mk_polyTime hm₀ hm₁ hm₂ hN htot

private theorem real_log_nat_le_size {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m : ℝ) ≤ (m.size : ℝ) := by
  have hm_lt : (m : ℝ) ≤ (2 : ℝ) ^ m.size := by exact_mod_cast (Nat.lt_size_self m).le
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc Real.log (m : ℝ) ≤ Real.log ((2 : ℝ) ^ m.size) :=
        Real.log_le_log (by exact_mod_cast hm) hm_lt
    _ = (m.size : ℝ) * Real.log 2 := Real.log_pow 2 m.size
    _ ≤ (m.size : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    _ = (m.size : ℝ) := mul_one _

private theorem log_mul_two_pow_mul_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ 2 ^ b)
    (k r : ℕ) (hr : 1 ≤ r) :
    Real.log ((a : ℝ) * (2 : ℝ) ^ (k + 1) / (1 / (r : ℝ))) ≤
      (k : ℝ) + (r.size : ℝ) + (b : ℝ) + 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hdiv : (a : ℝ) * (2 : ℝ) ^ (k + 1) / (1 / (r : ℝ)) =
      (a : ℝ) * (2 : ℝ) ^ (k + 1) * (r : ℝ) := by field_simp
  have hle : (a : ℝ) * (2 : ℝ) ^ (k + 1) * (r : ℝ) ≤ (2 : ℝ) ^ (b + (k + 1) + r.size) := by
    have ha' : (a : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hab
    have hr' : (r : ℝ) ≤ (2 : ℝ) ^ r.size := by exact_mod_cast (Nat.lt_size_self r).le
    calc _ ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ r.size :=
          mul_le_mul (mul_le_mul_of_nonneg_right ha' (by positivity)) hr' (by positivity)
            (by positivity)
      _ = (2 : ℝ) ^ (b + (k + 1) + r.size) := by rw [← pow_add, ← pow_add]
  have hpos : (0 : ℝ) < (a : ℝ) * (2 : ℝ) ^ (k + 1) * (r : ℝ) := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    positivity
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hdiv]
  calc Real.log ((a : ℝ) * (2 : ℝ) ^ (k + 1) * (r : ℝ))
      ≤ Real.log ((2 : ℝ) ^ (b + (k + 1) + r.size)) := Real.log_le_log hpos hle
    _ = ((b + (k + 1) + r.size : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
    _ ≤ ((b + (k + 1) + r.size : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    _ = (k : ℝ) + (r.size : ℝ) + (b : ℝ) + 1 := by push_cast; ring

private theorem mosBudget_bounds_valid {n k r : ℕ} (hr : 1 ≤ r) :
    (2 : ℝ) ^ k * Real.log (6 * (2 : ℝ) ^ (k + 1) / (1 / (r : ℝ))) ≤ (mosBudgetM₀ k r : ℝ) ∧
    2 * (4 : ℝ) ^ k *
      ((mosDegree k : ℝ) * Real.log (n + 1 : ℝ) +
        Real.log (12 * (2 : ℝ) ^ (k + 1) / (1 / (r : ℝ)))) ≤ (mosBudgetM₁ n k r : ℝ) ∧
    2 * (2 : ℝ) ^ mosF2Degree k *
      ((n : ℝ) ^ mosF2Degree k +
        Real.log (6 * (2 : ℝ) ^ (k + 1) / (1 / (r : ℝ)))) ≤ (mosBudgetM₂ n k r : ℝ) ∧
    2 * 2 ^ k * (mosBudgetM₀ k r + (mosBudgetM₁ n k r + mosBudgetM₂ n k r)) ≤
      mosBudgetNNode n k r ∧
    2 * (4 : ℝ) ^ k * Real.log (3 * (2 : ℝ) ^ (k + 1) / (1 / (r : ℝ))) ≤
      (mosBudgetNNode n k r : ℝ) := by
  have hlog3 : Real.log (3 * (2 : ℝ) ^ (k + 1) / (1 / (r : ℝ))) ≤ (k : ℝ) + (r.size : ℝ) + 3 := by
    have h := log_mul_two_pow_mul_le (a := 3) (b := 2) (by decide) (by decide) k r hr
    push_cast at h
    linarith
  have hlog6 : Real.log (6 * (2 : ℝ) ^ (k + 1) / (1 / (r : ℝ))) ≤ (k : ℝ) + (r.size : ℝ) + 4 := by
    have h := log_mul_two_pow_mul_le (a := 6) (b := 3) (by decide) (by decide) k r hr
    push_cast at h
    linarith
  have hlog12 : Real.log (12 * (2 : ℝ) ^ (k + 1) / (1 / (r : ℝ))) ≤
      (k : ℝ) + (r.size : ℝ) + 5 := by
    have h := log_mul_two_pow_mul_le (a := 12) (b := 4) (by decide) (by decide) k r hr
    push_cast at h
    linarith
  have hlogn : Real.log (n + 1 : ℝ) ≤ ((n + 1).size : ℝ) := by
    have := real_log_nat_le_size (m := n + 1) (Nat.succ_pos n)
    simpa [Nat.cast_add, Nat.cast_one] using this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold mosBudgetM₀
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hlog6 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    linarith
  · unfold mosBudgetM₁
    push_cast
    have hmul : (mosDegree k : ℝ) * Real.log (n + 1 : ℝ) ≤
        (mosDegree k : ℝ) * ((n + 1).size : ℝ) :=
      mul_le_mul_of_nonneg_left hlogn (Nat.cast_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hmul hlog12)
      (by positivity : (0 : ℝ) ≤ 2 * (4 : ℝ) ^ k)
    linarith
  · unfold mosBudgetM₂
    push_cast
    have h1 := mul_le_mul_of_nonneg_left (add_le_add_right hlog6 ((n : ℝ) ^ mosF2Degree k))
      (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ mosF2Degree k)
    linarith
  · unfold mosBudgetNNode
    exact (le_max_left _ _).trans (Nat.le_succ _)
  · unfold mosBudgetNNode
    have hle : (2 * 4 ^ k * (k + r.size + 3) : ℕ) ≤
        max (2 * 2 ^ k * (mosBudgetM₀ k r + (mosBudgetM₁ n k r + mosBudgetM₂ n k r)))
          (2 * 4 ^ k * (k + r.size + 3)) + 1 :=
      (le_max_right _ _).trans (Nat.le_succ _)
    have hleR : 2 * (4 : ℝ) ^ k * ((k : ℝ) + (r.size : ℝ) + 3) ≤
        ((max (2 * 2 ^ k * (mosBudgetM₀ k r + (mosBudgetM₁ n k r + mosBudgetM₂ n k r)))
          (2 * 4 ^ k * (k + r.size + 3)) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hle
    have h1 := mul_le_mul_of_nonneg_left hlog3 (by positivity : (0 : ℝ) ≤ 2 * (4 : ℝ) ^ k)
    linarith

/-! ### Section 3: End-to-end uniform MOS learner and TM complexity -/

/-- End-to-end input to the uniform MOS learner: dimension `n` (unary), junta size `k` (unary),
inverse confidence `r` (binary, `δ = 1 / r`), and labeled sample rows (no pre-supplied budgets). -/
structure MOSUniformInput where
  /-- Input dimension `n`. -/
  dim : ℕ
  /-- Junta size `k`. -/
  juntaSize : ℕ
  /-- Inverse confidence `r` (`δ = 1 / r`). -/
  invConf : ℕ
  /-- Labeled sample rows. -/
  rows : Dense.System

/-- Encoding of `MOSUniformInput`. -/
enc_structure encMOSUniformInput : MOSUniformInput where
  dim : encUnary,
  juntaSize : encUnary,
  invConf : encNat,
  rows : Dense.encSystem

/-- On-machine preprocessing: compute integer budgets from `(n, k, r)` and assemble `MOSInput`. -/
@[expose] def mosUniformToMOSInput (x : MOSUniformInput) : MOSInput :=
  let b := mosBudgets x.dim x.juntaSize x.invConf
  ⟨⟨b.fourierSamples, x.dim, x.juntaSize, b.constSamples,
    b.fourierSamples + b.f2Samples⟩, b.nodeSamples, x.rows⟩

/-- End-to-end heap-encoded decision tree computed directly from `(n, k, r, rows)`. -/
@[expose] def mosUniformTreeNodes (x : MOSUniformInput) : List TreeEntry :=
  mosJuntaTreeNodes (mosUniformToMOSInput x)

/-- Time and space envelope for `mosUniformTreeNodes` at degree parameter `D`. -/
@[expose] def mosUniformTime (D : ℕ) (x : MOSUniformInput) : ℕ :=
  (x.dim + x.juntaSize + x.invConf.size + 1) ^ D + mosJuntaTime D (mosUniformToMOSInput x)

private theorem mosJuntaTime_mono {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) (x : MOSInput) :
    mosJuntaTime D₁ x ≤ mosJuntaTime D₂ x := by
  unfold mosJuntaTime
  set W := x.cfg.dim + x.cfg.juntaSize + x.cfg.constSamples.size + x.cfg.param.size +
    x.cfg.findSamples.size + x.nodeSamples.size + x.rows.length.size +
    Dense.maxRowWidth x.rows + 1
  set B₁ := x.cfg.param * (x.cfg.dim + 1) + (x.cfg.juntaSize + 1) * (x.cfg.dim + 1) + 1
  have hW : 1 ≤ W := by dsimp only [W]; omega
  have hB : 1 ≤ B₁ := by dsimp only [B₁]; omega
  have h1 : 2 ^ (D₁ * (x.cfg.juntaSize + 1)) ≤ 2 ^ (D₂ * (x.cfg.juntaSize + 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hD)
  have h2 : W ^ D₁ ≤ W ^ D₂ := Nat.pow_le_pow_right hW hD
  have h3 : B₁ ^ D₁ ≤ B₁ ^ D₂ := Nat.pow_le_pow_right hB hD
  exact Nat.add_le_add
    (Nat.mul_le_mul h1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ h3) _) _) _)
        (Nat.mul_le_mul_left _ h2)) _))

private theorem length_encMOSBudgetQuery_le (q : MOSBudgetQuery) :
    (encMOSBudgetQuery q).length ≤ 4 * (q.dim + q.juntaSize + q.invConf.size + 1) := by
  have hnat : (encNat q.invConf).length = q.invConf.size := by
    rw [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
  have hun (m : ℕ) : (encUnary m).length = m := by simp [encUnary_apply]
  rw [encMOSBudgetQuery_apply, length_encProd, length_encProd, hun, hun, hnat]
  dsimp only
  omega

private theorem length_encMOSUniformInput_le (x : MOSUniformInput) :
    (encMOSUniformInput x).length ≤
      8 * (x.dim + x.juntaSize + x.invConf.size + 1) + (Dense.encSystem x.rows).length := by
  have hnat : (encNat x.invConf).length = x.invConf.size := by
    rw [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
  have hun (m : ℕ) : (encUnary m).length = m := by simp [encUnary_apply]
  rw [encMOSUniformInput_apply, length_encProd, length_encProd, length_encProd, hun, hun, hnat]
  dsimp only
  omega

private theorem computableInPolyTime_mosBudgetCfg :
    ComputableInPolyTime
      (fun q : MOSBudgetQuery =>
        let b := mosBudgets q.dim q.juntaSize q.invConf
        JuntaConfig.mk b.fourierSamples q.dim q.juntaSize b.constSamples
          (b.fourierSamples + b.f2Samples))
      encMOSBudgetQuery (encJuntaConfig ℕ encNat) := by
  open ComputableInPolyTime in
  have hb := computableInPolyTime_mosBudgets
  have hm₀ := encMOSBudgets_constSamples_polyTime hb
  have hm₁ := encMOSBudgets_fourierSamples_polyTime hb
  have hm₂ := encMOSBudgets_f2Samples_polyTime hb
  have hn := encMOSBudgetQuery_dim_polyTime id'
  have hk := encMOSBudgetQuery_juntaSize_polyTime id'
  exact encJuntaConfig_mk_polyTime ℕ encNat hm₁ hn hk hm₀ (binary_add' hm₁ hm₂)

private theorem computableInO_mosUniformToMOSInput :
    ∃ D : ℕ, ComputableInOWithOutput mosUniformToMOSInput encMOSUniformInput encMOSInput
      (fun x => (encMOSUniformInput x).length +
        (x.dim + x.juntaSize + x.invConf.size + 1) ^ D)
      (fun x => (encMOSUniformInput x).length +
        (x.dim + x.juntaSize + x.invConf.size + 1) ^ D) := by
  obtain ⟨dC, _, hdegC⟩ := computableInPolyTime_mosBudgetCfg.exists_degree
  obtain ⟨dN, _, hdegN⟩ := (encMOSBudgets_nodeSamples_polyTime
    computableInPolyTime_mosBudgets).exists_degree
  have hq : ComputableInOWithOutput
      (fun x : MOSUniformInput => MOSBudgetQuery.mk x.dim x.juntaSize x.invConf)
      encMOSUniformInput encMOSBudgetQuery
      (fun x => (encMOSUniformInput x).length) (fun x => (encMOSUniformInput x).length) :=
    (encMOSBudgetQuery_mk_inO
      encMOSUniformInput_dim_inO encMOSUniformInput_juntaSize_inO
      encMOSUniformInput_invConf_inO).mono 6 (fun _ => by omega) (fun _ => by omega)
  have hcfg := hdegC.inO.comp hq
  have hN := hdegN.inO.comp hq
  have hmk := encMOSInput_mk_inO hcfg hN encMOSUniformInput_rows_inO
  let D := max (max dC dN) 1
  refine ⟨D, hmk.mono (5 ^ D * 10) (fun x => ?_) (fun x => ?_)⟩
  all_goals
    set Q := x.dim + x.juntaSize + x.invConf.size + 1
    have hQ : 1 ≤ Q := by dsimp only [Q]; omega
    have hQL : (encMOSBudgetQuery ⟨x.dim, x.juntaSize, x.invConf⟩).length + 1 ≤ 5 * Q := by
      have := length_encMOSBudgetQuery_le ⟨x.dim, x.juntaSize, x.invConf⟩
      dsimp only [Q] at *
      omega
    have hpowC : ((encMOSBudgetQuery ⟨x.dim, x.juntaSize, x.invConf⟩).length + 1) ^ dC ≤
        5 ^ D * Q ^ D := by
      calc _ ≤ (5 * Q) ^ dC := Nat.pow_le_pow_left hQL _
        _ = 5 ^ dC * Q ^ dC := Nat.mul_pow _ _ _
        _ ≤ 5 ^ D * Q ^ D := Nat.mul_le_mul
            (Nat.pow_le_pow_right (by decide) ((le_max_left dC dN).trans (le_max_left _ _)))
            (Nat.pow_le_pow_right hQ ((le_max_left dC dN).trans (le_max_left _ _)))
    have hpowN : ((encMOSBudgetQuery ⟨x.dim, x.juntaSize, x.invConf⟩).length + 1) ^ dN ≤
        5 ^ D * Q ^ D := by
      calc _ ≤ (5 * Q) ^ dN := Nat.pow_le_pow_left hQL _
        _ = 5 ^ dN * Q ^ dN := Nat.mul_pow _ _ _
        _ ≤ 5 ^ D * Q ^ D := Nat.mul_le_mul
            (Nat.pow_le_pow_right (by decide) ((le_max_right dC dN).trans (le_max_left _ _)))
            (Nat.pow_le_pow_right hQ ((le_max_right dC dN).trans (le_max_left _ _)))
    have h5pos : 1 ≤ 5 ^ D := Nat.one_le_pow _ _ (by decide)
    have hmul : 5 ^ D * 10 * ((encMOSUniformInput x).length + Q ^ D + 1) =
        10 * 5 ^ D * (encMOSUniformInput x).length + 10 * (5 ^ D * Q ^ D) + 10 * 5 ^ D := by ring
    dsimp only [Q] at hpowC hpowN hmul ⊢
    have hE1 : 3 * (encMOSUniformInput x).length ≤ 10 * 5 ^ D * (encMOSUniformInput x).length :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- **End-to-end native multi-tape Turing machine complexity of `mosUniformTreeNodes`**
[O'Donnell, Theorem 6.36, p. 156][ODonnell2014]: taking only `(n, k, r, rows)` (with `n, k` in
unary, `r` in binary, and no pre-supplied sample budgets), a multi-tape TM computes the heap-encoded
decision tree in time and space `O(mosUniformTime D x)`. -/
theorem computableInO_mosUniformTreeNodes :
    ∃ D : ℕ, ComputableInOWithOutput mosUniformTreeNodes encMOSUniformInput (encList encTreeEntry)
      (mosUniformTime D) (mosUniformTime D) := by
  obtain ⟨D0, hmos⟩ := computableInO_mosJuntaTreeNodes
  obtain ⟨D1, hto⟩ := computableInO_mosUniformToMOSInput
  let D := max (max D0 D1) 1
  have hcomp := hmos.comp hto
  refine ⟨D, hcomp.mono 20 (fun x => ?_) (fun x => ?_)⟩
  all_goals
    unfold mosUniformTime
    set Q := x.dim + x.juntaSize + x.invConf.size + 1
    have hQ : 1 ≤ Q := by dsimp only [Q]; omega
    have hQ1 : Q ≤ Q ^ D := Nat.le_self_pow (by omega : D ≠ 0) Q
    have hQD1 : Q ^ D1 ≤ Q ^ D :=
      Nat.pow_le_pow_right hQ ((le_max_right D0 D1).trans (le_max_left _ _))
    have hM0 : mosJuntaTime D0 (mosUniformToMOSInput x) ≤
        mosJuntaTime D (mosUniformToMOSInput x) :=
      mosJuntaTime_mono ((le_max_left D0 D1).trans (le_max_left _ _)) _
    have hrows_le : (Dense.encSystem x.rows).length ≤
        mosJuntaTime D (mosUniformToMOSInput x) := by
      have h1 : (Dense.encSystem x.rows).length ≤ (encMOSInput (mosUniformToMOSInput x)).length :=
        encMOSInput_rows_length_le (mosUniformToMOSInput x)
      have h2 : (encMOSInput (mosUniformToMOSInput x)).length ≤
          mosJuntaTime D (mosUniformToMOSInput x) := by
        unfold mosJuntaTime
        refine (Nat.le_mul_of_pos_left _
          (Nat.one_le_two_pow (n := D * ((mosUniformToMOSInput x).cfg.juntaSize + 1)))).trans ?_
        exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
      exact h1.trans h2
    have hEnc := length_encMOSUniformInput_le x
    dsimp only [Q] at hQ1 hQD1 hEnc ⊢
    omega

/-! ### Section 4: `SampleCircuitLearner` instantiation (O'Donnell Definition 3.27) -/

/-- The uniform MOS `k`-junta learner instantiated as a `SampleCircuitLearner`
[O'Donnell, Definition 3.27, p. 78; Theorem 6.36, p. 156][ODonnell2014]: deterministic (trivial
seed `Unit`), sample budget `mosBudgetTotal n k r`, returning a single-output De Morgan circuit. -/
@[expose] def mosUniformCircuitLearner (n k r : ℕ) :
    SampleCircuitLearner n (fun _ => Unit) (fun _ => mosBudgetTotal n k r) :=
  fun _ _ e => decisionTreeToCircuit (decodeHeapTree n
    (mosUniformTreeNodes ⟨n, k, r, (sampleSystem e).rows⟩) k 1)

/-- The circuit output by `mosUniformCircuitLearner` evaluates identically to `mosJuntaLearner`
instantiated with the on-machine computable budgets `mosBudgets n k r`. -/
theorem eval_mosUniformCircuitLearner (n k r : ℕ) (ε : Accuracy) (u : Unit)
    (e : PACLearning.LabeledSample (BitString n) Bool (mosBudgetTotal n k r)) (y : BitString n) :
    (mosUniformCircuitLearner n k r ε u e).eval Boolean.interpretation y 0 =
      mosJuntaLearner n k (mosBudgetM₀ k r) (mosBudgetM₁ n k r) (mosBudgetM₂ n k r)
        (mosBudgetNNode n k r) e y := by
  unfold mosUniformCircuitLearner mosUniformTreeNodes mosUniformToMOSInput mosBudgets
  rw [eval_decisionTreeToCircuit]
  exact congrFun (mosJuntaLearner_eq_decodeHeapTree_mosJuntaTreeNodes
    (n := n) (k := k) (m₀ := mosBudgetM₀ k r) (m₁ := mosBudgetM₁ n k r) (m₂ := mosBudgetM₂ n k r)
    (N_node := mosBudgetNNode n k r) e).symm y

/-- **O'Donnell Theorem 6.36 in the `SampleCircuitLearner` model (Definition 3.27)**: for any
`r ≥ 1`, `mosUniformCircuitLearner n k r` learns `juntaClass n k` **exactly** (uniform error `0`)
with failure probability at most `δ = 1 / r`. -/
theorem mosUniformCircuitLearner_learns (n k r : ℕ) (hr : 1 ≤ r) :
    (mosUniformCircuitLearner n k r).Learns (juntaClass n k) ⟨0, le_rfl, by norm_num⟩
      (1 / (r : ℝ)) := by
  obtain ⟨hm₀, hm₁, hm₂, hN_hits, hN_tail⟩ := mosBudget_bounds_valid (n := n) (k := k) hr
  have hδ : (0 : ℝ) < 1 / (r : ℝ) := by
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    positivity
  have hlearn := mosJuntaLearner_learns (n := n) (k := k) hδ hm₀ hm₁ hm₂ hN_hits hN_tail
  rw [SampleCircuitLearner.learns_iff]
  intro f hf
  have hL := hlearn f hf
  classical
  let E := Fin (mosBudgetTotal n k r) → BitString n
  have heval (u : Unit) (xs : E) :
      (fun y => (mosUniformCircuitLearner n k r ⟨0, le_rfl, by norm_num⟩ u
        (examples f xs)).eval Boolean.interpretation y 0) =
      mosJuntaLearner n k (mosBudgetM₀ k r) (mosBudgetM₁ n k r) (mosBudgetM₂ n k r)
        (mosBudgetNNode n k r) (examples f xs) :=
    funext fun y => eval_mosUniformCircuitLearner n k r ⟨0, le_rfl, by norm_num⟩ u (examples f xs) y
  have hcard : Fintype.card (Unit × E) = Fintype.card E := by simp
  have hfilt :
      (Finset.univ.filter (fun p : Unit × E =>
        (0 : ℝ) < uniformError f
          (mosJuntaLearner n k (mosBudgetM₀ k r) (mosBudgetM₁ n k r) (mosBudgetM₂ n k r)
            (mosBudgetNNode n k r) (examples f p.2)))).card =
      (Finset.univ.filter (fun xs : E =>
        (0 : ℝ) < uniformError f
          (mosJuntaLearner n k (mosBudgetM₀ k r) (mosBudgetM₁ n k r) (mosBudgetM₂ n k r)
            (mosBudgetNNode n k r) (examples f xs)))).card := by
    refine Finset.card_bij (fun p _ => p.2) (fun p hp => ?_) (fun p _ q _ hpq => ?_)
      (fun xs hxs => ⟨((), xs), ?_, rfl⟩)
    · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hp
    · rcases p with ⟨⟨⟩, p2⟩
      rcases q with ⟨⟨⟩, q2⟩
      exact Prod.ext rfl hpq
    · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hxs
  have hprob : ((PMF.uniformOfFintype (Unit × E)).toOuterMeasure
      {p | ((⟨0, le_rfl, by norm_num⟩ : Accuracy) : ℝ) <
        uniformError f (fun y =>
          (mosUniformCircuitLearner n k r ⟨0, le_rfl, by norm_num⟩ p.1
            (examples f p.2)).eval Boolean.interpretation y 0)}).toReal =
      ((Finset.univ.filter (fun p : Unit × E =>
        (0 : ℝ) < uniformError f
          (mosJuntaLearner n k (mosBudgetM₀ k r) (mosBudgetM₁ n k r) (mosBudgetM₂ n k r)
            (mosBudgetNNode n k r) (examples f p.2)))).card : ℝ) /
        (Fintype.card (Unit × E) : ℝ) := by
    have hset : {p : Unit × E | ((⟨0, le_rfl, by norm_num⟩ : Accuracy) : ℝ) <
        uniformError f (fun y =>
          (mosUniformCircuitLearner n k r ⟨0, le_rfl, by norm_num⟩ p.1
            (examples f p.2)).eval Boolean.interpretation y 0)} =
        {p : Unit × E | (0 : ℝ) < uniformError f
          (mosJuntaLearner n k (mosBudgetM₀ k r) (mosBudgetM₁ n k r) (mosBudgetM₂ n k r)
            (mosBudgetNNode n k r) (examples f p.2))} := by
      ext p
      simp only [Set.mem_ofPred_eq, heval]
    rw [hset]
    simpa [Set.mem_ofPred_eq] using
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal (α := Unit × E)
        {p | (0 : ℝ) < uniformError f
          (mosJuntaLearner n k (mosBudgetM₀ k r) (mosBudgetM₁ n k r) (mosBudgetM₂ n k r)
            (mosBudgetNNode n k r) (examples f p.2))}
  rw [hprob, hcard, hfilt]
  have hL' :
      ((Finset.univ.filter (fun xs : E =>
        (0 : ℝ) < uniformError f
          (mosJuntaLearner n k (mosBudgetM₀ k r) (mosBudgetM₁ n k r) (mosBudgetM₂ n k r)
            (mosBudgetNNode n k r) (examples f xs)))).card : ℝ) / (Fintype.card E : ℝ) ≤
      1 / (r : ℝ) := by
    rw [uniformExamples, PMF.toOuterMeasure_map_apply] at hL
    change ((PMF.uniformOfFintype E).toOuterMeasure
      ((examples f) ⁻¹' {S | (0 : ℝ) < uniformError f
        (mosJuntaLearner n k (mosBudgetM₀ k r) (mosBudgetM₁ n k r) (mosBudgetM₂ n k r)
          (mosBudgetNNode n k r) S)})).toReal ≤ 1 / (r : ℝ) at hL
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at hL
    convert hL using 2
    congr 1
  exact hL'

/-- **O'Donnell Theorem 6.36 at the book's default confidence `δ = 1 / 10`** (`r = 10`). -/
theorem mosUniformCircuitLearner_learns_default (n k : ℕ) :
    (mosUniformCircuitLearner n k 10).Learns (juntaClass n k) ⟨0, le_rfl, by norm_num⟩ := by
  have h := mosUniformCircuitLearner_learns n k 10 (by decide)
  norm_num at h
  exact h

/-! ### Section 5: Asymptotic running time `O(n ^ ((3/4) * k) * poly(n, log r))` -/

private theorem nat_size_le_two_mul {m a : ℕ} {L : ℝ} (hL : 2 ≤ L) (hm : (m : ℝ) ≤ L ^ a) :
    (m.size : ℝ) ≤ 2 * (a : ℝ) * L + 1 := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.size_zero, Nat.cast_zero]
    positivity
  · have hpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hsz1 : 1 ≤ m.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hpow : (2 : ℝ) ^ (m.size - 1) ≤ (m : ℝ) := by
      have h1 : 2 ^ (m.size - 1) ≤ m := by
        by_contra hlt
        have hlt' : m < 2 ^ (m.size - 1) := Nat.lt_of_not_ge hlt
        have hsz := Nat.size_le.mpr hlt'
        omega
      exact_mod_cast h1
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h
      linarith
    have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hstep := Real.log_le_log (by positivity) (hpow.trans hm)
    rw [Real.log_pow, Real.log_pow] at hstep
    have h1 : ((m.size - 1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ≤ (a : ℝ) * L :=
      (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)).trans
        (hstep.trans (mul_le_mul_of_nonneg_left hlogL (Nat.cast_nonneg _)))
    have hcast : ((m.size - 1 : ℕ) : ℝ) = (m.size : ℝ) - 1 := by
      rw [Nat.cast_sub hsz1, Nat.cast_one]
    rw [hcast] at h1
    linarith

private theorem mosBudget_sample_bounds {c n k r : ℕ}
    (hc : 1 ≤ c) (hn : 1 ≤ n) (hk_log : 2 ^ k ≤ n ^ c) :
    let L : ℝ := (n : ℝ) + (r.size : ℝ) + 1
    let Q : ℝ := (n : ℝ) ^ mosF2Degree k
    (mosBudgetM₀ k r : ℝ) ≤ 10 * L ^ (2 * c + 1) ∧
    (mosBudgetM₁ n k r : ℝ) ≤ 50 * L ^ (3 * c + 2) ∧
    (mosBudgetM₂ n k r : ℝ) ≤ 40 * Q * L ^ (2 * c + 1) ∧
    ((mosBudgetM₁ n k r + mosBudgetM₂ n k r : ℕ) : ℝ) + 1 ≤ 100 * Q * L ^ (3 * c + 2) ∧
    (mosBudgetNNode n k r : ℝ) ≤ 300 * Q * L ^ (4 * c + 2) := by
  intro L Q
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1_le_L : (1 : ℝ) ≤ L := by
    dsimp only [L]
    linarith [Nat.cast_nonneg (α := ℝ) r.size]
  have hn_le_L : (n : ℝ) ≤ L := by
    dsimp only [L]
    linarith [Nat.cast_nonneg (α := ℝ) r.size]
  have hrsz_le_L : (r.size : ℝ) ≤ L := by
    dsimp only [L]
    linarith
  have h2k_le_L : (2 : ℝ) ^ k ≤ L ^ c :=
    (by exact_mod_cast hk_log : (2 : ℝ) ^ k ≤ (n : ℝ) ^ c).trans
      (pow_le_pow_left₀ (by linarith) hn_le_L c)
  have hk_le_L : (k : ℝ) ≤ L ^ c :=
    (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le : (k : ℝ) ≤ (2 : ℝ) ^ k).trans h2k_le_L
  have h4k_le : (4 : ℝ) ^ k ≤ L ^ (2 * c) := by
    have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h4, mul_comm 2 c, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h2k_le_L 2
  have hQ_ge1 : (1 : ℝ) ≤ Q := one_le_pow₀ hnR
  have hLc_c1 : L ^ c ≤ L ^ (c + 1) := pow_le_pow_right₀ h1_le_L (Nat.le_succ c)
  have hL_c1 : L ≤ L ^ (c + 1) := le_self_pow₀ h1_le_L (by omega)
  have h1_c1 : (1 : ℝ) ≤ L ^ (c + 1) := one_le_pow₀ h1_le_L
  have hm₀_le : (mosBudgetM₀ k r : ℝ) ≤ 10 * L ^ (2 * c + 1) := by
    unfold mosBudgetM₀
    push_cast
    have harg : (2 : ℝ) ^ k * ((k : ℝ) + (r.size : ℝ) + 4) ≤ 6 * L ^ (2 * c + 1) := by
      calc _ ≤ L ^ c * (6 * L ^ (c + 1)) :=
            mul_le_mul h2k_le_L (by linarith) (by positivity) (by positivity)
        _ = 6 * (L ^ c * L ^ (c + 1)) := by ring
        _ = 6 * L ^ (2 * c + 1) := by rw [← pow_add, show c + (c + 1) = 2 * c + 1 by omega]
    have h1 : (1 : ℝ) ≤ L ^ (2 * c + 1) := one_le_pow₀ h1_le_L
    linarith
  have hm₁_le : (mosBudgetM₁ n k r : ℝ) ≤ 50 * L ^ (3 * c + 2) := by
    unfold mosBudgetM₁
    push_cast
    have hnsz : ((n + 1).size : ℝ) ≤ 2 * L := by
      have h1 : (n + 1).size ≤ n + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
      have h2 : ((n + 1).size : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hdeg_le : (mosDegree k : ℝ) ≤ L ^ c :=
      (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hk_le_L
    have hinner : (mosDegree k : ℝ) * ((n + 1).size : ℝ) + (k : ℝ) + (r.size : ℝ) + 5 ≤
        20 * L ^ (c + 2) := by
      have h1 : (mosDegree k : ℝ) * ((n + 1).size : ℝ) ≤ 2 * L ^ (c + 1) := by
        calc _ ≤ L ^ c * (2 * L) := mul_le_mul hdeg_le hnsz (by positivity) (by positivity)
          _ = 2 * L ^ (c + 1) := by
              rw [pow_succ]
              ring
      have h2 : L ^ (c + 1) ≤ L ^ (c + 2) := pow_le_pow_right₀ h1_le_L (by omega)
      linarith
    have harg : 2 * (4 : ℝ) ^ k *
        ((mosDegree k : ℝ) * ((n + 1).size : ℝ) + (k : ℝ) + (r.size : ℝ) + 5) ≤
        40 * L ^ (3 * c + 2) := by
      calc _ ≤ 2 * L ^ (2 * c) * (20 * L ^ (c + 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h4k_le (by norm_num)) hinner (by positivity)
              (by positivity)
        _ = 40 * L ^ (3 * c + 2) := by
            rw [show 3 * c + 2 = 2 * c + (c + 2) by omega, pow_add]
            ring
    have h1 : (1 : ℝ) ≤ L ^ (3 * c + 2) := one_le_pow₀ h1_le_L
    linarith
  have hm₂_le : (mosBudgetM₂ n k r : ℝ) ≤ 40 * Q * L ^ (2 * c + 1) := by
    unfold mosBudgetM₂
    push_cast
    have h2f : (2 : ℝ) ^ mosF2Degree k ≤ L ^ c :=
      (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _)).trans h2k_le_L
    have hQ1 : Q ≤ Q * L ^ (c + 1) := le_mul_of_one_le_right (by positivity) h1_c1
    have h6 : 6 * L ^ (c + 1) ≤ 6 * (Q * L ^ (c + 1)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hQ_ge1) (by norm_num)
    have hinner : Q + (k : ℝ) + (r.size : ℝ) + 4 ≤ 15 * Q * L ^ (c + 1) := by linarith
    have harg : 2 * (2 : ℝ) ^ mosF2Degree k * (Q + (k : ℝ) + (r.size : ℝ) + 4) ≤
        30 * Q * L ^ (2 * c + 1) := by
      calc _ ≤ 2 * L ^ c * (15 * Q * L ^ (c + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2f (by norm_num)) hinner (by positivity)
              (by positivity)
        _ = 30 * Q * L ^ (2 * c + 1) := by
            rw [show 2 * c + 1 = c + (c + 1) by omega, pow_add]
            ring
    have h1 : (1 : ℝ) ≤ Q * L ^ (2 * c + 1) :=
      one_le_mul_of_one_le_of_one_le hQ_ge1 (one_le_pow₀ h1_le_L)
    linarith
  have hMf_le : ((mosBudgetM₁ n k r + mosBudgetM₂ n k r : ℕ) : ℝ) + 1 ≤
      100 * Q * L ^ (3 * c + 2) := by
    have h1 : L ^ (2 * c + 1) ≤ L ^ (3 * c + 2) := pow_le_pow_right₀ h1_le_L (by omega)
    have h2 : (mosBudgetM₁ n k r : ℝ) ≤ 50 * Q * L ^ (3 * c + 2) :=
      hm₁_le.trans (by
        have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ L ^ (3 * c + 2)) hQ_ge1
        linarith)
    have h3 : (mosBudgetM₂ n k r : ℝ) ≤ 40 * Q * L ^ (3 * c + 2) :=
      hm₂_le.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h4 : (1 : ℝ) ≤ Q * L ^ (3 * c + 2) :=
      one_le_mul_of_one_le_of_one_le hQ_ge1 (one_le_pow₀ h1_le_L)
    push_cast
    linarith
  have hNnode_le : (mosBudgetNNode n k r : ℝ) ≤ 300 * Q * L ^ (4 * c + 2) := by
    unfold mosBudgetNNode
    have hA : ((2 * 2 ^ k * (mosBudgetM₀ k r + (mosBudgetM₁ n k r + mosBudgetM₂ n k r)) : ℕ) : ℝ) ≤
        280 * Q * L ^ (4 * c + 2) := by
      have h1 : (mosBudgetM₀ k r : ℝ) ≤ 10 * Q * L ^ (3 * c + 2) := by
        have hL1 : L ^ (2 * c + 1) ≤ L ^ (3 * c + 2) := pow_le_pow_right₀ h1_le_L (by omega)
        have hQ1 : L ^ (3 * c + 2) ≤ Q * L ^ (3 * c + 2) :=
          le_mul_of_one_le_left (by positivity) hQ_ge1
        linarith
      have hsum : (mosBudgetM₀ k r : ℝ) + ((mosBudgetM₁ n k r + mosBudgetM₂ n k r : ℕ) : ℝ) ≤
          110 * Q * L ^ (3 * c + 2) := by linarith
      have hnn : (0 : ℝ) ≤ Q * L ^ (4 * c + 2) := by positivity
      push_cast at hsum ⊢
      calc _ ≤ 2 * L ^ c * (110 * Q * L ^ (3 * c + 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2k_le_L (by norm_num)) hsum (by positivity)
              (by positivity)
        _ = 220 * Q * L ^ (4 * c + 2) := by
            rw [show 4 * c + 2 = c + (3 * c + 2) by omega, pow_add]
            ring
        _ ≤ 280 * Q * L ^ (4 * c + 2) := by linarith
    have hB : ((2 * 4 ^ k * (k + r.size + 3) : ℕ) : ℝ) ≤ 280 * Q * L ^ (4 * c + 2) := by
      push_cast
      have h1 : 2 * (4 : ℝ) ^ k * ((k : ℝ) + (r.size : ℝ) + 3) ≤ 20 * L ^ (3 * c + 1) := by
        calc _ ≤ 2 * L ^ (2 * c) * (10 * L ^ (c + 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h4k_le (by norm_num)) (by linarith)
                (by positivity) (by positivity)
          _ = 20 * L ^ (3 * c + 1) := by
              rw [show 3 * c + 1 = 2 * c + (c + 1) by omega, pow_add]
              ring
      have h2 : L ^ (3 * c + 1) ≤ Q * L ^ (4 * c + 2) :=
        (pow_le_pow_right₀ h1_le_L (by omega)).trans
          (le_mul_of_one_le_left (by positivity) hQ_ge1)
      linarith
    have h1Q : (1 : ℝ) ≤ Q * L ^ (4 * c + 2) :=
      one_le_mul_of_one_le_of_one_le hQ_ge1 (one_le_pow₀ h1_le_L)
    have hmax : (max (2 * 2 ^ k * (mosBudgetM₀ k r + (mosBudgetM₁ n k r + mosBudgetM₂ n k r)))
        (2 * 4 ^ k * (k + r.size + 3)) : ℝ) ≤ 280 * Q * L ^ (4 * c + 2) :=
      max_le (by exact_mod_cast hA) (by exact_mod_cast hB)
    push_cast at hmax ⊢
    linarith
  exact ⟨hm₀_le, hm₁_le, hm₂_le, hMf_le, hNnode_le⟩

private theorem mosBudget_size_enc_bounds {c n k r : ℕ}
    (hc : 1 ≤ c) (hn : 1 ≤ n) (hk_log : 2 ^ k ≤ n ^ c)
    (e : PACLearning.LabeledSample (BitString n) Bool (mosBudgetTotal n k r)) :
    let L : ℝ := (n : ℝ) + (r.size : ℝ) + 1
    let Q : ℝ := (n : ℝ) ^ mosF2Degree k
    let x := mosUniformToMOSInput ⟨n, k, r, (sampleSystem e).rows⟩
    let W := x.cfg.dim + x.cfg.juntaSize + x.cfg.constSamples.size + x.cfg.param.size +
      x.cfg.findSamples.size + x.nodeSamples.size + x.rows.length.size +
      Dense.maxRowWidth x.rows + 1
    let B₁ := x.cfg.param * (x.cfg.dim + 1) + (x.cfg.juntaSize + 1) * (x.cfg.dim + 1) + 1
    (x.rows.length : ℝ) + 1 ≤ 700 * Q * L ^ (5 * c + 2) ∧
    (W : ℝ) ≤ (4 * c + 20 : ℝ) * 10 * L ^ (c + 1) ∧
    (B₁ : ℝ) ≤ 120 * L ^ (3 * c + 3) ∧
    ((encMOSInput x).length : ℝ) ≤ 10000 * Q * L ^ (5 * c + 3) + 100 * (W : ℝ) := by
  intro L Q x W B₁
  obtain ⟨hm₀_le, hm₁_le, _, hMf_le, hNnode_le⟩ := mosBudget_sample_bounds (r := r) hc hn hk_log
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL_ge2 : (2 : ℝ) ≤ L := by
    dsimp only [L]
    linarith [Nat.cast_nonneg (α := ℝ) r.size]
  have hn_le_L : (n : ℝ) ≤ L := by
    dsimp only [L]
    linarith [Nat.cast_nonneg (α := ℝ) r.size]
  have h1_le_L : (1 : ℝ) ≤ L := by linarith
  have h2k_le_L : (2 : ℝ) ^ k ≤ L ^ c :=
    (by exact_mod_cast hk_log : (2 : ℝ) ^ k ≤ (n : ℝ) ^ c).trans
      (pow_le_pow_left₀ (by linarith) hn_le_L c)
  have hk_le_L : (k : ℝ) ≤ L ^ c :=
    (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le : (k : ℝ) ≤ (2 : ℝ) ^ k).trans h2k_le_L
  have h2k1_le : (2 : ℝ) ^ (k + 1) ≤ 2 * L ^ c := by
    rw [pow_succ]
    linarith
  have hQ_ge1 : (1 : ℝ) ≤ Q := one_le_pow₀ hnR
  have hrows_len_eq : x.rows.length = mosBudgetTotal n k r := by
    simp [x, mosUniformToMOSInput, sampleSystem]
  have hrows_W : Dense.maxRowWidth x.rows ≤ n := by
    refine Dense.maxRowWidth_le_of_width (n := n) fun row hrow => ?_
    simp only [x, mosUniformToMOSInput, sampleSystem, List.mem_ofFn] at hrow
    obtain ⟨j, rfl⟩ := hrow
    simp
  have hrows_len_le : (x.rows.length : ℝ) + 1 ≤ 700 * Q * L ^ (5 * c + 2) := by
    have h1 : (x.rows.length : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (mosBudgetNNode n k r : ℝ) := by
      rw [hrows_len_eq]
      unfold mosBudgetTotal
      exact_mod_cast Nat.mul_le_mul_right (mosBudgetNNode n k r) (Nat.sub_le _ _)
    have h2 : (2 : ℝ) ^ (k + 1) * (mosBudgetNNode n k r : ℝ) ≤ 600 * Q * L ^ (5 * c + 2) := by
      calc _ ≤ (2 * L ^ c) * (300 * Q * L ^ (4 * c + 2)) :=
            mul_le_mul h2k1_le hNnode_le (by positivity) (by positivity)
        _ = 600 * Q * L ^ (5 * c + 2) := by
            rw [show 5 * c + 2 = c + (4 * c + 2) by omega, pow_add]
            ring
    have h1Q : (1 : ℝ) ≤ Q * L ^ (5 * c + 2) :=
      one_le_mul_of_one_le_of_one_le hQ_ge1 (one_le_pow₀ h1_le_L)
    linarith
  have hQ_pow : Q ≤ L ^ k :=
    (pow_le_pow_left₀ (by linarith) hn_le_L _).trans
      (pow_le_pow_right₀ h1_le_L (Nat.div_le_self _ _))
  have h10L : (700 : ℝ) ≤ L ^ 10 :=
    (by norm_num : (700 : ℝ) ≤ (2 : ℝ) ^ 10).trans (pow_le_pow_left₀ (by norm_num) hL_ge2 10)
  have hpow_bnd {v a : ℕ} (hv : (v : ℝ) ≤ 700 * Q * L ^ a) :
      (v.size : ℝ) ≤ 2 * ((k + a + 10 : ℕ) : ℝ) * L + 1 :=
    nat_size_le_two_mul hL_ge2 (hv.trans (by
      calc 700 * Q * L ^ a ≤ L ^ 10 * L ^ k * L ^ a :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h10L hQ_pow (by positivity) (by positivity)) (by positivity)
        _ = L ^ (k + a + 10) := by
            rw [← pow_add, ← pow_add, show 10 + k + a = k + a + 10 by omega]))
  have hsz_rows := hpow_bnd (v := x.rows.length) (a := 5 * c + 2) (by linarith)
  have hsz_N := hpow_bnd (v := mosBudgetNNode n k r) (a := 4 * c + 2) (hNnode_le.trans (by
    linarith [show (0 : ℝ) ≤ Q * L ^ (4 * c + 2) by positivity]))
  have hsz_Mf := hpow_bnd (v := mosBudgetM₁ n k r + mosBudgetM₂ n k r) (a := 3 * c + 2) (by
    linarith [show (0 : ℝ) ≤ Q * L ^ (3 * c + 2) by positivity])
  have hsz_m₀ := nat_size_le_two_mul hL_ge2 (hm₀_le.trans (by
    calc 10 * L ^ (2 * c + 1) ≤ L ^ 10 * L ^ (2 * c + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = L ^ (2 * c + 11) := by rw [← pow_add, show 10 + (2 * c + 1) = 2 * c + 11 by omega]))
  have hsz_m₁ := nat_size_le_two_mul hL_ge2 (hm₁_le.trans (by
    calc 50 * L ^ (3 * c + 2) ≤ L ^ 10 * L ^ (3 * c + 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = L ^ (3 * c + 12) := by rw [← pow_add, show 10 + (3 * c + 2) = 3 * c + 12 by omega]))
  have hW_le : (W : ℝ) ≤ (4 * c + 20 : ℝ) * 10 * L ^ (c + 1) := by
    have hW_cast : (W : ℝ) = (n : ℝ) + (k : ℝ) + ((mosBudgetM₀ k r).size : ℝ) +
        ((mosBudgetM₁ n k r).size : ℝ) + ((mosBudgetM₁ n k r + mosBudgetM₂ n k r).size : ℝ) +
        ((mosBudgetNNode n k r).size : ℝ) + (x.rows.length.size : ℝ) +
        (Dense.maxRowWidth x.rows : ℝ) + 1 := by
      simp [W, x, mosUniformToMOSInput, mosBudgets]
    have hrW : (Dense.maxRowWidth x.rows : ℝ) ≤ L := (Nat.cast_le.mpr hrows_W).trans hn_le_L
    have hkL : (k : ℝ) * L ≤ L ^ (c + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hk_le_L (by linarith)
    have hL_le : L ≤ L ^ (c + 1) := le_self_pow₀ h1_le_L (by omega)
    have h1_le : (1 : ℝ) ≤ L ^ (c + 1) := one_le_pow₀ h1_le_L
    have hLc_le : L ^ c ≤ L ^ (c + 1) := pow_le_pow_right₀ h1_le_L (Nat.le_succ c)
    have hc1 : (c : ℝ) * L ≤ (c : ℝ) * L ^ (c + 1) :=
      mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg _)
    have hcL_nn : (0 : ℝ) ≤ (c : ℝ) * L ^ (c + 1) := by positivity
    push_cast at hsz_rows hsz_N hsz_Mf hsz_m₀ hsz_m₁
    have hr1 : (x.rows.length.size : ℝ) ≤ 2 * ((k : ℝ) * L) + 10 * ((c : ℝ) * L) + 24 * L + 1 := by
      linarith
    have hr2 : ((mosBudgetNNode n k r).size : ℝ) ≤
        2 * ((k : ℝ) * L) + 8 * ((c : ℝ) * L) + 24 * L + 1 := by linarith
    have hr3 : ((mosBudgetM₁ n k r + mosBudgetM₂ n k r).size : ℝ) ≤
        2 * ((k : ℝ) * L) + 6 * ((c : ℝ) * L) + 24 * L + 1 := by linarith
    have hr4 : ((mosBudgetM₀ k r).size : ℝ) ≤ 4 * ((c : ℝ) * L) + 22 * L + 1 := by linarith
    have hr5 : ((mosBudgetM₁ n k r).size : ℝ) ≤ 6 * ((c : ℝ) * L) + 24 * L + 1 := by linarith
    have hRHS_eq : (4 * (c : ℝ) + 20) * 10 * L ^ (c + 1) =
        40 * ((c : ℝ) * L ^ (c + 1)) + 200 * L ^ (c + 1) := by ring
    rw [hW_cast, hRHS_eq]
    linarith
  have hB1_le : (B₁ : ℝ) ≤ 120 * L ^ (3 * c + 3) := by
    have hn1 : (n : ℝ) + 1 ≤ 2 * L := by linarith
    have h1 : (mosBudgetM₁ n k r : ℝ) * ((n : ℝ) + 1) ≤ 100 * L ^ (3 * c + 3) := by
      calc _ ≤ (50 * L ^ (3 * c + 2)) * (2 * L) :=
            mul_le_mul hm₁_le hn1 (by positivity) (by positivity)
        _ = 100 * L ^ (3 * c + 3) := by
            rw [pow_succ]
            ring
    have h2 : ((k : ℝ) + 1) * ((n : ℝ) + 1) ≤ 4 * L ^ (c + 1) := by
      have hk1 : (k : ℝ) + 1 ≤ 2 * L ^ c := by
        have : (1 : ℝ) ≤ L ^ c := one_le_pow₀ h1_le_L
        linarith
      calc _ ≤ (2 * L ^ c) * (2 * L) := mul_le_mul hk1 hn1 (by positivity) (by positivity)
        _ = 4 * L ^ (c + 1) := by
            rw [pow_succ]
            ring
    have hL1 : L ^ (c + 1) ≤ L ^ (3 * c + 3) := pow_le_pow_right₀ h1_le_L (by omega)
    have h1L : (1 : ℝ) ≤ L ^ (3 * c + 3) := one_le_pow₀ h1_le_L
    have hB1_cast : (B₁ : ℝ) = (mosBudgetM₁ n k r : ℝ) * ((n : ℝ) + 1) +
        ((k : ℝ) + 1) * ((n : ℝ) + 1) + 1 := by
      simp [B₁, x, mosUniformToMOSInput, mosBudgets]
    rw [hB1_cast]
    linarith
  have hEnc_le : ((encMOSInput x).length : ℝ) ≤ 10000 * Q * L ^ (5 * c + 3) + 100 * (W : ℝ) := by
    have hnat (m : ℕ) : (encNat m).length = m.size := by
      rw [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
    have hun (m : ℕ) : (encUnary m).length = m := by simp [encUnary_apply]
    have hsys : (Dense.encSystem x.rows).length ≤ 5 * x.rows.length * (n + 1) :=
      length_encSystem_le_of_len_width le_rfl hrows_W
    have hNat_bnd : (encMOSInput x).length ≤ 100 * W + 5 * x.rows.length * (n + 1) := by
      rw [encMOSInput_apply, length_encProd, length_encProd, encJuntaConfig_apply,
        length_encProd, length_encProd, length_encProd, length_encProd,
        hnat, hun, hun, hnat, hnat, hnat]
      dsimp only [W, x, mosUniformToMOSInput, mosBudgets] at hsys ⊢
      omega
    have hsysR : (5 * (x.rows.length : ℝ) * ((n : ℝ) + 1)) ≤ 10000 * Q * L ^ (5 * c + 3) := by
      have hn1 : (n : ℝ) + 1 ≤ 2 * L := by linarith
      have hQL_nn : (0 : ℝ) ≤ Q * L ^ (5 * c + 3) := by positivity
      calc (5 : ℝ) * (x.rows.length : ℝ) * ((n : ℝ) + 1)
          ≤ 5 * (700 * Q * L ^ (5 * c + 2)) * (2 * L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hn1
              (by positivity) (by positivity)
        _ = 7000 * (Q * L ^ (5 * c + 3)) := by
            rw [pow_succ]
            ring
        _ ≤ 10000 * Q * L ^ (5 * c + 3) := by linarith
    have hcast : ((encMOSInput x).length : ℝ) ≤
        100 * (W : ℝ) + 5 * (x.rows.length : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast hNat_bnd
    linarith
  exact ⟨hrows_len_le, hW_le, hB1_le, hEnc_le⟩

private theorem mosBudget_rpow_bounds {c n k r : ℕ}
    (hn : 1 ≤ n) (hk_log : 2 ^ k ≤ n ^ c) :
    let L : ℝ := (n : ℝ) + (r.size : ℝ) + 1
    let P : ℝ := (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ))
    let Q : ℝ := (n : ℝ) ^ mosF2Degree k
    (1 : ℝ) ≤ L ∧ (n : ℝ) ≤ L ∧ (2 : ℝ) ^ (k + 1) ≤ 2 * L ^ c ∧
    (1 : ℝ) ≤ Q ∧ Q ^ 3 ≤ P ∧ Q ^ 2 ≤ P ∧ Q ≤ P ∧
    (n + 1 : ℝ) ^ mosDegree k ≤ P * L ^ (c + 1) ∧
    (n + 1 : ℝ) ^ mosF2Degree k ≤ Q * L ^ c := by
  intro L P Q
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_le_L : (n : ℝ) ≤ L := by dsimp only [L]; linarith [Nat.cast_nonneg (α := ℝ) r.size]
  have h1_le_L : (1 : ℝ) ≤ L := by linarith
  have h2k_le_L : (2 : ℝ) ^ k ≤ L ^ c :=
    (by exact_mod_cast hk_log : (2 : ℝ) ^ k ≤ (n : ℝ) ^ c).trans
      (pow_le_pow_left₀ (by linarith) hn_le_L c)
  have h2k1_le : (2 : ℝ) ^ (k + 1) ≤ 2 * L ^ c := by rw [pow_succ]; linarith
  have hn1_ratio : ((n + 1 : ℝ) / (n : ℝ)) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hpow_ratio (a : ℕ) (ha : a ≤ k) : (n + 1 : ℝ) ^ a ≤ (n : ℝ) ^ a * L ^ c := by
    have heq : (n + 1 : ℝ) ^ a = (n : ℝ) ^ a * ((n + 1 : ℝ) / (n : ℝ)) ^ a := by
      rw [← mul_pow, mul_div_cancel₀ _ (by linarith)]
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hn1_ratio a).trans
        ((pow_le_pow_right₀ (by norm_num) ha).trans h2k_le_L)) (by positivity)
  have hQ_ge1 : (1 : ℝ) ≤ Q := one_le_pow₀ hnR
  have hQ3_le_P : Q ^ 3 ≤ P := by
    rw [← pow_mul, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hnR ?_
    have hdiv : 4 * (k / 4) ≤ k := Nat.mul_div_le k 4
    have hcast : (4 : ℝ) * ((k / 4 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdiv
    dsimp only [mosF2Degree]
    push_cast
    linarith
  have hQ2_le_P : Q ^ 2 ≤ P :=
    (pow_le_pow_right₀ hQ_ge1 (by decide : 2 ≤ 3)).trans hQ3_le_P
  have hQ_le_P : Q ≤ P :=
    (le_self_pow₀ hQ_ge1 (by decide : 3 ≠ 0)).trans hQ3_le_P
  have hdeg_le : (n + 1 : ℝ) ^ mosDegree k ≤ P * L ^ (c + 1) := by
    have h1 := hpow_ratio (mosDegree k) (Nat.sub_le _ _)
    have h2 : (n : ℝ) ^ mosDegree k ≤ P * (n : ℝ) := by
      rw [← Real.rpow_natCast, show P * (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ) + 1) by
        rw [Real.rpow_add (by linarith), Real.rpow_one]]
      refine Real.rpow_le_rpow_of_exponent_le hnR ?_
      have hdiv : k ≤ 4 * (k / 4) + 3 := by omega
      have hcast : (k : ℝ) ≤ 4 * ((k / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hdiv
      have hsub : (mosDegree k : ℝ) = (k : ℝ) - ((k / 4 : ℕ) : ℝ) := by
        unfold mosDegree
        exact Nat.cast_sub (Nat.div_le_self k 4)
      linarith
    calc _ ≤ (n : ℝ) ^ mosDegree k * L ^ c := h1
      _ ≤ (P * (n : ℝ)) * L ^ c := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ (P * L) * L ^ c :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_le_L (by positivity))
            (by positivity)
      _ = P * L ^ (c + 1) := by rw [pow_succ]; ring
  exact ⟨h1_le_L, hn_le_L, h2k1_le, hQ_ge1, hQ3_le_P, hQ2_le_P, hQ_le_P, hdeg_le,
    hpow_ratio (mosF2Degree k) (Nat.div_le_self _ _)⟩

private theorem mos_bound_U {A B P1 P2 L U : ℝ} {e1 e2 : ℕ}
    (hL : 1 ≤ L) (hA : A ≤ B) (hP : P1 ≤ P2) (he : e1 ≤ e2)
    (hU : U = B * P2 * L ^ e2) (hA0 : 0 ≤ A) (hP0 : 0 ≤ P1) :
    A * P1 * L ^ e1 ≤ U := by
  have hL0 : 0 ≤ L := by linarith
  rw [hU]
  exact mul_le_mul (mul_le_mul hA hP hP0 (hA0.trans hA))
    (pow_le_pow_right₀ hL he) (pow_nonneg hL0 e1) (mul_nonneg (hA0.trans hA) (hP0.trans hP))

private theorem mosUniform_term1_bound {D c n k r : ℕ}
    (hc : 1 ≤ c) (hn : 1 ≤ n) (hk_log : 2 ^ k ≤ n ^ c)
    (e : PACLearning.LabeledSample (BitString n) Bool (mosBudgetTotal n k r)) :
    let L : ℝ := (n : ℝ) + (r.size : ℝ) + 1
    let P : ℝ := (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ))
    let x := mosUniformToMOSInput ⟨n, k, r, (sampleSystem e).rows⟩
    let W := x.cfg.dim + x.cfg.juntaSize + x.cfg.constSamples.size + x.cfg.param.size +
      x.cfg.findSamples.size + x.nodeSamples.size + x.rows.length.size +
      Dense.maxRowWidth x.rows + 1
    let K0 : ℝ := 4 * (c : ℝ) + 20
    let E := (D + 4) * (4 * c + 12) + 20
    let U : ℝ := (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) * P * L ^ E
    ((n + k + r.size + 1 : ℕ) : ℝ) ^ D ≤ U ∧
    (2 : ℝ) ^ (D * (k + 1)) * (((encMOSInput x).length : ℝ) +
      ((x.rows.length : ℝ) + 1) * (W : ℝ) ^ D) ≤ U := by
  intro L P x W K0 E U
  obtain ⟨hrows_le, hW_le, _, hEnc_le⟩ := mosBudget_size_enc_bounds hc hn hk_log e
  obtain ⟨h1_le_L, _, h2k1_le, hQ_ge1, _, _, hQ_le_P, _, _⟩ :=
    mosBudget_rpow_bounds (r := r) hn hk_log
  set Q : ℝ := (n : ℝ) ^ mosF2Degree k
  have hK0_ge1 : (1 : ℝ) ≤ K0 := by dsimp only [K0]; linarith [Nat.cast_nonneg (α := ℝ) c]
  have h10_pos : (1 : ℝ) ≤ (10 : ℝ) := by norm_num
  have hP_ge1 : (1 : ℝ) ≤ P := hQ_ge1.trans hQ_le_P
  have hW10 : (W : ℝ) ≤ 10 * K0 * L ^ (c + 1) := by dsimp only [K0] at hW_le ⊢; linarith
  have hW_pow : (W : ℝ) ^ D ≤ (10 * K0) ^ D * L ^ (D * (c + 1)) := by
    calc (W : ℝ) ^ D ≤ (10 * K0 * L ^ (c + 1)) ^ D := pow_le_pow_left₀ (by positivity) hW10 D
      _ = (10 * K0) ^ D * L ^ (D * (c + 1)) := by rw [mul_pow, ← pow_mul, mul_comm (c + 1)]
  have h2Dk : (2 : ℝ) ^ (D * (k + 1)) ≤ (2 : ℝ) ^ D * L ^ (D * c) := by
    rw [mul_comm D, pow_mul]
    calc ((2 : ℝ) ^ (k + 1)) ^ D ≤ (2 * L ^ c) ^ D := pow_le_pow_left₀ (by positivity) h2k1_le D
      _ = (2 : ℝ) ^ D * L ^ (D * c) := by rw [mul_pow, ← pow_mul, mul_comm c D]
  have hprep : ((n + k + r.size + 1 : ℕ) : ℝ) ^ D ≤ U := by
    have hk_le : (k : ℝ) ≤ L ^ c :=
      (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le : (k : ℝ) ≤ (2 : ℝ) ^ k).trans
        ((by exact_mod_cast hk_log : (2 : ℝ) ^ k ≤ (n : ℝ) ^ c).trans
          (pow_le_pow_left₀ (by positivity)
            (by dsimp only [L]; linarith [Nat.cast_nonneg (α := ℝ) r.size]) c))
    have hL_Lc : L ≤ L ^ c := le_self_pow₀ h1_le_L (by omega)
    have hsum : ((n + k + r.size + 1 : ℕ) : ℝ) ≤ 2 * L ^ c := by
      push_cast
      dsimp only [L] at hL_Lc ⊢
      linarith
    have hpow : ((n + k + r.size + 1 : ℕ) : ℝ) ^ D ≤ (2 : ℝ) ^ D * 1 * L ^ (D * c) := by
      calc _ ≤ (2 * L ^ c) ^ D := pow_le_pow_left₀ (by positivity) hsum D
        _ = (2 : ℝ) ^ D * 1 * L ^ (D * c) := by rw [mul_pow, ← pow_mul, mul_comm c D, mul_one]
    have hcoeff : (2 : ℝ) ^ D ≤ (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) :=
      ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) D).trans
        (pow_le_pow_right₀ h10_pos (by omega))).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK0_ge1))
    have hexp : D * c ≤ E := by
      have : D * c ≤ D * (4 * c + 12) := Nat.mul_le_mul_left D (by omega)
      have : (D + 4) * (4 * c + 12) = D * (4 * c + 12) + 4 * (4 * c + 12) := by ring
      dsimp only [E]; omega
    exact hpow.trans (mos_bound_U h1_le_L hcoeff hP_ge1 hexp rfl (by positivity) (by norm_num))
  have hT1 : (2 : ℝ) ^ (D * (k + 1)) * (((encMOSInput x).length : ℝ) +
      ((x.rows.length : ℝ) + 1) * (W : ℝ) ^ D) ≤ U := by
    have hinner : ((encMOSInput x).length : ℝ) + ((x.rows.length : ℝ) + 1) * (W : ℝ) ^ D ≤
        20000 * (10 : ℝ) ^ D * K0 ^ (D + 1) * Q * L ^ (D * (c + 1) + 5 * c + 3) := by
      have hW_e : 100 * (W : ℝ) ≤ 1000 * (10 : ℝ) ^ D * K0 ^ (D + 1) * Q *
          L ^ (D * (c + 1) + 5 * c + 3) := by
        have h1 : (W : ℝ) ≤ 10 * K0 ^ (D + 1) * Q * L ^ (D * (c + 1) + 5 * c + 3) := by
          have hK : K0 ≤ K0 ^ (D + 1) := le_self_pow₀ hK0_ge1 (by omega)
          have hL1 : L ^ (c + 1) ≤ L ^ (D * (c + 1) + 5 * c + 3) :=
            pow_le_pow_right₀ h1_le_L (by omega)
          calc (W : ℝ) ≤ 10 * K0 * 1 * L ^ (c + 1) := by linarith
            _ ≤ 10 * K0 ^ (D + 1) * Q * L ^ (D * (c + 1) + 5 * c + 3) :=
                mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hK (by norm_num)) hQ_ge1
                  (by norm_num) (by positivity)) hL1 (by positivity) (by positivity)
        have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ D := one_le_pow₀ h10_pos
        have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 100)
        calc 100 * (W : ℝ) ≤ 1000 * 1 * K0 ^ (D + 1) * Q * L ^ (D * (c + 1) + 5 * c + 3) := by
              linarith
          _ ≤ 1000 * (10 : ℝ) ^ D * K0 ^ (D + 1) * Q * L ^ (D * (c + 1) + 5 * c + 3) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h10 (by norm_num)) (by positivity)) (by positivity))
                (by positivity)
      have hEnc1 : 10000 * Q * L ^ (5 * c + 3) ≤ 10000 * (10 : ℝ) ^ D * K0 ^ (D + 1) * Q *
          L ^ (D * (c + 1) + 5 * c + 3) := by
        have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ D * K0 ^ (D + 1) :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ h10_pos) (one_le_pow₀ hK0_ge1)
        have h2 : L ^ (5 * c + 3) ≤ L ^ (D * (c + 1) + 5 * c + 3) :=
          pow_le_pow_right₀ h1_le_L (by omega)
        calc 10000 * Q * L ^ (5 * c + 3) = (10000 * 1) * Q * L ^ (5 * c + 3) := by ring
          _ ≤ (10000 * ((10 : ℝ) ^ D * K0 ^ (D + 1))) * Q * L ^ (D * (c + 1) + 5 * c + 3) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num))
                (by positivity)) h2 (by positivity) (by positivity)
          _ = 10000 * (10 : ℝ) ^ D * K0 ^ (D + 1) * Q * L ^ (D * (c + 1) + 5 * c + 3) := by ring
      have hRW : ((x.rows.length : ℝ) + 1) * (W : ℝ) ^ D ≤
          700 * (10 : ℝ) ^ D * K0 ^ (D + 1) * Q * L ^ (D * (c + 1) + 5 * c + 3) := by
        have hK : K0 ^ D ≤ K0 ^ (D + 1) := pow_le_pow_right₀ hK0_ge1 (Nat.le_succ D)
        have hL1 : L ^ (5 * c + 2) * L ^ (D * (c + 1)) ≤ L ^ (D * (c + 1) + 5 * c + 3) := by
          rw [← pow_add]; exact pow_le_pow_right₀ h1_le_L (by omega)
        calc _ ≤ (700 * Q * L ^ (5 * c + 2)) * ((10 * K0) ^ D * L ^ (D * (c + 1))) :=
              mul_le_mul hrows_le hW_pow (by positivity) (by positivity)
          _ = 700 * (10 : ℝ) ^ D * K0 ^ D * Q * (L ^ (5 * c + 2) * L ^ (D * (c + 1))) := by
              rw [mul_pow]; ring
          _ ≤ 700 * (10 : ℝ) ^ D * K0 ^ (D + 1) * Q * L ^ (D * (c + 1) + 5 * c + 3) :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hK (by positivity)) (by positivity))
                hL1 (by positivity) (by positivity)
      linarith
    have hcoeff : (2 : ℝ) ^ D * (20000 * (10 : ℝ) ^ D * K0 ^ (D + 1)) ≤
        (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) := by
      have h1 : (2 : ℝ) ^ D * (20000 * (10 : ℝ) ^ D) ≤ (10 : ℝ) ^ (3 * D + 8) := by
        have h210 : (2 : ℝ) ^ D ≤ (10 : ℝ) ^ D := pow_le_pow_left₀ (by norm_num) (by norm_num) D
        calc _ ≤ (10 : ℝ) ^ D * ((10 : ℝ) ^ 5 * (10 : ℝ) ^ D) :=
              mul_le_mul h210 (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
                (by positivity) (by positivity)
          _ = (10 : ℝ) ^ (2 * D + 5) := by rw [← pow_add, ← pow_add]; congr 1; omega
          _ ≤ (10 : ℝ) ^ (3 * D + 8) := pow_le_pow_right₀ h10_pos (by omega)
      calc _ = ((2 : ℝ) ^ D * (20000 * (10 : ℝ) ^ D)) * K0 ^ (D + 1) := by ring
        _ ≤ (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) :=
            mul_le_mul h1 (pow_le_pow_right₀ hK0_ge1 (by omega)) (by positivity) (by positivity)
    have hexp : D * c + (D * (c + 1) + 5 * c + 3) ≤ E := by
      have h1 : D * c + D * (c + 1) ≤ D * (4 * c + 12) := by
        have : D * c + D * (c + 1) = D * (2 * c + 1) := by ring
        rw [this]; exact Nat.mul_le_mul_left D (by omega)
      have h2 : (D + 4) * (4 * c + 12) = D * (4 * c + 12) + 4 * (4 * c + 12) := by ring
      dsimp only [E]; omega
    calc _ ≤ ((2 : ℝ) ^ D * L ^ (D * c)) *
          (20000 * (10 : ℝ) ^ D * K0 ^ (D + 1) * Q * L ^ (D * (c + 1) + 5 * c + 3)) :=
          mul_le_mul h2Dk hinner (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ D * (20000 * (10 : ℝ) ^ D * K0 ^ (D + 1))) * Q *
          L ^ (D * c + (D * (c + 1) + 5 * c + 3)) := by rw [pow_add]; ring
      _ ≤ U := mos_bound_U h1_le_L hcoeff hQ_le_P hexp rfl (by positivity) (by positivity)
  exact ⟨hprep, hT1⟩

private theorem mosUniform_term2_abc_bound {D c n k r : ℕ}
    (hc : 1 ≤ c) (hn : 1 ≤ n) (hk_log : 2 ^ k ≤ n ^ c)
    (e : PACLearning.LabeledSample (BitString n) Bool (mosBudgetTotal n k r)) :
    let L : ℝ := (n : ℝ) + (r.size : ℝ) + 1
    let P : ℝ := (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ))
    let x := mosUniformToMOSInput ⟨n, k, r, (sampleSystem e).rows⟩
    let B₁ := x.cfg.param * (x.cfg.dim + 1) + (x.cfg.juntaSize + 1) * (x.cfg.dim + 1) + 1
    let M₂R : ℝ := (n + 1 : ℝ) ^ mosF2Degree k
    let K0 : ℝ := 4 * (c : ℝ) + 20
    let U : ℝ := (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) * P * L ^ ((D + 4) * (4 * c + 12) + 20)
    (2 : ℝ) ^ (k + 1) * ((n + 1 : ℝ) ^ mosDegree k * (B₁ : ℝ) ^ D) ≤ U ∧
    (2 : ℝ) ^ (k + 1) * M₂R ^ 3 ≤ U ∧
    (2 : ℝ) ^ (k + 1) * (M₂R ^ 2 * ((x.cfg.findSamples : ℝ) + (n : ℝ) + 1)) ≤ U := by
  intro L P x B₁ M₂R K0 U
  obtain ⟨_, _, _, hMf_le, _⟩ := mosBudget_sample_bounds (r := r) hc hn hk_log
  obtain ⟨_, _, hB1_le, _⟩ := mosBudget_size_enc_bounds hc hn hk_log e
  obtain ⟨h1_le_L, hn_le_L, h2k1_le, hQ_ge1, hQ3_le_P, _, _, hdeg_le, hM₂_le⟩ :=
    mosBudget_rpow_bounds (r := r) hn hk_log
  set Q : ℝ := (n : ℝ) ^ mosF2Degree k
  have hK0_ge1 : (1 : ℝ) ≤ K0 := by
    dsimp only [K0]
    linarith [Nat.cast_nonneg (α := ℝ) c]
  have h10_pos : (1 : ℝ) ≤ (10 : ℝ) := by norm_num
  have h2_le_c : (2 : ℝ) ≤ (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) :=
    (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ 1).trans
      ((pow_le_pow_right₀ h10_pos (by omega)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK0_ge1)))
  have h204_le_c : (204 : ℝ) ≤ (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) :=
    (by norm_num : (204 : ℝ) ≤ (10 : ℝ) ^ 3).trans
      ((pow_le_pow_right₀ h10_pos (by omega)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK0_ge1)))
  have h4c : 4 * (4 * c + 12) ≤ (D + 4) * (4 * c + 12) := Nat.mul_le_mul_right _ (by omega)
  have hT2a : (2 : ℝ) ^ (k + 1) * ((n + 1 : ℝ) ^ mosDegree k * (B₁ : ℝ) ^ D) ≤ U := by
    have hB1_pow : (B₁ : ℝ) ^ D ≤ (120 : ℝ) ^ D * L ^ (D * (3 * c + 3)) := by
      calc (B₁ : ℝ) ^ D ≤ (120 * L ^ (3 * c + 3)) ^ D := pow_le_pow_left₀ (by positivity) hB1_le D
        _ = (120 : ℝ) ^ D * L ^ (D * (3 * c + 3)) := by
            rw [mul_pow, ← pow_mul, mul_comm (3 * c + 3)]
    have hcoeff : 2 * (120 : ℝ) ^ D ≤ (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) := by
      have h1 : 2 * (120 : ℝ) ^ D ≤ (10 : ℝ) ^ (3 * D + 8) := by
        have h120 : (120 : ℝ) ^ D ≤ (10 : ℝ) ^ (3 * D) := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) D
        calc 2 * (120 : ℝ) ^ D ≤ (10 : ℝ) ^ 1 * (10 : ℝ) ^ (3 * D) :=
              mul_le_mul (by norm_num) h120 (by positivity) (by positivity)
          _ = (10 : ℝ) ^ (3 * D + 1) := by rw [← pow_add, show 1 + 3 * D = 3 * D + 1 by omega]
          _ ≤ (10 : ℝ) ^ (3 * D + 8) := pow_le_pow_right₀ h10_pos (by omega)
      exact h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK0_ge1))
    have hexp : c + (c + 1) + D * (3 * c + 3) ≤ (D + 4) * (4 * c + 12) + 20 := by
      have h1 : D * (3 * c + 3) ≤ D * (4 * c + 12) := Nat.mul_le_mul_left D (by omega)
      have h2 : (D + 4) * (4 * c + 12) = D * (4 * c + 12) + 4 * (4 * c + 12) := by ring
      omega
    calc _ ≤ (2 * L ^ c) * ((P * L ^ (c + 1)) * ((120 : ℝ) ^ D * L ^ (D * (3 * c + 3)))) :=
          mul_le_mul h2k1_le (mul_le_mul hdeg_le hB1_pow (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = (2 * (120 : ℝ) ^ D) * P * L ^ (c + (c + 1) + D * (3 * c + 3)) := by
          rw [pow_add, pow_add]
          ring
      _ ≤ U := mos_bound_U h1_le_L hcoeff le_rfl hexp rfl (by positivity) (by positivity)
  have hT2b : (2 : ℝ) ^ (k + 1) * M₂R ^ 3 ≤ U := by
    have hM3 : M₂R ^ 3 ≤ Q ^ 3 * L ^ (3 * c) := by
      calc M₂R ^ 3 ≤ (Q * L ^ c) ^ 3 := pow_le_pow_left₀ (by positivity) hM₂_le 3
        _ = Q ^ 3 * (L ^ c) ^ 3 := mul_pow _ _ _
        _ = Q ^ 3 * L ^ (3 * c) := by
            congr 1
            rw [← pow_mul, mul_comm]
    calc _ ≤ (2 * L ^ c) * (Q ^ 3 * L ^ (3 * c)) :=
          mul_le_mul h2k1_le hM3 (by positivity) (by positivity)
      _ = 2 * Q ^ 3 * L ^ (c + 3 * c) := by
          rw [pow_add]
          ring
      _ ≤ U := mos_bound_U h1_le_L h2_le_c hQ3_le_P (by omega) rfl (by norm_num) (by positivity)
  have hT2c : (2 : ℝ) ^ (k + 1) * (M₂R ^ 2 * ((x.cfg.findSamples : ℝ) + (n : ℝ) + 1)) ≤ U := by
    have hM2 : M₂R ^ 2 ≤ Q ^ 2 * L ^ (2 * c) := by
      calc M₂R ^ 2 ≤ (Q * L ^ c) ^ 2 := pow_le_pow_left₀ (by positivity) hM₂_le 2
        _ = Q ^ 2 * (L ^ c) ^ 2 := mul_pow _ _ _
        _ = Q ^ 2 * L ^ (2 * c) := by
            congr 1
            rw [← pow_mul, mul_comm]
    have hMfn : (x.cfg.findSamples : ℝ) + (n : ℝ) + 1 ≤ 102 * Q * L ^ (3 * c + 2) := by
      have h1 : L ≤ Q * L ^ (3 * c + 2) :=
        (le_self_pow₀ h1_le_L (by omega)).trans (le_mul_of_one_le_left (by positivity) hQ_ge1)
      have h2 : (1 : ℝ) ≤ Q * L ^ (3 * c + 2) :=
        one_le_mul_of_one_le_of_one_le hQ_ge1 (one_le_pow₀ h1_le_L)
      have hf : (x.cfg.findSamples : ℝ) = ((mosBudgetM₁ n k r + mosBudgetM₂ n k r : ℕ) : ℝ) := by
        simp [x, mosUniformToMOSInput, mosBudgets]
      rw [hf]
      linarith
    calc _ ≤ (2 * L ^ c) * ((Q ^ 2 * L ^ (2 * c)) * (102 * Q * L ^ (3 * c + 2))) :=
          mul_le_mul h2k1_le (mul_le_mul hM2 hMfn (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = 204 * Q ^ 3 * L ^ (c + 2 * c + (3 * c + 2)) := by
          rw [pow_add, pow_add]
          ring
      _ ≤ U := mos_bound_U h1_le_L h204_le_c hQ3_le_P (by omega) rfl (by norm_num) (by positivity)
  exact ⟨hT2a, hT2b, hT2c⟩

private theorem mosUniform_term2_def_bound {D c n k r : ℕ}
    (hc : 1 ≤ c) (hn : 1 ≤ n) (hk_log : 2 ^ k ≤ n ^ c)
    (e : PACLearning.LabeledSample (BitString n) Bool (mosBudgetTotal n k r)) :
    let L : ℝ := (n : ℝ) + (r.size : ℝ) + 1
    let P : ℝ := (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ))
    let x := mosUniformToMOSInput ⟨n, k, r, (sampleSystem e).rows⟩
    let W := x.cfg.dim + x.cfg.juntaSize + x.cfg.constSamples.size + x.cfg.param.size +
      x.cfg.findSamples.size + x.nodeSamples.size + x.rows.length.size +
      Dense.maxRowWidth x.rows + 1
    let M₂R : ℝ := (n + 1 : ℝ) ^ mosF2Degree k
    let K0 : ℝ := 4 * (c : ℝ) + 20
    let U : ℝ := (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) * P * L ^ ((D + 4) * (4 * c + 12) + 20)
    (2 : ℝ) ^ (k + 1) * (M₂R * ((x.cfg.findSamples : ℝ) + 1) ^ 2) ≤ U ∧
    (2 : ℝ) ^ (k + 1) * (M₂R * ((x.cfg.findSamples : ℝ) + 1) * (W : ℝ) ^ D) ≤ U ∧
    (2 : ℝ) ^ (k + 1) * (((x.cfg.findSamples : ℝ) + 1) ^ 2 * (W : ℝ)) ≤ U := by
  intro L P x W M₂R K0 U
  obtain ⟨_, _, _, hMf_le, _⟩ := mosBudget_sample_bounds (r := r) hc hn hk_log
  obtain ⟨_, hW_le, _, _⟩ := mosBudget_size_enc_bounds hc hn hk_log e
  obtain ⟨h1_le_L, _, h2k1_le, _, hQ3_le_P, hQ2_le_P, _, _, hM₂_le⟩ :=
    mosBudget_rpow_bounds (r := r) hn hk_log
  set Q : ℝ := (n : ℝ) ^ mosF2Degree k
  have hK0_ge1 : (1 : ℝ) ≤ K0 := by dsimp only [K0]; linarith [Nat.cast_nonneg (α := ℝ) c]
  have h10_pos : (1 : ℝ) ≤ (10 : ℝ) := by norm_num
  have hMf_le' : (x.cfg.findSamples : ℝ) + 1 ≤ 100 * Q * L ^ (3 * c + 2) := by
    simpa [x, mosUniformToMOSInput, mosBudgets] using hMf_le
  have h200k_le : 200000 * K0 ≤ (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) :=
    mul_le_mul ((by norm_num : (200000 : ℝ) ≤ (10 : ℝ) ^ 6).trans
      (pow_le_pow_right₀ h10_pos (by omega)))
      (le_self_pow₀ hK0_ge1 (by omega)) (by positivity) (by positivity)
  have hW10 : (W : ℝ) ≤ 10 * K0 * L ^ (c + 1) := by dsimp only [K0] at hW_le ⊢; linarith
  have hW_pow : (W : ℝ) ^ D ≤ (10 * K0) ^ D * L ^ (D * (c + 1)) := by
    calc (W : ℝ) ^ D ≤ (10 * K0 * L ^ (c + 1)) ^ D := pow_le_pow_left₀ (by positivity) hW10 D
      _ = (10 * K0) ^ D * L ^ (D * (c + 1)) := by rw [mul_pow, ← pow_mul, mul_comm (c + 1)]
  have hMf_sq : ((x.cfg.findSamples : ℝ) + 1) ^ 2 ≤ 10000 * Q ^ 2 * L ^ (6 * c + 4) := by
    calc _ ≤ (100 * Q * L ^ (3 * c + 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hMf_le' 2
      _ = 10000 * Q ^ 2 * L ^ (6 * c + 4) := by
          rw [mul_pow, mul_pow,
            show (L ^ (3 * c + 2)) ^ 2 = L ^ (6 * c + 4) by rw [← pow_mul]; congr 1; omega]
          norm_num
  have h4c : 4 * (4 * c + 12) ≤ (D + 4) * (4 * c + 12) := Nat.mul_le_mul_right _ (by omega)
  have hT2d : (2 : ℝ) ^ (k + 1) * (M₂R * ((x.cfg.findSamples : ℝ) + 1) ^ 2) ≤ U := by
    calc _ ≤ (2 * L ^ c) * ((Q * L ^ c) * (10000 * Q ^ 2 * L ^ (6 * c + 4))) :=
          mul_le_mul h2k1_le (mul_le_mul hM₂_le hMf_sq (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = 20000 * Q ^ 3 * L ^ (c + c + (6 * c + 4)) := by rw [pow_add, pow_add]; ring
      _ ≤ U := mos_bound_U h1_le_L (by linarith) hQ3_le_P (by omega) rfl (by norm_num)
          (by positivity)
  have hT2e : (2 : ℝ) ^ (k + 1) * (M₂R * ((x.cfg.findSamples : ℝ) + 1) * (W : ℝ) ^ D) ≤ U := by
    have hcoeff : (200 : ℝ) * (10 : ℝ) ^ D * K0 ^ D ≤ (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) := by
      have h1 : (200 : ℝ) * (10 : ℝ) ^ D ≤ (10 : ℝ) ^ (3 * D + 8) := by
        calc _ ≤ (10 : ℝ) ^ 3 * (10 : ℝ) ^ D :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (10 : ℝ) ^ (D + 3) := by rw [← pow_add]; congr 1; omega
          _ ≤ (10 : ℝ) ^ (3 * D + 8) := pow_le_pow_right₀ h10_pos (by omega)
      exact mul_le_mul h1 (pow_le_pow_right₀ hK0_ge1 (by omega)) (by positivity) (by positivity)
    have hexp : c + c + (3 * c + 2) + D * (c + 1) ≤ (D + 4) * (4 * c + 12) + 20 := by
      have h1 : D * (c + 1) ≤ D * (4 * c + 12) := Nat.mul_le_mul_left D (by omega)
      have h2 : (D + 4) * (4 * c + 12) = D * (4 * c + 12) + 4 * (4 * c + 12) := by ring
      omega
    calc _ ≤ (2 * L ^ c) *
            ((Q * L ^ c) * (100 * Q * L ^ (3 * c + 2)) * ((10 * K0) ^ D * L ^ (D * (c + 1)))) :=
          mul_le_mul h2k1_le
            (mul_le_mul (mul_le_mul hM₂_le hMf_le' (by positivity) (by positivity)) hW_pow
              (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = (200 * (10 : ℝ) ^ D * K0 ^ D) * Q ^ 2 * L ^ (c + c + (3 * c + 2) + D * (c + 1)) := by
          rw [mul_pow, pow_add, pow_add, pow_add]; ring
      _ ≤ U := mos_bound_U h1_le_L hcoeff hQ2_le_P hexp rfl (by positivity) (by positivity)
  have hT2f : (2 : ℝ) ^ (k + 1) * (((x.cfg.findSamples : ℝ) + 1) ^ 2 * (W : ℝ)) ≤ U := by
    calc _ ≤ (2 * L ^ c) * ((10000 * Q ^ 2 * L ^ (6 * c + 4)) * (10 * K0 * L ^ (c + 1))) :=
          mul_le_mul h2k1_le (mul_le_mul hMf_sq hW10 (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = (200000 * K0) * Q ^ 2 * L ^ (c + (6 * c + 4) + (c + 1)) := by
          rw [pow_add, pow_add]; ring
      _ ≤ U := mos_bound_U h1_le_L h200k_le hQ2_le_P (by omega) rfl (by positivity) (by positivity)
  exact ⟨hT2d, hT2e, hT2f⟩

private theorem mosJuntaTime_cast (D : ℕ) (m : MOSInput) :
    let W := m.cfg.dim + m.cfg.juntaSize + m.cfg.constSamples.size + m.cfg.param.size +
      m.cfg.findSamples.size + m.nodeSamples.size + m.rows.length.size +
      Dense.maxRowWidth m.rows + 1
    let B₁ := m.cfg.param * (m.cfg.dim + 1) + (m.cfg.juntaSize + 1) * (m.cfg.dim + 1) + 1
    let M₂R : ℝ := (m.cfg.dim + 1 : ℝ) ^ mosF2Degree m.cfg.juntaSize
    (mosJuntaTime D m : ℝ) =
      (2 : ℝ) ^ (D * (m.cfg.juntaSize + 1)) * (((encMOSInput m).length : ℝ) +
        ((m.rows.length : ℝ) + 1) * (W : ℝ) ^ D) +
      (2 : ℝ) ^ (m.cfg.juntaSize + 1) *
        ((m.cfg.dim + 1 : ℝ) ^ mosDegree m.cfg.juntaSize * (B₁ : ℝ) ^ D) +
      (2 : ℝ) ^ (m.cfg.juntaSize + 1) * M₂R ^ 3 +
      (2 : ℝ) ^ (m.cfg.juntaSize + 1) *
        (M₂R ^ 2 * ((m.cfg.findSamples : ℝ) + (m.cfg.dim : ℝ) + 1)) +
      (2 : ℝ) ^ (m.cfg.juntaSize + 1) * (M₂R * ((m.cfg.findSamples : ℝ) + 1) ^ 2) +
      (2 : ℝ) ^ (m.cfg.juntaSize + 1) * (M₂R * ((m.cfg.findSamples : ℝ) + 1) * (W : ℝ) ^ D) +
      (2 : ℝ) ^ (m.cfg.juntaSize + 1) * (((m.cfg.findSamples : ℝ) + 1) ^ 2 * (W : ℝ)) := by
  intro W B₁ M₂R
  unfold mosJuntaTime
  change ((2 ^ (D * (m.cfg.juntaSize + 1)) *
      ((encMOSInput m).length + (m.rows.length + 1) * W ^ D) +
    2 ^ (m.cfg.juntaSize + 1) *
      ((m.cfg.dim + 1) ^ mosDegree m.cfg.juntaSize * B₁ ^ D +
       ((m.cfg.dim + 1) ^ mosF2Degree m.cfg.juntaSize) ^ 3 +
       ((m.cfg.dim + 1) ^ mosF2Degree m.cfg.juntaSize) ^ 2 * (m.cfg.findSamples + m.cfg.dim + 1) +
       ((m.cfg.dim + 1) ^ mosF2Degree m.cfg.juntaSize) * (m.cfg.findSamples + 1) ^ 2 +
       ((m.cfg.dim + 1) ^ mosF2Degree m.cfg.juntaSize) * (m.cfg.findSamples + 1) * W ^ D +
       (m.cfg.findSamples + 1) ^ 2 * W) : ℕ) : ℝ) = _
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  dsimp only [M₂R]
  ring

/-- **Asymptotic running time of the uniform MOS algorithm**
[O'Donnell, Theorem 6.36, p. 156][ODonnell2014]: for any fixed `c ≥ 1` (`k ≤ c log₂ n`, i.e.,
`2 ^ k ≤ n ^ c`) and machine-degree parameter `D`, there exist constants `C, E : ℕ` such that for
all `n ≥ 1`, `k` with `2 ^ k ≤ n ^ c`, `r ≥ 1` (`δ = 1 / r`), and every sample `e` of size
`mosBudgetTotal n k r`, `mosUniformTime D` is at most
`C * n ^ ((3/4) * k) * (n + r.size + 1) ^ E` (where `r.size = ⌊log₂ r⌋ + 1`). -/
theorem mosUniformTime_le_of_log_bound (D c : ℕ) (hc : 1 ≤ c) :
    ∃ C E : ℕ, ∀ (n k r : ℕ),
      1 ≤ n → 2 ^ k ≤ n ^ c → 1 ≤ r →
      ∀ (e : PACLearning.LabeledSample (BitString n) Bool (mosBudgetTotal n k r)),
        (mosUniformTime D ⟨n, k, r, (sampleSystem e).rows⟩ : ℝ) ≤
          (C : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ)) *
            ((n : ℝ) + (r.size : ℝ) + 1) ^ E := by
  let E := (D + 4) * (4 * c + 12) + 20
  refine ⟨10 ^ (3 * D + 10) * (4 * c + 20) ^ (D + 4), E, fun n k r hn hk_log _ e => ?_⟩
  set L : ℝ := (n : ℝ) + (r.size : ℝ) + 1
  set P : ℝ := (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ))
  set x := mosUniformToMOSInput ⟨n, k, r, (sampleSystem e).rows⟩
  set K0 : ℝ := 4 * (c : ℝ) + 20
  set U : ℝ := (10 : ℝ) ^ (3 * D + 8) * K0 ^ (D + 4) * P * L ^ E
  have hU_nn : 0 ≤ U := by positivity
  obtain ⟨hPrep, hT1⟩ := mosUniform_term1_bound (D := D) hc hn hk_log e
  obtain ⟨hT2a, hT2b, hT2c⟩ := mosUniform_term2_abc_bound (D := D) hc hn hk_log e
  obtain ⟨hT2d, hT2e, hT2f⟩ := mosUniform_term2_def_bound (D := D) hc hn hk_log e
  have hcast_u : (mosUniformTime D ⟨n, k, r, (sampleSystem e).rows⟩ : ℝ) =
      ((n + k + r.size + 1 : ℕ) : ℝ) ^ D + (mosJuntaTime D x : ℝ) := by
    unfold mosUniformTime
    push_cast
    rfl
  have hcast_m := mosJuntaTime_cast D x
  have hRHS : (((10 ^ (3 * D + 10) * (4 * c + 20) ^ (D + 4) : ℕ) : ℝ) * P * L ^ E) = 100 * U := by
    dsimp only [U]
    have hcastC : ((10 ^ (3 * D + 10) * (4 * c + 20) ^ (D + 4) : ℕ) : ℝ) =
        (10 : ℝ) ^ (3 * D + 10) * K0 ^ (D + 4) := by dsimp only [K0]; push_cast; rfl
    have h10 : (10 : ℝ) ^ (3 * D + 10) = 100 * (10 : ℝ) ^ (3 * D + 8) := by
      rw [show 3 * D + 10 = (3 * D + 8) + 2 by omega, pow_add]
      norm_num
      rw [mul_comm]
    rw [hcastC, h10]
    simp only [mul_assoc]
  have hsum8 (t0 t1 t2a t2b t2c t2d t2e t2f u : ℝ) (hu : 0 ≤ u)
      (h0 : t0 ≤ u) (h1 : t1 ≤ u) (h2 : t2a ≤ u) (h3 : t2b ≤ u)
      (h4 : t2c ≤ u) (h5 : t2d ≤ u) (h6 : t2e ≤ u) (h7 : t2f ≤ u) :
      t0 + (t1 + t2a + t2b + t2c + t2d + t2e + t2f) ≤ 100 * u := by linarith
  rw [hcast_u, hcast_m, hRHS]
  exact hsum8 _ _ _ _ _ _ _ _ _ hU_nn hPrep hT1 hT2a hT2b hT2c hT2d hT2e hT2f

/-- **Asymptotic running time at O'Donnell's default confidence `δ = 1 / 10`** (`r = 10`):
`O(n ^ ((3/4) * k) * poly(n))` whenever `2 ^ k ≤ n ^ c`. -/
theorem mosUniformTime_le_default (D c : ℕ) (hc : 1 ≤ c) :
    ∃ C E : ℕ, ∀ (n k : ℕ),
      1 ≤ n → 2 ^ k ≤ n ^ c →
      ∀ (e : PACLearning.LabeledSample (BitString n) Bool (mosBudgetTotal n k 10)),
        (mosUniformTime D ⟨n, k, 10, (sampleSystem e).rows⟩ : ℝ) ≤
          (C : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ)) * ((n : ℝ) + 1) ^ E := by
  obtain ⟨C, E, hbound⟩ := mosUniformTime_le_of_log_bound D c hc
  refine ⟨C * 5 ^ E, E, fun n k hn hk e => ?_⟩
  have h := hbound n k 10 hn hk (by decide) e
  have hsz : ((10 : ℕ).size : ℝ) = 4 := by
    norm_num [show (10 : ℕ).size = 4 by decide]
  have hbase : (n : ℝ) + ((10 : ℕ).size : ℝ) + 1 ≤ 5 * ((n : ℝ) + 1) := by
    rw [hsz]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow : ((n : ℝ) + ((10 : ℕ).size : ℝ) + 1) ^ E ≤ (5 : ℝ) ^ E * ((n : ℝ) + 1) ^ E := by
    calc _ ≤ (5 * ((n : ℝ) + 1)) ^ E := pow_le_pow_left₀ (by positivity) hbase E
      _ = (5 : ℝ) ^ E * ((n : ℝ) + 1) ^ E := mul_pow _ _ _
  calc _ ≤ (C : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ)) *
          ((n : ℝ) + ((10 : ℕ).size : ℝ) + 1) ^ E := h
    _ ≤ (C : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ)) * ((5 : ℝ) ^ E * ((n : ℝ) + 1) ^ E) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((C * 5 ^ E : ℕ) : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ)) * ((n : ℝ) + 1) ^ E := by
        push_cast; ring

end Cslib.MachineLearning.UniformLearning
