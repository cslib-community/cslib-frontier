/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.DyadicCode
public import CslibFrontier.Computability.Circuit.Quantum.QFT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PolyTime.GaussianTreeAngles
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Probability.Gaussian.Discrete

import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Probability.Gaussian.CenteredTail
import CslibFrontier.Foundations.Probability.Gaussian.Int
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Coherent 1-D discrete Gaussian quantum state preparation over dyadic gates

This module is a finite-parameter intermediate step toward `#1213` (`ROADMAP.md` line 45,
Regev's quantum worst-case to average-case lattice reduction after `[Regev2009]`), not a
registered cited result in `CslibFrontierResults/`. It implements coherent 1-D Grover–Rudolph
binary-tree discrete Gaussian state preparation over the unbounded-precision dyadic gate set
`Cslib.Quantum.DyadicGateCode` (`CslibFrontier/Computability/Circuit/Quantum/DyadicCode.lean`),
composed from three layers:

1. **Controlled and register-controlled dyadic `R_y` rotations:**
   `Cslib.Quantum.ctrlRotYCodes` realizes `Λ(R_y(2π · num / 2^logDen))` in four exact dyadic gates
   (`R_y(θ/2) · CNOT · R_y(-θ/2) · CNOT`, using denominator exponent `logDen + 1`), and
   `Cslib.Quantum.regCtrlRotYCodes` chains `k` controlled rotations on a `k`-qubit LSB-first angle
   register (`4 * k` gates) to apply `R_y(2π · val / 2^logDen)` coherently
   (`eval_regCtrlRotYCodes_ket`).
2. **Generic coherent `d`-level Grover–Rudolph state preparation:**
   Given per-level clean-ancilla reversible XOR oracles (`Cslib.Quantum.groverRudolphCodes`),
   level `j` computes the `k`-bit branching angle into the angle register, applies
   `regCtrlRotYCodes` onto qubit `j`, and uncomputes the angle register cleanly back to `|0⟩`,
   producing the exact branching-tree superposition `branchingTreeAmp` (`run_groverRudolphCodes`)
   with a general `L²` tree-perturbation bound (`norm_branchingTreeState_sub_le`).
3. **Uniform polynomial-time 1-D discrete Gaussian instantiation:**
   Instantiating the per-level oracles with `Cslib.GaussianTreeAngles.gaussianTreeAngle` via
   parameterized Bennett reversible XOR compilation (`exists_reversibleXorFamily_param`, after
   `[Bennett1973]`) yields a polynomial-time uniform `DyadicGateCode` circuit family
   (`exists_gaussianStatePrepFamily`) preparing the normalized truncated 1-D centered discrete
   Gaussian state `truncatedGaussianState` on `[-2^(d-1), 2^(d-1))` with certified `L²` amplitude
   error `≤ gaussianStatePrepError inst` (`norm_gaussianTreeState_sub_le`) and an `s`-independent
   upper bound `gaussianStatePrepError_le_of_clipRadius_le` when
   `gaussianClipRadius inst.sSq inst.tail ≤ 2^(d-1)` (remaining polynomial in `log s` even for
   exponentially large `s = √sSq`).

**Scope.** Circuits are constructed over the unbounded-precision dyadic gate set `DyadicGateCode`,
not compiled or approximated into a finite universal gate set (such as `{H, NOT, CNOT, Toffoli}`
or `Clifford + T`). This module prepares a finite-parameter 1-D truncated discrete Gaussian state
only; `n`-dimensional lattice/coset state preparation, QFT/BDD-to-DGS quantum steps, and
asymptotic `GapSVP`/`SIVP` reductions remain open in `#1213`.

## Main definitions

* `Cslib.Quantum.ctrlRotYCodes`, `Cslib.Quantum.regCtrlRotYCodes`: exact 4-gate controlled and
  `4 * k`-gate register-controlled dyadic `R_y` circuits over `DyadicGateCode`.
* `Cslib.Quantum.groverRudolphLevelCodes`, `Cslib.Quantum.groverRudolphCodes`,
  `Cslib.Quantum.branchingTreeAmp`: coherent `d`-level Grover–Rudolph binary-tree circuits and
  branching-tree amplitudes.
* `Cslib.Quantum.dyadicInt`, `Cslib.Quantum.gaussianRootMass`,
  `Cslib.Quantum.truncatedGaussianState`: big-endian integer decoding on `[-2^(d-1), 2^(d-1))`,
  root interval Gaussian mass, and the normalized truncated 1-D centered discrete Gaussian state.
* `Cslib.Quantum.GaussianStatePrepInstance`, `Cslib.Quantum.encGaussianStatePrepInstance`,
  `Cslib.Quantum.gaussianLevelAngleBits`, `Cslib.Quantum.gaussianStatePrepError`: classical
  parameter record, framing encoding, bit-level angle oracle, and explicit `L²` error bound.

## Main results

* `Cslib.Quantum.wellFormed_ctrlRotYCodes`, `Cslib.Quantum.eval_ctrlRotYCodes_ket`,
  `Cslib.Quantum.computableInPolyTime_ctrlRotYCodes`: correctness and uniformity of controlled
  dyadic `R_y`.
* `Cslib.Quantum.wellFormed_regCtrlRotYCodes`, `Cslib.Quantum.eval_regCtrlRotYCodes_ket`,
  `Cslib.Quantum.computableInPolyTime_regCtrlRotYCodes`: correctness and uniformity of
  register-controlled dyadic `R_y`.
* `Cslib.Quantum.wellFormed_groverRudolphCodes`, `Cslib.Quantum.length_groverRudolphCodes`,
  `Cslib.Quantum.eval_groverRudolphLevel_ket`, `Cslib.Quantum.run_groverRudolphCodes`,
  `Cslib.Quantum.norm_branchingTreeState_sub_le`: exact per-level and full coherent output states,
  gate count, and `L²` perturbation bound for Grover–Rudolph trees.
* `Cslib.Quantum.norm_truncatedGaussianState`,
  `Cslib.Quantum.measureProb_truncatedGaussianState_eq`,
  `Cslib.Quantum.norm_gaussianTreeState_sub_le`,
  `Cslib.Quantum.gaussianStatePrepError_le_of_clipRadius_le`,
  `Cslib.Quantum.exists_gaussianStatePrepFamily`: unit norm, discrete Gaussian measurement law,
  certified `L²` accuracy, width-independent error bound, and uniform polynomial-time 1-D
  discrete Gaussian state preparation over `DyadicGateCode`.

## References

* [C. H. Bennett, *Logical Reversibility of Computation*][Bennett1973]
* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010]
* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
-/

public section

namespace Cslib.Quantum

open _root_.Matrix Finset Turing.MultiTapeTM
open Cslib.GaussianTreeAngles Cslib.GaussianWeight Cslib.FixedPointTrig
open scoped GaussianTreeInput

/-! ### 1. Controlled and register-controlled dyadic `R_y` rotations -/

/-- Exact 4-gate controlled dyadic `R_y(2π · num / 2^logDen)` circuit over `DyadicGateCode` on
control qubit `c` and target qubit `t`, realized via
`R_y(θ/2) · CNOT(c, t) · R_y(-θ/2) · CNOT(c, t)` (applied first to last). -/
def ctrlRotYCodes (c t : ℕ) (num : ℤ) (logDen : ℕ) : List DyadicGateCode :=
  [.rotY t num (logDen + 1),
   .base ⟨false, ⟨false, t, [c]⟩⟩,
   .rotY t (-num) (logDen + 1),
   .base ⟨false, ⟨false, t, [c]⟩⟩]

/-- `ctrlRotYCodes` always emits exactly four dyadic gate codes. -/
@[simp] theorem length_ctrlRotYCodes (c t : ℕ) (num : ℤ) (logDen : ℕ) :
    (ctrlRotYCodes c t num logDen).length = 4 := by
  simp [ctrlRotYCodes]

/-- Every gate in `ctrlRotYCodes c t num logDen` is well formed on `W` qubits when `c, t < W`
are distinct. -/
theorem wellFormed_ctrlRotYCodes {W c t : ℕ} {num : ℤ} {logDen : ℕ}
    (hc : c < W) (ht : t < W) (hne : c ≠ t) :
    ∀ g ∈ ctrlRotYCodes c t num logDen, g.WellFormed W := by
  intro g hg
  simp only [ctrlRotYCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact ht
  · exact GateCode.wellFormed_cnot ht hc hne.symm
  · exact ht
  · exact GateCode.wellFormed_cnot ht hc hne.symm

/-- `ctrlRotYCodes` is computable in polynomial time in unary wires, binary numerator, and unary
precision exponent. -/
@[fun_prop]
theorem computableInPolyTime_ctrlRotYCodes {γ : Type} {enc : γ ↪ List Bool}
    {c t logDen : γ → ℕ} {num : γ → ℤ}
    (hc : ComputableInPolyTime c enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hnum : ComputableInPolyTime num enc encIntBin)
    (hlog : ComputableInPolyTime logDen enc encUnary) :
    ComputableInPolyTime (fun a => ctrlRotYCodes (c a) (t a) (num a) (logDen a))
      enc (encList encDyadicGateCode) := by
  have hneg : ComputableInPolyTime (fun a => -num a) enc encIntBin :=
    ComputableInPolyTime.intBin_neg.comp hnum
  polytime [ctrlRotYCodes]

private theorem eval_place_wire1_ket {W : ℕ} (t : Fin W) (U : Gate 1) (x : Fin W → Bool) :
    (PlacedGate.mk 1 U (wire1 t)).eval (ket x) =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => false) (fun _ => x t) •
        ket (Function.update x t false) +
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => true) (fun _ => x t) •
        ket (Function.update x t true) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply, ket_apply, ket_apply,
    smul_eq_mul, smul_eq_mul]
  by_cases hoff : ∀ j, (¬∃ i, wire1 t i = j) → y j = x j
  · have hy_eq : y = Function.update x t (y t) := by
      funext j
      by_cases hj : j = t
      · subst hj
        simp
      · rw [Function.update_of_ne hj]
        have hw (i : Fin 1) : wire1 t i = t := rfl
        exact hoff j fun ⟨i, hi⟩ => hj (hw i ▸ hi.symm)
    rw [ite_eq_left hoff, show y ∘ wire1 t = fun _ => y t from rfl,
      show x ∘ wire1 t = fun _ => x t from rfl]
    have hne (b : Bool) (hb : y t ≠ b) : y ≠ Function.update x t b := fun h =>
      hb (by simpa using congrFun h t)
    cases hyt : y t
    · rw [ite_eq_left (hy_eq.trans (by rw [hyt])), ite_eq_right (hne true (by simp [hyt]))]
      simp
    · rw [ite_eq_right (hne false (by simp [hyt])), ite_eq_left (hy_eq.trans (by rw [hyt]))]
      simp
  · rw [ite_eq_right hoff]
    have hne (b : Bool) : y ≠ Function.update x t b := fun h => hoff fun j hj => by
      have hjt : j ≠ t := fun hjt => hj ⟨0, hjt.symm⟩
      rw [h, Function.update_of_ne hjt]
    rw [ite_eq_right (hne false), ite_eq_right (hne true)]
    simp

private theorem eval_rotY_wire1_ket_false {W : ℕ} (t : Fin W) (θ : ℝ)
    {x : Fin W → Bool} (hxt : x t = false) :
    (PlacedGate.mk 1 (Synthesis.rotY θ) (wire1 t)).eval (ket x) =
      (Real.cos (θ / 2) : ℂ) • ket x +
        (Real.sin (θ / 2) : ℂ) • ket (Function.update x t true) := by
  rw [eval_place_wire1_ket]
  have hupd : Function.update x t false = x := by
    funext j
    by_cases hj : j = t
    · subst hj
      simp [hxt]
    · simp [hj]
  simp [Synthesis.rotY_apply, hxt, hupd]

/-- Single-qubit Pauli conjugation identity `X · R_y(-θ) · X = R_y(θ)` (after
`[NielsenChuang2010]`). -/
private theorem not_mul_rotY_neg_mul_not (θ : ℝ) :
    Gate.not * Synthesis.rotY (-θ) * Gate.not = Synthesis.rotY θ := by
  have hnot (a b : Fin 1 → Bool) :
      (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
        if a 0 = !b 0 then 1 else 0 := by
    unfold Gate.not Gate.ofInvolutive
    rw [Gate.ofPerm_apply]
    refine if_congr ⟨fun h => congrFun h 0, fun h => funext fun i => ?_⟩ rfl rfl
    rw [Fin.eq_zero i]
    exact h
  have hmul (A B : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (y x : Fin 1 → Bool) :
      (A * B) y x = A y (fun _ => true) * B (fun _ => true) x +
        A y (fun _ => false) * B (fun _ => false) x := by
    rw [Matrix.mul_apply, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
    rfl
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, hmul, hnot, Synthesis.rotY_apply, neg_div,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  cases y 0 <;> cases x 0 <;> simp

private theorem eval_not_wire1_ket {W : ℕ} (t : Fin W) (x : Fin W → Bool) :
    (PlacedGate.mk 1 Gate.not (wire1 t)).eval (ket x) = ket (Function.update x t (!x t)) := by
  unfold Gate.not Gate.ofInvolutive
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hj : j = t
  · subst hj
    rw [Function.update_self]
    exact splitEquiv_symm_apply_wire (wire1 j) _ _ 0
  · have hnot : ¬∃ i, wire1 t i = j := fun ⟨i, hi⟩ => by
      have hw : wire1 t i = t := rfl
      exact hj (hw ▸ hi).symm
    rw [Function.update_of_ne hj, splitEquiv_symm_apply_of_not _ _ _ j hnot]
    rfl

private theorem eval_place_wire1_comp {W : ℕ} (t : Fin W) (V U : Gate 1) (ψ : Qubits W) :
    (PlacedGate.mk 1 V (wire1 t)).eval ((PlacedGate.mk 1 U (wire1 t)).eval ψ) =
      (PlacedGate.mk 1 (V * U) (wire1 t)).eval ψ := by
  simp only [PlacedGate.eval, PlacedGate.matrix, ← unitaryEquiv_mul, ← map_mul]

/-- Exact ket action of a single CNOT `DyadicGateCode` on control `c` and target `t`. -/
private theorem eval_dyadic_cnot_ket {W c t : ℕ} (hc : c < W) (ht : t < W) (hne : c ≠ t)
    (x : Fin W → Bool) :
    Circuit.eval (Circuit.ofDyadicCodes W [.base ⟨false, ⟨false, t, [c]⟩⟩]) (ket x) =
      if x ⟨c, hc⟩ then ket (Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩)) else ket x := by
  have hcls : GateCode.IsClassical W [⟨false, t, [c]⟩] :=
    GateCode.IsClassical.cons.mpr
      ⟨⟨rfl, GateCode.wellFormed_cnot ht hc hne.symm⟩, fun _ h => by simp at h⟩
  rw [show ([DyadicGateCode.base ⟨false, ⟨false, t, [c]⟩⟩] : List DyadicGateCode) =
      ([⟨false, t, [c]⟩] : List GateCode).map (fun g => DyadicGateCode.base ⟨false, g⟩) from rfl,
    Circuit.ofDyadicCodes_map_gateCode, Circuit.eval_ofCodes_ket hcls]
  simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.classicalStep, ht,
    ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true, readBit_of_lt _ hc]
  cases x ⟨c, hc⟩
  · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext j
    by_cases hj : j = ⟨t, ht⟩
    · subst hj
      simp
    · simp [hj]
  · simp

/-- **Exact ket action of `ctrlRotYCodes`**: leaves `|x⟩` fixed when control qubit `c` is `false`,
and applies `R_y(2π · num / 2^logDen)` on target qubit `t` when `c` is `true`. -/
theorem eval_ctrlRotYCodes_ket {W c t : ℕ} {num : ℤ} {logDen : ℕ}
    (hc : c < W) (ht : t < W) (hne : c ≠ t) (x : Fin W → Bool) :
    Circuit.eval (Circuit.ofDyadicCodes W (ctrlRotYCodes c t num logDen)) (ket x) =
      if x ⟨c, hc⟩ then
        (PlacedGate.mk 1 (Synthesis.rotY (dyadicAngle num logDen)) (wire1 ⟨t, ht⟩)).eval (ket x)
      else ket x := by
  set t' : Fin W := ⟨t, ht⟩
  set c' : Fin W := ⟨c, hc⟩
  set α : ℝ := dyadicAngle num (logDen + 1)
  have hct : c' ≠ t' := Fin.ne_of_val_ne hne
  have hwf1 : DyadicGateCode.WellFormed W (.rotY t num (logDen + 1)) := ht
  have hwf3 : DyadicGateCode.WellFormed W (.rotY t (-num) (logDen + 1)) := ht
  have hpg1 : DyadicGateCode.toPlacedGate W (.rotY t num (logDen + 1)) hwf1 =
      ⟨1, Synthesis.rotY α, wire1 t'⟩ := by
    simp [DyadicGateCode.toPlacedGate, DyadicGateCode.toPlacedGate?, α, t']
  have hpg3 : DyadicGateCode.toPlacedGate W (.rotY t (-num) (logDen + 1)) hwf3 =
      ⟨1, Synthesis.rotY (-α), wire1 t'⟩ := by
    simp [DyadicGateCode.toPlacedGate, DyadicGateCode.toPlacedGate?, α, t']
  have hstep (U : Gate 1) :
      Circuit.eval (Circuit.ofDyadicCodes W [.base ⟨false, ⟨false, t, [c]⟩⟩])
        ((PlacedGate.mk 1 U (wire1 t')).eval (ket x)) =
      if x c' then (PlacedGate.mk 1 (Gate.not * U) (wire1 t')).eval (ket x)
      else (PlacedGate.mk 1 U (wire1 t')).eval (ket x) := by
    rw [eval_place_wire1_ket, map_add, map_smul, map_smul, eval_dyadic_cnot_ket hc ht hne,
      eval_dyadic_cnot_ket hc ht hne, show (⟨c, hc⟩ : Fin W) = c' from rfl,
      show (⟨t, ht⟩ : Fin W) = t' from rfl, Function.update_of_ne hct, Function.update_of_ne hct]
    cases x c'
    · simp only [Bool.false_eq_true, ↓reduceIte, ← eval_place_wire1_ket]
    · simp only [↓reduceIte]
      rw [← eval_not_wire1_ket t', ← eval_not_wire1_ket t', ← map_smul, ← map_smul, ← map_add,
        ← eval_place_wire1_ket, eval_place_wire1_comp]
  have hdecomp : ctrlRotYCodes c t num logDen =
      [.rotY t num (logDen + 1)] ++ [.base ⟨false, ⟨false, t, [c]⟩⟩] ++
      [.rotY t (-num) (logDen + 1)] ++ [.base ⟨false, ⟨false, t, [c]⟩⟩] := rfl
  rw [hdecomp, Circuit.ofDyadicCodes_append, Circuit.ofDyadicCodes_append,
    Circuit.ofDyadicCodes_append, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.ofDyadicCodes_singleton hwf1, Circuit.eval_cons, Circuit.eval_nil, hpg1,
    Circuit.ofDyadicCodes_singleton hwf3, Circuit.eval_cons, Circuit.eval_nil, hpg3, hstep]
  cases hx : x c'
  · simp only [Bool.false_eq_true, ↓reduceIte, eval_place_wire1_comp]
    rw [hstep, hx]
    simp only [Bool.false_eq_true, ↓reduceIte, Synthesis.rotY_eq_rotAxis, ← Synthesis.rotAxis_add,
      neg_add_cancel, Synthesis.rotAxis_zero, PlacedGate.eval, PlacedGate.matrix, map_one,
      unitaryEquiv_one]
  · simp only [↓reduceIte, eval_place_wire1_comp]
    rw [hstep, hx]
    have hmul : Gate.not * (Synthesis.rotY (-α) * (Gate.not * Synthesis.rotY α)) =
        Synthesis.rotY (dyadicAngle num logDen) := by
      rw [← mul_assoc, ← mul_assoc, not_mul_rotY_neg_mul_not, Synthesis.rotY_eq_rotAxis,
        ← Synthesis.rotAxis_add, ← Synthesis.rotY_eq_rotAxis]
      congr 1
      dsimp only [α, dyadicAngle]
      rw [pow_succ]
      ring
    simp only [↓reduceIte, hmul]

/-- Register-controlled dyadic `R_y` rotation on `k` consecutive LSB-first control qubits
`ctrlStart .. ctrlStart + k - 1` and target qubit `t`, applying
`R_y(2π · val / 2^logDen)` where `val` is the integer value of the control register
(for `k ≤ logDen`). -/
def regCtrlRotYCodes (ctrlStart k t logDen : ℕ) : List DyadicGateCode :=
  (List.range k).flatMap fun r => ctrlRotYCodes (ctrlStart + r) t 1 (logDen - r)

/-- `regCtrlRotYCodes` emits exactly `4 * k` dyadic gate codes. -/
@[simp] theorem length_regCtrlRotYCodes (ctrlStart k t logDen : ℕ) :
    (regCtrlRotYCodes ctrlStart k t logDen).length = 4 * k := by
  simp only [regCtrlRotYCodes, List.length_flatMap, length_ctrlRotYCodes, List.map_const',
    List.length_range, List.sum_replicate, smul_eq_mul, mul_comm]

/-- Every gate in `regCtrlRotYCodes ctrlStart k t logDen` is well formed on `W` qubits when the
control block fits below `W` and avoids target `t`. -/
theorem wellFormed_regCtrlRotYCodes {W ctrlStart k t logDen : ℕ}
    (hctrl : ctrlStart + k ≤ W) (ht : t < W) (hdisj : t < ctrlStart ∨ ctrlStart + k ≤ t) :
    ∀ g ∈ regCtrlRotYCodes ctrlStart k t logDen, g.WellFormed W := by
  intro g hg
  obtain ⟨r, hr, hmem⟩ := List.mem_flatMap.mp hg
  have hr' := List.mem_range.mp hr
  exact wellFormed_ctrlRotYCodes (by omega) ht (by omega) g hmem

/-- `regCtrlRotYCodes` is computable in polynomial time from unary parameters. -/
@[fun_prop]
theorem computableInPolyTime_regCtrlRotYCodes {γ : Type} {enc : γ ↪ List Bool}
    {ctrlStart k t logDen : γ → ℕ}
    (hctrl : ComputableInPolyTime ctrlStart enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary)
    (hlog : ComputableInPolyTime logDen enc encUnary) :
    ComputableInPolyTime (fun a => regCtrlRotYCodes (ctrlStart a) (k a) (t a) (logDen a))
      enc (encList encDyadicGateCode) := by
  polytime [regCtrlRotYCodes]

/-- **Exact ket action of `regCtrlRotYCodes`**: rotates target qubit `t` by
`R_y(2π · (BitString.equivFin k ctrl) / 2^logDen)` without modifying any control or spectator
qubit (for `k ≤ logDen`). -/
theorem eval_regCtrlRotYCodes_ket {W ctrlStart k t logDen : ℕ}
    (hctrl : ctrlStart + k ≤ W) (ht : t < W) (hdisj : t < ctrlStart ∨ ctrlStart + k ≤ t)
    (hk : k ≤ logDen) (x : Fin W → Bool) :
    Circuit.eval (Circuit.ofDyadicCodes W (regCtrlRotYCodes ctrlStart k t logDen)) (ket x) =
      (PlacedGate.mk 1
        (Synthesis.rotY (dyadicAngle
          ((BitString.equivFin k (fun r : Fin k => x ⟨ctrlStart + r.val, by omega⟩) : ℕ) : ℤ)
          logDen))
        (wire1 ⟨t, ht⟩)).eval (ket x) := by
  induction k with
  | zero =>
    simp [regCtrlRotYCodes, Circuit.ofDyadicCodes, dyadicAngle, Synthesis.rotY_eq_rotAxis,
      PlacedGate.eval, PlacedGate.matrix]
  | succ k ih =>
    set t' : Fin W := ⟨t, ht⟩
    have hc_lt : ctrlStart + k < W := by omega
    have hkt : ctrlStart + k ≠ t := by omega
    set c' : Fin W := ⟨ctrlStart + k, hc_lt⟩
    have hct : c' ≠ t' := Fin.ne_of_val_ne hkt
    have hstep (θ : ℝ) :
        Circuit.eval (Circuit.ofDyadicCodes W (ctrlRotYCodes (ctrlStart + k) t 1 (logDen - k)))
          ((PlacedGate.mk 1 (Synthesis.rotY θ) (wire1 t')).eval (ket x)) =
        (PlacedGate.mk 1
          (Synthesis.rotY (θ + if x c' then dyadicAngle 1 (logDen - k) else 0))
          (wire1 t')).eval (ket x) := by
      rw [eval_place_wire1_ket, map_add, map_smul, map_smul,
        eval_ctrlRotYCodes_ket hc_lt ht hkt, eval_ctrlRotYCodes_ket hc_lt ht hkt,
        show (⟨ctrlStart + k, hc_lt⟩ : Fin W) = c' from rfl,
        show (⟨t, ht⟩ : Fin W) = t' from rfl, Function.update_of_ne hct, Function.update_of_ne hct]
      cases x c'
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ← eval_place_wire1_ket]
      · simp only [↓reduceIte]
        rw [← map_smul, ← map_smul, ← map_add, ← eval_place_wire1_ket, eval_place_wire1_comp]
        simp only [Synthesis.rotY_eq_rotAxis, ← Synthesis.rotAxis_add, add_comm]
    rw [regCtrlRotYCodes, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      ← regCtrlRotYCodes, Circuit.ofDyadicCodes_append, Circuit.eval_append,
      ih (by omega) (by omega) (by omega), hstep]
    refine congrArg (fun θ => (PlacedGate.mk 1 (Synthesis.rotY θ) (wire1 t')).eval (ket x)) ?_
    rw [BitString.val_equivFin_succ,
      show Fin.init (fun r : Fin (k + 1) => x ⟨ctrlStart + r.val, by omega⟩) =
        fun r : Fin k => x ⟨ctrlStart + r.val, by omega⟩ from rfl]
    simp only [Fin.last, dyadicAngle, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Int.cast_one, mul_one, c']
    cases x ⟨ctrlStart + k, hc_lt⟩
    · simp
    · simp only [Bool.toNat_true, Nat.cast_one, one_mul, ↓reduceIte]
      rw [show (2 : ℝ) ^ logDen = (2 : ℝ) ^ (logDen - k) * (2 : ℝ) ^ k by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]]
      field_simp
      push_cast
      ring

/-! ### 2. Coherent `d`-level Grover–Rudolph binary-tree state preparation -/

/-- One coherent Grover–Rudolph level `j` over `DyadicGateCode`:
compute the `k`-bit branching angle into `d .. d + k - 1` via `oracle`, rotate qubit `j` by
`regCtrlRotYCodes d k j logDen`, and uncompute the angle register with `oracle`. -/
def groverRudolphLevelCodes (d k logDen j : ℕ) (oracle : List GateCode) :
    List DyadicGateCode :=
  let emb := oracle.map fun g => DyadicGateCode.base ⟨false, g⟩
  emb ++ regCtrlRotYCodes d k j logDen ++ emb

/-- Exact gate count of one Grover–Rudolph level: `2 * oracle.length + 4 * k`. -/
@[simp] theorem length_groverRudolphLevelCodes (d k logDen j : ℕ) (oracle : List GateCode) :
    (groverRudolphLevelCodes d k logDen j oracle).length = 2 * oracle.length + 4 * k := by
  simp only [groverRudolphLevelCodes, List.length_append, List.length_map,
    length_regCtrlRotYCodes]
  omega

/-- Coherent `d`-level Grover–Rudolph binary-tree state-preparation circuit over `DyadicGateCode`
given per-level classical reversible XOR angle oracles `oracles 0, …, oracles (d - 1)`. -/
def groverRudolphCodes (d k logDen : ℕ) (oracles : ℕ → List GateCode) :
    List DyadicGateCode :=
  (List.range d).flatMap fun j => groverRudolphLevelCodes d k logDen j (oracles j)

/-- Exact gate count of `groverRudolphCodes`. -/
theorem length_groverRudolphCodes (d k logDen : ℕ) (oracles : ℕ → List GateCode) :
    (groverRudolphCodes d k logDen oracles).length =
      ∑ j ∈ Finset.range d, (2 * (oracles j).length + 4 * k) := by
  rw [groverRudolphCodes, List.length_flatMap, List.sum_map_range_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => length_groverRudolphLevelCodes d k logDen j (oracles j)

/-- Every gate in `groverRudolphCodes d k logDen oracles` is well formed on `W` qubits whenever
`d + k ≤ W` and every gate in each level oracle `oracles j` (`j < d`) is well formed on `W`
qubits. -/
theorem wellFormed_groverRudolphCodes {W d k logDen : ℕ} {oracles : ℕ → List GateCode}
    (hW : d + k ≤ W) (horacles : ∀ j < d, ∀ g ∈ oracles j, g.WellFormed W) :
    ∀ g ∈ groverRudolphCodes d k logDen oracles, g.WellFormed W := by
  intro g hg
  obtain ⟨j, hj, hmem⟩ := List.mem_flatMap.mp hg
  have hj' := List.mem_range.mp hj
  rcases List.mem_append.mp hmem with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp h1
      exact horacles j hj' gc hgc
    · exact wellFormed_regCtrlRotYCodes hW (by omega) (Or.inl hj') g h2
  · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp h3
    exact horacles j hj' gc hgc

/-- Recursive binary-tree amplitudes defined by per-level `(left, right)` branching factors
`(c, s)`. -/
@[expose] noncomputable def branchingTreeAmp (c s : (j : ℕ) → BitString j → ℝ) :
    (n : ℕ) → BitString n → ℝ
  | 0, _ => 1
  | n + 1, u =>
    branchingTreeAmp c s n (Fin.init u) *
      if u (Fin.last n) then s n (Fin.init u) else c n (Fin.init u)

private def padPrefix {d s : ℕ} (u : BitString s) : BitString d :=
  fun i => if h : i.val < s then u ⟨i.val, h⟩ else false

private theorem inputState_ofFn_eq_append_zero {W d k : ℕ} (hW : d + k ≤ W) (x : BitString d) :
    inputState W (List.ofFn x) = inputState W (List.ofFn x ++ List.ofFn (0 : BitString k)) := by
  refine funext_readBit fun p => ?_
  rw [readBit_inputState (by simp; omega), readBit_inputState_append hW, List.getD_eq_getElem?_getD]
  split_ifs with h₁ h₂
  · simp [h₁]
  · rw [List.getElem?_eq_none (by simp; omega)]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega)]
    rfl

private theorem update_inputState_append_left {W d k : ℕ} (hW : d + k ≤ W)
    (x : BitString d) (y : BitString k) (j : Fin d) (b : Bool) :
    Function.update (inputState W (List.ofFn x ++ List.ofFn y)) ⟨j.val, by omega⟩ b =
      inputState W (List.ofFn (Function.update x j b) ++ List.ofFn y) := by
  refine funext_readBit fun p => ?_
  rw [readBit_update, readBit_inputState_append hW, readBit_inputState_append hW]
  by_cases hpj : p = j.val
  · subst hpj
    simp [j.isLt, Fin.eta]
  · rw [ite_eq_right hpj]
    split_ifs with h1 _
    · rw [Function.update_of_ne (Fin.ne_of_val_ne hpj)]
    · rfl
    · rfl

/-- **Exact ket action of one Grover–Rudolph level `groverRudolphLevelCodes`**: computes the
prefix-dependent `k`-bit angle into `d .. d + k - 1`, rotates qubit `j` (starting in `|0⟩`) by
`R_y(θ)` where `θ = dyadicAngle val logDen`, and uncomputes the angle register back to `|0⟩`. -/
theorem eval_groverRudolphLevel_ket {W d k logDen j : ℕ}
    (hW : d + k ≤ W) (hk : k ≤ logDen) (hj : j < d)
    {oracle : List GateCode} {angleBits : BitString j → BitString k}
    (horacle : ∀ (x : BitString d) (y : BitString k),
      (Circuit.ofCodes W oracle).eval
        (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
      ket (inputState W (List.ofFn x ++
        List.ofFn (y + angleBits (fun i : Fin j => x ⟨i.val, by omega⟩)))))
    {x : BitString d} (hxj : x ⟨j, hj⟩ = false) :
    let u : BitString j := fun i => x ⟨i.val, by omega⟩
    let φ : ℝ := dyadicAngle ((BitString.equivFin k (angleBits u) : ℕ) : ℤ) logDen / 2
    Circuit.eval (Circuit.ofDyadicCodes W (groverRudolphLevelCodes d k logDen j oracle))
      (ket (inputState W (List.ofFn x))) =
      (Real.cos φ : ℂ) • ket (inputState W (List.ofFn x)) +
        (Real.sin φ : ℂ) •
          ket (inputState W (List.ofFn (Function.update x ⟨j, hj⟩ true))) := by
  intro u φ
  let a : BitString k := angleBits u
  have hpref_upd :
      (fun i : Fin j => Function.update x ⟨j, hj⟩ true ⟨i.val, by omega⟩) = u := by
    funext i
    exact Function.update_of_ne
      (Fin.ne_of_val_ne (show (⟨i.val, by omega⟩ : Fin d).val ≠ (⟨j, hj⟩ : Fin d).val from
        Nat.ne_of_lt i.isLt)) true x
  have hang_bits :
      (fun r : Fin k => inputState W (List.ofFn x ++ List.ofFn a) ⟨d + r.val, by omega⟩) = a := by
    funext r
    rw [← readBit_fin (inputState W (List.ofFn x ++ List.ofFn a)), readBit_inputState_append hW]
    simp [show ¬ d + r.val < d by omega, show d + r.val < d + k by omega]
  have hbit_j : inputState W (List.ofFn x ++ List.ofFn a) ⟨j, by omega⟩ = false := by
    rw [← readBit_fin (inputState W (List.ofFn x ++ List.ofFn a)), readBit_inputState_append hW]
    simp [hj, hxj]
  rw [groverRudolphLevelCodes, Circuit.ofDyadicCodes_append, Circuit.ofDyadicCodes_append,
    Circuit.eval_append, Circuit.eval_append, Circuit.ofDyadicCodes_map_gateCode,
    inputState_ofFn_eq_append_zero hW x, horacle x 0, zero_add,
    eval_regCtrlRotYCodes_ket hW (by omega) (Or.inl hj) hk, hang_bits,
    eval_rotY_wire1_ket_false ⟨j, by omega⟩ _ hbit_j,
    update_inputState_append_left hW x a ⟨j, hj⟩ true, map_add, map_smul, map_smul,
    horacle x a, horacle (Function.update x ⟨j, hj⟩ true) a, hpref_upd, BitString.add_self,
    ← inputState_ofFn_eq_append_zero hW x,
    ← inputState_ofFn_eq_append_zero hW (Function.update x ⟨j, hj⟩ true)]

private theorem eval_groverRudolphPrefix {W d k logDen s : ℕ}
    (hW : d + k ≤ W) (hk : k ≤ logDen) (hs : s ≤ d)
    {oracles : ℕ → List GateCode} {angleBits : (j : ℕ) → BitString j → BitString k}
    (horacles : ∀ j (hj : j < d) (x : BitString d) (y : BitString k),
      (Circuit.ofCodes W (oracles j)).eval
        (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
      ket (inputState W (List.ofFn x ++
        List.ofFn (y + angleBits j (fun i : Fin j => x ⟨i.val, by omega⟩))))) :
    let φ : (j : ℕ) → BitString j → ℝ := fun j u =>
      dyadicAngle ((BitString.equivFin k (angleBits j u) : ℕ) : ℤ) logDen / 2
    Circuit.eval
        (Circuit.ofDyadicCodes W
          ((List.range s).flatMap fun j => groverRudolphLevelCodes d k logDen j (oracles j)))
        (ket (inputState W [])) =
      ∑ u : BitString s,
        (branchingTreeAmp (fun j v => Real.cos (φ j v)) (fun j v => Real.sin (φ j v)) s u : ℂ) •
          ket (inputState W (List.ofFn (padPrefix (d := d) u))) := by
  intro φ
  induction s with
  | zero =>
    have h0 (u : BitString 0) : inputState W (List.ofFn (padPrefix (d := d) u)) =
        inputState W [] := by
      refine funext_readBit fun p => ?_
      rw [readBit_inputState (by simp; omega), readBit_inputState (by simp),
        List.getD_eq_getElem?_getD]
      by_cases hp : p < d
      · simp [padPrefix, hp]
      · rw [List.getElem?_eq_none (by simp; omega)]
        rfl
    simp [Circuit.ofDyadicCodes, branchingTreeAmp, h0]
  | succ s ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      Circuit.ofDyadicCodes_append, Circuit.eval_append, ih (Nat.le_of_succ_le hs) horacles,
      map_sum]
    have hstep (u : BitString s) :
        Circuit.eval (Circuit.ofDyadicCodes W (groverRudolphLevelCodes d k logDen s (oracles s)))
          (ket (inputState W (List.ofFn (padPrefix (d := d) u)))) =
          (Real.cos (φ s u) : ℂ) •
            ket (inputState W (List.ofFn (padPrefix (d := d) (Fin.snoc u false)))) +
          (Real.sin (φ s u) : ℂ) •
            ket (inputState W (List.ofFn (padPrefix (d := d) (Fin.snoc u true)))) := by
      have hfalse : padPrefix (d := d) u ⟨s, hs⟩ = false := by simp [padPrefix]
      have hpref : (fun i : Fin s => padPrefix (d := d) u ⟨i.val, by omega⟩) = u := by
        funext i
        simp [padPrefix, i.isLt]
      have hsnoc0 : padPrefix (d := d) u = padPrefix (d := d) (Fin.snoc u false) := by
        funext i
        simp only [padPrefix, Fin.snoc, cast_eq]
        split_ifs <;> first | rfl | omega
      have hsnoc1 : Function.update (padPrefix (d := d) u) ⟨s, hs⟩ true =
          padPrefix (d := d) (Fin.snoc u true) := by
        funext i
        simp only [Function.update_apply, padPrefix, Fin.snoc, Fin.ext_iff, cast_eq]
        split_ifs <;> first | rfl | omega
      have hev := eval_groverRudolphLevel_ket hW hk hs (horacles s hs) hfalse
      rw [hpref] at hev
      rw [hev, ← hsnoc0, hsnoc1]
    simp_rw [map_smul, hstep, smul_add, smul_smul, Finset.sum_add_distrib]
    rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (s + 1) => Bool)) _ _ fun _ => rfl,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun u _ => ?_ <;>
      simp [branchingTreeAmp, Fin.snocEquiv_apply, Fin.init_snoc, Fin.snoc_last,
        Complex.ofReal_mul]

/-- **Exact coherent output state of `groverRudolphCodes`**: started in `|0^W⟩`, the circuit
prepares the branching-tree superposition on wires `0 .. d - 1` with every angle qubit and ancilla
cleanly restored to `|0⟩`. -/
theorem run_groverRudolphCodes {W d k logDen : ℕ}
    (hW : d + k ≤ W) (hk : k ≤ logDen)
    {oracles : ℕ → List GateCode} {angleBits : (j : ℕ) → BitString j → BitString k}
    (horacles : ∀ j (hj : j < d) (x : BitString d) (y : BitString k),
      (Circuit.ofCodes W (oracles j)).eval
        (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
      ket (inputState W (List.ofFn x ++
        List.ofFn (y + angleBits j (fun i : Fin j => x ⟨i.val, by omega⟩))))) :
    let φ : (j : ℕ) → BitString j → ℝ := fun j u =>
      dyadicAngle ((BitString.equivFin k (angleBits j u) : ℕ) : ℤ) logDen / 2
    Circuit.run (Circuit.ofDyadicCodes W (groverRudolphCodes d k logDen oracles))
        (inputState W []) =
      ∑ x : BitString d,
        (branchingTreeAmp (fun j v => Real.cos (φ j v)) (fun j v => Real.sin (φ j v)) d x : ℂ) •
          ket (inputState W (List.ofFn x)) := by
  have hpad (x : BitString d) : padPrefix (d := d) x = x :=
    funext fun i => by simp [padPrefix, i.isLt]
  simpa only [Circuit.run, groverRudolphCodes, hpad] using
    eval_groverRudolphPrefix hW hk le_rfl horacles

private theorem inputState_ofFn_inj {W d : ℕ} (hd : d ≤ W) :
    Function.Injective (fun x : BitString d => inputState W (List.ofFn x)) := by
  intro x₁ x₂ h
  funext i
  have hi := congrArg (fun z => readBit z i.val) h
  rw [readBit_inputState (by simp; omega), readBit_inputState (by simp; omega),
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at hi
  simpa [i.isLt] using hi

private theorem norm_sum_real_ket_inputState {W d : ℕ} (hd : d ≤ W) (f : BitString d → ℝ) :
    ‖∑ x : BitString d, (f x : ℂ) • ket (inputState W (List.ofFn x))‖ =
      Real.sqrt (∑ x : BitString d, f x ^ 2) := by
  have horth : Orthonormal ℂ (fun x : BitString d => ket (inputState W (List.ofFn x))) :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).comp _ (inputState_ofFn_inj hd)
  refine (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt ?_)
  rw [← @inner_self_eq_norm_sq ℂ, Orthonormal.inner_sum horth _ _ Finset.univ, map_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [sq]

/-- **General `L²` perturbation bound for coherent binary-tree state preparation**:
whenever `(c₁, s₁)` is normalized at every internal node (`c₁² + s₁² = 1`), the Euclidean distance
between the `d`-level branching-tree states for `(c₁, s₁)` and `(c₂, s₂)` is at most the sum over
levels `j < d` of the `b_j`-weighted RMS branch error. -/
theorem norm_branchingTreeState_sub_le {W d : ℕ} (hd : d ≤ W)
    (c₁ s₁ c₂ s₂ : (j : ℕ) → BitString j → ℝ)
    (hunit : ∀ j < d, ∀ u : BitString j, c₁ j u ^ 2 + s₁ j u ^ 2 = 1) :
    ‖(∑ x : BitString d,
        (branchingTreeAmp c₁ s₁ d x : ℂ) • ket (inputState W (List.ofFn x))) -
      (∑ x : BitString d,
        (branchingTreeAmp c₂ s₂ d x : ℂ) • ket (inputState W (List.ofFn x)))‖ ≤
      ∑ j ∈ Finset.range d,
        Real.sqrt (∑ u : BitString j,
          branchingTreeAmp c₂ s₂ j u ^ 2 *
            ((c₁ j u - c₂ j u) ^ 2 + (s₁ j u - s₂ j u) ^ 2)) := by
  have hsub :
      (∑ x : BitString d,
          (branchingTreeAmp c₁ s₁ d x : ℂ) • ket (inputState W (List.ofFn x))) -
        (∑ x : BitString d,
          (branchingTreeAmp c₂ s₂ d x : ℂ) • ket (inputState W (List.ofFn x))) =
      ∑ x : BitString d,
        ((branchingTreeAmp c₁ s₁ d x - branchingTreeAmp c₂ s₂ d x : ℝ) : ℂ) •
          ket (inputState W (List.ofFn x)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [← sub_smul, Complex.ofReal_sub]
  rw [hsub, norm_sum_real_ket_inputState hd]
  clear hsub
  induction d with
  | zero => simp [branchingTreeAmp]
  | succ n ih =>
    let A : EuclideanSpace ℝ (BitString (n + 1)) :=
      WithLp.toLp 2 fun v => branchingTreeAmp c₁ s₁ (n + 1) v
    let M : EuclideanSpace ℝ (BitString (n + 1)) :=
      WithLp.toLp 2 fun v => branchingTreeAmp c₂ s₂ n (Fin.init v) *
        if v (Fin.last n) then s₁ n (Fin.init v) else c₁ n (Fin.init v)
    let B : EuclideanSpace ℝ (BitString (n + 1)) :=
      WithLp.toLp 2 fun v => branchingTreeAmp c₂ s₂ (n + 1) v
    have hnorm (X Y : EuclideanSpace ℝ (BitString (n + 1))) :
        ‖X - Y‖ = Real.sqrt (∑ v : BitString (n + 1), (X.ofLp v - Y.ofLp v) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt (Finset.sum_congr rfl fun v _ => by simp [Real.norm_eq_abs])
    have hsnoc (f : BitString (n + 1) → ℝ) :
        ∑ v : BitString (n + 1), f v =
          ∑ u : BitString n, (f (Fin.snoc u true) + f (Fin.snoc u false)) := by
      rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool)) _ _ fun _ => rfl,
        Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun u _ => Fintype.sum_bool _
    have hAM : ‖A - M‖ = Real.sqrt (∑ u : BitString n,
        (branchingTreeAmp c₁ s₁ n u - branchingTreeAmp c₂ s₂ n u) ^ 2) := by
      rw [hnorm, hsnoc]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun u _ => ?_)
      simp only [A, M, branchingTreeAmp, Fin.init_snoc, Fin.snoc_last, ↓reduceIte,
        Bool.false_eq_true]
      linear_combination (branchingTreeAmp c₁ s₁ n u - branchingTreeAmp c₂ s₂ n u) ^ 2 *
        hunit n (Nat.lt_succ_self n) u
    have hMB : ‖M - B‖ = Real.sqrt (∑ u : BitString n,
        branchingTreeAmp c₂ s₂ n u ^ 2 * ((c₁ n u - c₂ n u) ^ 2 + (s₁ n u - s₂ n u) ^ 2)) := by
      rw [hnorm, hsnoc]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun u _ => ?_)
      simp only [M, B, branchingTreeAmp, Fin.init_snoc, Fin.snoc_last, ↓reduceIte,
        Bool.false_eq_true]
      ring
    rw [Finset.sum_range_succ, ← hnorm A B]
    exact (norm_sub_le_norm_sub_add_norm_sub A M B).trans
      (add_le_add (hAM ▸ ih (Nat.le_of_succ_le hd) fun j hj => hunit j (Nat.lt_succ_of_lt hj))
        hMB.le)

/-! ### 3. Truncated 1-D discrete Gaussian state and parameter encoding -/

/-- Big-endian offset-binary integer `-2^(d - 1) + bitsToNatBE d x` represented by a `d`-bit
register string `x : BitString d` (bijecting onto `[-2^(d - 1), 2^(d - 1))` when `1 ≤ d`). -/
@[expose] def dyadicInt (d : ℕ) (x : BitString d) : ℤ :=
  -((2 ^ (d - 1) : ℕ) : ℤ) + (bitsToNatBE d x : ℤ)

/-- Exact discrete Gaussian mass on the `d`-bit tree root interval `[-2^(d - 1), 2^(d - 1))`. -/
@[expose] noncomputable def gaussianRootMass (sSq : ℝ) (d : ℕ) : ℝ :=
  exactGaussianIntervalMass sSq (-((2 ^ (d - 1) : ℕ) : ℤ)) ((2 ^ (d - 1) : ℕ) : ℤ)

/-- Normalized truncated 1-D centered discrete Gaussian quantum state on `[-2^(d - 1), 2^(d - 1))`,
stored in big-endian offset-binary form on wires `0 .. d - 1` with zero ancillas on
`d .. W - 1`. -/
@[expose] noncomputable def truncatedGaussianState (W : ℕ) (sSq : ℝ) (d : ℕ) : Qubits W :=
  ∑ x : BitString d,
    (Real.sqrt (Real.exp (-Real.pi * (dyadicInt d x : ℝ) ^ 2 / sSq) /
      gaussianRootMass sSq d) : ℂ) • ket (inputState W (List.ofFn x))

private theorem gaussianRootMass_pos (sSq : ℝ) (d : ℕ) : 0 < gaussianRootMass sSq d := by
  have hpos : (0 : ℤ) < ((2 ^ (d - 1) : ℕ) : ℤ) := by positivity
  exact exactGaussianIntervalMass_pos sSq (by omega)

private theorem bitsToNatBE_inj {k : ℕ} : Function.Injective (bitsToNatBE k) := by
  intro x y h
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (Nat.two_pow_pos k)⟩
  exact (bitsEquivZMod k).injective (ZMod.val_injective (2 ^ k) (by simpa using h))

private theorem sum_dyadicInt_eq_gaussianRootMass (sSq : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    ∑ x : BitString d, Real.exp (-Real.pi * (dyadicInt d x : ℝ) ^ 2 / sSq) =
      gaussianRootMass sSq d := by
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := (Nat.two_pow_pred_mul_two hd).symm.trans (Nat.mul_comm _ _)
  have : NeZero (2 ^ d) := ⟨Nat.ne_of_gt (Nat.two_pow_pos d)⟩
  unfold gaussianRootMass exactGaussianIntervalMass
  refine Finset.sum_nbij (fun x => dyadicInt d x) (fun x _ => ?_) (fun x₁ _ x₂ _ h => ?_)
    (fun z hz => ?_) (fun _ _ => rfl)
  · rw [Finset.mem_Ico, dyadicInt]
    have hlt := bitsToNatBE_lt d x
    omega
  · exact bitsToNatBE_inj (Int.ofNat.inj (add_left_cancel h))
  · rw [Finset.mem_coe, Finset.mem_Ico] at hz
    let k : ℕ := (z + ((2 ^ (d - 1) : ℕ) : ℤ)).toNat
    have hk : k < 2 ^ d := by omega
    refine ⟨(bitsEquivZMod d).symm (k : ZMod (2 ^ d)),
      Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    dsimp only [dyadicInt]
    rw [← bitsEquivZMod_val, (bitsEquivZMod d).apply_symm_apply, ZMod.val_natCast_of_lt hk]
    omega

/-- `truncatedGaussianState W sSq d` is a unit vector whenever `1 ≤ d` and `d ≤ W`. -/
theorem norm_truncatedGaussianState {W d : ℕ} (hd : 1 ≤ d) (hW : d ≤ W) (sSq : ℝ) :
    ‖truncatedGaussianState W sSq d‖ = 1 := by
  have hZ := gaussianRootMass_pos sSq d
  rw [truncatedGaussianState, norm_sum_real_ket_inputState hW]
  have hsq : ∑ x : BitString d,
      Real.sqrt (Real.exp (-Real.pi * (dyadicInt d x : ℝ) ^ 2 / sSq) /
        gaussianRootMass sSq d) ^ 2 = 1 := by
    calc
      _ = ∑ x : BitString d,
            Real.exp (-Real.pi * (dyadicInt d x : ℝ) ^ 2 / sSq) / gaussianRootMass sSq d :=
        Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (div_nonneg (Real.exp_pos _).le hZ.le)
      _ = gaussianRootMass sSq d / gaussianRootMass sSq d := by
        rw [← Finset.sum_div, sum_dyadicInt_eq_gaussianRootMass sSq hd]
      _ = 1 := div_self hZ.ne'
  rw [hsq, Real.sqrt_one]

/-- Measuring the computational-basis state `inputState W (List.ofFn x)` in
`truncatedGaussianState W sSq d` (for `0 ≤ sSq`) yields the normalized discrete Gaussian weight
`ProbabilityTheory.gaussianWeight (Real.sqrt sSq) (dyadicInt d x : ℝ) / gaussianRootMass sSq d`. -/
theorem measureProb_truncatedGaussianState_eq {W d : ℕ} (hW : d ≤ W)
    {sSq : ℝ} (hsSq : 0 ≤ sSq) (x : BitString d) :
    measureProb (truncatedGaussianState W sSq d) {inputState W (List.ofFn x)} =
      ProbabilityTheory.gaussianWeight (Real.sqrt sSq) (dyadicInt d x : ℝ) /
        gaussianRootMass sSq d := by
  have hZ := gaussianRootMass_pos sSq d
  rw [measureProb, Finset.sum_singleton, truncatedGaussianState]
  have happly :
      (∑ y : BitString d,
        (Real.sqrt (Real.exp (-Real.pi * (dyadicInt d y : ℝ) ^ 2 / sSq) /
          gaussianRootMass sSq d) : ℂ) • ket (inputState W (List.ofFn y))).ofLp
          (inputState W (List.ofFn x)) =
      (Real.sqrt (Real.exp (-Real.pi * (dyadicInt d x : ℝ) ^ 2 / sSq) /
        gaussianRootMass sSq d) : ℂ) := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, ket_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, (inputState_ofFn_inj hW).eq_iff,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [happly, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (div_nonneg (Real.exp_pos _).le hZ.le), ProbabilityTheory.gaussianWeight,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hsSq]

/-- Classical parameter record for 1-D Grover–Rudolph discrete Gaussian quantum state preparation:
binary squared width `sSq`, unary tail multiplier `tail`, unary precision `prec`, unary quadrature
budget `quadPoints`, and unary binary-tree depth `depth`. -/
@[ext]
structure GaussianStatePrepInstance where
  /-- Rational squared Gaussian width `s² > 0` (binary). -/
  sSq : ℚ
  /-- Unary tail-cutoff multiplier `t ≥ 1`. -/
  tail : ℕ
  /-- Unary precision `prec` (angle register has width `prec + 1`). -/
  prec : ℕ
  /-- Unary composite-midpoint quadrature budget `quadPoints ≥ 1`. -/
  quadPoints : ℕ
  /-- Unary binary-tree depth `d` (prepares a `d`-qubit state on `[-2^(d-1), 2^(d-1))`). -/
  depth : ℕ
  deriving @[expose] DecidableEq, Repr

/-- Framing encoding of `GaussianStatePrepInstance`: binary `sSq`; unary `tail`, `prec`,
`quadPoints`, and `depth`. -/
enc_structure encGaussianStatePrepInstance : GaussianStatePrepInstance where
  sSq : encRat, tail : encUnary, prec : encUnary, quadPoints : encUnary, depth : encUnary

/-- Classical bit-level level-`level` branching-angle oracle for `inst`: reads the first `level`
bits of `word` as a big-endian prefix index `u`, evaluates `gaussianTreeAngle`, and returns its
`(inst.prec + 1)`-bit LSB-first encoding. -/
def gaussianLevelAngleBits (inst : GaussianStatePrepInstance) (level : ℕ)
    (word : List Bool) : List Bool :=
  let u := Cslib.BitString.binaryValue (word.take level)
  let inp : GaussianTreeInput :=
    ⟨inst.sSq, inst.tail, inst.prec, inst.quadPoints, inst.depth, level, u⟩
  Cslib.BitString.lowBits (inst.prec + 1) (gaussianTreeAngle inp)

/-- `gaussianLevelAngleBits` is computable in polynomial time (binary `sSq`, unary `tail`, `prec`,
`quadPoints`, `depth`, `level`, and raw input word). -/
@[fun_prop]
theorem computableInPolyTime_gaussianLevelAngleBits :
    ComputableInPolyTime
      (fun p : (GaussianStatePrepInstance × ℕ) × List Bool =>
        gaussianLevelAngleBits p.1.1 p.1.2 p.2)
      (encProd (encProd encGaussianStatePrepInstance encUnary) encBits) encBits := by
  have htake : ComputableInPolyTime
      (fun p : (GaussianStatePrepInstance × ℕ) × List Bool => p.2.take p.1.2)
      (encProd (encProd encGaussianStatePrepInstance encUnary) encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (by polytime) (by polytime)
  have hu : ComputableInPolyTime
      (fun p : (GaussianStatePrepInstance × ℕ) × List Bool =>
        Cslib.BitString.binaryValue (p.2.take p.1.2))
      (encProd (encProd encGaussianStatePrepInstance encUnary) encBits) encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp htake
  have hinp : ComputableInPolyTime
      (fun p : (GaussianStatePrepInstance × ℕ) × List Bool =>
        (⟨p.1.1.sSq, p.1.1.tail, p.1.1.prec, p.1.1.quadPoints, p.1.1.depth, p.1.2,
          Cslib.BitString.binaryValue (p.2.take p.1.2)⟩ : GaussianTreeInput))
      (encProd (encProd encGaussianStatePrepInstance encUnary) encBits) GaussianTreeInput.enc := by
    polytime
  unfold gaussianLevelAngleBits
  dsimp only
  exact ComputableInPolyTime.bitsLow (by polytime)
    (computableInPolyTime_gaussianTreeAngle.comp hinp)

/-- Explicit `L²` amplitude error bound for 1-D Grover–Rudolph discrete Gaussian state preparation
with parameters `inst`. Tail error vanishes when `2 ^ (inst.depth - 1) ≤ R`, and per-level
quadrature error vanishes when `min (2 ^ (inst.depth - j - 1)) (2 * R) ≤ inst.quadPoints`. -/
@[expose] noncomputable def gaussianStatePrepError (inst : GaussianStatePrepInstance) : ℝ :=
  let R := gaussianClipRadius inst.sSq inst.tail
  let d := inst.depth
  let Z := gaussianRootMass (inst.sSq : ℝ) d
  let M : ℕ := min (2 ^ (d - 1)) (5 * R)
  let tailTerm : ℝ :=
    if 2 ^ (d - 1) ≤ R then 0
    else 136 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4)
  ∑ j ∈ Finset.range d,
    Real.sqrt (
      4 / (2 : ℝ) ^ (2 * inst.prec) +
      tailTerm +
      (8 * (M : ℝ) / (2 : ℝ) ^ inst.prec +
        if min (2 ^ (d - j - 1)) (2 * R) ≤ inst.quadPoints then 0
        else 32 * (M : ℝ) / (inst.quadPoints : ℝ)) / Z)

/-! ### 4. Dyadic tree geometry, Gaussian tail mass, and `L²` error analysis -/

private theorem bitsToNatBE_eq_binaryValue {k : ℕ} (x : BitString k) :
    bitsToNatBE k x = Cslib.BitString.binaryValue (List.ofFn x) := by
  have hrev : List.ofFn (x ∘ Fin.rev) = (List.ofFn x).reverse := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_reverse, List.length_ofFn]
    exact congrArg x (Fin.ext (by simp only [Fin.val_rev]; omega))
  have h := Cslib.BitString.binaryValue_reverse_ofFn (x ∘ Fin.rev)
  rw [hrev, List.reverse_reverse] at h
  rw [h, bitsToNatBE, BitString.val_equivFin_eq_sum]
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_).symm
  have hri : k - 1 - (k - (i.val + 1)) = i.val := by
    have := i.isLt
    omega
  cases hx : x i.rev <;> simp [hri, hx]

private theorem bitsToNatBE_snoc {k : ℕ} (u : BitString k) (b : Bool) :
    bitsToNatBE (k + 1) (Fin.snoc u b) = 2 * bitsToNatBE k u + b.toNat := by
  rw [bitsToNatBE_eq_binaryValue, bitsToNatBE_eq_binaryValue,
    show List.ofFn (Fin.snoc u b) = List.ofFn u ++ [b] from by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.getElem_ofFn, Fin.snoc, List.getElem_append, List.length_ofFn,
        List.getElem_singleton, cast_eq]
      split_ifs <;> rfl,
    Cslib.BitString.binaryValue_snoc]

/-- Node input at tree level `j` and prefix `u : BitString j`. -/
private def gaussianNodeInput (inst : GaussianStatePrepInstance) (j : ℕ) (u : BitString j) :
    GaussianTreeInput :=
  ⟨inst.sSq, inst.tail, inst.prec, inst.quadPoints, inst.depth, j, bitsToNatBE j u⟩

/-- Exact Gaussian mass on the dyadic interval of `(j, u)`. -/
private noncomputable def gaussianNodeMass (inst : GaussianStatePrepInstance) (j : ℕ)
    (u : BitString j) : ℝ :=
  exactGaussianIntervalMass (inst.sSq : ℝ)
    (dyadicLeft (gaussianNodeInput inst j u)) (dyadicRight (gaussianNodeInput inst j u))

/-- Ideal Grover–Rudolph left-branch amplitude `√(wL / (wL + wR))` at node `(j, u)`. -/
private noncomputable def gaussianIdealCos (inst : GaussianStatePrepInstance) (j : ℕ)
    (u : BitString j) : ℝ :=
  Real.sqrt (exactGaussianIntervalMass (inst.sSq : ℝ)
      (dyadicLeft (gaussianNodeInput inst j u)) (dyadicMid (gaussianNodeInput inst j u)) /
    gaussianNodeMass inst j u)

/-- Ideal Grover–Rudolph right-branch amplitude `√(wR / (wL + wR))` at node `(j, u)`. -/
private noncomputable def gaussianIdealSin (inst : GaussianStatePrepInstance) (j : ℕ)
    (u : BitString j) : ℝ :=
  Real.sqrt (exactGaussianIntervalMass (inst.sSq : ℝ)
      (dyadicMid (gaussianNodeInput inst j u)) (dyadicRight (gaussianNodeInput inst j u)) /
    gaussianNodeMass inst j u)

/-- Level-`j` dyadic prefixes whose interval overlaps the clipping window `(-R, R)`. -/
private def gaussianOverlapNodes (inst : GaussianStatePrepInstance) (j : ℕ) :
    Finset (BitString j) :=
  let R := gaussianClipRadius inst.sSq inst.tail
  Finset.univ.filter fun u : BitString j =>
    -(R : ℤ) < dyadicRight (gaussianNodeInput inst j u) ∧
      dyadicLeft (gaussianNodeInput inst j u) < (R : ℤ)

private theorem nodeMass_eq_add_children (inst : GaussianStatePrepInstance) {j : ℕ}
    (hj : j < inst.depth) (u : BitString j) :
    exactGaussianIntervalMass (inst.sSq : ℝ)
        (dyadicLeft (gaussianNodeInput inst j u)) (dyadicMid (gaussianNodeInput inst j u)) =
      gaussianNodeMass inst (j + 1) (Fin.snoc u false) ∧
    exactGaussianIntervalMass (inst.sSq : ℝ)
        (dyadicMid (gaussianNodeInput inst j u)) (dyadicRight (gaussianNodeInput inst j u)) =
      gaussianNodeMass inst (j + 1) (Fin.snoc u true) := by
  have hL : gaussianNodeInput inst (j + 1) (Fin.snoc u false) =
      { gaussianNodeInput inst j u with
        level := (gaussianNodeInput inst j u).level + 1,
        prefixIdx := 2 * (gaussianNodeInput inst j u).prefixIdx } := by
    simp [gaussianNodeInput, bitsToNatBE_snoc]
  have hR : gaussianNodeInput inst (j + 1) (Fin.snoc u true) =
      { gaussianNodeInput inst j u with
        level := (gaussianNodeInput inst j u).level + 1,
        prefixIdx := 2 * (gaussianNodeInput inst j u).prefixIdx + 1 } := by
    simp [gaussianNodeInput, bitsToNatBE_snoc]
  exact ⟨by rw [gaussianNodeMass, hL, dyadicLeft_leftChild (gaussianNodeInput inst j u) hj,
      dyadicRight_leftChild (gaussianNodeInput inst j u) hj],
    by rw [gaussianNodeMass, hR, dyadicLeft_rightChild (gaussianNodeInput inst j u) hj,
      dyadicRight_rightChild (gaussianNodeInput inst j u) hj]⟩

private theorem branchingTreeAmp_ideal (inst : GaussianStatePrepInstance)
    (hd : 1 ≤ inst.depth) {n : ℕ} (hn : n ≤ inst.depth) (u : BitString n) :
    branchingTreeAmp (gaussianIdealCos inst) (gaussianIdealSin inst) n u =
      Real.sqrt (gaussianNodeMass inst n u / gaussianRootMass (inst.sSq : ℝ) inst.depth) := by
  set Z := gaussianRootMass (inst.sSq : ℝ) inst.depth
  have hZ : 0 < Z := gaussianRootMass_pos _ _
  induction n with
  | zero =>
    have hpow : 2 ^ inst.depth = 2 * 2 ^ (inst.depth - 1) :=
      (Nat.two_pow_pred_mul_two hd).symm.trans (Nat.mul_comm _ _)
    have hroot : gaussianNodeMass inst 0 u = Z := by
      unfold gaussianNodeMass dyadicRight dyadicLeft gaussianNodeInput Z gaussianRootMass
      have h0 : bitsToNatBE 0 u = 0 := by simp [bitsToNatBE]
      dsimp only
      rw [h0, Nat.sub_zero, hpow]
      congr 1
      · simp
      · push_cast
        ring
    rw [branchingTreeAmp, hroot, div_self hZ.ne', Real.sqrt_one]
  | succ n ih =>
    have hn_lt : n < inst.depth := hn
    obtain ⟨hL, hR⟩ := nodeMass_eq_add_children inst hn_lt (Fin.init u)
    have hpos : 0 < gaussianNodeMass inst n (Fin.init u) := exactGaussianIntervalMass_pos _
      ((dyadicLeft_lt_dyadicMid hn_lt).trans (dyadicMid_lt_dyadicRight hn_lt))
    have hstep (w : ℝ) :
        Real.sqrt (gaussianNodeMass inst n (Fin.init u) / Z) *
            Real.sqrt (w / gaussianNodeMass inst n (Fin.init u)) =
          Real.sqrt (w / Z) := by
      rw [← Real.sqrt_mul (div_nonneg hpos.le hZ.le),
        show gaussianNodeMass inst n (Fin.init u) / Z *
          (w / gaussianNodeMass inst n (Fin.init u)) = w / Z by field_simp [hpos.ne', hZ.ne']]
    rw [branchingTreeAmp, ih (Nat.le_of_succ_le hn)]
    cases hlast : u (Fin.last n)
    · have hu : Fin.snoc (Fin.init u) false = u := by simpa [hlast] using Fin.snoc_init_self u
      rw [ite_eq_right (by simp), gaussianIdealCos, hL, hu, hstep]
    · have hu : Fin.snoc (Fin.init u) true = u := by simpa [hlast] using Fin.snoc_init_self u
      rw [ite_eq_left rfl, gaussianIdealSin, hR, hu, hstep]

/-- Exact Grover–Rudolph factorization: `truncatedGaussianState` equals the `d`-level branching
tree state for the ideal conditional-mass ratios `(gaussianIdealCos, gaussianIdealSin)`. -/
private theorem truncatedGaussianState_eq_branchingTree (W : ℕ)
    (inst : GaussianStatePrepInstance) (hd : 1 ≤ inst.depth) :
    truncatedGaussianState W (inst.sSq : ℝ) inst.depth =
      ∑ x : BitString inst.depth,
        (branchingTreeAmp (gaussianIdealCos inst) (gaussianIdealSin inst) inst.depth x : ℂ) •
          ket (inputState W (List.ofFn x)) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [branchingTreeAmp_ideal inst hd le_rfl x]
  have hleaf : gaussianNodeMass inst inst.depth x =
      Real.exp (-Real.pi * (dyadicInt inst.depth x : ℝ) ^ 2 / (inst.sSq : ℝ)) := by
    unfold gaussianNodeMass dyadicRight dyadicLeft gaussianNodeInput dyadicInt
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, mul_one]
    exact exactGaussianIntervalMass_singleton _ _
  rw [hleaf]

/-- Tail bound for any finite set `S : Finset ℤ` lying outside `(-B, B)` in terms of the full
lattice Gaussian mass `ZLattice.gaussianMass ZLattice.intLatticeReal (Real.sqrt sSq) 0`. -/
private theorem sum_gaussianExp_outside_le_mass {sSq : ℝ} (hsSq : 0 < sSq) {B : ℝ} (hB : 0 ≤ B)
    (S : Finset ℤ) (hS : ∀ z ∈ S, B ≤ |(z : ℝ)|) :
    ∑ z ∈ S, Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq) ≤
      2 * Real.exp (-3 * Real.pi * B ^ 2 / (4 * sSq)) *
        ZLattice.gaussianMass ZLattice.intLatticeReal (Real.sqrt sSq) 0 := by
  set s := Real.sqrt sSq
  have hs : 0 < s := Real.sqrt_pos.mpr hsSq
  have hs_sq : s ^ 2 = sSq := Real.sq_sqrt hsSq.le
  have htail := ZLattice.discreteGaussian_zero_norm_ge_le ZLattice.intLatticeReal s hs B hB
  rw [Module.finrank_self, pow_one, hs_sq] at htail
  have hMpos : 0 < ZLattice.gaussianMass ZLattice.intLatticeReal s 0 :=
    ZLattice.gaussianMass_pos _ s hs 0
  have hsum_le :
      ENNReal.ofReal ((∑ z ∈ S, Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq)) /
          ZLattice.gaussianMass ZLattice.intLatticeReal s 0) ≤
        (ZLattice.discreteGaussian ZLattice.intLatticeReal s hs 0).toOuterMeasure
          {z : ZLattice.intLatticeReal | B ≤ ‖(z : ℝ)‖} := by
    rw [ENNReal.ofReal_div_of_pos hMpos,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le,
      ENNReal.div_eq_inv_mul, Finset.mul_sum, PMF.toOuterMeasure_apply]
    calc
      _ = ∑ z ∈ S.image (fun n : ℤ => ZLattice.intLatticeRealEquiv n),
            ZLattice.discreteGaussian ZLattice.intLatticeReal s hs 0 z := by
        rw [Finset.sum_image fun _ _ _ _ h => ZLattice.intLatticeRealEquiv.injective h]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [ZLattice.discreteGaussian_apply, ZLattice.coe_intLatticeRealEquiv, sub_zero,
          ProbabilityTheory.gaussianWeight, Real.norm_eq_abs, sq_abs, hs_sq,
          ENNReal.div_eq_inv_mul]
      _ ≤ ∑' z : ZLattice.intLatticeReal,
            {z : ZLattice.intLatticeReal | B ≤ ‖(z : ℝ)‖}.indicator
              (ZLattice.discreteGaussian ZLattice.intLatticeReal s hs 0) z := by
        refine (Finset.sum_le_sum fun z hz => ?_).trans
          (sum_le_tsum (s := S.image (fun n : ℤ => ZLattice.intLatticeRealEquiv n)))
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
        rw [Set.indicator_of_mem]
        simpa [Real.norm_eq_abs] using hS n hn
  have hreal := hsum_le.trans htail
  ennreal_to_real at hreal
  exact (div_le_iff₀ hMpos).mp hreal

/-- Whenever `0 < sSq`, `1 ≤ tail`, and `gaussianClipRadius sSq tail ≤ 2 ^ (d - 1)`, the truncated
interval `[-2^(d - 1), 2^(d - 1))` captures at least half the full 1-D lattice Gaussian mass. -/
private theorem half_gaussianMass_le_gaussianRootMass {sSq : ℚ} (hsSq : 0 < sSq)
    {tail d : ℕ} (htail : 1 ≤ tail) (hR : gaussianClipRadius sSq tail ≤ 2 ^ (d - 1)) :
    (1 / 2 : ℝ) * ZLattice.gaussianMass ZLattice.intLatticeReal (Real.sqrt (sSq : ℝ)) 0 ≤
      gaussianRootMass (sSq : ℝ) d := by
  set s := Real.sqrt (sSq : ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hsSq)
  have hs_sq : s ^ 2 = (sSq : ℝ) := Real.sq_sqrt (by exact_mod_cast hsSq.le)
  set M := ZLattice.gaussianMass ZLattice.intLatticeReal s 0
  set K : ℕ := 2 ^ (d - 1)
  have hMpos : 0 < M := ZLattice.gaussianMass_pos _ s hs 0
  have htail_half : 2 * Real.exp (-3 * Real.pi * (K : ℝ) ^ 2 / (4 * (sSq : ℝ))) ≤ 1 / 2 := by
    have hK_gt : s < (K : ℝ) := by
      nlinarith [lt_gaussianClipRadius_sub_one sSq hsSq tail,
        show (gaussianClipRadius sSq tail : ℝ) ≤ (K : ℝ) by exact_mod_cast hR,
        show (1 : ℝ) ≤ (tail : ℝ) by exact_mod_cast htail, hs]
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    have hexp : Real.exp (-3 * Real.pi * (K : ℝ) ^ 2 / (4 * (sSq : ℝ))) ≤ Real.exp (-(9 / 4)) :=
      Real.exp_le_exp.mpr ((div_le_iff₀ (by positivity)).mpr
        (by nlinarith [Real.pi_gt_three, hs_sq, hs]))
    rw [Real.exp_neg] at hexp
    nlinarith [Real.exp_pos (9 / 4), mul_inv_cancel₀ (Real.exp_pos (9 / 4)).ne']
  let p := ZLattice.discreteGaussian ZLattice.intLatticeReal s hs 0
  let S := (Finset.Ico (-(K : ℤ)) (K : ℤ)).image fun n : ℤ => ZLattice.intLatticeRealEquiv n
  let T : Set ZLattice.intLatticeReal := {z | (K : ℝ) ≤ ‖(z : ℝ)‖}
  have hS_sum : ∑ z ∈ S, p z = ENNReal.ofReal (gaussianRootMass (sSq : ℝ) d / M) := by
    rw [Finset.sum_image fun _ _ _ _ h => ZLattice.intLatticeRealEquiv.injective h,
      ENNReal.ofReal_div_of_pos hMpos, gaussianRootMass, exactGaussianIntervalMass,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le, ENNReal.div_eq_inv_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ZLattice.discreteGaussian_apply, ZLattice.coe_intLatticeRealEquiv, sub_zero,
      ProbabilityTheory.gaussianWeight, Real.norm_eq_abs, sq_abs, hs_sq, ENNReal.div_eq_inv_mul]
  have h1 : (1 : ENNReal) ≤ ENNReal.ofReal (gaussianRootMass (sSq : ℝ) d / M + 1 / 2) := by
    rw [ENNReal.ofReal_add (div_nonneg (gaussianRootMass_pos _ _).le hMpos.le) (by norm_num)]
    calc (1 : ENNReal) = ∑' z, p z := p.tsum_coe.symm
      _ ≤ ∑' z, ((S : Set ZLattice.intLatticeReal).indicator p z + T.indicator p z) :=
        tsum_le_tsum fun z => by
          by_cases hn : -(K : ℤ) ≤ ZLattice.intLatticeRealEquiv.symm z ∧
              ZLattice.intLatticeRealEquiv.symm z < (K : ℤ)
          · exact le_self_add.trans_eq' (Set.indicator_of_mem (s := (S : Set _))
              (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, Finset.mem_Ico.mpr hn,
                ZLattice.intLatticeRealEquiv.apply_symm_apply z⟩)) p)
          · exact le_add_self.trans_eq' (Set.indicator_of_mem (s := T) (by
              change (K : ℝ) ≤ ‖(z : ℝ)‖
              rw [← ZLattice.coe_intLatticeRealEquiv_symm z, Real.norm_eq_abs]
              exact_mod_cast (show (K : ℤ) ≤ |ZLattice.intLatticeRealEquiv.symm z| from
                le_abs.mpr (by omega))) p)
      _ = (∑ z ∈ S, p z) + p.toOuterMeasure T := by
        rw [tsum_add, tsum_eq_sum (s := S) fun _ hz => Set.indicator_of_notMem hz _,
          Finset.sum_congr rfl fun _ hz => Set.indicator_of_mem (Finset.mem_coe.mpr hz) _,
          PMF.toOuterMeasure_apply]
      _ ≤ _ := by
        rw [hS_sum]
        refine add_le_add le_rfl ((ZLattice.discreteGaussian_zero_norm_ge_le _ s hs (K : ℝ)
          (Nat.cast_nonneg K)).trans ?_)
        rw [Module.finrank_self, pow_one, hs_sq]
        exact ENNReal.ofReal_le_ofReal htail_half
  have h1r := (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (div_nonneg (gaussianRootMass_pos _ _).le hMpos.le) (by norm_num))).mp
    (ENNReal.ofReal_one.symm ▸ h1)
  exact (le_div_iff₀ hMpos).mp (by linarith)

/-- Whenever `0 < sSq`, `1 ≤ tail`, and `gaussianClipRadius sSq tail ≤ 2 ^ (d - 1)`, the truncated
Gaussian mass satisfies `(1 / 2) * √sSq ≤ gaussianRootMass sSq d`. -/
private theorem half_sqrt_le_gaussianRootMass {sSq : ℚ} (hsSq : 0 < sSq)
    {tail d : ℕ} (htail : 1 ≤ tail) (hR : gaussianClipRadius sSq tail ≤ 2 ^ (d - 1)) :
    (1 / 2 : ℝ) * Real.sqrt (sSq : ℝ) ≤ gaussianRootMass (sSq : ℝ) d := by
  have hs : 0 < Real.sqrt (sSq : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hsSq)
  have hmass := Cslib.ForMathlib.ZLattice.div_covolume_le_gaussianMass_zero
    ZLattice.intLatticeReal (Real.sqrt (sSq : ℝ)) hs
  rw [Module.finrank_self, pow_one, ZLattice.covolume_intLatticeReal, div_one] at hmass
  exact (mul_le_mul_of_nonneg_left hmass (by norm_num)).trans
    (half_gaussianMass_le_gaussianRootMass hsSq htail hR)

private theorem dyadicIco_disjoint (inst : GaussianStatePrepInstance) {j : ℕ}
    {u v : BitString j} (huv : u ≠ v) :
    Disjoint (Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
        (dyadicRight (gaussianNodeInput inst j u)))
      (Finset.Ico (dyadicLeft (gaussianNodeInput inst j v))
        (dyadicRight (gaussianNodeInput inst j v))) := by
  have hne : bitsToNatBE j u ≠ bitsToNatBE j v := fun h => huv (bitsToNatBE_inj h)
  rw [Finset.disjoint_left]
  intro z hzu hzv
  rw [Finset.mem_Ico] at hzu hzv
  unfold dyadicRight dyadicLeft gaussianNodeInput at hzu hzv
  dsimp only at hzu hzv
  set step : ℤ := ((2 ^ (inst.depth - j) : ℕ) : ℤ)
  have hpos : 0 < step := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((bitsToNatBE j u : ℤ) + 1) * step ≤ (bitsToNatBE j v : ℤ) * step :=
      mul_le_mul_of_nonneg_right (by omega) hpos.le
    linarith [show ((bitsToNatBE j u : ℤ) + 1) * step =
      (bitsToNatBE j u : ℤ) * step + step by ring]
  · have hle : ((bitsToNatBE j v : ℤ) + 1) * step ≤ (bitsToNatBE j u : ℤ) * step :=
      mul_le_mul_of_nonneg_right (by omega) hpos.le
    linarith [show ((bitsToNatBE j v : ℤ) + 1) * step =
      (bitsToNatBE j v : ℤ) * step + step by ring]

private theorem dyadicIco_subset_root (inst : GaussianStatePrepInstance) {j : ℕ}
    (hj : j < inst.depth) (u : BitString j) :
    Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
        (dyadicRight (gaussianNodeInput inst j u)) ⊆
      Finset.Ico (-((2 ^ (inst.depth - 1) : ℕ) : ℤ)) ((2 ^ (inst.depth - 1) : ℕ) : ℤ) := by
  intro z hz
  rw [Finset.mem_Ico] at hz ⊢
  unfold dyadicRight dyadicLeft gaussianNodeInput at hz
  dsimp only at hz
  have hmul : (bitsToNatBE j u + 1) * 2 ^ (inst.depth - j) ≤ 2 * 2 ^ (inst.depth - 1) := by
    calc (bitsToNatBE j u + 1) * 2 ^ (inst.depth - j)
        ≤ 2 ^ j * 2 ^ (inst.depth - j) := Nat.mul_le_mul_right _ (bitsToNatBE_lt j u)
      _ = 2 ^ inst.depth := by rw [← pow_add, Nat.add_sub_cancel' hj.le]
      _ = 2 * 2 ^ (inst.depth - 1) :=
        (Nat.two_pow_pred_mul_two (by omega)).symm.trans (Nat.mul_comm _ _)
  have hmul_z : ((bitsToNatBE j u : ℤ) + 1) * ((2 ^ (inst.depth - j) : ℕ) : ℤ) ≤
      2 * ((2 ^ (inst.depth - 1) : ℕ) : ℤ) := by exact_mod_cast hmul
  have hexp : ((bitsToNatBE j u : ℤ) + 1) * ((2 ^ (inst.depth - j) : ℕ) : ℤ) =
      (bitsToNatBE j u : ℤ) * ((2 ^ (inst.depth - j) : ℕ) : ℤ) +
        ((2 ^ (inst.depth - j) : ℕ) : ℤ) := by ring
  have hnn : (0 : ℤ) ≤ (bitsToNatBE j u : ℤ) * ((2 ^ (inst.depth - j) : ℕ) : ℤ) := by positivity
  exact ⟨by linarith, by linarith⟩

private theorem dyadic_bounds_of_clip_ge (inst : GaussianStatePrepInstance) {j : ℕ}
    (hj : j < inst.depth) (hinside : 2 ^ (inst.depth - 1) ≤ gaussianClipRadius inst.sSq inst.tail)
    (u : BitString j) :
    -(gaussianClipRadius inst.sSq inst.tail : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
      dyadicRight (gaussianNodeInput inst j u) ≤ (gaussianClipRadius inst.sSq inst.tail : ℤ) := by
  have hsub := dyadicIco_subset_root inst hj u
  have hlt := (dyadicLeft_lt_dyadicMid (inp := gaussianNodeInput inst j u) hj).trans
    (dyadicMid_lt_dyadicRight hj)
  have h1 := Finset.mem_Ico.mp (hsub (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩))
  have hmem : dyadicRight (gaussianNodeInput inst j u) - 1 ∈
      Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
        (dyadicRight (gaussianNodeInput inst j u)) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have h2 := Finset.mem_Ico.mp (hsub hmem)
  omega

private theorem card_straddling_le_two (inst : GaussianStatePrepInstance) {j : ℕ} :
    let R := gaussianClipRadius inst.sSq inst.tail
    ((gaussianOverlapNodes inst j).filter fun u : BitString j =>
      ¬(-(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
        dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ))).card ≤ 2 := by
  intro R
  let S₁ := Finset.univ.filter fun u : BitString j =>
    (-(R : ℤ)) ∈ Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
      (dyadicRight (gaussianNodeInput inst j u))
  let S₂ := Finset.univ.filter fun u : BitString j =>
    (R : ℤ) ∈ Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
      (dyadicRight (gaussianNodeInput inst j u))
  have hcard1 : S₁.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by
    by_contra huv
    exact Finset.disjoint_left.mp (dyadicIco_disjoint inst huv)
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hcard2 : S₂.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by
    by_contra huv
    exact Finset.disjoint_left.mp (dyadicIco_disjoint inst huv)
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hsub : ((gaussianOverlapNodes inst j).filter fun u : BitString j =>
      ¬(-(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
        dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ))) ⊆ S₁ ∪ S₂ := by
    intro u hu
    obtain ⟨hmem, h3⟩ := Finset.mem_filter.mp hu
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hmem).2
    rw [Finset.mem_union]
    by_cases hL : dyadicLeft (gaussianNodeInput inst j u) < -(R : ℤ)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mpr ⟨by omega, h1⟩⟩)
    · exact Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le S₁ S₂).trans (Nat.add_le_add hcard1 hcard2))

/-- Dyadic-clipping geometry bound: at any level `j < inst.depth`, the number of dyadic nodes
overlapping `(-R, R)` times the clipped half-interval length `min (2 ^ (d - j - 1)) (2 * R)` is at
most `min (2 ^ (d - 1)) (5 * R)`. -/
private theorem card_gaussianOverlapNodes_mul_min_le (inst : GaussianStatePrepInstance) {j : ℕ}
    (hj : j < inst.depth) :
    let R := gaussianClipRadius inst.sSq inst.tail
    (gaussianOverlapNodes inst j).card * min (2 ^ (inst.depth - j - 1)) (2 * R) ≤
      min (2 ^ (inst.depth - 1)) (5 * R) := by
  intro R
  set C := gaussianOverlapNodes inst j
  set H := 2 ^ (inst.depth - j - 1)
  set L := min H (2 * R)
  refine le_min ?_ ?_
  · calc C.card * L
        ≤ Fintype.card (BitString j) * H :=
          Nat.mul_le_mul (Finset.card_le_univ C) (Nat.min_le_left _ _)
      _ = 2 ^ j * 2 ^ (inst.depth - j - 1) := by simp [BitString, H]
      _ = 2 ^ (inst.depth - 1) := by rw [← pow_add, show j + (inst.depth - j - 1) = inst.depth - 1
          by omega]
  · set In := C.filter fun u =>
      -(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
        dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ)
    set Str := C.filter fun u =>
      ¬(-(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
        dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ))
    have hsplit : C.card = In.card + Str.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hStr : Str.card ≤ 2 := card_straddling_le_two inst
    have hIn : In.card * (2 * H) ≤ 2 * R := by
      let I (u : BitString j) :=
        Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
          (dyadicRight (gaussianNodeInput inst j u))
      have hdisj : Set.PairwiseDisjoint (In : Set (BitString j)) I :=
        fun u _ v _ huv => dyadicIco_disjoint inst huv
      have hcardI (u : BitString j) : (I u).card = 2 * H := by
        rw [Int.card_Ico]
        unfold dyadicRight
        have hpow : 2 ^ (inst.depth - j) = 2 * 2 ^ (inst.depth - j - 1) :=
          (Nat.two_pow_pred_mul_two (by omega)).symm.trans (Nat.mul_comm _ _)
        dsimp only [gaussianNodeInput, H]
        omega
      have hsub : In.biUnion I ⊆ Finset.Ico (-(R : ℤ)) (R : ℤ) :=
        Finset.biUnion_subset.mpr fun u hu z hz => by
          have hin := (Finset.mem_filter.mp hu).2
          rw [Finset.mem_Ico] at hz ⊢
          omega
      have hbi := Finset.card_le_card hsub
      rw [Finset.card_biUnion hdisj, Int.card_Ico,
        Finset.sum_congr rfl fun u _ => hcardI u, Finset.sum_const, smul_eq_mul] at hbi
      omega
    have hInL : In.card * L ≤ R :=
      (Nat.mul_le_mul_left _ (Nat.min_le_left _ _)).trans
        (Nat.le_of_mul_le_mul_left (show 2 * (In.card * H) ≤ 2 * R by linarith) (by omega))
    have hStrL : Str.card * L ≤ 4 * R :=
      (Nat.mul_le_mul hStr (Nat.min_le_right _ _)).trans (by omega)
    rw [hsplit, Nat.add_mul]
    omega

/-- Per-node squared Euclidean branch error from
`Cslib.GaussianTreeAngles.gaussianTreeAngle_spec`. -/
private theorem gaussianTreeAngle_err_sq_le (inst : GaussianStatePrepInstance)
    (hsSq : 1 ≤ inst.sSq) (htail : 1 ≤ inst.tail) (hquad : 1 ≤ inst.quadPoints)
    {j : ℕ} (hj : j < inst.depth) (u : BitString j) :
    let R := gaussianClipRadius inst.sSq inst.tail
    let s := Real.sqrt (inst.sSq : ℝ)
    let L := min (2 ^ (inst.depth - j - 1)) (2 * R)
    let φ := dyadicHalfPiAngle inst.prec (gaussianTreeAngle (gaussianNodeInput inst j u))
    let Eu :=
      (if -(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
          dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ) then 0
        else 2 * (1 + s) * Real.exp (-Real.pi * (inst.tail : ℝ) ^ 2)) +
      (L : ℝ) / (2 : ℝ) ^ inst.prec +
      (if L ≤ inst.quadPoints then 0 else 4 * (L : ℝ) / (inst.quadPoints : ℝ))
    (Real.cos φ - gaussianIdealCos inst j u) ^ 2 +
        (Real.sin φ - gaussianIdealSin inst j u) ^ 2 ≤
      4 / (2 : ℝ) ^ (2 * inst.prec) + 8 * Eu / gaussianNodeMass inst j u := by
  intro R s L φ Eu
  have hspec := gaussianTreeAngle_spec (gaussianNodeInput inst j u) hsSq htail hquad hj
  have ham := dyadicLeft_lt_dyadicMid (inp := gaussianNodeInput inst j u) hj
  have hmb := dyadicMid_lt_dyadicRight (inp := gaussianNodeInput inst j u) hj
  have hw_eq : exactGaussianIntervalMass (inst.sSq : ℝ)
        (dyadicLeft (gaussianNodeInput inst j u)) (dyadicMid (gaussianNodeInput inst j u)) +
      exactGaussianIntervalMass (inst.sSq : ℝ)
        (dyadicMid (gaussianNodeInput inst j u)) (dyadicRight (gaussianNodeInput inst j u)) =
      gaussianNodeMass inst j u :=
    exactGaussianIntervalMass_add (inst.sSq : ℝ) ham.le hmb.le
  have hw_pos : 0 < gaussianNodeMass inst j u := exactGaussianIntervalMass_pos _ (ham.trans hmb)
  have hE_le :
      (if -(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
          dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ) then 0
        else 2 * (1 + s) * Real.exp (-Real.pi * (inst.tail : ℝ) ^ 2)) +
      (L : ℝ) / (2 : ℝ) ^ inst.prec +
      (if L ≤ inst.quadPoints then (0 : ℝ)
        else 2 * ((L : ℝ) / (inst.quadPoints : ℝ) + 1)) ≤ Eu := by
    refine add_le_add le_rfl ?_
    split_ifs with hq
    · exact le_rfl
    · have hqp : (0 : ℝ) < (inst.quadPoints : ℝ) := Nat.cast_pos.mpr hquad
      have h1le : (1 : ℝ) ≤ (L : ℝ) / (inst.quadPoints : ℝ) :=
        (one_le_div hqp).mpr (by exact_mod_cast (show inst.quadPoints ≤ L by omega))
      rw [mul_div_assoc]
      linarith
  have hsq_add {x y p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : |x| ≤ p + q) (hy : |y| ≤ p + q) :
      x ^ 2 + y ^ 2 ≤ 4 * p ^ 2 + 4 * q ^ 2 := by
    have h1 : x ^ 2 ≤ (p + q) ^ 2 := by
      rw [← sq_abs x]
      nlinarith [abs_nonneg x]
    have h2 : y ^ 2 ≤ (p + q) ^ 2 := by
      rw [← sq_abs y]
      nlinarith [abs_nonneg y]
    nlinarith [sq_nonneg (p - q)]
  have hEu_nn : 0 ≤ Eu := by
    dsimp only [Eu]
    split_ifs <;> positivity
  have hpow2 : 4 * ((2 : ℝ) ^ (-(inst.prec : ℤ))) ^ 2 = 4 / (2 : ℝ) ^ (2 * inst.prec) := by
    rw [_root_.zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm inst.prec 2, div_eq_mul_inv]
  dsimp only at hspec
  rw [show exactGaussianIntervalMass (↑(gaussianNodeInput inst j u).sSq)
        (dyadicLeft (gaussianNodeInput inst j u)) (dyadicMid (gaussianNodeInput inst j u)) +
      exactGaussianIntervalMass (↑(gaussianNodeInput inst j u).sSq)
        (dyadicMid (gaussianNodeInput inst j u)) (dyadicRight (gaussianNodeInput inst j u)) =
      gaussianNodeMass inst j u from hw_eq] at hspec
  have h1 : |Real.cos φ - gaussianIdealCos inst j u| ≤
      (2 : ℝ) ^ (-(inst.prec : ℤ)) + Real.sqrt (2 * Eu / gaussianNodeMass inst j u) :=
    hspec.1.trans (add_le_add le_rfl (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE_le (by norm_num)) hw_pos.le)))
  have h2 : |Real.sin φ - gaussianIdealSin inst j u| ≤
      (2 : ℝ) ^ (-(inst.prec : ℤ)) + Real.sqrt (2 * Eu / gaussianNodeMass inst j u) :=
    hspec.2.trans (add_le_add le_rfl (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE_le (by norm_num)) hw_pos.le)))
  have hsq := hsq_add (by positivity) (Real.sqrt_nonneg _) h1 h2
  rw [hpow2, Real.sq_sqrt (by positivity)] at hsq
  exact hsq.trans_eq (by ring)

/-- Unconditional squared Euclidean branch-error bound
`(cos φ - gaussianIdealCos)² + (sin φ - gaussianIdealSin)² ≤ 2` at any tree node. -/
private theorem gaussianTreeAngle_err_sq_le_two (inst : GaussianStatePrepInstance)
    {j : ℕ} (u : BitString j) :
    let φ := dyadicHalfPiAngle inst.prec (gaussianTreeAngle (gaussianNodeInput inst j u))
    (Real.cos φ - gaussianIdealCos inst j u) ^ 2 +
      (Real.sin φ - gaussianIdealSin inst j u) ^ 2 ≤ 2 := by
  intro φ
  set a := Real.cos φ
  set b := gaussianIdealCos inst j u
  set c := Real.sin φ
  set d := gaussianIdealSin inst j u
  have hφ : 0 ≤ φ ∧ φ ≤ Real.pi / 2 :=
    dyadicHalfPiAngle_mem_Icc (gaussianTreeAngle_le (gaussianNodeInput inst j u))
  have ha0 : 0 ≤ a := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩
  have hc0 : 0 ≤ c := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [Real.pi_pos, hφ.2])
  have ham : dyadicLeft (gaussianNodeInput inst j u) < dyadicMid (gaussianNodeInput inst j u) :=
    Int.lt_add_of_pos_right _ (by positivity)
  have hmb : dyadicMid (gaussianNodeInput inst j u) ≤ dyadicRight (gaussianNodeInput inst j u) :=
    Int.add_le_add_left (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) _
  have hw : 0 < gaussianNodeMass inst j u := exactGaussianIntervalMass_pos _ (ham.trans_le hmb)
  have hbd : b ^ 2 + d ^ 2 = 1 := by
    rw [show b ^ 2 = exactGaussianIntervalMass (inst.sSq : ℝ)
          (dyadicLeft (gaussianNodeInput inst j u)) (dyadicMid (gaussianNodeInput inst j u)) /
          gaussianNodeMass inst j u from
        Real.sq_sqrt (div_nonneg (exactGaussianIntervalMass_nonneg _ _ _) hw.le),
      show d ^ 2 = exactGaussianIntervalMass (inst.sSq : ℝ)
          (dyadicMid (gaussianNodeInput inst j u)) (dyadicRight (gaussianNodeInput inst j u)) /
          gaussianNodeMass inst j u from
        Real.sq_sqrt (div_nonneg (exactGaussianIntervalMass_nonneg _ _ _) hw.le),
      ← add_div, exactGaussianIntervalMass_add (inst.sSq : ℝ) ham.le hmb]
    exact div_self hw.ne'
  have hac : a ^ 2 + c ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hab : 0 ≤ a * b := mul_nonneg ha0 (Real.sqrt_nonneg _)
  have hcd : 0 ≤ c * d := mul_nonneg hc0 (Real.sqrt_nonneg _)
  rw [show (a - b) ^ 2 + (c - d) ^ 2 =
    (a ^ 2 + c ^ 2) + (b ^ 2 + d ^ 2) - 2 * (a * b) - 2 * (c * d) by ring]
  linarith

/-- Clipped-node weighted squared branch-error bound at level `j`. -/
private theorem sum_gaussianTree_clip_err_sq_le (inst : GaussianStatePrepInstance)
    (hsSq : 1 ≤ inst.sSq) (htail : 1 ≤ inst.tail) (hquad : 1 ≤ inst.quadPoints)
    {j : ℕ} (hj : j < inst.depth) :
    let R := gaussianClipRadius inst.sSq inst.tail
    let s := Real.sqrt (inst.sSq : ℝ)
    let Z := gaussianRootMass (inst.sSq : ℝ) inst.depth
    let M : ℕ := min (2 ^ (inst.depth - 1)) (5 * R)
    let φ (u : BitString j) :=
      dyadicHalfPiAngle inst.prec (gaussianTreeAngle (gaussianNodeInput inst j u))
    let Tnode (u : BitString j) : ℝ :=
      if -(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
          dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ)
      then 0 else 2 * (1 + s) * Real.exp (-Real.pi * (inst.tail : ℝ) ^ 2)
    ∑ u ∈ gaussianOverlapNodes inst j,
      branchingTreeAmp (gaussianIdealCos inst) (gaussianIdealSin inst) j u ^ 2 *
        ((Real.cos (φ u) - gaussianIdealCos inst j u) ^ 2 +
          (Real.sin (φ u) - gaussianIdealSin inst j u) ^ 2) ≤
      4 / (2 : ℝ) ^ (2 * inst.prec) +
      (∑ u ∈ gaussianOverlapNodes inst j, 8 * Tnode u) / Z +
      (8 * (M : ℝ) / (2 : ℝ) ^ inst.prec +
        if min (2 ^ (inst.depth - j - 1)) (2 * R) ≤ inst.quadPoints then 0
        else 32 * (M : ℝ) / (inst.quadPoints : ℝ)) / Z := by
  intro R s Z M φ Tnode
  set C := gaussianOverlapNodes inst j
  set L := min (2 ^ (inst.depth - j - 1)) (2 * R)
  have hZ : 0 < Z := gaussianRootMass_pos _ _
  have hCL : (C.card : ℝ) * (L : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast card_gaussianOverlapNodes_mul_min_le inst hj
  have hterm (u : BitString j) :
      branchingTreeAmp (gaussianIdealCos inst) (gaussianIdealSin inst) j u ^ 2 *
          ((Real.cos (φ u) - gaussianIdealCos inst j u) ^ 2 +
            (Real.sin (φ u) - gaussianIdealSin inst j u) ^ 2) ≤
        (gaussianNodeMass inst j u / Z) * (4 / (2 : ℝ) ^ (2 * inst.prec)) +
        (8 * Tnode u + 8 * ((L : ℝ) / (2 : ℝ) ^ inst.prec) +
          8 * (if L ≤ inst.quadPoints then 0 else 4 * (L : ℝ) / (inst.quadPoints : ℝ))) / Z := by
    have hw : 0 < gaussianNodeMass inst j u := exactGaussianIntervalMass_pos _
      ((dyadicLeft_lt_dyadicMid hj).trans (dyadicMid_lt_dyadicRight hj))
    rw [branchingTreeAmp_ideal inst (by omega) hj.le u, Real.sq_sqrt (div_nonneg hw.le hZ.le)]
    refine (mul_le_mul_of_nonneg_left (gaussianTreeAngle_err_sq_le inst hsSq htail hquad hj u)
      (div_nonneg hw.le hZ.le)).trans_eq ?_
    change gaussianNodeMass inst j u / Z * (4 / (2 : ℝ) ^ (2 * inst.prec) +
        8 * (Tnode u + (L : ℝ) / (2 : ℝ) ^ inst.prec +
          if L ≤ inst.quadPoints then 0 else 4 * (L : ℝ) / (inst.quadPoints : ℝ)) /
        gaussianNodeMass inst j u) = _
    field_simp [hw.ne', hZ.ne']
  have hsum_w : ∑ u ∈ C, gaussianNodeMass inst j u ≤ Z := by
    have hdisj : Set.PairwiseDisjoint (C : Set (BitString j))
        (fun u => Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
          (dyadicRight (gaussianNodeInput inst j u))) :=
      fun u _ v _ huv => dyadicIco_disjoint inst huv
    have hsub := Finset.biUnion_subset.mpr fun u (_ : u ∈ C) => dyadicIco_subset_root inst hj u
    rw [show ∑ u ∈ C, gaussianNodeMass inst j u = ∑ z ∈ C.biUnion
        (fun u => Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
          (dyadicRight (gaussianNodeInput inst j u))),
        Real.exp (-Real.pi * (z : ℝ) ^ 2 / (inst.sSq : ℝ)) from (Finset.sum_biUnion hdisj).symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
  refine (Finset.sum_le_sum fun u _ => hterm u).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, add_div, add_div, add_div]
  have h1 : (∑ u ∈ C, gaussianNodeMass inst j u) / Z * (4 / (2 : ℝ) ^ (2 * inst.prec)) ≤
      4 / (2 : ℝ) ^ (2 * inst.prec) :=
    (mul_le_mul_of_nonneg_right ((div_le_one hZ).mpr hsum_w) (by positivity)).trans_eq (one_mul _)
  have h2 : (C.card : ℝ) * (8 * ((L : ℝ) / (2 : ℝ) ^ inst.prec)) ≤
      8 * (M : ℝ) / (2 : ℝ) ^ inst.prec := by
    rw [show (C.card : ℝ) * (8 * ((L : ℝ) / (2 : ℝ) ^ inst.prec)) =
        8 * ((C.card : ℝ) * (L : ℝ)) / (2 : ℝ) ^ inst.prec by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h3 : (C.card : ℝ) * (8 * (if L ≤ inst.quadPoints then (0 : ℝ)
        else 4 * (L : ℝ) / (inst.quadPoints : ℝ))) ≤
      if L ≤ inst.quadPoints then 0 else 32 * (M : ℝ) / (inst.quadPoints : ℝ) := by
    split_ifs
    · simp
    · rw [show (C.card : ℝ) * (8 * (4 * (L : ℝ) / (inst.quadPoints : ℝ))) =
          32 * ((C.card : ℝ) * (L : ℝ)) / (inst.quadPoints : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  linarith [div_le_div_of_nonneg_right h2 hZ.le, div_le_div_of_nonneg_right h3 hZ.le]

/-- Straddling-node tail contribution at level `j`: vanishes when `2 ^ (inst.depth - 1) ≤ R`, and
is bounded by `128 * exp(-3π t² / 4)` otherwise (since at most two dyadic nodes straddle `±R`). -/
private theorem sum_gaussianTree_straddling_err_le (inst : GaussianStatePrepInstance)
    (hsSq : 1 ≤ inst.sSq) (htail : 1 ≤ inst.tail) {j : ℕ} (hj : j < inst.depth) :
    let R := gaussianClipRadius inst.sSq inst.tail
    let s := Real.sqrt (inst.sSq : ℝ)
    let Z := gaussianRootMass (inst.sSq : ℝ) inst.depth
    let Tnode (u : BitString j) : ℝ :=
      if -(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
          dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ)
      then 0 else 2 * (1 + s) * Real.exp (-Real.pi * (inst.tail : ℝ) ^ 2)
    (∑ u ∈ gaussianOverlapNodes inst j, 8 * Tnode u) / Z ≤
      if 2 ^ (inst.depth - 1) ≤ R then 0
      else 128 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) := by
  intro R s Z Tnode
  by_cases hinside : 2 ^ (inst.depth - 1) ≤ R
  · rw [ite_eq_left hinside, Finset.sum_eq_zero fun u _ => by
      simp [Tnode, R, dyadic_bounds_of_clip_ge inst hj hinside u], zero_div]
  · rw [ite_eq_right hinside]
    have hs1 : 1 ≤ s := Real.le_sqrt_of_sq_le (by cast_linarith only [hsSq])
    have hZ : 0 < Z := gaussianRootMass_pos _ _
    have hZ_s := half_sqrt_le_gaussianRootMass (lt_of_lt_of_le zero_lt_one hsSq) htail
      (by omega : R ≤ 2 ^ (inst.depth - 1))
    let Sstr := (gaussianOverlapNodes inst j).filter fun u : BitString j =>
      ¬(-(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
        dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ))
    have hfilt : ∑ u ∈ gaussianOverlapNodes inst j, 8 * Tnode u =
        ∑ _u ∈ Sstr, (16 * (1 + s) * Real.exp (-Real.pi * (inst.tail : ℝ) ^ 2)) := by
      rw [← Finset.sum_filter_of_ne (p := fun u =>
          ¬(-(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
            dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ)))]
      · refine Finset.sum_congr rfl fun u hu => ?_
        simp only [Tnode, ite_eq_right (Finset.mem_filter.mp hu).2]
        ring
      · intro u _ hne hall
        exact hne (by simp [Tnode, hall])
    have hcard : (Sstr.card : ℝ) ≤ 2 := by exact_mod_cast card_straddling_le_two inst
    have hexp : Real.exp (-Real.pi * (inst.tail : ℝ) ^ 2) ≤
        Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, sq_nonneg (inst.tail : ℝ)])
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, div_le_iff₀ hZ]
    calc (Sstr.card : ℝ) * (16 * (1 + s) * Real.exp (-Real.pi * (inst.tail : ℝ) ^ 2))
        ≤ 2 * (16 * (2 * s) * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4)) := by
          gcongr
          linarith
      _ = 128 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) * ((1 / 2 : ℝ) * s) := by ring
      _ ≤ 128 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) * Z := by gcongr

/-- Outside-node tail contribution at level `j`: vanishes when `2 ^ (inst.depth - 1) ≤ R`, and is
bounded by `8 * exp(-3π t² / 4)` otherwise. -/
private theorem sum_gaussianTree_outside_err_sq_le (inst : GaussianStatePrepInstance)
    (hsSq : 0 < inst.sSq) (htail : 1 ≤ inst.tail) {j : ℕ} (hj : j < inst.depth) :
    let R := gaussianClipRadius inst.sSq inst.tail
    let φ (u : BitString j) :=
      dyadicHalfPiAngle inst.prec (gaussianTreeAngle (gaussianNodeInput inst j u))
    ∑ u ∈ (gaussianOverlapNodes inst j)ᶜ,
      branchingTreeAmp (gaussianIdealCos inst) (gaussianIdealSin inst) j u ^ 2 *
        ((Real.cos (φ u) - gaussianIdealCos inst j u) ^ 2 +
          (Real.sin (φ u) - gaussianIdealSin inst j u) ^ 2) ≤
      if 2 ^ (inst.depth - 1) ≤ R then 0
      else 8 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) := by
  intro R φ
  set O := (gaussianOverlapNodes inst j)ᶜ
  by_cases hinside : 2 ^ (inst.depth - 1) ≤ R
  · rw [ite_eq_left hinside, show O = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun u hu => by
      simp only [O, Finset.mem_compl, gaussianOverlapNodes, Finset.mem_filter, Finset.mem_univ,
        true_and] at hu
      have hlt := (dyadicLeft_lt_dyadicMid (inp := gaussianNodeInput inst j u) hj).trans
        (dyadicMid_lt_dyadicRight hj)
      have := dyadic_bounds_of_clip_ge inst hj hinside u
      omega, Finset.sum_empty]
  · rw [ite_eq_right hinside]
    set s := Real.sqrt (inst.sSq : ℝ)
    set Z := gaussianRootMass (inst.sSq : ℝ) inst.depth
    have hsSq_r : (0 : ℝ) < (inst.sSq : ℝ) := by exact_mod_cast hsSq
    have hZ : 0 < Z := gaussianRootMass_pos _ _
    have hZ_mass := half_gaussianMass_le_gaussianRootMass hsSq htail
      (by omega : R ≤ 2 ^ (inst.depth - 1))
    have hout_mass : ∑ u ∈ O, gaussianNodeMass inst j u ≤
        2 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) *
          ZLattice.gaussianMass ZLattice.intLatticeReal s 0 := by
      let U := O.biUnion fun u =>
        Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
          (dyadicRight (gaussianNodeInput inst j u))
      rw [show ∑ u ∈ O, gaussianNodeMass inst j u =
          ∑ z ∈ U, Real.exp (-Real.pi * (z : ℝ) ^ 2 / (inst.sSq : ℝ)) from
        (Finset.sum_biUnion fun _ _ _ _ huv => dyadicIco_disjoint inst huv).symm]
      have hR_gt : (inst.tail : ℝ) * s ≤ (R : ℝ) := by
        linarith [lt_gaussianClipRadius_sub_one inst.sSq hsSq inst.tail]
      refine (sum_gaussianExp_outside_le_mass hsSq_r (B := (inst.tail : ℝ) * s)
        (by positivity) U fun z hz => ?_).trans_eq ?_
      · obtain ⟨u, hu, hzu⟩ := Finset.mem_biUnion.mp hz
        simp only [O, Finset.mem_compl, gaussianOverlapNodes, Finset.mem_filter, Finset.mem_univ,
          true_and] at hu
        rw [Finset.mem_Ico] at hzu
        exact hR_gt.trans (by exact_mod_cast (show (R : ℤ) ≤ |z| from le_abs.mpr (by omega)))
      · congr 2
        rw [mul_pow, Real.sq_sqrt hsSq_r.le]
        field_simp [hsSq_r.ne']
    calc _ ≤ ∑ u ∈ O, (gaussianNodeMass inst j u / Z) * 2 := Finset.sum_le_sum fun u _ => by
          have hnm : 0 ≤ gaussianNodeMass inst j u := exactGaussianIntervalMass_nonneg _ _ _
          rw [branchingTreeAmp_ideal inst (by omega) hj.le u, Real.sq_sqrt (div_nonneg hnm hZ.le)]
          exact mul_le_mul_of_nonneg_left (gaussianTreeAngle_err_sq_le_two inst u)
            (div_nonneg hnm hZ.le)
      _ = 2 * (∑ u ∈ O, gaussianNodeMass inst j u) / Z := by
        rw [← Finset.sum_mul, ← Finset.sum_div]
        ring
      _ ≤ 8 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) := by
        rw [div_le_iff₀ hZ]
        nlinarith [hout_mass, hZ_mass, Real.exp_pos (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4)]

/-- **`L²` accuracy of Grover–Rudolph branching with `gaussianTreeAngle`**: the `d`-level
branching-tree quantum state formed from `Cslib.GaussianTreeAngles.gaussianTreeAngle` approximates
`truncatedGaussianState W (inst.sSq : ℝ) inst.depth` within `gaussianStatePrepError inst`. -/
theorem norm_gaussianTreeState_sub_le {W : ℕ} (inst : GaussianStatePrepInstance)
    (hW : inst.depth ≤ W) (hsSq : 1 ≤ inst.sSq) (htail : 1 ≤ inst.tail)
    (hquad : 1 ≤ inst.quadPoints) (hdepth : 1 ≤ inst.depth) :
    let φ : (j : ℕ) → BitString j → ℝ := fun j u =>
      dyadicHalfPiAngle inst.prec
        (gaussianTreeAngle ⟨inst.sSq, inst.tail, inst.prec, inst.quadPoints, inst.depth, j,
          bitsToNatBE j u⟩)
    ‖(∑ x : BitString inst.depth,
        (branchingTreeAmp (fun j u => Real.cos (φ j u)) (fun j u => Real.sin (φ j u))
          inst.depth x : ℂ) • ket (inputState W (List.ofFn x))) -
      truncatedGaussianState W (inst.sSq : ℝ) inst.depth‖ ≤
      gaussianStatePrepError inst := by
  intro φ
  rw [truncatedGaussianState_eq_branchingTree W inst hdepth]
  refine (norm_branchingTreeState_sub_le hW
    (fun j u => Real.cos (φ j u)) (fun j u => Real.sin (φ j u))
    (gaussianIdealCos inst) (gaussianIdealSin inst)
    (fun _ _ _ => Real.cos_sq_add_sin_sq _)).trans ?_
  unfold gaussianStatePrepError
  dsimp only
  refine Finset.sum_le_sum fun j hj => Real.sqrt_le_sqrt ?_
  have hj' := Finset.mem_range.mp hj
  rw [← Finset.sum_add_sum_compl (gaussianOverlapNodes inst j)]
  have h1 := sum_gaussianTree_clip_err_sq_le inst hsSq htail hquad hj'
  have h2 := sum_gaussianTree_straddling_err_le inst hsSq htail hj'
  have h3 := sum_gaussianTree_outside_err_sq_le inst (lt_of_lt_of_le zero_lt_one hsSq) htail hj'
  dsimp only [φ, gaussianNodeInput] at h1 h2 h3 ⊢
  split_ifs at h1 h2 h3 ⊢ <;> linarith

/-- **Width-independent `L²` upper bound on `gaussianStatePrepError`**: whenever the clipping
radius fits in `[-2^(d-1), 2^(d-1))`
(`gaussianClipRadius inst.sSq inst.tail ≤ 2 ^ (inst.depth - 1)`), the `L²` error bound is
independent of `s = √sSq` (even for exponentially large `s`). -/
theorem gaussianStatePrepError_le_of_clipRadius_le (inst : GaussianStatePrepInstance)
    (hsSq : 1 ≤ inst.sSq) (htail : 1 ≤ inst.tail)
    (hR : gaussianClipRadius inst.sSq inst.tail ≤ 2 ^ (inst.depth - 1)) :
    gaussianStatePrepError inst ≤
      (inst.depth : ℝ) * Real.sqrt (
        4 / (2 : ℝ) ^ (2 * inst.prec) +
        136 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) +
        80 * ((inst.tail : ℝ) + 2) / (2 : ℝ) ^ inst.prec +
        320 * ((inst.tail : ℝ) + 2) / (inst.quadPoints : ℝ)) := by
  set R := gaussianClipRadius inst.sSq inst.tail
  set s := Real.sqrt (inst.sSq : ℝ)
  set Z := gaussianRootMass (inst.sSq : ℝ) inst.depth
  have hsSq0 : 0 < inst.sSq := lt_of_lt_of_le zero_lt_one hsSq
  have hs1 : 1 ≤ s := Real.le_sqrt_of_sq_le (by cast_linarith only [hsSq])
  have hZ : 0 < Z := gaussianRootMass_pos _ _
  have hZ_s := half_sqrt_le_gaussianRootMass hsSq0 htail hR
  have hR_le : (R : ℝ) ≤ ((inst.tail : ℝ) + 2) * s := by
    have h1 := gaussianClipRadius_le inst.sSq hsSq0 inst.tail
    nlinarith
  have hM_div_Z : ((min (2 ^ (inst.depth - 1)) (5 * R) : ℕ) : ℝ) / Z ≤
      10 * ((inst.tail : ℝ) + 2) := by
    have hmin : ((min (2 ^ (inst.depth - 1)) (5 * R) : ℕ) : ℝ) ≤ 5 * (R : ℝ) := by
      exact_mod_cast Nat.min_le_right (2 ^ (inst.depth - 1)) (5 * R)
    rw [div_le_iff₀ hZ]
    nlinarith [hmin, hR_le, hZ_s]
  unfold gaussianStatePrepError
  dsimp only
  calc
    _ ≤ ∑ _j ∈ Finset.range inst.depth,
          Real.sqrt (
            4 / (2 : ℝ) ^ (2 * inst.prec) +
            136 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) +
            80 * ((inst.tail : ℝ) + 2) / (2 : ℝ) ^ inst.prec +
            320 * ((inst.tail : ℝ) + 2) / (inst.quadPoints : ℝ)) := by
      refine Finset.sum_le_sum fun j _ => Real.sqrt_le_sqrt ?_
      have htail_le :
          (if 2 ^ (inst.depth - 1) ≤ R then (0 : ℝ)
            else 136 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4)) ≤
          136 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) := by
        split_ifs
        · positivity
        · exact le_rfl
      have hp_le : 8 * ((min (2 ^ (inst.depth - 1)) (5 * R) : ℕ) : ℝ) /
            (2 : ℝ) ^ inst.prec / Z ≤
          80 * ((inst.tail : ℝ) + 2) / (2 : ℝ) ^ inst.prec := by
        rw [show 8 * ((min (2 ^ (inst.depth - 1)) (5 * R) : ℕ) : ℝ) / (2 : ℝ) ^ inst.prec / Z =
            8 * (((min (2 ^ (inst.depth - 1)) (5 * R) : ℕ) : ℝ) / Z) / (2 : ℝ) ^ inst.prec by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hq_le :
          (if min (2 ^ (inst.depth - j - 1)) (2 * R) ≤ inst.quadPoints then (0 : ℝ)
            else 32 * ((min (2 ^ (inst.depth - 1)) (5 * R) : ℕ) : ℝ) /
              (inst.quadPoints : ℝ)) / Z ≤
          320 * ((inst.tail : ℝ) + 2) / (inst.quadPoints : ℝ) := by
        split_ifs
        · rw [zero_div]
          positivity
        · rw [show 32 * ((min (2 ^ (inst.depth - 1)) (5 * R) : ℕ) : ℝ) /
              (inst.quadPoints : ℝ) / Z =
              32 * (((min (2 ^ (inst.depth - 1)) (5 * R) : ℕ) : ℝ) / Z) /
                (inst.quadPoints : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      rw [add_div]
      linarith
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### 5. Uniform polynomial-time 1-D discrete Gaussian state-preparation family -/

private theorem dyadicAngle_ofList_lowBits_eq_halfPiAngle (prec m : ℕ) (hm : m ≤ 2 ^ prec) :
    dyadicAngle ((BitString.equivFin (prec + 1)
        (BitString.ofList (prec + 1) (BitString.lowBits (prec + 1) m)) : ℕ) : ℤ) (prec + 1) / 2 =
      dyadicHalfPiAngle prec m := by
  have hm_lt : m < 2 ^ (prec + 1) := by
    have hpos : 0 < 2 ^ prec := Nat.two_pow_pos prec
    rw [pow_succ']
    omega
  rw [BitString.lowBits_eq_ofFn_equivFin_symm (prec + 1) ⟨m, hm_lt⟩,
    BitString.ofList_ofFn, Equiv.apply_symm_apply, dyadicAngle, dyadicHalfPiAngle]
  push_cast
  ring

/-- Intermediate step toward `#1213` (`ROADMAP.md` line 45, Regev's quantum worst-case to
average-case LWE reduction, after `[Regev2009]`): uniform polynomial-time 1-D Grover–Rudolph
discrete Gaussian quantum state preparation over the unbounded-precision dyadic gate set
`DyadicGateCode`.

Produces a polynomial-time uniform circuit family `(width, gates)` parameterized by
`GaussianStatePrepInstance` (binary `sSq`, unary `tail`, `prec`, `quadPoints`, `depth`) with
polynomial qubit and gate-count bounds, well-formed `DyadicGateCode` circuits, and certified `L²`
amplitude accuracy `≤ gaussianStatePrepError inst` against `truncatedGaussianState` (with every
angle and ancilla qubit cleanly restored to `|0⟩`).

**Scope.** Uses unbounded-precision dyadic rotations (`DyadicGateCode`), not a finite universal
gate set; prepares a finite-parameter 1-D truncated discrete Gaussian state, not `n`-D
lattice/coset states, QFT/BDD-to-DGS steps, or asymptotic `GapSVP`/`SIVP` reductions (tracked in
`#1213`). -/
theorem exists_gaussianStatePrepFamily :
    ∃ (width : GaussianStatePrepInstance → ℕ)
      (gates : GaussianStatePrepInstance → List DyadicGateCode)
      (polyWidth polyGates : Polynomial ℕ),
      ComputableInPolyTime width encGaussianStatePrepInstance encUnary ∧
      ComputableInPolyTime gates encGaussianStatePrepInstance (encList encDyadicGateCode) ∧
      (∀ inst, inst.depth + (inst.prec + 1) ≤ width inst) ∧
      (∀ inst, width inst ≤ polyWidth.eval (encGaussianStatePrepInstance inst).length) ∧
      (∀ inst, (gates inst).length ≤ polyGates.eval (encGaussianStatePrepInstance inst).length) ∧
      (∀ inst, ∀ g ∈ gates inst, g.WellFormed (width inst)) ∧
      (∀ inst, 1 ≤ inst.sSq → 1 ≤ inst.tail → 1 ≤ inst.quadPoints → 1 ≤ inst.depth →
        ‖Circuit.run (Circuit.ofDyadicCodes (width inst) (gates inst))
            (inputState (width inst) []) -
          truncatedGaussianState (width inst) (inst.sSq : ℝ) inst.depth‖ ≤
          gaussianStatePrepError inst) := by
  obtain ⟨w₀, C₀, _, hw₀, hC₀, _, _, hcls₀, hket₀⟩ := exists_reversibleXorFamily_param
    (enc := encProd encGaussianStatePrepInstance encUnary)
    (n := fun p => p.1.depth) (m := fun p => p.1.prec + 1)
    (F := fun p => gaussianLevelAngleBits p.1.1 p.1.2 p.2)
    (by polytime) (by polytime) computableInPolyTime_gaussianLevelAngleBits
  let width : GaussianStatePrepInstance → ℕ := fun inst =>
    max (inst.depth + (inst.prec + 1))
      (((List.range inst.depth).map fun j => w₀ (inst, j)).foldl max 0)
  let gates : GaussianStatePrepInstance → List DyadicGateCode := fun inst =>
    groverRudolphCodes inst.depth (inst.prec + 1) (inst.prec + 1) fun j => C₀ (inst, j)
  have hwidth_pt : ComputableInPolyTime width encGaussianStatePrepInstance encUnary :=
    ComputableInPolyTime.unary_max' (by polytime)
      ((ComputableInPolyTime.unary_foldl_max 0).comp
        (ComputableInPolyTime.mapWithInput (by polytime) hw₀))
  have hgates_pt : ComputableInPolyTime gates encGaussianStatePrepInstance
      (encList encDyadicGateCode) := by
    have hemb := (ComputableInPolyTime.map (by polytime : ComputableInPolyTime
      (fun g : GateCode => DyadicGateCode.base ⟨false, g⟩) encGateCode encDyadicGateCode)).comp hC₀
    exact ComputableInPolyTime.flatMapWithInput (by polytime)
      ((ComputableInPolyTime.listAppend encDyadicGateCode).comp
        (((ComputableInPolyTime.listAppend encDyadicGateCode).comp
          (hemb.prod (by polytime))).prod hemb))
  obtain ⟨polyWidth, hpolyWidth⟩ := (ComputableInPolyTime.polyBounded hwidth_pt).exists_polynomial
  obtain ⟨polyGates, hpolyGates⟩ := (ComputableInPolyTime.polyBounded
    ((ComputableInPolyTime.length_list encDyadicGateCode).comp hgates_pt)).exists_polynomial
  have hw_le (inst : GaussianStatePrepInstance) {j : ℕ} (hj : j < inst.depth) :
      w₀ (inst, j) ≤ width inst :=
    ((List.max_le_iff (l := 0 :: (List.range inst.depth).map fun j => w₀ (inst, j)) (by simp)).mp
      le_rfl _ (List.mem_cons_of_mem 0 (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))).trans
      (le_max_right _ _)
  refine ⟨width, gates, polyWidth, polyGates, hwidth_pt, hgates_pt,
    fun inst => le_max_left _ _, hpolyWidth, hpolyGates, fun inst =>
      wellFormed_groverRudolphCodes (le_max_left _ _) fun j hj g hg =>
        (hcls₀ (inst, j) g hg).2.mono (hw_le inst hj),
    fun inst hsSq htail hquad hdepth => ?_⟩
  let angleBits : (j : ℕ) → BitString j → BitString (inst.prec + 1) := fun j u =>
    BitString.ofList (inst.prec + 1)
      (BitString.lowBits (inst.prec + 1) (gaussianTreeAngle (gaussianNodeInput inst j u)))
  have horacles : ∀ j (hj : j < inst.depth) (x : BitString inst.depth)
      (y : BitString (inst.prec + 1)),
      (Circuit.ofCodes (width inst) (C₀ (inst, j))).eval
        (ket (inputState (width inst) (List.ofFn x ++ List.ofFn y))) =
      ket (inputState (width inst) (List.ofFn x ++
        List.ofFn (y + angleBits j (fun i : Fin j => x ⟨i.val, by omega⟩)))) := fun j hj x y => by
    have htake : (List.ofFn x).take j = List.ofFn (fun i : Fin j => x ⟨i.val, by omega⟩) :=
      List.ext_getElem (by simp [hj.le]) fun _ _ _ => by simp
    simpa only [angleBits, gaussianLevelAngleBits, gaussianNodeInput, htake,
      bitsToNatBE_eq_binaryValue] using hket₀ (inst, j) (width inst) (hw_le inst hj) x y
  have hphi (j : ℕ) (u : BitString j) :
      dyadicAngle ((BitString.equivFin (inst.prec + 1) (angleBits j u) : ℕ) : ℤ)
          (inst.prec + 1) / 2 =
        dyadicHalfPiAngle inst.prec (gaussianTreeAngle (gaussianNodeInput inst j u)) :=
    dyadicAngle_ofList_lowBits_eq_halfPiAngle inst.prec _
      (show gaussianTreeAngle (gaussianNodeInput inst j u) ≤ 2 ^ inst.prec from
        gaussianTreeAngle_le _)
  rw [run_groverRudolphCodes (le_max_left _ _) le_rfl horacles]
  simp_rw [hphi]
  exact norm_gaussianTreeState_sub_le inst ((Nat.le_add_right _ _).trans (le_max_left _ _))
    hsSq htail hquad hdepth

/-! ### 6. Concrete non-vacuous witnesses -/

/-- Exact 2-qubit controlled `R_y(π)` witness: `ctrlRotYCodes 0 1 1 1` is well formed with 4 gates,
leaves `|0, 0⟩` fixed, and rotates `|1, 0⟩` to `|1, 1⟩` (since `cos(π/2) = 0, sin(π/2) = 1`). -/
private example :
    (∀ g ∈ ctrlRotYCodes 0 1 1 1, g.WellFormed 2) ∧
    (ctrlRotYCodes 0 1 1 1).length = 4 ∧
    Circuit.eval (Circuit.ofDyadicCodes 2 (ctrlRotYCodes 0 1 1 1)) (ket ![false, false]) =
      ket ![false, false] ∧
    Circuit.eval (Circuit.ofDyadicCodes 2 (ctrlRotYCodes 0 1 1 1)) (ket ![true, false]) =
      ket ![true, true] := by
  refine ⟨wellFormed_ctrlRotYCodes (by omega) (by omega) (by omega), length_ctrlRotYCodes ..,
    ?_, ?_⟩
  · rw [eval_ctrlRotYCodes_ket (W := 2) (by omega) (by omega) (by omega),
      show (![false, false] : Fin 2 → Bool) ⟨0, by omega⟩ = false from rfl]
    simp
  · rw [eval_ctrlRotYCodes_ket (W := 2) (by omega) (by omega) (by omega),
      show (![true, false] : Fin 2 → Bool) ⟨0, by omega⟩ = true from rfl,
      ite_eq_left rfl, eval_rotY_wire1_ket_false ⟨1, by omega⟩ _ rfl]
    have hang : dyadicAngle 1 1 / 2 = Real.pi / 2 := by
      simp only [dyadicAngle, Int.cast_one, mul_one, pow_one]
      ring
    have hupd : Function.update ![true, false] ⟨1, by omega⟩ true = ![true, true] := by
      funext i
      fin_cases i <;> rfl
    rw [hang, Real.cos_pi_div_two, Real.sin_pi_div_two, hupd]
    simp

/-- Exact 3-qubit register-controlled `R_y` witness (`k = 2, logDen = 2`): with LSB-first angle
register `[false, true]` (value `2`, angle `2π · 2 / 4 = π`) on wires `1, 2` and target wire `0`
initialized to `|0⟩`, `regCtrlRotYCodes 1 2 0 2` (8 gates) maps `|0, 0, 1⟩` to `|1, 0, 1⟩`. -/
private example :
    (∀ g ∈ regCtrlRotYCodes 1 2 0 2, g.WellFormed 3) ∧
    (regCtrlRotYCodes 1 2 0 2).length = 8 ∧
    Circuit.eval (Circuit.ofDyadicCodes 3 (regCtrlRotYCodes 1 2 0 2))
        (ket ![false, false, true]) =
      ket ![true, false, true] := by
  refine ⟨wellFormed_regCtrlRotYCodes (by omega) (by omega) (Or.inl (by omega)),
    length_regCtrlRotYCodes .., ?_⟩
  rw [eval_regCtrlRotYCodes_ket (by omega) (by omega) (Or.inl (by omega)) le_rfl,
    eval_rotY_wire1_ket_false ⟨0, by omega⟩ _ rfl]
  have hval : (BitString.equivFin 2
      (fun r : Fin 2 => (![false, false, true] : Fin 3 → Bool) ⟨1 + r.val, by omega⟩) : ℕ) = 2 := by
    decide
  have hang : dyadicAngle ((2 : ℕ) : ℤ) 2 / 2 = Real.pi / 2 := by
    simp only [dyadicAngle]
    ring
  have hupd : Function.update ![false, false, true] ⟨0, by omega⟩ true = ![true, false, true] := by
    funext i
    fin_cases i <;> rfl
  rw [hval, hang, Real.cos_pi_div_two, Real.sin_pi_div_two, hupd]
  simp

/-- End-to-end 1-level `groverRudolphCodes` witness (`d = 1, k = 2, logDen = 2`): a 1-gate NOT
oracle on wire `2` computes angle value `2` (`R_y(π)`), rotates state wire `0` from `|0⟩` to `|1⟩`,
and uncomputes the angle register cleanly back to `|0, 0⟩` in `10` gates. -/
private example :
    let oracles : ℕ → List GateCode := fun _ => [⟨false, 2, []⟩]
    (∀ g ∈ groverRudolphCodes 1 2 2 oracles, g.WellFormed 3) ∧
    (groverRudolphCodes 1 2 2 oracles).length = 10 ∧
    Circuit.run (Circuit.ofDyadicCodes 3 (groverRudolphCodes 1 2 2 oracles)) (inputState 3 []) =
      ket (inputState 3 [true]) := by
  intro oracles
  have hcls : ∀ j < 1, GateCode.IsClassical 3 (oracles j) := fun _ _ =>
    GateCode.IsClassical.cons.mpr ⟨⟨rfl, by simp [GateCode.WellFormed]⟩, fun _ h => by simp at h⟩
  refine ⟨wellFormed_groverRudolphCodes (by omega) fun j hj g hg => (hcls j hj g hg).2, ?_, ?_⟩
  · rw [length_groverRudolphCodes]
    simp [oracles]
  · let ang : (j : ℕ) → BitString j → BitString 2 := fun _ _ => ![false, true]
    have horacles : ∀ j (hj : j < 1) (x : BitString 1) (y : BitString 2),
        (Circuit.ofCodes 3 (oracles j)).eval
          (ket (inputState 3 (List.ofFn x ++ List.ofFn y))) =
        ket (inputState 3 (List.ofFn x ++
          List.ofFn (y + ang j (fun i : Fin j => x ⟨i.val, by omega⟩)))) := fun j hj x y => by
      rw [Circuit.eval_ofCodes_ket (hcls j hj)]
      congr 1
      funext p
      fin_cases p
      · simp [oracles, GateCode.classicalStep, inputState]
      · simp only [oracles, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
          GateCode.classicalStep, show 2 < 3 by omega, ↓reduceDIte, List.all_nil, inputState,
          List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append, List.getD_cons_succ,
          List.getD_cons_zero, Pi.add_apply, ang, Matrix.cons_val_zero]
        cases y 0 <;> rfl
      · suffices y 1 = !y 1 + true by
          simpa [oracles, GateCode.classicalStep, inputState, ang,
            Matrix.vecHead, Matrix.vecTail] using this
        cases y 1 <;> rfl
    rw [run_groverRudolphCodes (by omega) le_rfl horacles]
    have hval : (BitString.equivFin 2 (![false, true] : BitString 2) : ℕ) = 2 := by decide
    have hang : dyadicAngle ((2 : ℕ) : ℤ) 2 / 2 = Real.pi / 2 := by
      simp only [dyadicAngle]
      ring
    have hu (b : Bool) : (Equiv.funUnique (Fin 1) Bool).symm b 0 = b := rfl
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
    simp only [branchingTreeAmp, ang, hval, hang, Real.cos_pi_div_two, Real.sin_pi_div_two,
      one_mul, Fin.last_zero, List.ofFn_succ, List.ofFn_zero, hu, ↓reduceIte, Bool.false_eq_true,
      Complex.ofReal_zero, zero_smul, Complex.ofReal_one, one_smul, add_zero]

/-- Concrete exact-sum regime numerical witness (`sSq = 16, tail = 2, prec = 14, quadPoints = 8,
depth = 4`): `2^(d-1) = 8 ≤ R = 10` and `L ≤ quadPoints`, so tail and quadrature errors vanish and
`gaussianStatePrepError` is strictly below `1 / 2`. -/
private example :
    gaussianStatePrepError ⟨16, 2, 14, 8, 4⟩ < 1 / 2 := by
  have hR : gaussianClipRadius (16 : ℚ) 2 = 10 := by
    norm_num [gaussianClipRadius]
    exact Nat.sqrt_eq' 8
  have hZ : (1 : ℝ) ≤ gaussianRootMass ((16 : ℚ) : ℝ) 4 := by
    have hmem : (0 : ℤ) ∈ Finset.Ico (-((2 ^ (4 - 1) : ℕ) : ℤ)) ((2 ^ (4 - 1) : ℕ) : ℤ) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have h0 : Real.exp (-Real.pi * ((0 : ℤ) : ℝ) ^ 2 / ((16 : ℚ) : ℝ)) = 1 := by simp
    exact h0 ▸ Finset.single_le_sum
      (f := fun z : ℤ => Real.exp (-Real.pi * (z : ℝ) ^ 2 / ((16 : ℚ) : ℝ)))
      (fun _ _ => (Real.exp_pos _).le) hmem
  unfold gaussianStatePrepError
  dsimp only
  calc
    _ < ∑ _j ∈ Finset.range 4, (1 / 8 : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hpow : 2 ^ (4 - j - 1) ≤ 8 := by interval_cases j <;> norm_num
      have hmin_q : min (2 ^ (4 - j - 1)) (2 * 10) ≤ 8 := (Nat.min_le_left _ _).trans hpow
      rw [hR, ite_eq_left (by norm_num : 2 ^ (4 - 1) ≤ 10), ite_eq_left hmin_q, add_zero, add_zero]
      refine (Real.sqrt_lt' (by norm_num)).mpr ?_
      have hmin8 : ((min (2 ^ (4 - 1)) (5 * 10) : ℕ) : ℝ) = 8 := by norm_num
      rw [hmin8]
      have hdiv : 8 * (8 : ℝ) / (2 : ℝ) ^ 14 / gaussianRootMass ((16 : ℚ) : ℝ) 4 ≤
          64 / (2 : ℝ) ^ 14 :=
        (div_le_self (by positivity) hZ).trans_eq (by norm_num)
      linarith [hdiv, show (4 : ℝ) / (2 : ℝ) ^ (2 * 14) + 64 / (2 : ℝ) ^ 14 <
        (1 / 8 : ℝ) ^ 2 by norm_num]
    _ = 1 / 2 := by norm_num

/-- Exponentially large width witness (`sSq = 2 ^ 200`, i.e., `s = 2 ^ 100`, `depth = 104`,
`tail = 4`, `prec = 30`, `quadPoints = 10 ^ 10`): `gaussianStatePrepError_le_of_clipRadius_le`
certifies `L²` error strictly below `1 / 10` even when `s` is exponential in the bit-length. -/
private example :
    gaussianStatePrepError ⟨(2 ^ 200 : ℚ), 4, 30, 10 ^ 10, 104⟩ < 1 / 10 := by
  let inst : GaussianStatePrepInstance := ⟨(2 ^ 200 : ℚ), 4, 30, 10 ^ 10, 104⟩
  have hR : gaussianClipRadius inst.sSq inst.tail ≤ 2 ^ (inst.depth - 1) := by
    have hle : (gaussianClipRadius inst.sSq inst.tail : ℝ) ≤
        (4 : ℝ) * Real.sqrt (inst.sSq : ℝ) + 2 :=
      gaussianClipRadius_le inst.sSq (by norm_num [inst]) 4
    have hsqrt : Real.sqrt (inst.sSq : ℝ) = (2 : ℝ) ^ 100 := by
      have : (inst.sSq : ℝ) = ((2 : ℝ) ^ 100) ^ 2 := by norm_num [inst]
      rw [this, Real.sqrt_sq (by positivity)]
    rw [hsqrt] at hle
    exact_mod_cast (hle.trans (by norm_num : (4 : ℝ) * (2 : ℝ) ^ 100 + 2 ≤ (2 : ℝ) ^ (104 - 1)))
  have hbound := gaussianStatePrepError_le_of_clipRadius_le inst (by norm_num [inst]) (by decide) hR
  have hexp : Real.exp (-3 * Real.pi * (4 : ℝ) ^ 2 / 4) ≤ 1 / 10 ^ 9 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    have hge : (10 ^ 9 : ℝ) ≤ Real.exp 36 := by
      calc (10 ^ 9 : ℝ) ≤ (20 : ℝ) ^ 9 := by norm_num
        _ ≤ Real.exp 4 ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith) 9
        _ = Real.exp 36 := by
          rw [← Real.exp_natCast_mul]
          norm_num
    have hle : Real.exp (-3 * Real.pi * (4 : ℝ) ^ 2 / 4) ≤ Real.exp (-36) :=
      Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three])
    rw [one_div]
    exact hle.trans (Real.exp_neg 36 ▸ inv_anti₀ (by positivity) hge)
  dsimp only [inst] at hbound ⊢
  refine hbound.trans_lt ?_
  have hsqrt_lt : Real.sqrt (
      4 / (2 : ℝ) ^ (2 * 30) + 136 * Real.exp (-3 * Real.pi * (4 : ℝ) ^ 2 / 4) +
      80 * ((4 : ℝ) + 2) / (2 : ℝ) ^ 30 + 320 * ((4 : ℝ) + 2) / (10 ^ 10 : ℝ)) < 1 / 1040 := by
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    have hnum : (4 : ℝ) / (2 : ℝ) ^ (2 * 30) + 136 * (1 / 10 ^ 9) +
        80 * ((4 : ℝ) + 2) / (2 : ℝ) ^ 30 + 320 * ((4 : ℝ) + 2) / (10 ^ 10 : ℝ) <
        (1 / 1040 : ℝ) ^ 2 := by norm_num
    linarith
  push_cast
  linarith [hsqrt_lt]

end Cslib.Quantum
