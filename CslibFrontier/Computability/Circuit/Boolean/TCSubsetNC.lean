/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
public import CslibFrontier.Computability.Circuit.Boolean.Multiplicity
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Muroga
import CslibFrontier.Computability.Circuit.Boolean.WeightedThresholdNC
import Mathlib.Data.Nat.Size

/-!
# `TCⁱ ⊆ NCⁱ⁺¹`

For the nonuniform gate-counted classes, a polynomial-size majority circuit of depth
`O((log n)^i)` has an equivalent polynomial-size De Morgan circuit of depth `O((log n)^(i+1))`,
even when a majority gate reads a wire arbitrarily many times. Both the per-circuit simulation and
the hierarchy inclusions are obtained by embedding majority gates into real-weight threshold gates
via `Threshold.ofMajority` and applying `WeightedThresholdNC`; the per-gate small-weight majority
realization `Unbounded.smallMajority` (via `WeightedThreshold.exists_intLtfEval_eq_ltfEval`) is
also retained for constant-depth wire-bounded `TC⁰` simulations (`TC0Wires`).

## Main results

* `Cslib.Circuits.Boolean.Unbounded.smallMajority`,
  `Cslib.Circuits.Boolean.Unbounded.interpretation_smallMajority`,
  `Cslib.Circuits.Boolean.Unbounded.width_smallMajority_le`: Muroga small-weight integer
  realization of a multiplicity majority gate with quadratic word-width bound.
* `Cslib.Circuits.Boolean.Unbounded.exists_deMorgan_simulation_tc` bounds the size and depth
  of the simulation of each circuit, including circuits on empty input.
* `Cslib.Circuits.Boolean.TC_subset_NC_succ` and `Cslib.Circuits.Boolean.TC0_subset_NC_one`
  give the nonuniform class containments.
-/

public section

namespace Cslib.Circuits.Boolean

namespace Unbounded

open Finset

/-- Majority count predicate on `total` wires with `count` true wires. -/
@[expose] def majorityCount (total count : ℕ) : Bool := decide ((total + 1) / 2 ≤ count)

/-- A strict integer threshold gate realizing majority on the normalized multiplicities `mult`. -/
@[expose] noncomputable def smallMajority {N : ℕ} (mult : Fin N → ℕ) : IntThreshold.Op :=
  let h := WeightedThreshold.exists_intLtfEval_eq_ltfEval
    (fun i => (mult i : ℝ)) ((((∑ i, mult i) + 1) / 2 : ℕ) : ℝ)
  ⟨N, h.choose, h.choose_spec.choose⟩

/-- `smallMajority mult` computes majority with respect to the multiplicities `mult`. -/
theorem interpretation_smallMajority {N : ℕ} (mult : Fin N → ℕ) (x : Fin N → Bool) :
    IntThreshold.interpretation (smallMajority mult) x =
      majorityCount (∑ i, mult i) (multWeight mult x) := by
  have hspec := (WeightedThreshold.exists_intLtfEval_eq_ltfEval
    (fun i => (mult i : ℝ)) ((((∑ i, mult i) + 1) / 2 : ℕ) : ℝ)).choose_spec.choose_spec.2.1 x
  refine hspec.trans ?_
  simp only [WeightedThreshold.ltfEval, majorityCount, multWeight, ← Nat.cast_mul, ← Nat.cast_sum,
    Nat.cast_le]
  rfl

/-- The factorial weight bound gives a quadratic word-width bound for `smallMajority mult`. -/
theorem width_smallMajority_le {N K : ℕ} (mult : Fin N → ℕ) (hK : N ≤ K) :
    (smallMajority mult).width ≤ (K + 2) ^ 2 := by
  have hspec := (WeightedThreshold.exists_intLtfEval_eq_ltfEval
    (fun i => (mult i : ℝ)) ((((∑ i, mult i) + 1) / 2 : ℕ) : ℝ)).choose_spec.choose_spec
  refine ((smallMajority mult).width_le (B := (N + 1).factorial)
    (fun i => (Int.abs_eq_natAbs _).trans_le (Nat.cast_le.mpr (hspec.2.2.2.1 i)))
    ((Int.abs_eq_natAbs _).trans_le (Nat.cast_le.mpr hspec.2.2.2.2.1))).trans (Nat.size_le.mpr ?_)
  have hlog : Nat.log 2 (N + 1) ≤ N :=
    Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (Nat.succ_ne_zero N)).2
      Nat.lt_two_pow_self)
  have hfac : (N + 1).factorial + 1 ≤ 2 ^ (N * (N + 1) + 1) := by
    have h1 := (WeightedThreshold.factorial_succ_le_two_pow N).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left N (Nat.add_le_add_right hlog 1)))
    have hpos : 0 < 2 ^ (N * (N + 1)) := Nat.two_pow_pos _
    rw [pow_succ]
    omega
  have hmul : 2 * N + 2 ≤ 2 ^ (N + 1) := by
    have := Nat.lt_two_pow_self (n := N)
    rw [pow_succ]
    omega
  have hexp : (N + 1) + (N * (N + 1) + 1) < (K + 2) ^ 2 := by
    have hmulK := Nat.mul_le_mul hK (Nat.add_le_add_right hK 1)
    have hsq : (K + 2) ^ 2 = K * (K + 1) + 3 * K + 4 := by
      rw [sq, Nat.mul_succ, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  exact ((Nat.mul_le_mul hmul hfac).trans_eq (pow_add 2 _ _).symm).trans_lt
    (Nat.pow_lt_pow_right (by decide) hexp)

/-- **De Morgan circuits simulate `TC` circuits**: a `TC` circuit with `n` inputs, `s` gates and
depth `d` has an equivalent De Morgan circuit with at most
`s · 70 (K + 1) ((K + 2) ^ 2 + 2) ^ 2` gates and depth at most
`(9 + 2 ⌈log₂ ((K + 2) ^ 2 + 2)⌉ + 12 ⌈log₂ (K + 1)⌉) d`, where `K = n + s`. -/
theorem exists_deMorgan_simulation_tc {n m : ℕ} (C : Circuit extSignature n m) :
    ∃ D : Circuit Boolean.signature n m,
      D.eval Boolean.interpretation = C.eval (extInterpretation majority) ∧
      D.size ≤ C.size * (70 * (n + C.size + 1) * ((n + C.size + 2) ^ 2 + 2) ^ 2) ∧
      D.depth ≤ (9 + 2 * Nat.clog 2 ((n + C.size + 2) ^ 2 + 2) +
        12 * Nat.clog 2 (n + C.size + 1)) * C.depth := by
  obtain ⟨D, hDe, hDs, hDd⟩ := Threshold.exists_deMorgan_simulation (C.mapOp Threshold.ofMajority)
  exact ⟨D, hDe.trans (funext fun x => Circuit.eval_mapOp C x),
    by simpa only [Circuit.size_mapOp] using hDs,
    by simpa only [Circuit.size_mapOp, Circuit.depth_mapOp] using hDd⟩

end Unbounded

/-- For gate-counted nonuniform families, a polynomial-size majority circuit of depth
`O((log n)^i)` on each input length has a polynomial-size De Morgan simulation of depth
`O((log n)^(i+1))`, even when gates read the same wire arbitrarily many times. -/
theorem TC_subset_NC_succ (i : ℕ) : TC i ⊆ NC (i + 1) :=
  (PolylogDepth.mono (J := Threshold.interpretation) Threshold.ofMajority).trans
    (Threshold.polylogDepth_subset_NC_succ i)

/-- **TC⁰ ⊆ NC¹**. -/
theorem TC0_subset_NC_one : TC0 ⊆ NC 1 :=
  TC_zero.symm.subset.trans (TC_subset_NC_succ 0)

end Cslib.Circuits.Boolean
