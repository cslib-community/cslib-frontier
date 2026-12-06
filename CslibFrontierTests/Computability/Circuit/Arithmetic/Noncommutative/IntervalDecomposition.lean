/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.IntervalDecomposition
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs

/-!
# Tests for Noncommutative Interval Decomposition and Permanent/Determinant Projections

Concrete witnesses for `BalancedInterval` counts (including the tight `d = 6` bound and the
sharp `d = 5` counterexample showing why `d = 4 ∨ 6 ≤ d` is required), `noncommPermanent` and
`cayleyDeterminant` circuits at `N = 2` (including `ZMod 2` and the `N = 0, m = 0` boundary),
and `exists_interval_decomposition_of_circuit`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.IntervalDecomposition

open Cslib.Circuits Cslib.Circuits.Arithmetic FreeAlgebra

/-! ### `BalancedInterval` cardinality and boundary sharpness -/

/-- Exact counts at `d = 4` (`3 ≤ 4`) and `d = 6` (`7 ≤ 9`), plus the `d = 5` boundary showing
`card (BalancedInterval 5) = 7 > 5 ^ 2 / 4 = 6`. -/
example :
    Fintype.card (BalancedInterval 4) = 3 ∧
    Fintype.card (BalancedInterval 6) = 7 ∧
    Fintype.card (BalancedInterval 5) = 7 := by
  simp only [BalancedInterval.card_eq_sum]
  decide

/-! ### Concrete `N = 2` circuits for `noncommPermanent` and `cayleyDeterminant` -/

private def perm2Circuit (K : Type*) : Circuit (arithSignature K) 4 1 :=
  let p0 : Program (arithSignature K) 4 1 := Program.empty.gate ⟨.mul, ![.input 0, .input 3]⟩
  let p1 : Program (arithSignature K) 4 2 := p0.gate ⟨.mul, ![.input 1, .input 2]⟩
  let p2 : Program (arithSignature K) 4 3 := p1.gate ⟨.add, ![.gate 0, .gate 1]⟩
  ⟨p2, fun _ => .gate 2⟩

private theorem perm2Circuit_mulCost (K : Type*) :
    (perm2Circuit K).program.cost ArithOp.mulCost = 2 := by
  rfl

private theorem perm2Circuit_noncommPolynomial (K : Type*) [CommSemiring K] :
    (perm2Circuit K).noncommPolynomial 0 = noncommPermanent K 2 := by
  have hL : (perm2Circuit K).noncommPolynomial 0 =
      ι K 0 * ι K 3 + ι K 1 * ι K 2 := by
    rw [Circuit.noncommPolynomial_eq_eval]
    let p0 : Program (arithSignature K) 4 1 := Program.empty.gate ⟨.mul, ![.input 0, .input 3]⟩
    let p1 : Program (arithSignature K) 4 2 := p0.gate ⟨.mul, ![.input 1, .input 2]⟩
    let p2 : Program (arithSignature K) 4 3 := p1.gate ⟨.add, ![.gate 0, .gate 1]⟩
    let I := arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin 4)))
    have hp0 : p0.eval I (ι K) 0 = ι K 0 * ι K 3 := by
      change p0.eval I (ι K) (Fin.last 0) = _
      rw [Program.eval_gate_last]
      simp [Line.eval, I]
    have hp1 : p1.eval I (ι K) 1 = ι K 1 * ι K 2 := by
      change p1.eval I (ι K) (Fin.last 1) = _
      rw [Program.eval_gate_last]
      simp [Line.eval, I]
    change p2.eval I (ι K) (Fin.last 2) = _
    rw [Program.eval_gate_last, Line.eval]
    change p1.eval I (ι K) (Fin.castSucc 0) + p1.eval I (ι K) 1 = _
    rw [Program.eval_gate_castSucc, hp0, hp1]
  have hR : noncommPermanent K 2 = ι K 0 * ι K 3 + ι K 1 * ι K 2 := by
    rw [noncommPermanent]
    have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [hperm, Finset.sum_pair (by decide)]
    simp [FreeMonoid.ofFn, List.ofFn_succ, finProdFinEquiv]
  rw [hL, hR]

private def cayley2Circuit (K : Type*) [Neg K] [One K] : Circuit (arithSignature K) 4 1 :=
  let p0 : Program (arithSignature K) 4 1 := Program.empty.gate ⟨.mul, ![.input 0, .input 3]⟩
  let p1 : Program (arithSignature K) 4 2 := p0.gate ⟨.mul, ![.input 1, .input 2]⟩
  let p2 : Program (arithSignature K) 4 3 := p1.gate ⟨.const (-1), Fin.elim0⟩
  let p3 : Program (arithSignature K) 4 4 := p2.gate ⟨.mul, ![.gate 2, .gate 1]⟩
  let p4 : Program (arithSignature K) 4 5 := p3.gate ⟨.add, ![.gate 0, .gate 3]⟩
  ⟨p4, fun _ => .gate 4⟩

private theorem cayley2Circuit_noncommPolynomial (K : Type*) [CommRing K] :
    (cayley2Circuit K).noncommPolynomial 0 = cayleyDeterminant K 2 := by
  have hL : (cayley2Circuit K).noncommPolynomial 0 =
      ι K 0 * ι K 3 - ι K 1 * ι K 2 := by
    rw [Circuit.noncommPolynomial_eq_eval]
    simp only [Circuit.eval, cayley2Circuit, Program.trace]
    let p0 : Program (arithSignature K) 4 1 := Program.empty.gate ⟨.mul, ![.input 0, .input 3]⟩
    let p1 : Program (arithSignature K) 4 2 := p0.gate ⟨.mul, ![.input 1, .input 2]⟩
    let p2 : Program (arithSignature K) 4 3 := p1.gate ⟨.const (-1), Fin.elim0⟩
    let p3 : Program (arithSignature K) 4 4 := p2.gate ⟨.mul, ![.gate 2, .gate 1]⟩
    let p4 : Program (arithSignature K) 4 5 := p3.gate ⟨.add, ![.gate 0, .gate 3]⟩
    let I := arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin 4)))
    have hp0 : p0.eval I (ι K) 0 = ι K 0 * ι K 3 := by
      change p0.eval I (ι K) (Fin.last 0) = _
      rw [Program.eval_gate_last]
      simp [Line.eval, I]
    have hp1 : p1.eval I (ι K) 1 = ι K 1 * ι K 2 := by
      change p1.eval I (ι K) (Fin.last 1) = _
      rw [Program.eval_gate_last]
      simp [Line.eval, I]
    have hp2 : p2.eval I (ι K) 2 = -1 := by
      change p2.eval I (ι K) (Fin.last 2) = _
      rw [Program.eval_gate_last]
      simp [Line.eval, I]
    have hp3_0 : p3.eval I (ι K) 0 = ι K 0 * ι K 3 := by
      change p3.eval I (ι K) (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last 0)))) = _
      simp only [p3, p2, p1, Program.eval_gate_castSucc]
      exact hp0
    have hp3_3 : p3.eval I (ι K) 3 = -(ι K 1 * ι K 2) := by
      change p3.eval I (ι K) (Fin.last 3) = _
      rw [Program.eval_gate_last, Line.eval]
      change p2.eval I (ι K) 2 * p2.eval I (ι K) (Fin.castSucc 1) = _
      rw [hp2, Program.eval_gate_castSucc, hp1, neg_one_mul]
    change p4.eval I (ι K) (Fin.last 4) = _
    rw [Program.eval_gate_last, Line.eval]
    change p3.eval I (ι K) 0 + p3.eval I (ι K) 3 = _
    rw [hp3_0, hp3_3, sub_eq_add_neg]
  have hR : cayleyDeterminant K 2 = ι K 0 * ι K 3 - ι K 1 * ι K 2 := by
    rw [cayleyDeterminant]
    have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [hperm, Finset.sum_pair (by decide)]
    simp [FreeMonoid.ofFn, List.ofFn_succ, finProdFinEquiv, sub_eq_add_neg]
  rw [hL, hR]

/-- Concrete separation: `cayleyDeterminant ℤ 2 ≠ noncommPermanent ℤ 2` (evaluating at all `1`s
gives `0 ≠ 2`). -/
example : cayleyDeterminant ℤ 2 ≠ noncommPermanent ℤ 2 := by
  intro h
  have hval := congrArg (FreeAlgebra.lift ℤ (fun _ : Fin 4 => (1 : ℤ))) h
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  simp only [cayleyDeterminant, noncommPermanent, hperm,
    Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1),
    FreeMonoid.ofFn, List.ofFn_succ, List.ofFn_zero, FreeMonoid.ofList_cons, FreeMonoid.ofList_nil,
    map_mul, map_one, FreeMonoid.lift_eval_of, mul_one, Units.val_one, one_zsmul] at hval
  have hsign : (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) = -1 := by decide
  rw [hsign] at hval
  norm_num at hval

/-! ### Concrete circuit reduction & HWY decomposition witnesses -/

/-- `noncommPermanent ℚ 2` specializes via 2 extra gates to `doubled ℚ (Fin 2) 1`. -/
example :
    ∃ c' : Circuit (arithSignature ℚ) 2 1,
      c'.noncommPolynomial 0 = doubled ℚ (Fin 2) 1 ∧ c'.size = 5 :=
  exists_doubled_circuit_of_noncommPermanent (m := 1) (N := 2) (by decide)
    (perm2Circuit ℚ) (perm2Circuit_noncommPolynomial ℚ)

/-- `cayleyDeterminant` specializes to `doubled` over both `ℚ` and `ZMod 2`. -/
example :
    (∃ c' : Circuit (arithSignature ℚ) 2 1,
      c'.noncommPolynomial 0 = doubled ℚ (Fin 2) 1 ∧ c'.size = 10) ∧
    (∃ c' : Circuit (arithSignature (ZMod 2)) 2 1,
      c'.noncommPolynomial 0 = doubled (ZMod 2) (Fin 2) 1 ∧ c'.size = 10) :=
  ⟨exists_doubled_circuit_of_cayleyDeterminant (m := 1) (N := 2) (by decide)
      (cayley2Circuit ℚ) (cayley2Circuit_noncommPolynomial ℚ),
   exists_doubled_circuit_of_cayleyDeterminant (m := 1) (N := 2) (by decide)
      (cayley2Circuit (ZMod 2)) (cayley2Circuit_noncommPolynomial (ZMod 2))⟩

/-- Boundary case `m = 0, N = 0`: both `cayleyDeterminant ℚ 0` and `doubled ℚ (Fin 2) 0` equal
`1`, and `lift_detProjEntry_cayleyDeterminant` agrees with this. -/
example :
    cayleyDeterminant ℚ 0 = 1 ∧
    doubled ℚ (Fin 2) 0 = 1 ∧
    FreeAlgebra.lift ℚ (detProjEntry ℚ 0 0 (by decide)) (cayleyDeterminant ℚ 0) =
      doubled ℚ (Fin 2) 0 := by
  have hdet : cayleyDeterminant ℚ 0 = 1 := by simp [cayleyDeterminant]
  have hlift := lift_detProjEntry_cayleyDeterminant ℚ (m := 0) (N := 0) (by decide)
  have hdbl : doubled ℚ (Fin 2) 0 = 1 := by
    rw [← hlift, hdet, map_one]
  exact ⟨hdet, hdbl, hlift⟩

/-- Non-vacuous HWY interval decomposition on `perm2Circuit ℚ` at `d = 3` (multiplication cost
`2`). -/
example :
    ∃ T : BalancedInterval 3 → Cslib.PartyTensor ℚ (Fin 3),
      (∀ I j, Fintype.card ((T I).Index j) = 4) ∧
      (noncommWordTensor ℚ ((perm2Circuit ℚ).noncommPolynomial 0) 3).CoveredBy T ∧
      ∀ I : BalancedInterval 3,
        ∃ α β : Fin 2 → (∀ j, (T I).Index j) → ℚ,
          (∀ r w w', (∀ j, I.mem j → w j = w' j) → α r w = α r w') ∧
          (∀ r w w', (∀ j, ¬ I.mem j → w j = w' j) → β r w = β r w') ∧
          ∀ w, (T I).entry w = ∑ r, α r w * β r w := by
  have h := exists_interval_decomposition_of_circuit (d := 3) (by decide) (perm2Circuit ℚ)
  rwa [perm2Circuit_mulCost] at h

/-- Multiplication-free (`cost = 0`) boundary witness: `exists_interval_decomposition_of_circuit`
gives exact rank `0` (`Fin 0`), so every slice tensor vanishes identically. -/
example :
    let c : Circuit (arithSignature ℚ) 2 1 :=
      ⟨Program.empty.gate ⟨.add, ![.input 0, .input 1]⟩, fun _ => .gate 0⟩
    c.program.cost ArithOp.mulCost = 0 ∧
    ∃ T : BalancedInterval 3 → Cslib.PartyTensor ℚ (Fin 3),
      (noncommWordTensor ℚ (c.noncommPolynomial 0) 3).CoveredBy T ∧
      ∀ I w, (T I).entry w = 0 := by
  intro c
  have hcost : c.program.cost ArithOp.mulCost = 0 := rfl
  obtain ⟨T, _, hcov, hrank⟩ := exists_interval_decomposition_of_circuit (d := 3) (by decide) c
  refine ⟨hcost, T, hcov, fun I w => ?_⟩
  obtain ⟨α, β, _, _, hentry⟩ := hrank I
  rw [hentry]
  have hfin : (Finset.univ : Finset (Fin (c.program.cost ArithOp.mulCost))) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r
    exact absurd (lt_of_lt_of_eq r.isLt hcost) (Nat.not_lt_zero _)
  rw [hfin, Finset.sum_empty]

end CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.IntervalDecomposition
