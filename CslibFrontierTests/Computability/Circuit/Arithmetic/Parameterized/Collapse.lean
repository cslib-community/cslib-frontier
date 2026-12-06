/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Arithmetic.Parameterized.Collapse

/-! # Tests for single-variable coefficient extraction and `VW`-hierarchy collapse -/

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.Parameterized.Collapse

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-- Extracting `X 0 ^ 1` from `(X 0 + X 1) ^ 2` over `ℤ` produces `2 * X 0` (the old `X 1`) via a
concrete bounded-size circuit. -/
example : ∃ c' : Circuit (arithSignature ℤ) 1 1,
    c'.polynomial 0 = 2 * X 0 ∧ c'.size ≤ 2 * (2 * (2 + 1) ^ 2 + 1) + 2 := by
  let addLine : Line (arithSignature ℤ) 2 0 := ⟨.add, ![.input 0, .input 1]⟩
  let sqLine : Line (arithSignature ℤ) 2 1 := ⟨.mul, ![.gate 0, .gate 0]⟩
  let c : Circuit (arithSignature ℤ) 2 1 :=
    ⟨(Program.empty.gate addLine).gate sqLine, fun _ => .gate 1⟩
  obtain ⟨c', hc', hsize⟩ := exists_circuit_finSuccCoeff c 2 1 (by decide)
  refine ⟨c', hc'.trans ?_, hsize⟩
  have hpoly : c.polynomial 0 = (X 0 + X 1) * (X 0 + X 1) := by
    change c.program.trace (arithInterpretationWith ℤ C) X (.gate (Fin.last 1)) = _
    rw [Program.trace_gate_last]
    have h0 : (Program.empty.gate addLine).trace (arithInterpretationWith ℤ C) X
        (.gate (Fin.last 0)) = X 0 + X 1 := by
      rw [Program.trace_gate_last]
      rfl
    simpa [sqLine, arithInterpretationWith] using congrArg₂ (· * ·) h0 h0
  rw [hpoly, finSuccCoeff, map_mul, map_add, finSuccEquiv_X_zero,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl, finSuccEquiv_X_succ]
  have hexp : (Polynomial.X + Polynomial.C (X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ)) *
      (Polynomial.X + Polynomial.C (X 0)) =
      Polynomial.X ^ 2 + Polynomial.C (2 * X 0) * Polynomial.X + Polynomial.C (X 0 ^ 2) := by
    simp [map_mul, map_ofNat]
    ring
  rw [hexp, map_pow]
  simp [Polynomial.coeff_X_pow, ← map_pow, Polynomial.coeff_C]

/-- Simulating a fan-in-`3` sum gate over `ℕ` yields a binary circuit computing `X 0 + X 1 + X 2`
of size at most `6`. -/
example : ∃ d : Circuit (arithSignature ℕ) 3 1,
    d.polynomial 0 = X 0 + X 1 + X 2 ∧ d.size ≤ 6 := by
  let c : Circuit (unboundedArithSignature ℕ) 3 1 :=
    Circuit.oneGate (.add 3) ![0, 1, 2]
  obtain ⟨d, hd, hsize⟩ := exists_binary_circuit_of_unbounded c
  refine ⟨d, hd.trans ?_, hsize.trans ?_⟩
  · simp [c, unboundedPolynomial, unboundedArithInterpWith, Fin.sum_univ_three, add_assoc]
  · have : unboundedSize c = 4 := by
      change ∑ idx : Fin 1, ((c.program.lines idx).op.arity + 1) = 4
      rw [Fin.sum_univ_one]
      change ((c.program.lines (Fin.last 0)).op.arity + 1) = 4
      simpa [c, Circuit.oneGate] using congrArg (fun l => l.op.arity)
        (Program.lines_gate_last (Program.empty : Program (unboundedArithSignature ℕ) 3 0)
          ⟨.add 3, fun a => .input (![0, 1, 2] a)⟩)
    omega

/-- `VP = VNP` over a commutative ring collapses the entire `VW` and `VWDeg` hierarchies. -/
example (h : VP ℤ = VNP ℤ) (t : ℕ) : VFPT ℤ = VW ℤ t ∧ VFPTDeg ℤ = VWDeg ℤ t :=
  ⟨VFPT_eq_VW_of_VNP_subset_VP h.symm.subset t, VFPTDeg_eq_VWDeg_of_VNP_subset_VP h.symm.subset t⟩

/-- Theorem 6.4 (`t = 1`) applies directly via implicit `t`. -/
example (h : VFPT ℤ ≠ VW ℤ 1) : VP ℤ ≠ VNP ℤ :=
  VP_ne_VNP_of_VFPT_ne_VW h

end CslibFrontierTests.Computability.Circuit.Arithmetic.Parameterized.Collapse
