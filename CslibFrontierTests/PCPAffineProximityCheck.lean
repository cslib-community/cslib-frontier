/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.AffineProximityWordCheck
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Computability.PCP.AffineLabelReads
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial

/-! Checked accepting and rejecting examples for the shared-seed affine proximity check. -/

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPAffineProximityCheck

open Cslib Code PCP

-- The public equation identifies the word polynomial with a specified two-variable constraint.
example {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (B : Module.Basis (Fin n) (ZMod 2) K) (coefficient : List Bool) :
    BinaryField.polynomialOfTerms B [⟨coefficient, [0, 1, 1]⟩] =
      MvPolynomial.rename Fin.val (MvPolynomial.C (BinaryField.fieldOfBits B coefficient) *
        (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) ^ 2)) := by
  rw [BinaryField.polynomialOfTerms_eq_sum]
  simp [pow_two]

private local instance : Fact (Nat.Prime 127) := ⟨by norm_num⟩

private abbrev F := ZMod 127

private def domain : Finset F := {0, 1}

-- The fixed-width address contract is available to an ordinary import.
example (slot : AffineLabelSlot) (point : List Bool) :
    (slot.address [true, true] point).length = 2 :=
  slot.length_address [true, true] point

-- Both subchecks and the consistency check accept the honest zero words.
example (x : F) :
    affineProximityCheck (k := 1) 0 (fun _ => 1) (fun _ => 0) domain id
      (fun _ (_ : Unit) _ => true) (fun _ (_ : Unit) _ => true) 0 0 0 () () x = true := by
  simp [affineProximityCheck, affineConstraintEval, vanishingReedSolomonCheck]

-- With the same exact words, only consistency can reject the unsatisfiable constant constraint.
example :
    (1 : ℝ) / 200 ≤ ((Cslib.Probability.PMF.uniformOfFintype F).toOuterMeasure
      {x | affineProximityCheck (k := 1) 1 (fun _ => 1) (fun _ => 0) domain id
        (fun _ (_ : Unit) _ => true) (fun _ (_ : Unit) _ => true)
        0 0 0 () () x = false}).toReal := by
  classical
  have hsize : domain.card = 2 := by decide
  have h := affineProximityCheck_rejection_ge_of_reedSolomonChecks (k := 1) (d := 0)
    (1 : MvPolynomial (Fin 2) F) (fun _ => 1) (fun _ => 0) (by simp) domain (by simp)
    (by simp) (by norm_num [hsize]) (by
      intro A hA
      exact ⟨0, by simp [domain], by simp [affineConstraintEval]⟩)
    (Cslib.Probability.PMF.uniformOfFintype F) id (PMF.map_id _)
    (fun _ (_ : Unit) _ => true) (fun _ (_ : Unit) _ => true) 0 0 0 () ()
    (sLabel := 1) (sQuotient := 1)
    (by
      intro hfar
      have h := hfar 0 (Submodule.zero_mem _)
      simp at h)
    (by
      intro hfar
      have h := hfar 0 (Submodule.zero_mem _)
      norm_num at h)
  simpa only [min_eq_right (show (1 : ℝ) / 200 ≤ 1 by norm_num)] using h

/-- At address one the selected labeling slot queries three. The comparison and quotient
agree with one another, so the outcome depends on the selected slot. -/
example (value : F) :
    OracleComp.evalPure
      (OracleComp.sumPure (OracleComp.sumPure id (fun _ : Unit => ()))
        (OracleComp.sumPure (fun _ => value)
          (OracleComp.sumPure (fun _ => value) (fun _ : Unit => ()))))
      (affineProximityOracleCheck (k := 2) (MvPolynomial.X ((1 : Fin 2).castSucc))
        (fun i => if i = 0 then 1 else 2) (fun i => if i = 0 then 0 else 1)
        {0} id (fun _ => pure true) (fun _ => pure true) (1 : F)) =
      decide (value = 3) := by
  rw [evalPure_affineProximityOracleCheck]
  norm_num [affineProximityCheck, affineConstraintEval, vanishingReedSolomonCheck, Lagrange.nodal,
    Fin.snoc, Fin.lastCases]

-- The labeling check needs both bits, the quotient check reads one, and the decoder reads none.
example :
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fun i => PMF.pure
        (OracleComp.sumPure (OracleComp.sumPure (fun _ : F => 0) (fun _ : Unit => ()))
          (OracleComp.sumPure (fun _ => 1)
            (OracleComp.sumPure (fun _ => 1) (fun _ : Unit => ()))) i)))
      (affineProximityRandomCheck (k := 0) 1 Fin.elim0 Fin.elim0 {0} 2 1 0
        (fun tape => if tape.isEmpty then 1 else 0)
        (fun tape => pure (decide (tape.length = 2)))
        (fun tape => pure (decide (tape = [true])))) =
      (BitString.uniformList 1).map (fun tape => decide (tape = [true])) := by
  rw [evalWith_affineProximityRandomCheck, ← BitString.uniformList_take (by decide : 1 ≤ 2),
    PMF.map_comp]
  apply Cslib.Probability.PMF.map_congr_on_support
  intro tape htape
  have hlen := BitString.length_of_mem_support_uniformList htape
  simp [affineProximityCheck, affineConstraintEval, vanishingReedSolomonCheck,
    Lagrange.nodal, hlen]

private def proofBit {w : ℕ} (i : Fin w) :
    List Bool → OracleComp ((fun _ : ZMod 2 => ZMod 2) ⊕ₒ
      (fun _ : BitString 0 => BitString w)) Bool :=
  fun _ => OracleComp.liftRight do
    let word ← OracleComp.query (spec := fun _ : BitString 0 => BitString w) Fin.elim0
    return word i

-- The labeling test reads the sole bit of its proof reply. The quotient test needs
-- the second bit of a different proof reply, with its first bit set to false.
example (B : Module.Basis (Fin 1) (ZMod 2) (ZMod 2)) (bit : Bool) :
    let labelCodec := OracleCodec.bitStrings 0 1
    let quotientCodec := OracleCodec.bitStrings 0 2
    let oracle := fun q => pure
      (OracleComp.sumPure (OracleComp.sumPure (fun _ : ZMod 2 => (0 : ZMod 2))
        (fun _ : BitString 0 => fun _ : Fin 1 => true))
        (OracleComp.sumPure (fun _ : ZMod 2 => (1 : ZMod 2)) (OracleComp.sumPure
          (fun _ : ZMod 2 => (1 : ZMod 2))
          (fun _ : BitString 0 => fun i : Fin 2 => if i = 0 then false else bit))) q)
    ProbComp.eval ((affineProximityWordCheck B labelCodec quotientCodec
        (fun _ => 1) (fun _ => 2) (fun _ => BitString.ofList 1) (fun _ => BitString.ofList 2)
        (k := 0) 1 Fin.elim0 Fin.elim0 {0} 0 0 0 (fun _ => 1)
        (proofBit (0 : Fin 1)) (proofBit (1 : Fin 2))).run
      ((affineProximityOracleCodec B labelCodec quotientCodec).functionOracle oracle)) =
      PMF.pure bit := by
  dsimp only
  rw [eval_run_affineProximityWordCheck, ProbOracleComp.eval_run_eq_evalWith]
  · simp only [ProbComp.eval_pure]
    rw [evalWith_affineProximityRandomCheck]
    simp [affineProximityCheck, affineConstraintEval, vanishingReedSolomonCheck, proofBit,
      Lagrange.nodal, BitString.uniformList_zero]
  · intro q r
    exact List.length_ofFn.le
  · intro q r
    exact List.length_ofFn.le
  · intro q r
    exact BitString.ofList_ofFn r
  · intro q r
    exact BitString.ofList_ofFn r

end CslibFrontierTests.PCPAffineProximityCheck
