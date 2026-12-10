/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.FormalComplexityMeasure
import CslibFrontier.Computability.Circuit.Boolean.FormalComplexityMeasure.Certificate

/-!
# Formal complexity measure and accepted-input certificate measure tests

Consolidated boundary and certificate complexity tests for formal complexity measures.
-/

set_option linter.privateModule false

/-! ## Clients of formal complexity measures -/
namespace Section_FormalComplexityMeasure
open Cslib Cslib.Circuits Cslib.Circuits.Boolean

private def atZero (n : ℕ) : FormalComplexityMeasure n where
  measure f := if f (fun _ => false) then 1 else 0
  input_le _ := by simp
  not_input_le _ := by simp
  and_le f g := by
    dsimp
    by_cases hf : f (fun _ => false) = true <;>
      by_cases hg : g (fun _ => false) = true <;> simp_all
  or_le f g := by
    dsimp
    by_cases hf : f (fun _ => false) = true <;>
      by_cases hg : g (fun _ => false) = true <;> simp_all

-- The axioms permit different measures for a function and its complement.
example : (atZero 1).measure (fun _ => false) = 0 ∧
    (atZero 1).measure (fun _ => true) = 1 := by decide

private def sample : Formula signature 2 :=
  ((Formula.input 0).and (Formula.input 1)).not

example : sample.IsConstantFree := by trivial

example : (atZero 2).measure (sample.eval interpretation) = 1 ∧ sample.leafSize = 2 := by
  decide

example : (atZero 2).measure (sample.eval interpretation) ≤ sample.leafSize :=
  (atZero 2).le_leafSize (by trivial) (fun _ => rfl)

-- The uniform space includes both truth tables even when there are no input bits.
example : Fintype.card (BooleanFunction 0) = 2 := by decide

example : Fintype.card (BooleanFunction 0) ≤
    4 * (Finset.univ.filter fun g : BooleanFunction 0 =>
      1 ≤ 4 * (atZero 0).measure g).card :=
  (atZero 0).card_le_four_mul_card (fun _ => true) (by decide)

-- Dropping the constant-free hypothesis would make the leaf bound false.
example : ¬ (Formula.const true : Formula signature 0).IsConstantFree := by
  simp [Formula.const, Formula.IsConstantFree]

example : (atZero 0).measure (fun _ => true) >
    (Formula.const true : Formula signature 0).leafSize := by decide
end Section_FormalComplexityMeasure

/-! ## Accepted-input certificate measures -/
namespace Section_FormalComplexityMeasureCertificate
open Cslib Cslib.Circuits.Boolean Cslib.QueryComplexity

private def allTrue : BitString 2 := fun _ => true
private def allFalse : BitString 2 := fun _ => false

example : (acceptedCertificateMeasure allTrue).measure (fun x => x 0 && x 1) = 2 := by
  decide

example : (acceptedCertificateMeasure allTrue).measure (fun x => x 0 || x 1) = 1 := by
  decide

-- Rejecting inputs have measure zero even when their ordinary certificate size is nonzero.
example : certificateComplexityAt (fun x : BitString 2 => x 0 || x 1) allFalse = 2 ∧
    (acceptedCertificateMeasure allFalse).measure (fun x => x 0 || x 1) = 0 := by
  decide

-- Constants and the zero-input truth tables do not have positive certificate size.
example : (acceptedCertificateMeasure (fun _ : Fin 0 => false)).measure (fun _ => true) = 0 := by
  decide

example : (acceptedCertificateMeasure allTrue).measure (fun x => x 0 && x 1) ≠
    (acceptedCertificateMeasure allTrue).measure (fun x => !(x 0 && x 1)) := by
  decide

example : Cslib.QueryComplexity.IsCertificate (fun x : BitString 2 => x 0 ^^ x 1) allFalse
    ({0} ∪ {1}) :=
  (show IsCertificate (fun x => x 0) allFalse {0} from
    fun _ hy => hy 0 (by simp)).comp₂
    (show IsCertificate (fun x => x 1) allFalse {1} from
      fun _ hy => hy 1 (by simp)) Bool.xor

-- The witness measure grows with n, so merely asking for a large witness does not repair
-- an unconditional positive near-total-density statement.
example (n : ℕ) :
    n < (acceptedCertificateMeasure (fun _ : Fin (n + 1) => false)).measure
      (fun x => decide (x = fun _ => false)) := by
  rw [acceptedCertificateMeasure_singleton]
  omega

example (n : ℕ) : ∃ μ : FormalComplexityMeasure (n + 1),
    (∃ f, n < μ.measure f) ∧
      Fintype.card (BooleanFunction (n + 1)) ≤
        2 * (Finset.univ.filter fun g => μ.measure g = 0).card := by
  refine ⟨acceptedCertificateMeasure (fun _ => false), ⟨fun x => decide (x = fun _ => false), ?_⟩,
    card_le_two_mul_card_zero_acceptedCertificateMeasure _⟩
  rw [acceptedCertificateMeasure_singleton]
  omega
end Section_FormalComplexityMeasureCertificate
