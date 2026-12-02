/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.Hierarchical
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Rat.Defs

/-!
# Tests for hierarchical threshold secret sharing (Tassa / Birkhoff)

Executable `decide` checks, `MonotoneSpanProgram` / `AccessScheme` integration (`linearReconstruct`,
exact `PMF` secret-independence, zero mutual information), 2-level `(1, 2)`, `(2, 3)`, and `(1, 3)`
determinant formulas, non-field commutative-ring `(1, 2)` recovery over `ZMod 6`, Pólya violations,
midpoint singularity over `ZMod 7`, ordered-field positivity over `ℚ`, and small-characteristic
failure boundaries over `ZMod 2` and `ZMod 3`.
-/

public section

namespace CslibFrontierTests.Crypto.HierarchicalSecretSharing

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Hierarchical
open Cslib.Probability
open scoped Matrix

local instance instFactPrime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Five-party evaluation points over `ZMod 7`: two level-0 parties (`0, 1`) and three level-1
parties (`2, 3, 4`). -/
@[expose] def pt7 : Fin 5 → ZMod 7 := ![1, 3, 4, 5, 6]

/-- Five-party hierarchy levels: parties `0, 1` at level `0`, parties `2, 3, 4` at level `1`. -/
@[expose] def lvl5 : Fin 5 → ℕ := ![0, 0, 1, 1, 1]

/-- Sample quadratic coefficient vector `[4, 2, 5]` (secret `4`) over `ZMod 7`. -/
@[expose] def coeff7 : Fin 3 → ZMod 7 := ![4, 2, 5]

/-- Embedding selecting 2 level-0 parties `{0, 1}` and 1 level-1 party `{2}` (`det ≠ 0`). -/
@[expose] def idx21 : Fin 3 ↪ Fin 5 :=
  ⟨![0, 1, 2], by decide⟩

/-- Embedding selecting 1 level-0 party `{0}` and 2 level-1 parties `{2, 3}`. -/
@[expose] def idx12 : Fin 3 ↪ Fin 5 :=
  ⟨![0, 2, 3], by decide⟩

/-- Embedding selecting 3 level-1 parties `{2, 3, 4}` (violates Pólya at `r = 0`). -/
@[expose] def idx03 : Fin 3 ↪ Fin 5 :=
  ⟨![2, 3, 4], by decide⟩

/-- Executable checks over `ZMod 7` and `ZMod 2`: `PolyaSatisfied`, Birkhoff determinants (`(1, 2)`
over `ZMod 2`, `(2, 3)` and `(1, 3)` over `ZMod 7`, midpoint singularity `x₀ = 1, x₁ = 3, x₂ = 2`
mod `7`, `ZMod 2` `(1, 3)` collapse), and direct share evaluation. -/
theorem birkhoff_executable_witnesses :
    PolyaSatisfied 3 lvl5 {0, 1, 2} ∧
    PolyaSatisfied 3 lvl5 {0, 2, 3} ∧
    ¬ PolyaSatisfied 3 lvl5 {2, 3, 4} ∧
    ¬ PolyaSatisfied 3 ![0, 2, 2] ({0, 1, 2} : Finset (Fin 3)) ∧
    (birkhoffMatrix 2 (![0, 1] : Fin 2 → ZMod 2) ![0, 1]).det = 1 ∧
    (birkhoffMatrix 3 (pt7 ∘ idx21) (lvl5 ∘ idx21)).det = 1 ∧
    (birkhoffMatrix 3 (pt7 ∘ idx12) (lvl5 ∘ idx12)).det = 2 ∧
    (birkhoffMatrix 3 (pt7 ∘ idx03) (lvl5 ∘ idx03)).det = 0 ∧
    (birkhoffMatrix 3 (![1, 3, 2] : Fin 3 → ZMod 7) ![0, 0, 1]).det = 0 ∧
    (birkhoffMatrix 3 (![0, 0, 1] : Fin 3 → ZMod 2) ![0, 1, 1]).det = 0 ∧
    (birkhoffMatrix 3 (pt7 ∘ idx21) (lvl5 ∘ idx21) *ᵥ coeff7) = ![4, 6, 0] := by
  decide

/-- Full `MonotoneSpanProgram` / `AccessScheme` reconstruction, exact `PMF` secret-independence,
and zero mutual information over `ZMod 7`: `(2, 3)` and `(1, 3)` coalitions are accepted and
reconstruct `secret = 4`, while the all-level-1 coalition `{2, 3, 4}` (size `3 = k`) is rejected
with identical views for secrets `4` and `6` and `mutualInfo = 0`. -/
theorem birkhoff_zmod7_reconstruct_and_privacy :
    (birkhoffMSP 2 pt7 lvl5).Accepts (Finset.univ.image idx21) ∧
    (birkhoffMSP 2 pt7 lvl5).Accepts (Finset.univ.image idx12) ∧
    linearReconstruct (birkhoffMSP 2 pt7 lvl5) (Finset.univ.image idx21)
      (fun i => linearShare (birkhoffMSP 2 pt7 lvl5) ![2, 5] 4 i.val) = 4 ∧
    linearReconstruct (birkhoffMSP 2 pt7 lvl5) (Finset.univ.image idx12)
      (fun i => linearShare (birkhoffMSP 2 pt7 lvl5) ![2, 5] 4 i.val) = 4 ∧
    ((birkhoffMatrix 3 (pt7 ∘ idx21) (lvl5 ∘ idx21))⁻¹ *ᵥ
      fun i => birkhoffShare (polyOfCoeffs coeff7) (pt7 (idx21 i)) (lvl5 (idx21 i))) 0 = 4 ∧
    linearShare (birkhoffMSP 2 pt7 lvl5) ![2, 5] 4 2 ⟨0, Nat.zero_lt_one⟩ =
      birkhoffShare (polyOfCoeffs (Fin.cons 4 ![2, 5])) (pt7 2) (lvl5 2) ∧
    ¬ (birkhoffMSP 2 pt7 lvl5).Accepts ({2, 3, 4} : Finset (Fin 5)) ∧
    AccessStructure.viewDistOf (PMF.uniformOfFintype (Fin 2 → ZMod 7))
      (linearShare (birkhoffMSP 2 pt7 lvl5)) ({2, 3, 4} : Finset (Fin 5)) 4 =
    AccessStructure.viewDistOf (PMF.uniformOfFintype (Fin 2 → ZMod 7))
      (linearShare (birkhoffMSP 2 pt7 lvl5)) ({2, 3, 4} : Finset (Fin 5)) 6 ∧
    PMF.mutualInfo (jointSecretView (PMF.uniformOfFintype (Fin 2 → ZMod 7))
      (linearUniformAccessScheme (birkhoffMSP 2 pt7 lvl5)).share ({2, 3, 4} : Finset (Fin 5))
      (PMF.uniformOfFintype (ZMod 7))) = 0 := by
  have hacc21 : (birkhoffMSP 2 pt7 lvl5).Accepts (Finset.univ.image idx21) :=
    accepts_birkhoffMSP_of_isUnit_det idx21 (isUnit_iff_ne_zero.mpr (by decide))
  have hacc12 : (birkhoffMSP 2 pt7 lvl5).Accepts (Finset.univ.image idx12) :=
    accepts_birkhoffMSP_of_isUnit_det idx12 (isUnit_iff_ne_zero.mpr (by decide))
  have hno0 : ¬ (birkhoffMSP 2 pt7 lvl5).Accepts ({2, 3, 4} : Finset (Fin 5)) :=
    not_accepts_birkhoffMSP_of_no_level_zero fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> decide
  have hdeg : (polyOfCoeffs coeff7).degree < (3 : ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [polyOfCoeffs, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      show m ≠ j.val from fun h => by omega, ↓reduceIte, mul_zero]
  have hcoeff7 : coeff7 = Fin.cons (4 : ZMod 7) ![2, 5] := by
    funext i
    fin_cases i <;> rfl
  have hrec0 :
      ((birkhoffMatrix 3 (pt7 ∘ idx21) (lvl5 ∘ idx21))⁻¹ *ᵥ
        fun i => birkhoffShare (polyOfCoeffs coeff7) (pt7 (idx21 i)) (lvl5 (idx21 i))) 0 = 4 :=
    (inv_mulVec_birkhoffShare_zero (pt := pt7 ∘ idx21) (level := lvl5 ∘ idx21)
      (isUnit_iff_ne_zero.mpr (by decide)) hdeg).trans (by rw [hcoeff7, eval_polyOfCoeffs_zero])
  have hunif : PMF.uniformOfFintype (Fin 2 → ZMod 7) ∈
      SourceClass.translationInvariant (LinearKey (birkhoffMSP 2 pt7 lvl5)) :=
    SourceClass.uniformOfFintype_mem_translationInvariant _
  exact ⟨hacc21, hacc12, linearReconstruct_linearShare _ _ _ hacc21,
    linearReconstruct_linearShare _ _ _ hacc12, hrec0,
    linearShare_birkhoffMSP_eq_birkhoffShare 2 pt7 lvl5 ![2, 5] 4 2, hno0,
    linearView_eq_of_not_accepts _ hunif hno0 4 6,
    (linearUniformAccessScheme (birkhoffMSP 2 pt7 lvl5)).mutualInfo_view_eq_zero
      (Set.mem_singleton _) hno0 (PMF.uniformOfFintype (ZMod 7))⟩

/-- Distinct boundary witnesses: Shamir/Vandermonde level-0 specialization over `ZMod 7`, non-field
commutative-ring `(1, 2)` Birkhoff recovery over `ZMod 6`, Pólya necessity (`det = 0`, nonzero
kernel polynomial, and `polyaAccessStructure`), 2-level determinant characterizations (including
`ZMod 7` midpoint singularity and ordered-field `ℚ` positivity), and small-characteristic collapse
over `ZMod 2` and `ZMod 3`. -/
theorem birkhoff_determinants_and_boundaries :
    birkhoffMatrix 3 (![1, 2, 4] : Fin 3 → ZMod 7) (fun _ => 0) =
      Matrix.vandermonde (![1, 2, 4] : Fin 3 → ZMod 7) ∧
    IsUnit (birkhoffMatrix 3 (![1, 2, 4] : Fin 3 → ZMod 7) (fun _ => 0)).det ∧
    ((birkhoffMatrix 2 (![2, 5] : Fin 2 → ZMod 6) ![0, 1])⁻¹ *ᵥ
      fun i => birkhoffShare (Polynomial.C 5 + Polynomial.C 4 * Polynomial.X : Polynomial (ZMod 6))
        ((![2, 5] : Fin 2 → ZMod 6) i) ((![0, 1] : Fin 2 → ℕ) i)) 0 = 5 ∧
    (birkhoffMatrix 3 (pt7 ∘ idx03) (lvl5 ∘ idx03)).det = 0 ∧
    (∃ h : Polynomial (ZMod 7), h ≠ 0 ∧ h.degree < (3 : ℕ) ∧
      ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), birkhoffShare h (pt7 i) (lvl5 i) = 0) ∧
    (polyaAccessStructure 3 lvl5).authorized ({0, 1, 2, 3} : Finset (Fin 5)) ∧
    (birkhoffMatrix 2 (![0, 0] : Fin 2 → ZMod 2) ![0, 1]).det = 1 ∧
    ¬ IsUnit (birkhoffMatrix 3 (![1, 3, 2] : Fin 3 → ZMod 7) ![0, 0, 1]).det ∧
    IsUnit (birkhoffMatrix 3 (![0, 1, 2] : Fin 3 → ℚ) ![0, 0, 1]).det ∧
    ¬ IsUnit (birkhoffMatrix 3 (![0, 0, 1] : Fin 3 → ZMod 2) ![0, 1, 1]).det ∧
    birkhoffShare (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) 1 2 = 0 ∧
    birkhoffShare (Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X + 1 : Polynomial (ZMod 3))
      2 3 = 0 := by
  have hdet6 : IsUnit (birkhoffMatrix 2 (![2, 5] : Fin 2 → ZMod 6) ![0, 1]).det := by
    rw [det_birkhoff2_zero_one]
    exact isUnit_one
  have hdeg6 :
      (Polynomial.C 5 + Polynomial.C 4 * Polynomial.X : Polynomial (ZMod 6)).degree <
        ((2 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_add_le _ _).trans_lt
      (max_lt (Polynomial.degree_C_le.trans_lt (by decide))
        ((Polynomial.degree_mul_le _ _).trans_lt
          (by exact (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le).trans_lt
                (by decide))))
  have hrec6 :
      ((birkhoffMatrix 2 (![2, 5] : Fin 2 → ZMod 6) ![0, 1])⁻¹ *ᵥ
        fun i => birkhoffShare
          (Polynomial.C 5 + Polynomial.C 4 * Polynomial.X : Polynomial (ZMod 6))
          ((![2, 5] : Fin 2 → ZMod 6) i) ((![0, 1] : Fin 2 → ℕ) i)) 0 = 5 := by
    rw [inv_mulVec_birkhoffShare_zero hdet6 hdeg6]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, add_zero]
  have hnp : ¬ PolyaSatisfied 3 lvl5 (Finset.univ.image idx03) := by decide
  have hnpSet : ¬ PolyaSatisfied 3 lvl5 ({2, 3, 4} : Finset (Fin 5)) := by decide
  have hpolya : (polyaAccessStructure 3 lvl5).authorized ({0, 1, 2, 3} : Finset (Fin 5)) :=
    (polyaAccessStructure 3 lvl5).mono (by decide : ({0, 1, 2} : Finset (Fin 5)) ⊆ {0, 1, 2, 3})
      (show PolyaSatisfied 3 lvl5 ({0, 1, 2} : Finset (Fin 5)) by decide)
  have hmid : ¬ IsUnit (birkhoffMatrix 3 (![1, 3, 2] : Fin 3 → ZMod 7) ![0, 0, 1]).det := by
    rw [isUnit_det_birkhoff3_zero_zero_one_iff]
    decide
  have hchar2det : ¬ IsUnit (birkhoffMatrix 3 (![0, 0, 1] : Fin 3 → ZMod 2) ![0, 1, 1]).det := by
    rw [isUnit_det_birkhoff3_zero_one_one_iff]
    decide
  exact ⟨birkhoffMatrix_zero_level _, isUnit_det_birkhoffMatrix_zero_level (by decide), hrec6,
    det_birkhoffMatrix_eq_zero_of_not_polya idx03 hnp,
    exists_nonzero_kernel_of_not_polya hnpSet, hpolya, det_birkhoff2_zero_one 0 0, hmid,
    isUnit_det_birkhoff3_zero_zero_one_of_lt (by decide) (by decide), hchar2det,
    birkhoffShare_eq_zero_of_charP (p := 2) (by decide) le_rfl _ 1,
    birkhoffShare_eq_zero_of_charP (p := 3) (by decide) le_rfl _ 2⟩

end CslibFrontierTests.Crypto.HierarchicalSecretSharing
