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

/-!
# Tests for hierarchical threshold secret sharing (Tassa / Birkhoff)

Executable `decide` checks (including `PolyaSatisfied`, `(1, 2)` coincident-point unimodularity,
`ZMod 2` `(2, 3)` non-collapse vs `(1, 3)` collapse, and `ZMod 7` midpoint singularity),
`MonotoneSpanProgram` / `AccessScheme` integration (`linearReconstruct`, exact `PMF`
secret-independence, zero mutual information), and non-field commutative-ring `(1, 2)` recovery
over `ZMod 6`.
-/

public section

namespace CslibFrontierTests.Crypto.HierarchicalSecretSharing

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Hierarchical
open Cslib.Probability
open scoped Matrix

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
at coincident points over `ZMod 2`, `(2, 3)` non-collapse vs `(1, 3)` collapse over `ZMod 2`,
`(2, 3)` and `(1, 3)` over `ZMod 7`, midpoint singularity `x₀ = 1, x₁ = 3, x₂ = 2` mod `7`), and
direct share evaluation. -/
theorem birkhoff_executable_witnesses :
    PolyaSatisfied 3 lvl5 {0, 1, 2} ∧
    PolyaSatisfied 3 lvl5 {0, 2, 3} ∧
    ¬ PolyaSatisfied 3 lvl5 {2, 3, 4} ∧
    ¬ PolyaSatisfied 3 ![0, 2, 2] ({0, 1, 2} : Finset (Fin 3)) ∧
    (birkhoffMatrix 2 (![0, 0] : Fin 2 → ZMod 2) ![0, 1]).det = 1 ∧
    (birkhoffMatrix 3 (![0, 1, 0] : Fin 3 → ZMod 2) ![0, 0, 1]).det = 1 ∧
    (birkhoffMatrix 3 (![0, 0, 1] : Fin 3 → ZMod 2) ![0, 1, 1]).det = 0 ∧
    (birkhoffMatrix 3 (pt7 ∘ idx21) (lvl5 ∘ idx21)).det = 1 ∧
    (birkhoffMatrix 3 (pt7 ∘ idx12) (lvl5 ∘ idx12)).det = 2 ∧
    (birkhoffMatrix 3 (pt7 ∘ idx03) (lvl5 ∘ idx03)).det = 0 ∧
    (birkhoffMatrix 3 (![1, 3, 2] : Fin 3 → ZMod 7) ![0, 0, 1]).det = 0 ∧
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
      fun i => birkhoffShare
        ((Polynomial.degreeLTEquiv (ZMod 7) 3).symm coeff7 : Polynomial (ZMod 7))
        (pt7 (idx21 i)) (lvl5 (idx21 i))) 0 = 4 ∧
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
  have hdeg :
      ((Polynomial.degreeLTEquiv (ZMod 7) 3).symm coeff7 : Polynomial (ZMod 7)).degree < (3 : ℕ) :=
    Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv (ZMod 7) 3).symm coeff7).property
  have hrec0 :
      ((birkhoffMatrix 3 (pt7 ∘ idx21) (lvl5 ∘ idx21))⁻¹ *ᵥ
        fun i => birkhoffShare
          ((Polynomial.degreeLTEquiv (ZMod 7) 3).symm coeff7 : Polynomial (ZMod 7))
          (pt7 (idx21 i)) (lvl5 (idx21 i))) 0 = 4 := by
    refine (inv_mulVec_birkhoffShare_zero (pt := pt7 ∘ idx21) (level := lvl5 ∘ idx21)
      (isUnit_iff_ne_zero.mpr (by decide)) hdeg).trans ?_
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    change (Polynomial.degreeLTEquiv (ZMod 7) 3
      ((Polynomial.degreeLTEquiv (ZMod 7) 3).symm coeff7)) 0 = 4
    rw [(Polynomial.degreeLTEquiv (ZMod 7) 3).apply_symm_apply]
    decide
  have hunif : PMF.uniformOfFintype (Fin 2 → ZMod 7) ∈
      SourceClass.translationInvariant (LinearKey (birkhoffMSP 2 pt7 lvl5)) :=
    SourceClass.uniformOfFintype_mem_translationInvariant _
  exact ⟨hacc21, hacc12, linearReconstruct_linearShare _ _ _ hacc21,
    linearReconstruct_linearShare _ _ _ hacc12, hrec0, hno0,
    linearView_eq_of_not_accepts _ hunif hno0 4 6,
    (linearUniformAccessScheme (birkhoffMSP 2 pt7 lvl5)).mutualInfo_view_eq_zero
      (Set.mem_singleton _) hno0 (PMF.uniformOfFintype (ZMod 7))⟩

/-- Non-field `[CommRing]` `(1, 2)` Birkhoff recovery over `ZMod 6`: `birkhoffMatrix` is
unimodular (`det = 1`) and `inv_mulVec_birkhoffShare_zero` recovers `secret = 5`. -/
theorem birkhoff_zmod6_commRing_recovery :
    (birkhoffMatrix 2 (![2, 5] : Fin 2 → ZMod 6) ![0, 1]).det = 1 ∧
    ((birkhoffMatrix 2 (![2, 5] : Fin 2 → ZMod 6) ![0, 1])⁻¹ *ᵥ
      fun i => birkhoffShare
        ((Polynomial.degreeLTEquiv (ZMod 6) 2).symm ![5, 4] : Polynomial (ZMod 6))
        ((![2, 5] : Fin 2 → ZMod 6) i) ((![0, 1] : Fin 2 → ℕ) i)) 0 = 5 := by
  have hdet6 : (birkhoffMatrix 2 (![2, 5] : Fin 2 → ZMod 6) ![0, 1]).det = 1 := by decide
  have hunit6 : IsUnit (birkhoffMatrix 2 (![2, 5] : Fin 2 → ZMod 6) ![0, 1]).det :=
    hdet6 ▸ isUnit_one
  have hdeg6 :
      ((Polynomial.degreeLTEquiv (ZMod 6) 2).symm ![5, 4] : Polynomial (ZMod 6)).degree <
        ((2 : ℕ) : WithBot ℕ) :=
    Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv (ZMod 6) 2).symm ![5, 4]).property
  refine ⟨hdet6, (inv_mulVec_birkhoffShare_zero hunit6 hdeg6).trans ?_⟩
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  change (Polynomial.degreeLTEquiv (ZMod 6) 2
    ((Polynomial.degreeLTEquiv (ZMod 6) 2).symm ![5, 4])) 0 = 5
  rw [(Polynomial.degreeLTEquiv (ZMod 6) 2).apply_symm_apply]
  decide

end CslibFrontierTests.Crypto.HierarchicalSecretSharing
