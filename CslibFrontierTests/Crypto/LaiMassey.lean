/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.Cipher.LaiMassey

/-!
# Tests for the Lai–Massey block cipher structure

Exercises `Cslib.Crypto.Protocols.Cipher.LaiMassey` over `ZMod 7`, `ZMod 2`, and `ZMod 4`:
exhaustive 4-round plain (`σ = id`) and orthomorphism-hardened (`σ = 2 * ·`, inverse `4 * ·`)
encrypt/decrypt round-trips over `ZMod 7` (including a constant round function), a concrete witness
that `σ = 2 * ·` breaks `L - R` invariance while `σ = id` preserves it, the 1-round `PMF` contrast
between `isOrthomorphism_twoMul` (`(7 : ℝ≥0∞)⁻¹`) and `σ = id` (`PMF.pure`), and orthomorphism
nonexistence over `ZMod 2` and `ZMod 4`.
-/

public section

namespace CslibFrontierTests.Crypto.LaiMassey

open Cslib.Crypto.Protocols.Cipher.LaiMassey
open Cslib.Probability
open scoped ENNReal

private def f7Round0 (x : ZMod 7) : ZMod 7 := x ^ 2 + 1
private def f7Round1 (x : ZMod 7) : ZMod 7 := 3 * x ^ 3 + 2
private def f7Round2 (x : ZMod 7) : ZMod 7 := x ^ 2 + 4 * x + 5
private def f7Round3 (_x : ZMod 7) : ZMod 7 := 4
private def fs7 : List (ZMod 7 → ZMod 7) := [f7Round0, f7Round1, f7Round2, f7Round3]
private def b7 : Block (ZMod 7) := ⟨3, 1⟩

/-- Concrete witness over `ZMod 7` that plain (`σ = id`) preserves `L - R` while `σ = 2 * ·`
breaks the difference invariant. -/
example :
    (lmCipher fs7 b7).left - (lmCipher fs7 b7).right = b7.left - b7.right ∧
      (lmOrthoCipher (2 * ·) fs7 b7).left - (lmOrthoCipher (2 * ·) fs7 b7).right ≠
        b7.left - b7.right := by
  decide

/-- Exhaustive kernel-checked `ZMod 7` verification across all 49 input blocks `⟨l, r⟩`:
4-round plain (`σ = id`) and orthomorphism-hardened (`σ = 2 * ·`, inverse `4 * ·`) round-trips
(including constant round `f7Round3`) and plain difference invariance. -/
example :
    ∀ l r : ZMod 7,
      lmOrthoCipherInv id fs7 (lmCipher fs7 ⟨l, r⟩) = ⟨l, r⟩ ∧
      lmCipher fs7 (lmOrthoCipherInv id fs7 ⟨l, r⟩) = ⟨l, r⟩ ∧
      (lmCipher fs7 ⟨l, r⟩).left - (lmCipher fs7 ⟨l, r⟩).right = l - r ∧
      lmOrthoCipherInv (4 * ·) fs7 (lmOrthoCipher (2 * ·) fs7 ⟨l, r⟩) = ⟨l, r⟩ ∧
      lmOrthoCipher (2 * ·) fs7 (lmOrthoCipherInv (4 * ·) fs7 ⟨l, r⟩) = ⟨l, r⟩ := by
  decide +kernel

/-- Concrete 1-round `PMF` contrast over `ZMod 7` (`σ = 2 * ·` yields uniform `(7 : ℝ≥0∞)⁻¹`,
while `σ = id` collapses onto `b.left - b.right` for `b = ⟨3, 1⟩`) and orthomorphism nonexistence
over `ZMod 2` and `ZMod 4`. -/
theorem laiMassey_pmf_contrast_and_impossibility :
    let b : Block (ZMod 7) := ⟨3, 1⟩
    ((PMF.uniformOfFintype (ZMod 7)).map
        (fun t => (lmOrthoRound (2 * ·) (fun _ => t) b).left -
          (lmOrthoRound (2 * ·) (fun _ => t) b).right)) 5 = (7 : ℝ≥0∞)⁻¹ ∧
      ((PMF.uniformOfFintype (ZMod 7)).map
        (fun t => (lmRound (fun _ => t) b).left -
          (lmRound (fun _ => t) b).right)) (b.left - b.right) = 1 ∧
      ((PMF.uniformOfFintype (ZMod 7)).map
        (fun t => (lmRound (fun _ => t) b).left -
          (lmRound (fun _ => t) b).right)) 0 = 0 ∧
      (¬ ∃ σ : ZMod 2 → ZMod 2, IsOrthomorphism σ) ∧
      (¬ ∃ σ : ZMod 4 → ZMod 4, IsOrthomorphism σ) := by
  intro b
  have ho7 : Function.Bijective (fun x : ZMod 7 => 2 * x - x) :=
    (isOrthomorphism_twoMul (by decide : Odd 7)).right
  have hu7 := map_lmOrthoRound_diff_uniform ho7 b
  have hplain :
      (PMF.uniformOfFintype (ZMod 7)).map
          (fun t => (lmRound (fun _ => t) b).left - (lmRound (fun _ => t) b).right) =
        PMF.pure (b.left - b.right) := by
    simp only [lmRound_diff]
    exact PMF.map_const _ _
  have hne : (0 : ZMod 7) ≠ b.left - b.right := by decide
  refine ⟨?_, ?_, ?_, no_orthomorphism_of_sum_ne_zero (by decide),
    no_orthomorphism_of_sum_ne_zero (by decide)⟩
  · rw [hu7, PMF.uniformOfFintype_apply, ZMod.card]
    norm_num
  · rw [hplain, PMF.pure_apply]
    simp
  · rw [hplain, PMF.pure_apply]
    simp [hne]

end CslibFrontierTests.Crypto.LaiMassey
