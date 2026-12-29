/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the certificate for a region of recovery)

import CslibFrontier.Algorithms.LinearAlgebra.ClippedFeedbackRegionCertificate
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Tests: a region from which clamps to rails recover

An unstable quantity `p' = p / 2 + v` is held by an amplifier `v' = -20 p - 10 v` whose output `v`
is clamped to `± 1` behind a resistance. The closed loop is stable, but it does not recover from
every start: with the clamp of `law` it can rest at `v = 10 / 7`. It does recover from `|p| ≤ 2`,
`|v| ≤ 1`, although the clamp acts on the way.
-/

set_option linter.privateModule false

open Matrix Set Filter Topology Cslib.ForMathlib Cslib.ForMathlib.ClippedFeedback
open Cslib.LinearAlgebra Mathlib.Tactic.Matrix

namespace CslibFrontierTests.ClippedFeedbackRegion

/-- The loop, with the clamp current as input and minus the clamp voltage as output. -/
def loop : RatLTI 2 1 1 := ⟨[[1/2, 1], [-20, -10]], [[0], [-1]], [[0, -1]], [[0]]⟩

def cert : ClipRegionCert where
  P := [[109/500, 7/1000], [7/1000, 1/125]]
  H := [[231/500, 251/250]]
  energy := [1/5000]
  sector := [79/5000]
  storage := ⟨[[1], [7/218, 1]], [109/500, 339/43600]⟩
  rails := [⟨[[1], [1288/1139, 1]], [1139/125000, 1229/284750]⟩]
  rate := ⟨[[1], [17/124, 1], [9251/155000, -1974859/44898750, 1]],
    [31/500, 35919/248000, 241264073/1122468750000]⟩

theorem cert_check : cert.check loop [1/100] [1] = true := by decide +kernel

/-- Rails twice as close: the same region reaches too far. -/
example : cert.check loop [1/100] [1/2] = false := by decide +kernel

/-- A stiffer clamp than declared to the certificate. -/
example : cert.check loop [0] [1] = false := by decide +kernel

/-- A missing witness for the rails. -/
example : { cert with rails := [] }.check loop [1/100] [1] = false := by decide +kernel

/-- A negative factor of the energy. -/
example : { cert with energy := [-1/5000] }.check loop [1/100] [1] = false := by decide +kernel

/-- A clamp to `± 1` behind a resistance of `1 / 100`. -/
noncomputable def law (v : ℝ) : ℝ := 100 * (max (v - 1) 0 + min (v + 1) 0)

theorem isRailLaw_law : IsRailLaw (1 / 100) (-1) 1 law where
  continuous := by unfold law; fun_prop
  eq_zero v hv := by simp [law, max_eq_right (sub_nonpos.2 hv.2), min_eq_right (by linarith [hv.1] :
    (0 : ℝ) ≤ v + 1)]
  nonneg v hv := by
    rw [law, max_eq_left (by linarith), min_eq_right (by linarith)]
    linarith
  mul_le v hv := by
    rw [law, max_eq_left (by linarith), min_eq_right (by linarith)]
    linarith
  nonpos v hv := by
    rw [law, max_eq_right (by linarith), min_eq_left (by linarith)]
    linarith
  le_mul v hv := by
    rw [law, max_eq_right (by linarith), min_eq_left (by linarith)]
    linarith

theorem locallyLipschitz_law : LocallyLipschitz law :=
  ((contDiff_const_smul (𝕜 := ℝ) (100 : ℝ)).locallyLipschitz (𝕂 := ℝ)).comp
    ((((contDiff_id.sub contDiff_const).locallyLipschitz (𝕂 := ℝ)).max (.const 0)).add
      (((contDiff_id.add contDiff_const).locallyLipschitz (𝕂 := ℝ)).min (.const 0)))

/-- The field of the loop with the clamp. -/
noncomputable abbrev loopField : (Fin 2 → ℝ) → Fin 2 → ℝ :=
  field loop.toSystem.A loop.toSystem.B loop.toSystem.C (fun _ => law) 0 0

theorem loopField_zero : loopField 0 = 0 := by
  simp [loopField, field, law, funext_iff, mulVec, dotProduct]

/-- **Recovery from a stated range**: from every start with `|p| ≤ 2` and `|v| ≤ 1` there is a
solution, and every solution from there converges to the rest point. -/
theorem recovers {a : Fin 2 → ℝ} (h₀ : |a 0| ≤ 2) (h₁ : |a 1| ≤ 1) :
    (∃ x : ℝ → Fin 2 → ℝ, x 0 = a ∧ ∀ t ≥ 0, HasDerivWithinAt x (loopField (x t)) (Ici 0) t) ∧
      ∀ x : ℝ → Fin 2 → ℝ, x 0 = a →
        (∀ t ≥ 0, HasDerivWithinAt x (loopField (x t)) (Ici 0) t) → Tendsto x atTop (𝓝 0) := by
  obtain ⟨δ, h⟩ := ClipRegionCert.exists_isRegionStorage_of_check cert_check
  have hd (k : Fin 1) : (-1 : ℝ) + (([1].getD k 0 : ℚ) : ℝ) ≤
      (0 : Fin 1 → ℝ) k - (loop.toSystem.C *ᵥ 0) k ∧
      (0 : Fin 1 → ℝ) k - (loop.toSystem.C *ᵥ 0) k + (([1].getD k 0 : ℚ) : ℝ) ≤ 1 := by
    fin_cases k
    simp
  have hg (k : Fin 1) : IsRailLaw (([1/100].getD k 0 : ℚ) : ℝ) (-1) 1 law := by
    fin_cases k
    simpa using isRailLaw_law
  have hstart : regionStorage loop.toSystem.C ((ofLists 2 2 cert.P).map (↑))
      (fun k => ((cert.energy.getD k 0 : ℚ) : ℝ)) (fun _ => law) 0 0 a ≤ 1 := by
    have hz (k : Fin 1) : ∫ σ in (0 : ℝ)..-(loop.toSystem.C *ᵥ (a - 0)) k,
        law ((0 : Fin 1 → ℝ) k - (loop.toSystem.C *ᵥ 0) k + σ) = 0 := by
      refine isRailLaw_law.integral_eq_zero (by simp) ?_
      fin_cases k
      simpa [loop, RatLTI.toSystem, mulVec, dotProduct, ofLists_apply, ofList_apply,
        ← abs_le] using h₁
    simp only [regionStorage, hz]
    have := abs_le.1 h₀
    have := abs_le.1 h₁
    simp [cert, mulVec, dotProduct, Fin.sum_univ_two, ofLists_apply, ofList_apply]
    nlinarith [sq_nonneg (a 0 - 2 * a 1), sq_nonneg (a 0 + 2 * a 1)]
  refine ⟨h.exists_solution hg (fun _ => locallyLipschitz_law) hd loopField_zero hstart, ?_⟩
  rintro x rfl hx
  exact h.tendsto hg hd loopField_zero hx hstart

/-- **Not from every start**: the loop can also rest with its output beyond the rail. -/
theorem loopField_stuck : loopField ![-20 / 7, 10 / 7] = 0 := by
  have h : law (10 / 7) = 300 / 7 := by norm_num [law]
  funext i
  fin_cases i <;>
    norm_num [loopField, field, loop, RatLTI.toSystem, mulVec, dotProduct, Fin.sum_univ_two,
      ofLists_apply, ofList_apply, h]

end CslibFrontierTests.ClippedFeedbackRegion
