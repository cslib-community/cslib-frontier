/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Additive.RuzsaTriangle
import Mathlib.Data.ZMod.Basic

/-!
# Tests for Entropic Ruzsa Distance and Triangle Inequality

Concrete finite-group evaluations (on `ZMod 4` and `BitString 2`), a sharp triangle-inequality
witness via the order-2 subgroup `{0, 2} ⊆ ZMod 4`, and conditional Ruzsa distance checks.
-/

namespace CslibFrontierTests.Probability.Additive.RuzsaTriangle

open Cslib Cslib.Probability Cslib.Probability.RuzsaTriangle PMF

/-- Point-mass Ruzsa distance on `ZMod 4` vanishes identically. -/
example : ruzsaDist (PMF.pure (0 : ZMod 4)) (PMF.pure 1) = 0 :=
  ruzsaDist_pure_pure 0 1

/-- Point mass vs. uniform on `ZMod 4`: `d[0; U(ZMod 4)] = (log₂ 4 - 0) / 2 = 1`. -/
example : ruzsaDist (PMF.pure (0 : ZMod 4)) (PMF.uniformOfFintype (ZMod 4)) = 1 := by
  rw [ruzsaDist_uniformOfFintype_right, entropy_pure, ZMod.card]
  have hlog : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  norm_num [hlog]

/-- Sharp subgroup witness in `ZMod 4`: let `uH` be uniform on the order-2 subgroup `H = {0, 2}`.
Then `d[uH; uH] = 0`, `d[0; uH] = 1/2`, `d[uH; U] = 1/2`, and the triangle inequality
`d[0; U] ≤ d[0; uH] + d[uH; U]` is achieved with equality `1 = 1/2 + 1/2`. -/
example :
    let s : Finset (ZMod 4) := {0, 2}
    let hne : s.Nonempty := ⟨0, by decide⟩
    let uH : PMF (ZMod 4) := PMF.uniformOfFinset s hne
    let uG : PMF (ZMod 4) := PMF.uniformOfFintype (ZMod 4)
    ruzsaDist uH uH = 0 ∧
      ruzsaDist (PMF.pure (0 : ZMod 4)) uH = 1 / 2 ∧
      ruzsaDist uH uG = 1 / 2 ∧
      ruzsaDist (PMF.pure (0 : ZMod 4)) uG =
        ruzsaDist (PMF.pure (0 : ZMod 4)) uH + ruzsaDist uH uG := by
  intro s hne uH uG
  let H : AddSubgroup (ZMod 4) :=
    { carrier := {x : ZMod 4 | x = 0 ∨ x = 2}
      zero_mem' := Or.inl rfl
      add_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> decide
      neg_mem' := by rintro a (rfl | rfl) <;> decide }
  have hsH : (s : Set (ZMod 4)) = (H : Set (ZMod 4)) := by
    ext x
    simp [s, H]
  have hentH : entropy uH = 1 := by
    let f : ZMod 2 → ZMod 4 := fun x => if x = 0 then 0 else 2
    have hfinj : Function.Injective f := by decide
    have hmap : (PMF.uniformOfFintype (ZMod 2)).map f = uH := by
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      have hcard : s.card = 2 := by decide
      ext z
      rw [PMF.map_apply, tsum_fintype, huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
      dsimp only [uH, f]
      rw [PMF.uniformOfFinset_apply, hcard]
      by_cases h0 : z = 0
      · subst h0
        simp [s, PMF.uniformOfFintype_apply, show (0 : ZMod 4) ≠ 2 by decide]
      · by_cases h2 : z = 2
        · subst h2
          simp [s, PMF.uniformOfFintype_apply, show (2 : ZMod 4) ≠ 0 by decide]
        · simp [s, h0, h2]
    rw [← hmap, entropy_map_of_injective _ hfinj, entropy_uniform, ZMod.card]
    norm_num [Real.logb_self_eq_one one_lt_two]
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  have h0H : ruzsaDist (PMF.pure (0 : ZMod 4)) uH = 1 / 2 := by
    rw [ruzsaDist_pure_left, hentH]
  have hHG : ruzsaDist uH uG = 1 / 2 := by
    rw [ruzsaDist_uniformOfFintype_right, ZMod.card, hentH]
    norm_num [hlog4]
  have h0G : ruzsaDist (PMF.pure (0 : ZMod 4)) uG = 1 := by
    rw [ruzsaDist_uniformOfFintype_right, entropy_pure, ZMod.card]
    norm_num [hlog4]
  refine ⟨ruzsaDist_uniformOfFinset_subgroup H s hsH hne, h0H, hHG, ?_⟩
  linarith [ruzsaDist_triangle (PMF.pure (0 : ZMod 4)) uH uG]

/-- On `BitString 2`, Ruzsa distance between a point mass and uniform equals `1`. -/
example :
    ruzsaDist (PMF.pure (fun _ : Fin 2 => false)) (PMF.uniformOfFintype (BitString 2)) = 1 := by
  rw [ruzsaDist_uniformOfFintype_right, entropy_pure]
  have hcard : Fintype.card (BitString 2) = 4 := by decide
  rw [hcard]
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  norm_num [hlog4]

/-- Concrete conditional Ruzsa triangle inequality on `ZMod 2 × Fin 2` with uniform / deterministic
joint laws. -/
example :
    let px : PMF (ZMod 2 × Fin 2) := PMF.pure (0, 0)
    let py : PMF (ZMod 2 × Fin 2) := PMF.uniformOfFintype (ZMod 2 × Fin 2)
    let pz : PMF (ZMod 2 × Fin 2) := PMF.pure (1, 0)
    0 ≤ condRuzsaDist px py ∧ condRuzsaDist px pz ≤ condRuzsaDist px py + condRuzsaDist py pz :=
  ⟨condRuzsaDist_nonneg _ _, condRuzsaDist_triangle _ _ _⟩

end CslibFrontierTests.Probability.Additive.RuzsaTriangle
