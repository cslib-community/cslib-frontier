/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Pointwise

/-! # Injective images of finite uniform distributions -/

public section

namespace Cslib.Probability.PMF

variable {α β : Type*}

/-- The image of a flat law is flat when the map is injective on its support. -/
theorem map_uniformOfFinset_of_injOn [DecidableEq β] (s : Finset α) (hs : s.Nonempty)
    {f : α → β} (hf : Set.InjOn f (s : Set α)) :
    (PMF.uniformOfFinset s hs).map f = PMF.uniformOfFinset (s.image f) (hs.image f) := by
  ext b
  rw [PMF.uniformOfFinset_apply, Finset.card_image_of_injOn hf]
  by_cases hb : b ∈ s.image f
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [ite_eq_left hb, map_apply_eq_of_unique _ rfl, PMF.uniformOfFinset_apply, ite_eq_left ha]
    exact fun a' ha' h => hf ((PMF.mem_support_uniformOfFinset_iff _ _).mp ha') ha h
  · rw [ite_eq_right hb]
    exact map_apply_eq_zero_of_forall_ne _ fun a ha h =>
      hb (Finset.mem_image.mpr ⟨a, (PMF.mem_support_uniformOfFinset_iff _ _).mp ha, h⟩)

end Cslib.Probability.PMF
