/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.System

/-! The two-valued wire between distinct parties at one site has a zero placement rate.
Its nonzero diagonal entries still admit the cover bound at that rate. -/

set_option linter.privateModule false

open Cslib.PartyTensor

example :
    let S := SpectralSpace.ofSubsingleton ℚ Unit
    let z : Fin 2 → Unit := fun _ => ()
    let t := wire ℚ 2 (0 : Fin 2) 1
    (∀ v : Fin 2, t.entry (fun _ _ => v) = 1) ∧
      S.toPriceSystem.rate z = 0 ∧ S.toPriceSystem.price z t ≤ 0 := by
  let S := SpectralSpace.ofSubsingleton ℚ Unit
  let z : Fin 2 → Unit := fun _ => ()
  have hrate : S.toPriceSystem.rate z = 0 := by
    change S.delta (Finset.univ.image z) = 0
    have hsites : Finset.univ.image z = {(), ()} := by
      ext u
      cases u
      simp [z]
    rw [hsites, S.delta_pair, dist_self]
  let t := wire ℚ 2 (0 : Fin 2) 1
  have hprice : S.toPriceSystem.price z t = 0 := by
    change S.delta _ * Real.log (S.point z t) = 0
    rw [S.price_wire z 0 1 (by decide), dist_self, zero_mul]
  have hentry (v : Fin 2) : t.entry (fun _ _ => v) = 1 := by
    change (unit ℚ (Fin 2) 2).entry (fun _ => v) = 1
    exact unit_entry_of (fun _ _ => rfl)
  have hcover : t.CoveredBy (fun _ : Fin 1 => t) := by
    exact coveredBy_iff.2 ⟨fun _ => t.entry, fun x => by simp, fun _ => le_rfl⟩
  refine ⟨hentry, hrate, ?_⟩
  have hnonzero : t.entry (fun _ _ => (0 : Fin 2)) ≠ 0 := (hentry 0).trans_ne one_ne_zero
  simpa only [hrate, zero_mul, add_zero] using
    S.toPriceSystem.price_le_of_coveredBy z hcover hnonzero (fun _ => Or.inr hprice.le)
