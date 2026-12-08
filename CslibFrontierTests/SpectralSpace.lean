/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.System

/-! The two-valued wire between distinct parties at one site has a zero placement rate.
Its nonzero diagonal entries admit the cover bound at that rate. The scalar unit also
admits the restriction and product rules at the empty placement. -/

set_option linter.privateModule false

open Cslib Cslib.PartyTensor

private noncomputable def singletonSpace : SpectralSpace ℚ Unit where
  point := fun {I} _ _ _ => SpectralPoint.support ℚ I
  delta := fun _ => 0
  delta_nonneg := fun _ => le_rfl
  delta_empty := rfl
  delta_pair := fun x y => by rw [Subsingleton.elim x y, dist_self]
  point_unit := fun _ h => (lt_irrefl _ h).elim
  price_push := by intros; simp

example :
    let S := singletonSpace
    let z : Fin 2 → Unit := fun _ => ()
    let t := wire ℚ 2 (0 : Fin 2) 1
    (∀ v : Fin 2, t.entry (fun _ _ => v) = 1) ∧
      S.toPricedSpace.scale z = 0 ∧ S.toPricedSpace.price z t ≤ 0 := by
  let S := singletonSpace
  let z : Fin 2 → Unit := fun _ => ()
  have hrate : S.toPricedSpace.scale z = 0 := by
    change S.delta (Finset.univ.image z) = 0
    have hsites : Finset.univ.image z = {(), ()} := by
      ext u
      cases u
      simp [z]
    rw [hsites, S.delta_pair, dist_self]
  let t := wire ℚ 2 (0 : Fin 2) 1
  have hprice : S.toPricedSpace.price z t = 0 := by
    rw [S.toPricedSpace_hasExactWirePrices.price_wire z 0 1 (by decide), dist_self, zero_mul]
  have hentry (v : Fin 2) : t.entry (fun _ _ => v) = 1 := by
    change (unit ℚ (Fin 2) 2).entry (fun _ => v) = 1
    exact unit_entry_of (fun _ _ => rfl)
  have hcover : t.CoveredBy (fun _ : Fin 1 => t) := by
    exact coveredBy_iff.2 ⟨fun _ => t.entry, fun x => by simp, fun _ => le_rfl⟩
  refine ⟨hentry, hrate, ?_⟩
  have hnonzero : t.entry (fun _ _ => (0 : Fin 2)) ≠ 0 := (hentry 0).trans_ne one_ne_zero
  simpa only [hrate, zero_mul, add_zero] using
    S.toPricedSpace.price_le_of_coveredBy z hcover hnonzero (fun _ => Or.inr hprice.le)

example (P : PricedSpace ℚ Unit) :
    let z : Empty → Unit := Empty.elim
    let t : PartyTensor ℚ Empty := 1
    P.price z t ≤ P.price z t ∧ P.price z (t * t) = P.price z t + P.price z t := by
  dsimp only
  let z : Empty → Unit := Empty.elim
  let t : PartyTensor ℚ Empty := 1
  have ht : t.entry (fun _ => ()) ≠ 0 := one_ne_zero
  exact ⟨P.price_le_of_le z le_rfl ht, P.price_mul z ht ht⟩

example : singletonSpace.toPricedSpace.price (Empty.elim : Empty → Unit)
    (1 : PartyTensor ℚ Empty) = 0 :=
  singletonSpace.price_isEmpty _ _

example {X : Type} [PseudoMetricSpace X] [DecidableEq X] (S : SpectralSpace ℚ X)
    (z : Unit → X) :
    let t := (1 : PartyTensor ℚ (Fin 2)).withEntry (fun _ => 0)
    S.toPricedSpace.price z (push (fun _ => ()) t) =
      S.toPricedSpace.price (fun _ => z ()) t :=
  S.toPricedSpace.price_push z (fun _ => ()) _
