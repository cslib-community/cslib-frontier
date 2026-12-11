/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Boolean-Cube Alternating Sum and Multilinear Polarization Identity

Pure-Mathlib algebraic polarization identities over any commutative ring `R`:

* `Cslib.Algebra.sum_powerset_neg_one_pow`: alternating sum `∑_{T ⊆ U} (-1)^{|U| - |T|}` equals `1`
  when `U = ∅` and `0` otherwise.
* `Cslib.Algebra.boolean_cube_polarization`: exact Boolean-cube polarization identity
  `∑_{S ⊆ Fin k} (-1)^{k - |S|} (∑_{i ∈ S} x_i)^k = k! ∏_{i : Fin k} x_i`.
-/

public section

namespace Cslib.Algebra

open scoped BigOperators

/-- Alternating subset sum on the powerset of `U`: `1` if `U = ∅`, and `0` otherwise. -/
theorem sum_powerset_neg_one_pow {R α : Type*} [CommRing R] [DecidableEq α] (U : Finset α) :
    (∑ T ∈ U.powerset, (-1 : R) ^ (U.card - T.card)) = if U = ∅ then 1 else 0 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have hne : insert a U ≠ ∅ := (Finset.insert_nonempty a U).ne_empty
    rw [ite_eq_right hne, Finset.powerset_insert]
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT hTa
      rcases Finset.mem_image.mp hTa with ⟨S, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a S))
    have hinj : Set.InjOn (insert a) (U.powerset : Set (Finset α)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have := congrArg (fun X => X.erase a) heq
      simpa only [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
    rw [Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun T hT => ?_
    have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
    have hle : T.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haT]
    have hexp : U.card + 1 - T.card = (U.card - T.card) + 1 := by omega
    have hexp2 : U.card + 1 - (T.card + 1) = U.card - T.card := by omega
    rw [hexp, hexp2, pow_succ]
    ring

/-- **Boolean-cube polarization identity:** over any commutative ring `R`,
`∑_{S ⊆ Fin k} (-1)^{k - |S|} (∑_{i ∈ S} x_i)^k = k! ∏_{i : Fin k} x_i`. -/
theorem boolean_cube_polarization {R : Type*} [CommRing R] (k : ℕ) (x : Fin k → R) :
    (∑ S : Finset (Fin k), (-1 : R) ^ (k - S.card) * (∑ i ∈ S, x i) ^ k) =
      (k.factorial : R) * ∏ i : Fin k, x i := by
  classical
  have hexp : ∀ S : Finset (Fin k),
      (∑ i ∈ S, x i) ^ k =
        ∑ f : Fin k → Fin k, if Finset.univ.image f ⊆ S then ∏ t : Fin k, x (f t) else 0 := by
    intro S
    have h1 : (∑ i ∈ S, x i) = ∑ i : Fin k, if i ∈ S then x i else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    rw [h1, Fintype.sum_pow]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hsub : Finset.univ.image f ⊆ S
    · rw [ite_eq_left hsub]
      refine Finset.prod_congr rfl fun t _ => ?_
      exact ite_eq_left (hsub (Finset.mem_image_of_mem f (Finset.mem_univ t)))
    · rw [ite_eq_right hsub]
      obtain ⟨y, hy_im, hyS⟩ := Finset.not_subset.mp hsub
      rcases Finset.mem_image.mp hy_im with ⟨t₀, -, rfl⟩
      exact Finset.prod_eq_zero (Finset.mem_univ t₀) (ite_eq_right hyS)
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ f : Fin k → Fin k,
      (∑ S : Finset (Fin k),
        (-1 : R) ^ (k - S.card) *
          (if Finset.univ.image f ⊆ S then ∏ t : Fin k, x (f t) else 0)) =
      if Function.Bijective f then ∏ i : Fin k, x i else 0 := by
    intro f
    let Im := Finset.univ.image f
    let U := (Finset.univ : Finset (Fin k)) \ Im
    have hIm_U : Disjoint Im U := Finset.disjoint_sdiff
    have hcard_ImU : Im.card + U.card = k := by
      have := Finset.card_union_of_disjoint hIm_U
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ Im), Finset.card_fin] at this
      exact this.symm
    have hfactor : (∑ S : Finset (Fin k),
        (-1 : R) ^ (k - S.card) * (if Im ⊆ S then ∏ t : Fin k, x (f t) else 0)) =
        (∑ S : Finset (Fin k), if Im ⊆ S then (-1 : R) ^ (k - S.card) else 0) *
          ∏ t : Fin k, x (f t) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h : Im ⊆ S <;> simp [h]
    rw [hfactor]
    have hbij_pow : (∑ S : Finset (Fin k), if Im ⊆ S then (-1 : R) ^ (k - S.card) else 0) =
        ∑ T ∈ U.powerset, (-1 : R) ^ (U.card - T.card) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun S _ => S \ Im) ?_ ?_ ?_ ?_
      · intro S _
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ S) le_rfl)
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 := (Finset.mem_filter.mp hS₁).2
        have h2 := (Finset.mem_filter.mp hS₂).2
        calc S₁ = Im ∪ (S₁ \ Im) := (Finset.union_sdiff_of_subset h1).symm
          _ = Im ∪ (S₂ \ Im) := by rw [heq]
          _ = S₂ := Finset.union_sdiff_of_subset h2
      · intro T hT
        refine ⟨Im ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
        exact Finset.union_sdiff_cancel_left
          (Disjoint.mono_right (Finset.mem_powerset.mp hT) hIm_U)
      · intro S hS
        have hsub := (Finset.mem_filter.mp hS).2
        have hcardS : S.card = Im.card + (S \ Im).card := by
          rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset hsub]
        have hexpEq : k - S.card = U.card - (S \ Im).card := by omega
        rw [hexpEq]
    rw [hbij_pow, sum_powerset_neg_one_pow]
    have hU_empty_iff : U = ∅ ↔ Function.Bijective f := by
      have h1 : U = ∅ ↔ Im = Finset.univ := by
        simp only [U, Finset.sdiff_eq_empty_iff_subset]
        exact ⟨fun h => le_antisymm (Finset.subset_univ Im) h, fun h => h ▸ Finset.Subset.rfl⟩
      have h2 : Im = Finset.univ ↔ Function.Surjective f := by
        simp only [Im, Finset.ext_iff, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨fun h b => h b, fun h b => h b⟩
      exact h1.trans (h2.trans Finite.surjective_iff_bijective)
    by_cases hbij : Function.Bijective f
    · rw [ite_eq_left (hU_empty_iff.mpr hbij), ite_eq_left hbij, one_mul]
      exact Equiv.prod_comp (Equiv.ofBijective f hbij) x
    · rw [ite_eq_right (mt hU_empty_iff.mp hbij), ite_eq_right hbij, zero_mul]
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard_bij : (Finset.univ.filter fun f : Fin k → Fin k => Function.Bijective f).card =
      Fintype.card (Equiv.Perm (Fin k)) := by
    refine Finset.card_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
      (fun _ _ => Finset.mem_univ _)
      (fun f₁ _ f₂ _ h => funext fun t => Equiv.congr_fun h t)
      (fun σ _ => ⟨⇑σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩,
        Equiv.ext fun _ => rfl⟩)
  rw [hcard_bij, Fintype.card_perm, Fintype.card_fin]

end Cslib.Algebra

end
