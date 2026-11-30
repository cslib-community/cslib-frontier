/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Basic
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Necessary and sufficient affine-subspace characterization of affine dispersers over `𝔽₂`

`Cslib.BitString.isAffineDisperser_of_forall_exists_ne` proves one direction of the subspace
characterization of `Cslib.BitString.IsAffineDisperser`: nonconstancy on every `d`-dimensional
`AffineSubspace Bool (BitString n)` implies `IsAffineDisperser f d`. Because `Bool` is not a
`Field`, the converse cannot extract a basis over `Bool`. Passing along the canonical coordinatewise
bijection `BitString n ≃ (Fin n → ZMod 2)` built from `Cslib.BitString.bitEquiv.symm`
(`bitStringEquivZMod2`), `ZMod 2` is a field, yielding the exact two-sided characterization
`isAffineDisperser_iff_forall_affineSubspace_zmod2`: `IsAffineDisperser f d` holds if and only if
`f` is nonconstant on every nonempty `d`-dimensional `AffineSubspace (ZMod 2) (Fin n → ZMod 2)`.

## Main definitions

* `Cslib.BitString.bitStringEquivZMod2`: coordinatewise bijection between `BitString n` and
  `Fin n → ZMod 2` built from `Cslib.BitString.bitEquiv.symm`.

## Main results

* `Cslib.BitString.isAffineDisperser_iff_forall_affineSubspace_zmod2`: `f` is an affine disperser
  for dimension `d` iff `f` is nonconstant on every nonempty `d`-dimensional affine subspace of
  `Fin n → ZMod 2`.
-/

public section

namespace Cslib.BitString

open Finset Module

/-- Coordinatewise bijection between `BitString n` and `Fin n → ZMod 2`, built from
`Cslib.BitString.bitEquiv.symm`. -/
@[expose] def bitStringEquivZMod2 (n : ℕ) : BitString n ≃ (Fin n → ZMod 2) :=
  Equiv.arrowCongr (Equiv.refl (Fin n)) bitEquiv.symm.toEquiv

@[simp]
theorem bitStringEquivZMod2_apply {n : ℕ} (x : BitString n) (i : Fin n) :
    bitStringEquivZMod2 n x i = bitEquiv.symm (x i) :=
  rfl

@[simp]
theorem bitStringEquivZMod2_symm_apply {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    (bitStringEquivZMod2 n).symm v i = bitEquiv (v i) :=
  rfl

theorem bitStringEquivZMod2_add {n : ℕ} (x y : BitString n) :
    bitStringEquivZMod2 n (x + y) = bitStringEquivZMod2 n x + bitStringEquivZMod2 n y :=
  funext fun i ↦ map_add bitEquiv.symm (x i) (y i)

private theorem zmod2_vec_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize v i = z
  fin_cases z <;> rfl

/-- **Two-sided affine-subspace characterization of `IsAffineDisperser`**: a Boolean function
`f : BitString n → Bool` is an affine disperser for dimension `d` if and only if on every nonempty
`d`-dimensional `AffineSubspace (ZMod 2) (Fin n → ZMod 2)` there exist two points where `f` takes
distinct values. -/
theorem isAffineDisperser_iff_forall_affineSubspace_zmod2 {n d : ℕ} (f : BitString n → Bool) :
    IsAffineDisperser f d ↔
      ∀ A : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
        (A : Set (Fin n → ZMod 2)).Nonempty →
        finrank (ZMod 2) A.direction = d →
        ∃ u ∈ A, ∃ v ∈ A, f ((bitStringEquivZMod2 n).symm u) ≠
          f ((bitStringEquivZMod2 n).symm v) := by
  constructor
  · intro hf A ⟨c, hc⟩ hdim
    let e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] A.direction :=
      LinearEquiv.ofFinrankEq (Fin d → ZMod 2) A.direction (by rw [Module.finrank_fin_fun, hdim])
    let emb : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      A.direction.subtype.comp e.toLinearMap
    have hemb_inj : Function.Injective emb := Subtype.val_injective.comp e.injective
    let g : BitString d → BitString n :=
      fun x ↦ (bitStringEquivZMod2 n).symm (emb (bitStringEquivZMod2 d x) + c)
    have hg_aff : IsAffine g := fun x y z ↦ by
      apply (bitStringEquivZMod2 n).injective
      simp only [g, bitStringEquivZMod2_add, Equiv.apply_symm_apply, map_add]
      funext i
      simp only [Pi.add_apply]
      have hc2 : c i + c i = 0 := congrFun (zmod2_vec_add_self c) i
      calc emb (bitStringEquivZMod2 d x) i + emb (bitStringEquivZMod2 d y) i +
              emb (bitStringEquivZMod2 d z) i + c i
          = emb (bitStringEquivZMod2 d x) i + emb (bitStringEquivZMod2 d y) i +
              emb (bitStringEquivZMod2 d z) i + c i + (c i + c i) := by rw [hc2, add_zero]
        _ = (emb (bitStringEquivZMod2 d x) i + c i) + (emb (bitStringEquivZMod2 d y) i + c i) +
              (emb (bitStringEquivZMod2 d z) i + c i) := by ring
    have hg_inj : Function.Injective g := fun x y hEq ↦
      (bitStringEquivZMod2 d).injective
        (hemb_inj (add_right_cancel ((bitStringEquivZMod2 n).symm.injective hEq)))
    obtain ⟨x, y, hne⟩ := hf g hg_aff hg_inj
    have hmemA : ∀ z : BitString d, emb (bitStringEquivZMod2 d z) + c ∈ A := fun z ↦ by
      simpa [emb] using
        AffineSubspace.vadd_mem_of_mem_direction (e (bitStringEquivZMod2 d z)).property hc
    exact ⟨_, hmemA x, _, hmemA y, hne⟩
  · intro hall g hg_aff hg_inj
    let c : Fin n → ZMod 2 := bitStringEquivZMod2 n (g 0)
    have hlin_add : ∀ x y : BitString d,
        bitStringEquivZMod2 n (g (x + y)) + c =
          (bitStringEquivZMod2 n (g x) + c) + (bitStringEquivZMod2 n (g y) + c) := fun x y ↦ by
      have h0 := hg_aff x y 0
      rw [add_zero] at h0
      rw [h0, bitStringEquivZMod2_add, bitStringEquivZMod2_add]
      funext i
      simp only [Pi.add_apply]
      ring
    let L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun := fun u ↦ bitStringEquivZMod2 n (g ((bitStringEquivZMod2 d).symm u)) + c
        map_add' := fun u v ↦ by
          have hsymm : (bitStringEquivZMod2 d).symm (u + v) =
              (bitStringEquivZMod2 d).symm u + (bitStringEquivZMod2 d).symm v := by
            apply (bitStringEquivZMod2 d).injective
            rw [bitStringEquivZMod2_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
              Equiv.apply_symm_apply]
          rw [hsymm, hlin_add]
        map_smul' := fun r u ↦ by
          have hr : r = 0 ∨ r = 1 := by
            fin_cases r <;> [exact Or.inl rfl; exact Or.inr rfl]
          rcases hr with rfl | rfl
          · have h0 : (bitStringEquivZMod2 d).symm 0 = 0 := by
              apply (bitStringEquivZMod2 d).injective
              have h := bitStringEquivZMod2_add (0 : BitString d) 0
              rw [zero_add] at h
              have h00 : bitStringEquivZMod2 d 0 + bitStringEquivZMod2 d 0 = 0 :=
                zmod2_vec_add_self _
              rw [← h] at h00
              rw [Equiv.apply_symm_apply, h00]
            simp only [zero_smul, RingHom.id_apply, h0]
            exact zmod2_vec_add_self c
          · simp }
    have hL_inj : Function.Injective L := fun u v hEq ↦ by
      apply (bitStringEquivZMod2 d).symm.injective
      apply hg_inj
      apply (bitStringEquivZMod2 n).injective
      exact add_right_cancel hEq
    let A : AffineSubspace (ZMod 2) (Fin n → ZMod 2) := AffineSubspace.mk' c (LinearMap.range L)
    have hneA : (A : Set (Fin n → ZMod 2)).Nonempty := ⟨c, AffineSubspace.self_mem_mk' c _⟩
    have hdimA : finrank (ZMod 2) A.direction = d := by
      rw [AffineSubspace.direction_mk']
      have heq := (LinearEquiv.ofInjective L hL_inj).finrank_eq
      rw [Module.finrank_fin_fun] at heq
      exact heq.symm
    obtain ⟨u, huA, v, hvA, hne⟩ := hall A hneA hdimA
    have hmem_iff : ∀ w : Fin n → ZMod 2, w ∈ A ↔ ∃ x : BitString d,
        bitStringEquivZMod2 n (g x) = w := fun w ↦ by
      rw [AffineSubspace.mem_mk']
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨(bitStringEquivZMod2 d).symm t, ?_⟩
        have h1 : L t + c = w := by
          have : w - c + c = w := sub_add_cancel w c
          simpa [vsub_eq_sub, add_comm] using (congrArg (· + c) ht).trans this
        have h2 : L t + c = bitStringEquivZMod2 n (g ((bitStringEquivZMod2 d).symm t)) := by
          change bitStringEquivZMod2 n (g ((bitStringEquivZMod2 d).symm t)) + c + c = _
          rw [add_assoc, zmod2_vec_add_self, add_zero]
        exact h2.symm.trans h1
      · rintro ⟨x, rfl⟩
        refine ⟨bitStringEquivZMod2 d x, ?_⟩
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, vsub_eq_sub]
        funext i
        simp only [Pi.add_apply, Pi.sub_apply]
        have hc2 : c i + c i = 0 := congrFun (zmod2_vec_add_self c) i
        have : bitStringEquivZMod2 n (g x) i - c i = bitStringEquivZMod2 n (g x) i + c i := by
          have hsub : -(c i) = c i := neg_eq_iff_add_eq_zero.mpr hc2
          rw [sub_eq_add_neg, hsub]
        exact this.symm
    obtain ⟨x, hx⟩ := (hmem_iff u).mp huA
    obtain ⟨y, hy⟩ := (hmem_iff v).mp hvA
    refine ⟨x, y, ?_⟩
    have hx' : (bitStringEquivZMod2 n).symm u = g x := by
      rw [← hx, Equiv.symm_apply_apply]
    have hy' : (bitStringEquivZMod2 n).symm v = g y := by
      rw [← hy, Equiv.symm_apply_apply]
    rwa [hx', hy'] at hne

end Cslib.BitString
