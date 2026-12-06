/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Counting permutations by their image on a finite subset

A uniform permutation of `Fin n` maps a `k`-element subset `S_x` to each `k`-element subset `U`
equally often, `k! * (n - k)!` times. Consequently, the number of permutations `σ` whose image
`S_x.image σ` satisfies a predicate `P` equals the number of `k`-element subsets satisfying `P`
multiplied by `k! * (n - k)!` (`Finset.perm_image_card_eq_subset_card_mul`), proved via
`DomMulAct.stabilizer_card`.
-/

public section

open Finset

namespace Finset

private theorem card_perm_image_eq {n k : ℕ} (S_x U : Finset (Fin n))
    (hSx : S_x.card = k) (hUk : U.card = k) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        S_x.image (σ : Fin n → Fin n) = U).card =
      k.factorial * (n - k).factorial := by
  classical
  let f : Fin n → Bool := fun x => decide (x ∈ S_x)
  let g : Fin n → Bool := fun y => decide (y ∈ U)
  have hf_true : Fintype.card {a // f a = true} = k := by
    simpa [f, Fintype.card_coe] using hSx
  have hg_true : Fintype.card {a // g a = true} = k := by
    simpa [g, Fintype.card_coe] using hUk
  have hfib : ∀ b : Bool, Fintype.card {a // f a = b} = Fintype.card {a // g a = b} := by
    intro b
    cases b
    · simp only [f, g, decide_eq_false_iff_not, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_fin, hSx, hUk]
    · exact hf_true.trans hg_true.symm
  let e : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv fun b => Fintype.equivOfCardEq (hfib b)
  have he : ∀ a, g (e a) = f a := Equiv.ofFiberEquiv_map _
  have he' : ∀ a, f (e.symm a) = g a := fun a => by rw [← he, e.apply_symm_apply]
  have him_iff : ∀ σ : Equiv.Perm (Fin n),
      S_x.image (σ : Fin n → Fin n) = U ↔ g ∘ (σ : Fin n → Fin n) = f := by
    intro σ
    rw [Finset.ext_iff, funext_iff]
    constructor
    · intro h x
      have hx := h (σ x)
      simp only [mem_image, Equiv.apply_eq_iff_eq, exists_eq_right] at hx
      simp only [Function.comp_apply, f, g, decide_eq_decide]
      exact hx.symm
    · intro h y
      have hy := h (σ.symm y)
      simp only [Function.comp_apply, Equiv.apply_symm_apply, f, g, decide_eq_decide] at hy
      simp only [mem_image]
      exact ⟨fun ⟨x, hx, hxy⟩ => hy.mpr (by rw [← hxy]; simpa using hx),
        fun hyU => ⟨σ.symm y, hy.mp hyU, Equiv.apply_symm_apply σ y⟩⟩
  have hstab := DomMulAct.stabilizer_card f
  have hf_false : Fintype.card {a // f a = false} = n - k := by
    simp [f, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hSx]
  rw [Fintype.prod_bool, hf_true, hf_false] at hstab
  rw [← hstab, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun σ => ⟨e⁻¹ * σ.val, by
        funext a
        change f (e.symm (σ.val a)) = f a
        rw [he']
        exact congrFun ((him_iff σ.val).mp σ.prop) a⟩
      invFun := fun τ => ⟨e * τ.val, (him_iff (e * τ.val)).mpr (by
        funext a
        change g (e (τ.val a)) = f a
        rw [he]
        exact congrFun τ.prop a)⟩
      left_inv := fun σ => Subtype.ext (mul_inv_cancel_left e σ.val)
      right_inv := fun τ => Subtype.ext (inv_mul_cancel_left e τ.val) }

open Classical in
/-- Counting permutations of `Fin n` whose image on a `k`-element subset `S_x` satisfies `P`. -/
theorem perm_image_card_eq_subset_card_mul {n k : ℕ} (S_x : Finset (Fin n)) (hSx : S_x.card = k)
    (P : Finset (Fin n) → Prop) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => P (S_x.image (σ : Fin n → Fin n))).card =
      (Finset.univ.filter fun U : Finset (Fin n) => U.card = k ∧ P U).card *
        (k.factorial * (n - k).factorial) := by
  let U_set := Finset.univ.filter fun U : Finset (Fin n) => U.card = k ∧ P U
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm (Fin n) => S_x.image (σ : Fin n → Fin n))
    (s := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => P (S_x.image (σ : Fin n → Fin n)))
    (t := U_set) (fun σ hσ => by
      refine mem_filter.mpr ⟨mem_univ _, ?_, (mem_filter.mp hσ).2⟩
      rw [card_image_of_injective _ σ.injective, hSx])
  rw [hpart]
  refine (sum_congr rfl fun U hU => ?_).trans (by rw [sum_const, smul_eq_mul])
  have hUk : U.card = k := (mem_filter.mp hU).2.1
  have hPU : P U := (mem_filter.mp hU).2.2
  have hfiber_filter :
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          P (S_x.image (σ : Fin n → Fin n))).filter
        fun σ : Equiv.Perm (Fin n) => S_x.image (σ : Fin n → Fin n) = U) =
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) => S_x.image (σ : Fin n → Fin n) = U := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h => h ▸ hPU
  rw [hfiber_filter, card_perm_image_eq S_x U hSx hUk]

end Finset
