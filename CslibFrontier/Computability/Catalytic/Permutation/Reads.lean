/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Computability.Catalytic.Permutation.Triangular
import Mathlib.Data.Fintype.EquivFin

/-!
# Data reads for catalytic indexing with three address blocks

`index_threeBlocks_dataLength` bounds the total length of four permutation programs
reading the database, separated by arbitrary permutations of the state depending on
the address alone. The input may be read repeatedly in arbitrary order within each
program. A false answer fixes all states and a true answer moves all states.

The original argument counts pairs of blocks omitting a bit. On data supported in
one such intersection there are only two data blocks. Exchanging the two parties in
`triangular_twoBlocks` bounds the size of the intersection.
-/

public section

namespace Cslib.Catalytic

open BranchingPrograms Equiv Finset

variable {S Y : Type*} [Fintype Y]

private theorem dataPair_bound [Fintype S] [Nonempty S] (J : Finset Y)
    (hm : Nat.log 2 (Fintype.card S ^ 2) + 1 < Fintype.card Y)
    (A C E : Y → Perm S) (B D : (Y → Bool) → Perm S)
    (h : ∀ y x, (∀ i ∉ J, x i = false) → ∀ s,
      (A y * B x * C y * D x * E y) s = s ↔ x y = false) :
    #J ≤ Nat.log 2 (Fintype.card S ^ 2) := by
  classical
  have bound (y : Y) : #(J.erase y) ≤ Nat.log 2 (Fintype.card S ^ 2) := by
    let e := (Fintype.equivFin ↥(J.erase y)).symm
    let a (i : Fin (Fintype.card ↥(J.erase y))) : Y := (e i).val
    let b (i : Fin (Fintype.card ↥(J.erase y))) : Y → Bool := fun j ↦ decide (j = a i)
    let X := {x : Y → Bool // ∀ i ∉ J, x i = false}
    let col (i : Fin (Fintype.card ↥(J.erase y))) : X := ⟨b i, by
      intro j hj
      have hi : a i ∈ J := (mem_erase.mp (e i).property).2
      exact decide_eq_false (fun hji ↦ hj (hji.symm ▸ hi))⟩
    have inj : Function.Injective a := Subtype.val_injective.comp e.injective
    have hle := triangular_twoBlocks (fun j (x : X) ↦ x.val j) A C E
      (fun x ↦ B x.val) (fun x ↦ D x.val) (fun j x ↦ h j x.val x.property)
      a col y ⟨fun _ ↦ false, fun _ _ ↦ rfl⟩ rfl
      (fun j ↦ decide_eq_false (mem_erase.mp (e j).property).1.symm) (fun _ ↦ rfl)
      (fun i j hij ↦ decide_eq_false (inj.ne hij.ne)) (fun i ↦ decide_eq_true rfl)
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      Nat.le_log_of_pow_le (by decide : 1 < 2) hle
  by_cases hu : J = univ
  · obtain ⟨y⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Y by omega)
    have hy := bound y
    rw [hu, card_erase_of_mem (mem_univ y), card_univ] at hy
    omega
  · obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card
      (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ J, hu⟩))
    simpa only [erase_eq_of_notMem hy] using bound y

private def omitted [DecidableEq Y] (P : MonoidProgram Y Bool (Perm S)) : Finset Y :=
  (P.toList.map Instruction.var).toFinsetᶜ

private theorem eval_blank [DecidableEq Y] (P : MonoidProgram Y Bool (Perm S)) {x : Y → Bool}
    {J : Finset Y} (hj : J ⊆ omitted P) (hx : ∀ i ∉ J, x i = false) :
    P.eval x = P.eval (fun _ ↦ false) := by
  rw [MonoidProgram.eval_eq_prod, MonoidProgram.eval_eq_prod]
  apply congrArg List.prod
  apply List.map_congr_left
  intro t ht
  have h : t.var ∉ J := fun ht' ↦ (mem_compl.mp (hj ht')) (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨t, ht, rfl⟩))
  simp only [Instruction.eval, hx _ h]

private theorem count_omitted [DecidableEq Y] (a c e g : Finset Y) :
    #a + #c + #e + #g ≤ Fintype.card Y + #(a ∩ c) + #(a ∩ e) + #(a ∩ g) +
      #(c ∩ e) + #(c ∩ g) + #(e ∩ g) := by
  have ha := card_union_add_card_inter a c
  have hb := card_union_add_card_inter (a ∪ c) e
  have hc := card_union_add_card_inter (a ∪ c ∪ e) g
  rw [union_inter_distrib_right] at hb
  rw [union_inter_distrib_right, union_inter_distrib_right] at hc
  have := card_le_univ (a ∪ c ∪ e ∪ g)
  have he := card_union_le (a ∩ e) (c ∩ e)
  have hg := card_union_le (a ∩ g) (c ∩ g)
  have hg' := card_union_le (a ∩ g ∪ c ∩ g) (e ∩ g)
  omega

private theorem length_add_omitted [DecidableEq Y] (P : MonoidProgram Y Bool (Perm S)) :
    Fintype.card Y ≤ P.toList.length + #(omitted P) := by
  have hl := List.toFinset_card_le (P.toList.map Instruction.var)
  rw [List.length_map] at hl
  rw [omitted, card_compl]
  omega

/-- With three address blocks and width `W`, INDEX on `m` entries needs at least
`3m - 6⌊log₂(W²)⌋` data reads. The transition on a true answer may depend on both
inputs, provided it has no fixed points. The address blocks themselves are free. -/
theorem index_threeBlocks_dataLength [Fintype S] [Nonempty S]
    (A C E G : MonoidProgram Y Bool (Perm S)) (B D F : Y → Perm S)
    (h : ∀ x y s, (A.eval x * B y * C.eval x * D y * E.eval x * F y * G.eval x) s = s ↔
      x y = false) :
    3 * Fintype.card Y ≤ A.toList.length + C.toList.length + E.toList.length +
      G.toList.length + 6 * Nat.log 2 (Fintype.card S ^ 2) := by
  classical
  by_cases hm : Nat.log 2 (Fintype.card S ^ 2) + 1 < Fintype.card Y
  case neg =>
    cases isEmpty_or_nonempty Y with
    | inl he => simp
    | inr he =>
      obtain ⟨y⟩ := he
      obtain ⟨s⟩ := ‹Nonempty S›
      have hs : 1 < Fintype.card S := Fintype.one_lt_card_iff.mpr
        ⟨_, s, (h (fun _ ↦ true) y s).not.mpr (by decide)⟩
      have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) (Nat.pow_le_pow_left hs 2)
      omega
  let z : Y → Bool := fun _ ↦ false
  have ac := dataPair_bound (omitted A ∩ omitted C) hm
    (fun y ↦ A.eval z * B y * C.eval z * D y) F (fun _ ↦ 1) E.eval G.eval (by
      intro y x hx
      simpa only [eval_blank A inter_subset_left hx, eval_blank C inter_subset_right hx,
        z, mul_one] using h x y)
  have ae := dataPair_bound (omitted A ∩ omitted E) hm (fun y ↦ A.eval z * B y)
    (fun y ↦ D y * E.eval z * F y) (fun _ ↦ 1) C.eval G.eval (by
      intro y x hx
      simpa only [eval_blank A inter_subset_left hx, eval_blank E inter_subset_right hx,
        z, mul_one, mul_assoc] using h x y)
  have ag := dataPair_bound (omitted A ∩ omitted G) hm (fun y ↦ A.eval z * B y) D
    (fun y ↦ F y * G.eval z) C.eval E.eval (by
      intro y x hx
      simpa only [eval_blank A inter_subset_left hx, eval_blank G inter_subset_right hx,
        z, mul_assoc] using h x y)
  have ce := dataPair_bound (omitted C ∩ omitted E) hm (fun _ ↦ 1)
    (fun y ↦ B y * C.eval z * D y * E.eval z * F y) (fun _ ↦ 1) A.eval G.eval (by
      intro y x hx
      simpa only [eval_blank C inter_subset_left hx, eval_blank E inter_subset_right hx,
        z, one_mul, mul_one, mul_assoc] using h x y)
  have cg := dataPair_bound (omitted C ∩ omitted G) hm (fun _ ↦ 1)
    (fun y ↦ B y * C.eval z * D y) (fun y ↦ F y * G.eval z) A.eval E.eval (by
      intro y x hx
      simpa only [eval_blank C inter_subset_left hx, eval_blank G inter_subset_right hx,
        z, one_mul, mul_assoc] using h x y)
  have eg := dataPair_bound (omitted E ∩ omitted G) hm (fun _ ↦ 1) B
    (fun y ↦ D y * E.eval z * F y * G.eval z) A.eval C.eval (by
      intro y x hx
      simpa only [eval_blank E inter_subset_left hx, eval_blank G inter_subset_right hx,
        z, one_mul, mul_assoc] using h x y)
  have := count_omitted (omitted A) (omitted C) (omitted E) (omitted G)
  have ha := length_add_omitted A
  have hc := length_add_omitted C
  have he := length_add_omitted E
  have hg := length_add_omitted G
  omega

end Cslib.Catalytic
