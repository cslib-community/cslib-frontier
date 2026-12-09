/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.GroupTheory.FrobeniusSolutionsSchurTransferAndWielandtNilpotency
import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.FinCases

assert_not_exists Real
assert_not_exists Complex

/-!
# Tests for Frobenius Divisibility, Schur Transfer, Wielandt Nilpotency, and Burnside Basis

Concrete binder-free kernel-checked witnesses (including the `A_4` Frobenius sharpness
counterexample and a non-abelian infinite Schur witness `Multiplicative ℤ × Equiv.Perm (Fin 3)`)
and exhaustive axiom audits across all 20 public declarations in
`Cslib.GroupTheory.FrobeniusSchurWielandt`, strictly zero-`Real` and zero-`Complex`.
-/

namespace Cslib.GroupTheory.FrobeniusSchurWielandt.Tests

open scoped BigOperators commutatorElement

/-! ### Part 1: Frobenius's divisibility theorem, `A_4` counterexample, and cyclic uniqueness -/

example :
    3 ∣ (Finset.univ.filter fun g : Equiv.Perm (Fin 3) => g ^ 3 = 1).card ∧
      2 ∣ (Finset.univ.filter fun g : Equiv.Perm (Fin 3) => g ^ 2 = 1).card ∧
      ¬ IsCyclic (Equiv.Perm (Fin 3)) := by
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  refine ⟨frobenius_dvd_card_pow_eq_one (Equiv.Perm (Fin 3)) (by rw [hcard]; decide),
    frobenius_dvd_card_pow_eq_one (Equiv.Perm (Fin 3)) (by rw [hcard]; decide), ?_⟩
  intro hcyc
  have hle := (isCyclic_iff_forall_dvd_card_pow_eq_one_le (Equiv.Perm (Fin 3))).mp hcyc
    2 (by rw [hcard]; decide)
  have hsub : ({1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} :
      Finset (Equiv.Perm (Fin 3))) ⊆
      Finset.univ.filter fun g : Equiv.Perm (Fin 3) => g ^ 2 = 1 := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hg with rfl | rfl | rfl | rfl
    · exact one_pow 2
    · rw [sq]; exact Equiv.swap_mul_self _ _
    · rw [sq]; exact Equiv.swap_mul_self _ _
    · rw [sq]; exact Equiv.swap_mul_self _ _
  have h4 : ({1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} :
      Finset (Equiv.Perm (Fin 3))).card = 4 := by
    have h1 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by
      intro h; have := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h; revert this; decide
    have h2 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 2 := by
      intro h; have := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h; revert this; decide
    have h3 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 := by
      intro h; have := congrArg (fun p : Equiv.Perm (Fin 3) => p 1) h; revert this; decide
    have h4 : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 0 2 := by
      intro h; have := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h; revert this; decide
    have h5 : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 1 2 := by
      intro h; have := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h; revert this; decide
    have h6 : Equiv.swap (0 : Fin 3) 2 ≠ Equiv.swap 1 2 := by
      intro h; have := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h; revert this; decide
    simp [Finset.card_insert_of_notMem, h1, h2, h3, h4, h5, h6]
  have hge := Finset.card_le_card hsub
  omega

/-- Sharpness of `n ∣ Fintype.card G` in Frobenius's theorem: in `A_4` (order `12`), `8` does not
divide `12` and `#{g ∈ A_4 : g ^ 8 = 1} = 4`, which is not divisible by `8`. -/
example :
    Fintype.card (alternatingGroup (Fin 4)) = 12 ∧
      ¬ (8 ∣ Fintype.card (alternatingGroup (Fin 4))) ∧
      (Finset.univ.filter fun g : alternatingGroup (Fin 4) => g ^ 8 = 1).card = 4 ∧
      ¬ (8 ∣ (Finset.univ.filter fun g : alternatingGroup (Fin 4) => g ^ 8 = 1).card) := by
  have hcard12 : Fintype.card (alternatingGroup (Fin 4)) = 12 := by
    rw [card_alternatingGroup, Fintype.card_fin]
    decide
  have hcard4 : (Finset.univ.filter fun g : alternatingGroup (Fin 4) => g ^ 8 = 1).card = 4 := by
    let mkE (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d) : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap a b * Equiv.swap c d, by
        change Equiv.Perm.sign (Equiv.swap a b * Equiv.swap c d) = 1
        simp [Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]⟩
    let vList : List (alternatingGroup (Fin 4)) :=
      [1,
       mkE 0 1 2 3 (by decide) (by decide),
       mkE 0 2 1 3 (by decide) (by decide),
       mkE 0 3 1 2 (by decide) (by decide)]
    let cList : List (alternatingGroup (Fin 4)) :=
      [mkE 0 1 1 2 (by decide) (by decide), mkE 0 2 2 1 (by decide) (by decide),
       mkE 0 1 1 3 (by decide) (by decide), mkE 0 3 3 1 (by decide) (by decide),
       mkE 0 2 2 3 (by decide) (by decide), mkE 0 3 3 2 (by decide) (by decide),
       mkE 1 2 2 3 (by decide) (by decide), mkE 1 3 3 2 (by decide) (by decide)]
    let toTup (g : alternatingGroup (Fin 4)) : List (Fin 4) :=
      [g.val 0, g.val 1, g.val 2, g.val 3]
    have hTup_inj : Function.Injective toTup := by
      intro g₁ g₂ h
      simp only [toTup, List.cons.injEq, and_true] at h
      obtain ⟨h0, h1, h2, h3⟩ := h
      apply Subtype.ext
      apply Equiv.ext
      intro x
      fin_cases x
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    have hall_nodup : (vList ++ cList).Nodup :=
      List.Nodup.of_map toTup (by decide)
    have hall_univ : (vList ++ cList).toFinset = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [List.toFinset_card_of_nodup hall_nodup, hcard12]
      rfl
    have hv_pow : ∀ g ∈ vList, g ^ 8 = 1 := by
      intro g hg
      apply hTup_inj
      simp only [vList, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> decide
    have hc_pow : ∀ g ∈ cList, g ^ 8 ≠ 1 := by
      intro g hg h1
      have h := congrArg toTup h1
      simp only [cList, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd h (by decide)
    have hfilt : (Finset.univ.filter fun g : alternatingGroup (Fin 4) => g ^ 8 = 1) =
        vList.toFinset := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
      constructor
      · intro hg8
        have hmem : g ∈ (vList ++ cList).toFinset := by rw [hall_univ]; exact Finset.mem_univ g
        rw [List.mem_toFinset, List.mem_append] at hmem
        exact hmem.resolve_right fun hc => hc_pow g hc hg8
      · exact hv_pow g
    rw [hfilt, List.toFinset_card_of_nodup (List.nodup_append.mp hall_nodup).left]
    rfl
  rw [hcard12, hcard4]
  decide

example :
    (Finset.univ.filter fun g : Multiplicative (ZMod 6) => g ^ 2 = 1).card = 2 ∧
      (Finset.univ.filter fun g : Multiplicative (ZMod 6) => g ^ 3 = 1).card = 3 := by
  have hcyc : IsCyclic (Multiplicative (ZMod 6)) := by
    refine ⟨Multiplicative.ofAdd (1 : ZMod 6), fun x => ⟨(Multiplicative.toAdd x).val, ?_⟩⟩
    change (Multiplicative.ofAdd (1 : ZMod 6)) ^ ((Multiplicative.toAdd x).val : ℤ) = x
    rw [zpow_natCast]
    change Multiplicative.ofAdd ((Multiplicative.toAdd x).val • (1 : ZMod 6)) = x
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rfl
  have hcard : Fintype.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card 6]
  exact ⟨IsCyclic.card_pow_eq_one_eq_of_dvd hcyc (by rw [hcard]; decide),
    IsCyclic.card_pow_eq_one_eq_of_dvd hcyc (by rw [hcard]; decide)⟩

/-! ### Part 2: Schur commutator exponent and bound on `Unit`, `S_3`, `ℤ`, and `ℤ × S_3` -/

example :
    Nat.card (⁅(⊤ : Subgroup Unit), (⊤ : Subgroup Unit)⁆ : Subgroup Unit) = 1 ∧
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ * (Equiv.swap 1 2)⁻¹) ^
          (Subgroup.center (Equiv.Perm (Fin 3))).index = 1 ∧
      Nat.card (⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))), (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆ :
        Subgroup (Equiv.Perm (Fin 3))) ≤
          (Subgroup.center (Equiv.Perm (Fin 3))).index ^
            ((Subgroup.center (Equiv.Perm (Fin 3))).index *
              ((Subgroup.center (Equiv.Perm (Fin 3))).index - 1)) := by
  have hunit := schur_finite_and_card_commutator_le Unit
  have hidx1 : (Subgroup.center Unit).index = 1 := by
    have : Subgroup.center Unit = ⊤ := by ext x; simp [Subgroup.mem_center_iff]
    rw [this, Subgroup.index_top]
  have hu1 : Nat.card (⁅(⊤ : Subgroup Unit), (⊤ : Subgroup Unit)⁆ : Subgroup Unit) = 1 := by
    have h1 : 1 ≤ Nat.card (⁅(⊤ : Subgroup Unit), (⊤ : Subgroup Unit)⁆ : Subgroup Unit) :=
      Nat.card_pos
    have h2 := hunit.right
    rw [hidx1] at h2
    simp only [Nat.sub_self, mul_zero, pow_zero] at h2
    omega
  have hmem :
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ * (Equiv.swap 1 2)⁻¹ ∈
        (⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))), ⊤⁆ : Subgroup (Equiv.Perm (Fin 3))) :=
    Subgroup.commutator_mem_commutator trivial trivial
  exact ⟨hu1, schur_commutator_pow_eq_one (Equiv.Perm (Fin 3)) _ hmem,
    (schur_finite_and_card_commutator_le (Equiv.Perm (Fin 3))).right⟩

example :
    Infinite (Multiplicative ℤ) ∧
      ∃ (_ : Finite (Multiplicative ℤ ⧸ Subgroup.center (Multiplicative ℤ))),
        Finite (⁅(⊤ : Subgroup (Multiplicative ℤ)), (⊤ : Subgroup (Multiplicative ℤ))⁆ :
          Subgroup (Multiplicative ℤ)) ∧
        Nat.card (⁅(⊤ : Subgroup (Multiplicative ℤ)), (⊤ : Subgroup (Multiplicative ℤ))⁆ :
          Subgroup (Multiplicative ℤ)) ≤ 1 := by
  have htop : Subgroup.center (Multiplicative ℤ) = ⊤ := by
    ext x; simp [Subgroup.mem_center_iff, mul_comm]
  have hfin : Finite (Multiplicative ℤ ⧸ Subgroup.center (Multiplicative ℤ)) :=
    Finite.of_surjective
      (fun _ : Unit => (QuotientGroup.mk (1 : Multiplicative ℤ) :
        Multiplicative ℤ ⧸ Subgroup.center (Multiplicative ℤ))) fun q => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨(), QuotientGroup.eq.mpr (by rw [htop]; trivial)⟩
  have hidx : (Subgroup.center (Multiplicative ℤ)).index = 1 := by
    rw [htop, Subgroup.index_top]
  have hschur := schur_finite_and_card_commutator_le (Multiplicative ℤ)
  have hle : Nat.card (⁅(⊤ : Subgroup (Multiplicative ℤ)), (⊤ : Subgroup (Multiplicative ℤ))⁆ :
      Subgroup (Multiplicative ℤ)) ≤ 1 := by
    have h2 := hschur.right
    rw [hidx] at h2
    simpa only [Nat.sub_self, mul_zero, pow_zero] using h2
  exact ⟨inferInstance, hfin, hschur.left, hle⟩

/-- Non-abelian infinite witness `G = Multiplicative ℤ × Equiv.Perm (Fin 3)` for Schur's theorem:
`G` is infinite, `G ⧸ Z(G)` is finite of index `6`, and `⁅⊤, ⊤⁆` is finite, nontrivial (`≥ 2`),
bounded by `6 ^ 30`, and of exponent dividing `6`. -/
example :
    let G := Multiplicative ℤ × Equiv.Perm (Fin 3)
    Infinite G ∧
      ∃ (_ : Finite (G ⧸ Subgroup.center G)),
        let m := (Subgroup.center G).index
        m = 6 ∧
          Finite (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) ∧
          2 ≤ Nat.card (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) ∧
          Nat.card (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) ≤ m ^ (m * (m - 1)) ∧
          (∀ d : G, d ∈ (⁅(⊤ : Subgroup G), ⊤⁆ : Subgroup G) → d ^ m = 1) := by
  intro G
  have hinf : Infinite G := inferInstance
  have hcen_iff : ∀ p : G, p ∈ Subgroup.center G ↔ p.snd = 1 := by
    intro ⟨z, σ⟩
    rw [Subgroup.mem_center_iff]
    constructor
    · intro h
      have hcomm : ∀ τ : Equiv.Perm (Fin 3), τ * σ = σ * τ := fun τ =>
        congrArg Prod.snd (h (1, τ))
      have hdec : ∀ ρ : Equiv.Perm (Fin 3),
          ((Equiv.swap (0 : Fin 3) 1 * ρ : Equiv.Perm (Fin 3)) 0) =
            ((ρ * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) 0) →
          ((Equiv.swap (1 : Fin 3) 2 * ρ : Equiv.Perm (Fin 3)) 1) =
            ((ρ * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 1) →
          ((Equiv.swap (0 : Fin 3) 2 * ρ : Equiv.Perm (Fin 3)) 0) =
            ((ρ * Equiv.swap (0 : Fin 3) 2 : Equiv.Perm (Fin 3)) 0) → ρ = 1 := by decide
      exact hdec σ
        (congrArg (fun p : Equiv.Perm (Fin 3) => p 0) (hcomm (Equiv.swap 0 1)))
        (congrArg (fun p : Equiv.Perm (Fin 3) => p 1) (hcomm (Equiv.swap 1 2)))
        (congrArg (fun p : Equiv.Perm (Fin 3) => p 0) (hcomm (Equiv.swap 0 2)))
    · intro hσ ⟨w, τ⟩
      dsimp only at hσ
      exact Prod.ext (mul_comm w z) (show τ * σ = σ * τ by rw [hσ, mul_one, one_mul])
  have hsurj : Function.Surjective
      (fun σ : Equiv.Perm (Fin 3) => (QuotientGroup.mk ((1 : Multiplicative ℤ), σ) :
        G ⧸ Subgroup.center G)) := by
    intro q
    obtain ⟨⟨z, σ⟩, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨σ, QuotientGroup.eq.mpr ?_⟩
    rw [hcen_iff]
    exact inv_mul_cancel σ
  have hinj : Function.Injective
      (fun σ : Equiv.Perm (Fin 3) => (QuotientGroup.mk ((1 : Multiplicative ℤ), σ) :
        G ⧸ Subgroup.center G)) := by
    intro σ₁ σ₂ heq
    have hmem := (hcen_iff _).mp (QuotientGroup.eq.mp heq)
    exact inv_mul_eq_one.mp hmem
  have hfin_q : Finite (G ⧸ Subgroup.center G) := Finite.of_surjective _ hsurj
  have hm6 : (Subgroup.center G).index = 6 := by
    rw [Subgroup.index_eq_card, ← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩),
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hschur := schur_finite_and_card_commutator_le G
  have hfin_c : Finite (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) := hschur.left
  have hge2 : 2 ≤ Nat.card (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) := by
    let c : G := ⁅((1 : Multiplicative ℤ), Equiv.swap (0 : Fin 3) 1),
      ((1 : Multiplicative ℤ), Equiv.swap (1 : Fin 3) 2)⁆
    have hc_mem : c ∈ (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) :=
      Subgroup.commutator_mem_commutator trivial trivial
    have hc_ne1 : (⟨c, hc_mem⟩ : (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G)) ≠ 1 := by
      intro h
      have h2 := congrArg (fun x : (⁅(⊤ : Subgroup G), ⊤⁆ : Subgroup G) => x.val.snd 0) h
      have hne :
          ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ *
            (Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3)) 0) ≠ (1 : Equiv.Perm (Fin 3)) 0 := by decide
      exact hne h2
    have : Fintype (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have h1 : 1 < Fintype.card (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) :=
      Fintype.one_lt_card_iff.mpr ⟨⟨c, hc_mem⟩, 1, hc_ne1⟩
    omega
  exact ⟨hinf, hfin_q, hm6, hfin_c, hge2, hschur.right, schur_commutator_pow_eq_one G⟩

/-! ### Part 3: Frattini non-generators and Wielandt's criterion (via Mathlib `frattini`) -/

example :
    (Subgroup.closure
        (({Multiplicative.ofAdd (1 : ZMod 4)} : Set (Multiplicative (ZMod 4))) ∪
          (frattini (Multiplicative (ZMod 4)) : Set (Multiplicative (ZMod 4)))) = ⊤ ↔
      Subgroup.closure ({Multiplicative.ofAdd (1 : ZMod 4)} : Set (Multiplicative (ZMod 4))) =
        ⊤) ∧
      (⁅(⊤ : Subgroup (Multiplicative (ZMod 4))),
        (⊤ : Subgroup (Multiplicative (ZMod 4)))⁆ : Subgroup (Multiplicative (ZMod 4))) ≤
        frattini (Multiplicative (ZMod 4)) ∧
      ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
  have hnongen := frattini_closure_union_eq_top_iff
    ({Multiplicative.ofAdd (1 : ZMod 4)} : Set (Multiplicative (ZMod 4)))
  have hw4 := wielandt_isNilpotent_iff_commutator_le_frattini (Multiplicative (ZMod 4))
  have hnil4 : Group.IsNilpotent (Multiplicative (ZMod 4)) := inferInstance
  have hw3 := wielandt_isNilpotent_iff_commutator_le_frattini (Equiv.Perm (Fin 3))
  refine ⟨hnongen, hw4.mp hnil4, fun hnil3 => ?_⟩
  let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  have hsq : (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1 := by
    rw [sq]; exact Equiv.swap_mul_self _ _
  have hH_idx : H.index = 3 := by
    have hH_card : Nat.card H = 2 := by
      rw [Nat.card_zpowers]
      refine orderOf_eq_prime hsq ?_
      intro h; have := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h; revert this; decide
    have hmul := Subgroup.card_mul_index H
    rw [hH_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hmul
    have h6 : Nat.factorial 3 = 6 := by decide
    rw [h6] at hmul
    omega
  have hH_co : IsCoatom H := Subgroup.isCoatom_of_index_prime (by rw [hH_idx]; decide)
  have hcomm_le : (⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))), ⊤⁆ : Subgroup (Equiv.Perm (Fin 3))) ≤ H :=
    (hw3.mp hnil3).trans (frattini_le_coatom hH_co)
  have hconj : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ ∈ H := by
    have h1 : ⁅Equiv.swap (1 : Fin 3) 2, Equiv.swap 0 1⁆ ∈ H :=
      hcomm_le (Subgroup.commutator_mem_commutator trivial trivial)
    have heq : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ =
        ⁅Equiv.swap (1 : Fin 3) 2, Equiv.swap 0 1⁆ * Equiv.swap 0 1 := by
      ext x; fin_cases x <;> decide
    rw [heq]
    exact H.mul_mem h1 (Subgroup.mem_zpowers _)
  have hconj_eq : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ =
      Equiv.swap 0 2 := by
    ext x; fin_cases x <;> decide
  rw [hconj_eq] at hconj
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj
  have hmod : (Equiv.swap (0 : Fin 3) 1) ^ k = (Equiv.swap (0 : Fin 3) 1) ^ (k % 2) := by
    have hdiv := Int.emod_add_mul_ediv k 2
    conv_lhs => rw [← hdiv]
    rw [zpow_add, zpow_mul, show ((Equiv.swap (0 : Fin 3) 1) ^ (2 : ℤ)) = 1 from by
      rw [zpow_two, ← sq, hsq], one_zpow, mul_one]
  rw [hmod] at hk
  have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0, zpow_zero] at hk
    have := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) hk; revert this; decide
  · rw [h1, zpow_one] at hk
    have := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) hk; revert this; decide

/-! ### Part 4: Burnside basis and Hall–Burnside automorphism bound on `PUnit` and `V_4` -/

example :
    burnsideRank 2 PUnit.{1} = 0 ∧
      IsCyclic PUnit.{1} ∧
      Nat.card (MulAut PUnit.{1}) ∣ 1 ∧
      (1 : MulAut PUnit.{1}) ∈ (frattiniQuotAutHom PUnit.{1}).ker ∧
      frattiniQuotAutHom PUnit.{1} 1 (QuotientGroup.mk PUnit.unit) =
        QuotientGroup.mk PUnit.unit := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have hcard : Fintype.card PUnit.{1} = 2 ^ 0 := by simp
  have hd0 : burnsideRank 2 PUnit.{1} = 0 :=
    Nat.eq_zero_of_le_zero (burnsideRank_le PUnit.{1} hp hcard)
  have hker : (1 : MulAut PUnit.{1}) ∈ (frattiniQuotAutHom PUnit.{1}).ker :=
    (frattiniQuotAutHom_mem_ker_iff (1 : MulAut PUnit.{1})).mpr (fun _ => rfl)
  have happly : frattiniQuotAutHom PUnit.{1} 1 (QuotientGroup.mk PUnit.unit) =
      QuotientGroup.mk PUnit.unit := frattiniQuotAutHom_apply 1 PUnit.unit
  have hh := hall_burnside_card_mulAut_dvd PUnit.{1} hp hcard
  refine ⟨hd0, (isCyclic_iff_burnsideRank_le_one PUnit.{1} hp hcard).mpr (by omega), ?_,
    hker, happly⟩
  have hdvd := hh.right.right
  rw [hd0] at hdvd
  simpa only [zero_mul, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one] using hdvd

example :
    let V4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
    burnsideRank 2 V4 = 2 ∧
      Nat.card (V4 ⧸ frattini V4) = 2 ^ 2 ∧
      (∀ q₁ q₂ : V4 ⧸ frattini V4, q₁ * q₂ = q₂ * q₁) ∧
      (∀ q : V4 ⧸ frattini V4, q ^ 2 = 1) ∧
      (∃ S : Finset V4, Subgroup.closure (S : Set V4) = ⊤ ∧ S.card = 2) ∧
      (∀ S : Finset V4, Subgroup.closure (S : Set V4) = ⊤ →
        (∀ x ∈ S, Subgroup.closure ((S.erase x : Finset V4) : Set V4) ≠ ⊤) → S.card = 2) ∧
      ¬ IsCyclic V4 ∧
      Nat.card (MulAut V4) ∣ 6 := by
  intro V4
  have hp : Nat.Prime 2 := Nat.prime_two
  have hcard : Fintype.card V4 = 2 ^ 2 := by
    dsimp only [V4]
    rw [Fintype.card_prod, Fintype.card_congr Multiplicative.toAdd, ZMod.card 2]
    rfl
  have h2z : ∀ z : ZMod 2, 2 • z = 0 := by decide
  have hphi_bot : frattini V4 = ⊥ := by
    rw [frattini_eq_closure_pow_sup_commutator V4 hp hcard]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro y (⟨x, rfl⟩ | hy)
      · change x ^ 2 = 1
        rcases x with ⟨a, b⟩
        ext
        · change Multiplicative.ofAdd (2 • Multiplicative.toAdd a) = Multiplicative.ofAdd 0
          rw [h2z]
        · change Multiplicative.ofAdd (2 • Multiplicative.toAdd b) = Multiplicative.ofAdd 0
          rw [h2z]
      · have hcomm_bot : (⁅(⊤ : Subgroup V4), (⊤ : Subgroup V4)⁆ : Subgroup V4) = ⊥ := by
          rw [eq_bot_iff, Subgroup.commutator_le]
          intro a _ b _
          rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
          exact mul_comm a b
        rw [hcomm_bot] at hy; exact hy
    · exact bot_le
  have hcard_q : Nat.card (V4 ⧸ frattini V4) = 4 := by
    rw [hphi_bot, Nat.card_congr (QuotientGroup.quotientBot.toEquiv), Nat.card_eq_fintype_card,
      hcard]
    rfl
  have hd2 : burnsideRank 2 V4 = 2 := by
    dsimp only [burnsideRank]
    rw [hcard_q, show (4 : ℕ) = 2 ^ 2 by rfl, Nat.log_pow (by decide : 1 < 2)]
  have hnc : ¬ IsCyclic V4 := by
    rw [isCyclic_iff_burnsideRank_le_one V4 hp hcard, hd2]; decide
  have hdvd := (hall_burnside_card_mulAut_dvd V4 hp hcard).right.right
  rw [hd2] at hdvd
  have hval : 2 ^ (2 * (2 - 2)) * ∏ j ∈ Finset.range 2, (2 ^ 2 - 2 ^ j) = 6 := by decide
  rw [hval] at hdvd
  have hcard_q2 : Nat.card (V4 ⧸ frattini V4) = 2 ^ 2 := by
    have h := card_frattiniQuot_eq_pow_burnsideRank V4 hp hcard
    rwa [hd2] at h
  have hex2 : ∃ S : Finset V4, Subgroup.closure (S : Set V4) = ⊤ ∧ S.card = 2 := by
    have h := exists_finset_closure_eq_top_card_eq_burnsideRank V4 hp hcard
    rwa [hd2] at h
  have hmin2 : ∀ S : Finset V4, Subgroup.closure (S : Set V4) = ⊤ →
      (∀ s ∈ S, Subgroup.closure ((S.erase s : Finset V4) : Set V4) ≠ ⊤) → S.card = 2 := by
    intro S hgen hmin
    have h := card_eq_burnsideRank_of_minimal_generating V4 hp hcard hgen hmin
    rwa [hd2] at h
  exact ⟨hd2, hcard_q2, frattiniQuot_mul_comm V4 hp hcard, frattiniQuot_pow_eq_one V4 hp hcard,
    hex2, hmin2, hnc, hdvd⟩

/-! ### Exhaustive Axiom Audit (all 20 public declarations, std-3 only) -/

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.frobenius_dvd_card_pow_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frobenius_dvd_card_pow_eq_one

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.IsCyclic.card_pow_eq_one_eq_of_dvd' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsCyclic.card_pow_eq_one_eq_of_dvd

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.isCyclic_iff_forall_dvd_card_pow_eq_one_le' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCyclic_iff_forall_dvd_card_pow_eq_one_le

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.schur_commutator_pow_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schur_commutator_pow_eq_one

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.schur_finite_and_card_commutator_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schur_finite_and_card_commutator_le

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.frattini_closure_union_eq_top_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frattini_closure_union_eq_top_iff

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.wielandt_isNilpotent_iff_commutator_le_frattini'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wielandt_isNilpotent_iff_commutator_le_frattini

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.burnsideRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms burnsideRank

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.frattiniQuotAutHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frattiniQuotAutHom

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.frattiniQuotAutHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frattiniQuotAutHom_apply

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.frattiniQuotAutHom_mem_ker_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frattiniQuotAutHom_mem_ker_iff

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.frattini_eq_closure_pow_sup_commutator' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frattini_eq_closure_pow_sup_commutator

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.burnsideRank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms burnsideRank_le

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.card_frattiniQuot_eq_pow_burnsideRank' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_frattiniQuot_eq_pow_burnsideRank

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.frattiniQuot_mul_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frattiniQuot_mul_comm

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.frattiniQuot_pow_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frattiniQuot_pow_eq_one

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.exists_finset_closure_eq_top_card_eq_burnsideRank'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_finset_closure_eq_top_card_eq_burnsideRank

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.card_eq_burnsideRank_of_minimal_generating' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_eq_burnsideRank_of_minimal_generating

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.isCyclic_iff_burnsideRank_le_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCyclic_iff_burnsideRank_le_one

/--
info: 'Cslib.GroupTheory.FrobeniusSchurWielandt.hall_burnside_card_mulAut_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hall_burnside_card_mulAut_dvd

end Cslib.GroupTheory.FrobeniusSchurWielandt.Tests
