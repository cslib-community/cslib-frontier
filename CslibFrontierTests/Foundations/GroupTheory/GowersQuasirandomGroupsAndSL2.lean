/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.GroupTheory.GowersQuasirandomGroupsAndSL2
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for `CslibFrontier.Foundations.GroupTheory.GowersQuasirandomGroupsAndSL2`

Client-test driver exercising every public headline definition and theorem of
`CslibFrontier.Foundations.GroupTheory.GowersQuasirandomGroupsAndSL2` on concrete closed finite
groups (`Multiplicative (ZMod p)`, `SL₂(ZMod p)`, and `alternatingGroup (Fin n)`), verifying
strictly zero `Real` / `Complex` imports.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.GroupTheory.GowersQuasirandomGroupsAndSL2

open Cslib.GroupTheory Finset
open scoped BigOperators Pointwise

/-! ### Part 1: Algebraic Quasirandomness Foundations -/

/-- Direct witness on `groupAugSpace`: `dim_ℚ (groupAugSpace ℚ (Fin 3)) = 2`. -/
example : Module.finrank ℚ (groupAugSpace ℚ (Fin 3)) = 2 := by
  let e0 : groupAugSpace ℚ (Fin 3) :=
    ⟨fun i => match i with | 0 => 1 | 1 => -1 | 2 => 0, by
      change ∑ i : Fin 3, (match i with | 0 => (1 : ℚ) | 1 => -1 | 2 => 0) = 0
      simp only [Fin.sum_univ_three]
      norm_num⟩
  let e1 : groupAugSpace ℚ (Fin 3) :=
    ⟨fun i => match i with | 0 => 1 | 1 => 0 | 2 => -1, by
      change ∑ i : Fin 3, (match i with | 0 => (1 : ℚ) | 1 => 0 | 2 => -1) = 0
      simp only [Fin.sum_univ_three]
      norm_num⟩
  let v : Fin 2 → groupAugSpace ℚ (Fin 3) := fun j => match j with | 0 => e0 | 1 => e1
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrFun (congrArg Subtype.val hc) 1
    have h2 := congrFun (congrArg Subtype.val hc) 2
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, v, e0, e1] at h1 h2
    fin_cases i
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith
  have hge : 2 ≤ Module.finrank ℚ (groupAugSpace ℚ (Fin 3)) := by
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
  have hne : groupAugSpace ℚ (Fin 3) ≠ ⊤ := by
    intro htop
    have hmem : (fun _ : Fin 3 => (1 : ℚ)) ∈ groupAugSpace ℚ (Fin 3) := by
      rw [htop]; trivial
    have hsum : ∑ _ : Fin 3, (1 : ℚ) = 0 := hmem
    norm_num at hsum
  have hlt : Module.finrank ℚ (groupAugSpace ℚ (Fin 3)) < Module.finrank ℚ (Fin 3 → ℚ) :=
    Submodule.finrank_lt hne
  rw [Module.finrank_fin_fun] at hlt
  omega

/-- `isQuasirandomGroup_one` on concrete abelian and non-abelian finite groups. -/
example :
    IsQuasirandomGroup 1 (Multiplicative (ZMod 5)) ∧
    IsQuasirandomGroup 1 (alternatingGroup (Fin 5)) :=
  ⟨isQuasirandomGroup_one _, isQuasirandomGroup_one _⟩

/-- `IsQuasirandomGroup.mono` and `isQuasirandomGroup_iff_forall_nontrivial_rep` on `A₅`. -/
example :
    IsQuasirandomGroup 2 (alternatingGroup (Fin 5)) ∧
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
      (V : Type) [AddCommGroup V] [Module K V] [Module.Finite K V]
      (ρ : alternatingGroup (Fin 5) →* (V →ₗ[K] V)),
      (∃ g, ρ g ≠ LinearMap.id) → 3 ≤ Module.finrank K V := by
  have hA5 : IsQuasirandomGroup 3 (alternatingGroup (Fin 5)) :=
    isQuasirandomGroup_alternatingGroup (n := 5) (by omega)
  exact ⟨hA5.mono (by omega), isQuasirandomGroup_iff_forall_nontrivial_rep.mp hA5⟩

/-- `IsQuasirandomGroup.of_surjective`: `SL₂(𝔽₅) ↠ PSL₂(𝔽₅)` inherits `2`-quasirandomness. -/
example :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    let _ : Fintype
        (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) ⧸
          Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))) :=
      @QuotientGroup.fintype _ _ _ _ (fun _ _ => Classical.propDecidable _)
    IsQuasirandomGroup 2
      (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) ⧸
        Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let _ : Fintype
      (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) ⧸
        Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))) :=
    @QuotientGroup.fintype _ _ _ _ (fun _ _ => Classical.propDecidable _)
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hsl5 : IsQuasirandomGroup 2 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) := by
    simpa only [ZMod.card] using isQuasirandomGroup_sl2_odd (ZMod 5) hchar
  exact hsl5.of_surjective (QuotientGroup.mk'_surjective _)

/-- `not_isQuasirandomGroup_two_of_commGroup` on `ZMod 2` and `ZMod 5`. -/
example :
    ¬ IsQuasirandomGroup 2 (Multiplicative (ZMod 2)) ∧
    ¬ IsQuasirandomGroup 2 (Multiplicative (ZMod 5)) := by
  have : Nontrivial (Multiplicative (ZMod 2)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  have : Nontrivial (Multiplicative (ZMod 5)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  exact ⟨not_isQuasirandomGroup_two_of_commGroup _,
    not_isQuasirandomGroup_two_of_commGroup _⟩

/-- `commutator_eq_top_of_isQuasirandomGroup_two` proves `A₅` and `SL₂(𝔽₅)` are perfect. -/
example :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    commutator (alternatingGroup (Fin 5)) = ⊤ ∧
    commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = ⊤ := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hA5 : IsQuasirandomGroup 2 (alternatingGroup (Fin 5)) :=
    (isQuasirandomGroup_alternatingGroup (n := 5) (by omega)).mono (by omega)
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hsl5 : IsQuasirandomGroup 2 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) := by
    simpa only [ZMod.card] using isQuasirandomGroup_sl2_odd (ZMod 5) hchar
  exact ⟨commutator_eq_top_of_isQuasirandomGroup_two hA5,
    commutator_eq_top_of_isQuasirandomGroup_two hsl5⟩

/-! ### Part 2: Pure-`ℚ`/`ℤ` Gowers Mixing, Nikolov–Pyber, and Cayley Bicliques -/

/-- `gowers_conv_l2_sq_le` on `A₅` with a concrete mean-zero function `f` and impulse `v`. -/
example :
    let G := alternatingGroup (Fin 5)
    let f : G → ℚ := fun g => if g = 1 then 59 else -1
    let v : G → ℚ := fun g => if g = 1 then 1 else 0
    (3 : ℚ) * ∑ x : G, (∑ y : G, f (x * y⁻¹) * v y) ^ 2 ≤
      (Fintype.card G : ℚ) * (∑ g : G, f g ^ 2) * (∑ y : G, v y ^ 2) := by
  have hA5 : IsQuasirandomGroup 3 (alternatingGroup (Fin 5)) :=
    isQuasirandomGroup_alternatingGroup (n := 5) (by omega)
  have hcard : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
    rw [card_alternatingGroup, Fintype.card_fin]
    decide
  have hf : ∑ g : alternatingGroup (Fin 5), (if g = 1 then (59 : ℚ) else -1) = 0 := by
    have hsplit : (∑ g : alternatingGroup (Fin 5), (if g = 1 then (59 : ℚ) else -1)) =
        (∑ g : alternatingGroup (Fin 5), (if g = 1 then (60 : ℚ) else 0)) +
          ∑ _g : alternatingGroup (Fin 5), (-1 : ℚ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : g = 1
      · simp only [hg, ↓reduceIte]; norm_num
      · simp only [hg, ↓reduceIte]; norm_num
    simp only [hsplit, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, hcard, nsmul_eq_mul]
    norm_num
  exact gowers_conv_l2_sq_le hA5 hf (fun g => if g = 1 then 1 else 0)

/-- `gowers_bilinear_mixing_sq_le` on `A₅`: constant test (verifying the `|G|^2 * μf * μg * μh`
cancellation) and non-constant indicator test. -/
example :
    let G := alternatingGroup (Fin 5)
    let ones : G → ℚ := fun _ => 1
    let ind1 : G → ℚ := fun x => if x = 1 then 1 else 0
    let μ1 : ℚ := (∑ x : G, ones x) / (Fintype.card G : ℚ)
    let μ0 : ℚ := (∑ x : G, ind1 x) / (Fintype.card G : ℚ)
    (3 : ℚ) * ((∑ x : G, ∑ y : G, ones x * ones y * ones (x * y)) -
        (Fintype.card G : ℚ) ^ 2 * μ1 * μ1 * μ1) ^ 2 ≤
      (Fintype.card G : ℚ) * (∑ x : G, (ones x - μ1) ^ 2) *
        (∑ y : G, (ones y - μ1) ^ 2) * (∑ z : G, (ones z - μ1) ^ 2) ∧
    (3 : ℚ) * ((∑ x : G, ∑ y : G, ind1 x * ind1 y * ind1 (x * y)) -
        (Fintype.card G : ℚ) ^ 2 * μ0 * μ0 * μ0) ^ 2 ≤
      (Fintype.card G : ℚ) * (∑ x : G, (ind1 x - μ0) ^ 2) *
        (∑ y : G, (ind1 y - μ0) ^ 2) * (∑ z : G, (ind1 z - μ0) ^ 2) := by
  have hA5 : IsQuasirandomGroup 3 (alternatingGroup (Fin 5)) :=
    isQuasirandomGroup_alternatingGroup (n := 5) (by omega)
  refine ⟨?_, ?_⟩
  · exact gowers_bilinear_mixing_sq_le hA5
      (fun _ : alternatingGroup (Fin 5) => (1 : ℚ))
      (fun _ : alternatingGroup (Fin 5) => (1 : ℚ))
      (fun _ : alternatingGroup (Fin 5) => (1 : ℚ))
  · exact gowers_bilinear_mixing_sq_le hA5
      (fun x : alternatingGroup (Fin 5) => if x = 1 then (1 : ℚ) else 0)
      (fun x : alternatingGroup (Fin 5) => if x = 1 then (1 : ℚ) else 0)
      (fun x : alternatingGroup (Fin 5) => if x = 1 then (1 : ℚ) else 0)

/-- `gowers_triple_mixing_sq_le` and `gowers_card_mul_le_of_disjoint` on `A₅`. -/
example :
    let G := alternatingGroup (Fin 5)
    let A : Finset G := {1}
    let C : Finset G := Finset.univ.erase 1
    (3 : ℤ) * (((Fintype.card G * #{ab ∈ A ×ˢ A | ab.fst * ab.snd ∈ A} : ℕ) : ℤ) -
        (#A * #A * #A : ℤ)) ^ 2 ≤
      ((#A * (Fintype.card G - #A) * #A * (Fintype.card G - #A) *
        #A * (Fintype.card G - #A) : ℕ) : ℤ) ∧
    3 * #A * #A * #C ≤
      (Fintype.card G - #A) * (Fintype.card G - #A) * (Fintype.card G - #C) := by
  have hA5 : IsQuasirandomGroup 3 (alternatingGroup (Fin 5)) :=
    isQuasirandomGroup_alternatingGroup (n := 5) (by omega)
  refine ⟨gowers_triple_mixing_sq_le hA5 {1} {1} {1},
    gowers_card_mul_le_of_disjoint hA5 (A := {1}) (B := {1}) (C := Finset.univ.erase 1) ?_⟩
  intro a ha b hb hmem
  rw [Finset.mem_singleton] at ha hb
  subst ha hb
  rw [mul_one] at hmem
  exact (Finset.mem_erase.mp hmem).left rfl

/-- `gowers_productFree_card_le` gives the sharp quantitative bound `#A ≤ 24` for every product-free
subset of `A₅`, plus a concrete nonempty product-free subset. -/
example :
    (∀ A : Finset (alternatingGroup (Fin 5)), (∀ a ∈ A, ∀ b ∈ A, a * b ∉ A) → #A ≤ 24) ∧
    ∃ A : Finset (alternatingGroup (Fin 5)), A.Nonempty ∧ (∀ a ∈ A, ∀ b ∈ A, a * b ∉ A) ∧
      3 * #A ^ 3 ≤ (Fintype.card (alternatingGroup (Fin 5)) - #A) ^ 3 := by
  have hA5 : IsQuasirandomGroup 3 (alternatingGroup (Fin 5)) :=
    isQuasirandomGroup_alternatingGroup (n := 5) (by omega)
  have hcard : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
    rw [card_alternatingGroup, Fintype.card_fin]
    decide
  refine ⟨fun A hpf => ?_, ?_⟩
  · have hle := gowers_productFree_card_le hA5 hpf
    rw [hcard] at hle
    by_contra hgt
    have hge : 25 ≤ #A := by omega
    have hsub : 60 - #A ≤ 35 := by omega
    have h1 : 3 * 25 ^ 3 ≤ 3 * #A ^ 3 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hge 3)
    have h2 : (60 - #A) ^ 3 ≤ 35 ^ 3 := Nat.pow_le_pow_left hsub 3
    omega
  · let g : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
          ⟨0, 1, by decide, rfl⟩ ⟨1, 2, by decide, rfl⟩⟩
    have hg_ne1 : g ≠ 1 := fun h => by
      have hv := congrArg Subtype.val h
      exact absurd hv (by decide)
    have hpf : ∀ a ∈ ({g} : Finset (alternatingGroup (Fin 5))),
        ∀ b ∈ ({g} : Finset (alternatingGroup (Fin 5))), a * b ∉ ({g} : Finset _) := by
      intro a ha b hb hmem
      rw [Finset.mem_singleton] at ha hb hmem
      subst ha hb
      exact hg_ne1 (mul_left_cancel (by simpa only [mul_one] using hmem))
    exact ⟨{g}, Finset.singleton_nonempty g, hpf, gowers_productFree_card_le hA5 hpf⟩

/-- `gowers_card_mul_ge`, `nikolov_pyber_mul_triple_eq_univ_centered`, and
`nikolov_pyber_mul_triple_eq_univ` on `A₅`, including a concrete size-`36` subset (`3 * 36³ < 60³`)
where the centered bound applies while the uncentered threshold does not. -/
example :
    let G := alternatingGroup (Fin 5)
    let U : Finset G := Finset.univ.erase 1
    let S : Finset G := Finset.univ.filter fun g => g.val 0 = 0 ∨ g.val 0 = 1 ∨ g.val 0 = 2
    3 * #U * #U * Fintype.card G ≤
      (3 * #U * #U + (Fintype.card G - #U) * (Fintype.card G - #U)) * #(U * U) ∧
    (∀ A B C : Finset G, 25 ≤ #A → 25 ≤ #B → 25 ≤ #C → A * B * C = Finset.univ) ∧
    (#S = 36 ∧ 3 * #S ^ 3 < Fintype.card G ^ 3 ∧ S * S * S = Finset.univ) ∧
    U * U * U = Finset.univ := by
  intro G U S
  have hA5 : IsQuasirandomGroup 3 G :=
    isQuasirandomGroup_alternatingGroup (n := 5) (by omega)
  have hcard : Fintype.card G = 60 := by
    rw [card_alternatingGroup, Fintype.card_fin]
    decide
  have hcentered : ∀ A B C : Finset G, 25 ≤ #A → 25 ≤ #B → 25 ≤ #C →
      A * B * C = Finset.univ := by
    intro A B C hA hB hC
    apply nikolov_pyber_mul_triple_eq_univ_centered hA5
    rw [hcard]
    have h1 : (60 - #A) * (60 - #B) * (60 - #C) ≤ 35 * 35 * 35 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h2 : 3 * 25 * 25 * 25 ≤ 3 * #A * #B * #C :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hA) hB) hC
    omega
  refine ⟨gowers_card_mul_ge hA5 U U, hcentered, ?_, ?_⟩
  · have hS : #S = 36 := by decide
    refine ⟨hS, ?_, hcentered S S S (by omega) (by omega) (by omega)⟩
    rw [hS, hcard]
    norm_num
  · apply nikolov_pyber_mul_triple_eq_univ hA5
    have hU : #U = 59 := by
      dsimp only [U]
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    rw [hcard, hU]
    norm_num

/-- `gowers_cayley_biclique_free` witnesses both edge existence and non-edge existence in `A₅`. -/
example :
    let G := alternatingGroup (Fin 5)
    let U : Finset G := Finset.univ.erase 1
    (∃ a ∈ U, ∃ c ∈ U, a⁻¹ * c ∈ U) ∧
    (∃ a ∈ U, ∃ c ∈ U, a⁻¹ * c ∉ ({1} : Finset G)) := by
  have hA5 : IsQuasirandomGroup 3 (alternatingGroup (Fin 5)) :=
    isQuasirandomGroup_alternatingGroup (n := 5) (by omega)
  have hcard : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
    rw [card_alternatingGroup, Fintype.card_fin]
    decide
  have hU : #(Finset.univ.erase (1 : alternatingGroup (Fin 5))) = 59 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  refine ⟨?_, ?_⟩
  · exact (gowers_cayley_biclique_free hA5
      (Finset.univ.erase 1) (Finset.univ.erase 1) (Finset.univ.erase 1)).left
      (by rw [hcard, hU]; norm_num)
  · exact (gowers_cayley_biclique_free hA5
      {1} (Finset.univ.erase 1) (Finset.univ.erase 1)).right
      (by rw [hcard, hU, Finset.card_singleton]; norm_num)

/-! ### Part 3A: Universal Frobenius Bounds for `SL₂(F)` -/

/-- `card_sl2_fin_two` and `frobeniusSL2Bound` at `𝔽₂, 𝔽₃, 𝔽₅, 𝔽₇`. -/
example :
    have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 ∧
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 ∧
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 ∧
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) = 336 ∧
    frobeniusSL2Bound 2 4 = 3 ∧
    frobeniusSL2Bound 5 5 = 2 ∧
    frobeniusSL2Bound 7 7 = 3 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · rw [card_sl2_fin_two, ZMod.card]; norm_num
  · rw [card_sl2_fin_two, ZMod.card]; norm_num
  · rw [card_sl2_fin_two, ZMod.card]; norm_num
  · rw [card_sl2_fin_two, ZMod.card]; norm_num

/-- `isQuasirandomGroup_sl2_charTwo`, `isQuasirandomGroup_sl2_odd`, `isQuasirandomGroup_sl2`,
and `not_isQuasirandomGroup_card_succ_sl2` on `𝔽₂, 𝔽₃, 𝔽₅, 𝔽₇`. -/
example :
    have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    IsQuasirandomGroup 1 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) ∧
    IsQuasirandomGroup 1 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) ∧
    IsQuasirandomGroup 2 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) ∧
    IsQuasirandomGroup 3 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) ∧
    ¬ IsQuasirandomGroup 3 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) ∧
    ¬ IsQuasirandomGroup 6 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hfb5 : frobeniusSL2Bound (ringChar (ZMod 5)) (Fintype.card (ZMod 5)) = 2 := by
    rw [ZMod.ringChar_zmod_n, ZMod.card]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [ZMod.card] using
      isQuasirandomGroup_sl2_charTwo (ZMod 2) (by rw [ZMod.ringChar_zmod_n])
  · simpa only [ZMod.card] using
      isQuasirandomGroup_sl2_odd (ZMod 3) (by rw [ZMod.ringChar_zmod_n]; decide)
  · simpa only [hfb5] using isQuasirandomGroup_sl2 (ZMod 5)
  · simpa only [ZMod.card] using
      isQuasirandomGroup_sl2_odd (ZMod 7) (by rw [ZMod.ringChar_zmod_n]; decide)
  · simpa only [ZMod.card] using not_isQuasirandomGroup_card_succ_sl2 (ZMod 2)
  · simpa only [ZMod.card] using not_isQuasirandomGroup_card_succ_sl2 (ZMod 5)

/-- `isQuasirandomGroup_sl2_charTwo` at `q = 4` (`GaloisField 2 2`), witnessing `d = 3 > 1`. -/
example :
    have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
    IsQuasirandomGroup 3 (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 2)) ∧
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 2)) = 60 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
  have hcard4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have hchar2 : ringChar (GaloisField 2 2) = 2 := ringChar.eq_iff.mpr inferInstance
  refine ⟨?_, ?_⟩
  · simpa only [hcard4] using isQuasirandomGroup_sl2_charTwo (GaloisField 2 2) hchar2
  · rw [card_sl2_fin_two, hcard4]
    norm_num

/-- `nikolov_pyber_sl2_eq_univ` instantiated on `SL₂(𝔽₅)` (`|SL₂(𝔽₅)| = 120`, threshold `96`). -/
example :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    let U : Finset (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) := Finset.univ.erase 1
    U * U * U = Finset.univ ∧
    ∀ A B C : Finset (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)),
      96 ≤ #A → 96 ≤ #B → 96 ≤ #C → A * B * C = Finset.univ := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hfb : frobeniusSL2Bound (ringChar (ZMod 5)) (Fintype.card (ZMod 5)) = 2 := by
    rw [ZMod.ringChar_zmod_n, ZMod.card]; decide
  have hSL : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 := by
    rw [card_sl2_fin_two, ZMod.card]; norm_num
  refine ⟨?_, fun A B C hA hB hC => ?_⟩
  · apply nikolov_pyber_sl2_eq_univ (ZMod 5)
    have hU : #(Finset.univ.erase (1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))) = 119 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hSL]
    rw [hfb, ZMod.card, hU]
    norm_num
  · apply nikolov_pyber_sl2_eq_univ (ZMod 5)
    rw [hfb, ZMod.card]
    have hmul : 2 * 96 * 96 * 96 ≤ 2 * #A * #B * #C :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hA) hB) hC
    omega

/-! ### Part 3B: Universal Alternating Group `Aₙ` Bounds and Sharp `A₅` Pincer -/

/-- `isQuasirandomGroup_alternatingGroup`, `not_isQuasirandomGroup_four_alternatingGroup_five`
(sharp `d(A₅) = 3` pincer), and `not_isQuasirandomGroup_alternatingGroup`. -/
example :
    IsQuasirandomGroup 3 (alternatingGroup (Fin 5)) ∧
    ¬ IsQuasirandomGroup 4 (alternatingGroup (Fin 5)) ∧
    IsQuasirandomGroup 4 (alternatingGroup (Fin 6)) ∧
    IsQuasirandomGroup 5 (alternatingGroup (Fin 7)) ∧
    IsQuasirandomGroup 6 (alternatingGroup (Fin 8)) ∧
    ¬ IsQuasirandomGroup 3 (alternatingGroup (Fin 3)) ∧
    ¬ IsQuasirandomGroup 6 (alternatingGroup (Fin 6)) ∧
    ¬ IsQuasirandomGroup 8 (alternatingGroup (Fin 8)) :=
  ⟨isQuasirandomGroup_alternatingGroup (n := 5) (by omega),
   not_isQuasirandomGroup_four_alternatingGroup_five,
   isQuasirandomGroup_alternatingGroup (n := 6) (by omega),
   isQuasirandomGroup_alternatingGroup (n := 7) (by omega),
   isQuasirandomGroup_alternatingGroup (n := 8) (by omega),
   not_isQuasirandomGroup_alternatingGroup (n := 3) (by omega),
   not_isQuasirandomGroup_alternatingGroup (n := 6) (by omega),
   not_isQuasirandomGroup_alternatingGroup (n := 8) (by omega)⟩

end CslibFrontierTests.Foundations.GroupTheory.GowersQuasirandomGroupsAndSL2
