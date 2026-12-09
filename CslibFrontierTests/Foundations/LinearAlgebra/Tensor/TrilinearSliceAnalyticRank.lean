/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Tensor.TrilinearSliceAnalyticRank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict-`module` tests and axiom guards for `TrilinearSliceAnalyticRank`

Exercises concrete non-vacuous trilinear forms (zero, 1D rank-1 multiplication, and 2D diagonal
identity) and Schur-complement / alternating pencils over `ZMod 2`, `ZMod 3`, and `ZMod 5`, and
audits axioms via `#guard_msgs` for every public theorem exported by `TrilinearSliceAnalyticRank`.
-/

set_option linter.privateModule false

open Cslib.Tensor

namespace CslibFrontierTests.Foundations.LinearAlgebra.Tensor.TrilinearSliceAnalyticRank

private theorem eq_top_of_finrank_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {S : Submodule F V} (h : Module.finrank F S = Module.finrank F V) :
    S = ⊤ := by
  by_contra hne
  have hlt := Submodule.finrank_lt hne
  omega

/-- Scalar multiplication trilinear form `(u, v, w) ↦ u * v * w` on `F × F × F`. -/
private def mulForm (F : Type*) [Field F] : F →ₗ[F] F →ₗ[F] F →ₗ[F] F :=
  LinearMap.mk₂ F (fun u v => LinearMap.mulLeft F (u * v))
    (fun u₁ u₂ v => LinearMap.ext fun w => by
      simp only [LinearMap.mulLeft_apply, LinearMap.add_apply]
      ring)
    (fun c u v => LinearMap.ext fun w => by
      simp only [LinearMap.mulLeft_apply, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun u v₁ v₂ => LinearMap.ext fun w => by
      simp only [LinearMap.mulLeft_apply, LinearMap.add_apply]
      ring)
    (fun c u v => LinearMap.ext fun w => by
      simp only [LinearMap.mulLeft_apply, LinearMap.smul_apply, smul_eq_mul]
      ring)

/-- 2D diagonal identity trilinear form `(u, v, w) ↦ u 0 * v 0 * w 0 + u 1 * v 1 * w 1`. -/
private def diagForm2 (F : Type*) [Field F] :
    (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] F :=
  LinearMap.mk₂ F
    (fun u v =>
      { toFun := fun w => u 0 * v 0 * w 0 + u 1 * v 1 * w 1
        map_add' := fun w₁ w₂ => by simp only [Pi.add_apply]; ring
        map_smul' := fun c w => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring })
    (fun u₁ u₂ v => LinearMap.ext fun w => by
      change (u₁ 0 + u₂ 0) * v 0 * w 0 + (u₁ 1 + u₂ 1) * v 1 * w 1 =
        (u₁ 0 * v 0 * w 0 + u₁ 1 * v 1 * w 1) + (u₂ 0 * v 0 * w 0 + u₂ 1 * v 1 * w 1)
      ring)
    (fun c u v => LinearMap.ext fun w => by
      change (c * u 0) * v 0 * w 0 + (c * u 1) * v 1 * w 1 =
        c * (u 0 * v 0 * w 0 + u 1 * v 1 * w 1)
      ring)
    (fun u v₁ v₂ => LinearMap.ext fun w => by
      change u 0 * (v₁ 0 + v₂ 0) * w 0 + u 1 * (v₁ 1 + v₂ 1) * w 1 =
        (u 0 * v₁ 0 * w 0 + u 1 * v₁ 1 * w 1) + (u 0 * v₂ 0 * w 0 + u 1 * v₂ 1 * w 1)
      ring)
    (fun c u v => LinearMap.ext fun w => by
      change u 0 * (c * v 0) * w 0 + u 1 * (c * v 1) * w 1 =
        c * (u 0 * v 0 * w 0 + u 1 * v 1 * w 1)
      ring)

private theorem diagForm2_apply (F : Type*) [Field F] (u v w : Fin 2 → F) :
    diagForm2 F u v w = u 0 * v 0 * w 0 + u 1 * v 1 * w 1 :=
  rfl

private theorem trilinearSliceRank_mulForm (F : Type*) [Field F] :
    trilinearSliceRank (mulForm F) = 1 := by
  apply le_antisymm
  · refine trilinearSliceRank_le ⊥ ⊤ ⊤ ?_ ?_
    · simp only [finrank_bot, finrank_top, Module.finrank_self, Nat.sub_zero, Nat.sub_self,
        add_zero, le_refl]
    · intro u hu _ _ _ _
      rw [Submodule.mem_bot] at hu
      rw [hu, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  · by_contra hlt
    have h0 : trilinearSliceRank (mulForm F) = 0 := by omega
    obtain ⟨U', V', W', hcod, hzero⟩ := exists_submodules_trilinearSliceRank (mulForm F)
    rw [h0, Nat.le_zero] at hcod
    have hU : Module.finrank F U' = Module.finrank F F := by
      have hle : Module.finrank F U' ≤ Module.finrank F F := Submodule.finrank_le U'
      omega
    have hV : Module.finrank F V' = Module.finrank F F := by
      have hle : Module.finrank F V' ≤ Module.finrank F F := Submodule.finrank_le V'
      omega
    have hW : Module.finrank F W' = Module.finrank F F := by
      have hle : Module.finrank F W' ≤ Module.finrank F F := Submodule.finrank_le W'
      omega
    have hUtop : U' = ⊤ := eq_top_of_finrank_eq hU
    have hVtop : V' = ⊤ := eq_top_of_finrank_eq hV
    have hWtop : W' = ⊤ := eq_top_of_finrank_eq hW
    have h1 : mulForm F 1 1 1 = 0 :=
      hzero 1 (hUtop ▸ Submodule.mem_top) 1 (hVtop ▸ Submodule.mem_top)
        1 (hWtop ▸ Submodule.mem_top)
    have hne : mulForm F 1 1 1 = (1 : F) := by
      simp only [mulForm, LinearMap.mk₂_apply, LinearMap.mulLeft_apply, mul_one]
    rw [hne] at h1
    exact one_ne_zero h1

private theorem trilinearSliceRank_diagForm2 (F : Type*) [Field F] :
    trilinearSliceRank (diagForm2 F) = 2 := by
  apply le_antisymm
  · refine trilinearSliceRank_le ⊥ ⊤ ⊤ ?_ ?_
    · simp only [finrank_bot, finrank_top, Module.finrank_fin_fun, Nat.sub_zero, Nat.sub_self,
        add_zero, le_refl]
    · intro u hu _ _ _ _
      rw [Submodule.mem_bot] at hu
      rw [hu, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  · by_contra hlt
    have hle1 : trilinearSliceRank (diagForm2 F) ≤ 1 := by omega
    obtain ⟨U', V', W', hcod, hzero⟩ := exists_submodules_trilinearSliceRank (diagForm2 F)
    have hcod1 : (2 - Module.finrank F U') + (2 - Module.finrank F V') +
        (2 - Module.finrank F W') ≤ 1 := by
      simpa only [Module.finrank_fin_fun] using hcod.trans hle1
    have hUle : Module.finrank F U' ≤ 2 := by
      simpa only [Module.finrank_fin_fun] using Submodule.finrank_le U'
    have hVle : Module.finrank F V' ≤ 2 := by
      simpa only [Module.finrank_fin_fun] using Submodule.finrank_le V'
    have hWle : Module.finrank F W' ≤ 2 := by
      simpa only [Module.finrank_fin_fun] using Submodule.finrank_le W'
    by_cases hU : Module.finrank F U' = 2
    · have hUtop : U' = ⊤ :=
        eq_top_of_finrank_eq (by simpa only [Module.finrank_fin_fun] using hU)
      by_cases hV : Module.finrank F V' = 2
      · have hVtop : V' = ⊤ :=
          eq_top_of_finrank_eq (by simpa only [Module.finrank_fin_fun] using hV)
        have hWne : W' ≠ ⊥ := by
          intro hbot
          rw [hbot, finrank_bot] at hcod1
          omega
        obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
        have hex : ∃ i : Fin 2, w i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hw0 (funext hall)
        obtain ⟨i, hi⟩ := hex
        fin_cases i
        · let e : Fin 2 → F := ![1, 0]
          have h0 := hzero e (hUtop ▸ Submodule.mem_top) e (hVtop ▸ Submodule.mem_top) w hwW
          rw [diagForm2_apply] at h0
          simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
            add_zero] at h0
          exact hi h0
        · let e : Fin 2 → F := ![0, 1]
          have h0 := hzero e (hUtop ▸ Submodule.mem_top) e (hVtop ▸ Submodule.mem_top) w hwW
          rw [diagForm2_apply] at h0
          simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
            zero_add] at h0
          exact hi h0
      · have hW : Module.finrank F W' = 2 := by omega
        have hWtop : W' = ⊤ :=
          eq_top_of_finrank_eq (by simpa only [Module.finrank_fin_fun] using hW)
        have hVne : V' ≠ ⊥ := by
          intro hbot
          rw [hbot, finrank_bot] at hcod1
          omega
        obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
        have hex : ∃ i : Fin 2, v i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hv0 (funext hall)
        obtain ⟨i, hi⟩ := hex
        fin_cases i
        · let e : Fin 2 → F := ![1, 0]
          have h0 := hzero e (hUtop ▸ Submodule.mem_top) v hvV e (hWtop ▸ Submodule.mem_top)
          rw [diagForm2_apply] at h0
          simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one, zero_mul,
            add_zero] at h0
          exact hi h0
        · let e : Fin 2 → F := ![0, 1]
          have h0 := hzero e (hUtop ▸ Submodule.mem_top) v hvV e (hWtop ▸ Submodule.mem_top)
          rw [diagForm2_apply] at h0
          simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one, zero_mul,
            zero_add] at h0
          exact hi h0
    · have hV : Module.finrank F V' = 2 := by omega
      have hW : Module.finrank F W' = 2 := by omega
      have hVtop : V' = ⊤ :=
        eq_top_of_finrank_eq (by simpa only [Module.finrank_fin_fun] using hV)
      have hWtop : W' = ⊤ :=
        eq_top_of_finrank_eq (by simpa only [Module.finrank_fin_fun] using hW)
      have hUne : U' ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hcod1
        omega
      obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
      have hex : ∃ i : Fin 2, u i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hu0 (funext hall)
      obtain ⟨i, hi⟩ := hex
      fin_cases i
      · let e : Fin 2 → F := ![1, 0]
        have h0 := hzero u huU e (hVtop ▸ Submodule.mem_top) e (hWtop ▸ Submodule.mem_top)
        rw [diagForm2_apply] at h0
        simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
          add_zero] at h0
        exact hi h0
      · let e : Fin 2 → F := ![0, 1]
        have h0 := hzero u huU e (hVtop ▸ Submodule.mem_top) e (hWtop ▸ Submodule.mem_top)
        rw [diagForm2_apply] at h0
        simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
          zero_add] at h0
        exact hi h0

private theorem rpow_neg_analyticRank_mulForm (F : Type*) [Field F] [Fintype F] :
    (Fintype.card F : ℝ) ^ (-trilinearAnalyticRank (mulForm F)) =
      (1 + ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ)⁻¹) / (Fintype.card F : ℝ) := by
  classical
  rw [rpow_neg_trilinearAnalyticRank (mulForm F)]
  have hterm : ∀ u : F,
      (Fintype.card F : ℝ) ^ (-(Module.finrank F (LinearMap.range (mulForm F u)) : ℤ)) =
        if u = 0 then 1 else (Fintype.card F : ℝ)⁻¹ := by
    intro u
    by_cases hu : u = 0
    · subst hu
      have h0 : mulForm F 0 = 0 := map_zero (mulForm F)
      rw [h0, LinearMap.range_zero, finrank_bot]
      simp only [Nat.cast_zero, neg_zero, zpow_zero, ↓reduceIte]
    · simp only [hu, ↓reduceIte]
      have hrk : Module.finrank F (LinearMap.range (mulForm F u)) = 1 := by
        have hle : Module.finrank F (LinearMap.range (mulForm F u)) ≤ 1 := by
          have := LinearMap.finrank_range_le (mulForm F u)
          simpa only [Module.finrank_self] using this
        have hne : LinearMap.range (mulForm F u) ≠ ⊥ := by
          intro hbot
          have hmem : mulForm F u 1 ∈ LinearMap.range (mulForm F u) :=
            LinearMap.mem_range_self _ 1
          rw [hbot, Submodule.mem_bot] at hmem
          have h1 : mulForm F u 1 1 = 0 := LinearMap.congr_fun hmem 1
          have h2 : mulForm F u 1 1 = u := by
            simp only [mulForm, LinearMap.mk₂_apply, LinearMap.mulLeft_apply, mul_one]
          exact hu (h2 ▸ h1)
        have hpos : 0 < Module.finrank F (LinearMap.range (mulForm F u)) := by
          by_contra hle0
          have h0 : Module.finrank F (LinearMap.range (mulForm F u)) = 0 := by omega
          exact hne (Submodule.finrank_eq_zero.mp h0)
        omega
      rw [hrk]
      simp only [Nat.cast_one, zpow_neg_one]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have h0card : (Finset.univ.filter fun u : F => u = 0).card = 1 := by
    have : (Finset.univ.filter fun u : F => u = 0) = {0} := by ext x; simp
    rw [this, Finset.card_singleton]
  have hnecard : (Finset.univ.filter fun u : F => ¬u = 0).card = Fintype.card F - 1 := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
      (p := fun u : F => u = 0)
    rw [h0card, Finset.card_univ] at hadd
    omega
  have h1le : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [h0card, hnecard, Nat.cast_one, Nat.cast_sub h1le, Nat.cast_one]

-- Concrete zero-form checks over `ZMod 2`, `ZMod 3`, `ZMod 5`.

example :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    trilinearSliceRank (0 : ZMod 2 →ₗ[ZMod 2] ZMod 2 →ₗ[ZMod 2] ZMod 2 →ₗ[ZMod 2] ZMod 2) = 0 ∧
    trilinearAnalyticRank
      (0 : ZMod 2 →ₗ[ZMod 2] ZMod 2 →ₗ[ZMod 2] ZMod 2 →ₗ[ZMod 2] ZMod 2) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨trilinearSliceRank_zero, trilinearAnalyticRank_zero⟩

example :
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    trilinearSliceRank (0 : ZMod 3 →ₗ[ZMod 3] ZMod 3 →ₗ[ZMod 3] ZMod 3 →ₗ[ZMod 3] ZMod 3) = 0 ∧
    trilinearAnalyticRank
      (0 : ZMod 3 →ₗ[ZMod 3] ZMod 3 →ₗ[ZMod 3] ZMod 3 →ₗ[ZMod 3] ZMod 3) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨trilinearSliceRank_zero, trilinearAnalyticRank_zero⟩

example :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    trilinearSliceRank (0 : ZMod 5 →ₗ[ZMod 5] ZMod 5 →ₗ[ZMod 5] ZMod 5 →ₗ[ZMod 5] ZMod 5) = 0 ∧
    trilinearAnalyticRank
      (0 : ZMod 5 →ₗ[ZMod 5] ZMod 5 →ₗ[ZMod 5] ZMod 5 →ₗ[ZMod 5] ZMod 5) = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨trilinearSliceRank_zero, trilinearAnalyticRank_zero⟩

-- Nontrivial rank-1 multiplication and rank-2 diagonal witnesses over `ZMod 2`, `ZMod 3`, `ZMod 5`.

example :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    trilinearSliceRank (mulForm (ZMod 2)) = 1 ∧
    (2 : ℝ) ^ (-trilinearAnalyticRank (mulForm (ZMod 2))) = 3 / 4 ∧
    trilinearSliceRank (diagForm2 (ZMod 2)) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨trilinearSliceRank_mulForm (ZMod 2), ?_, trilinearSliceRank_diagForm2 (ZMod 2)⟩
  have h := rpow_neg_analyticRank_mulForm (ZMod 2)
  rw [ZMod.card] at h
  norm_num at h ⊢
  exact h

example :
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    trilinearSliceRank (mulForm (ZMod 3)) = 1 ∧
    (3 : ℝ) ^ (-trilinearAnalyticRank (mulForm (ZMod 3))) = 5 / 9 ∧
    trilinearSliceRank (diagForm2 (ZMod 3)) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨trilinearSliceRank_mulForm (ZMod 3), ?_, trilinearSliceRank_diagForm2 (ZMod 3)⟩
  have h := rpow_neg_analyticRank_mulForm (ZMod 3)
  rw [ZMod.card] at h
  norm_num at h ⊢
  exact h

example :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    trilinearSliceRank (mulForm (ZMod 5)) = 1 ∧
    (5 : ℝ) ^ (-trilinearAnalyticRank (mulForm (ZMod 5))) = 9 / 25 ∧
    trilinearSliceRank (diagForm2 (ZMod 5)) = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨trilinearSliceRank_mulForm (ZMod 5), ?_, trilinearSliceRank_diagForm2 (ZMod 5)⟩
  have h := rpow_neg_analyticRank_mulForm (ZMod 5)
  rw [ZMod.card] at h
  norm_num at h ⊢
  exact h

-- Non-vacuous instantiation of `trilinearSliceRank_le_of_analyticRank` over `ZMod 2`, `3`, `5`.

example :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let a := trilinearAnalyticRank (diagForm2 (ZMod 2))
    (2 : ℝ) ≤ 6 * a + 4 * Real.logb 2 (a + 1) + 19 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := trilinearSliceRank_le_of_analyticRank (diagForm2 (ZMod 2))
  simp only [ZMod.card, ↓reduceIte, trilinearSliceRank_diagForm2 (ZMod 2)] at h
  norm_num at h ⊢
  exact h

example :
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let a := trilinearAnalyticRank (diagForm2 (ZMod 3))
    (2 : ℝ) ≤ 5 * a + 3 * Real.logb 3 (a + 1) + 9 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := trilinearSliceRank_le_of_analyticRank (diagForm2 (ZMod 3))
  simp only [ZMod.card, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
    trilinearSliceRank_diagForm2 (ZMod 3)] at h
  norm_num at h ⊢
  exact h

example :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let a := trilinearAnalyticRank (diagForm2 (ZMod 5))
    (2 : ℝ) ≤ (9 / 2 : ℝ) * a + (5 / 2 : ℝ) * Real.logb 5 (a + 1) + 8 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := trilinearSliceRank_le_of_analyticRank (diagForm2 (ZMod 5))
  simp only [ZMod.card, show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, ↓reduceIte,
    trilinearSliceRank_diagForm2 (ZMod 5)] at h
  norm_num at h ⊢
  exact h

-- Concrete Schur-complement pencil and symplectic alternating rank witnesses over `ZMod 2`, `3`.

/-- Standard 2D symplectic alternating form `(x, y) ↦ x 0 * y 1 - x 1 * y 0` on `Fin 2 → F`. -/
private def sympForm2 (F : Type*) [Field F] :
    (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => x 0 * y 1 - x 1 * y 0)
    (fun x₁ x₂ y => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y₁ y₂ => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

example :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Even (Module.finrank (ZMod 2) (LinearMap.range (sympForm2 (ZMod 2)))) ∧
    Module.finrank (ZMod 2) (LinearMap.range
      ((LinearMap.ker (sympForm2 (ZMod 2))).subtype.dualMap.comp
        ((sympForm2 (ZMod 2)).domRestrict (LinearMap.ker (sympForm2 (ZMod 2)))))) ≤
      2 * (Module.finrank (ZMod 2) (LinearMap.range (sympForm2 (ZMod 2))) / 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have halt : ∀ x : Fin 2 → ZMod 2, sympForm2 (ZMod 2) x x = 0 := fun x => by
    simp only [sympForm2, LinearMap.mk₂_apply]
    ring
  refine ⟨even_finrank_range_of_alternating (sympForm2 (ZMod 2)) halt, ?_⟩
  have hpen : ∀ t : ZMod 2,
      Module.finrank (ZMod 2) (LinearMap.range (t • sympForm2 (ZMod 2) + sympForm2 (ZMod 2))) ≤
        Module.finrank (ZMod 2) (LinearMap.range (sympForm2 (ZMod 2))) := by
    intro t
    have hle : LinearMap.range (t • sympForm2 (ZMod 2) + sympForm2 (ZMod 2)) ≤
        LinearMap.range (sympForm2 (ZMod 2)) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨(t + 1) • x, ?_⟩
      rw [add_smul, one_smul, map_add, map_smul]
      rfl
    exact Submodule.finrank_mono hle
  have h := finrank_restrict_ker_le_of_alternating_pencil (sympForm2 (ZMod 2))
    (sympForm2 (ZMod 2)) halt halt hpen
  simpa only [ZMod.card] using h

example :
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    3 * Module.finrank (ZMod 3) (LinearMap.range
      ((Submodule.mkQ (LinearMap.range (sympForm2 (ZMod 3)))).comp
        ((sympForm2 (ZMod 3)).domRestrict (LinearMap.ker (sympForm2 (ZMod 3)))))) ≤
      Module.finrank (ZMod 3) (LinearMap.range (sympForm2 (ZMod 3))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hpen : ∀ t : ZMod 3,
      Module.finrank (ZMod 3) (LinearMap.range (t • sympForm2 (ZMod 3) + sympForm2 (ZMod 3))) ≤
        Module.finrank (ZMod 3) (LinearMap.range (sympForm2 (ZMod 3))) := by
    intro t
    have hle : LinearMap.range (t • sympForm2 (ZMod 3) + sympForm2 (ZMod 3)) ≤
        LinearMap.range (sympForm2 (ZMod 3)) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨(t + 1) • x, ?_⟩
      rw [add_smul, one_smul, map_add, map_smul]
      rfl
    exact Submodule.finrank_mono hle
  have h := card_mul_finrank_quotient_le_of_pencil_rank_le (sympForm2 (ZMod 3))
    (sympForm2 (ZMod 3)) hpen
  simpa only [ZMod.card] using h

-- Axiom guards for EVERY public theorem exported by `TrilinearSliceAnalyticRank`.

/--
info: 'Cslib.Tensor.trilinearSliceRank_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trilinearSliceRank_le

/--
info: 'Cslib.Tensor.exists_submodules_trilinearSliceRank'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_submodules_trilinearSliceRank

/--
info: 'Cslib.Tensor.trilinearSliceRank_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trilinearSliceRank_zero

/--
info: 'Cslib.Tensor.rpow_neg_trilinearAnalyticRank'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rpow_neg_trilinearAnalyticRank

/--
info: 'Cslib.Tensor.trilinearAnalyticRank_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trilinearAnalyticRank_nonneg

/--
info: 'Cslib.Tensor.trilinearAnalyticRank_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trilinearAnalyticRank_zero

/--
info: 'Cslib.Tensor.card_mul_finrank_quotient_le_of_pencil_rank_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_mul_finrank_quotient_le_of_pencil_rank_le

/--
info: 'Cslib.Tensor.even_finrank_range_of_alternating'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms even_finrank_range_of_alternating

/--
info: 'Cslib.Tensor.finrank_restrict_ker_le_of_alternating_pencil'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finrank_restrict_ker_le_of_alternating_pencil

/--
info: 'Cslib.Tensor.trilinearSliceRank_le_ceil_add_two_mul_sum_div'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trilinearSliceRank_le_ceil_add_two_mul_sum_div

/--
info: 'Cslib.Tensor.trilinearSliceRank_le_of_analyticRank'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trilinearSliceRank_le_of_analyticRank

end CslibFrontierTests.Foundations.LinearAlgebra.Tensor.TrilinearSliceAnalyticRank
