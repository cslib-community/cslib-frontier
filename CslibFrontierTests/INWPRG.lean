/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Crypto.Primitives.PRG.INW
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests: Impagliazzo–Nisan–Wigderson expander-walk PRG

Concrete finite rotation-map expanders (including a non-complete 3-regular expander on
`Bool × Bool` with `λ ≤ 1 / 3` giving genuine pseudorandom stretch `log₂ 12 < 4` bits), 2-level
INW tower evaluation, `k = 0`, `w = 0`, and singleton/empty-alphabet boundary cases, and concrete
parity `ReadOnceProgram` instantiations of the uniform `AllSpectralLe` INW bound.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.INWPRG

open Cslib Cslib.BranchingPrograms Cslib.Crypto.PRG Cslib.Crypto.PRG.INW Cslib.RotationMap

/-- Complete multigraph with self-loops on `V`: `rot (v, u) = (u, v)`. -/
private def completeRot (V : Type) : RotationMap V V where
  rot p := (p.2, p.1)
  rot_involutive _ := rfl

/-- Non-complete 3-regular lazy hypercube rotation map on `Bool × Bool`: degree `3 < 4` with
exact spectral expansion `1 / 3`. -/
private def lazyCube2 : RotationMap (Bool × Bool) (Fin 3) where
  rot p := match p.2 with
    | 0 => (p.1, 0)
    | 1 => ((!p.1.1, p.1.2), 1)
    | 2 => ((p.1.1, !p.1.2), 2)
  rot_involutive := by
    rintro ⟨⟨a, b⟩, i⟩
    fin_cases i <;> cases a <;> cases b <;> rfl

/-- A 2-level INW tower over `Bool` using complete expanders at levels 1 and 2. -/
private def tower2 : Tower Bool 2 ((Bool × Bool) × (Bool × Bool)) :=
  (Tower.base.step (completeRot Bool)).step (completeRot (Bool × Bool))

/-- A genuinely stretching 2-level INW tower over `Bool`: seed space size `12 < 16 = 2 ^ 4`
(`seedBits = log₂ 12 < 4`) with uniform spectral expansion `≤ 1 / 3`. -/
private def stretchTower : Tower Bool 2 ((Bool × Bool) × Fin 3) :=
  (Tower.base.step (completeRot Bool)).step lazyCube2

/-- Width-2 parity read-once branching program of length 4 over `Bool`. -/
private def parity4 : ReadOnceProgram 4 (Fin 2) Bool where
  start := 0
  step _ s b := if b then ⟨1 - s.val, by omega⟩ else s
  accept s := decide (s.val = 1)

/-! ### Spectral expansion certificates for `completeRot Bool` and `lazyCube2` -/

private theorem spectralExpansion_completeRot_bool_le :
    (completeRot Bool).spectralExpansion ≤ 1 / 3 := by
  refine RotationMap.spectralExpansion_le (by norm_num) fun f hf => ?_
  have hwalk : ∀ v : Bool, (completeRot Bool).walk f v = 0 := fun v => by
    rw [RotationMap.walk_apply]
    simpa [completeRot, RotationMap.neighbor] using hf
  simp only [hwalk, zero_pow two_ne_zero, Finset.expect_const_zero]
  positivity

private theorem spectralExpansion_lazyCube2_le :
    lazyCube2.spectralExpansion ≤ 1 / 3 := by
  refine RotationMap.spectralExpansion_le (by norm_num) fun f hf => ?_
  have hexp_prod : ∀ g : Bool × Bool → ℝ,
      Finset.expect Finset.univ g =
        (g (false, false) + g (false, true) + g (true, false) + g (true, true)) / 4 := by
    intro g
    rw [Fintype.expect_prod_type]
    simp only [Fintype.expect_bool]
    ring
  have hwalk_eq : ∀ v : Bool × Bool, lazyCube2.walk f v =
      (f v + f (!v.1, v.2) + f (v.1, !v.2)) / 3 := by
    intro v
    rw [RotationMap.walk_apply, Fintype.expect_eq_sum_div_card, Fin.sum_univ_three,
      Fintype.card_fin, Nat.cast_ofNat]
    rfl
  rw [hexp_prod] at hf ⊢
  rw [hexp_prod]
  simp only [hwalk_eq]
  have hsum : f (false, false) + f (false, true) + f (true, false) + f (true, true) = 0 := by
    linarith
  have h00 : f (false, false) + f (true, false) + f (false, true) = -f (true, true) := by linarith
  have h01 : f (false, true) + f (true, true) + f (false, false) = -f (true, false) := by linarith
  have h10 : f (true, false) + f (false, false) + f (true, true) = -f (false, true) := by linarith
  have h11 : f (true, true) + f (false, true) + f (true, false) = -f (false, false) := by linarith
  simp only [Bool.not_false, Bool.not_true]
  rw [h00, h01, h10, h11]
  have heq : ((-f (true, true) / 3) ^ 2 + (-f (true, false) / 3) ^ 2 +
        (-f (false, true) / 3) ^ 2 + (-f (false, false) / 3) ^ 2) / 4 =
      (1 / 3 : ℝ) ^ 2 *
        ((f (false, false) ^ 2 + f (false, true) ^ 2 + f (true, false) ^ 2 +
          f (true, true) ^ 2) / 4) := by
    ring
  exact heq.le

private theorem stretchTower_allSpectralLe : stretchTower.AllSpectralLe (1 / 3) := by
  rw [stretchTower, Tower.allSpectralLe_step_iff, Tower.allSpectralLe_step_iff]
  exact ⟨⟨Tower.allSpectralLe_base (1 / 3), spectralExpansion_completeRot_bool_le⟩,
    spectralExpansion_lazyCube2_le⟩

/-! ### Concrete witnesses (stretching tower, evaluation, boundary cases) -/

private theorem ofFn_tower2 :
    List.ofFn (tower2.blocks ((true, false), (false, true))) = [true, false, false, true] := by
  rw [tower2, Tower.ofFn_blocks_step]
  simp only [completeRot, RotationMap.neighbor]
  rw [Tower.ofFn_blocks_step, Tower.ofFn_blocks_step]
  simp only [RotationMap.neighbor, List.ofFn_succ, List.ofFn_zero, Tower.blocks_base]
  rfl

example : parity4.eval (tower2.blocks ((true, false), (false, true))) = false := by
  rw [ReadOnceProgram.eval, ReadOnceProgram.finalState_eq, ofFn_tower2]
  decide

/-- Genuine pseudorandom stretch: `stretchTower` maps a `log₂ 12`-bit seed into `4` output bits
(`seedBits < 2 ^ 2 * log₂ |Bool|`) and is strictly expanding (`12 < 16`). -/
example : stretchTower.seedBits = Real.logb 2 12 ∧
    stretchTower.seedBits < (2 ^ 2 : ℝ) * Real.logb 2 (Fintype.card Bool) ∧
    stretchTower.generator.IsExpanding := by
  have h12 : stretchTower.seedBits = Real.logb 2 12 := by
    simpa [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using
      stretchTower.seedBits_eq_logb_card
  refine ⟨h12, ?_, by unfold Generator.IsExpanding; decide⟩
  rw [h12, Fintype.card_bool]
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have h16 : (2 ^ 2 : ℝ) * Real.logb 2 (2 : ℕ) = Real.logb 2 16 := by
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hlog2, show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [h16]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

/-- Concrete `AllSpectralLe` fooling witness on `stretchTower`. -/
example : |(Finset.dens {v | parity4.eval (stretchTower.blocks v) = true} : ℝ) -
    Finset.dens {u : Fin 4 → Bool | parity4.eval u = true}| ≤
    ((2 ^ 2 : ℝ) - 1) * (1 / 3) * Real.sqrt 2 / 2 := by
  simpa using abs_dens_eval_blocks_sub_le_of_allSpectralLe stretchTower
    stretchTower_allSpectralLe parity4

/-- Edge-case witnesses: `k = 0` (`Tower.base`), `w = 0`, and singleton/empty alphabet. -/
example : (Tower.base : Tower Bool 0 Bool).errSum = 0 ∧
    (Tower.base : Tower Bool 0 Bool).AllSpectralLe (1 / 3) ∧
    (Tower.base : Tower Bool 0 Bool).seedBits = Real.logb 2 2 := by
  refine ⟨Tower.errSum_base, Tower.allSpectralLe_base (1 / 3), ?_⟩
  simp [Tower.seedBits_base]

example : stretchTower.generator.Secure (IsReadOnceTest 0)
    (NNReal.sqrt 0 * Real.toNNReal stretchTower.errSum / 2) := by
  simpa using secure_generator stretchTower 0

/-- Singleton-alphabet boundary witness: `Unit` has `seedBits = log₂ 1 = 0` and satisfies
`abs_dens_eval_blocks_sub_le`. -/
example (P : ReadOnceProgram (2 ^ 0) (Fin 2) Unit) :
    (Tower.base : Tower Unit 0 Unit).seedBits = 0 ∧
      |(Finset.dens {v : Unit | P.eval ((Tower.base : Tower Unit 0 Unit).blocks v) = true} : ℝ) -
          Finset.dens {u : Fin (2 ^ 0) → Unit | P.eval u = true}| ≤
        Real.sqrt (Fintype.card (Fin 2)) * (Tower.base : Tower Unit 0 Unit).errSum / 2 :=
  ⟨by simp [Tower.seedBits_base], abs_dens_eval_blocks_sub_le Tower.base P⟩

/-- Empty-alphabet negative boundary witness: `Tower.seedBits` and the four fooling theorems
require `[Nonempty X]` and reject `X = Empty`. -/
example (_P : ReadOnceProgram (2 ^ 0) (Fin 2) Empty) : True := by
  let _T : Tower Empty 0 Empty := Tower.base
  fail_if_success
    have _ := _T.seedBits
  fail_if_success
    have _ := l1_foldlIdx_blocks_sub_le _T _P.stepAt
  fail_if_success
    have _ := abs_dens_foldlIdx_blocks_sub_le _T _P.stepAt _P.start _P.accept
  fail_if_success
    have _ := abs_dens_eval_blocks_sub_le _T _P
  fail_if_success
    have _ := abs_dens_eval_blocks_sub_le_of_allSpectralLe _T (Tower.allSpectralLe_base 0) _P
  trivial

end CslibFrontierTests.INWPRG
