/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.PatternMatrix
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.Communication.PatternMatrix`

Concrete witnesses exercising `patternProj`, `patternFun`, `sum_patternProj`,
`l2_opNorm_patternMatrix_eq`, `IsDualPoly`, and the explicit `tribes` and `parity`
communication and sign-rank lower bounds.
-/

namespace CslibFrontierTests.Computability.Communication.PatternMatrix

open Cslib Cslib.Communication BitString Finset
open scoped Matrix.Norms.L2Operator

example :
    let x : Fin 2 → Fin 2 → Bool := fun i j => i.val == j.val
    let V : Fin 2 → Fin 2 := fun _ => 0
    let w : Fin 2 → Bool := ![false, true]
    patternProj x (V, w) = ![true, true] ∧
      patternFun 2 2 (Cslib.parity 2) x (V, w) = false := by
  decide

example :
    let g : (Fin 1 → Bool) → ℝ := fun _ => 1
    ∑ x : Fin 1 → Fin 2 → Bool, ∑ y : (Fin 1 → Fin 2) × (Fin 1 → Bool),
      g (patternProj x y) = 16 := by
  intro g
  rw [sum_patternProj]
  norm_num [g]

example :
    patternSpectralMax 1 1 (fun _ => (1 : ℝ)) = 1 ∧
      ‖patternMatrix 1 1 (fun _ => (1 : ℝ))‖ = 2 := by
  have hsum_fin1 (g : (Fin 1 → Bool) → ℝ) :
      ∑ z : Fin 1 → Bool, g z = g (fun _ => false) + g (fun _ => true) := by
    have h := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) g (fun b => g (fun _ => b))
      fun z => congrArg g (funext fun i => by simp [Fin.eq_zero i])
    simpa [Fintype.sum_bool, add_comm] using h
  have hfc : ∀ S : Finset (Fin 1),
      fourierCoeff (fun _ => (1 : ℝ)) S = if S = ∅ then 1 else 0 := by
    intro S
    by_cases hS : S = ∅
    · subst hS
      simp [fourierCoeff, chi]
    · have h1 : S = Finset.univ := by
        ext i
        fin_cases i
        simpa [Finset.eq_empty_iff_forall_notMem] using hS
      subst h1
      simp only [hS, ↓reduceIte, fourierCoeff, Fintype.expect_eq_sum_div_card, one_mul]
      rw [hsum_fin1]
      simp [chi]
  have hmax : patternSpectralMax 1 1 (fun _ => (1 : ℝ)) = 1 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun S _ => ?_
      rw [hfc S]
      split_ifs <;> norm_num
    · have h0 := Finset.le_sup' (f := fun S : Finset (Fin 1) =>
        |fourierCoeff (fun _ => (1 : ℝ)) S| / √(((1 : ℕ) : ℝ) ^ #S))
        (mem_univ (∅ : Finset (Fin 1)))
      have hval :
          |fourierCoeff (fun _ => (1 : ℝ)) (∅ : Finset (Fin 1))| /
            √(((1 : ℕ) : ℝ) ^ #(∅ : Finset (Fin 1))) = 1 := by
        rw [hfc (∅ : Finset (Fin 1))]
        norm_num
      exact hval.symm.le.trans h0
  refine ⟨hmax, ?_⟩
  rw [l2_opNorm_patternMatrix_eq (by omega) _, hmax]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

example :
    IsDualPoly 0 1 (Cslib.parity 1) (fun z => signVal (Cslib.parity 1 z) / 2) := by
  have hsum_fin1 (g : (Fin 1 → Bool) → ℝ) :
      ∑ z : Fin 1 → Bool, g z = g (fun _ => false) + g (fun _ => true) := by
    have h := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) g (fun b => g (fun _ => b))
      fun z => congrArg g (funext fun i => by simp [Fin.eq_zero i])
    simpa [Fintype.sum_bool, add_comm] using h
  refine ⟨fun S hS => ?_, ?_, ?_⟩
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hS0
    simp only [fourierCoeff, chi_empty, mul_one, Fintype.expect_eq_sum_div_card]
    rw [hsum_fin1]
    norm_num [Cslib.parity, parityOn, signVal]
  · have hterm (z : Fin 1 → Bool) : |signVal (Cslib.parity 1 z) / (2 : ℝ)| = 1 / 2 := by
      rw [abs_div, abs_signVal, abs_of_pos (by norm_num)]
    simp [hterm]
  · have hterm (z : Fin 1 → Bool) :
        (signVal (Cslib.parity 1 z) / (2 : ℝ)) * signVal (Cslib.parity 1 z) = 1 / 2 := by
      rw [div_mul_eq_mul_div, signVal_mul_self]
    simp [hterm]

example :
    (2 : ℕ∞) ≤ PublicCoin.ecomplexityFun (1 / 3)
        (patternFun (5 * (4 * 5 ^ 2)) 4 (BitString.tribes (4 * 5 ^ 2) 5)) ∧
      16 ≤ signRank (patternFun 4 4 (Cslib.parity 4)) ∧
      (4 : ℕ∞) ≤ PrivateCoin.uppComplexityFun (patternFun 4 4 (Cslib.parity 4)) :=
  ⟨by simpa using patternFun_tribes_publicCoin_lower_bound 5 (by omega),
   by simpa using signRank_patternFun_parity_ge 4,
   uppComplexityFun_patternFun_parity_ge 4⟩

end CslibFrontierTests.Computability.Communication.PatternMatrix
