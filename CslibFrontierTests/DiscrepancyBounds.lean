/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.Discrepancy.GreaterThan
import CslibFrontier.Computability.Communication.Discrepancy.LinearThreshold
import CslibFrontier.Computability.Communication.Lifting.SafeParities
import CslibFrontier.Computability.Communication.Protocol.Alternating
import Mathlib.Tactic.NormNum

/-! Boundary tests for Greater-Than, linear-threshold discrepancy, safe parities, and
alternating communication protocols. -/

set_option linter.privateModule false

open Cslib Cslib.BitString Cslib.Communication Cslib.Communication.Lifting
  Cslib.Circuits.Boolean.WeightedThreshold Cslib.Probability Finset
open scoped BigOperators ENNReal

-- `greaterThanBits` interprets `Fin.last` as the most significant bit and is strict.
example : greaterThanBits 2 ![false, true] ![true, false] = true := by decide
example : greaterThanBits 2 ![true, false] ![false, true] = false := by decide
example : greaterThanBits 2 ![true, false] ![true, false] = false := by decide

example (x y : BitString 0) : greaterThanBits 0 x y = false := by
  simp [greaterThanBits, Cslib.Communication.greaterThan, Subsingleton.elim x y]

-- `abs_sum_mul_signVal_ltf_le` at a threshold tie `θ = A x + B y`.
example :
    let ν : PMF (BitString 1 × BitString 1) := PMF.pure (![false], ![false])
    let g : BitString 1 → BitString 1 → Bool := fun _ _ => false
    let A : BitString 1 → ℝ := fun x => (x 0).toNat
    let B : BitString 1 → ℝ := fun _ => 0
    (∑ x : BitString 1, ∑ y : BitString 1,
      (ν (x, y)).toReal * signVal (g x y) * signVal (decide ((0 : ℝ) ≤ A x + B y)) = -1) ∧
    (1 : ℝ) ≤ 17 * discrepancy ν g := by
  intro ν g A B
  have hcard : Fintype.card (BitString 1) = 2 ^ 1 := by simp
  have h := abs_sum_mul_signVal_ltf_le hcard ν g A B 0
  have hsum :
      ∑ x : BitString 1, ∑ y : BitString 1,
        (ν (x, y)).toReal * signVal (g x y) * signVal (decide ((0 : ℝ) ≤ A x + B y)) = -1 := by
    rw [← Fintype.sum_prod_type', Finset.sum_eq_single (![false], ![false])]
    · simp [ν, g, A, B]
    · intro p _ hp
      simp [ν, PMF.pure_apply, hp]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsum] at h
  norm_num at h
  exact ⟨hsum, h⟩

-- `half_le_signVal_majority_mul_sum_sub_half` is tight at `S = 0` and at an even tie `S = 2`.
example :
    signVal (Cslib.majority 0 Fin.elim0) *
        ((∑ k : Fin 0, signVal (Fin.elim0 k)) - 1 / 2) = 1 / 2 := by
  have hm : Cslib.majority 0 Fin.elim0 = true := by decide
  simp only [hm, signVal_true, Finset.univ_eq_empty, Finset.sum_empty]
  norm_num

example :
    signVal (Cslib.majority 2 ![true, false]) *
        ((∑ k : Fin 2, signVal (![true, false] k)) - 1 / 2) = 1 / 2 := by
  have hm : Cslib.majority 2 ![true, false] = true := by decide
  simp only [hm, signVal_true, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    signVal_false]
  norm_num

-- A constant gadget fails the safety condition as soon as a coordinate is free.
example : ¬ IsSafe (fun _ _ : Fin 1 => false) 1 univ
    ({fun _ : Fin 1 => (0 : Fin 1)} : Finset (Fin 1 → Fin 1)) (fun _ => 0) := by
  intro h
  have hbad := h.nonleaking univ (Subset.refl _) (fun _ => true)
  norm_num [gadgetFiber] at hbad

-- Repeated Alice messages fail `Protocol.Alternates`.
example : ¬ Cslib.Communication.Protocol.Alternates true
    (Cslib.Communication.Protocol.alice (fun x : Bool => x)
      (.alice (fun x => x) (.output false) (.output true))
      (.output true) : Cslib.Communication.Protocol Bool Bool Bool) := by
  simp [Cslib.Communication.Protocol.Alternates]
