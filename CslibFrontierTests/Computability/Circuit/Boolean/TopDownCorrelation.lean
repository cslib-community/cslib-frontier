/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.Boolean.TopDownCorrelation
import Mathlib.Tactic.NormNum

/-!
# Tests for purely top-down near-agreement and correlation lower bounds

Concrete small-parameter sanity and non-vacuity checks:
1. Constant circuits have `Frontier.agreement` equal to `1 / 2` and `Frontier.correlation` equal
   to `0` with `parity n`.
2. A depth-0 dictator circuit `x ↦ x 0` achieves agreement `3 / 4` (correlation `1 / 2`) with
   `majority 3`, illustrating why `o(1 / √n)` correlation decay is impossible for majority.
3. Explicit depth-2 DNF circuit computing `parity 2` with agreement `1` and correlation `1`.
4. Concrete instantiation of `topDownDepthSchedule`, `topDownCorrDepthSchedule`, and the
   finite-`n` super-constant depth near-parity lower bound at `n = 2 ^ 100`.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.TopDownCorrelation

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded Cslib.Circuits.Frontier Cslib.Communication Finset

/-! ### Constant circuits have zero correlation with parity -/

example (n : ℕ) (hn : 1 ≤ n) (b : Bool) :
    agreement {x | parity n x = true}
      {x | evalBit (constCircuit (n := n) (Signature.Hom.id Unbounded.signature) b) x = true} =
      1 / 2 := by
  have hev : evalBit (constCircuit (n := n) (Signature.Hom.id Unbounded.signature) b) =
      fun _ => b := by
    funext x
    exact eval_constCircuit (φ := Signature.Hom.id Unbounded.signature) b x 0
  rw [hev, agreement]
  have hset : {x : BitString n | x ∈ {x | parity n x = true} ↔ x ∈ {x | b = true}} =
      {x : BitString n | parity n x = b} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    cases parity n x <;> cases b <;> simp
  rw [hset, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, parity,
    card_filter_parityOn_eq ⟨⟨0, hn⟩, mem_univ _⟩ b, Fintype.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow, ← div_div, div_self (pow_ne_zero (n - 1) two_ne_zero)]

example (n : ℕ) (hn : 1 ≤ n) (b : Bool) :
    correlation {x | parity n x = true}
      {x | evalBit (constCircuit (n := n) (Signature.Hom.id Unbounded.signature) b) x = true} =
      0 := by
  have hev : evalBit (constCircuit (n := n) (Signature.Hom.id Unbounded.signature) b) =
      fun _ => b := by
    funext x
    exact eval_constCircuit (φ := Signature.Hom.id Unbounded.signature) b x 0
  rw [correlation_eq_two_mul_agreement_sub_one, hev, agreement]
  have hset : {x : BitString n | x ∈ {x | parity n x = true} ↔ x ∈ {x | b = true}} =
      {x : BitString n | parity n x = b} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    cases parity n x <;> cases b <;> simp
  rw [hset, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, parity,
    card_filter_parityOn_eq ⟨⟨0, hn⟩, mem_univ _⟩ b, Fintype.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow, ← div_div, div_self (pow_ne_zero (n - 1) two_ne_zero)]
  norm_num

/-! ### Depth-0 dictator correlates with `majority 3` (sharp contrast with parity) -/

example :
    let C : Circuit Unbounded.signature 3 1 :=
      { size := 0, program := .empty, outputs := fun _ => .input ⟨0, by decide⟩ }
    agreement {x | majority 3 x = true} {x | evalBit C x = true} = 3 / 4 ∧
      correlation {x | majority 3 x = true} {x | evalBit C x = true} = 1 / 2 := by
  intro C
  have hag : agreement {x | majority 3 x = true} {x | evalBit C x = true} = 3 / 4 := by
    rw [agreement]
    have hset : {x : BitString 3 | x ∈ {x | majority 3 x = true} ↔ x ∈ {x | evalBit C x = true}} =
        {x : BitString 3 | evalBit C x = majority 3 x} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      cases majority 3 x <;> cases evalBit C x <;> simp
    have hcard : #{x : BitString 3 | evalBit C x = majority 3 x} = 6 := by decide
    rw [hset, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, hcard, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  refine ⟨hag, ?_⟩
  rw [correlation_eq_two_mul_agreement_sub_one, hag]
  norm_num

/-! ### Explicit depth-2 DNF circuit computing `parity 2` -/

example :
    let φ := Signature.Hom.id Unbounded.signature
    let x₀ : Circuit Unbounded.signature 2 1 :=
      { size := 0, program := .empty, outputs := fun _ => .input 0 }
    let x₁ : Circuit Unbounded.signature 2 1 :=
      { size := 0, program := .empty, outputs := fun _ => .input 1 }
    let C : Circuit Unbounded.signature 2 1 :=
      binCircuit φ (.or 2) rfl
        (binCircuit φ (.and 2) rfl x₀ (notCircuit φ x₁))
        (binCircuit φ (.and 2) rfl (notCircuit φ x₀) x₁)
    evalBit C = parity 2 ∧ C.depthWith andOrCost ≤ 2 ∧
      agreement {x | parity 2 x = true} {x | evalBit C x = true} = 1 ∧
      correlation {x | parity 2 x = true} {x | evalBit C x = true} = 1 := by
  intro φ x₀ x₁ C
  have hev : evalBit C = parity 2 := by
    funext x
    fin_cases x <;> decide
  have hd : C.depthWith andOrCost ≤ 2 := by decide
  have hag : agreement {x | parity 2 x = true} {x | evalBit C x = true} = 1 := by
    rw [hev, agreement]
    have hset : {x : BitString 2 | x ∈ {x | parity 2 x = true} ↔ x ∈ {x | parity 2 x = true}} =
        Set.univ := by
      ext x
      simp
    rw [hset, Set.ncard_univ, div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  refine ⟨hev, hd, hag, ?_⟩
  rw [correlation_eq_two_mul_agreement_sub_one, hag]
  norm_num

/-! ### Concrete super-constant depth schedule and lower-bound instantiation -/

example : 2 ≤ topDownDepthSchedule (2 ^ 100) := by
  unfold topDownDepthSchedule
  have hlog : Real.logb 2 ((2 ^ 100 : ℕ) : ℝ) = 100 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    norm_num
  rw [hlog]
  have hs : (10 : ℝ) ≤ Real.sqrt 100 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact Nat.le_floor (by linarith)

example : 5 ≤ topDownCorrDepthSchedule (2 ^ 1600) := by
  unfold topDownCorrDepthSchedule
  have hlog : Real.logb 2 ((2 ^ 1600 : ℕ) : ℝ) = 1600 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    norm_num
  rw [hlog]
  have hs : (40 : ℝ) ≤ Real.sqrt 1600 := by
    rw [show (1600 : ℝ) = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact Nat.le_floor (by linarith)

example (C : Circuit Unbounded.signature (2 ^ 100) 1)
    (hCd : C.depthWith andOrCost ≤ topDownDepthSchedule (2 ^ 100) + 1)
    (hagree : 127 / 128 ≤ agreement {x | parity (2 ^ 100) x = true} {x | evalBit C x = true}) :
    (2 : ℝ) ^ (1021 : ℝ) < (2 ^ 100 : ℕ) + C.size := by
  have h := two_rpow_lt_add_size_of_near_parity_superConstDepth le_rfl hCd hagree
  have hlog : Real.logb 2 ((2 ^ 100 : ℕ) : ℝ) = 100 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    norm_num
  rw [hlog, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  norm_num at h ⊢
  exact h

end CslibFrontierTests.Computability.Circuit.Boolean.TopDownCorrelation
