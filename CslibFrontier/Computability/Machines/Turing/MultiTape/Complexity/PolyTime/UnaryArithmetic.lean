/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InPlace
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Linear- and polynomial-time unary arithmetic primitives

This module provides reusable deterministic multi-tape Turing machine complexity bounds for basic
arithmetic operations on unary-encoded natural numbers:

## Main definitions

* `Cslib.Turing.MultiTapeTM.natRoot`: the integer `q`-th root `⌊n ^ (1 / q)⌋`, defined as
  the greatest `j ≤ n` with `j ^ q ≤ n`.

## Main results

* `Cslib.Turing.MultiTapeTM.computableInO_unary_div_const` and
  `Cslib.Turing.MultiTapeTM.computableInPolyTime_unary_div_const`: integer division
  `m ↦ m / k` by any positive constant `k ≥ 1` is computable in linear time (and hence polynomial
  time) on unary naturals via a `k`-state finite transducer.
* `Cslib.Turing.MultiTapeTM.natRoot_pow_le`, `lt_succ_natRoot_pow`,
  `le_natRoot_of_pow_le`, `natRoot_pow`, `natRoot_mono`, `natRoot_le_floor_rpow`, and
  `computableInPolyTime_natRoot`: order properties and polynomial-time computability of `natRoot`.
* `Cslib.Turing.MultiTapeTM.computableInPolyTime_clog2`: polynomial-time computability of
  `Nat.clog 2` on unary naturals.
-/

public section

open Cslib Turing Turing.MultiTapeTM

namespace Cslib.Turing.MultiTapeTM

/-! ### Linear-time unary division by a positive constant -/

private def divConstUnaryT (k : ℕ) (hk : 1 ≤ k) : Transducer Bool (Fin k) where
  q₀ := ⟨0, hk⟩
  step r _ :=
    if h : r.val + 1 < k then (⟨r.val + 1, h⟩, [])
    else (⟨0, hk⟩, [true])
  final _ := []
  length_step_le r _ := by split_ifs <;> simp
  length_final_le _ := by simp

private lemma divConstUnaryT_run (k : ℕ) (hk : 1 ≤ k) :
    ∀ (m r : ℕ) (hr : r < k),
      (divConstUnaryT k hk).run ⟨r, hr⟩ (List.replicate m true) =
        List.replicate ((m + r) / k) true := by
  intro m
  induction m with
  | zero =>
    intro r hr
    simp only [List.replicate_zero, Transducer.run_nil, divConstUnaryT, zero_add,
      Nat.div_eq_of_lt hr]
  | succ m ih =>
    intro r hr
    rw [List.replicate_succ, Transducer.run_cons]
    by_cases hlt : r + 1 < k
    · have hst : (divConstUnaryT k hk).step ⟨r, hr⟩ true = (⟨r + 1, hlt⟩, []) := by
        simp [divConstUnaryT, hlt]
      rw [hst, List.nil_append, ih (r + 1) hlt]
      congr 1
      rw [show m + 1 + r = m + (r + 1) by omega]
    · have hst : (divConstUnaryT k hk).step ⟨r, hr⟩ true = (⟨0, hk⟩, [true]) := by
        simp [divConstUnaryT, hlt]
      rw [hst, List.singleton_append, ih 0 hk, add_zero, ← List.replicate_succ]
      congr 1
      have hreq : m + 1 + r = m + k := by omega
      rw [hreq, Nat.add_div_right m hk]

/-- Integer division by any positive constant `k ≥ 1` is computable in linear time and space on
unary-encoded natural numbers. -/
theorem computableInO_unary_div_const {k : ℕ} (hk : 1 ≤ k) :
    ComputableInO (fun m : ℕ => m / k) encUnary encUnary (fun m => m) (fun m => m) :=
  (ComputableInO.of_transducer (divConstUnaryT k hk) fun m => by
    have h := (divConstUnaryT_run k hk m 0 hk).symm
    simpa only [add_zero, encUnary_apply, divConstUnaryT] using h).mono_le
    (fun m => by simp [encUnary_apply])
    (fun m => by simp only [encUnary_apply, List.length_replicate]; exact Nat.div_le_self m k)

/-- Integer division by any positive constant `k ≥ 1` is computable in polynomial time on
unary-encoded natural numbers. -/
theorem computableInPolyTime_unary_div_const {k : ℕ} (hk : 1 ≤ k) :
    ComputableInPolyTime (fun m : ℕ => m / k) encUnary encUnary :=
  (computableInO_unary_div_const hk).computableInPolyTime
    (PolyBounded.self.mono fun m => by simp [encUnary_apply])
    (PolyBounded.self.mono fun m => by simp [encUnary_apply])

/-! ### Integer `q`-th roots (`natRoot`) and `Nat.clog 2` -/

/-- The integer `q`-th root `⌊n ^ (1 / q)⌋`, defined as the greatest `j ≤ n` with `j ^ q ≤ n`. -/
@[expose] def natRoot (q n : ℕ) : ℕ :=
  Nat.findGreatest (fun j => j ^ q ≤ n) n

/-- For `q ≥ 1`, `(natRoot q n) ^ q ≤ n`. -/
theorem natRoot_pow_le {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : natRoot q n ^ q ≤ n :=
  Nat.findGreatest_spec (P := fun j => j ^ q ≤ n) (Nat.zero_le n)
    (by simp [Nat.zero_pow (by omega : 0 < q)])

/-- For `q ≥ 1`, `n < (natRoot q n + 1) ^ q`. -/
theorem lt_succ_natRoot_pow {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : n < (natRoot q n + 1) ^ q := by
  by_contra h
  push Not at h
  have hle : natRoot q n + 1 ≤ n := (Nat.le_self_pow (by omega) _).trans h
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle h

/-- If `q ≥ 1` and `R ^ q ≤ n`, then `R ≤ natRoot q n`. -/
theorem le_natRoot_of_pow_le {q R n : ℕ} (hq : 1 ≤ q) (h : R ^ q ≤ n) : R ≤ natRoot q n := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · exact Nat.zero_le _
  exact Nat.le_findGreatest ((Nat.le_self_pow (by omega) _).trans h) h

/-- For every `q` and `n`, `natRoot q n ≤ n`. -/
theorem natRoot_le_self (q n : ℕ) : natRoot q n ≤ n :=
  Nat.findGreatest_le n

/-- For `q ≥ 1`, `natRoot q (m ^ q) = m`. -/
theorem natRoot_pow {q : ℕ} (hq : 1 ≤ q) (m : ℕ) : natRoot q (m ^ q) = m := by
  apply le_antisymm
  · by_contra h
    push Not at h
    have h1 : m + 1 ≤ natRoot q (m ^ q) := h
    have h2 : (m + 1) ^ q ≤ natRoot q (m ^ q) ^ q := Nat.pow_le_pow_left h1 q
    have h3 := natRoot_pow_le hq (m ^ q)
    have h4 : m ^ q < (m + 1) ^ q := Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega)
    omega
  · exact le_natRoot_of_pow_le hq le_rfl

/-- For `q ≥ 1`, `natRoot q` is monotone. -/
theorem natRoot_mono {q : ℕ} (hq : 1 ≤ q) : Monotone (natRoot q) := fun a _ hab =>
  le_natRoot_of_pow_le hq ((natRoot_pow_le hq a).trans hab)

/-- If `1 / q ≤ ε` and `n ≥ 1`, then `natRoot q n ≤ ⌊n ^ ε⌋`. -/
theorem natRoot_le_floor_rpow {q n : ℕ} {ε : ℝ} (hq : 1 ≤ q) (hε : (1 : ℝ) / q ≤ ε)
    (hn : 1 ≤ n) : natRoot q n ≤ Nat.floor ((n : ℝ) ^ ε) := by
  rw [Nat.le_floor_iff (by positivity)]
  have hr : ((natRoot q n : ℝ) ^ q) ≤ n := by exact_mod_cast natRoot_pow_le hq n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : q ≠ 0 := by omega
  calc (natRoot q n : ℝ)
      = ((natRoot q n : ℝ) ^ q) ^ ((q : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (by positivity) hq0).symm
    _ ≤ (n : ℝ) ^ ((q : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hr (by positivity)
    _ ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hn1 (by simpa [one_div] using hε)

/-- `natRoot q` is computable in polynomial time on unary-encoded natural numbers. -/
@[fun_prop]
theorem computableInPolyTime_natRoot (q : ℕ) :
    ComputableInPolyTime (natRoot q) encUnary encUnary := by
  unfold natRoot
  fun_prop

private theorem clog_two_eq (n : ℕ) :
    Nat.clog 2 n = if n ≤ 1 then 0 else Nat.log 2 (n - 1) + 1 := by
  rcases le_or_gt n 1 with hn | hn
  · interval_cases n <;> simp
  · rw [ite_eq_right (by omega : ¬ n ≤ 1)]
    have hlt : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
    have hgt : n - 1 < 2 ^ (Nat.log 2 (n - 1) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    apply le_antisymm
    · exact Nat.clog_le_of_le_pow (by omega)
    · by_contra h
      push Not at h
      have h1 : Nat.clog 2 n ≤ Nat.log 2 (n - 1) := by omega
      have h2 := (Nat.le_pow_clog one_lt_two n).trans (Nat.pow_le_pow_right two_pos h1)
      omega

/-- `Nat.clog 2` is computable in polynomial time on unary-encoded natural numbers. -/
@[fun_prop]
theorem computableInPolyTime_clog2 :
    ComputableInPolyTime (fun n : ℕ => Nat.clog 2 n) encUnary encUnary := by
  have heq : (fun n : ℕ => Nat.clog 2 n) = fun n => if n ≤ 1 then 0 else Nat.log 2 (n - 1) + 1 :=
    funext clog_two_eq
  rw [heq]
  have hlog : ComputableInPolyTime (fun n : ℕ => Nat.log 2 (n - 1)) encUnary encUnary :=
    ComputableInPolyTime.binary_log_two.comp
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_sub' (.id' (encIn := encUnary)) (.const 1)))
  have hcond : ComputableInPolyTime (fun n : ℕ => decide (n ≤ 1)) encUnary encBool := by fun_prop
  exact (ComputableInPolyTime.ite hcond (.const 0)
    (ComputableInPolyTime.unary_add' hlog (.const 1))).of_enc_eq fun n => by
      by_cases h : n ≤ 1 <;> simp [h]

end Cslib.Turing.MultiTapeTM
