/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Padding.Language
public import CslibFrontier.Computability.Complexity.Classes.Padding.NondeterministicPolynomial
public import CslibFrontier.Computability.Complexity.Classes.Time
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import Mathlib.Tactic.Linarith

/-!
# Polynomial padding into nondeterministic exponential and subexponential time

If `A` is in `NTIME (2 ^ (n ^ k))` with `1 ≤ k`, then for any `t ≥ 1` its polynomially padded
language with exponent `t * (k + 1)` (`Cslib.Complexity.polynomialPadded`) lies in
`NTIME (2 ^ Nat.nthRoot t n)` (`Cslib.Complexity.polynomialPadded_mem_NTIME_two_pow_nthRoot`):
on a word `x`, decode `y = undelimit x`, test the padding in quadratic time, then guess a
certificate for `y` of length `2 ^ (|y| ^ k + O(1))`, which is bounded by a constant times
`2 ^ (Nat.nthRoot t |x| / 2)` once `|x| ≥ (|y| + 1) ^ (t * (k + 1))`. Specializing to `t = 1`
recovers padding into `NTIME (2 ^ n)` (`Cslib.Complexity.polynomialPadded_mem_NTIME_two_pow`).

## Main results

* `Cslib.Complexity.polynomialPadded_mem_NTIME_two_pow_nthRoot`: padding into
  `NTIME (2 ^ Nat.nthRoot t n)`.
* `Cslib.Complexity.polynomialPadded_mem_NTIME_two_pow`: padding into `NTIME (2 ^ n)`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Filter

/-- **Padding into nondeterministic time `2 ^ Nat.nthRoot t n`.** If `A` is in nondeterministic
time `O(2 ^ (n ^ k))`, with `1 ≤ k` and `1 ≤ t`, then its padded language with exponent
`t * (k + 1)` lies in `NTIME encBits (fun n => 2 ^ Nat.nthRoot t n)`. -/
theorem polynomialPadded_mem_NTIME_two_pow_nthRoot {A : Set (List Bool)} {k t : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hA : A ∈ NTIME encBits (fun n => 2 ^ n ^ k)) :
    polynomialPadded A (t * (k + 1)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) := by
  classical
  set e : ℕ := t * (k + 1)
  obtain ⟨V, c, hV, hc⟩ := exists_verifier_of_mem_NTIME hA
  let guard (x : List Bool) : Bool := decide (((undelimit x).length + 1) ^ e ≤ x.length)
  let ex (x : List Bool) : ℕ := (undelimit x).length ^ k + (c + 1)
  let ℓ (x : List Bool) : ℕ := if guard x then 2 ^ ex x else 0
  let V' (p : List Bool × List Bool) : Bool := if guard p.1 then V (undelimit p.1, p.2) else false
  have hL (m : ℕ) : c * 2 ^ m ^ k + c ≤ 2 ^ (m ^ k + (c + 1)) := by
    have hc' : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
    have h1 : 1 ≤ 2 ^ m ^ k := Nat.one_le_two_pow
    rw [pow_add, pow_succ]
    nlinarith
  have he_eq : e = (e - 1) + 1 := Nat.eq_add_of_sub_eq (Nat.mul_pos ht (by omega)) rfl
  rw [show polynomialPadded A e = {x | ∃ w : List Bool, w.length = ℓ x ∧ V' (x, w) = true} by
    rw [he_eq]
    simpa only [← he_eq] using polynomialPadded_eq_setOf_exists (k := e - 1)
      (t := fun n => 2 ^ n ^ k) (Lc := fun m => 2 ^ (m ^ k + (c + 1))) hc hL]
  obtain ⟨d₀, _, hexDeg⟩ := (show ComputableInPolyTime ex encBits encUnary by
    simp only [ex]
    fun_prop).exists_degree
  let dex : ℕ := d₀ + 2
  have hpow_d (x : List Bool) : (x.length + 1) ^ d₀ ≤ (x.length + 1) ^ dex :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ 2)
  have hexp : ComputableInO (fun x => 2 ^ ex x) encBits encUnary
      (fun x => (x.length + 1) ^ dex + 4 ^ ex x) (fun x => (x.length + 1) ^ dex + 2 ^ ex x) :=
    (ComputableInO.unary_two_pow.comp hexDeg.inO).mono_le
      (fun x => Nat.add_le_add (hpow_d x) (by
        rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]
        exact Nat.mul_le_mul_right _ (ex x).lt_two_pow_self))
      (fun x => Nat.add_le_add_right (hpow_d x) _)
  have hguard := computableInO_polynomialPaddingGuard e
  have hℓ := hguard.ite hexp (ComputableInO.const (encIn := encBits) (encMid := encUnary) 0)
  have hV' := (hguard.comp (ComputableInO.fst encBits encBits)).ite
    (hV.comp ((ComputableInO.undelimit.comp (ComputableInO.fst encBits encBits)).prod
      (ComputableInO.snd encBits encBits)))
    (ComputableInO.const (encIn := encProd encBits encBits) (encMid := encBool) false)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (Nat.eventually_mul_pow_le_two_pow_nthRoot (by omega : 0 < t) 15 dex)
  let CQ : ℕ := max 1 (15 * (N₀ + 1) ^ dex)
  refine setOf_exists_mem_NTIME (ℓ := ℓ) (V := V') hℓ hV'
    (C := CQ + 5 * 4 ^ (c + 1)) fun x w hw => ?_
  simp only [Function.comp_apply, encBits_apply, length_encProd] at hw ⊢
  set n := x.length with hn
  set m := (undelimit x).length with hm
  have hmn : m ≤ n := length_undelimit_le x
  have hpow2 : (n + 1) ^ 2 ≤ (n + 1) ^ dex :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_left 2 d₀)
  have hQ : (n + 1) ^ dex + 14 * (n + 1) ^ 2 ≤ CQ * 2 ^ Nat.nthRoot t n + CQ := by
    have hCQ : 15 * (n + 1) ^ dex ≤ CQ * 2 ^ Nat.nthRoot t n + CQ := by
      rcases le_or_gt N₀ n with hle | hlt
      · exact ((hN₀ n hle).trans (Nat.le_mul_of_pos_left _ (le_max_left 1 _))).trans
          (Nat.le_add_right _ _)
      · exact ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) dex)).trans
          (le_max_right 1 _)).trans (Nat.le_add_left _ _)
    nlinarith
  have hCQle : CQ ≤ CQ + 5 * 4 ^ (c + 1) := Nat.le_add_right _ _
  by_cases hg : (m + 1) ^ e ≤ n
  · simp only [ℓ, guard, ← hn, ← hm, decide_eq_true_eq, hg, ↓reduceIte] at hw ⊢
    have hmk : 2 * m ^ k ≤ Nat.nthRoot t n := by
      have hroot_ge : (m + 1) ^ (k + 1) ≤ Nat.nthRoot t n :=
        (Nat.le_nthRoot_iff (by omega)).2 (by rwa [← pow_mul, mul_comm (k + 1) t])
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · simp [h0, Nat.zero_pow (by omega : 0 < k)]
      · calc 2 * m ^ k ≤ (m + 1) * (m + 1) ^ k :=
              Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) k)
          _ = (m + 1) ^ (k + 1) := (pow_succ' _ _).symm
          _ ≤ Nat.nthRoot t n := hroot_ge
    have h4e : 4 ^ ex x ≤ 4 ^ (c + 1) * 2 ^ Nat.nthRoot t n := by
      change 4 ^ (m ^ k + (c + 1)) ≤ _
      have h4_eq : 4 ^ m ^ k = 2 ^ (2 * m ^ k) := by
        rw [pow_mul]
        norm_num
      rw [pow_add, Nat.mul_comm, h4_eq]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hmk)
    have h2le4 : 2 ^ ex x ≤ 4 ^ ex x := Nat.pow_le_pow_left (by decide) _
    have hpoly :
        n + (n + 1) ^ 2 + (2 * n + 1 + (n + 1) ^ 2 + (2 * n + 1 + n + (2 * n + 1) + (2 * m + 1))) ≤
          14 * (n + 1) ^ 2 := by nlinarith
    rw [hw]
    calc n + ((n + 1) ^ 2 + ((n + 1) ^ dex + 4 ^ ex x)) +
          (2 * n + 1 + 2 ^ ex x + (n + 1) ^ 2 +
            (2 * n + 1 + 2 ^ ex x + n + (2 * n + 1 + 2 ^ ex x) + (2 * m + 1 + 2 ^ ex x)))
        ≤ (n + 1) ^ dex + 14 * (n + 1) ^ 2 + 5 * 4 ^ ex x := by omega
      _ ≤ (CQ * 2 ^ Nat.nthRoot t n + CQ) + 5 * (4 ^ (c + 1) * 2 ^ Nat.nthRoot t n) :=
          Nat.add_le_add hQ (Nat.mul_le_mul_left 5 h4e)
      _ ≤ (CQ + 5 * 4 ^ (c + 1)) * 2 ^ Nat.nthRoot t n + (CQ + 5 * 4 ^ (c + 1)) := by
          rw [add_mul CQ, Nat.mul_assoc]
          omega
  · simp only [ℓ, guard, ← hn, ← hm, decide_eq_true_eq, hg, ↓reduceIte] at hw ⊢
    rw [hw]
    have hpoly : n + ((n + 1) ^ 2 + n) + (2 * n + 1 + 0 + (n + 1) ^ 2 + (2 * n + 1 + 0)) ≤
        14 * (n + 1) ^ 2 := by nlinarith
    exact hpoly.trans <| ((Nat.le_add_left _ _).trans hQ).trans <|
      Nat.add_le_add (Nat.mul_le_mul_right _ hCQle) hCQle

/-- **Padding into nondeterministic time `2 ^ n`.** If `A` is in nondeterministic time
`O(2 ^ (n ^ k))`, with `1 ≤ k`, then its padded language with exponent `k + 1` is in
nondeterministic time `O(2 ^ n)`. Specializes `polynomialPadded_mem_NTIME_two_pow_nthRoot` to
`t = 1`. -/
theorem polynomialPadded_mem_NTIME_two_pow {A : Set (List Bool)} {k : ℕ} (hk : 1 ≤ k)
    (hA : A ∈ NTIME encBits (fun n => 2 ^ n ^ k)) :
    polynomialPadded A (k + 1) ∈ NTIME encBits (fun n => 2 ^ n) := by
  have h := polynomialPadded_mem_NTIME_two_pow_nthRoot hk le_rfl hA
  rw [one_mul] at h
  exact NTIME_mono (fun n => Nat.pow_le_pow_right (by norm_num) (by simp)) h

end Cslib.Complexity
