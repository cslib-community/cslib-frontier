/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.TransparentProgram.Basic
public import CslibFrontier.Computability.Catalytic.TransparentProgram.BooleanFormula
public import CslibFrontier.Computability.Catalytic.TransparentProgram.StackMachine
public import CslibFrontier.Computability.Catalytic.TransparentProgram.ZModBitwise
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Relation.RelatesWithinSteps
import CslibFrontier.Tactic.NatLog

/-!
# Transparent Catalytic Register Programs and Exact `ZMod (2 ^ m)` Directed Reachability

Umbrella module re-exporting the four algebraic and stack-machine submodules of the Buhrman, Cleve,
Koucký, Loff, and Speelman [BuhrmanCleveKouckyLoffSpeelman2014] transparent register-program layer
together with prime-free exact `ZMod (2 ^ m)` directed graph reachability:

* `CslibFrontier.Computability.Catalytic.TransparentProgram.Basic`: reversible transparent register
  programs (`TransparentStep`, `TransparentProgram`), 8-step noncommutative commutator
  (`commutatorMul`), and uniform matrix-level repeated squaring (`matPowProgram`).
* `CslibFrontier.Computability.Catalytic.TransparentProgram.StackMachine`: iterative `O(d)`-bit
  stack machine (`MatPowFrame`, `matPowIterStep`, `matPowIterSteps`) and generic base-`B` stack
  encoding (`encodeStackBase`).
* `CslibFrontier.Computability.Catalytic.TransparentProgram.ZModBitwise`: LSB-first `ZMod (2 ^ m)`
  bit bijection (`ofBits`, `toBits`), single-bit-flip ripple-carry/borrow arithmetic (`rippleBit`,
  `rippleAddBit`, `rippleSubBit`, `addMulBits`), and 1-clean-carry-bit streaming extraction
  (`extractBit`, `extractBit_zmod_add`).
* `CslibFrontier.Computability.Catalytic.TransparentProgram.BooleanFormula`: uniform De Morgan
  formula compiler (`ofBooleanFormula`) over `ZMod 2`.
* **Prime-free exact `ZMod (2 ^ m)` directed reachability (defined below):** for `u v : Fin n`
  (hence `n ≥ 1`), `d := Nat.clog 2 n`, `m := reachBitWidth n = 2 * n * d + 1`, and
  `reflAdjMat adj`, `(reflAdjMat adj ^ (2 ^ d)) u v < 2 ^ m` in `ℕ`, so non-vanishing in
  `ZMod (2 ^ m)` characterizes `Relation.ReflTransGen` exactly (`reflAdjMat_zmod_pow_ne_zero_iff`).

## Main definitions

* `Cslib.Catalytic.reflAdjMat`: reflexive `0/1` adjacency matrix over any semiring `R`.
* `Cslib.Catalytic.reachBitWidth`: bit width `2 * n * ⌈log₂ n⌉ + 1` preventing wraparound.

## Main results

* `Cslib.Catalytic.reflAdjMat_pow_le`, `Cslib.Catalytic.reflAdjMat_pow_two_clog_lt`: walk-count
  upper bounds for powers of `reflAdjMat`.
* `Cslib.Catalytic.reflAdjMat_zmod_pow_ne_zero_iff`: exact prime-free `ZMod (2 ^ m)` directed
  reachability characterization.

## References

* [M. Ben-Or and R. Cleve, *Computing Algebraic Formulas Using a Constant Number of Registers*,
  SIAM J. Comput. 21(1), pp. 54–58, 1992][BenOrCleve1992]
* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Catalytic

/-! ### Prime-free exact `ZMod (2 ^ m)` directed graph reachability -/

/-- Reflexive `0/1` adjacency matrix of `adj : Fin n → Fin n → Bool` over any semiring `R`. -/
@[expose] def reflAdjMat {n : ℕ} {R : Type*} [Zero R] [One R]
    (adj : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun u v => if u = v ∨ adj u v = true then 1 else 0

/-- Bit width `2 * n * ⌈log₂ n⌉ + 1` guaranteeing zero wraparound in `(reflAdjMat adj) ^ (2 ^ d)`
over `ZMod (2 ^ m)`. -/
@[expose] def reachBitWidth (n : ℕ) : ℕ :=
  2 * n * Nat.clog 2 n + 1

theorem reflAdjMat_pow_le {n : ℕ} (adj : Fin n → Fin n → Bool) :
    ∀ (L : ℕ) (_ : 1 ≤ L) (u v : Fin n),
      (reflAdjMat (R := ℕ) adj ^ L) u v ≤ n ^ (L - 1)
  | 0, hL, _, _ => absurd hL (by decide)
  | 1, _, u, v => by
    simp only [pow_one, reflAdjMat, Matrix.of_apply, Nat.sub_self, pow_zero]
    split_ifs <;> decide
  | L + 2, _, u, v => by
    rw [pow_succ, Matrix.mul_apply]
    calc ∑ w : Fin n, (reflAdjMat (R := ℕ) adj ^ (L + 1)) u w * reflAdjMat (R := ℕ) adj w v
        ≤ ∑ _w : Fin n, n ^ L * 1 := by
          refine Finset.sum_le_sum fun w _ => Nat.mul_le_mul
            (reflAdjMat_pow_le adj (L + 1) (by omega) u w) ?_
          simp only [reflAdjMat, Matrix.of_apply]
          split_ifs <;> decide
      _ = n ^ (L + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
            pow_succ']

theorem reflAdjMat_pow_two_clog_lt {n : ℕ} (adj : Fin n → Fin n → Bool)
    (u v : Fin n) :
    (reflAdjMat (R := ℕ) adj ^ (2 ^ Nat.clog 2 n)) u v < 2 ^ reachBitWidth n := by
  have hn : 1 ≤ n := u.pos
  have hLpos : 1 ≤ 2 ^ Nat.clog 2 n := Nat.one_le_pow _ _ (by decide)
  have hLle : 2 ^ Nat.clog 2 n ≤ 2 * n := by nat_log
  have hnle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  calc (reflAdjMat (R := ℕ) adj ^ (2 ^ Nat.clog 2 n)) u v
      ≤ n ^ (2 ^ Nat.clog 2 n - 1) := reflAdjMat_pow_le adj _ hLpos u v
    _ ≤ n ^ (2 * n) := Nat.pow_le_pow_right hn (by omega)
    _ ≤ (2 ^ Nat.clog 2 n) ^ (2 * n) := Nat.pow_le_pow_left hnle (2 * n)
    _ = 2 ^ (2 * n * Nat.clog 2 n) := by rw [← pow_mul, mul_comm]
    _ < 2 ^ reachBitWidth n := by
        simp only [reachBitWidth]
        exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

private theorem reflAdjMat_pow_pos_iff_relatesWithinSteps {n : ℕ} (adj : Fin n → Fin n → Bool) :
    ∀ (L : ℕ) (u v : Fin n),
      0 < (reflAdjMat (R := ℕ) adj ^ L) u v ↔
        Relation.RelatesWithinSteps (fun a b => adj a b = true) u v L
  | 0, u, v => by
    simp only [pow_zero, Matrix.one_apply]
    constructor
    · intro h
      split_ifs at h with heq
      · subst heq
        exact .refl _
      · exact absurd h (by decide)
    · intro h
      have heq : u = v := by simpa using h
      subst heq
      simp
  | L + 1, u, v => by
    rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),
      Relation.RelatesWithinSteps.succ_iff]
    constructor
    · rintro ⟨w, _, hpos⟩
      have h1 : 0 < (reflAdjMat (R := ℕ) adj ^ L) u w := Nat.pos_of_mul_pos_right hpos
      have h2 : 0 < reflAdjMat (R := ℕ) adj w v := Nat.pos_of_mul_pos_left hpos
      refine ⟨w, (reflAdjMat_pow_pos_iff_relatesWithinSteps adj L u w).mp h1, ?_⟩
      simp only [reflAdjMat, Matrix.of_apply] at h2
      split_ifs at h2 with hedge
      · exact hedge.elim (fun h => h ▸ .refl) fun h => .single h
      · exact absurd h2 (by decide)
    · rintro ⟨w, hw1, hw2⟩
      refine ⟨w, Finset.mem_univ w, Nat.mul_pos
        ((reflAdjMat_pow_pos_iff_relatesWithinSteps adj L u w).mpr hw1) ?_⟩
      cases hw2 with
      | refl => simp [reflAdjMat]
      | single h => simp [reflAdjMat, h]

private theorem map_reflAdjMat_pow {n m : ℕ} (adj : Fin n → Fin n → Bool) :
    ∀ (L : ℕ) (u v : Fin n),
      (reflAdjMat (R := ZMod m) adj ^ L) u v =
        ((reflAdjMat (R := ℕ) adj ^ L) u v : ZMod m)
  | 0, u, v => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | L + 1, u, v => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_reflAdjMat_pow adj L u w, Nat.cast_mul]
    congr 1
    simp only [reflAdjMat, Matrix.of_apply]
    split_ifs <;> simp

/-- **Exact prime-free `ZMod (2 ^ m)` directed reachability**: for `s t : Fin n` (hence
`n ≥ 1`), `d = ⌈log₂ n⌉`, and `m = 2 * n * d + 1`, entry `(s, t)` of `(reflAdjMat adj) ^ (2 ^ d)`
over `ZMod (2 ^ m)` is nonzero iff `t` is reachable from `s` in `adj`. -/
theorem reflAdjMat_zmod_pow_ne_zero_iff {n : ℕ} (adj : Fin n → Fin n → Bool)
    (s t : Fin n) :
    (reflAdjMat (R := ZMod (2 ^ reachBitWidth n)) adj ^ (2 ^ Nat.clog 2 n)) s t ≠ 0 ↔
      Relation.ReflTransGen (fun a b => adj a b = true) s t := by
  rw [map_reflAdjMat_pow, Ne, ZMod.natCast_eq_zero_iff]
  have hlt := reflAdjMat_pow_two_clog_lt adj s t
  have hiff : ¬ 2 ^ reachBitWidth n ∣ (reflAdjMat (R := ℕ) adj ^ (2 ^ Nat.clog 2 n)) s t ↔
      0 < (reflAdjMat (R := ℕ) adj ^ (2 ^ Nat.clog 2 n)) s t := by
    constructor
    · intro hnd
      exact Nat.pos_of_ne_zero fun h0 => hnd (h0 ▸ dvd_zero _)
    · intro hpos hdvd
      exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hlt)
  rw [hiff, reflAdjMat_pow_pos_iff_relatesWithinSteps]
  have hr := Relation.reflTransGen_iff_relatesWithinSteps_two_pow_clog
    (r := fun a b : Fin n => adj a b = true) (a := s) (b := t)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hr
  exact hr.symm

end Cslib.Catalytic
