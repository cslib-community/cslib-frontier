/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Clause
import CslibFrontier.Foundations.Data.Nat.PowClog

/-!
# The size of the clause indices and variables of the quasilinear formula

The clause indices and the variables of the quasilinear formula are written with
`Layout.addressBits` and `Layout.variableBits` bits. Every quantity of the layout is the number of
records `N = 2 ^ τ` times a polynomial in the number `τ` of bits of a time, so the formula has
`O(N τ ^ 3)` clauses and variables. With `τ = n + κ + 1`, as for a machine running in time
`O(2 ^ n)`, both numbers of bits are `n + O (log n)`.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.exists_two_pow_addressBits_le`,
  `Layout.exists_two_pow_variableBits_le`: there are `O(N τ ^ 3)` clause indices and variables.
* `Cslib.Complexity.CookLevin.Quasilinear.Layout.exists_addressBits_le`: the clause indices
  take `n + 5 log (n + 2) + c` bits.
* `Cslib.Complexity.CookLevin.Quasilinear.Layout.exists_variableBits_le`: the variables take
  `n + 5 log (n + 2) + c` bits.
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Cslib.BitonicSort

/-- The number of layers of the sorting network on `2 ^ τ` positions is at most `(τ + 1) ^ 2`. -/
private theorem schedule_length_le (τ : ℕ) : (schedule τ).length ≤ (τ + 1) ^ 2 := by
  induction τ with
  | zero => simp [schedule]
  | succ τ ih =>
    rw [schedule_succ, List.length_append]
    have h : (mergeLayers (τ + 1) (τ + 1)).length = τ + 1 := by simp [mergeLayers]
    rw [h]
    linarith

/-- A number below `2 ^ n * (D * (n + 2) ^ d)` takes `n + d log (n + 2) + D + d` bits. -/
private theorem clog_le_of_le_mul (D d n x : ℕ) (h : x ≤ 2 ^ n * (D * (n + 2) ^ d)) :
    Nat.clog 2 x ≤ n + d * Nat.log 2 (n + 2) + (D + d) := by
  have h1 : D < 2 ^ D := Nat.lt_two_pow_self
  have h2 : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h3 : (n + 2) ^ d ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ d := Nat.pow_le_pow_left h2.le d
  have h4 : x ≤ 2 ^ (n + d * Nat.log 2 (n + 2) + (D + d)) := by
    calc x ≤ 2 ^ n * (D * (n + 2) ^ d) := h
      _ ≤ 2 ^ n * (2 ^ D * (2 ^ (Nat.log 2 (n + 2) + 1)) ^ d) :=
        Nat.mul_le_mul le_rfl (Nat.mul_le_mul h1.le h3)
      _ = 2 ^ (n + D + (Nat.log 2 (n + 2) + 1) * d) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num)
        (by linarith)
  exact Nat.clog_le_of_le_pow h4

namespace Layout

/-- Every clause index fits in `addressBits` bits. -/
theorem le_two_pow_addressBits (Λ : Layout) (R : ℕ) :
    4 * Λ.count .switch + 28 * Λ.MAXI * Λ.G R ≤ 2 ^ Λ.addressBits R :=
  Nat.le_pow_clog (by norm_num) _

/-- Every variable fits in `variableBits` bits. -/
theorem lt_two_pow_variableBits (Λ : Layout) (R : ℕ) :
    Λ.AUX + 7 * Λ.MAXI * Λ.A R < 2 ^ Λ.variableBits R :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by norm_num) _)

/-- A common bound on the parameters of a layout that grow with the number `τ` of bits of a time. -/
private def lin (Λ : Layout) : ℕ := (Λ.S + 8 * Λ.k + 10) * Λ.τ

/-- The number of bits of a time, of a position, of a finite part without work tapes and of a sorted
record are at most `lin`. -/
private theorem le_lin (Λ : Layout) :
    Λ.τ + 1 ≤ Λ.lin ∧ Λ.W ≤ Λ.lin ∧ Λ.C ≤ Λ.lin ∧ Λ.P + 1 ≤ Λ.lin := by
  have h1 : 10 * Λ.τ ≤ Λ.lin := Nat.mul_le_mul_right _ (by omega)
  have h2 : Λ.S + 8 * Λ.k + 10 ≤ Λ.lin := Nat.le_mul_of_pos_right _ (Nat.le_add_left 1 Λ.κ)
  have hτ : 1 ≤ Λ.τ := Nat.le_add_left 1 Λ.κ
  have hW : Λ.W = Λ.τ + 2 := rfl
  have hC : Λ.C = Λ.S + 8 + 8 * Λ.k := rfl
  have hP : Λ.P = Λ.τ + Λ.W + 4 := rfl
  omega

/-- The bound `lin` is positive. -/
private theorem lin_pos (Λ : Layout) : 0 < Λ.lin := by
  have := Λ.le_lin.1
  omega

/-- The sorting networks have at most `lin ^ 2` layers. -/
private theorem L_le_lin_sq (Λ : Layout) : Λ.L ≤ Λ.lin ^ 2 :=
  (schedule_length_le Λ.τ).trans (Nat.pow_le_pow_left Λ.le_lin.1 2)

/-- The variables below the fresh ones number `O(N lin ^ 3)`. -/
private theorem AUX_le (Λ : Layout) : Λ.AUX ≤ Λ.N * Λ.lin ^ 3 * (24 * (Λ.k + 1)) := by
  obtain ⟨-, hW, hC, hP⟩ := Λ.le_lin
  have hq := Λ.lin_pos
  have hq2 : 1 ≤ Λ.lin ^ 2 := Nat.one_le_pow _ _ hq
  have hN : 0 < Λ.N := by have := Λ.two_le_N; omega
  have hRB : Λ.RB ≤ (Λ.k + 1) * Λ.lin := by
    have h := Nat.mul_le_mul_left Λ.k hW
    change Λ.C + Λ.k * Λ.W ≤ _
    linarith
  have hkL : Λ.k * Λ.L + 1 ≤ (Λ.k + 1) * Λ.lin ^ 2 := by
    have h := Nat.mul_le_mul_left Λ.k Λ.L_le_lin_sq
    linarith
  have hinner : Λ.inner ≤ Λ.N * (2 * (Λ.k + 1) * Λ.lin ^ 3) := by
    have h : Λ.inner ≤ Λ.N * ((Λ.k + 1) * Λ.lin) + ((Λ.k + 1) * Λ.lin ^ 2) * Λ.N * Λ.lin := by
      change Λ.N * Λ.RB + (Λ.k * Λ.L + 1) * Λ.N * (Λ.P + 1) ≤ _
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hRB)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hkL) hP)
    linarith [Nat.mul_le_mul_left (Λ.N * (Λ.k + 1)) (Nat.le_self_pow three_ne_zero Λ.lin)]
  have hpos : 0 < Λ.N * ((Λ.k + 1) * Λ.lin ^ 3) :=
    Nat.mul_pos hN (Nat.mul_pos (by omega) (Nat.pow_pos hq))
  change 8 * Λ.inner + 8 ≤ _
  linarith

/-- A constraint has `O(lin)` fresh variables. -/
private theorem A_le (Λ : Layout) (R : ℕ) : Λ.A R ≤ (2 * Λ.k + 5 * R + 50) * Λ.lin := by
  obtain ⟨hτ, hW, hC, -⟩ := Λ.le_lin
  have hS : Λ.S ≤ Λ.lin := le_trans (by unfold C; omega) hC
  have h1 := Nat.mul_le_mul_left Λ.k hW
  have h2 := Nat.mul_le_mul_right R hC
  have h3 : R ≤ R * Λ.lin := Nat.le_mul_of_pos_right R Λ.lin_pos
  change 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
    5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 ≤ _
  linarith

/-- The switches have `O(N lin ^ 3)` clause indices. -/
private theorem four_mul_count_switch_le (Λ : Layout) :
    4 * Λ.count .switch ≤ Λ.N * Λ.lin ^ 3 * (4 * Λ.k) := by
  have h : Λ.L * Λ.P ≤ Λ.lin ^ 2 * Λ.lin :=
    Nat.mul_le_mul Λ.L_le_lin_sq (by have := Λ.le_lin.2.2.2; omega)
  calc 4 * Λ.count .switch = 4 * Λ.k * Λ.N * (Λ.L * Λ.P) := by
        change 4 * (Λ.k * Λ.L * Λ.N * Λ.P) = _; ring
    _ ≤ 4 * Λ.k * Λ.N * (Λ.lin ^ 2 * Λ.lin) := Nat.mul_le_mul_left _ h
    _ = Λ.N * Λ.lin ^ 3 * (4 * Λ.k) := by ring

/-- Both counted quantities are at most a constant times `N * τ ^ 3`. -/
private theorem exists_card_bound (k S R : ℕ) : ∃ c : ℕ, ∀ κ : ℕ,
    4 * (Layout.mk k S κ).count .switch + 28 * (Layout.mk k S κ).MAXI * (Layout.mk k S κ).G R ≤
        c * (Layout.mk k S κ).N * (Layout.mk k S κ).τ ^ 3 ∧
      (Layout.mk k S κ).AUX + 7 * (Layout.mk k S κ).MAXI * (Layout.mk k S κ).A R + 1 ≤
        c * (Layout.mk k S κ).N * (Layout.mk k S κ).τ ^ 3 := by
  refine ⟨(S + 8 * k + 10) ^ 3 * (4 * k + 28 * (k + 1) * (2 * k + 5 * R + 58) + 24 * (k + 1) +
    7 * (k + 1) * (2 * k + 5 * R + 50) + 1), fun κ => ?_⟩
  set Λ : Layout := Layout.mk k S κ with hΛ
  have hA : Λ.A R ≤ (2 * k + 5 * R + 50) * Λ.lin := Λ.A_le R
  have hG : Λ.G R ≤ (2 * k + 5 * R + 58) * Λ.lin := by
    have := Λ.lin_pos
    change Λ.A R + 8 ≤ _
    linarith
  have hqq : Λ.lin * Λ.N ≤ Λ.N * Λ.lin ^ 3 := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_self_pow three_ne_zero Λ.lin)
  have hbl : ∀ a b : ℕ, b ≤ a * Λ.lin → Λ.MAXI * b ≤ Λ.N * Λ.lin ^ 3 * ((k + 1) * a) :=
      fun a b hb => by
    calc Λ.MAXI * b ≤ Λ.N * (k + 1) * (a * Λ.lin) := Nat.mul_le_mul_left _ hb
      _ = Λ.lin * Λ.N * ((k + 1) * a) := by ring
      _ ≤ Λ.N * Λ.lin ^ 3 * ((k + 1) * a) := Nat.mul_le_mul_right _ hqq
  have hfin : ∀ c : ℕ, Λ.N * Λ.lin ^ 3 * c = (S + 8 * k + 10) ^ 3 * c * Λ.N * Λ.τ ^ 3 := fun c => by
    change Λ.N * ((S + 8 * k + 10) * Λ.τ) ^ 3 * c = _
    ring
  have hpos : 0 < Λ.N * Λ.lin ^ 3 :=
    Nat.mul_pos (by have := Λ.two_le_N; omega) (Nat.pow_pos Λ.lin_pos)
  have hAUX : Λ.AUX ≤ Λ.N * Λ.lin ^ 3 * (24 * (k + 1)) := Λ.AUX_le
  have hsw : 4 * Λ.count .switch ≤ Λ.N * Λ.lin ^ 3 * (4 * k) := Λ.four_mul_count_switch_le
  constructor
  · rw [← hfin]
    calc 4 * Λ.count .switch + 28 * Λ.MAXI * Λ.G R
        ≤ Λ.N * Λ.lin ^ 3 * (4 * k) +
            28 * (Λ.N * Λ.lin ^ 3 * ((k + 1) * (2 * k + 5 * R + 58))) := by
          rw [Nat.mul_assoc 28]; exact Nat.add_le_add hsw (Nat.mul_le_mul_left _ (hbl _ _ hG))
      _ = Λ.N * Λ.lin ^ 3 * (4 * k + 28 * (k + 1) * (2 * k + 5 * R + 58)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · rw [← hfin]
    have h7 : 7 * Λ.MAXI * Λ.A R ≤ 7 * (Λ.N * Λ.lin ^ 3 * ((k + 1) * (2 * k + 5 * R + 50))) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hbl _ _ hA)
    calc Λ.AUX + 7 * Λ.MAXI * Λ.A R + 1
        ≤ Λ.N * Λ.lin ^ 3 * (24 * (k + 1)) +
            7 * (Λ.N * Λ.lin ^ 3 * ((k + 1) * (2 * k + 5 * R + 50))) + Λ.N * Λ.lin ^ 3 * 1 := by
          omega
      _ = Λ.N * Λ.lin ^ 3 * (24 * (k + 1) + 7 * (k + 1) * (2 * k + 5 * R + 50) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- **There are `O(N τ ^ 3)` clause indices**, with a constant depending on the machine only. -/
theorem exists_two_pow_addressBits_le (k S R : ℕ) : ∃ c : ℕ, ∀ κ : ℕ,
    2 ^ (Layout.mk k S κ).addressBits R ≤ c * (Layout.mk k S κ).N * (Layout.mk k S κ).τ ^ 3 := by
  obtain ⟨c, hc⟩ := exists_card_bound k S R
  refine ⟨2 * c, fun κ => ?_⟩
  have hN := (Layout.mk k S κ).two_le_N
  have h : 1 < 4 * (Layout.mk k S κ).count .switch +
      28 * (Layout.mk k S κ).MAXI * (Layout.mk k S κ).G R := by
    have hM : (Layout.mk k S κ).N * 1 ≤ (Layout.mk k S κ).MAXI := Nat.mul_le_mul_left _ (by omega)
    have hG : 8 ≤ (Layout.mk k S κ).G R := Nat.le_add_left _ _
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 28 hM) hG
    omega
  refine (Nat.pow_clog_lt_mul one_lt_two (Nat.ne_zero_of_lt h)).le.trans
    ((Nat.mul_le_mul_left 2 (hc κ).1).trans (le_of_eq ?_))
  ring

/-- **The variables fit in `O(N τ ^ 3)` numbers**, with a constant depending on the machine only. -/
theorem exists_two_pow_variableBits_le (k S R : ℕ) : ∃ c : ℕ, ∀ κ : ℕ,
    2 ^ (Layout.mk k S κ).variableBits R ≤ c * (Layout.mk k S κ).N * (Layout.mk k S κ).τ ^ 3 := by
  obtain ⟨c, hc⟩ := exists_card_bound k S R
  refine ⟨2 * c, fun κ => ?_⟩
  have h : 1 < (Layout.mk k S κ).AUX +
      7 * (Layout.mk k S κ).MAXI * (Layout.mk k S κ).A R + 1 := by
    unfold AUX; omega
  refine (Nat.pow_clog_lt_mul one_lt_two (Nat.ne_zero_of_lt h)).le.trans
    ((Nat.mul_le_mul_left 2 (hc κ).2).trans (le_of_eq ?_))
  ring

/-- With `τ = n + κ + 1`, a quantity at most a constant times `N * τ ^ 3` is at most `2 ^ n` times a
constant times `(n + 2) ^ 5`. -/
private theorem le_two_pow_mul_of_le {k S κ n c x : ℕ}
    (h : x ≤ c * (Layout.mk k S (n + κ)).N * (Layout.mk k S (n + κ)).τ ^ 3) :
    x ≤ 2 ^ n * (c * 2 ^ (κ + 1) * (κ + 1) ^ 3 * (n + 2) ^ 5) := by
  have hτ : n + κ + 1 ≤ (κ + 1) * (n + 2) := by
    have h1 : (κ + 1) * (n + 2) = κ * n + 2 * κ + n + 2 := by ring
    omega
  have hN : (Layout.mk k S (n + κ)).N = 2 ^ n * 2 ^ (κ + 1) := by
    change 2 ^ (n + κ + 1) = 2 ^ n * 2 ^ (κ + 1)
    rw [← pow_add, Nat.add_assoc]
  have h5 : (n + 2) ^ 3 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  refine h.trans ?_
  rw [hN]
  change c * (2 ^ n * 2 ^ (κ + 1)) * (n + κ + 1) ^ 3 ≤ _
  calc c * (2 ^ n * 2 ^ (κ + 1)) * (n + κ + 1) ^ 3
      ≤ c * (2 ^ n * 2 ^ (κ + 1)) * ((κ + 1) ^ 3 * (n + 2) ^ 5) :=
        Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hτ 3).trans
          (by rw [mul_pow]; exact Nat.mul_le_mul_left _ h5))
    _ = 2 ^ n * (c * 2 ^ (κ + 1) * (κ + 1) ^ 3 * (n + 2) ^ 5) := by ring

/-- The clause indices of the formula for times of `n + κ + 1` bits take `n + 5 log (n + 2) + c`
bits, with `c` depending on the machine and `κ` only. -/
theorem exists_addressBits_le (k S κ R : ℕ) : ∃ c : ℕ, ∀ n : ℕ,
    (Layout.mk k S (n + κ)).addressBits R ≤ n + 5 * Nat.log 2 (n + 2) + c := by
  obtain ⟨c, hc⟩ := exists_card_bound k S R
  refine ⟨c * 2 ^ (κ + 1) * (κ + 1) ^ 3 + 5, fun n => clog_le_of_le_mul _ 5 n _ ?_⟩
  exact le_two_pow_mul_of_le (hc (n + κ)).1

/-- The variables of the formula for times of `n + κ + 1` bits take `n + 5 log (n + 2) + c` bits,
with `c` depending on the machine and `κ` only. -/
theorem exists_variableBits_le (k S κ R : ℕ) : ∃ c : ℕ, ∀ n : ℕ,
    (Layout.mk k S (n + κ)).variableBits R ≤ n + 5 * Nat.log 2 (n + 2) + c := by
  obtain ⟨c, hc⟩ := exists_card_bound k S R
  refine ⟨c * 2 ^ (κ + 1) * (κ + 1) ^ 3 + 5, fun n => clog_le_of_le_mul _ 5 n _ ?_⟩
  exact le_two_pow_mul_of_le (hc (n + κ)).2

end Layout

end Cslib.Complexity.CookLevin.Quasilinear
