/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fixed-length radix digit reversal

Digit reversal of the lowest `L` base-`β` digits of a natural number (`Cslib.Radix.rev`), together
with its base-`2` specialization (`Cslib.Radix.bitRev`). On `[0, β ^ L)`, `Cslib.Radix.rev β L` is
an involution that splits hierarchically across radix powers (`Cslib.Radix.rev_add_mul_pow`) and
interleaves tree children (`Cslib.Radix.rev_child`, `Cslib.Radix.bitRev_left_child`,
`Cslib.Radix.bitRev_right_child`).

## Main definitions

* `Cslib.Radix.rev`: reversal of the lowest `L` base-`β` digits of `t`.
* `Cslib.Radix.bitRev`: base-`2` bit reversal (`rev 2`).

## Main results

* `Cslib.Radix.rev_lt`: `rev β L t < β ^ L` for `0 < β`.
* `Cslib.Radix.rev_add_mul_pow`: hierarchical splitting across `β ^ h`.
* `Cslib.Radix.rev_involutive`, `Cslib.Radix.rev_injOn`: involution and injectivity on `[0, β ^ L)`.
* `Cslib.Radix.rev_child`, `Cslib.Radix.bitRev_left_child`, `Cslib.Radix.bitRev_right_child`:
  child-node interleaving formulas for `β`-ary and binary trees.
-/

public section

namespace Cslib.Radix

/-- Reversal of the lowest `L` base-`β` digits of `t`. -/
@[expose] def rev (β : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, t => (t % β) * β ^ L + rev β L (t / β)

@[simp]
theorem rev_zero (β t : ℕ) : rev β 0 t = 0 :=
  rfl

theorem rev_succ (β L t : ℕ) :
    rev β (L + 1) t = (t % β) * β ^ L + rev β L (t / β) :=
  rfl

/-- Every `L`-digit base-`β` reversal lies strictly below `β ^ L` when `0 < β`. -/
theorem rev_lt {β : ℕ} (hβ : 0 < β) (L t : ℕ) : rev β L t < β ^ L := by
  induction L generalizing t with
  | zero =>
    rw [rev_zero, pow_zero]
    exact Nat.zero_lt_one
  | succ L ih =>
    rw [rev_succ, pow_succ']
    have hmod : t % β < β := Nat.mod_lt t hβ
    have h1 : (t % β) * β ^ L + β ^ L ≤ β * β ^ L := by
      have : t % β + 1 ≤ β := hmod
      nlinarith [pow_pos hβ L]
    have h2 := ih (t / β)
    omega

/-- Splitting an `(h + d)`-digit number in base `β` reverses `rev` hierarchically:
`rev β (h + d) (q * β ^ h + r) = rev β h r * β ^ d + rev β d q`. -/
theorem rev_add_mul_pow {β : ℕ} (hβ : 0 < β) (d h q r : ℕ) (hr : r < β ^ h) :
    rev β (h + d) (q * β ^ h + r) = rev β h r * β ^ d + rev β d q := by
  induction h generalizing r with
  | zero =>
    have hr0 : r = 0 := by
      rw [pow_zero] at hr
      omega
    subst hr0
    rw [Nat.zero_add, pow_zero, mul_one, Nat.add_zero, rev_zero, zero_mul, Nat.zero_add]
  | succ h ih =>
    have hsplit : q * β ^ (h + 1) + r = β * (q * β ^ h) + r := by
      rw [pow_succ']
      ring
    have hmod : (q * β ^ (h + 1) + r) % β = r % β := by
      rw [hsplit, Nat.mul_add_mod]
    have hdiv : (q * β ^ (h + 1) + r) / β = q * β ^ h + r / β := by
      rw [hsplit, Nat.mul_add_div hβ]
    have hr' : r / β < β ^ h := by
      rw [pow_succ'] at hr
      exact Nat.div_lt_of_lt_mul hr
    have hsucc : h + 1 + d = (h + d) + 1 := by omega
    rw [hsucc, rev_succ, hmod, hdiv, ih (r / β) hr', rev_succ, pow_add]
    ring

/-- `rev β L` is an involution on `[0, β ^ L)` when `0 < β`. -/
theorem rev_involutive {β : ℕ} (hβ : 0 < β) {L t : ℕ} (ht : t < β ^ L) :
    rev β L (rev β L t) = t := by
  induction L generalizing t with
  | zero =>
    have ht0 : t = 0 := by
      rw [pow_zero] at ht
      omega
    subst ht0
    rfl
  | succ L ih =>
    have hdiv : t / β < β ^ L := by
      rw [pow_succ'] at ht
      exact Nat.div_lt_of_lt_mul ht
    have hlt : rev β L (t / β) < β ^ L := rev_lt hβ L (t / β)
    have hsplit : rev β (L + 1) t = (t % β) * β ^ L + rev β L (t / β) := rfl
    rw [hsplit, rev_add_mul_pow hβ 1 L (t % β) (rev β L (t / β)) hlt, ih hdiv]
    have h1 : rev β 1 (t % β) = t % β := by
      rw [rev_succ, rev_zero, pow_zero, mul_one, Nat.add_zero]
      exact Nat.mod_eq_of_lt (Nat.mod_lt t hβ)
    rw [h1, pow_one]
    have hdm : t / β * β + t % β = t := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod t β
    omega

/-- `rev β L` is injective on `[0, β ^ L)` when `0 < β`. -/
theorem rev_injOn {β : ℕ} (hβ : 0 < β) {L t₁ t₂ : ℕ}
    (h₁ : t₁ < β ^ L) (h₂ : t₂ < β ^ L) (heq : rev β L t₁ = rev β L t₂) : t₁ = t₂ := by
  rw [← rev_involutive hβ h₁, ← rev_involutive hβ h₂, heq]

/-- Digit-reversal formula on the `r`-th child (`r < β`) of internal node `(d, j)` in a height-`k`
`β`-ary tree. -/
theorem rev_child {β k d j r u : ℕ} (hβ : 0 < β) (hd : d < k) (hr : r < β)
    (hu : u < β ^ (k - d - 1)) :
    rev β k ((β * j + r) * β ^ (k - d - 1) + u) =
      rev β (k - d - 1) u * β ^ (d + 1) + r * β ^ d + rev β d j := by
  set h := k - d - 1
  have hk : h + (d + 1) = k := by omega
  rw [← hk, rev_add_mul_pow hβ (d + 1) h (β * j + r) u hu]
  have hdj : rev β (d + 1) (β * j + r) = r * β ^ d + rev β d j := by
    rw [rev_succ, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div hβ, Nat.div_eq_of_lt hr,
      Nat.add_zero]
  rw [hdj, Nat.add_assoc]

/-- Reversal of the lowest `k` binary digits of `t`. -/
abbrev bitRev : ℕ → ℕ → ℕ :=
  rev 2

@[simp]
theorem bitRev_zero (t : ℕ) : bitRev 0 t = 0 :=
  rfl

theorem bitRev_succ (k t : ℕ) : bitRev (k + 1) t = (t % 2) * 2 ^ k + bitRev k (t / 2) :=
  rfl

/-- Every `k`-bit reversal lies in `[0, 2 ^ k)`. -/
theorem bitRev_lt (k t : ℕ) : bitRev k t < 2 ^ k :=
  rev_lt (by norm_num) k t

/-- Splitting an `(h + d)`-bit number into its top quotient `q` and bottom `h`-bit remainder `r`
splits `bitRev (h + d)` into `bitRev h r * 2 ^ d + bitRev d q`. -/
theorem bitRev_add_mul_pow (d h q r : ℕ) (hr : r < 2 ^ h) :
    bitRev (h + d) (q * 2 ^ h + r) = bitRev h r * 2 ^ d + bitRev d q :=
  rev_add_mul_pow (by norm_num) d h q r hr

/-- `bitRev k` is an involution on `[0, 2 ^ k)`. -/
theorem bitRev_involutive {k t : ℕ} (ht : t < 2 ^ k) : bitRev k (bitRev k t) = t :=
  rev_involutive (by norm_num) ht

/-- `bitRev k` is injective on `[0, 2 ^ k)`. -/
theorem bitRev_injOn {k t₁ t₂ : ℕ} (h₁ : t₁ < 2 ^ k) (h₂ : t₂ < 2 ^ k)
    (heq : bitRev k t₁ = bitRev k t₂) : t₁ = t₂ :=
  rev_injOn (by norm_num) h₁ h₂ heq

/-- Bit-reversal formula on the left child of internal node `(d, j)` at height `k`. -/
theorem bitRev_left_child {k d j u : ℕ} (hd : d < k) (hu : u < 2 ^ (k - d - 1)) :
    bitRev k (2 * j * 2 ^ (k - d - 1) + u) =
      bitRev (k - d - 1) u * 2 ^ (d + 1) + bitRev d j := by
  have h := rev_child (β := 2) (k := k) (d := d) (j := j) (r := 0) (u := u)
    (by norm_num) hd (by norm_num) hu
  simpa only [Nat.add_zero, zero_mul] using h

/-- Bit-reversal formula on the right child of internal node `(d, j)` at height `k`. -/
theorem bitRev_right_child {k d j u : ℕ} (hd : d < k) (hu : u < 2 ^ (k - d - 1)) :
    bitRev k ((2 * j + 1) * 2 ^ (k - d - 1) + u) =
      bitRev (k - d - 1) u * 2 ^ (d + 1) + 2 ^ d + bitRev d j := by
  have h := rev_child (β := 2) (k := k) (d := d) (j := j) (r := 1) (u := u)
    (by norm_num) hd (by norm_num) hu
  simpa only [one_mul] using h

end Cslib.Radix
