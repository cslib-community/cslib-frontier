/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Polynomial-time base-two ceiling logarithm and unary power comparison

Base-two ceiling logarithm `Nat.clog 2 n` agrees with the binary bit-length `(n - 1).size` for
every natural number `n`: both vanish at `0` and `1`, and for `n = m + 1`, `Nat.clog 2 (m + 1) ≤ k`
and `m.size ≤ k` are both equivalent to `m < 2 ^ k`. Composing `binary_size` with binary
predecessor therefore computes `Nat.clog 2` from binary input to unary output in polynomial time,
and converting that unary output via `unary_to_binary` yields the binary-output certificate and its
composition rule. Comparing a unary natural against `2 ^ L` for a unary exponent `L` converts the
operand to binary and compares with `binary_two_pow`.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.BinaryClog.clog_two`: `Nat.clog 2` from binary to
  unary.
* `Turing.MultiTapeTM.ComputableInPolyTime.BinaryClog.clog_two_nat`: `Nat.clog 2` from binary to
  binary.
* `Turing.MultiTapeTM.ComputableInPolyTime.BinaryClog.clog_two_nat'`: compositional binary-output
  rule for `Nat.clog 2`.
* `Turing.MultiTapeTM.ComputableInPolyTime.BinaryClog.unary_lt_two_pow'`: polynomial-time
  comparison `j < 2 ^ L` on unary operands.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime.BinaryClog

/-- For every natural number `n`, `Nat.clog 2 n` equals the bit-length of `n - 1`. -/
private lemma clog_two_eq_size_pred (n : ℕ) : Nat.clog 2 n = (n - 1).size := by
  cases n with
  | zero => simp
  | succ m =>
    apply le_antisymm
    · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
      exact Nat.lt_size_self m
    · rw [Nat.size_le]
      exact Nat.le_pow_clog (by decide : 1 < 2) (m + 1)

/-- The base-two ceiling logarithm is polynomial-time from binary input to unary output. -/
@[fun_prop]
theorem clog_two : ComputableInPolyTime (Nat.clog 2) encNat encUnary := by
  convert binary_size.comp (binary_sub' id' (const 1)) using 1
  exact funext clog_two_eq_size_pred

/-- The base-two ceiling logarithm is polynomial-time with both input and output in binary. -/
@[fun_prop, program_certificate]
theorem clog_two_nat : ComputableInPolyTime (Nat.clog 2) encNat encNat :=
  unary_to_binary.comp clog_two

/-- Compositional polynomial-time rule for `Nat.clog 2` with binary input and output. -/
@[fun_prop, program_certificate]
theorem clog_two_nat' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) :
    ComputableInPolyTime (fun a => Nat.clog 2 (f a)) input encNat :=
  clog_two_nat.comp hf

/-- Comparing a unary natural against `2 ^ L` for a unary exponent `L` is polynomial-time. -/
@[fun_prop]
theorem unary_lt_two_pow' {γ : Type} {encIn : γ ↪ List Bool}
    {L j : γ → ℕ} (hL : ComputableInPolyTime L encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => decide (j a < 2 ^ L a)) encIn encBool :=
  binary_lt' (unary_to_binary.comp hj) (binary_two_pow.comp hL)

end Turing.MultiTapeTM.ComputableInPolyTime.BinaryClog
