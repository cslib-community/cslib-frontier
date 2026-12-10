/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Linear.ToeplitzParameters
public import CslibFrontier.Computability.Circuit.Linear.ToeplitzConstruction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.PolyTime

/-!
# Uniform entry evaluation for the binary Toeplitz matrices

The stage and its cyclic dimensions are computed from unary input dimension. The field has at
most four more elements than that dimension, including at the small dimensions below stage zero.
Thus enumerating the binary field and evaluating the traces takes polynomial time in the
dimension. The row and column bookkeeping uses natural representatives of cyclic residues.

## Main definitions

* `Cslib.Circuits.ToeplitzLowerBound.cyclicDiff`: natural representative of a residue difference.
* `Cslib.Circuits.ToeplitzLowerBound.chirpIndex`: natural representative of the negative quadratic
  chirp exponent.
* `Cslib.Circuits.ToeplitzLowerBound.entryBit`: executable entry evaluator for `binaryToeplitz`.

## Main results

* `Cslib.Circuits.ToeplitzLowerBound.cyclicDiff_eq_val`,
  `Cslib.Circuits.ToeplitzLowerBound.chirpIndex_eq_val`,
  `Cslib.Circuits.ToeplitzLowerBound.add_half_succ_eq_one`: arithmetic identities linking natural
  index representatives to `ZMod` arithmetic.
* `Cslib.Circuits.ToeplitzLowerBound.entryBit_polyTime`: `entryBit` is polynomial-time from unary
  dimension, row, and column indices.
-/

public section

namespace Cslib.Circuits.ToeplitzLowerBound

open Turing.MultiTapeTM ComputableInPolyTime

/-- Natural representative of a difference modulo the axis length. -/
@[expose] def cyclicDiff (p x y : ℕ) : ℕ := (x % p + p - y % p) % p

theorem cyclicDiff_eq_val (p x y : ℕ) [NeZero p] :
    cyclicDiff p x y = ((x : ZMod p) - y).val := by
  simp only [cyclicDiff, ZMod.val_sub_eq_mod, ZMod.val_natCast]

/-- Exponent of the negative quadratic chirp in a cyclic group of odd order. -/
@[expose] def chirpIndex (n a : ℕ) : ℕ := (n - (((n + 1) / 2) * a * a) % n) % n

theorem chirpIndex_eq_val (n a : ℕ) [NeZero n] :
    chirpIndex n a = (-(((n + 1) / 2 : ℕ) : ZMod n) * (a : ZMod n) ^ 2).val := by
  calc
    _ = ((chirpIndex n a : ℕ) : ZMod n).val :=
      (ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos n))).symm
    _ = _ := by
      apply congrArg ZMod.val
      rw [chirpIndex, ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg]
      push_cast
      ring

/-- The natural chirp coefficient represents the inverse of two modulo an odd length. -/
theorem add_half_succ_eq_one {n : ℕ} (hn : Odd n) :
    (((n + 1) / 2 : ℕ) : ZMod n) + (((n + 1) / 2 : ℕ) : ZMod n) = 1 := by
  have h : (n + 1) / 2 + (n + 1) / 2 = n + 1 := by obtain ⟨t, ht⟩ := hn; lia
  rw [← Nat.cast_add, h, Nat.cast_add_one, ZMod.natCast_self, zero_add]

private theorem fieldSize_stage_le (m : ℕ) : 2 ^ degree (stage m) ≤ m + 4 := by
  by_cases h : 3 ≤ m
  · have := (stage_bounds h).1
    rw [← size_add_one]
    lia
  · interval_cases m <;> decide

@[local fun_prop]
private theorem stage_polyTime : ComputableInPolyTime stage encUnary encUnary :=
  (unary_log_const 3).comp ((unary_div_const 2).comp (unary_log_two.comp unary_succ))

private theorem fieldParams_polyTime :
    ComputableInPolyTime (fun m => degree (stage m)) encUnary encUnary ∧
    ComputableInPolyTime (fun m => 2 ^ degree (stage m)) encUnary encUnary ∧
    ComputableInPolyTime (fun m => long (stage m)) encUnary encUnary ∧
    ComputableInPolyTime (fun m => short (stage m)) encUnary encUnary ∧
    ComputableInPolyTime (fun m => size (stage m)) encUnary encUnary := by
  have hcap : ComputableInPolyTime (fun m : ℕ => m + 4) encUnary encUnary := by polytime
  have hthird : ComputableInPolyTime (fun m => 3 ^ stage m) encUnary encUnary :=
    binary_to_unary_bounded (by polytime) hcap fun m => by
      have h1 := (degree (stage m)).lt_two_pow_self
      have h2 := fieldSize_stage_le m
      unfold degree at h1 h2
      lia
  have hfield : ComputableInPolyTime (fun m => 2 ^ degree (stage m)) encUnary encUnary :=
    binary_to_unary_bounded (by polytime [degree]) hcap fieldSize_stage_le
  have hshort : ComputableInPolyTime (fun m => short (stage m)) encUnary encUnary := by
    rw [show (fun m => short (stage m)) = fun m => 3 ^ stage m * 3 from
      funext fun m => pow_succ 3 (stage m)]
    polytime
  exact ⟨by polytime [degree], hfield, by polytime [long, size], hshort, by polytime [size]⟩

open Cslib.Circuits.ToeplitzPacking (tracePowers tracePowers_polyTime)

/-- Entry of the dimension-`m` Toeplitz matrix at row `i` and column `j`. -/
@[expose] def entryBit (m i j : ℕ) : Bool :=
  let r := stage m
  let copies := m / size r
  if i % copies = j % copies then
    tracePowers (degree r) (long r) (short r)
      (chirpIndex (long r) (cyclicDiff (long r) (i / copies) (j / copies)))
      (cyclicDiff (short r) (i / copies) (j / copies))
  else false

/-- Polynomial-time evaluation from unary dimension, row and column. -/
theorem entryBit_polyTime {I : Type} {enc : I ↪ List Bool} {m i j : I → ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun w => entryBit (m w) (i w) (j w)) enc encBool := by
  obtain ⟨hk, hfield, hn, hℓ, hsize⟩ := fieldParams_polyTime
  have hk' := hk.comp hm
  have hn' := hn.comp hm
  have hℓ' := hℓ.comp hm
  have hsz := hsize.comp hm
  unfold entryBit
  exact ite_decide (by polytime)
    (tracePowers_polyTime hk' (hfield.comp hm).polyBounded hn' hℓ'
      (by polytime [chirpIndex, cyclicDiff]) (by polytime [cyclicDiff]))
    (const false)

end Cslib.Circuits.ToeplitzLowerBound
