/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.XorLemma

/-!
# Average-case hardness

A Boolean function `f` on `n` bits is *average-case hard* for size `s` (`IsAverageCaseHard f s`)
when every Boolean function of De Morgan circuit complexity at most `s` has agreement advantage at
most `1 / s`, written without division as `((#{x | g x = f x} : ℝ) / 2 ^ n - 1 / 2) * s ≤ 1`. At
`s = 0` this holds trivially for every function (`isAverageCaseHard_zero`), matching the limit
`1 / 2 + 1 / s → ∞` as `s → 0⁺` and avoiding Lean's `1 / 0 = 0` convention; for positive `s` it is
equivalent to `(#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 / 2 + 1 / s` (`isAverageCaseHard_iff_of_pos`).
This is the hardness `H_avg(f) ≥ s` of [Arora and Barak, Chapter 19][AroraBarak09], except that the
agreement bound is non-strict, as in the conclusion of Yao's XOR lemma
(`Cslib.Circuits.Boolean.card_eq_xorPower_div_le`). The non-strict form is the weaker hypothesis;
arguments that need a strict bound, such as the analysis of the Nisan–Wigderson generator, obtain
it from a little slack in the size (`IsAverageCaseHard.div_lt`).

The XOR lemma turns mild hardness into average-case hardness
(`isAverageCaseHard_xorPower`): if every small circuit errs on a `δ` fraction of the inputs of
`f`, then the `k`-fold XOR of `f` is average-case hard for size `s` as soon as
`(ε + (1 / 2 - ε) (1 - δ) ^ k) * s ≤ 1`. Everything is nonuniform, with sizes counted as in
`Cslib.Circuits.complexity`.

## Main definitions

* `Cslib.Circuits.Boolean.IsAverageCaseHard`: average-case hardness for a size.

## Main results

* `Cslib.Circuits.Boolean.IsAverageCaseHard.mono`: hardness for a size gives hardness for every
  smaller size.
* `Cslib.Circuits.Boolean.IsAverageCaseHard.div_lt`: with slack, the agreement bound is strict.
* `Cslib.Circuits.Boolean.isAverageCaseHard_xorPower`: Yao's XOR lemma in terms of average-case
  hardness.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 19
* [A. C. Yao, *Theory and applications of trapdoor functions*][Yao1982]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Finset

variable {n : ℕ}

/-- `f` is *average-case hard* for size `s`: every Boolean function of De Morgan circuit
complexity at most `s` has agreement advantage at most `1 / s`, stated without division as
`((#{x | g x = f x} : ℝ) / 2 ^ n - 1 / 2) * s ≤ 1`. At `s = 0` this holds trivially for every
function (`isAverageCaseHard_zero`); for `0 < s` it is equivalent to
`(#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 / 2 + 1 / s` (`isAverageCaseHard_iff_of_pos`). -/
def IsAverageCaseHard (f : BooleanFunction n) (s : ℕ) : Prop :=
  ∀ g : BooleanFunction n, complexity interpretation (single g) ≤ s →
    ((#{x | g x = f x} : ℝ) / 2 ^ n - 1 / 2) * s ≤ 1

/-- Every Boolean function is average-case hard for size `0`. -/
@[simp]
theorem isAverageCaseHard_zero (f : BooleanFunction n) : IsAverageCaseHard f 0 :=
  fun _ _ => by simp

/-- For positive sizes `s`, average-case hardness is the agreement bound
`(#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 / 2 + 1 / s`. -/
theorem isAverageCaseHard_iff_of_pos {f : BooleanFunction n} {s : ℕ} (hs : 0 < s) :
    IsAverageCaseHard f s ↔
      ∀ g : BooleanFunction n, complexity interpretation (single g) ≤ s →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 / 2 + 1 / s :=
  forall₂_congr fun _ _ => by
    rw [← sub_le_iff_le_add', le_div_iff₀ (Nat.cast_pos.2 hs)]

namespace IsAverageCaseHard

variable {f : BooleanFunction n} {s s' : ℕ}

/-- Average-case hardness for a size gives average-case hardness for every smaller size:
there are fewer circuits, and the advantage bound is weaker. -/
theorem mono (hf : IsAverageCaseHard f s) (h : s' ≤ s) :
    IsAverageCaseHard f s' := fun g hg => by
  have hfs := hf g (hg.trans h)
  have hs' : (s' : ℝ) ≤ s := Nat.cast_le.2 h
  rcases le_total ((#{x | g x = f x} : ℝ) / 2 ^ n - 1 / 2) 0 with hd | hd
  · exact (mul_nonpos_of_nonpos_of_nonneg hd (Nat.cast_nonneg _)).trans zero_le_one
  · exact (mul_le_mul_of_nonneg_left hs' hd).trans hfs

/-- **Slack.** If `f` is average-case hard for size `s` and `1 < δ * s`, then every Boolean
function of complexity at most `s` agrees with `f` on less than a `1 / 2 + δ` fraction of the
inputs. -/
theorem div_lt (hf : IsAverageCaseHard f s) {δ : ℝ} (hδ : 1 < δ * s)
    {g : BooleanFunction n} (hg : complexity interpretation (single g) ≤ s) :
    (#{x | g x = f x} : ℝ) / 2 ^ n < 1 / 2 + δ := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, mul_zero] at hδ; linarith)
  have hlt : ((#{x | g x = f x} : ℝ) / 2 ^ n - 1 / 2) * s < δ * s := (hf g hg).trans_lt hδ
  linarith [lt_of_mul_lt_mul_right hlt hs.le]

end IsAverageCaseHard

/-- **Yao's XOR lemma for average-case hardness** [Yao1982]. Let `0 < δ`, `0 < ε ≤ 1 / 2`, and
let `T` be a number of rounds with `1 ≤ 3 ε² δ² T`. If every Boolean function of complexity at
most `T (s + 3) + (2 + T (2 (T + 2)))` agrees with `f` on at most a `1 - δ` fraction of the
inputs, and `(ε + (1 / 2 - ε) (1 - δ) ^ k) * s ≤ 1`, then the `k`-fold XOR of `f` is average-case
hard for size `s`. -/
theorem isAverageCaseHard_xorPower {f : BooleanFunction n} {s T : ℕ} {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hT : 1 ≤ 3 * ε ^ 2 * δ ^ 2 * T)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ T * (s + 3) + (2 + T * (2 * (T + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ)
    {k : ℕ} (hk : (ε + (1 / 2 - ε) * (1 - δ) ^ k) * s ≤ 1) :
    IsAverageCaseHard (xorPower f k) s := fun _ hg => by
  have := card_eq_xorPower_div_le hδ hε hε' hT hf k hg
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  nlinarith

end Cslib.Circuits.Boolean
