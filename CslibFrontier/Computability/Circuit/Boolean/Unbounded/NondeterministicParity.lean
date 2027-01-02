/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Nondeterminism
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.MultiSwitchingHastadTal

/-!
# Parity needs many nondeterministic bits in constant depth

A nondeterministic circuit reads an input `x` of `n` bits and a guess `y` of `p` bits, and accepts
`x` when some guess makes its output true (`Cslib.Circuits.Boolean.existsGuess`). With `n` guessed
bits, constant depth and linear size suffice for the parity of `n` bits: guess the parities of all
prefixes of `x`, and check each step. The theorem of this file says that the number `p` of guessed
bits must be nearly linear for circuits of constant depth and polynomial size. For depth `d` and
size `M`, `p + d + 1` is at least `n / (log M) ^ (d - 1)`, up to a constant factor that depends on
`d`. Some bound on the size is necessary, because a circuit of depth two and exponential size
computes parity without guessed bits.

A worst-case lower bound on the size of circuits for parity does not give this, because the
circuit `C(·, y)` for one guess `y` need not compute parity. It accepts no input of the wrong
parity, and some guess `y` accepts at least a fraction `2 ^ (-p)` of the inputs of the right parity.
This only gives a correlation of at least `2 ^ (-p)` with parity, so the proof needs an upper bound
on the correlation that is smaller than `2 ^ (-p)`.

The proof treats all guesses together. Whenever `C(x, y)` is true, `x` has the right parity, so
nothing cancels in the Fourier coefficient of `C` at the set of the `n` coordinates of `x`, and the
absolute value of this coefficient is at least `2 ^ (-p)`. Its square is part of the Fourier weight
of `C` above level `n - 1`, which the tail bound of [Tal][Tal2017] for constant-depth circuits makes
exponentially small in `n / (log M) ^ (d - 1)`
(`Cslib.Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_le_tal`).

## Main results

* `Cslib.Circuits.Boolean.Unbounded.lt_of_existsGuess_eq_parity`: a lower bound on the number of
  nondeterministic bits of a circuit for parity, in terms of its depth and size.

## References

* [A. Tal, *Tight bounds on the Fourier spectrum of AC⁰*][Tal2017]
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open BitString Finset

/-- **Parity needs many nondeterministic bits in constant depth.** Let `C` be an unbounded fan-in
circuit with `n` input bits and `p` guessed bits, of AND/OR depth at most `d` (negations are free)
and size at most `M`. If "some guess makes `C` true" is the parity of the `n` input bits, or its
negation (`b = true`), then `n < 544 (340 max(1, ⌈log₂ M⌉)) ^ (d - 1) (p + d + 1)`. The constants
come from the library's explicit form of the tail bound of [Tal][Tal2017] (340, and twice its 272);
they are not the constants of the paper. -/
theorem lt_of_existsGuess_eq_parity {n p d M : ℕ} {b : Bool} (C : Circuit signature (n + p) 1)
    (hdepth : C.depthWith andOrCost ≤ d) (hsize : C.size ≤ M)
    (h : ∀ x, existsGuess (fun z => C.eval interpretation z 0) x = (parity n x ^^ b)) :
    n < 544 * (340 * max 1 (Nat.clog 2 M)) ^ (d - 1) * (p + d + 1) := by
  by_contra! hn
  have hn1 : 1 ≤ n := le_trans (Nat.mul_pos (by positivity) (by omega)) hn
  set f : BooleanFunction (n + p) := fun z => C.eval interpretation z 0
  set S : Finset (Fin (n + p)) := univ.map (Fin.castAddEmb p)
  have hS : #S = n := by simp [S]
  -- The tail bound above level `n - 1` applies to the coefficient at the input coordinates.
  have hup : fourierCoeff (fun z => signVal (f z)) S ^ 2 ≤
      2 * (max 1 d : ℕ) / 2 ^ (2 * (p + d + 1)) := by
    refine (single_le_sum (f := fun U => fourierCoeff (fun z => signVal (f z)) U ^ 2)
      (fun _ _ => sq_nonneg _) (mem_filter.2 ⟨mem_univ S, by omega⟩)).trans
      (sum_fourierCoeff_sq_le_tal (t := n - 1) C (le_max_left 1 d)
        (hdepth.trans (le_max_right _ _)) hsize ?_)
    rw [show max 1 d - 1 = d - 1 by omega, max_eq_right (b := 2 * _) (by omega),
      Nat.sub_add_cancel hn1]
    linarith
  -- Nothing cancels in this coefficient: an accepted pair `(x, y)` has an `x` of parity `!b`.
  have hpt (z) : signVal (f z) * chi ℝ S z =
      chi ℝ S z - 2 * signVal (!b) * if f z = true then 1 else 0 := by
    cases hz : f z
    · simp
    · have hx := (h (fstBits z)).symm.trans (decide_eq_true ⟨sndBits z, by simpa using hz⟩)
      have hb : parityOn univ (z ∘ Fin.castAddEmb p) = !b :=
        (show parity n (fstBits z) = !b by cases b <;> simpa using hx)
      rw [← chi_comp_embedding, chi_eq_signVal_parityOn, hb, signVal_true, ite_eq_left rfl]
      ring
  -- Every `x` of parity `!b` occurs in an accepted pair.
  have hcard : 2 ^ (n - 1) ≤ #{z | f z = true} := by
    have := card_filter_parityOn_eq (s := (univ : Finset (Fin n))) ⟨⟨0, hn1⟩, mem_univ _⟩ (!b)
    rw [Fintype.card_fin] at this
    refine this.ge.trans (card_le_card_of_surjOn fstBits fun x hx => ?_)
    have hx : existsGuess f x = true := by
      rw [h, parity, (mem_filter.1 hx).2]; cases b <;> rfl
    obtain ⟨y, hy⟩ := of_decide_eq_true hx
    exact ⟨_, by simpa using hy, fstBits_append x y⟩
  have hlow : 1 / 2 ^ p ≤ |fourierCoeff (fun z => signVal (f z)) S| := by
    have hcard' : (2 : ℝ) ^ (n - 1) ≤ #{z | f z = true} := by exact_mod_cast hcard
    have hn2 : (2 : ℝ) ^ (n + p) = 2 * 2 ^ (n - 1) * 2 ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel hn1, pow_add]
    rw [fourierCoeff, expect_congr rfl fun z _ => hpt z, expect_sub_distrib, ← mul_expect,
      expect_chi, ite_eq_right (card_pos.1 (by omega)).ne_empty, zero_sub, abs_neg, abs_mul,
      abs_mul, abs_signVal, Fintype.expect_eq_sum_div_card, sum_boole]
    simp only [abs_two, mul_one, Nat.abs_cast, abs_div, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    push_cast
    rw [hn2, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (two_pos (α := ℝ)) p]
  have hsq := (pow_le_pow_left₀ (by positivity) hlow 2).trans ((sq_abs _).trans_le hup)
  rw [div_pow, one_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    show 2 * (p + d + 1) = 2 * (d + 1) + p * 2 by ring, pow_add] at hsq
  have hd : 2 ^ (2 * (d + 1)) ≤ 2 * max 1 d := by
    exact_mod_cast le_of_mul_le_mul_right hsq (by positivity)
  exact absurd hd ((show 2 * max 1 d ≤ 2 * (d + 1) by omega).trans_lt Nat.lt_two_pow_self).not_ge

end Cslib.Circuits.Boolean.Unbounded
