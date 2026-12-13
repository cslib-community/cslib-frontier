/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial time with an exact advice length

`PWithAdvice length` consists of bit languages decided in polynomial time given an advice
string of exactly `length n` bits at input length `n`. The advice family is arbitrary and need
not be computable. Advice and input are encoded by `encProd encBits encBits`, with framed
advice first; the decider's time is polynomial in that complete encoded pair length.

This is the exact-length advice convention of Goldreich's January 2007 draft Definition 3.5
(`r2.pdf`, PDF p. 4/printed p. 120) [Goldreich2007DraftR2]. For constant advice lengths the
complete input length
differs from the ordinary input length by a constant. This module has no circuit dependency.

## Main definitions

* `Cslib.Complexity.WithAdvice`: the exact-length advice operator on pair languages.
* `Cslib.Complexity.PWithAdvice`: polynomial time with a specified exact advice length.

## Main results

* `Cslib.Complexity.PWithAdvice_zero_eq_P`: no advice recovers P.
* `Cslib.Complexity.P_subset_PWithAdvice`: ignoring advice includes P at every length bound.
* `Cslib.Complexity.PWithAdvice.mono`: polynomial-time computable advice length bounds are monotone.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Restrict a class of framed advice/input pair languages to one arbitrary advice word of
exactly `length n` bits for all inputs of length `n`. -/
@[expose] def WithAdvice (C : Set (Set (List Bool × List Bool))) (length : ℕ → ℕ) :
    Set (Set (List Bool)) :=
  {L | ∃ advice : ℕ → List Bool, (∀ n, (advice n).length = length n) ∧
    ∃ A ∈ C, ∀ x, x ∈ L ↔ (advice x.length, x) ∈ A}

/-- Polynomial time with an arbitrary advice family of exactly `length n` bits at length `n`.
The decider reads the framed advice/input pair; the advice family need not be computable. -/
@[expose] def PWithAdvice (length : ℕ → ℕ) : Set (Set (List Bool)) :=
  WithAdvice (P (encProd encBits encBits)) length

/-- A polynomial-time decider may ignore advice of any specified length. -/
theorem P_subset_PWithAdvice (length : ℕ → ℕ) : P encBits ⊆ PWithAdvice length := by
  rintro L ⟨v, hv, hvL⟩
  refine ⟨fun n => List.replicate (length n) false, ?_,
    {p | v p.2 = true}, ?_, fun x => hvL x⟩
  · intro n
    exact List.length_replicate
  · exact ⟨fun p => v p.2, hv.comp (by fun_prop), fun _ => Iff.rfl⟩

/-- Zero advice is exactly ordinary polynomial time on bit languages. -/
theorem PWithAdvice_zero_eq_P : PWithAdvice (fun _ => 0) = P encBits := by
  ext L
  constructor
  · rintro ⟨advice, hlen, A, ⟨v, hv, hvA⟩, hL⟩
    refine ⟨fun x => v ([], x), hv.comp (by fun_prop), fun x => ?_⟩
    have hempty : advice x.length = [] := List.length_eq_zero_iff.mp (hlen x.length)
    rw [hL x, hempty, hvA]
  · exact fun hL => P_subset_PWithAdvice (fun _ => 0) hL

/-- Monotonicity in the advice length when the smaller advice length is computable in polynomial
time from the input length in unary: pad each advice string with `false` bits and truncate back to
`f x.length` before running the original decider. -/
theorem PWithAdvice.mono {f g : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary)
    (hfg : ∀ n, f n ≤ g n) :
    PWithAdvice f ⊆ PWithAdvice g := by
  rintro L ⟨adv, hlen, A, ⟨v, hv, hvA⟩, hmem⟩
  refine ⟨fun n => adv n ++ List.replicate (g n - f n) false, fun n => ?_,
    {p | v (p.1.take (f p.2.length), p.2) = true},
    ⟨fun p => v (p.1.take (f p.2.length), p.2), by polytime, fun _ => Iff.rfl⟩,
    fun x => ?_⟩
  · simp only [List.length_append, hlen n, List.length_replicate]
    have := hfg n
    omega
  · rw [hmem x, hvA]
    change v (adv x.length, x) = true ↔
      v ((adv x.length ++ List.replicate (g x.length - f x.length) false).take (f x.length), x) =
        true
    rw [List.take_append_of_le_length (by rw [hlen]), List.take_of_length_le (by rw [hlen])]

end Cslib.Complexity
