/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Polynomial.Basic

/-!
# Binary polynomial evaluation and saturating powers of two

Polynomial-time certificates on the binary natural-number encoding `Turing.MultiTapeTM.encNat` for
two recurring operations in verifier and compression constructions:

* `Turing.MultiTapeTM.pow2Capped cap k`: computes `min (2 ^ k) cap` in time polynomial in a unary
  cap `cap` and a binary exponent `k`, by at most `min k cap` capped doublings starting from
  `min cap 1` (so it agrees with `min (2 ^ k) cap` unconditionally, including at `cap = 0`).
* `Turing.MultiTapeTM.ComputableInPolyTime.binary_eval`: evaluating any fixed `p : Polynomial ℕ`
  on a binary natural input `encNat`.

## Main definitions

* `Turing.MultiTapeTM.pow2Capped`: saturating power of two `min (2 ^ k) cap`.

## Main results

* `Turing.MultiTapeTM.pow2Capped_eq`: `pow2Capped cap k = min (2 ^ k) cap` for all `cap k : ℕ`.
* `Turing.MultiTapeTM.computableInPolyTime_pow2Capped`: polynomial-time certificate for
  `pow2Capped` from unary `cap` and binary `k` to unary output.
* `Turing.MultiTapeTM.ComputableInPolyTime.binary_eval`: polynomial-time binary evaluation of any
  `p : Polynomial ℕ`.

## References

* Direct `CslibFrontier` dependencies authored by Christian Reitwiessner
  (`Complexity/PolyTime/Nat`), Erik Demaine (`ResourceBounds/Polynomial/Automation`), and Karn Seth
  (`Complexity/PolyTime/Nat/Binary`) in `https://github.com/cslib-community/cslib-frontier`
  (Apache-2.0).
-/

public section

namespace Turing.MultiTapeTM

/-- Saturating power of two `min (2 ^ k) cap`, computed by at most `min k cap` capped doublings
from `min cap 1`. -/
@[expose] def pow2Capped (cap k : ℕ) : ℕ :=
  (List.range (min k cap)).foldl (fun acc _ => min cap (2 * acc)) (min cap 1)

/-- Exact unconditional value of `pow2Capped cap k` for all `cap k : ℕ`, including `cap = 0`. -/
theorem pow2Capped_eq (cap k : ℕ) : pow2Capped cap k = min (2 ^ k) cap := by
  rcases Nat.eq_zero_or_pos cap with rfl | hcap
  · simp [pow2Capped]
  · have hfold (j : ℕ) :
        (List.range j).foldl (fun acc _ => min cap (2 * acc)) (min cap 1) = min (2 ^ j) cap := by
      induction j with
      | zero => simp [Nat.min_comm]
      | succ j ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, pow_succ']
        omega
    rw [pow2Capped, hfold]
    by_cases h : k ≤ cap
    · rw [Nat.min_eq_left h]
    · have hge : cap ≤ k := Nat.le_of_not_ge h
      rw [Nat.min_eq_right hge, Nat.min_eq_right Nat.lt_two_pow_self.le,
        Nat.min_eq_right (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hge))]

/-- `pow2Capped` is polynomial-time computable from a unary cap and binary exponent to a unary
result. -/
@[fun_prop]
theorem computableInPolyTime_pow2Capped {α : Type} {enc : α ↪ List Bool}
    {cap k : α → ℕ} (hcap : ComputableInPolyTime cap enc encUnary)
    (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun a => pow2Capped (cap a) (k a)) enc encUnary := by
  have _ : ComputableInPolyTime (fun a => min (k a) (cap a)) enc encUnary :=
    (ComputableInPolyTime.binary_min_unary' hcap hk).of_enc_eq fun _ =>
      congrArg encUnary (Nat.min_comm _ _)
  have hinit : ComputableInPolyTime (fun a => min (cap a) 1) enc encUnary :=
    ComputableInPolyTime.unary_min.comp (hcap.prod (ComputableInPolyTime.const 1))
  have hq := ComputableInPolyTime.fst (encProd encUnary encUnary) encUnary
  have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => min p.1.1 (2 * p.1.2))
      (encProd (encProd encUnary encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_min.comp (hq.fst'.prod
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hq.snd')))
  have hle (c : ℕ) (l : List ℕ) (init : ℕ) (hi : init ≤ c) :
      l.foldl (fun acc _ => min c (2 * acc)) init ≤ c := by
    induction l generalizing init with
    | nil => exact hi
    | cons _ l ih => exact ih _ (Nat.min_le_left _ _)
  have hB : PolyBounded (fun a => (enc a).length) cap := by
    have hp := hcap.polyBounded_length
    simpa only [encUnary_apply, List.length_replicate] using hp
  exact ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (encP := encUnary) (par := cap) (list := fun a => List.range (min (k a) (cap a)))
    (step := fun c acc _ => min c (2 * acc)) hcap (by polytime) hinit hstep (B := cap) hB
    fun a _ _ => by
      simpa only [encUnary_apply, List.length_replicate] using hle (cap a) _ _ (Nat.min_le_left _ _)

/-- Evaluating any fixed `ℕ`-coefficient polynomial on binary natural inputs is polynomial-time
computable. -/
theorem ComputableInPolyTime.binary_eval (p : Polynomial ℕ) :
    ComputableInPolyTime p.eval encNat encNat := by
  have hpow (k : ℕ) : ComputableInPolyTime (fun x : ℕ => x ^ k) encNat encNat := by
    induction k with
    | zero => exact ComputableInPolyTime.const 1
    | succ k ih =>
      have heq : (fun x : ℕ => x ^ (k + 1)) = fun x => x ^ k * x := funext fun x => pow_succ x k
      rw [heq]
      polytime
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, Function.comp_def] using
      ComputableInPolyTime.binary_add.comp (hp.prod hq)
  | monomial d c =>
    simpa only [Polynomial.eval_monomial, Function.comp_def] using
      ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const c).prod (hpow d))

end Turing.MultiTapeTM
