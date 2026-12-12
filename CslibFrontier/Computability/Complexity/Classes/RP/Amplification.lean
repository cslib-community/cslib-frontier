/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Classes.RepeatedTrials
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Loop
import CslibFrontier.Computability.Complexity.Classes.RelaxedError
import CslibFrontier.Tactic.PolyTime

/-!
# One-sided-error amplification via independent repetition

This module provides probability amplification for one-sided-error randomized verifiers:
repeating a verifier that accepts yes-instances with probability at least `1 / q(|x|)` and
always rejects no-instances for `q(|x|)` independent trials (`Cslib.Complexity.repeatAny`)
boosts the yes-instance acceptance probability to at least `1 / 2` while preserving zero error
on no-instances.

It also establishes that `Cslib.Complexity.repeatAny` preserves polynomial-time oracle
computability (`ComputableInPolyTimeWithOracle`).

## Main results

* `Cslib.Complexity.decidesWithOneSidedError_repeatAny_of_inv_bound`: boosting a
  `1 / q(|x|)` one-sided-error verifier to standard `1 / 2` one-sided error via `q(|x|)` trials.
* `Cslib.Complexity.computableInPolyTimeWithOracle_repeatAny`: oracle-polynomial-time
  closure of `Cslib.Complexity.repeatAny`.
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Complexity Turing.MultiTapeTM Finset

/-- Repeating a one-sided-error verifier whose single-trial acceptance probability on yes-instances
is at least `1 / q(|x|)` for `q(|x|)` independent trials achieves acceptance probability at least
`1 / 2`. -/
theorem decidesWithOneSidedError_repeatAny_of_inv_bound {α : Type} (enc : α ↪ List Bool)
    {q p : Polynomial ℕ} {V : α × List Bool → Bool} {A : Set α}
    (hyes : ∀ a ∈ A, 2 ^ p.eval (enc a).length ≤
      q.eval (enc a).length * acceptCount V a (p.eval (enc a).length))
    (hno : ∀ a ∉ A, ∀ r : Fin (p.eval (enc a).length) → Bool, V (a, List.ofFn r) = false) :
    DecidesWithOneSidedError enc (q * p) (Cslib.Complexity.repeatAny enc q p V) A := by
  intro a
  refine ⟨fun ha => two_pow_le_two_mul_acceptCount_repeatAny (hyes a ha), fun ha r => ?_⟩
  rw [← Bool.not_eq_true]
  intro htrue
  have hr' : Cslib.Complexity.repeatAny enc q p V (a, List.ofFn (fun i :
      Fin (q.eval (enc a).length * p.eval (enc a).length) =>
      r ⟨i.val, by rw [Polynomial.eval_mul]; exact i.isLt⟩)) = true := by
    have hlist : List.ofFn (fun i : Fin (q.eval (enc a).length * p.eval (enc a).length) =>
        r ⟨i.val, by rw [Polynomial.eval_mul]; exact i.isLt⟩) = List.ofFn r :=
      List.ext_getElem (by simp [Polynomial.eval_mul]) fun i _ _ => by simp
    rwa [hlist]
  obtain ⟨j, hj⟩ := (repeatAny_ofFn_eq_true_iff (enc := enc) (q := q) (p := p) (V := V) a _).mp hr'
  rw [hno a ha] at hj
  cases hj

/-- Repeating an oracle-polynomial-time verifier `q(|x|)` times over blocks of `p(|x|)` bits
(`Cslib.Complexity.repeatAny`) remains computable in polynomial time with the same oracle. -/
theorem computableInPolyTimeWithOracle_repeatAny {α : Type} {enc : α ↪ List Bool}
    {X : Set (List Bool)} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle X V (encProd enc encBits) encBool)
    (q p : Polynomial ℕ) :
    ComputableInPolyTimeWithOracle X (Cslib.Complexity.repeatAny enc q p V)
      (encProd enc encBits) encBool := by
  let encX := encProd enc encBits
  let count (x : α × List Bool) : ℕ := q.eval (enc x.1).length
  let width (x : α × List Bool) : ℕ := p.eval (enc x.1).length
  let rows (x : α × List Bool) : List (List Bool) := BitString.listRows (count x) (width x) x.2
  have hvotes := (hV.preprocess (input := encProd encX encUnary)
    (g := fun pair : (α × List Bool) × ℕ => (pair.1.1, (rows pair.1).getD pair.2 []))
    (by polytime [rows, count, width, encX])).map_range
    (n := count) (by polytime [count, encX])
  have heq : (fun x => ((List.range (count x)).map fun i =>
      V (x.1, (rows x).getD i [])).any id) = Cslib.Complexity.repeatAny enc q p V := by
    funext x
    have hmap : ((List.range (count x)).map fun i => V (x.1, (rows x).getD i [])) =
        (rows x).map fun row => V (x.1, row) := by
      apply List.ext_getElem (by simp [rows, BitString.length_listRows])
      intro i hi _
      have hi' : i < (rows x).length := by simpa [rows, BitString.length_listRows] using hi
      simp [List.getD, hi']
    simpa only [Cslib.Complexity.repeatAny, Cslib.Complexity.repeatVotes, rows, count, width]
      using congrArg (·.any id) hmap
  rw [← heq]
  exact hvotes.map (g := fun bs : List Bool => bs.any id) (by fun_prop)

end Cslib.Complexity
