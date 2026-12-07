/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Foundations.Data.BitString.OrderedMoments
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Out-of-order recognition by positional moments

An indexed Boolean word is streamed in an arbitrary order, with every position appearing once.
`alternatingBlocks d w` describes `d + 1` alternating constant blocks starting with `false`,
allowing empty blocks. In particular, with `false = a` and `true = b`, `d = 5` is precisely
`a* b* a* b* a* b*`. It is not the predicate that merely bounds adjacent changes: the initial
`b` also consumes a cutoff, so `bababa` is excluded when `d = 5`.

The recognizer retains moments `0, ..., d` of the true positions. Its finite state uses a
modulus `(n + 1) ^ (j + 1)` for moment `j`. On a valid stream the exact moment is strictly less
than this modulus, so no information is lost. At the end it enumerates nondecreasing block
boundaries and accepts when their moment vector matches. The sign-polynomial uniqueness theorem
proves soundness even when the actual input has arbitrarily many changes.

The model is the retained-memory model of [AmarilliLabbePaperman2026, Section 2]. It counts only
state carried between items; it does not assert a machine running-time bound for the decoder.
The deterministic logarithmic-space upper bound here improves the square-root upper bound and
answers the question for the fixed alternating-block languages in that paper's Section 5.
The positional-moment application is original to this development; its Chow-type separation
argument is credited in `ThresholdMoments`.

## Main definitions

* `Cslib.Streaming.PositionedBit`: a bit together with its position in the word.
* `Cslib.Streaming.alternatingBlocks`: alternating blocks with nondecreasing boundaries.
* `Cslib.Streaming.MomentState`: bounded exact-moment registers.
* `Cslib.Streaming.outOfOrderMoments`: the deterministic streaming recognizer.

## Main results

* `Cslib.Streaming.outOfOrderMoments_correct`: exact recognition under every stream permutation.
* `Cslib.Streaming.outOfOrderMoments_spaceLE`: logarithmic retained memory for every fixed `d`.

## References

* [A. Amarilli, S. Labbe, C. Paperman, *Out-Of-Order Membership in Regular
  Languages*][AmarilliLabbePaperman2026]
-/

public section

namespace Cslib.Streaming

open Finset BitString

/-- A streamed bit with its zero-based position in a word of length `n`. -/
structure PositionedBit (n : ℕ) where
  /-- The position supplied with this bit. -/
  position : Fin n
  /-- The bit at that position. -/
  symbol : Bool
deriving DecidableEq

/-- A Boolean word split into `d + 1` alternating blocks, starting at `false`.
The nondecreasing cutoffs allow empty blocks, including the first and last blocks. -/
@[expose] def alternatingBlocks {n : ℕ} (d : ℕ) (w : BitString n) : Prop :=
  ∃ cuts : Fin d → Fin (n + 1), Monotone cuts ∧ cutoffWord (List.ofFn cuts) = w

/-- One finite register for each positional moment, with a modulus exceeding every valid
moment. The state remains bounded on malformed streams too. -/
abbrev MomentState (n d : ℕ) := (j : Fin (d + 1)) → Fin ((n + 1) ^ (j.val + 1))

/-- Exact out-of-order recognition of alternating blocks by moments and finite enumeration.
The modular updates are total; correctness assumes every position is streamed exactly once. -/
@[expose] def outOfOrderMoments (n d : ℕ) :
    Algorithm (MomentState n d) (PositionedBit n) Bool where
  init := fun j => ⟨0, Nat.pow_pos (by omega)⟩
  update q a := fun j =>
    ⟨((q j).val + if a.symbol then a.position.val ^ j.val else 0) %
      ((n + 1) ^ (j.val + 1)), Nat.mod_lt _ (Nat.pow_pos (by omega))⟩
  output q := decide (∃ cuts : Fin d → Fin (n + 1), Monotone cuts ∧
    ∀ j : Fin (d + 1), (q j).val = orderedMoment (cutoffWord (List.ofFn cuts)) j.val)

private theorem stateFrom_outOfOrderMoments (n d : ℕ) (s : List (PositionedBit n))
    (q : MomentState n d) (j : Fin (d + 1)) :
    (((outOfOrderMoments n d).stateFrom q s) j).val =
      ((q j).val + (s.map fun a => if a.symbol then a.position.val ^ j.val else 0).sum) %
        ((n + 1) ^ (j.val + 1)) := by
  induction s generalizing q with
  | nil =>
      simp only [Algorithm.stateFrom_nil, List.map_nil, List.sum_nil, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (q j).isLt).symm
  | cons a s ih =>
      rw [Algorithm.stateFrom_cons, ih]
      simp only [outOfOrderMoments, List.map_cons, List.sum_cons, Nat.mod_add_mod,
        Nat.add_assoc]

private theorem orderedMoment_lt (n : ℕ) (w : BitString n) (j : ℕ) :
    orderedMoment w j < (n + 1) ^ (j + 1) := by
  have hsum : orderedMoment w j ≤ n * (n + 1) ^ j := by
    calc
      orderedMoment w j ≤ ∑ _i : Fin n, (n + 1) ^ j := by
        apply sum_le_sum
        intro i _
        split_ifs
        · exact Nat.pow_le_pow_left (by omega : i.val ≤ n + 1) j
        · exact Nat.zero_le _
      _ = n * (n + 1) ^ j := by simp
  calc
    orderedMoment w j ≤ n * (n + 1) ^ j := hsum
    _ < (n + 1) * (n + 1) ^ j :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    _ = (n + 1) ^ (j + 1) := by rw [pow_succ, Nat.mul_comm]

private theorem state_outOfOrderMoments (n d : ℕ) (w : BitString n)
    (s : List (PositionedBit n))
    (hs : s.Perm (List.ofFn fun i => PositionedBit.mk i (w i))) (j : Fin (d + 1)) :
    (((outOfOrderMoments n d).state s) j).val = orderedMoment w j.val := by
  rw [Algorithm.state, stateFrom_outOfOrderMoments]
  have hsum := (hs.map fun a => if a.symbol then a.position.val ^ j.val else 0).sum_eq
  rw [hsum]
  simp only [outOfOrderMoments, Nat.zero_add, List.map_ofFn, List.sum_ofFn, orderedMoment]
  exact Nat.mod_eq_of_lt (orderedMoment_lt n w j.val)

/-- The moment recognizer decides the alternating-block language for every word and every
permutation of its positioned symbols. The input word has no alternation promise. -/
theorem outOfOrderMoments_correct (n d : ℕ) (w : BitString n)
    (s : List (PositionedBit n))
    (hs : s.Perm (List.ofFn fun i => PositionedBit.mk i (w i))) :
    (outOfOrderMoments n d).run s = true ↔ alternatingBlocks d w := by
  change decide (∃ cuts : Fin d → Fin (n + 1), Monotone cuts ∧
    ∀ j : Fin (d + 1), (((outOfOrderMoments n d).state s) j).val =
      orderedMoment (cutoffWord (List.ofFn cuts)) j.val) = true ↔ alternatingBlocks d w
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨cuts, hcuts, hmom⟩
    refine ⟨cuts, hcuts, ?_⟩
    symm
    apply cutoffWord_eq_of_orderedMoment_eq (d := d) (by simp)
    intro j hj
    have h := hmom ⟨j, by omega⟩
    rw [state_outOfOrderMoments n d w s hs] at h
    exact h
  · rintro ⟨cuts, hcuts, hw⟩
    refine ⟨cuts, hcuts, fun j => ?_⟩
    rw [state_outOfOrderMoments n d w s hs, hw]

/-- The recognizer uses at most `((d + 1)(d + 2)/2) * (floor(log₂(n + 1)) + 1)` retained
bits, written as a sum of register exponents. This holds on arbitrary streams of any length;
correctness, separately, uses the exactly-once promise. At `d = 5` the coefficient is `21`. -/
theorem outOfOrderMoments_spaceLE (n d m : ℕ) :
    (outOfOrderMoments n d).SpaceLE m
      ((∑ j : Fin (d + 1), (j.val + 1)) * (Nat.log 2 (n + 1) + 1)) := by
  apply Algorithm.spaceLE_of_card_le
  simp only [MomentState, Fintype.card_pi, Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum]
  calc
    (n + 1) ^ (∑ j : Fin (d + 1), (j.val + 1)) ≤
        (2 ^ (Nat.log 2 (n + 1) + 1)) ^ (∑ j : Fin (d + 1), (j.val + 1)) :=
      Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)).le _
    _ = 2 ^ ((∑ j : Fin (d + 1), (j.val + 1)) * (Nat.log 2 (n + 1) + 1)) := by
      rw [← pow_mul, Nat.mul_comm]

end Cslib.Streaming
