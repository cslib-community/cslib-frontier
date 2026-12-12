/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Combinatorics.GreedySchedules
public import CslibFrontier.Foundations.Data.Nat.Radix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radix-`r` label codecs and cleared-integer greedy slot scores

Foundational radix-`r` candidate codec and cleared-integer potential arithmetic supporting
`CslibFrontier.Computability.PolyTime.GreedySlotScore`:

* `decodeLabelWord`, `labelWordEquiv`, `wordToSchedule`, `scheduleToWord`,
  `candidateScheduleList`: radix-`r` candidate bijection with `Fin Q → Fin r` and
  `ComputableInPolyTime` decoding.
* `clearedPartialCollision`, `clearedIncidenceCollisions`, `clearedIncidencePotential`,
  `clearedGroupCollisions`, `clearedGroupPotential`, `scoreDenom`, `clearedJointScore`:
  cleared-integer collision arithmetic, logarithmic bit-length bounds
  (`length_encNat_clearedJointScore_le`), and exact rational bridges to `partialIncidencePotential`
  and `normalizedPartialScore`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §4.4, Lemma 4.5, pp. 30–32.
-/

public section

namespace Cslib.BalancedSchedules

open Finset Turing.MultiTapeTM
open scoped BigOperators

/-! ### Section 1: Radix-`r` candidate word decoder and bijections -/

/-- Decode binary candidate index `j` into the length-`Q` radix-`r` word of digits via
`Cslib.Radix.digit` ([OpenAI2026ETH], Lemma 4.5, p. 31). -/
@[expose] def decodeLabelWord (r Q j : ℕ) : List ℕ :=
  (List.range Q).map fun t => Cslib.Radix.digit r j t

@[simp] theorem decodeLabelWord_zero_right (r j : ℕ) : decodeLabelWord r 0 j = [] := rfl

@[simp] theorem decodeLabelWord_one_left (Q j : ℕ) :
    decodeLabelWord 1 Q j = List.replicate Q 0 := by
  apply List.ext_getElem
    (by simp only [decodeLabelWord, List.length_map, List.length_range, List.length_replicate])
  intro t _ _
  simp only [decodeLabelWord, List.getElem_map, List.getElem_replicate,
    Cslib.Radix.digit_eq_div_pow_mod, Nat.mod_one]

@[simp] theorem length_decodeLabelWord (r Q j : ℕ) : (decodeLabelWord r Q j).length = Q := by
  simp only [decodeLabelWord, List.length_map, List.length_range]

theorem getElem_decodeLabelWord (r Q j t : ℕ) (ht : t < Q) :
    (decodeLabelWord r Q j)[t]'(by simp only [length_decodeLabelWord]; exact ht) =
      Cslib.Radix.digit r j t := by
  simp only [decodeLabelWord, List.getElem_map, List.getElem_range]

/-- Every digit of `decodeLabelWord r Q j` is strictly less than `r` whenever `1 ≤ r`. -/
theorem mem_decodeLabelWord_lt {r Q j x : ℕ} (hr : 1 ≤ r) (hx : x ∈ decodeLabelWord r Q j) :
    x < r := by
  simp only [decodeLabelWord, List.mem_map, List.mem_range] at hx
  obtain ⟨t, _, rfl⟩ := hx; rw [Cslib.Radix.digit_eq_div_pow_mod]; exact Nat.mod_lt _ hr

/-- For any `j < r ^ Q` (even when `r = 0, Q = 0`), every digit of `decodeLabelWord r Q j` is
`< max r 1`. -/
theorem mem_decodeLabelWord_lt_max {r Q j x : ℕ} (hj : j < r ^ Q)
    (hx : x ∈ decodeLabelWord r Q j) : x < max r 1 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp only [decodeLabelWord_zero_right, List.not_mem_nil] at hx
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [Nat.zero_pow hQ] at hj; omega
    · exact (mem_decodeLabelWord_lt hr hx).trans_le (le_max_left _ _)

/-- Decoding `Nat.ofDigits r w` for any bounded word `w` recovers `w`. -/
theorem decodeLabelWord_ofDigits {r : ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x < r) :
    decodeLabelWord r w.length (Nat.ofDigits r w) = w := by
  apply List.ext_getElem (length_decodeLabelWord _ _ _)
  intro t _ ht; rw [getElem_decodeLabelWord _ _ _ _ ht]
  exact Cslib.Radix.digit_ofDigits w hw t ht

/-- `Nat.ofDigits r` on `decodeLabelWord r Q j` recovers `j` for all `j < r ^ Q` (including `Q = 0`
and `r = 1`). -/
theorem ofDigits_decodeLabelWord {r Q j : ℕ} (hj : j < r ^ Q) :
    Nat.ofDigits r (decodeLabelWord r Q j) = j := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp only [pow_zero, Nat.lt_one_iff] at hj; subst hj; rfl
  · obtain ⟨x, hx, rfl⟩ := Nat.exists_ofDigits_ofFn hj
    congr 1; apply List.ext_getElem (by simp only [length_decodeLabelWord, List.length_ofFn])
    intro t _ ht; have htQ : t < Q := by simpa only [List.length_ofFn] using ht
    rw [getElem_decodeLabelWord _ _ _ _ htQ, Cslib.Radix.digit_ofDigits (List.ofFn x)
      (fun a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact hx i) t ht]

/-- Exact bijection between binary indices `Fin (r ^ Q)` and length-`Q` words over `{0, …, r - 1}`
(including `Q = 0` and `r = 1`). -/
@[expose] def labelWordEquiv {r : ℕ} (hr : 1 ≤ r) (Q : ℕ) :
    Fin (r ^ Q) ≃ {w : List ℕ // w.length = Q ∧ ∀ x ∈ w, x < r} where
  toFun j := ⟨decodeLabelWord r Q j.val, length_decodeLabelWord r Q j.val,
    fun _ hx => mem_decodeLabelWord_lt hr hx⟩
  invFun w := ⟨Nat.ofDigits r w.val,
    by simpa only [w.property.1] using Nat.ofDigits_lt_base_pow_length_of_pos w.val w.property.2⟩
  left_inv j := Fin.ext (ofDigits_decodeLabelWord j.isLt)
  right_inv w := Subtype.ext (by
    have h := decodeLabelWord_ofDigits w.property.2
    rwa [w.property.1] at h)

/-- Convert a concrete digit list `w : List ℕ` into a typed schedule `Fin Q → Fin r`, clamping
out-of-range digits to `0`. -/
@[expose] def wordToSchedule {r : ℕ} (hr : 1 ≤ r) (Q : ℕ) (w : List ℕ) (t : Fin Q) : Fin r :=
  if h : w.getD t.val 0 < r then ⟨w.getD t.val 0, h⟩ else ⟨0, hr⟩

/-- Convert a typed schedule `a : Fin Q → Fin r` into its length-`Q` digit list. -/
@[expose] def scheduleToWord {r Q : ℕ} (a : Fin Q → Fin r) : List ℕ := List.ofFn fun t => (a t).val

@[simp] theorem length_scheduleToWord {r Q : ℕ} (a : Fin Q → Fin r) :
    (scheduleToWord a).length = Q := List.length_ofFn

theorem mem_scheduleToWord_lt {r Q : ℕ} (a : Fin Q → Fin r) {x : ℕ} (hx : x ∈ scheduleToWord a) :
    x < r := by obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx; exact (a t).isLt

@[simp] theorem wordToSchedule_scheduleToWord {r : ℕ} (hr : 1 ≤ r) {Q : ℕ}
    (a : Fin Q → Fin r) : wordToSchedule hr Q (scheduleToWord a) = a := by
  funext t; simp only [wordToSchedule, scheduleToWord, List.getD_ofFn, (a t).isLt, ↓reduceDIte,
    Fin.eta]

theorem scheduleToWord_inj {r : ℕ} (hr : 1 ≤ r) {Q : ℕ} {a b : Fin Q → Fin r}
    (h : scheduleToWord a = scheduleToWord b) : a = b := by
  rw [← wordToSchedule_scheduleToWord hr a, ← wordToSchedule_scheduleToWord hr b, h]

theorem scheduleToWord_wordToSchedule {r : ℕ} (hr : 1 ≤ r) {Q : ℕ} {w : List ℕ}
    (hlen : w.length = Q) (hw : ∀ x ∈ w, x < r) :
    scheduleToWord (wordToSchedule hr Q w) = w := by
  apply List.ext_getElem (by simp only [length_scheduleToWord, hlen])
  intro t _ ht; have hlt : w[t] < r := hw w[t] (List.getElem_mem ht)
  simp only [scheduleToWord, List.getElem_ofFn, wordToSchedule, List.getD_eq_getElem w 0 ht, hlt,
    ↓reduceDIte]

/-- `wordToSchedule` composed with `decodeLabelWord` agrees identically with the standard
bijection `finFunctionFinEquiv.symm : Fin (r ^ Q) ≃ (Fin Q → Fin r)`. -/
theorem wordToSchedule_decodeLabelWord_eq_finFunctionFinEquiv_symm {r : ℕ} (hr : 1 ≤ r) (Q : ℕ)
    (j : Fin (r ^ Q)) :
    wordToSchedule hr Q (decodeLabelWord r Q j.val) = finFunctionFinEquiv.symm j := by
  funext t; apply Fin.ext
  have hget : (decodeLabelWord r Q j.val).getD t.val 0 = j.val / r ^ t.val % r := by
    rw [decodeLabelWord, List.getD_map_range _ 0 t.isLt, Cslib.Radix.digit_eq_div_pow_mod]
  simp only [wordToSchedule, hget, Nat.mod_lt _ hr, ↓reduceDIte, finFunctionFinEquiv_symm_apply_val]

/-- Exhaustive list of candidate schedules `Fin Q → Fin r` in `0 .. r ^ Q - 1` radix order. -/
@[expose] def candidateScheduleList {r : ℕ} (hr : 1 ≤ r) (Q : ℕ) : List (Fin Q → Fin r) :=
  (List.range (r ^ Q)).map fun j => wordToSchedule hr Q (decodeLabelWord r Q j)

theorem mem_candidateScheduleList {r : ℕ} (hr : 1 ≤ r) (Q : ℕ) (a : Fin Q → Fin r) :
    a ∈ candidateScheduleList hr Q := by
  let j := finFunctionFinEquiv a; refine List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, ?_⟩
  rw [wordToSchedule_decodeLabelWord_eq_finFunctionFinEquiv_symm hr Q j]
  exact Equiv.symm_apply_apply _ _

/-- Encoded bit-length bound for any word of length `Q` with digits `< max r 1`. -/
theorem length_encList_word_le {Q r : ℕ} {w : List ℕ} (hlen : w.length = Q)
    (hw : ∀ x ∈ w, x < max r 1) :
    (encList encNat w).length ≤ Q * (2 * (encNat r).length + 1) := by
  rw [length_encList]
  have hdom : (w.map fun a => 2 * (encNat a).length + 1).sum ≤
      (w.map fun _ => 2 * (encNat r).length + 1).sum := List.sum_le_sum fun x hx => by
    have hlt := hw x hx
    have hsz := length_encNat_mono (by omega : x ≤ r); omega
  simpa only [List.map_const', hlen, List.sum_replicate, smul_eq_mul] using hdom

/-- `decodeLabelWord r Q j` is computable in polynomial time from binary `r`, unary `Q`, and
binary `j`. -/
@[fun_prop] theorem computableInPolyTime_decodeLabelWord :
    ComputableInPolyTime (fun (((r, Q), j) : (ℕ × ℕ) × ℕ) => decodeLabelWord r Q j)
      (encProd (encProd encNat encUnary) encNat) (encList encNat) := by
  simp only [decodeLabelWord, Cslib.Radix.digit_eq_div_pow_mod]
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (by polytime) ?_
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_div' (by polytime) (by polytime)) (by polytime)

@[fun_prop] theorem computableInPolyTime_decodeLabelWord' {α : Type} {input : α ↪ List Bool}
    {r Q j : α → ℕ} (hr : ComputableInPolyTime r input encNat)
    (hQ : ComputableInPolyTime Q input encUnary) (hj : ComputableInPolyTime j input encNat) :
    ComputableInPolyTime (fun a => decodeLabelWord (r a) (Q a) (j a)) input (encList encNat) :=
  computableInPolyTime_decodeLabelWord.comp ((hr.prod hQ).prod hj)

/-! ### Section 2: Cleared-integer collision scores and exact rational bridge -/

/-- Cleared-integer collision count for two indices `i, j` over a label space of size `cardL`:
returns `cardL` when `i = j` or both assigned values agree, `0` when both are assigned and distinct,
and `1` when at least one slot is unassigned (`1 = cardL * (1 / cardL)`). -/
@[expose] def clearedPartialCollision {α : Type*} [DecidableEq α] (cardL : ℕ)
    (assigned : List (Option α)) (i j : ℕ) : ℕ :=
  if i = j then cardL
  else match assigned.getD i none, assigned.getD j none with
    | some x, some y => if x = y then cardL else 0
    | _, _ => 1

/-- Sum of cleared incidence-pair collisions over `edges : List (ℕ × ℕ)` (`(f, v)` pairs), scaled
by `K ^ 2 = (r ^ Q) ^ 2`. -/
@[expose] def clearedIncidenceCollisions (K : ℕ) (edges : List (ℕ × ℕ))
    (varSched facSched : List (Option (List ℕ))) : ℕ :=
  (edges.map fun e => (edges.map fun e' =>
    clearedPartialCollision K varSched e.2 e'.2 *
      clearedPartialCollision K facSched e.1 e'.1).sum).sum

/-- `clearedIncidenceCollisions` minus `edges.length ^ 2`, with truncated subtraction in `ℕ`. For
`1 ≤ r` and `K = r ^ Q`, on `edgesOfFin` and `partialScheduleListOfFin` lists it is the
cleared-integer numerator of `partialIncidencePotential` over common denominator `K ^ 2`
(`clearedIncidencePotential_eq_mul`); otherwise the subtraction can truncate to `0`. -/
@[expose] def clearedIncidencePotential (K : ℕ) (edges : List (ℕ × ℕ))
    (varSched facSched : List (Option (List ℕ))) : ℕ :=
  clearedIncidenceCollisions K edges varSched facSched - edges.length ^ 2

/-- Sum of cleared variable-coordinate collisions across `t < Q` and `v, v' < n`, scaled by `r`. -/
@[expose] def clearedGroupCollisions (n Q r : ℕ) (varSched : List (Option (List ℕ))) : ℕ :=
  ((List.range Q).map fun t =>
    let ct := varSched.map (Option.map fun w => w.getD t 0)
    ((List.range n).map fun v =>
      ((List.range n).map fun v' => clearedPartialCollision r ct v v').sum).sum).sum

/-- `clearedGroupCollisions` minus `Q * n ^ 2`, with truncated subtraction in `ℕ`. For `1 ≤ r`, on
`partialScheduleListOfFin` lists it is the cleared-integer numerator of `partialGroupPotential`
over common denominator `r`; otherwise the subtraction can truncate to `0`. -/
@[expose] def clearedGroupPotential (n Q r : ℕ) (varSched : List (Option (List ℕ))) : ℕ :=
  clearedGroupCollisions n Q r varSched - Q * n ^ 2

/-- Common integer denominator clearing `normalizedPartialScore` across all candidate
evaluations without rational GCD reductions ([OpenAI2026ETH], Lemma 4.5, p. 31). It is positive
when `1 ≤ r` (`scoreDenom_pos`) and `0` when `r = 0`. -/
@[expose] def scoreDenom (numEdges n Q r C : ℕ) : ℕ :=
  (r ^ Q) ^ 2 * max (numEdges * C) 1 * r * max (Q * n) 1

/-- Natural-number numerator of `normalizedPartialScore` over `scoreDenom`: exact for `1 ≤ r` on
`edgesOfFin` and `partialScheduleListOfFin` lists
(`normalizedPartialScore_eq_clearedJointScore_div`). It is built from `clearedIncidencePotential`
and `clearedGroupPotential`, whose subtractions can truncate to `0` otherwise. -/
@[expose] def clearedJointScore (n Q r C : ℕ) (edges : List (ℕ × ℕ))
    (varSched facSched : List (Option (List ℕ))) : ℕ :=
  (if edges.length * C = 0 then 0
   else clearedIncidencePotential (r ^ Q) edges varSched facSched * (r * max (Q * n) 1)) +
  (if Q * n = 0 then 0
   else clearedGroupPotential n Q r varSched * ((r ^ Q) ^ 2 * max (edges.length * C) 1))

theorem scoreDenom_pos (numEdges n Q : ℕ) {r : ℕ} (hr : 1 ≤ r) (C : ℕ) :
    0 < scoreDenom numEdges n Q r C := by
  unfold scoreDenom; have : 0 < (r ^ Q) ^ 2 := Nat.pow_pos (Nat.pow_pos hr)
  have : 0 < max (numEdges * C) 1 := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have : 0 < max (Q * n) 1 := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _); positivity

/-- Concrete incidence list `[(f₀, v₀), …]` extracted from `edge : Fin E → Fin m × Fin n`. -/
@[expose] def edgesOfFin {E m n : ℕ} (edge : Fin E → Fin m × Fin n) : List (ℕ × ℕ) :=
  List.ofFn fun e => ((edge e).1.val, (edge e).2.val)

@[simp] theorem length_edgesOfFin {E m n : ℕ} (edge : Fin E → Fin m × Fin n) :
    (edgesOfFin edge).length = E := List.length_ofFn

/-- Concrete partial schedule list extracted from `Fin N → Option (Fin Q → Fin r)`. -/
@[expose] def partialScheduleListOfFin {N Q r : ℕ}
    (assigned : Fin N → Option (Fin Q → Fin r)) : List (Option (List ℕ)) :=
  List.ofFn fun i => (assigned i).map scheduleToWord

@[simp] theorem length_partialScheduleListOfFin {N Q r : ℕ}
    (assigned : Fin N → Option (Fin Q → Fin r)) :
    (partialScheduleListOfFin assigned).length = N := List.length_ofFn

/-- The empty `Fin N → Option (Fin Q → Fin r)` table corresponds to `List.replicate N none`. -/
@[simp] theorem partialScheduleListOfFin_const_none {N Q r : ℕ} :
    partialScheduleListOfFin (Q := Q) (r := r) (fun _ : Fin N => none) =
      List.replicate N none := by
  simp only [partialScheduleListOfFin, Option.map_none, List.ofFn_const]

theorem getD_partialScheduleListOfFin {N Q r : ℕ}
    (assigned : Fin N → Option (Fin Q → Fin r)) (i : Fin N) :
    (partialScheduleListOfFin assigned).getD i.val none = (assigned i).map scheduleToWord :=
  List.getD_ofFn _ i none

private theorem clearedPartialCollision_le {α : Type*} [DecidableEq α] (cardL : ℕ)
    (assigned : List (Option α)) (i j : ℕ) :
    clearedPartialCollision cardL assigned i j ≤ cardL + 1 := by
  unfold clearedPartialCollision; split_ifs
  · omega
  · rcases assigned.getD i none with _ | x <;> rcases assigned.getD j none with _ | y <;>
      dsimp only <;> (try split_ifs) <;> omega

private theorem clearedIncidenceCollisions_le (K : ℕ) (edges : List (ℕ × ℕ))
    (varSched facSched : List (Option (List ℕ))) :
    clearedIncidenceCollisions K edges varSched facSched ≤ edges.length ^ 2 * (K + 1) ^ 2 := by
  unfold clearedIncidenceCollisions
  refine (List.sum_le_length_nsmul _ (edges.length * (K + 1) ^ 2)
    (List.forall_mem_map.mpr fun e _ => ?_)).trans
    (by simp only [List.length_map, smul_eq_mul, sq, Nat.mul_assoc]; exact le_rfl)
  refine (List.sum_le_length_nsmul _ ((K + 1) ^ 2)
    (List.forall_mem_map.mpr fun e' _ => ?_)).trans
    (by simp only [List.length_map, smul_eq_mul]; exact le_rfl)
  simpa only [sq] using Nat.mul_le_mul (clearedPartialCollision_le K varSched e.2 e'.2)
    (clearedPartialCollision_le K facSched e.1 e'.1)

private theorem clearedGroupCollisions_le (n Q r : ℕ) (varSched : List (Option (List ℕ))) :
    clearedGroupCollisions n Q r varSched ≤ Q * n ^ 2 * (r + 1) := by
  unfold clearedGroupCollisions
  refine (List.sum_le_length_nsmul _ (n ^ 2 * (r + 1))
    (List.forall_mem_map.mpr fun t _ => ?_)).trans
    (by simp only [List.length_map, List.length_range, smul_eq_mul, Nat.mul_assoc]; exact le_rfl)
  refine (List.sum_le_length_nsmul _ (n * (r + 1))
    (List.forall_mem_map.mpr fun v _ => ?_)).trans
    (by simp only [List.length_map, List.length_range, smul_eq_mul, sq, Nat.mul_assoc]; exact
      le_rfl)
  exact (List.sum_le_length_nsmul _ (r + 1) (List.forall_mem_map.mpr fun v' _ =>
    clearedPartialCollision_le r _ v v')).trans
    (by simp only [List.length_map, List.length_range, smul_eq_mul]; exact le_rfl)

/-- Unconditional upper bound on `clearedJointScore`, independent of `(varSched, facSched)`. -/
theorem clearedJointScore_le (n Q r C : ℕ) (edges : List (ℕ × ℕ))
    (varSched facSched : List (Option (List ℕ))) :
    clearedJointScore n Q r C edges varSched facSched ≤
      edges.length ^ 2 * (r ^ Q + 1) ^ 2 * (r * (Q * n + 1)) +
        Q * n ^ 2 * (r + 1) * ((r ^ Q) ^ 2 * (edges.length * C + 1)) := by
  unfold clearedJointScore clearedIncidencePotential clearedGroupPotential
  have hinc := (Nat.sub_le (clearedIncidenceCollisions (r ^ Q) edges varSched facSched)
    (edges.length ^ 2)).trans (clearedIncidenceCollisions_le (r ^ Q) edges varSched facSched)
  have hgrp := (Nat.sub_le (clearedGroupCollisions n Q r varSched) (Q * n ^ 2)).trans
    (clearedGroupCollisions_le n Q r varSched)
  have hm1 : max (Q * n) 1 ≤ Q * n + 1 := max_le (by omega) (by omega)
  have hm2 : max (edges.length * C) 1 ≤ edges.length * C + 1 := max_le (by omega) (by omega)
  refine Nat.add_le_add
    (by split_ifs; exacts [Nat.zero_le _, Nat.mul_le_mul hinc (Nat.mul_le_mul_left r hm1)])
    (by split_ifs; exacts [Nat.zero_le _, Nat.mul_le_mul hgrp (Nat.mul_le_mul_left _ hm2)])

/-- Logarithmic bit-length bound on `encNat (clearedJointScore ...)` matching Lemma 4.5's
`O(log(2D) + log(2M) + log(2n) + log(2Q) + log(2 + b + w))` bit bound (p. 31), independent of
`(varSched, facSched)`. -/
theorem length_encNat_clearedJointScore_le (n Q r C : ℕ) (edges : List (ℕ × ℕ))
    (varSched facSched : List (Option (List ℕ))) :
    (encNat (clearedJointScore n Q r C edges varSched facSched)).length ≤
      2 * Q * (encNat r).length + 2 * (encNat r).length + (encNat C).length +
        2 * (encNat edges.length).length + 2 * (encNat n).length + 2 * (encNat Q).length + 18 := by
  refine (length_encNat_mono
    (clearedJointScore_le n Q r C edges varSched facSched)).trans ?_
  simp only [encNat_apply, Nat.size_eq_bits_len]
  have hs1 (a : ℕ) : (a + 1).size ≤ a.size + 2 :=
    (Nat.size_add_le a 1).trans (by rw [show (1 : ℕ).size = 1 by decide])
  have h2Q : 2 * Q * r.size = 2 * (Q * r.size) := Nat.mul_assoc 2 Q r.size
  have := Nat.size_pow_le r Q; have := hs1 (r ^ Q)
  have := Nat.size_pow_le (r ^ Q + 1) 2; have := Nat.size_pow_le (r ^ Q) 2
  have := Nat.size_pow_le edges.length 2; have := Nat.size_pow_le n 2
  have := Nat.size_mul_le Q n; have := hs1 (Q * n); have := Nat.size_mul_le r (Q * n + 1)
  have := Nat.size_mul_le edges.length C; have := hs1 (edges.length * C); have := hs1 r
  have := Nat.size_mul_le (edges.length ^ 2) ((r ^ Q + 1) ^ 2)
  have := Nat.size_mul_le (edges.length ^ 2 * (r ^ Q + 1) ^ 2) (r * (Q * n + 1))
  have := Nat.size_mul_le Q (n ^ 2); have := Nat.size_mul_le (Q * n ^ 2) (r + 1)
  have := Nat.size_mul_le ((r ^ Q) ^ 2) (edges.length * C + 1)
  have := Nat.size_mul_le (Q * n ^ 2 * (r + 1)) ((r ^ Q) ^ 2 * (edges.length * C + 1))
  have := Nat.size_add_le_max (edges.length ^ 2 * (r ^ Q + 1) ^ 2 * (r * (Q * n + 1)))
    (Q * n ^ 2 * (r + 1) * ((r ^ Q) ^ 2 * (edges.length * C + 1)))
  omega

/-- Exact rational collision identity on whole-word schedules (`L = Fin Q → Fin r`). -/
theorem clearedPartialCollision_eq_mul_partialCollision {N Q r : ℕ} (hr : 1 ≤ r)
    (assigned : Fin N → Option (Fin Q → Fin r)) (i j : Fin N) :
    (clearedPartialCollision (r ^ Q) (partialScheduleListOfFin assigned) i.val j.val : ℚ) =
      ((r ^ Q : ℕ) : ℚ) * partialCollision assigned i j := by
  have hcard : Fintype.card (Fin Q → Fin r) = r ^ Q := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  have hK0 : ((r ^ Q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.pow_pos hr).ne'
  have hget (u : Fin N) := getD_partialScheduleListOfFin assigned u
  by_cases hij : i = j
  · subst j; simp only [clearedPartialCollision, ↓reduceIte, partialCollision, mul_one]
  · have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [clearedPartialCollision, hij_val, ↓reduceIte, hget i, hget j, partialCollision,
      hij, hcard]
    rcases assigned i with _ | x
    · simp only [Option.map_none, Nat.cast_one]; field_simp [hK0]
    · rcases assigned j with _ | y
      · simp only [Option.map_some, Option.map_none, Nat.cast_one]; field_simp [hK0]
      · simp only [Option.map_some]; by_cases hxy : x = y
        · subst y; simp only [↓reduceIte, mul_one]
        · simp only [show scheduleToWord x ≠ scheduleToWord y from fun h =>
            hxy (scheduleToWord_inj hr h), hxy, ↓reduceIte, Nat.cast_zero, mul_zero]

private theorem clearedCoordCollision_eq_mul {n Q r : ℕ} (hr : 1 ≤ r)
    (varLabels : Fin n → Option (Fin Q → Fin r)) (t : Fin Q) (v v' : Fin n) :
    (clearedPartialCollision r
      ((partialScheduleListOfFin varLabels).map (Option.map fun w => w.getD t.val 0))
      v.val v'.val : ℚ) = (r : ℚ) * partialCoordinateCollision varLabels t v v' := by
  let ct := (partialScheduleListOfFin varLabels).map (Option.map fun w => w.getD t.val 0)
  have hct_get (u : Fin n) : ct.getD u.val none = (varLabels u).map fun word => (word t).val := by
    rw [List.getD_eq_getElem _ _
      (by simp only [ct, List.length_map, length_partialScheduleListOfFin]; exact u.isLt)]
    simp only [ct, List.getElem_map, partialScheduleListOfFin, List.getElem_ofFn, Option.map_map]
    rcases varLabels u with _ | word
    · rfl
    · simp only [Option.map_some, Function.comp_apply, scheduleToWord, List.getD_ofFn]
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  by_cases hvv : v = v'
  · subst v'
    simp only [clearedPartialCollision, ↓reduceIte, partialCoordinateCollision, partialCollision,
      mul_one]
  · simp only [clearedPartialCollision, show v.val ≠ v'.val from fun h => hvv (Fin.ext h),
      ↓reduceIte, show ((partialScheduleListOfFin varLabels).map
        (Option.map fun w => w.getD t.val 0)) = ct from rfl, hct_get v, hct_get v',
      partialCoordinateCollision, partialCollision, hvv, Fintype.card_fin]
    rcases varLabels v with _ | x
    · simp only [Option.map_none, Nat.cast_one]; field_simp [hr0]
    · rcases varLabels v' with _ | y
      · simp only [Option.map_some, Option.map_none, Nat.cast_one]; field_simp [hr0]
      · simp only [Option.map_some, Fin.ext_iff]
        by_cases hxy : (x t).val = (y t).val <;>
          simp only [hxy, ↓reduceIte, mul_one, Nat.cast_zero, mul_zero]

/-- **Exact cleared incidence potential**: `clearedIncidencePotential` is
`partialIncidencePotential` times the common denominator `(r ^ Q) ^ 2`. -/
theorem clearedIncidencePotential_eq_mul {E m n Q r : ℕ} (hr : 1 ≤ r)
    (edge : Fin E → Fin m × Fin n) (varLabels : Fin n → Option (Fin Q → Fin r))
    (factorLabels : Fin m → Option (Fin Q → Fin r)) :
    (clearedIncidencePotential (r ^ Q) (edgesOfFin edge)
      (partialScheduleListOfFin varLabels) (partialScheduleListOfFin factorLabels) : ℚ) =
      (((r ^ Q : ℕ) : ℚ) ^ 2) * partialIncidencePotential edge varLabels factorLabels := by
  let : Nonempty (Fin Q → Fin r) := ⟨fun _ => ⟨0, hr⟩⟩
  have hcol : (clearedIncidenceCollisions (r ^ Q) (edgesOfFin edge)
      (partialScheduleListOfFin varLabels) (partialScheduleListOfFin factorLabels) : ℚ) =
      (((r ^ Q : ℕ) : ℚ) ^ 2) * ∑ e : Fin E, ∑ e' : Fin E,
        partialIncidenceCollision varLabels factorLabels
          (edge e).2 (edge e').2 (edge e).1 (edge e').1 := by
    simp only [clearedIncidenceCollisions, edgesOfFin, List.map_ofFn, Function.comp_def,
      List.sum_ofFn, Nat.cast_sum, Nat.cast_mul, clearedPartialCollision_eq_mul_partialCollision hr,
      partialIncidenceCollision, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by ring
  have hnonneg : 0 ≤ partialIncidencePotential edge varLabels factorLabels := by
    rw [partialIncidencePotential_eq_expect]
    exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => potential_nonneg _
  have hcard : (Fintype.card ((Fin Q → Fin r) × (Fin Q → Fin r)) : ℚ) = ((r ^ Q : ℕ) : ℚ) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, sq]
  have hK2 : (0 : ℚ) < ((r ^ Q : ℕ) : ℚ) ^ 2 := by
    have : (0 : ℚ) < ((r ^ Q : ℕ) : ℚ) := by exact_mod_cast Nat.pow_pos hr
    positivity
  have hpot_mul : (((r ^ Q : ℕ) : ℚ) ^ 2) * partialIncidencePotential edge varLabels factorLabels =
      (clearedIncidenceCollisions (r ^ Q) (edgesOfFin edge)
        (partialScheduleListOfFin varLabels) (partialScheduleListOfFin factorLabels) : ℚ) -
        (E : ℚ) ^ 2 := by
    rw [partialIncidencePotential, Fintype.card_fin, hcard, mul_sub, ← hcol]; field_simp [hK2.ne']
  have hge : E ^ 2 ≤ clearedIncidenceCollisions (r ^ Q) (edgesOfFin edge)
      (partialScheduleListOfFin varLabels) (partialScheduleListOfFin factorLabels) := by
    have : ((E ^ 2 : ℕ) : ℚ) ≤ (clearedIncidenceCollisions (r ^ Q) (edgesOfFin edge)
        (partialScheduleListOfFin varLabels) (partialScheduleListOfFin factorLabels) : ℚ) := by
      have := mul_nonneg hK2.le hnonneg; simp only [Nat.cast_pow]; linarith
    exact_mod_cast this
  rw [clearedIncidencePotential, length_edgesOfFin, Nat.cast_sub hge, Nat.cast_pow, hpot_mul]

private theorem clearedGroupPotential_eq_mul {n Q r : ℕ} (hr : 1 ≤ r)
    (varLabels : Fin n → Option (Fin Q → Fin r)) :
    (clearedGroupPotential n Q r (partialScheduleListOfFin varLabels) : ℚ) =
      (r : ℚ) * partialGroupPotential varLabels := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hcol : (clearedGroupCollisions n Q r (partialScheduleListOfFin varLabels) : ℚ) =
      (r : ℚ) * ∑ t : Fin Q, ∑ v : Fin n, ∑ v' : Fin n,
        partialCoordinateCollision varLabels t v v' := by
    unfold clearedGroupCollisions
    simp only [List.sum_map_range, Nat.cast_sum, clearedCoordCollision_eq_mul hr, Finset.mul_sum]
  have hnonneg : 0 ≤ partialGroupPotential varLabels := by
    rw [partialGroupPotential_eq_expect]
    exact Finset.expect_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => potential_nonneg _
  have hr_pos : (0 : ℚ) < r := by exact_mod_cast hr
  have hpot_mul : (r : ℚ) * partialGroupPotential varLabels =
      (clearedGroupCollisions n Q r (partialScheduleListOfFin varLabels) : ℚ) -
        (Q : ℚ) * (n : ℚ) ^ 2 := by
    rw [partialGroupPotential, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_sub,
      ← hcol]; field_simp [hr_pos.ne']
  have hge : Q * n ^ 2 ≤ clearedGroupCollisions n Q r (partialScheduleListOfFin varLabels) := by
    have : ((Q * n ^ 2 : ℕ) : ℚ) ≤
        (clearedGroupCollisions n Q r (partialScheduleListOfFin varLabels) : ℚ) := by
      have := mul_nonneg hr_pos.le hnonneg; simp only [Nat.cast_mul, Nat.cast_pow]; linarith
    exact_mod_cast this
  rw [clearedGroupPotential, Nat.cast_sub hge, Nat.cast_mul, Nat.cast_pow, hpot_mul]

/-- **Exact cleared-integer score identity**: for any `1 ≤ r`, `normalizedPartialScore` equals
`clearedJointScore / scoreDenom` identically (including when `E = 0`, `C = 0`, `Q = 0`, or
`n = 0`). -/
theorem normalizedPartialScore_eq_clearedJointScore_div {E m n Q r : ℕ} (hr : 1 ≤ r)
    (edge : Fin E → Fin m × Fin n) (varLabels : Fin n → Option (Fin Q → Fin r))
    (factorLabels : Fin m → Option (Fin Q → Fin r)) (C : ℕ) :
    normalizedPartialScore edge varLabels factorLabels C =
      (clearedJointScore n Q r C (edgesOfFin edge)
        (partialScheduleListOfFin varLabels) (partialScheduleListOfFin factorLabels) : ℚ) /
        (scoreDenom E n Q r C : ℚ) := by
  have hinc := clearedIncidencePotential_eq_mul hr edge varLabels factorLabels
  have hgrp := clearedGroupPotential_eq_mul hr varLabels
  have hK0 : ((r ^ Q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.pow_pos hr).ne'
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hm (k : ℕ) : ((max k 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right k 1)).ne'
  rw [normalizedPartialScore, clearedJointScore, length_edgesOfFin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_add, add_div]
  congr 1
  · by_cases hEC : E * C = 0
    · simp only [hEC, ↓reduceIte, (by exact_mod_cast hEC : (E : ℚ) * (C : ℚ) = 0), div_zero,
        Nat.cast_zero, zero_div]
    · have hEC_rat : (E : ℚ) * (C : ℚ) ≠ 0 := by exact_mod_cast hEC
      simp only [hEC, ↓reduceIte, scoreDenom, max_eq_left (Nat.one_le_iff_ne_zero.mpr hEC),
        Nat.cast_mul, Nat.cast_pow, hinc]
      field_simp [hEC_rat, hK0, hr0, hm (Q * n)]
  · by_cases hQn : Q * n = 0
    · simp only [hQn, ↓reduceIte, (by exact_mod_cast hQn : (Q : ℚ) * (n : ℚ) = 0), div_zero,
        Nat.cast_zero, zero_div]
    · have hQn_rat : (Q : ℚ) * (n : ℚ) ≠ 0 := by exact_mod_cast hQn
      simp only [hQn, ↓reduceIte, scoreDenom, max_eq_left (Nat.one_le_iff_ne_zero.mpr hQn),
        Nat.cast_mul, Nat.cast_pow, hgrp]
      field_simp [hQn_rat, hK0, hr0, hm (E * C)]

/-- Strict `<` on `clearedJointScore : ℕ` is equivalent to `<` on `normalizedPartialScore : ℚ`. -/
theorem clearedJointScore_lt_iff_normalizedPartialScore_lt {E m n Q r : ℕ} (hr : 1 ≤ r)
    (edge : Fin E → Fin m × Fin n) (v₁ v₂ : Fin n → Option (Fin Q → Fin r))
    (f₁ f₂ : Fin m → Option (Fin Q → Fin r)) (C : ℕ) :
    clearedJointScore n Q r C (edgesOfFin edge)
        (partialScheduleListOfFin v₁) (partialScheduleListOfFin f₁) <
      clearedJointScore n Q r C (edgesOfFin edge)
        (partialScheduleListOfFin v₂) (partialScheduleListOfFin f₂) ↔
      normalizedPartialScore edge v₁ f₁ C < normalizedPartialScore edge v₂ f₂ C := by
  have hD : (0 : ℚ) < scoreDenom E n Q r C := by exact_mod_cast scoreDenom_pos E n Q hr C
  rw [normalizedPartialScore_eq_clearedJointScore_div hr edge v₁ f₁ C,
    normalizedPartialScore_eq_clearedJointScore_div hr edge v₂ f₂ C,
    div_lt_div_iff_of_pos_right hD, Nat.cast_lt]

/-- Non-strict `≤` on `clearedJointScore : ℕ` is equivalent to `≤` on
`normalizedPartialScore : ℚ`. -/
theorem clearedJointScore_le_iff_normalizedPartialScore_le {E m n Q r : ℕ} (hr : 1 ≤ r)
    (edge : Fin E → Fin m × Fin n) (v₁ v₂ : Fin n → Option (Fin Q → Fin r))
    (f₁ f₂ : Fin m → Option (Fin Q → Fin r)) (C : ℕ) :
    clearedJointScore n Q r C (edgesOfFin edge)
        (partialScheduleListOfFin v₁) (partialScheduleListOfFin f₁) ≤
      clearedJointScore n Q r C (edgesOfFin edge)
        (partialScheduleListOfFin v₂) (partialScheduleListOfFin f₂) ↔
      normalizedPartialScore edge v₁ f₁ C ≤ normalizedPartialScore edge v₂ f₂ C := by
  have hD : (0 : ℚ) < scoreDenom E n Q r C := by exact_mod_cast scoreDenom_pos E n Q hr C
  rw [normalizedPartialScore_eq_clearedJointScore_div hr edge v₁ f₁ C,
    normalizedPartialScore_eq_clearedJointScore_div hr edge v₂ f₂ C,
    div_le_div_iff_of_pos_right hD, Nat.cast_le]

end Cslib.BalancedSchedules
