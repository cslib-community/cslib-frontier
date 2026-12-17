/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedUpdateDigits

/-!
# Signed-digit states of the compressed row

Starting from an empty list, each group computes its representatives, the retention bits from
finite prefixes of the sizes and the cutoff, and the digits of the next default and entries.
The old entry at an endpoint omitted from the list is read from the default digits. This file
specifies these digits group by group; no procedure computes them here.

## Main definitions

* `ClampedRowDigits.iterate`: the retained positions and the digits of the clamped row before a
  group, from the digits of the increments.
* `ClampedRowDigits.candidateRow`: a candidate row with the retention bits of `iterate`.
* `ClampedRowDigits.representatives`, `ClampedRowDigits.keep`: the representatives and the
  retention bits of a group, which the procedures of a group read.

## Main results

* `ClampedRowDigits.iterate_position`, `ClampedRowDigits.candidateRow_keep`,
  `ClampedRowDigits.iterate_update`: the lists, the retention bits and the updates of a group.
* `ClampedRowDigits.iterate_spec`: every generated retention bit passes the group's test, and the
  digits represent the clamped row and its default.
* `ClampedRowDigits.iterate_congr`, `ClampedRowDigits.candidateRow_keep_congr`: the digits and the
  retention bits read only the enumeration of the candidate row.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib.RowCompression Cslib.SignedDigitStream NormalizedMoments

/-- A compressed row's retained positions, explicit coordinate digits and default digits.
The coordinates are indexed by endpoint and are read only at retained positions. -/
structure ClampedRowDigits (ι : Type) where
  /-- The endpoint at a retained ordinal, with holes. -/
  position : ℕ → Option ι
  /-- The digits of the entries. -/
  coordinate : ι → Fin 2 → ℕ → Dig
  /-- The digits of the default. -/
  defaultDigit : ℕ → Dig

namespace ClampedRowDigits

variable {ι : Type}

open Classical in
/-- Read the coordinates of the first of the `count` retained positions at the endpoint `y`, or
the default entry, with second signal zero, if no such position exists. -/
@[expose] noncomputable def lookup (x : ClampedRowDigits ι) (count : ℕ) (y : ι) :
    Fin 2 → ℕ → Dig :=
  match (List.range count).find? fun i => decide (x.position i = some y) with
  | none => fun signal => if signal = 0 then x.defaultDigit else fun _ => zeroDig
  | some i => (x.position i).elim (fun _ _ => zeroDig) x.coordinate

private theorem lookup_value (x : ClampedRowDigits ι) {mask : Finset ι}
    {row : ι → Fin 2 → ℝ} {z R : ℝ} {count : ℕ}
    (hlist : PosList mask z row count x.position)
    (hentry : ∀ i < count, ∀ {y}, x.position i = some y → ∀ ν,
      R * streamVal (fun t => (x.coordinate y ν t).val) = row y ν)
    (hdefault : R * streamVal (fun t => (x.defaultDigit t).val) = z)
    (y : ι) (ν : Fin 2) :
    R * streamVal (fun t => (x.lookup count y ν t).val) = row y ν := by
  classical
  unfold lookup
  cases h : (List.range count).find? (fun i => decide (x.position i = some y)) with
  | none =>
    have hy : row y = defaultEntry z := hlist.cover y fun i hi he =>
      (List.find?_eq_none.mp h i (List.mem_range.mpr hi)) (decide_eq_true he)
    rw [hy]
    by_cases hν : ν = 0
    · simpa only [defaultEntry, hν, ↓reduceIte] using hdefault
    · simp [defaultEntry, hν, streamVal, zeroDig]
  | some i =>
    have hi := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hy : x.position i = some y := by simpa only [decide_eq_true_eq] using List.find?_some h
    simpa only [hy, Option.elim_some] using hentry i hi hy ν

variable {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow mask Δ)
  (K b ηBits M : ℕ) (increment : ℕ → ι → Fin 2 → ℕ → Dig)

open Classical in
/-- The representatives of group `j` after the clamped row `x`: the candidates (the old list of
`x` followed by the new terms of `X`) at their first occurrence, and holes elsewhere. -/
@[expose] noncomputable def representatives (x : ClampedRowDigits ι) (j : ℕ) :
    ℕ → Option ι :=
  let cand := candPos (CandidateRow.oldLen (compatibleCapacity K (groups M)) j) x.position
    (X.term j)
  fun c => if IsRep cand c then cand c else none

/-- The input digits of a group from the preceding clamped row and the increment digits. -/
@[expose] noncomputable def input (x : ClampedRowDigits ι) (K M j : ℕ)
    (increment : ι → Fin 2 → ℕ → Dig) : RetentionInputDigits ι :=
  RetentionInputDigits.ofClamped j (dyadicSlack (groups M) j)
    (x.lookup (CandidateRow.oldLen (compatibleCapacity K (groups M)) j))
    increment x.defaultDigit

/-- The retention bit of the candidate `c` of group `j` after the clamped row `x`. -/
@[expose] noncomputable def keep (x : ClampedRowDigits ι) (j c : ℕ) : Bool :=
  let n := compatibleCapacity K (groups M)
  let d := dyadicSlack (groups M) j
  let r := x.representatives X K M j
  let v := x.input K M j (increment j)
  v.retains r (n j) (X.count n j) b ηBits d c

/-- **The digits of the clamped row before group `j`**, from the digits of the increments, with
capacities `compatibleCapacity K (groups M)` and clamp exponent `b`. Only the enumeration of `X`
is read; the retention bits are computed by `RetentionInputDigits.retains`. -/
noncomputable def iterate : ℕ → ClampedRowDigits ι
  | 0 => ⟨fun _ => none, fun _ _ _ => zeroDig, fun _ => zeroDig⟩
  | j + 1 =>
    let x := iterate j
    let n := compatibleCapacity K (groups M)
    let d := dyadicSlack (groups M) j
    let r := x.representatives X K M j
    let v := x.input K M j (increment j)
    let floor := retentionFloorDigit b ηBits d
    ⟨nthPos (X.count n j) (fun c => x.keep X K b ηBits M increment j c = true) r,
      v.clampedEntryDigits floor r (n j) K (X.count n j) d,
      v.clampedDefaultDigits floor r (n j) K (X.count n j) d⟩

/-- The candidate row `X` with the retention bits computed by `iterate`. -/
noncomputable def candidateRow : CandidateRow mask Δ :=
  { X with keep := fun j c =>
      (iterate X K b ηBits M increment j).keep X K b ηBits M increment j c }

/-- The retention bits of the generated candidate row are those of `keep` on `iterate`. -/
theorem candidateRow_keep_eq_keep (j c : ℕ) :
    (candidateRow X K b ηBits M increment).keep j c =
      (iterate X K b ηBits M increment j).keep X K b ηBits M increment j c := by
  unfold candidateRow
  rfl

/-- The generated candidate row keeps the enumeration of `X`. -/
theorem candidateRow_eq :
    let Y := candidateRow X K b ηBits M increment
    Y = { X with keep := Y.keep } := by
  unfold candidateRow
  rfl

/-- The representatives of a clamped row whose list is that of a candidate row are those of the
candidate row. -/
theorem representatives_eq {x : ClampedRowDigits ι} {Y : CandidateRow mask Δ}
    {j : ℕ} (ht : X.term = Y.term)
    (h : x.position = Y.pos (compatibleCapacity K (groups M)) j) :
    x.representatives X K M j = Y.repPos (compatibleCapacity K (groups M)) j := by
  have hc : candPos (CandidateRow.oldLen (compatibleCapacity K (groups M)) j) x.position
      (X.term j) = Y.cand (compatibleCapacity K (groups M)) j := by
    rw [h, ht]
    rfl
  unfold representatives CandidateRow.repPos
  rw [hc]

/-- Every list of `iterate` is the retained list of the generated candidate row, with the same
ordinals and holes. -/
theorem iterate_position (j : ℕ) :
    (iterate X K b ηBits M increment j).position =
      (candidateRow X K b ηBits M increment).pos (compatibleCapacity K (groups M)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let Y := candidateRow X K b ηBits M increment
    let n := compatibleCapacity K (groups M)
    have hrep := representatives_eq X K M (Y := Y) (j := j) rfl ih
    funext o
    rw [CandidateRow.pos_succ]
    change nthPos (X.count n j) (fun c => Y.keep j c = true)
      ((iterate X K b ηBits M increment j).representatives X K M j) o = _
    rw [hrep]
    rfl

/-- The generated retention bits are those of `RetentionInputDigits.retains` on the
representatives of the generated candidate row. -/
theorem candidateRow_keep (j c : ℕ) :
    let n := compatibleCapacity K (groups M)
    let Y := candidateRow X K b ηBits M increment
    let x := iterate X K b ηBits M increment j
    let v := x.input K M j (increment j)
    Y.keep j c = v.retains (Y.repPos n j) (n j) (Y.count n j) b ηBits (dyadicSlack (groups M) j)
      c := by
  intro n Y x v
  have hrep := representatives_eq X K M (Y := Y) (j := j) rfl
    (iterate_position X K b ηBits M increment j)
  change x.keep X K b ηBits M increment j c = _
  rw [keep, hrep]
  rfl

/-- The coordinates and the default after group `j` are the clamped updates of the input of
group `j` on the representatives of the generated candidate row. -/
theorem iterate_update (j : ℕ) :
    let n := compatibleCapacity K (groups M)
    let Y := candidateRow X K b ηBits M increment
    let v := (iterate X K b ηBits M increment j).input K M j (increment j)
    let d := dyadicSlack (groups M) j
    let floor := retentionFloorDigit b ηBits d
    let next := iterate X K b ηBits M increment (j + 1)
    next.coordinate = v.clampedEntryDigits floor (Y.repPos n j) (n j) K (Y.count n j) d ∧
      next.defaultDigit = v.clampedDefaultDigits floor (Y.repPos n j) (n j) K (Y.count n j) d := by
  intro n Y v d floor next
  have hrep := representatives_eq X K M (Y := Y) (j := j) rfl
    (iterate_position X K b ηBits M increment j)
  let r := (iterate X K b ηBits M increment j).representatives X K M j
  change v.clampedEntryDigits floor r (n j) K (X.count n j) d = _ ∧
    v.clampedDefaultDigits floor r (n j) K (X.count n j) d = _
  rw [show r = Y.repPos n j from hrep]
  exact ⟨rfl, rfl⟩

/-- **The digits of the clamped row represent it.** If the increment digits represent the
increments in the groups' clamp units, every generated retention bit passes the group's test,
and after group `j` the coordinate digits of every endpoint, listed or not, the looked-up
entries and the default digits represent the clamped state in the previous clamp unit. -/
theorem iterate_spec (hK : 0 < K)
    (hΔ : ∀ j < groups M, ∀ y i, |Δ j y i| ≤ clampRange b M j)
    (hinc : ∀ j < groups M, ∀ y i,
      clampRange b M j * streamVal (fun t => (increment j y i t).val) = Δ j y i) :
    let n := compatibleCapacity K (groups M)
    let ρ := dyadicFloor (((2 : ℝ) ^ ηBits)⁻¹) (groups M)
    let R := clampRange b M
    let Y := candidateRow X K b ηBits M increment
    ∀ j ≤ groups M,
      let a := CandidateRow.state mask n (fun _ => K) ρ R Δ j
      let x := iterate X K b ηBits M increment j
      (∀ i < j, Y.Tests n (fun _ => K) ρ R i) ∧
        (∀ y i, R (j - 1) * streamVal (fun t =>
          (x.lookup (CandidateRow.oldLen n j) y i t).val) = a.row y i) ∧
        R (j - 1) * streamVal (fun t => (x.defaultDigit t).val) = a.defaultValue ∧
        (0 < j → ∀ y i, R (j - 1) * streamVal (fun t => (x.coordinate y i t).val) =
          a.row y i) := by
  classical
  intro n ρ R Y j hj
  have hn (i : ℕ) : 0 < n i := hK.trans_le (compatibleCapacity_bounds K (groups M) i).1
  have hR (i : ℕ) : 0 ≤ R i := by
    unfold R clampRange
    positivity
  induction j with
  | zero =>
    simp [iterate, CandidateRow.oldLen, lookup, streamVal, zeroDig, clampedIterate]
  | succ j ih =>
    have hj' : j < groups M := hj
    obtain ⟨ht, hw, hz, -⟩ := ih hj'.le
    let x := iterate X K b ηBits M increment j
    let v := x.input K M j (increment j)
    let d := dyadicSlack (groups M) j
    let floor := retentionFloorDigit b ηBits d
    have hρ : |ρ j| ≤ 1 := by
      let η := ((2 : ℝ) ^ ηBits)⁻¹
      have hη : η ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      rw [abs_of_nonneg (dyadicFloor_nonneg (by positivity) ..)]
      have hf := dyadicFloor_le_scale_div (show 0 ≤ η by positivity) (groups M) j
      change dyadicFloor η (groups M) j ≤ 1
      linarith
    obtain ⟨hv, hvz⟩ := RetentionInputDigits.ofClamped_values
      (mask := mask) (n := n) (K := fun _ => K) (ρ := ρ) (b := b) hj'
      (x.lookup (CandidateRow.oldLen n j)) (increment j) x.defaultDigit (hΔ j hj')
      (fun _ => hw) (fun _ => hz) (hinc j hj')
    have hfloor := retentionFloorDigit_value b ηBits (groups M) j
    have htest : Y.Tests n (fun _ => K) ρ R j :=
      v.tests_of_retains Y b ηBits hj' hn (hΔ j hj') ht hv hvz
        fun c _ => candidateRow_keep X K b ηBits M increment j c
    have htests : ∀ i < j + 1, Y.Tests n (fun _ => K) ρ R i := by
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact ht i hi
      · exact htest
    have hentry (y : ι) (i : Fin 2) := v.clampedEntryDigits_value floor Y b hj' hn
      (fun _ => hK) ht (hΔ j hj') hρ y i hv hvz hfloor
    have hdefault := v.clampedDefaultDigits_value floor Y b hj' hn
      (fun _ => hK) ht (hΔ j hj') hρ hv hvz hfloor
    let next := iterate X K b ηBits M increment (j + 1)
    obtain ⟨hcoord, hdef⟩ := iterate_update X K b ηBits M increment j
    have hp : next.position = Y.pos n (j + 1) := iterate_position X K b ηBits M increment _
    have hl := Y.posList hn hR (j + 1) htests
    rw [← hp] at hl
    have hnext (y : ι) (i : Fin 2) :
        R j * streamVal (fun t => (next.coordinate y i t).val) =
          (CandidateRow.state mask n (fun _ => K) ρ R Δ (j + 1)).row y i := by
      change next.coordinate = _ at hcoord
      rw [hcoord]
      exact hentry y i
    have hd :
        R j * streamVal (fun t => (next.defaultDigit t).val) =
          (CandidateRow.state mask n (fun _ => K) ρ R Δ (j + 1)).defaultValue := by
      change next.defaultDigit = _ at hdef
      rw [hdef]
      exact hdefault
    exact ⟨htests, next.lookup_value hl (fun _ _ _ _ => hnext _) hd, hd, fun _ => hnext⟩

/-- `iterate` reads only the enumeration of its candidate row. -/
theorem iterate_congr {s s' : Finset ι} {Δ Δ' : ℕ → ι → Fin 2 → ℝ}
    (X : CandidateRow s Δ) (Y : CandidateRow s' Δ')
    (hc : X.terms = Y.terms) (ht : X.term = Y.term) (K b ηBits M : ℕ)
    (increment : ℕ → ι → Fin 2 → ℕ → Dig) :
    iterate X K b ηBits M increment = iterate Y K b ηBits M increment := by
  revert hc ht
  obtain ⟨terms, term, keep, -, -⟩ := X
  obtain ⟨terms', term', keep', -, -⟩ := Y
  rintro ⟨⟩ ⟨⟩
  funext j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate, iterate, ih]
    rfl

/-- The generated retention bits read only the enumeration of the candidate row. -/
theorem candidateRow_keep_congr {s s' : Finset ι} {Δ Δ' : ℕ → ι → Fin 2 → ℝ}
    (X : CandidateRow s Δ) (Y : CandidateRow s' Δ')
    (hc : X.terms = Y.terms) (ht : X.term = Y.term) (K b ηBits M : ℕ)
    (increment : ℕ → ι → Fin 2 → ℕ → Dig) :
    (candidateRow X K b ηBits M increment).keep =
      (candidateRow Y K b ηBits M increment).keep := by
  have hiter := iterate_congr X Y hc ht K b ηBits M increment
  revert hc ht hiter
  obtain ⟨terms, term, keep, -, -⟩ := X
  obtain ⟨terms', term', keep', -, -⟩ := Y
  rintro ⟨⟩ ⟨⟩ hiter
  funext j c
  change ClampedRowDigits.keep _ K b ηBits M increment _ j c =
    ClampedRowDigits.keep _ K b ηBits M increment _ j c
  rw [hiter]
  rfl

end ClampedRowDigits

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
