/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedEntry
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetentionInputProc
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Signed-digit states of the compressed row

Starting from an empty list, each group computes representatives, compares the finite size
and cutoff prefixes, and clamps the updated default and entries. The old-entry lookup at
an omitted endpoint uses the same default stream as a direct default request. Thus two
equal real values need not be identified by equating their digit streams.

## Main definitions

* `ClampedRowDigits.iterate` constructs these streams from the increment streams.

## Main results

* `ClampedRowDigits.iterate_spec` proves that every generated retention bit satisfies the
  group's test and that the resulting streams represent the clamped row and its default.

The group update uses the entry and default formulas from the preceding modules.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic
  NormalizedMoments Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- A compressed row's retained positions, explicit coordinate streams and default stream.
The coordinates are indexed by endpoint and are read only at retained positions. -/
structure ClampedRowDigits (ι : Type) where
  /-- The endpoint at a retained ordinal, with holes. -/
  position : ℕ → Option ι
  /-- The stream computed by the explicit entry update. -/
  coordinate : ι → Fin 2 → ℕ → Dig
  /-- The stream computed by the default update. -/
  defaultDigit : ℕ → Dig

namespace ClampedRowDigits

variable {ι : Type}

open Classical in
/-- Read at a retained ordinal or read the default. A hole returns zero, and the default
has only a first coordinate. -/
@[expose] noncomputable def read (x : ClampedRowDigits ι) (ordinal : Option ℕ)
    (signal : Fin 2) (t : ℕ) : Dig :=
  match ordinal with
  | none => if signal = 0 then x.defaultDigit t else zeroDig
  | some i => (x.position i).elim zeroDig fun y => x.coordinate y signal t

open Classical in
/-- Read the first listed occurrence at the endpoint, or the default on a miss. -/
@[expose] noncomputable def lookup (x : ClampedRowDigits ι) (count : ℕ) (y : ι) :
    Fin 2 → ℕ → Dig :=
  x.read ((List.range count).find? fun i => decide (x.position i = some y))

/-- The arithmetic lookup at a candidate's endpoint uses the same ordinal or default as the
preceding-list search. This equality is between digit streams. -/
theorem lookup_eq_oldEndpointOrdinal (x : ClampedRowDigits ι) {mask : Finset ι}
    {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow mask Δ) (n : ℕ → ℕ) {j c : ℕ}
    {y : ι} (hp : x.position = X.pos n j) (hy : X.cand n j c = some y) :
    x.lookup (CandidateRow.oldLen n j) y = x.read (X.oldEndpointOrdinal n j c) := by
  classical
  unfold lookup CandidateRow.oldEndpointOrdinal
  have he : (fun i => decide (x.position i = some y)) =
      (fun i => decide (X.cand n j c ≠ none ∧ X.cand n j c = X.pos n j i)) := by
    funext i
    simp [hp, hy, eq_comm]
  rw [he]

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
    · simpa only [read, defaultEntry, hν, ↓reduceIte] using hdefault
    · simp [read, defaultEntry, hν, streamVal, zeroDig]
  | some i =>
    have hi := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hy : x.position i = some y := by simpa only [decide_eq_true_eq] using List.find?_some h
    simpa only [read, hy, Option.elim_some] using hentry i hi hy ν

variable {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow mask Δ)
  (K b ηBits M : ℕ) (increment : ℕ → ι → Fin 2 → ℕ → Dig)

open Classical in
private noncomputable def representatives (x : ClampedRowDigits ι) (j : ℕ) : ℕ → Option ι :=
  let cand := candPos (CandidateRow.oldLen (compatibleCapacity K (groups M)) j) x.position
    (X.term j)
  fun c => if IsRep cand c then cand c else none

/-- The input streams of a group from the preceding clamped row and the numbered increment. -/
@[expose] noncomputable def input (x : ClampedRowDigits ι) (K M j : ℕ)
    (increment : ι → Fin 2 → ℕ → Dig) : RetentionInputDigits ι :=
  RetentionInputDigits.ofClamped j (dyadicSlack (groups M) j)
    (x.lookup (CandidateRow.oldLen (compatibleCapacity K (groups M)) j))
    increment x.defaultDigit

private noncomputable def keep (x : ClampedRowDigits ι) (j c : ℕ) : Bool :=
  let n := compatibleCapacity K (groups M)
  let d := dyadicSlack (groups M) j
  let r := x.representatives X K M j
  let v := x.input K M j (increment j)
  v.retains r (n j) (X.count n j) b ηBits d c

/-- The state before group `j`. Only the numbered endpoints of `X` are used.
The comparison computes the actual retention bits. -/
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

/-- Attach the computed retention decisions to the numbered endpoints of a candidate row. -/
noncomputable def candidateRow : CandidateRow mask Δ :=
  { X with keep := fun j c =>
      (iterate X K b ηBits M increment j).keep X K b ηBits M increment j c }

/-- The generated candidate row keeps the original descriptor enumeration. -/
theorem candidateRow_eq :
    let Y := candidateRow X K b ηBits M increment
    Y = { X with keep := Y.keep } := by
  unfold candidateRow
  rfl

private theorem representatives_eq {x : ClampedRowDigits ι} {Y : CandidateRow mask Δ}
    {j : ℕ} (ht : X.term = Y.term)
    (h : x.position = Y.pos (compatibleCapacity K (groups M)) j) :
    x.representatives X K M j = Y.repPos (compatibleCapacity K (groups M)) j := by
  have hc : candPos (CandidateRow.oldLen (compatibleCapacity K (groups M)) j) x.position
      (X.term j) = Y.cand (compatibleCapacity K (groups M)) j := by
    rw [h, ht]
    rfl
  unfold representatives CandidateRow.repPos
  rw [hc]

/-- Every saved list is the retained list of the generated candidate row, with the same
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

/-- The computed retention bit uses the same streams and the same finite cutoff place as
the retention procedure. -/
theorem candidateRow_keep (j c : ℕ) :
    let n := compatibleCapacity K (groups M)
    let Y := candidateRow X K b ηBits M increment
    let x := iterate X K b ηBits M increment j
    let r := Y.repPos n j
    let v := x.input K M j (increment j)
    let d := dyadicSlack (groups M) j
    Y.keep j c = v.retains r (n j) (Y.count n j) b ηBits d c := by
  intro n Y x r v d
  have hrep := representatives_eq X K M (Y := Y) (j := j) rfl
    (iterate_position X K b ηBits M increment j)
  change x.keep X K b ηBits M increment j c = _
  rw [keep, hrep]
  rfl

/-- The clamped-row scan keeps only candidates that represent present endpoints. -/
theorem candidateRow_keep_isRep (j c : ℕ) :
    let n := compatibleCapacity K (groups M)
    let Y := candidateRow X K b ηBits M increment
    Y.keep j c = true → IsRep (Y.cand n j) c := by
  intro n Y hkeep
  have he := candidateRow_keep X K b ηBits M increment j c
  dsimp only at he
  change (candidateRow X K b ηBits M increment).keep j c = true at hkeep
  rw [he] at hkeep
  simp only [RetentionInputDigits.retains, retentionDecision, Bool.and_eq_true,
    CandidateRow.isSome_repPos, decide_eq_true_eq] at hkeep
  exact hkeep.1

/-- The next state's streams are the entry and default updates on the representatives
of the generated candidate row. -/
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

/-- The clamped default and every updated coordinate have stream value in `[-1, 1]`. -/
theorem iterate_norm (j : ℕ) :
    let row := iterate X K b ηBits M increment j
    |streamVal (fun t => (row.defaultDigit t).val)| ≤ 1 ∧
      ∀ y ν, |streamVal (fun t => (row.coordinate y ν t).val)| ≤ 1 := by
  cases j with
  | zero => simp [iterate, streamVal, zeroDig]
  | succ j =>
    obtain ⟨entry, default⟩ := iterate_update X K b ηBits M increment j
    dsimp only at entry default ⊢
    constructor
    · rw [default, RetentionInputDigits.clampedDefaultDigits, shiftClipDigit_value]
      exact abs_shiftClipVal_le_one _ _
    · intro y ν
      rw [entry, RetentionInputDigits.clampedEntryDigits, shiftClipDigit_value]
      exact abs_shiftClipVal_le_one _ _

/-- Reading a retained coordinate, a hole, or the default preserves the unit bound. -/
theorem iterate_read_norm (j : ℕ) (ordinal : Option ℕ) (ν : Fin 2) :
    |streamVal (fun t => ((iterate X K b ηBits M increment j).read ordinal ν t).val)| ≤ 1 := by
  let row := iterate X K b ηBits M increment j
  obtain ⟨hd, hc⟩ := iterate_norm X K b ηBits M increment j
  change |streamVal (fun t => (row.read ordinal ν t).val)| ≤ 1
  cases ordinal with
  | none =>
    by_cases h : ν = 0
    · simpa only [read, h, ↓reduceIte] using hd
    · simp [read, h, streamVal, zeroDig]
  | some i =>
    cases h : row.position i with
    | none => simp [read, h, streamVal, zeroDig]
    | some y => simpa only [read, h, Option.elim_some] using hc y ν

/-- Read the successor state by clamping the selected raw update. The ordinal lookup and
the default branch use the same streams as the group iteration. -/
theorem iterate_read_succ (j : ℕ) (ordinal : Option ℕ) (signal : Fin 2) (t : ℕ) :
    let n := compatibleCapacity K (groups M)
    let Y := candidateRow X K b ηBits M increment
    let d := dyadicSlack (groups M) j
    let f := retentionFloorDigit b ηBits d
    let v := (iterate X K b ηBits M increment j).input K M j (increment j)
    let count := Y.count n j
    let raw := fun i => nthCand count (fun c => Y.keep j c = true) i
    let input := fun c =>
      (Y.repPos n j c).elim (fun _ => zeroDig)
        fun y => v.entryUpdateDigits f (Y.repPos n j) (n j) K count y signal
    (iterate X K b ηBits M increment (j + 1)).read ordinal signal t =
      if ordinal.isNone then
        if signal = 0 then
          shiftClipDigit (3 * d + 3) (v.defaultQuarterDigits f (Y.repPos n j) (n j) K count) t
        else zeroDig
      else (raw (ordinal.getD 0)).elim zeroDig
        (fun c => shiftClipDigit (3 * d + 7) (input c) t) := by
  intro n Y d f v count raw input
  obtain ⟨hentry, hdefault⟩ := iterate_update X K b ηBits M increment j
  cases ordinal with
  | none => exact congrArg (fun s => if signal = 0 then s t else zeroDig) hdefault
  | some i =>
    have hpos := congrFun (iterate_position X K b ηBits M increment (j + 1)) i
    change (iterate X K b ηBits M increment (j + 1)).position i = Y.pos n (j + 1) i at hpos
    rw [CandidateRow.pos_succ] at hpos
    simp only [read, hentry, hpos, Option.isNone_some, Bool.false_eq_true, ite_false,
      Option.getD_some]
    change ((raw i).bind (Y.repPos n j)).elim zeroDig _ = (raw i).elim zeroDig _
    cases hr : raw i with
    | none => rfl
    | some c =>
      cases hc : Y.repPos n j c with
      | none => simpa only [Option.bind_some, hc, Option.elim_none, Option.elim_some, input]
          using (shiftClipDigit_zero (3 * d + 7) t).symm
      | some y =>
        simp only [Option.bind_some, hc, Option.elim_some, input]
        rfl

/-- Prefix comparison establishes the retention test at the current group, given the
canonical values of its two input signals and old default. -/
private theorem tests_next {j : ℕ} (hj : j < groups M)
    (hn : ∀ i, 0 < compatibleCapacity K (groups M) i)
    (hΔ : ∀ y i, |Δ j y i| ≤ clampRange b M j) :
    let n := compatibleCapacity K (groups M)
    let Y := candidateRow X K b ηBits M increment
    let ρ := dyadicFloor (((2 : ℝ) ^ ηBits)⁻¹) (groups M)
    let R := clampRange b M
    let U : ℝ := 2 ^ retentionInputExp b (dyadicSlack (groups M) j)
    let v := (iterate X K b ηBits M increment j).input K M j (increment j)
    (∀ i < j, Y.Tests n (fun _ => K) ρ R i) →
    (∀ y i, U * streamVal (fun t => (v.entry y i t).val) =
      CandidateRow.input mask n (fun _ => K) ρ R Δ j y i) →
    U * streamVal (fun t => (v.oldDefault t).val) =
      (CandidateRow.state mask n (fun _ => K) ρ R Δ j).defaultValue →
    Y.Tests n (fun _ => K) ρ R j := by
  classical
  intro n Y ρ R U v ht hw hz
  let r := Y.repPos n j
  let d := dyadicSlack (groups M) j
  let floor := retentionFloorDigit b ηBits d
  let size (c t : ℕ) := (r c).elim zeroDig fun y => halfSizeDigits (v.entry y) t
  let cutoff := v.cutoff floor r (n j) (Y.count n j)
  let answer (c : ℕ) (q : Unit ⊕ Option (ℕ × ℕ)) (s : Unit) : (Bool ⊕ Dig) × Unit :=
    (match q with
    | .inl () => .inl (r c).isSome
    | .inr (some (0, t)) => .inr (size c t)
    | .inr (some (_, t)) => .inr (cutoff t)
    | .inr none => .inr zeroDig, s)
  let enc := encOption (encPair encNat encNat)
  have henc : ComputableInSpace (some : ℕ × ℕ → Option (ℕ × ℕ))
      (encPair encNat encNat) enc (fun p => (encPair encNat encNat p).length) :=
    budget_optionSome (budget_id (.refl _))
  refine v.tests_of_retentionProc Y b ηBits hj hn hΔ encDig henc () answer ht hw hz
    (fun _ _ => rfl) (fun c _ y hy t _ => ?_) (fun _ _ _ _ _ => rfl)
    (fun _ => rfl) (fun c _ => ?_)
  · change r c = some y at hy
    change ((Sum.inr (size c t) : Bool ⊕ Dig), ()) = _
    simp only [size, hy, Option.elim_some]
  · rw [run_retentionProc encDig henc (b + 2) 6 ηBits d (r c).isSome (size c) cutoff
      (by rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl]
    exact candidateRow_keep X K b ηBits M increment j c

/-- Normalized increment streams give valid retention decisions and exact clamped entries,
including the defaults returned at endpoints omitted from the list. After a group, the
coordinate stream of every endpoint, listed or not, represents its clamped entry. -/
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
  have hR (i : ℕ) : 0 ≤ R i := by unfold R clampRange; positivity
  induction j with
  | zero =>
    simp [iterate, CandidateRow.oldLen, lookup, read, streamVal, zeroDig, clampedIterate]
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
    have htest := tests_next X K b ηBits M increment hj' hn (hΔ j hj') ht hv hvz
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

end ClampedRowDigits

end Matrix.HierarchyParams.H4RankEnvironment
