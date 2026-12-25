/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowReads
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Term

/-!
# The procedures of a group of the clamped row

The final clamped row of a task (`encodedRowDigits`) is computed group by group
(`ClampedRowDigits.iterate`). This file names the reads of one group, all at the source cursor
and by candidate or ordinal, never by endpoint (the space rule of the evaluator: no endpoint is
held across a call):

* `encodedKeep`: the retention bit of a candidate (`ClampedRowDigits.keep`);
* `encodedOldEntry`: the old entry at the representative of a candidate, from the list of the
  previous group or the default (`ClampedRowDigits.lookup`);
* `encodedCandidateEntry`: the input entry of the group at the representative of a candidate, the
  old entry plus the increment;
* `encodedThreshold`: the threshold of the group (`RetentionInputDigits.thresholdDigits`);
* `encodedUpdatedEntry`: the entry after the group at a retained ordinal
  (`RetentionInputDigits.clampedEntryDigits`).

It states them on stored calls (`RowCallData`, through `RowCallData.taskRead` of `RowReads`) and
specifies the procedures that answer them (`KeepProc`, `OldEntryProc`, `CandidateEntryProc`,
`ThresholdProc`, `UpdatedEntryProc`). The group, the candidate or ordinal and the signal are
argument registers (`GroupArgIdx`). The need of a procedure of group `j` at budget `M` is
`α * M - β * d_j + c₀` with `d_j = dyadicSlack (groups M) j`, so that a procedure of group `j`
pays one of group `j - 1` from the margin `β * d_j` (`groupNeed_pred_add_le`).

The final reads of `RowReads` are reads of the last group (`entryOperandRead_eq_updatedEntryRead`),
so the updated entry procedure at the last group is an entry operand procedure
(`UpdatedEntryProc.entryOperandProc`).

## Main definitions

* `encodedGroupDigits`: the clamped row before a group.
* `encodedKeep`, `encodedOldEntry`, `encodedCandidateEntry`, `encodedThreshold`,
  `encodedUpdatedEntry`: the reads of a group.
* `KeepProc`, `OldEntryProc`, `CandidateEntryProc`, `ThresholdProc`, `UpdatedEntryProc`: the
  specifications.

## Main results

* `entryOperandRead_eq_updatedEntryRead`: the entry operand is the first signal of the updated
  entry of the last group.
* `groupNeed_pred_add_le`: the need of a group pays the need of the previous group with the
  margin of the group.
* `UpdatedEntryProc.entryOperandProc`: the updated entry procedure at the last group is an entry
  operand procedure.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

variable {P : ℕ} (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin : ℕ) (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
  (x : ZMod P)

/-! ### The reads of a group of a task -/

section Task

variable [NeZero P]

/-- The increment digits of the groups of a task, as read by `encodedRowDigits`. -/
@[expose] noncomputable def encodedIncrement : ℕ → ZMod P → Fin 2 → ℕ → Dig :=
  fun j y ν => read.incrementDigits p (.ofTask τ) concreteParams.k N M P ζBits c margin
    (ofEnv σ) x.val j y.val ν

/-- The clamped row of a task before the group `j`. -/
@[expose] noncomputable def encodedGroupDigits (j : ℕ) : ClampedRowDigits (ZMod P) :=
  ClampedRowDigits.iterate (encodedCandidateRow read p N τ M σ x) concreteParams.K
    (c + 4 + margin) ηBits M (encodedIncrement read p N ζBits c margin τ M σ x) j

/-- The representatives of the group `j`. -/
@[expose] noncomputable def encodedRep (j : ℕ) : ℕ → Option (ZMod P) :=
  (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).representatives
    (encodedCandidateRow read p N τ M σ x) concreteParams.K M j

/-- The input digits of the group `j`. -/
@[expose] noncomputable def encodedGroupInput (j : ℕ) : RetentionInputDigits (ZMod P) :=
  (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).input concreteParams.K M j
    (encodedIncrement read p N ζBits c margin τ M σ x j)

/-- **The retention bit** of the candidate `c'` of the group `j`. -/
@[expose] noncomputable def encodedKeep (j c' : ℕ) : Bool :=
  (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).keep
    (encodedCandidateRow read p N τ M σ x) concreteParams.K (c + 4 + margin) ηBits M
    (encodedIncrement read p N ζBits c margin τ M σ x) j c'

/-- **The old entry** at the representative of the candidate `c'` of the group `j`: the entry of
the list before the group, or the default; zero without a representative. -/
@[expose] noncomputable def encodedOldEntry (j c' : ℕ) (ν : Fin 2) : ℕ → Dig :=
  (encodedRep read p N ζBits ηBits c margin τ M σ x j c').elim (fun _ => zeroDig) fun y =>
    (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).lookup
      (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j) y ν

/-- **The input entry** at the representative of the candidate `c'` of the group `j`: the old
entry plus the increment of the group, in the group's input unit; zero without a
representative. -/
@[expose] noncomputable def encodedCandidateEntry (j c' : ℕ) (ν : Fin 2) : ℕ → Dig :=
  (encodedRep read p N ζBits ηBits c margin τ M σ x j c').elim (fun _ => zeroDig) fun y =>
    (encodedGroupInput read p N ζBits ηBits c margin τ M σ x j).entry y ν

/-- **The threshold** of the group `j`, in its input unit. -/
@[expose] noncomputable def encodedThreshold (j : ℕ) : ℕ → Dig :=
  let n := compatibleCapacity concreteParams.K (groups M)
  (encodedGroupInput read p N ζBits ηBits c margin τ M σ x j).thresholdDigits
    (retentionFloorDigit (c + 4 + margin) ηBits (dyadicSlack (groups M) j))
    (encodedRep read p N ζBits ηBits c margin τ M σ x j) (n j)
    ((encodedCandidateRow read p N τ M σ x).count n j)

/-- **The updated entry** after the group `j` at the retained ordinal `o`; zero without a
position. -/
@[expose] noncomputable def encodedUpdatedEntry (j o : ℕ) (ν : Fin 2) : ℕ → Dig :=
  let next := encodedGroupDigits read p N ζBits ηBits c margin τ M σ x (j + 1)
  (next.position o).elim (fun _ => zeroDig) fun y => next.coordinate y ν

/-- The retention bits are those of the candidate row generated by `ClampedRowDigits.iterate`. -/
theorem encodedKeep_eq_candidateRow_keep (j c' : ℕ) :
    encodedKeep read p N ζBits ηBits c margin τ M σ x j c' =
      (ClampedRowDigits.candidateRow (encodedCandidateRow read p N τ M σ x) concreteParams.K
        (c + 4 + margin) ηBits M (encodedIncrement read p N ζBits c margin τ M σ x)).keep j
        c' :=
  (ClampedRowDigits.candidateRow_keep_eq_keep ..).symm

/-- Every budget has a last group. -/
private theorem groups_eq_succ : groups M = (groups M - 1) + 1 := by
  simp [groups]

/-- **The entry operand is the first signal of the updated entry of the last group.** -/
theorem firstRankOperand_eq_updatedEntry (i : ℕ) :
    (encodedStreams read p N ζBits ηBits c margin τ M σ x).firstRankOperand
        (encodedPos read p N ζBits ηBits c margin τ M σ x) i =
      encodedUpdatedEntry read p N ζBits ηBits c margin τ M σ x (groups M - 1) i 0 := by
  have h : encodedRowDigits read p N ζBits ηBits c margin τ M σ x =
      encodedGroupDigits read p N ζBits ηBits c margin τ M σ x (groups M) := rfl
  funext t
  simp only [RetentionInputDigits.firstRankOperand, encodedStreams, encodedPos,
    encodedUpdatedEntry, h, ← groups_eq_succ]
  cases (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x (groups M)).position i <;> rfl

end Task

/-! ### Reads on stored calls -/

variable [Fact P.Prime]

/-- **The entry operand is the first signal of the updated entry of the last group**, on every
stored call. -/
theorem entryOperandRead_eq_updatedEntryRead (r : RowCallData concreteParams.m) (z : ℕ) :
    entryOperandRead P read p N ζBits ηBits c margin r z =
      RowCallData.taskRead P r (fun τ M' σ =>
        encodedUpdatedEntry read p N ζBits ηBits c margin τ M' σ z (groups M' - 1) r.port 0)
        fun _ => zeroDig := by
  rw [entryOperandRead, RowCallData.taskRead, RowCallData.taskRead]
  split_ifs
  · exact firstRankOperand_eq_updatedEntry ..
  · rfl

/-! ### Specifications -/

/-- Registers of the arguments of a group procedure besides the row call: the group, the
candidate or ordinal, and the signal. -/
structure GroupArgIdx where
  /-- The group `j`. -/
  group : ℕ
  /-- The candidate or the retained ordinal. -/
  index : ℕ
  /-- The signal `ν`. -/
  signal : ℕ

variable (P) (Q : WithCalls) (w : List Bool) (W G pl d : ℕ) (Ok : List ℕ → Prop)
  (Y : RowCallIdx) (A : RowArgIdx) (E : GroupArgIdx) (J D α β c₀ : ℕ)

/-- The registers of a call at budget `M` and group `j`. -/
@[expose] def GroupArgIdx.At (A : RowArgIdx) (E : GroupArgIdx) (Ok : List ℕ → Prop) (M j : ℕ)
    (g : List ℕ) : Prop :=
  Ok g ∧ g.getD A.budget 0 = M ∧ g.getD E.group 0 = j

/-- The need of a procedure of group `j` at budget `M`. -/
@[expose] def groupNeed (α β c₀ M j : ℕ) : ℕ := α * M - β * dyadicSlack (groups M) j + c₀

omit [Fact P.Prime] in
/-- **The margin of a group.** With `β ≤ α`, the need of a procedure of a group `j > 0` pays one
of the group `j - 1` from the margin `β * dyadicSlack (groups M) j`: the slack of the group
`j - 1` is twice that of `j` and at most `M`, so neither subtraction floors. -/
theorem groupNeed_pred_add_le {α β c₀ M j : ℕ} (hβ : β ≤ α) (hj : 0 < j) (hjM : j < groups M) :
    groupNeed α β c₀ M (j - 1) + β * dyadicSlack (groups M) j ≤ groupNeed α β c₀ M j := by
  have h2 := dyadicSlack_succ (m := groups M) (i := j - 1) (by omega)
  rw [Nat.sub_add_cancel hj] at h2
  have hM : M ≠ 0 := by
    rintro rfl
    simp [groups] at hjM
    omega
  have h0 : dyadicSlack (groups M) (j - 1) ≤ M :=
    calc dyadicSlack (groups M) (j - 1) ≤ dyadicSlack (groups M) 0 :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ Nat.log 2 M := by simp [dyadicSlack, groups]
      _ ≤ M := Nat.pow_log_le_self 2 hM
  have hb : β * dyadicSlack (groups M) (j - 1) ≤ α * M := Nat.mul_le_mul hβ h0
  have e : β * (2 * dyadicSlack (groups M) j) = 2 * (β * dyadicSlack (groups M) j) := by ring
  unfold groupNeed
  rw [h2, e] at hb ⊢
  omega

/-- The signal in its register, `0` or `1`. -/
@[expose] def GroupArgIdx.signalAt (E : GroupArgIdx) (g : List ℕ) : Fin 2 :=
  if g.getD E.signal 0 = 0 then 0 else 1

/-- **The retention procedure.** At every budget `M` and group `j`, the procedure `d` answers
whether the candidate in the index register is retained (`encodedKeep`), with the need
`groupNeed α β c₀ M j`. -/
@[expose] def KeepProc : Prop :=
  ∀ M j, TestProc Q w W G pl d (E.At A Ok M j)
    (fun g => RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
      encodedKeep read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j
        (g.getD E.index 0)) false)
    J (groupNeed α β c₀ M j)

/-- **The old entry procedure.** At every budget `M` and group `j`, the procedure `d` answers the
digits of the old entry at the representative of the candidate in the index register
(`encodedOldEntry`). -/
@[expose] def OldEntryProc : Prop :=
  ∀ M j, DigitProc Q w W G pl d (E.At A Ok M j)
    (fun g t => (RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
      encodedOldEntry read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j (g.getD E.index 0)
        (E.signalAt g)) fun _ => zeroDig) t |>.val) J D (groupNeed α β c₀ M j)

/-- **The candidate entry procedure.** At every budget `M` and group `j`, the procedure `d`
answers the digits of the input entry at the representative of the candidate in the index
register (`encodedCandidateEntry`). -/
@[expose] def CandidateEntryProc : Prop :=
  ∀ M j, DigitProc Q w W G pl d (E.At A Ok M j)
    (fun g t => (RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
      encodedCandidateEntry read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j
        (g.getD E.index 0) (E.signalAt g)) fun _ => zeroDig) t |>.val) J D (groupNeed α β c₀ M j)

/-- **The threshold procedure.** At every budget `M` and group `j`, the procedure `d` answers the
digits of the threshold of the group (`encodedThreshold`). -/
@[expose] def ThresholdProc : Prop :=
  ∀ M j, DigitProc Q w W G pl d (E.At A Ok M j)
    (fun g t => (RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
      encodedThreshold read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j)
        fun _ => zeroDig) t
        |>.val) J D (groupNeed α β c₀ M j)

/-- **The updated entry procedure.** At every budget `M` and group `j`, the procedure `d`
answers the digits of the entry after the group at the retained ordinal in the index register
(`encodedUpdatedEntry`). -/
@[expose] def UpdatedEntryProc : Prop :=
  ∀ M j, DigitProc Q w W G pl d (E.At A Ok M j)
    (fun g t => (RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
      encodedUpdatedEntry read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j
        (g.getD E.index 0)
        (E.signalAt g)) fun _ => zeroDig) t |>.val) J D (groupNeed α β c₀ M j)

/-- **The updated entry procedure at the last group is an entry operand procedure**: at registers
of the last group `groups M - 1` whose index is the port argument and whose signal is `0`, it
answers the entry operand of the row call, within the need `α * M + c₀`. -/
theorem UpdatedEntryProc.entryOperandProc
    (h : UpdatedEntryProc P read p N ζBits ηBits c margin Q w W G pl d Ok Y A E J D α β c₀)
    {Ok' : List ℕ → Prop} (hOk : ∀ g, Ok' g → Ok g ∧
      g.getD E.group 0 = groups (g.getD A.budget 0) - 1 ∧ g.getD E.index 0 = g.getD A.port 0 ∧
      g.getD E.signal 0 = 0) :
    EntryOperandProc P Q w W G pl d Ok' Y A read p J D α c₀ N ζBits ηBits c margin := by
  rintro M g ⟨hg, rfl⟩ t ht
  obtain ⟨hOk, hj, hi, hs⟩ := hOk g hg
  refine ((h _ _ g ⟨hOk, rfl, hj⟩ t ht).mono (by unfold groupNeed; omega)).conseq
    (fun _ h => h) fun y ⟨h₁, h₂⟩ => ⟨h₁, h₂.trans ?_⟩
  simp only [entryOperandRead_eq_updatedEntryRead, GroupArgIdx.signalAt, hs, hi, ite_true]
  rfl

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
