/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import Mathlib.Tactic.Tauto

/-!
# Shared-register execution histories and Herlihy–Wing linearizability

This module defines client `read` / `write` operation records (`OpKind`, `OpResp`, `OpStatus`,
`OpRecord`), real-time strict precedence (`prec`), sequential atomic register semantics (`seqValid`,
`registerValAfter`), and Herlihy–Wing linearizability (`IsLinearization`, `Linearizable`) on finite
execution histories `List (OpRecord P V)`, together with kernel-reducible `Decidable` instances
(`instDecidableIsEligible`, `instDecidablePrec`, `instDecidableSeqValid`,
`instDecidableIsLinearization`, `instDecidableLinearizable`).

It has no dependency on `AsyncNet` or `OmegaExecution`, allowing history-level reasoning and
decision procedures to be imported independently of the message-passing LTS in
`CslibFrontier.Computability.Distributed.ABD.Basic`.

## Main definitions

* `Cslib.Distributed.ABD.OpKind`, `Cslib.Distributed.ABD.OpResp`,
  `Cslib.Distributed.ABD.OpStatus`, `Cslib.Distributed.ABD.OpRecord`: client register invocations,
  responses, and recorded history entries.
* `Cslib.Distributed.ABD.prec`: real-time strict precedence on `OpRecord` indices (`respStep <
  invStep`).
* `Cslib.Distributed.ABD.seqValid`, `Cslib.Distributed.ABD.registerValAfter`,
  `Cslib.Distributed.ABD.IsLinearization`, `Cslib.Distributed.ABD.Linearizable`: sequential
  register semantics and Herlihy–Wing linearizability of an execution history.

## Main results

* `Cslib.Distributed.ABD.prec_irrefl`, `Cslib.Distributed.ABD.prec_trans`: real-time precedence is
  irreflexive and transitive on well-timed histories.
* `Cslib.Distributed.ABD.idx_lt_of_invStep_lt`: strictly increasing invocation steps imply index
  order from invocation-step order.
* `Cslib.Distributed.ABD.seqValid_iff_registerValAfter`: `seqValid` holds iff every entry in `seq`
  is a completed read or (completed or pending) write and every completed read returns
  `registerValAfter v₀ hist (seq.take k)`.
* `Cslib.Distributed.ABD.IsLinearization.perm_range_of_all_completed`: any linearization of an
  all-completed history is a permutation of `List.range hist.length`.
* `Cslib.Distributed.ABD.instDecidableLinearizable`: computable `Decidable` instance for
  `Linearizable v₀ hist` when `[DecidableEq V]`.

## References

* [H. Attiya, A. Bar-Noy, D. Dolev, *Sharing memory robustly in message-passing
  systems*][AttiyaBarNoyDolev1995]
* [N. A. Lynch, A. A. Shvartsman, *Robust emulation of shared memory using dynamic
  quorum-acknowledged broadcasts*][LynchShvartsman1997]
-/

public section

namespace Cslib.Distributed.ABD

/-! ### Client operations and execution history records -/

/-- Client operation invoked on an emulated shared register. -/
inductive OpKind (V : Type*) where
  /-- Read the current value of the register. -/
  | read
  /-- Write value `v` to the register. -/
  | write (v : V)
  deriving @[expose] DecidableEq

/-- Whether an `OpKind` is a `read`. -/
@[expose] def OpKind.isRead {V : Type*} : OpKind V → Bool
  | .read => true
  | .write _ => false

/-- Completion response emitted by a process for its active client operation. -/
inductive OpResp (V : Type*) where
  /-- Complete an active `read` operation, returning `val`. -/
  | readRet (val : V)
  /-- Complete an active `write` operation. -/
  | writeAck
  deriving @[expose] DecidableEq

/-- Completion status of an invoked register operation in a global execution history. -/
inductive OpStatus (V : Type*) where
  /-- Operation has been invoked and has not yet completed. -/
  | pending
  /-- A `read` operation completed at transition step `respStep`, returning `val`. -/
  | doneRead (respStep : ℕ) (val : V)
  /-- A `write` operation completed at transition step `respStep`. -/
  | doneWrite (respStep : ℕ)
  deriving @[expose] DecidableEq

/-- Transition step at which an operation completed, or `none` if still pending. -/
@[expose] def OpStatus.respStep? {V : Type*} : OpStatus V → Option ℕ
  | .pending => none
  | .doneRead s _ => some s
  | .doneWrite s => some s

/-- Boolean check for whether an operation has completed. -/
@[expose] def OpStatus.isCompleted {V : Type*} (st : OpStatus V) : Bool :=
  st.respStep?.isSome

@[simp]
theorem OpStatus.isCompleted_pending {V : Type*} :
    (OpStatus.pending : OpStatus V).isCompleted = false := rfl

@[simp]
theorem OpStatus.isCompleted_doneRead {V : Type*} (s : ℕ) (v : V) :
    (OpStatus.doneRead s v).isCompleted = true := rfl

@[simp]
theorem OpStatus.isCompleted_doneWrite {V : Type*} (s : ℕ) :
    (OpStatus.doneWrite s : OpStatus V).isCompleted = true := rfl

/-- Record of an invoked client operation in a global execution history. -/
@[ext]
structure OpRecord (P V : Type*) where
  /-- Process that invoked the operation. -/
  caller : P
  /-- Operation invoked (`read` or `write v`). -/
  kind : OpKind V
  /-- Global non-stutter step counter when the operation was invoked. -/
  invStep : ℕ
  /-- Current completion status. -/
  status : OpStatus V
  deriving @[expose] DecidableEq

/-- Check whether an `OpRecord` is a valid participant in a linearization: either a completed
`read`, a completed `write`, or a pending `write`. -/
@[expose] def OpRecord.isEligible {P V : Type*} (rec : OpRecord P V) : Prop :=
  match rec.kind, rec.status with
  | .write _, .doneWrite _ => True
  | .write _, .pending => True
  | .read, .doneRead _ _ => True
  | _, _ => False

instance instDecidableIsEligible {P V : Type*} : (rec : OpRecord P V) → Decidable rec.isEligible
  | ⟨_, .write _, _, .doneWrite _⟩ => isTrue trivial
  | ⟨_, .write _, _, .pending⟩ => isTrue trivial
  | ⟨_, .read, _, .doneRead _ _⟩ => isTrue trivial
  | ⟨_, .write _, _, .doneRead _ _⟩ => isFalse id
  | ⟨_, .read, _, .pending⟩ => isFalse id
  | ⟨_, .read, _, .doneWrite _⟩ => isFalse id

/-! ### Real-time precedence -/

/-- Real-time strict precedence between operations `i` and `j` in `hist`: operation `i` completed at
some step `r` strictly before operation `j` was invoked (`r < hist[j].invStep`). -/
@[expose] def prec {P V : Type*} (hist : List (OpRecord P V)) (i j : ℕ) : Prop :=
  ∃ (hi : i < hist.length) (hj : j < hist.length) (r : ℕ),
    hist[i].status.respStep? = some r ∧ r < hist[j].invStep

instance instDecidablePrec {P V : Type*} (hist : List (OpRecord P V)) (i j : ℕ) :
    Decidable (prec hist i j) :=
  if hi : i < hist.length then
    if hj : j < hist.length then
      match h : hist[i].status.respStep? with
      | none => isFalse fun ⟨_, _, _, hr, _⟩ => by simp [h] at hr
      | some r =>
        decidable_of_iff (r < hist[j].invStep)
          ⟨fun hlt => ⟨hi, hj, r, h, hlt⟩,
           fun ⟨_, _, _, hr, hlt⟩ => by
             rw [h] at hr
             cases hr
             exact hlt⟩
    else isFalse fun ⟨_, hj', _⟩ => hj hj'
  else isFalse fun ⟨hi', _⟩ => hi hi'

/-- Every completed operation in a well-timed history satisfies `invStep ≤ respStep`, making
`prec hist` irreflexive. -/
theorem prec_irrefl {P V : Type*} {hist : List (OpRecord P V)}
    (hwf : ∀ i (hi : i < hist.length) r,
      hist[i].status.respStep? = some r → hist[i].invStep ≤ r)
    (i : ℕ) : ¬ prec hist i i := by
  rintro ⟨hi, _, r, hr, hlt⟩
  exact Nat.lt_irrefl r (lt_of_lt_of_le hlt (hwf i hi r hr))

/-- On any well-timed history (`invStep ≤ respStep` for completed operations), real-time precedence
`prec hist` is transitive. -/
theorem prec_trans {P V : Type*} {hist : List (OpRecord P V)}
    (hwf : ∀ i (hi : i < hist.length) r,
      hist[i].status.respStep? = some r → hist[i].invStep ≤ r)
    {i j k : ℕ} (hij : prec hist i j) (hjk : prec hist j k) : prec hist i k := by
  obtain ⟨hi, hj, ri, hri, hlt1⟩ := hij
  obtain ⟨_, hk, rj, hrj, hlt2⟩ := hjk
  exact ⟨hi, hk, ri, hri, lt_of_lt_of_le hlt1 ((hwf j hj rj hrj).trans (Nat.le_of_lt hlt2))⟩

/-- If invocation steps strictly increase with history index, then `hist[i].invStep <
hist[j].invStep` implies `i < j`. -/
theorem idx_lt_of_invStep_lt {P V : Type*} {hist : List (OpRecord P V)}
    (hmono : ∀ (i j : ℕ) (hij : i < j) (hj : j < hist.length),
      (hist[i]'(hij.trans hj)).invStep < hist[j].invStep)
    {i j : ℕ} (hi : i < hist.length) (hj : j < hist.length)
    (hlt : hist[i].invStep < hist[j].invStep) : i < j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hij
  · exact False.elim (Nat.lt_irrefl _ hlt)
  · exact False.elim (Nat.lt_asymm hlt (hmono j i hji hi))

/-! ### Sequential register semantics -/

/-- Sequential atomic read/write register validity along a list `seq` of operation indices starting
from current value `cur`: each `write v` (completed or pending) updates the register to `v`, and
each completed `read` returns the current register value `cur`. -/
@[expose] def seqValid {P V : Type*} (cur : V) (hist : List (OpRecord P V)) : List ℕ → Prop
  | [] => True
  | i :: rest =>
    ∃ hi : i < hist.length,
      match hist[i].kind, hist[i].status with
      | .write v, .doneWrite _ => seqValid v hist rest
      | .write v, .pending => seqValid v hist rest
      | .read, .doneRead _ r => r = cur ∧ seqValid cur hist rest
      | _, _ => False

instance instDecidableSeqValid {P V : Type*} [DecidableEq V] (cur : V)
    (hist : List (OpRecord P V)) : (seq : List ℕ) → Decidable (seqValid cur hist seq)
  | [] => isTrue trivial
  | i :: rest =>
    if hi : i < hist.length then
      haveI : Decidable
          (match hist[i].kind, hist[i].status with
           | .write v, .doneWrite _ => seqValid v hist rest
           | .write v, .pending => seqValid v hist rest
           | .read, .doneRead _ r => r = cur ∧ seqValid cur hist rest
           | _, _ => False) :=
        match hist[i].kind, hist[i].status with
        | .write v, .doneWrite _ | .write v, .pending => instDecidableSeqValid v hist rest
        | .read, .doneRead _ _ =>
          @instDecidableAnd _ _ inferInstance (instDecidableSeqValid cur hist rest)
        | .write _, .doneRead _ _ | .read, .pending | .read, .doneWrite _ => isFalse id
      decidable_of_iff _ ⟨fun h => ⟨hi, h⟩, fun ⟨_, h⟩ => h⟩
    else
      isFalse fun ⟨hi', _⟩ => hi hi'

/-- Register value produced after sequentially executing a prefix `pref` of operation indices from
initial value `v₀`: the value written by the last `write` in `pref`, or `v₀` if `pref` contains no
`write`. -/
@[expose] def registerValAfter {P V : Type*} (v₀ : V) (hist : List (OpRecord P V))
    (pref : List ℕ) : V :=
  pref.foldl (fun cur i =>
    match hist[i]? with
    | some rec =>
      match rec.kind with
      | .write v => v
      | .read => cur
    | none => cur) v₀

@[simp]
theorem registerValAfter_nil {P V : Type*} (v₀ : V) (hist : List (OpRecord P V)) :
    registerValAfter v₀ hist [] = v₀ := rfl

@[simp]
theorem registerValAfter_cons {P V : Type*} (v₀ : V) (hist : List (OpRecord P V))
    (i : ℕ) (rest : List ℕ) :
    registerValAfter v₀ hist (i :: rest) =
      registerValAfter
        (match hist[i]? with
         | some rec => match rec.kind with | .write v => v | .read => v₀
         | none => v₀) hist rest := rfl

/-- Sequential register evaluation splits across list concatenation. -/
theorem registerValAfter_append {P V : Type*} (v₀ : V) (hist : List (OpRecord P V))
    (l₁ l₂ : List ℕ) :
    registerValAfter v₀ hist (l₁ ++ l₂) =
      registerValAfter (registerValAfter v₀ hist l₁) hist l₂ := by
  simp [registerValAfter, List.foldl_append]

/-- Executing a sequence of read-only operations leaves the register value unchanged. -/
theorem registerValAfter_reads {P V : Type*} {cur : V} {hist : List (OpRecord P V)}
    {l : List ℕ} (hreads : ∀ x ∈ l, ∃ hx : x < hist.length, hist[x].kind = .read) :
    registerValAfter cur hist l = cur := by
  induction l generalizing cur with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hkx⟩ := hreads x List.mem_cons_self
    simp only [registerValAfter_cons, List.getElem?_eq_getElem hx, hkx]
    exact ih fun y hy => hreads y (List.mem_cons_of_mem x hy)

private lemma seqValid_cons_iff {P V : Type*} {cur : V} {hist : List (OpRecord P V)}
    {j : ℕ} {rest : List ℕ} :
    seqValid cur hist (j :: rest) ↔
      ∃ hj : j < hist.length,
        hist[j].isEligible ∧
        (∀ s r, hist[j].status = .doneRead s r → r = cur) ∧
        seqValid (match hist[j].kind with | .write v => v | .read => cur) hist rest := by
  refine ⟨fun ⟨hj, hbody⟩ => ⟨hj, ?_⟩, fun ⟨hj, helig, hrd, hrest⟩ => ⟨hj, ?_⟩⟩
  · revert hbody
    cases hk : hist[j].kind <;> cases hs : hist[j].status <;>
      simp [OpRecord.isEligible, hk, hs]
  · revert helig hrest
    cases hk : hist[j].kind <;> cases hs : hist[j].status <;>
      simp only [OpRecord.isEligible, hk, hs] <;>
      first | exact False.elim | exact fun _ h => h | exact fun _ h => ⟨hrd _ _ hs, h⟩

/-- Sequential register validity composes across list concatenation. -/
theorem seqValid_append {P V : Type*} (cur : V) (hist : List (OpRecord P V))
    (l₁ l₂ : List ℕ) (h₁ : seqValid cur hist l₁)
    (h₂ : seqValid (registerValAfter cur hist l₁) hist l₂) :
    seqValid cur hist (l₁ ++ l₂) := by
  induction l₁ generalizing cur with
  | nil => exact h₂
  | cons j rest ih =>
    rw [seqValid_cons_iff] at h₁
    obtain ⟨hj, helig, hrd, hrest⟩ := h₁
    exact (List.cons_append .. ▸ seqValid_cons_iff).mpr ⟨hj, helig, hrd,
      ih _ hrest (by simpa [registerValAfter_cons, List.getElem?_eq_getElem hj] using h₂)⟩

/-- Appending new records to `hist` does not change `registerValAfter` on an in-bounds prefix. -/
theorem registerValAfter_append_hist {P V : Type*} (cur : V)
    (hist extra : List (OpRecord P V)) {seq : List ℕ}
    (hbound : ∀ i ∈ seq, i < hist.length) :
    registerValAfter cur (hist ++ extra) seq = registerValAfter cur hist seq := by
  induction seq generalizing cur with
  | nil => rfl
  | cons j rest ih =>
    have hj : j < hist.length := hbound j List.mem_cons_self
    have hj' : j < (hist ++ extra).length := lt_of_lt_of_le hj (by simp)
    simp only [registerValAfter_cons, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem hj', List.getElem_append_left hj]
    exact ih _ fun i hi => hbound i (List.mem_cons_of_mem j hi)

/-- Appending new records to `hist` preserves `seqValid`. -/
theorem seqValid_append_hist {P V : Type*} (cur : V)
    (hist extra : List (OpRecord P V)) {seq : List ℕ}
    (h : seqValid cur hist seq) : seqValid cur (hist ++ extra) seq := by
  induction seq generalizing cur with
  | nil => trivial
  | cons j rest ih =>
    rw [seqValid_cons_iff] at h ⊢
    obtain ⟨hj, helig, hrd, hrest⟩ := h
    refine ⟨lt_of_lt_of_le hj (by simp),
      by simpa [List.getElem_append_left hj] using helig,
      by simpa [List.getElem_append_left hj] using hrd,
      by simpa [List.getElem_append_left hj] using ih _ hrest⟩

/-- **Preceding-write characterization of `seqValid`:** a sequence `seq` satisfies `seqValid v₀ hist
seq` if and only if every index in `seq` is an in-bounds eligible operation (completed read,
completed write, or pending write) and every completed read at position `k` returns
`registerValAfter v₀ hist (seq.take k)` (the value written by the immediately preceding write in
`seq`, or `v₀` if no write precedes position `k`). -/
theorem seqValid_iff_registerValAfter {P V : Type*} (v₀ : V) (hist : List (OpRecord P V))
    (seq : List ℕ) :
    seqValid v₀ hist seq ↔
      (∀ i ∈ seq, ∃ hi : i < hist.length, hist[i].isEligible) ∧
      (∀ (k : ℕ) (hk : k < seq.length) (hi : seq[k] < hist.length) (s : ℕ) (r : V),
        hist[seq[k]].status = .doneRead s r →
        r = registerValAfter v₀ hist (seq.take k)) := by
  induction seq generalizing v₀ with
  | nil => simp [seqValid]
  | cons j rest ih =>
    rw [seqValid_cons_iff]
    constructor
    · rintro ⟨hj, helig, hrd0, hrest⟩
      obtain ⟨helig_rest, hrd_rest⟩ := (ih _).mp hrest
      refine ⟨fun i hi => ?_, fun k hk hi s r hst => ?_⟩
      · rcases List.mem_cons.mp hi with rfl | hm
        exacts [⟨hj, helig⟩, helig_rest i hm]
      · cases k with
        | zero => exact hrd0 s r hst
        | succ k' =>
          simpa [registerValAfter_cons, List.getElem?_eq_getElem hj] using
            hrd_rest k' (Nat.lt_of_succ_lt_succ hk) hi s r hst
    · rintro ⟨helig_all, hreads⟩
      obtain ⟨hj, helig⟩ := helig_all j List.mem_cons_self
      refine ⟨hj, helig, fun s r hst => hreads 0 (Nat.zero_lt_succ _) hj s r hst,
        (ih _).mpr ⟨fun i hi => helig_all i (List.mem_cons_of_mem j hi),
          fun k hk hi s r hst => ?_⟩⟩
      simpa [registerValAfter_cons, List.getElem?_eq_getElem hj] using
        hreads (k + 1) (Nat.succ_lt_succ hk) hi s r hst

/-! ### Herlihy–Wing linearizability and decidability -/

/-- `IsLinearization v₀ hist seq` states that `seq` is a valid linearization of execution history
`hist` for an atomic read/write register initialized to `v₀`:

* `nodup`: no operation index appears twice in `seq`;
* `complete`: every completed operation in `hist` appears in `seq`;
* `respects_prec`: if `i, j ∈ seq` and `prec hist i j` (`i` completed strictly before `j` was
  invoked), then `i` precedes `j` in `seq` (`seq.idxOf i < seq.idxOf j`);
* `valid`: `seq` obeys sequential read/write register semantics from `v₀` (and contains only
  completed reads, completed writes, and optionally pending writes). -/
structure IsLinearization {P V : Type*} (v₀ : V) (hist : List (OpRecord P V))
    (seq : List ℕ) : Prop where
  /-- Each operation index occurs at most once. -/
  nodup : seq.Nodup
  /-- Every completed operation is included in the linearization. -/
  complete : ∀ (i : ℕ) (hi : i < hist.length), hist[i].status.isCompleted = true → i ∈ seq
  /-- Real-time precedence is preserved. -/
  respects_prec : ∀ i ∈ seq, ∀ j ∈ seq, prec hist i j → seq.idxOf i < seq.idxOf j
  /-- Sequential read/write register semantics hold from initial value `v₀`. -/
  valid : seqValid v₀ hist seq

instance instDecidableIsLinearization {P V : Type*} [DecidableEq V] (v₀ : V)
    (hist : List (OpRecord P V)) (seq : List ℕ) :
    Decidable (IsLinearization v₀ hist seq) :=
  decidable_of_iff
    (seq.Nodup ∧
      (∀ idx : Fin hist.length, hist[idx.val].status.isCompleted = true → idx.val ∈ seq) ∧
      (∀ i ∈ seq, ∀ j ∈ seq, prec hist i j → seq.idxOf i < seq.idxOf j) ∧
      seqValid v₀ hist seq)
    ⟨fun h => ⟨h.1, fun i hi hc => h.2.1 ⟨i, hi⟩ hc, h.2.2.1, h.2.2.2⟩,
     fun h =>
      ⟨h.nodup, fun idx hc => h.complete idx.val idx.isLt hc, h.respects_prec, h.valid⟩⟩

/-- When every entry in `hist` is completed, any linearization `seq` of `hist` is a permutation of
`List.range hist.length`. -/
theorem IsLinearization.perm_range_of_all_completed {P V : Type*} {v₀ : V}
    {hist : List (OpRecord P V)} {seq : List ℕ} (hlin : IsLinearization v₀ hist seq)
    (hall : ∀ i (hi : i < hist.length), hist[i].status.isCompleted = true) :
    seq.Perm (List.range hist.length) := by
  obtain ⟨hin_bounds, _⟩ := (seqValid_iff_registerValAfter v₀ hist seq).mp hlin.valid
  exact (List.perm_ext_iff_of_nodup hlin.nodup List.nodup_range).mpr fun x =>
    ⟨fun hx => List.mem_range.mpr (hin_bounds x hx).1,
     fun hx => hlin.complete x (List.mem_range.mp hx) (hall x (List.mem_range.mp hx))⟩

/-- An execution history `hist` is *linearizable* (atomic) with initial value `v₀` if there exists
a valid linearization sequence `seq`. -/
@[expose] def Linearizable {P V : Type*} (v₀ : V) (hist : List (OpRecord P V)) : Prop :=
  ∃ seq : List ℕ, IsLinearization v₀ hist seq

/-- The empty execution history is trivially linearizable for every initial value `v₀`. -/
@[simp]
theorem linearizable_nil {P V : Type*} (v₀ : V) : Linearizable v₀ ([] : List (OpRecord P V)) :=
  ⟨[], IsLinearization.mk List.nodup_nil (fun _ hi => by cases hi) (fun _ hm => by cases hm)
    trivial⟩

/-- Insert index `k` at every position in `ys`. Marked `@[expose]` so `instDecidableLinearizable`
reduces completely under `decide` in downstream `module` clients. -/
@[expose] def insertAtAll (k : ℕ) : List ℕ → List (List ℕ)
  | [] => [[k]]
  | y :: ys => (k :: y :: ys) :: (insertAtAll k ys).map (y :: ·)

/-- Enumerate all duplicate-free sequences of indices strictly below `n`. -/
@[expose] def candidateSeqs : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 =>
    let prev := candidateSeqs n
    prev ++ prev.flatMap (insertAtAll n)

private lemma mem_insertAtAll (k : ℕ) (l₁ l₂ : List ℕ) :
    l₁ ++ k :: l₂ ∈ insertAtAll k (l₁ ++ l₂) := by
  induction l₁ with
  | nil => cases l₂ <;> exact List.mem_cons_self
  | cons y l₁ ih => exact List.mem_cons_of_mem _ (List.mem_map_of_mem ih)

/-- Every duplicate-free list of indices strictly below `n` appears in `candidateSeqs n`. -/
theorem mem_candidateSeqs {n : ℕ} {seq : List ℕ}
    (hnd : seq.Nodup) (hlt : ∀ i ∈ seq, i < n) : seq ∈ candidateSeqs n := by
  induction n generalizing seq with
  | zero =>
    cases seq with
    | nil => exact List.mem_singleton_self []
    | cons a _ => exact False.elim (Nat.not_lt_zero a (hlt a List.mem_cons_self))
  | succ n ih =>
    by_cases hn : n ∈ seq
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hn
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp (List.perm_middle.nodup_iff.mp hnd)
      have hlt' : ∀ i ∈ l₁ ++ l₂, i < n := fun i hi =>
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hlt i (by
          simp only [List.mem_append, List.mem_cons] at hi ⊢
          tauto))) fun heq => hnot (heq ▸ hi)
      exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨l₁ ++ l₂, ih hnd' hlt', mem_insertAtAll n l₁ l₂⟩)
    · exact List.mem_append_left _ (ih hnd fun i hi =>
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hlt i hi)) fun heq => hn (heq ▸ hi))

/-- Computable `Decidable` instance for `Linearizable v₀ hist` over finite histories when `V` has
decidable equality, obtained by checking `candidateSeqs hist.length`. -/
instance instDecidableLinearizable {P V : Type*} [DecidableEq V] (v₀ : V)
    (hist : List (OpRecord P V)) : Decidable (Linearizable v₀ hist) :=
  decidable_of_iff
    (∃ seq ∈ candidateSeqs hist.length, IsLinearization v₀ hist seq)
    ⟨fun ⟨seq, _, hlin⟩ => ⟨seq, hlin⟩,
     fun ⟨seq, hlin⟩ =>
       ⟨seq, mem_candidateSeqs hlin.nodup
         (fun i hi => (((seqValid_iff_registerValAfter v₀ hist seq).mp hlin.valid).1 i hi).1),
         hlin⟩⟩

end Cslib.Distributed.ABD
