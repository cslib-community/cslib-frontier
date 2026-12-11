/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.Grid
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max

/-!
# Deque operations, signed lifetime traces, and `24315`-pattern avoidance

This module formalizes the four comparison-based double-ended queue operations (`DequeOp`),
legality and draining of operation sequences (`Legal`, `drain`), signed lifetime labeling of deque
histories (`LifetimeRow`, `EndpointData`, `Labeled`), and the geometric address embedding
(`Labeled.book`, `Labeled.accesses`) proving that every drained lifetime trace avoids the
5-element permutation pattern `24315` (`Labeled.avoids24315`).

## Main definitions

* `Cslib.DataStructure.SplayTree.Deque.DequeOp`, `KeyedOp`, `KeyedOp.live`, `KeyedOp.next`,
  `KeyedOp.Allowed`, `Legal`, `finalCount`, `pushCount`, `drain`: deque operation syntax, keyed
  commands with endpoint legality, size-based legality, and draining suffix.
* `Cslib.DataStructure.SplayTree.Deque.LifetimeRow`, `LifetimeRow.cmd`, `Fits`, `EndpointData`,
  `Labeled`: signed lifetime labeling by remaining rows at deletion.
* `Cslib.DataStructure.SplayTree.Deque.addresses`, `coreAddress`, `Labeled.book`,
  `Labeled.request`, `Labeled.accesses`: order-isomorphic column encoding of raw timestamps.
* `Cslib.DataStructure.SplayTree.Deque.pattern24315`: permutation pattern `24315` on `Fin 5`.

## Main results

* `Cslib.DataStructure.SplayTree.Deque.exists_labeled_drain`: every legal deque word admits a
  labeled lifetime trace after draining remaining keys.
* `Cslib.DataStructure.SplayTree.Deque.Labeled.avoids24315`: the access sequence induced by any
  labeled lifetime trace avoids `pattern24315`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Deque

open Cslib.PermutationPattern
open Cslib.DataStructure.SplayTree.Geometry (initialGrid mem_initialGrid_iff)

/-! ### Deque operations, legality, and draining -/

/-- The four comparison-based double-ended queue operations. -/
inductive DequeOp where
  /-- Insert a new minimum key. -/
  | pushMin
  /-- Insert a new maximum key. -/
  | pushMax
  /-- Delete and return the current minimum key. -/
  | popMin
  /-- Delete and return the current maximum key. -/
  | popMax
  deriving DecidableEq, Repr, Inhabited

namespace DequeOp

/-- `true` on `pushMin` and `pushMax`, `false` on `popMin` and `popMax`. -/
@[expose] def isPush : DequeOp → Bool
  | pushMin | pushMax => true
  | popMin | popMax => false

/-- `true` on minimum-end operations, `false` on maximum-end operations. -/
@[expose] def isMin : DequeOp → Bool
  | pushMin | popMin => true
  | pushMax | popMax => false

/-- Number of live keys after executing `op` on a deque of size `n`. -/
@[expose] def nextCount (op : DequeOp) (n : ℕ) : ℕ :=
  if op.isPush then n + 1 else n - 1

end DequeOp

/-- A physical deque operation paired with its key. On splay executions (`dequeStep`,
`keyedDequeRotations`, `keyedDequeCost`), pushes insert `key` whereas pops ignore `key` and pop
the tree's minimum or maximum node directly; on physical traces (`KeyedOp.Allowed`,
`Physical.Legal`), `KeyedOp.Allowed` constrains `key` to the active endpoint of `o.live s`. -/
structure KeyedOp (α : Type*) where
  /-- The endpoint operation (`pushMin`, `pushMax`, `popMin`, or `popMax`). -/
  op : DequeOp
  /-- The physical key being pushed (and tracked at the popped endpoint by `KeyedOp.Allowed`). -/
  key : α
  deriving Repr, DecidableEq

namespace KeyedOp

section Transitions

variable {α : Type*} [DecidableEq α]

/-- Keys active during a single keyed operation `o` on live set `s`. -/
@[expose] def live (o : KeyedOp α) (s : Finset α) : Finset α :=
  insert o.key s

/-- Live set immediately after executing keyed operation `o` on `s`. -/
@[expose] def next (o : KeyedOp α) (s : Finset α) : Finset α :=
  if o.op.isPush then insert o.key s else s.erase o.key

/-- Endpoint legality conditions for keyed operation `o` on live set `s`. -/
structure Allowed [LE α] (o : KeyedOp α) (s : Finset α) : Prop where
  /-- Pushes introduce a key outside `s`; pops remove a key already in `s`. -/
  membership : o.key ∈ s ↔ o.op.isPush = false
  /-- Minimum-end operations act on the least element of `o.live s`. -/
  min_le : o.op.isMin = true → ∀ z ∈ o.live s, o.key ≤ z
  /-- Maximum-end operations act on the greatest element of `o.live s`. -/
  le_max : o.op.isMin = false → ∀ z ∈ o.live s, z ≤ o.key

end Transitions

end KeyedOp

/-- Legality of a deque operation sequence starting from `n` live elements: pops never occur on
an empty deque. -/
@[expose] def Legal (n : ℕ) : List DequeOp → Prop
  | [] => True
  | op :: ops => (op.isPush = true ∨ 0 < n) ∧ Legal (op.nextCount n) ops

/-- Number of live elements remaining after executing `ops` from `n` elements. -/
@[expose] def finalCount (n : ℕ) : List DequeOp → ℕ
  | [] => n
  | op :: ops => finalCount (op.nextCount n) ops

/-- Number of push operations in `ops`. -/
@[expose] def pushCount (ops : List DequeOp) : ℕ :=
  ops.countP DequeOp.isPush

/-- Append enough `popMin` operations to drain every surviving element. -/
@[expose] def drain (n : ℕ) (ops : List DequeOp) : List DequeOp :=
  ops ++ List.replicate (finalCount n ops) .popMin

private theorem finalCount_append (n : ℕ) (xs ys : List DequeOp) :
    finalCount n (xs ++ ys) = finalCount (finalCount n xs) ys := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- Appending preserves legality by chaining through `finalCount`. -/
theorem legal_append (n : ℕ) (xs ys : List DequeOp) :
    Legal n (xs ++ ys) ↔ Legal n xs ∧ Legal (finalCount n xs) ys := by
  induction xs generalizing n with
  | nil => simp [Legal, finalCount]
  | cons x xs ih => simp [Legal, finalCount, ih, and_assoc]

private theorem replicate_popMin (n : ℕ) :
    Legal n (List.replicate n .popMin) ∧ finalCount n (List.replicate n .popMin) = 0 := by
  induction n with
  | zero => simp [Legal, finalCount]
  | succ n ih =>
    simpa [List.replicate_succ, Legal, finalCount, DequeOp.nextCount, DequeOp.isPush] using ih

private theorem legal_drain {n : ℕ} {xs : List DequeOp} (h : Legal n xs) : Legal n (drain n xs) :=
  (legal_append ..).2 ⟨h, (replicate_popMin _).1⟩

private theorem finalCount_drain (n : ℕ) (xs : List DequeOp) : finalCount n (drain n xs) = 0 := by
  unfold drain
  rw [finalCount_append]
  exact (replicate_popMin _).2

private theorem length_add_finalCount {n : ℕ} {xs : List DequeOp} (h : Legal n xs) :
    xs.length + finalCount n xs = n + 2 * pushCount xs := by
  induction xs generalizing n with
  | nil => simp [pushCount, finalCount]
  | cons x xs ih =>
    obtain ⟨hop, hs⟩ := h
    have e := ih hs
    cases x <;> (
      simp [finalCount, DequeOp.nextCount, DequeOp.isPush, pushCount, List.countP_cons] at e hop ⊢
      omega)

/-- Draining a legal operation sequence produces length `n + 2 * pushCount xs`. -/
theorem length_drain {n : ℕ} {xs : List DequeOp} (h : Legal n xs) :
    (drain n xs).length = n + 2 * pushCount xs := by
  simpa [drain] using length_add_finalCount h

/-! ### Signed lifetime labeling -/

/-- One row of a signed lifetime trace: operation, signed lifetime label, and incoming live set. -/
structure LifetimeRow where
  /-- Deque operation executed on this row. -/
  op : DequeOp
  /-- Signed lifetime label (`±(remaining + 1)` at deletion). -/
  key : ℤ
  /-- Set of signed lifetime labels live immediately before this row. -/
  before : Finset ℤ
  deriving DecidableEq, Inhabited

namespace LifetimeRow

/-- View this signed lifetime row as a `KeyedOp ℤ`. -/
@[expose] def cmd (r : LifetimeRow) : KeyedOp ℤ :=
  ⟨r.op, r.key⟩

/-- Signed labels active during this row (the incoming live set together with `key`). -/
@[expose] def live (r : LifetimeRow) : Finset ℤ :=
  r.cmd.live r.before

/-- Signed labels remaining live immediately after this row. -/
@[expose] def after (r : LifetimeRow) : Finset ℤ :=
  r.cmd.next r.before

/-- Two adjacent addresses per lifetime key, placing the birth address before the death address. -/
@[expose] def raw (r : LifetimeRow) : ℤ :=
  2 * r.key + if r.op.isPush then 0 else 1

end LifetimeRow

/-- Label `k` lies in the symmetric window `[-t, t]`. -/
@[expose] def Fits (k : ℤ) (t : ℕ) : Prop :=
  -(t : ℤ) ≤ k ∧ k ≤ t

/-- `Fits k` is monotone in the remaining-row bound. -/
theorem Fits.mono {k : ℤ} {s t : ℕ} (h : Fits k s) (hst : s ≤ t) : Fits k t := by
  unfold Fits at *
  omega

/-- Local validity of a signed `LifetimeRow` when `t` rows remain after it. -/
structure EndpointData (r : LifetimeRow) (t : ℕ) : Prop where
  /-- Keyed endpoint legality (`r.cmd.Allowed r.before`). -/
  allowed : r.cmd.Allowed r.before
  /-- All active labels fit within `[-(t + 1), t + 1]`. -/
  bounds : ∀ z ∈ r.live, Fits z (t + 1)
  /-- Deleted labels are stamped with `-(t + 1)` on `popMin` and `+(t + 1)` on `popMax`. -/
  deletion : r.op.isPush = false →
    r.key = if r.op.isMin then -((t + 1 : ℕ) : ℤ) else ((t + 1 : ℕ) : ℤ)

/-- Inductive certificate that a list of `LifetimeRow`s forms a valid drained lifetime trace
starting from live set `s`. -/
inductive Labeled : Finset ℤ → List LifetimeRow → Prop
  /-- Empty trace starting from an empty live set. -/
  | nil : Labeled ∅ []
  /-- Prepend one valid row `r` transitioning `r.before` to `r.after`. -/
  | cons {r : LifetimeRow} {rs : List LifetimeRow} :
      EndpointData r rs.length → Labeled r.after rs → Labeled r.before (r :: rs)

namespace Labeled

/-- Every initial label in `s` fits within `[-rs.length, rs.length]`. -/
theorem bounds {s : Finset ℤ} {rs : List LifetimeRow} (h : Labeled s rs) :
    ∀ k ∈ s, Fits k rs.length := by
  cases h with
  | nil => simp
  | cons v _ => exact fun k hk => v.bounds k (Finset.mem_insert_of_mem hk)

end Labeled

private def birth (op : DequeOp) (k : ℤ) (s : Finset ℤ) : LifetimeRow :=
  ⟨op, k, s.erase k⟩

private def death (op : DequeOp) (k : ℤ) (s : Finset ℤ) : LifetimeRow :=
  ⟨op, k, insert k s⟩

private theorem birthRow {s : Finset ℤ} {rs : List LifetimeRow} (hs : Labeled s rs)
    {op : DequeOp} (hp : op.isPush = true) {k : ℤ} (hk : k ∈ s)
    (hl : op.isMin = true → ∀ z ∈ s, k ≤ z)
    (hr : op.isMin = false → ∀ z ∈ s, z ≤ k) :
    Labeled (s.erase k) (birth op k s :: rs) := by
  have hlive : (birth op k s).live = s := by
    simp [birth, LifetimeRow.live, LifetimeRow.cmd, KeyedOp.live, hk]
  have ha : (birth op k s).after = s := by
    simp [birth, LifetimeRow.after, LifetimeRow.cmd, KeyedOp.next, hp, hk]
  apply Labeled.cons (r := birth op k s) _ (ha.symm ▸ hs)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [birth, LifetimeRow.cmd, hp]
  · change op.isMin = true → ∀ z ∈ (birth op k s).live, k ≤ z
    rw [hlive]; exact hl
  · change op.isMin = false → ∀ z ∈ (birth op k s).live, z ≤ k
    rw [hlive]; exact hr
  · rw [hlive]
    exact fun z hz => (hs.bounds z hz).mono (by omega)
  · simp [birth, hp]

private theorem deathRow {s : Finset ℤ} {rs : List LifetimeRow} (hs : Labeled s rs)
    {op : DequeOp} (hp : op.isPush = false) (k : ℤ)
    (hk : k = if op.isMin then -((rs.length + 1 : ℕ) : ℤ) else ((rs.length + 1 : ℕ) : ℤ)) :
    k ∉ s ∧ Labeled (insert k s) (death op k s :: rs) := by
  have hnot : ¬ Fits k rs.length := by
    unfold Fits
    split at hk <;> omega
  have fresh : k ∉ s := fun e => hnot (hs.bounds k e)
  have ha : (death op k s).after = s := by
    simp [death, LifetimeRow.after, LifetimeRow.cmd, KeyedOp.next, hp, fresh]
  refine ⟨fresh, Labeled.cons (r := death op k s) ?_ (ha.symm ▸ hs)⟩
  have hlive : (death op k s).live = insert k s := by
    simp [death, LifetimeRow.live, LifetimeRow.cmd, KeyedOp.live]
  refine ⟨⟨by simp [death, LifetimeRow.cmd, hp], ?_, ?_⟩, ?_, fun _ => hk⟩
  · change op.isMin = true → ∀ z ∈ (death op k s).live, k ≤ z
    intro hm z hz
    rw [hlive, Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · rfl
    · have h := (hs.bounds z hz).1
      simp only [hm, ↓reduceIte] at hk
      change k ≤ z
      omega
  · change op.isMin = false → ∀ z ∈ (death op k s).live, z ≤ k
    intro hm z hz
    rw [hlive, Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · rfl
    · have h := (hs.bounds z hz).2
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at hk
      change z ≤ k
      omega
  · intro z hz
    rw [hlive, Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · unfold Fits
      split at hk <;> omega
    · exact (hs.bounds z hz).mono (by omega)

/-- Reconstruct signed lifetime labels backwards from a drained legal operation word. -/
private theorem exists_labeled_of_finalCount_zero {n : ℕ} {ops : List DequeOp}
    (h : Legal n ops) (he : finalCount n ops = 0) :
    ∃ s rs, Labeled s rs ∧ s.card = n ∧ rs.map LifetimeRow.op = ops := by
  induction ops generalizing n with
  | nil => exact ⟨∅, [], .nil, by simpa [finalCount] using he.symm, rfl⟩
  | cons op ops ih =>
    obtain ⟨hsize, htail⟩ := h
    obtain ⟨s, rs, hs, hc, hm⟩ := ih htail he
    by_cases hp : op.isPush = true
    · have hc' : s.card = n + 1 := by simpa [DequeOp.nextCount, hp] using hc
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      by_cases he' : op.isMin = true
      · let k := s.min' hne
        have hk : k ∈ s := s.min'_mem hne
        exact ⟨_, _, birthRow hs hp hk (fun _ => s.min'_le) (by simp [he']),
          by rw [Finset.card_erase_of_mem hk, hc']; omega, by simp [birth, hm]⟩
      · let k := s.max' hne
        have hk : k ∈ s := s.max'_mem hne
        exact ⟨_, _, birthRow hs hp hk (by simp [he']) (fun _ => s.le_max'),
          by rw [Finset.card_erase_of_mem hk, hc']; omega, by simp [birth, hm]⟩
    · have hp' : op.isPush = false := Bool.eq_false_iff.mpr hp
      have hc' : s.card = n - 1 := by simpa [DequeOp.nextCount, hp'] using hc
      have hn : 0 < n := hsize.resolve_left hp
      obtain ⟨fresh, ok⟩ := deathRow hs hp' _ rfl
      exact ⟨_, _, ok, by rw [Finset.card_insert_of_notMem fresh]; omega, by simp [death, hm]⟩

/-- Every legal deque operation sequence extends via `drain` to a valid signed lifetime trace. -/
theorem exists_labeled_drain {n : ℕ} {ops : List DequeOp} (h : Legal n ops) :
    ∃ s rs, Labeled s rs ∧ s.card = n ∧ rs.map LifetimeRow.op = drain n ops :=
  exists_labeled_of_finalCount_zero (legal_drain h) (finalCount_drain ..)

/-! ### Ordering and `24315`-avoidance -/

section Order

variable {s : Finset ℤ} {rs : List LifetimeRow}

/-- An active label either survives into `r.after` or expires at this row. -/
theorem EndpointData.next {r : LifetimeRow} {t : ℕ} (v : EndpointData r t)
    {k : ℤ} (hk : k ∈ r.live) : k ∈ r.after ∨ ¬ Fits k t := by
  by_cases hp : r.op.isPush = true
  · left
    simpa [LifetimeRow.after, LifetimeRow.live, LifetimeRow.cmd, KeyedOp.next, KeyedOp.live, hp]
      using hk
  · have hpop : r.op.isPush = false := Bool.eq_false_iff.mpr hp
    by_cases he : k = r.key
    · right
      rw [he, v.deletion hpop]
      unfold Fits
      split <;> omega
    · left
      simpa [LifetimeRow.live, LifetimeRow.after, LifetimeRow.cmd, KeyedOp.live, KeyedOp.next,
        hpop, he] using hk

namespace Labeled

/-- Every row `rs[i]` satisfies `EndpointData` for the remaining `rs.length - (i + 1)` rows. -/
theorem atRow (h : Labeled s rs) (i : ℕ) (hi : i < rs.length) :
    EndpointData rs[i] (rs.length - (i + 1)) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons v _ ih =>
    cases i with
    | zero => simpa using v
    | succ i => simpa using ih i (by simpa using hi)

/-- Every active label at row `i` fits within `[-(rs.length - i), rs.length - i]`. -/
theorem fitsAt (h : Labeled s rs) (i : ℕ) (hi : i < rs.length) {k : ℤ}
    (hk : k ∈ rs[i].live) : Fits k (rs.length - i) := by
  have e := (h.atRow i hi).bounds k hk
  have hsub : rs.length - (i + 1) + 1 = rs.length - i := by omega
  rwa [hsub] at e

private theorem before_of_start (h : Labeled s rs) {k : ℤ} (hk : k ∈ s)
    (j : ℕ) (hj : j < rs.length) (hf : Fits k (rs.length - j)) : k ∈ rs[j].before := by
  induction h generalizing j with
  | nil => simp at hj
  | @cons r rs v _ ih =>
    cases j with
    | zero => exact hk
    | succ j =>
      have hfit : Fits k (rs.length - j) := by simpa using hf
      have hn := (v.next (Finset.mem_insert_of_mem hk)).resolve_right
        (not_not_intro (hfit.mono (Nat.sub_le ..)))
      exact ih hn j (by simpa using hj) hfit

/-- A lifetime seen earlier which still fits the current time interval is present before row `j`. -/
theorem before_of_live (h : Labeled s rs) (i j : ℕ) (hij : i < j) (hj : j < rs.length)
    {k : ℤ} (hk : k ∈ (rs[i]'(by omega)).live) (hf : Fits k (rs.length - j)) :
    k ∈ rs[j].before := by
  induction h generalizing i j with
  | nil => simp at hj
  | @cons r rs v ht ih =>
    cases j with
    | zero => omega
    | succ j =>
      have hfit : Fits k (rs.length - j) := by simpa using hf
      cases i with
      | zero =>
        have hn := (v.next hk).resolve_right (not_not_intro (hfit.mono (Nat.sub_le ..)))
        exact ht.before_of_start hn j (by simpa using hj) hfit
      | succ i => exact ih i j (by omega) (by simpa using hj) hk hfit

/-- Every live lifetime has a closing pop operation in `rs`. -/
private theorem death_from_start (h : Labeled s rs) {k : ℤ} (hk : k ∈ s) :
    ∃ r ∈ rs, r.key = k ∧ r.op.isPush = false := by
  induction h with
  | nil => simp at hk
  | @cons r rs v _ ih =>
    by_cases he : r.key = k
    · exact ⟨r, by simp, he,
        v.allowed.membership.mp (show r.cmd.key ∈ r.before by simpa [LifetimeRow.cmd, he] using hk)⟩
    · have hn : k ∈ r.after := by
        unfold LifetimeRow.after LifetimeRow.cmd KeyedOp.next
        split <;> simp [hk, Ne.symm he]
      obtain ⟨d, hd, hdk, hdop⟩ := ih hn
      exact ⟨d, List.mem_cons_of_mem _ hd, hdk, hdop⟩

private theorem raw_range (r : LifetimeRow) : 2 * r.key ≤ r.raw ∧ r.raw ≤ 2 * r.key + 1 := by
  unfold LifetimeRow.raw
  split <;> omega

private theorem raw_injective (h : Labeled s rs) (i j : ℕ) (hij : i < j) (hj : j < rs.length) :
    (rs[i]'(by omega)).raw ≠ rs[j].raw := by
  let a := rs[i]'(by omega)
  let b := rs[j]
  change a.raw ≠ b.raw
  intro he
  have ha := raw_range a
  have hb := raw_range b
  have hk : a.key = b.key := by omega
  have hbfit := h.fitsAt j hj (Finset.mem_insert_self b.key b.before)
  have haLive : a.key ∈ a.live := Finset.mem_insert_self ..
  have hbefore : b.key ∈ b.before := by
    rw [← hk]
    exact h.before_of_live i j hij hj haLive (hk ▸ hbfit)
  have hbpop := (h.atRow j hj).allowed.membership.mp hbefore
  have hapop : a.op.isPush = false := by
    unfold LifetimeRow.raw at he
    change b.op.isPush = false at hbpop
    simp only [hbpop, Bool.false_eq_true, ↓reduceIte, hk] at he
    cases hp : a.op.isPush <;> simp [hp] at he ⊢
  have hd := (h.atRow i (by omega)).deletion hapop
  change a.key = _ at hd
  unfold Fits at hbfit
  split at hd <;> omega

private theorem raw_nodup (h : Labeled s rs) : (rs.map LifetimeRow.raw).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simpa using h.raw_injective i j hij (by simpa using hj)

/-- Five chronological rows cannot realize `24315` on their `raw` addresses. -/
private theorem excludesFive (h : Labeled s rs) (i j k l m : Fin rs.length)
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hlm : l < m)
    (hda : rs[l].raw < rs[i].raw) (hac : rs[i].raw < rs[k].raw)
    (hcb : rs[k].raw < rs[j].raw) (hbe : rs[j].raw < rs[m].raw) : False := by
  let a := rs[i]
  let b := rs[j]
  let c := rs[k]
  let d := rs[l]
  let e := rs[m]
  change d.raw < a.raw at hda
  change a.raw < c.raw at hac
  change c.raw < b.raw at hcb
  change b.raw < e.raw at hbe
  have ra := raw_range a
  have rb := raw_range b
  have rc := raw_range c
  have rd := raw_range d
  have re := raw_range e
  have v := h.atRow k k.isLt
  have hd := h.fitsAt l l.isLt (Finset.mem_insert_self d.key d.before)
  have he := h.fitsAt m m.isLt (Finset.mem_insert_self e.key e.before)
  have hc := h.fitsAt k k.isLt (Finset.mem_insert_self c.key c.before)
  have ia : i.val < k.val := lt_trans hij hjk
  have jb : j.val < k.val := hjk
  by_cases hp : c.op.isPush = true
  · have fresh : c.key ∉ c.before := fun hmem => by
      have hpop : c.op.isPush = false := v.allowed.membership.mp hmem
      simp [hp] at hpop
    by_cases hmin : c.op.isMin = true
    · have hfa : Fits a.key (rs.length - k.val) := by unfold Fits at *; omega
      have hab := h.before_of_live i k ia k.isLt (Finset.mem_insert_self a.key a.before) hfa
      have ha' := v.allowed.min_le hmin a.key (Finset.mem_insert_of_mem hab)
      change c.key ≤ a.key at ha'
      exact fresh ((show a.key = c.key by omega) ▸ hab)
    · have hfb : Fits b.key (rs.length - k.val) := by unfold Fits at *; omega
      have hbb := h.before_of_live j k jb k.isLt (Finset.mem_insert_self b.key b.before) hfb
      have hb' := v.allowed.le_max (Bool.eq_false_iff.mpr hmin) b.key (Finset.mem_insert_of_mem hbb)
      change b.key ≤ c.key at hb'
      exact fresh ((show b.key = c.key by omega) ▸ hbb)
  · have hdel := v.deletion (Bool.eq_false_iff.mpr hp)
    change c.key = _ at hdel
    unfold Fits at *
    split at hdel <;> omega

end Labeled

end Order

/-! ### Column address encoding and `pattern24315` -/

/-- Finite set of raw addresses occurring in `rs`. -/
@[expose] def addresses (rs : List LifetimeRow) : Finset ℤ :=
  (rs.map LifetimeRow.raw).toFinset

/-- Primary column address representing lifetime `k` (`2 * k` if used as a birth address, else
`2 * k + 1`). -/
@[expose] def coreAddress (rs : List LifetimeRow) (k : ℤ) : ℤ :=
  if 2 * k ∈ addresses rs then 2 * k else 2 * k + 1

/-- Core address of `k` lies in `{2 * k, 2 * k + 1}`. -/
theorem core_range (rs : List LifetimeRow) (k : ℤ) :
    2 * k ≤ coreAddress rs k ∧ coreAddress rs k ≤ 2 * k + 1 := by
  unfold coreAddress
  split <;> omega

/-- `coreAddress rs` is strictly monotone on `ℤ`. -/
theorem core_strictMono (rs : List LifetimeRow) : StrictMono (coreAddress rs) := by
  intro a b hab
  have ha := core_range rs a
  have hb := core_range rs b
  omega

/-- Every row's `raw` address lies in `addresses rs`. -/
theorem raw_mem {rs : List LifetimeRow} {r : LifetimeRow} (hr : r ∈ rs) :
    r.raw ∈ addresses rs :=
  List.mem_toFinset.mpr (List.mem_map_of_mem hr)

namespace Labeled

variable {s : Finset ℤ} {rs : List LifetimeRow}

private theorem death_of_live (h : Labeled s rs) (i : ℕ) (hi : i < rs.length) {k : ℤ}
    (hk : k ∈ rs[i].live) : ∃ r ∈ rs, r.key = k ∧ r.op.isPush = false := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons r rs v ht ih =>
    cases i with
    | succ i =>
      obtain ⟨d, hd, hdk, hp⟩ := ih i (by simpa using hi) hk
      exact ⟨d, List.mem_cons_of_mem _ hd, hdk, hp⟩
    | zero =>
      change k ∈ r.live at hk
      by_cases hp : r.op.isPush = true
      · have hnext : k ∈ r.after := by
          simpa [LifetimeRow.after, LifetimeRow.live, LifetimeRow.cmd, KeyedOp.next, KeyedOp.live,
            hp] using hk
        obtain ⟨d, hd, hdk, hp⟩ := ht.death_from_start hnext
        exact ⟨d, List.mem_cons_of_mem _ hd, hdk, hp⟩
      · by_cases he : r.key = k
        · exact ⟨r, by simp, he, Bool.eq_false_iff.mpr hp⟩
        · have hnext : k ∈ r.after := by
            simpa [LifetimeRow.after, LifetimeRow.live, LifetimeRow.cmd, KeyedOp.next, KeyedOp.live,
              hp, Ne.symm he] using hk
          obtain ⟨d, hd, hdk, hp⟩ := ht.death_from_start hnext
          exact ⟨d, List.mem_cons_of_mem _ hd, hdk, hp⟩

/-- Every live label's core address belongs to `addresses rs`. -/
theorem core_mem (h : Labeled s rs) (i : ℕ) (hi : i < rs.length) {k : ℤ}
    (hk : k ∈ rs[i].live) : coreAddress rs k ∈ addresses rs := by
  unfold coreAddress
  split
  · assumption
  · obtain ⟨r, hr, hkey, hp⟩ := h.death_of_live i hi hk
    simpa [LifetimeRow.raw, hkey, hp] using raw_mem hr

/-- Order isomorphism identifying `Fin rs.length` with the sorted raw addresses of `rs`. -/
noncomputable def book (h : Labeled s rs) : Fin rs.length ≃o addresses rs :=
  (addresses rs).orderIsoOfFin
    (by simpa [addresses] using List.toFinset_card_of_nodup h.raw_nodup)

/-- Column index in `Fin rs.length` of row `i`'s raw address. -/
@[expose] noncomputable def request (h : Labeled s rs) (i : Fin rs.length) : Fin rs.length :=
  h.book.symm ⟨rs[i].raw, raw_mem (List.getElem_mem _)⟩

/-- Access list of length `rs.length` induced by the raw addresses of `rs`. -/
@[expose] noncomputable def accesses (h : Labeled s rs) : List (Fin rs.length) :=
  List.ofFn h.request

/-- `h.accesses` has length `rs.length`. -/
@[simp] theorem length_accesses (h : Labeled s rs) : h.accesses.length = rs.length :=
  List.length_ofFn

/-- Entry `i` of `h.accesses` equals `h.request ⟨i, _⟩`. -/
@[simp] theorem getElem_accesses (h : Labeled s rs) (i : ℕ) (hi : i < h.accesses.length) :
    h.accesses[i] = h.request ⟨i, by simpa using hi⟩ :=
  List.getElem_ofFn hi

/-- `h.book` maps `h.request i` to `rs[i].raw`. -/
@[simp] theorem book_request (h : Labeled s rs) (i : Fin rs.length) :
    (h.book (h.request i)).val = rs[i].raw := by
  simp [request]

end Labeled

/-- Permutation pattern `24315` in one-based notation (`[1, 3, 2, 0, 4]` on `Fin 5`). -/
@[expose] def pattern24315 : Equiv.Perm (Fin 5) :=
  (Equiv.swap (0 : Fin 5) 1).trans (Equiv.swap (0 : Fin 5) 3)

/-- The access grid generated by any labeled lifetime trace avoids `pattern24315`. -/
theorem Labeled.avoids24315 {s : Finset ℤ} {rs : List LifetimeRow} (h : Labeled s rs) :
    AvoidsPermutation pattern24315 (initialGrid h.accesses) := by
  rintro ⟨rows, cols, hrows, hcols, hmem⟩
  have each (a : Fin 5) : ∃ i : Fin rs.length,
      rows a = ((i.val + 1 : ℕ) : ℤ) ∧ cols (pattern24315 a) = h.request i := by
    obtain ⟨i, hi, eq⟩ := mem_initialGrid_iff.mp (hmem a)
    exact ⟨⟨i, by simpa using hi⟩, congrArg Prod.snd eq,
      (congrArg Prod.fst eq).trans (h.getElem_accesses i hi)⟩
  choose t ht col using each
  have htime : StrictMono t := by
    intro a b hab
    have lt := hrows hab
    rw [ht, ht] at lt
    change (t a).val < (t b).val
    omega
  have comparable (a b : Fin 5) (hab : pattern24315 a < pattern24315 b) :
      rs[t a].raw < rs[t b].raw := by
    have lt := hcols hab
    rw [col, col] at lt
    have lt' := h.book.strictMono lt
    change (h.book _).val < (h.book _).val at lt'
    simpa using lt'
  exact h.excludesFive (t 0) (t 1) (t 2) (t 3) (t 4)
    (htime (by decide)) (htime (by decide)) (htime (by decide)) (htime (by decide))
    (comparable 3 0 (by decide)) (comparable 0 2 (by decide))
    (comparable 2 1 (by decide)) (comparable 1 4 (by decide))

end Cslib.DataStructure.SplayTree.Deque
