/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Replay
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# Reconstructing simultaneous tape writes from replies

This original reduction replaces a writable tape by its epoch-start symbols and a bounded
list of simultaneous replies. The list records what the machine really read, after applying
all earlier writes. It stores no addresses. Each requested cell can be reconstructed
individually, including a cell written several times during one epoch.

## Main definitions

* `Machine`, `Snapshot`, and `History` model simultaneous writable binary tapes and bounded
  reply logs, with `History.padded` giving the explicit computable embedding into fixed-size
  padded records used to establish finiteness and cardinality bounds.

## Main results

* `History.card_le` bounds the number of histories by a count of padded records.
* `Machine.push_unit` supplies the unit-walk condition for packet replay.
* `Machine.run_start` identifies the state and every tape cell after a capped run.
-/

public section

namespace Cslib.TapePacket

/-- A deterministic transition on writable binary tapes indexed by `ι`. The control `Q`
includes the head positions. All heads read and write their departure sites simultaneously. -/
structure Machine (ι : Type*) (d : ℕ) (Q : Type*) where
  /-- Position on each tape before a transition. -/
  pos : Q → ι → Fin d → ℤ
  /-- New control after seeing the vector of symbols. -/
  next : Q → (ι → Bool) → Q
  /-- One replacement bit per tape. Copy the read bit to leave a cell unchanged. -/
  write : Q → (ι → Bool) → ι → Bool
  /-- Each coordinate changes by at most one in a step. -/
  unit : ∀ s a i j, (pos (next s a) i j - pos s i j).natAbs ≤ 1

/-- The direct semantics includes the full contents of every tape. -/
structure Snapshot (ι : Type*) (d : ℕ) (Q : Type*) where
  /-- Current control, including the head positions. -/
  state : Q
  /-- Current bit at every site on every tape. -/
  tape : ι → (Fin d → ℤ) → Bool

/-- A bounded log of replies with the initial control. -/
structure History (ι Q : Type*) (L : ℕ) where
  /-- Control at the beginning of the epoch. -/
  initial : Q
  /-- Actual scanned symbols, in chronological order. -/
  replies : List (ι → Bool)
  /-- The capacity counts simultaneous steps. -/
  bound : replies.length ≤ L

variable {ι Q : Type*} {d L : ℕ}

namespace History

/-- An empty epoch starting with control `s`. -/
@[expose] def start (L : ℕ) (s : Q) : History ι Q L := ⟨s, [], Nat.zero_le _⟩

/-- A fixed-size presentation of a history. The length distinguishes trailing false bits
from padding. -/
@[expose] def padded : History ι Q L ↪ (Q × Fin (L + 1)) × (Fin L → ι → Bool) where
  toFun h := ((h.initial, ⟨h.replies.length, Nat.lt_succ_of_le h.bound⟩),
    fun j => h.replies[j.val]?.getD (fun _ => false))
  inj' := by
    rintro ⟨s, a, ha⟩ ⟨t, b, hb⟩ he
    simp only [Prod.mk.injEq, Fin.mk.injEq] at he
    obtain ⟨⟨rfl, hl⟩, he⟩ := he
    have hab : a = b := by
      apply List.ext_getElem hl
      intro j h₁ h₂
      simpa only [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.getD_some]
        using congrFun he ⟨j, h₁.trans_le ha⟩
    subst b
    rfl

noncomputable instance [Fintype ι] [Fintype Q] : Fintype (History ι Q L) :=
  open Classical in Fintype.ofInjective padded padded.injective

/-- The initial control, a length and `L` simultaneous replies suffice even when the
capacity is zero. -/
theorem card_le (ι Q : Type*) [Fintype ι] [Fintype Q] (L : ℕ) :
    Fintype.card (History ι Q L) ≤ Fintype.card Q * (L + 1) * 2 ^ (L * Fintype.card ι) := by
  classical
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
    Nat.mul_comm L (Fintype.card ι), Nat.pow_mul] using
    Fintype.card_le_of_injective (padded (ι := ι) (Q := Q) (L := L)) padded.injective

end History

namespace Machine

variable (M : Machine ι d Q)

/-- Direct simultaneous transition. Reads and writes use the old control. -/
@[expose] def step (s : Snapshot ι d Q) : Snapshot ι d Q :=
  let a := fun i => s.tape i (M.pos s.state i)
  ⟨M.next s.state a, fun i x =>
    if x = M.pos s.state i then M.write s.state a i else s.tape i x⟩

/-- Recover the current control from the sequence of genuine replies. -/
@[expose] def control (h : History ι Q L) : Q :=
  h.replies.foldl M.next h.initial

private structure Cursor (Q : Type*) where
  state : Q
  bit : Bool

private def track (i : ι) (x : Fin d → ℤ) (p : Cursor Q) (a : ι → Bool) : Cursor Q :=
  ⟨M.next p.state a, if x = M.pos p.state i then M.write p.state a i else p.bit⟩

/-- Replay all writes to just one cell, starting with its epoch-start bit. -/
def patch (h : History ι Q L) (i : ι) (x : Fin d → ℤ) (old : Bool) : Bool :=
  (h.replies.foldl (M.track i x) ⟨h.initial, old⟩).bit

private def append (h : History ι Q L) (a : ι → Bool) (hl : h.replies.length < L) :
    History ι Q L :=
  ⟨h.initial, h.replies ++ [a], by simpa using Nat.succ_le_of_lt hl⟩

private theorem control_append (h : History ι Q L) (a : ι → Bool)
    (hl : h.replies.length < L) :
    M.control (append h a hl) = M.next (M.control h) a := by
  simp only [control, append, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem patch_append (h : History ι Q L) (a : ι → Bool)
    (hl : h.replies.length < L) (i : ι) (x : Fin d → ℤ) (old : Bool) :
    M.patch (append h a hl) i x old =
      if x = M.pos (M.control h) i then M.write (M.control h) a i else M.patch h i x old := by
  have hc : M.control h = (h.replies.foldl (M.track i x) ⟨h.initial, old⟩).state :=
    List.foldl_hom Cursor.state (g₂ := M.next) (g₁ := M.track i x)
      (init := ⟨h.initial, old⟩) (l := h.replies) (fun _ _ => rfl)
  rw [hc]
  simp only [patch, append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- Interpret initial symbols `a` at the current positions through the log. Stop on
reaching either the requested cap or the capacity. -/
def push (cap : ℕ) (h : History ι Q L) (a : ι → Bool) : History ι Q L :=
  if hl : h.replies.length < min cap L then
    append h (fun i => M.patch h i (M.pos (M.control h) i) (a i)) (lt_min_iff.mp hl).2
  else h

/-- The replay controller remains a unit walk, even on speculative replies or after a cap. -/
theorem push_unit (cap : ℕ) (s : History ι Q L) (a : ι → Bool) (i : ι) (j : Fin d) :
    (M.pos (M.control (M.push cap s a)) i j - M.pos (M.control s) i j).natAbs ≤ 1 := by
  unfold push
  split
  · rw [control_append]
    exact M.unit _ _ i j
  · simp

/-- Against the epoch-start tapes, replay reconstructs exactly the writable configuration
after the minimum of the number of calls, the requested cap and the log capacity. -/
theorem run_start (cap L : ℕ) (s : Snapshot ι d Q) (t : ℕ) :
    let h := run (fun v => M.pos (M.control v)) (M.push cap) (History.start L s.state) s.tape t
    Snapshot.mk (M.control h) (fun i x => M.patch h i x (s.tape i x)) =
      M.step^[min t (min cap L)] s := by
  let hist := run (fun v => M.pos (M.control v)) (M.push cap) (History.start L s.state) s.tape
  let readout := fun h : History ι Q L =>
    Snapshot.mk (M.control h) (fun i x => M.patch h i x (s.tape i x))
  suffices ∀ n, (hist n).replies.length = min n (min cap L) ∧
      readout (hist n) = M.step^[min n (min cap L)] s from (this t).2
  intro n
  induction n with
  | zero => simp [hist, readout, run, History.start, control, patch]
  | succ n ih =>
    have hr : hist (n + 1) = M.push cap (hist n)
        (fun i => s.tape i (M.pos (M.control (hist n)) i)) := by
      unfold hist
      rw [run]
    rw [hr, push]
    split
    next hl =>
      rw [show min (n + 1) (min cap L) = min n (min cap L) + 1 by omega,
        Function.iterate_succ_apply', ← ih.2]
      refine ⟨?_, ?_⟩
      · simp only [append, List.length_append, List.length_cons, List.length_nil, ih.1]
      · simp only [readout, control_append, patch_append, step]
    next hl =>
      rw [show min (n + 1) (min cap L) = min n (min cap L) by omega]
      exact ih

-- Swap the two bits at 0, write ones at -1, then swap at 0 again. The third reply
-- sees the first swap. A fourth call is suppressed by the cap despite spare capacity.
private example :
    let M : Machine Bool 1 Bool :=
      { pos := fun s _ _ => if s then -1 else 0
        next := fun s _ => !s
        write := fun s a i => if s then true else a (!i)
        unit := by
          intro s _ _ _
          cases s <;> decide }
    let h := run (fun v => M.pos (M.control v)) (M.push 3) (History.start 5 false)
      (fun i _ => i) 4
    h.replies.map (fun a => a false) = [false, false, true] ∧
      h.replies.map (fun a => a true) = [true, true, false] ∧
      M.patch h false (fun _ => -1) false = true ∧
      M.patch h false (fun _ => 0) false = false := by decide

end Machine

end Cslib.TapePacket
