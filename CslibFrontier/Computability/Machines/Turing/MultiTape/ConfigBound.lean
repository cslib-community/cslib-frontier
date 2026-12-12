/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound

/-!
# Additional `Storage` and `BoundedStorage` operations for multi-tape Turing machines

Extends `Cslib.Computability.Machines.Turing.MultiTape.ConfigBound` with input-independent
`Turing.Storage` operations (`Turing.Storage.init`, `Turing.Storage.ofBounded`,
`Turing.Action.applyStorage`) and the intermediate-step window fitting lemma
`Turing.MultiTapeNTM.ComputationPath.storage_fitsIn_at`.

## Main definitions

* `Turing.Storage.init`: the initial storage of a machine starting in state `q₀`.
* `Turing.Storage.ofBounded`: reconstruct a `Storage` from a `BoundedStorage` by padding cells
  outside the windows with `none`.
* `Turing.Action.applyStorage`: the effect of a machine `Action` on the state and work-tape
  `Storage`.

## Main results

* `Turing.Storage.ofBounded_toBounded`: reconstructing a storage that fits in a window from its
  bounded restriction recovers the original storage.
* `Turing.Storage.fitsIn_init`: the initial storage fits in every window.
* `Turing.Action.storage_apply`: applying an `Action` commutes with the `Cfg.storage` projection.
* `Turing.MultiTapeNTM.ComputationPath.storage_fitsIn_at`: every intermediate storage along a
  computation path fits in the windows given by the path's per-tape space.
-/

@[expose] public section

namespace Turing

variable {k : ℕ} {Symbol State : Type*}

/-- The initial storage of a machine starting in state `q₀`: all work tapes blank and all work
heads at `0`. -/
def Storage.init (q₀ : State) : Storage Symbol State k where
  state := some q₀
  workTapes _ _ := none
  workTapePos _ := 0

/-- Reconstruct a `Storage` from a `BoundedStorage` on windows `w`, padding cells outside
`[-(w j), w j]` with `none`. -/
def Storage.ofBounded {w : Fin k → ℕ} :
    BoundedStorage Symbol State w → Storage Symbol State k
  | (state, workTapes, workTapePos) =>
    { state := state
      workTapes := fun j z => if hz : z ∈ window (w j) then workTapes j ⟨z, hz⟩ else none
      workTapePos := fun j => (workTapePos j).val }

/-- Reconstructing a storage that fits in the windows `w` from its bounded restriction recovers
the original storage. -/
theorem Storage.ofBounded_toBounded {x : Storage Symbol State k} {w : Fin k → ℕ}
    (hx : x.FitsIn w) : Storage.ofBounded (x.toBounded w) = x := by
  refine Storage.ext rfl (funext fun j => funext fun z => ?_) (funext fun j => ?_)
  · simp only [ofBounded, toBounded]
    split_ifs with hz
    · rfl
    · exact Classical.byContradiction fun hne => hz (mem_window.mpr (hx.cell_le j z (Ne.symm hne)))
  · simp only [ofBounded, toBounded, dite_eq_left (mem_window.mpr (hx.pos_le j))]

/-- The initial storage fits in every window `w`. -/
theorem Storage.fitsIn_init (q₀ : State) (w : Fin k → ℕ) :
    (Storage.init q₀ : Storage Symbol State k).FitsIn w :=
  ⟨fun _ => Nat.zero_le _, fun _ _ h => absurd rfl h⟩

/-- The effect of a machine `Action` on the state and work-tape `Storage`. -/
def Action.applyStorage (action : Action k Symbol State) (st : Storage Symbol State k) :
    Storage Symbol State k where
  state := action.state
  workTapes i := match (action.workTapes i).1 with
    | none => st.workTapes i
    | some s => Function.update (st.workTapes i) (st.workTapePos i) s
  workTapePos i := st.workTapePos i + (action.workTapes i).2

@[simp]
theorem Action.storage_apply {input : List Symbol} (action : Action k Symbol State)
    (cfg : Cfg k Symbol State input) :
    (action.apply cfg).storage = action.applyStorage cfg.storage :=
  rfl

namespace MultiTapeNTM

/-- Every intermediate storage along a computation path fits in the windows given by the path's
per-tape space. -/
theorem ComputationPath.storage_fitsIn_at {ntm : MultiTapeNTM k Symbol State} {w : List Symbol}
    (p : ntm.ComputationPath w) (u : Fin (p.length + 1)) :
    (p.toRunPath u).storage.FitsIn p.spaceUsedByTape := by
  let pref : ntm.ComputationPath w :=
    ⟨p.toRunPath.take u, by rw [RelSeries.head_take]; exact p.head_eq⟩
  have hmono : ∀ r, pref.spaceUsedByTape r ≤ p.spaceUsedByTape r := fun r =>
    Finset.card_le_card (RunPath.visitedByTapeHead_take_subset p.toRunPath u r)
  exact RelSeries.last_take p.toRunPath u ▸ Storage.FitsIn_mono hmono pref.storage_fitsIn

end MultiTapeNTM

end Turing
