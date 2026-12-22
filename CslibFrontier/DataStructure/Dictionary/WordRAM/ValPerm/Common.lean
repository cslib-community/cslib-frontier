/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Structure

/-!
# Storage-Independent Types and Lemmas for Two-Pass Value Permutation

Defines the storage-independent building blocks shared by both the word-aligned value-permutation
layer (`Cslib.DataStructure.Dictionary.WordRAM.ValPerm`) and the sub-word bitstream value-routing
layer (`Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm`):

* Partial-bijection conflict graph predicate `ValPermGraph` and forward-edge injectivity
  `ValPermGraph.next_inj`.
* Pass 1 and Pass 2 loop state records `ValPerm.OpenPathState` (`3` words) and
  `ValPerm.CycleState` (`6` words) with their faithful `WordEncoding` instances.
* Pointwise `Fin`-filter cardinality increment lemma `ValPerm.card_filter_insert_one`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ValPermGraph`: partial-bijection conflict graph
  relating forward (`nF`) and backward (`pF`) optional pointers.
* `Cslib.DataStructure.Dictionary.WordRAM.ValPerm.OpenPathState`,
  `Cslib.DataStructure.Dictionary.WordRAM.ValPerm.encOpenPathState`: `3`-word Pass 1 open-path
  loop state and faithful `WordEncoding`.
* `Cslib.DataStructure.Dictionary.WordRAM.ValPerm.CycleState`,
  `Cslib.DataStructure.Dictionary.WordRAM.ValPerm.encCycleState`: `6`-word Pass 2 cycle-following
  loop state and faithful `WordEncoding`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ValPermGraph.next_inj`: injectivity of forward conflict
  edges on their defined domain.
* `Cslib.DataStructure.Dictionary.WordRAM.ValPerm.card_filter_insert_one`: setting one non-`1`
  entry of a `Fin len → ℕ` flag function to `1` increases the `{i | _ = 1}` filter cardinality by
  `1`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM

open Cslib.WordRAM.Realization

/-- Partial bijection graph predicate relating `nF` and `pF`. -/
structure ValPermGraph (len : ℕ) (nF pF : Fin len → Option (Fin len)) : Prop where
  /-- `nF i = some j` iff `pF j = some i`. -/
  next_iff_prev : ∀ i j, nF i = some j ↔ pF j = some i

/-- Forward edges in a `ValPermGraph` are injective on their defined domain. -/
theorem ValPermGraph.next_inj {len : ℕ} {nF pF : Fin len → Option (Fin len)}
    (hg : ValPermGraph len nF pF) {i₁ i₂ j : Fin len} (h₁ : nF i₁ = some j)
    (h₂ : nF i₂ = some j) : i₁ = i₂ := by
  have hp1 := (hg.next_iff_prev i₁ j).mp h₁
  have hp2 := (hg.next_iff_prev i₂ j).mp h₂
  exact Option.some.inj (hp1.symm.trans hp2)

namespace ValPerm

/-- Loop state for Pass 1 (open-path resolution backward from sinks along `prev`). -/
structure OpenPathState where
  /-- `0` = scanning outer index `k` for an undone sink; `1` = walking backward along `prev`. -/
  mode : ℕ
  /-- Current outer scan cursor (`0 ≤ k ≤ len`). -/
  k : ℕ
  /-- Active backward-walk slot when `mode = 1`. -/
  cur : ℕ
  deriving DecidableEq

/-- Faithful 3-word encoding of `OpenPathState`. -/
word_enc_structure encOpenPathState : OpenPathState where
  mode : wordWords,
  k : wordWords,
  cur : wordWords

instance : WordEncoding OpenPathState := ⟨3, encOpenPathState⟩

/-- Loop state for Pass 2 (cycle resolution forward along `next`). -/
structure CycleState where
  /-- `0` = scanning outer index `k` for an undone cycle entry;
  `1` = walking forward along `next`. -/
  mode : ℕ
  /-- Current outer scan cursor (`0 ≤ k ≤ len`). -/
  k : ℕ
  /-- Starting slot of the active cycle (`start = k` when `mode = 1`). -/
  start : ℕ
  /-- Slot whose relocated value is held in `saved` and awaits writing. -/
  pending : ℕ
  /-- Next slot along `next` from `pending`. -/
  cur : ℕ
  /-- Buffered original value of `pending`. -/
  saved : ℕ
  deriving DecidableEq

/-- Faithful 6-word encoding of `CycleState`. -/
word_enc_structure encCycleState : CycleState where
  mode : wordWords,
  k : wordWords,
  start : wordWords,
  pending : wordWords,
  cur : wordWords,
  saved : wordWords

instance : WordEncoding CycleState := ⟨6, encCycleState⟩

/-- Setting one non-`1` entry `p a ≠ 1` to `q a = 1` while keeping all other entries unchanged
increases the cardinality of the `{i | _ = 1}` filter by `1`. -/
theorem card_filter_insert_one {len : ℕ} (p q : Fin len → ℕ) (a : Fin len)
    (hpa : p a ≠ 1) (hqa : q a = 1) (hother : ∀ i ≠ a, q i = p i) :
    ((Finset.univ : Finset (Fin len)).filter fun i => q i = 1).card =
      ((Finset.univ : Finset (Fin len)).filter fun i => p i = 1).card + 1 := by
  have heq : (Finset.univ.filter fun i => q i = 1) =
      insert a (Finset.univ.filter fun i => p i = 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hi : i = a
    · subst hi
      exact ⟨fun _ => Or.inl rfl, fun _ => hqa⟩
    · exact ⟨fun h => Or.inr (by
        rw [← hother i hi]
        exact h), fun h => h.elim (fun h' => absurd h' hi) fun h' => by
        rw [hother i hi, h']⟩
  rw [heq, Finset.card_insert_of_notMem]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hpa

end ValPerm

end Cslib.DataStructure.Dictionary.WordRAM

end
