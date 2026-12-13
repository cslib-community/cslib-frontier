/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger, Olivia Daniels
-/

module

import CslibFrontier.Computability.BranchingProgram.ReadOnceParity
import CslibFrontier.Computability.MCSP.ReadOnceBranchingProgram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-! Concrete `module` clients for syntactic read-once parity branching programs (wire counts,
routes, read-once condition, and cancelling parallel wires) and read-once MCSP partial-input and
quantitative lower-bound witnesses. -/

set_option linter.privateModule false

namespace CslibFrontierTests.ReadOnceParityBranchingProgram

open Cslib.BranchingPrograms

/-! ### 1. Exclusive disjunction -/

/-- Two parallel contacts `x 0` and `x 1` from the source to the target. -/
def xorProgram : NBP (Fin 2) Bool 2 :=
  .node .target [⟨0, some (0, true)⟩, ⟨0, some (1, true)⟩]

example : xorProgram.wireCount = 2 := by
  decide

/-- Each of its two routes tests one coordinate. -/
example : xorProgram.routes = [[(0, true)], [(1, true)]] := by
  decide

example : xorProgram.IsReadOnce := by
  decide

example : ∀ x : Fin 2 → Bool, xorProgram.AcceptsParity x ↔ (x 0 ^^ x 1) = true := by
  decide

/-! ### 2. Inner product modulo two -/

/-- `x 0 * x 1 + x 2 * x 3` over `F₂`: two routes through the middle nodes `2` and `1`, which test
disjoint pairs of coordinates. Node `3` is the source and node `0` the target. -/
def innerProduct : NBP (Fin 4) Bool 4 :=
  NBP.target
    |>.node [⟨0, some (3, true)⟩]
    |>.node [⟨0, some (1, true)⟩]
    |>.node [⟨2, some (0, true)⟩, ⟨1, some (2, true)⟩]

example : innerProduct.IsReadOnce := by
  decide

example : innerProduct.wireCount = 4 := by
  decide

example : ∀ x : Fin 4 → Bool,
    innerProduct.AcceptsParity x ↔ ((x 0 && x 1) ^^ (x 2 && x 3)) = true := by
  decide

/-! ### 3. A program that is not read-once -/

/-- A rectifier and a negated contact in parallel, followed by a contact: `x 0` on both layers.
It computes `x 0 && x 0`, but its route through the negated contact tests `x 0` twice. -/
def twice : NBP (Fin 1) Bool 3 :=
  NBP.target
    |>.node [⟨0, some (0, true)⟩]
    |>.node [⟨1, none⟩, ⟨1, some (0, false)⟩]

/-- The read-once condition is syntactic: the route testing `x 0 = false` and then `x 0 = true` is
switched on by no input, but it still tests `x 0` twice. -/
example : ¬ twice.IsReadOnce := by
  decide

example : ∀ x : Fin 1 → Bool, twice.AcceptsParity x ↔ x 0 = true := by
  decide

/-! ### 4. Cancelling parallel wires -/

/-- Three copies of the contact `x 0` and two of the contact `x 1`. -/
def parallel : NBP (Fin 2) Bool 2 :=
  .node .target [⟨0, some (0, true)⟩, ⟨0, some (1, true)⟩, ⟨0, some (0, true)⟩,
    ⟨0, some (0, true)⟩, ⟨0, some (1, true)⟩]

/-- Pairs of parallel copies cancel: one copy of `x 0` remains. -/
example : parallel.reduce.wireCount = 1 := by
  decide

example : parallel.IsReadOnce := by
  decide

namespace ReadOnceMCSP

open Cslib Cslib.Complexity Cslib.BranchingPrograms.NBP

-- Partial-input acceptance/rejection witness on a 2-variable read-once program.
example : ∃ (k : ℕ) (P : NBP (Fin 2) Bool k), P.IsReadOnce ∧ P.size = 2 ∧
    (∀ x, P.Accepts x ↔ x = ![true, false]) ∧
    P.toPartial.Accepts ![some true, none] ∧ ¬P.toPartial.Accepts ![some false, none] := by
  obtain ⟨k, P, hP, hs, -, h⟩ :=
    exists_isReadOnce_accepts_iff_mem ({![true, false]} : Finset (Fin 2 → Bool))
  refine ⟨k, P, hP, hs, fun x => (h x).trans Finset.mem_singleton, (accepts_toPartial_iff hP _).2
    ⟨![true, false], by decide, (h _).2 (Finset.mem_singleton_self _)⟩, fun hacc => ?_⟩
  obtain ⟨x, hx, ha⟩ := (accepts_toPartial_iff hP _).1 hacc
  rw [h, Finset.mem_singleton] at ha
  subst ha
  exact absurd (hx 0 false rfl) (by decide)

-- Non-vacuous quantitative lower bound for read-once MCSP at `n = 5` (`5! = 120 ≤ 2 * size`).
example : ∃ (k : ℕ) (P : NBP (Fin (2 ^ (6 * 5))) Bool k), P.IsReadOnce ∧ P.IsQuerying ∧
    (∀ T, P.Accepts T ↔ (⟨6 * 5, T, 6 * 5 - 1⟩ : MCSP.Instance) ∈ MCSP) ∧
    (∀ y, P.toPartial.Accepts y ↔ (⟨6 * 5, y, 6 * 5 - 1⟩ : PartialMCSP.Instance) ∈ PartialMCSP) ∧
    30 ≤ P.size ∧ P.size ≤ 2 ^ (6 * 5 * (2 * Nat.clog 2 (12 * 5) + 4)) ∧
      Nat.factorial 5 ≤ 2 * P.toPartial.size ∧ 15 ≤ P.contactNodes := by
  obtain ⟨k, P, hP, hs, hq, h⟩ := exists_isReadOnce_accepts_iff_mcsp_linear (n := 5) (by decide)
  have hp := accepts_toPartial_iff_mem_partialMCSP hP h
  have h₈ := factorial_le_eight_mul_contactNodes_of_forall_accepts_iff_mcsp (n := 5) (by decide)
    hP hq h
  have h₄ := factorial_le_four_mul_size_of_forall_accepts_iff_mcsp (n := 5) (by decide) hP h
  have h₂ := factorial_le_two_mul_size_of_forall_accepts_iff_partialMCSP (n := 5) (by decide)
    hP.toPartial hp
  have e : Nat.factorial 5 = 120 := rfl
  exact ⟨k, P, hP, hq, h, hp, by omega, hs, h₂, by omega⟩

-- Concrete querying node: `contacts`, `contactNodes = 1`, `IsQuerying`, `size ≤ 2 * contactNodes`.
example :
    let P : NBP (Fin 1) Bool 2 := .node .target [⟨0, some (0, true)⟩, ⟨0, some (0, false)⟩]
    P.contacts = [(1, (0, true)), (1, (0, false))] ∧ P.contactNodes = 1 ∧ P.IsQuerying ∧
      P.size ≤ 2 * P.contactNodes := by
  intro P
  have hq : P.IsQuerying := by simp [P, IsQuerying]
  exact ⟨by simp [P, contacts], by simp [P, contactNodes], hq, by simpa using hq.size_le⟩

end ReadOnceMCSP

end CslibFrontierTests.ReadOnceParityBranchingProgram
