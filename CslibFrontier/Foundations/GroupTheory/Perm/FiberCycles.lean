/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Christian Reitwiessner, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Cycling the fibers of a map

The permutation used in the permanent grid construction works with
arbitrary values on its orbits. This gives the same construction for
Boolean labels and for real port values in exact cover.

Adapted from the grid-sum proof [AnthropicVPVNP2026], Proposition prop:grid.
-/

open Finset

namespace Equiv.Perm


/-- A permutation whose cycles are the fibres of a map. -/
public theorem exists_perm_fibres {N V : Type*} [Finite N] (A : Type*) (v : N → V) :
    ∃ σ : Equiv.Perm N, (∀ n, v (σ n) = v n) ∧
      ∀ s : N → A, (∀ n, s (σ n) = s n) → ∀ n m, v n = v m → s n = s m := by
  classical
  have := Fintype.ofFinite N
  choose f hf using fun y : V =>
    (Finset.exists_cycleOn (univ : Finset {n // v n = y})).imp fun f hf => hf.1
  let e := Equiv.sigmaFiberEquiv v
  let σ : Equiv.Perm N := (e.symm.trans (Equiv.sigmaCongrRight f)).trans e
  refine ⟨σ, fun n => (f (v n) ⟨n, rfl⟩).property, fun s hs n m hnm => ?_⟩
  have h1 (y : V) (x : {n // v n = y}) : s (f y x).val = s x.val := by
    rcases x with ⟨x, rfl⟩
    exact hs x
  obtain ⟨i, -, hi⟩ := (hf (v m)).exists_pow_eq (mem_univ ⟨n, hnm⟩) (mem_univ ⟨m, rfl⟩)
  have h2 (i : ℕ) : s ((f (v m) ^ i) ⟨n, hnm⟩).val = s n := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, h1, ih]
  rw [← h2 i, hi]

end Equiv.Perm
