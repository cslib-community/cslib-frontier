/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Heap

/-!
# Prefix-preserving memory frames on the word RAM

Defines `Cslib.WordRAM.PrefixFrame`, the frontier-monotone memory frame predicate shared between
`CslibFrontier.Computability.WordRAM.Realization.PrefixFrame` (where the frontier lives in a
`Memory.State`) and append-only register-frontier arenas such as
`CslibFrontier.Computability.CostedIR.WordRAM.Arena` (where the frontier lives in a machine
register). Keeping this predicate directly above `WordRAM.Heap` avoids pulling `Memory.State` or
`ListArray` into clients that frame bare memory functions.

## Main definitions

* `Cslib.WordRAM.PrefixFrame`: frontier monotonicity above `F` together with pointwise memory
  preservation strictly below `F`.

## Main results

* `Cslib.WordRAM.PrefixFrame.le`, `Cslib.WordRAM.PrefixFrame.read_eq`: frontier monotonicity and
  cell readback projections.
* `Cslib.WordRAM.PrefixFrame.refl`, `Cslib.WordRAM.PrefixFrame.mono_bound`,
  `Cslib.WordRAM.PrefixFrame.trans`, `Cslib.WordRAM.PrefixFrame.trans_frontier`: reflexivity,
  bound weakening, and composition laws.
* `Cslib.WordRAM.PrefixFrame.of_modifies_ge`, `Cslib.WordRAM.PrefixFrame.realizes_block`:
  construction from high-address writes (`Modifies`) and preservation of `Block.Realizes`.
-/

public section

namespace Cslib.WordRAM

/-- `PrefixFrame F hp₀ hp₁ mem₀ mem₁` states that the allocation frontier grows monotonically from
`hp₀` to `hp₁` above `F`, while every cell strictly below `F` keeps its value from `mem₀` in
`mem₁`. -/
@[expose] def PrefixFrame (F hp₀ hp₁ : ℕ) (mem₀ mem₁ : ℕ → ℕ) : Prop :=
  F ≤ hp₀ ∧ hp₀ ≤ hp₁ ∧ ∀ a < F, mem₁ a = mem₀ a

namespace PrefixFrame

/-- The allocation frontier never shrinks across a prefix frame. -/
theorem le {F hp₀ hp₁ : ℕ} {mem₀ mem₁ : ℕ → ℕ}
    (h : PrefixFrame F hp₀ hp₁ mem₀ mem₁) : hp₀ ≤ hp₁ :=
  let ⟨_, hle, _⟩ := h
  hle

/-- Every cell strictly below `F` keeps its value across a prefix frame. -/
theorem read_eq {F hp₀ hp₁ : ℕ} {mem₀ mem₁ : ℕ → ℕ}
    (h : PrefixFrame F hp₀ hp₁ mem₀ mem₁) {a : ℕ} (ha : a < F) : mem₁ a = mem₀ a :=
  let ⟨_, _, hread⟩ := h
  hread a ha

/-- Unchanged memory preserves every prefix below its frontier. -/
theorem refl {F hp : ℕ} {mem : ℕ → ℕ} (hF : F ≤ hp) : PrefixFrame F hp hp mem mem :=
  ⟨hF, le_rfl, fun _ _ => rfl⟩

/-- Strengthening the frontier bound to a smaller preserved prefix `F₁ ≤ F₂`. -/
theorem mono_bound {F₁ F₂ hp₀ hp₁ : ℕ} {mem₀ mem₁ : ℕ → ℕ}
    (h : PrefixFrame F₂ hp₀ hp₁ mem₀ mem₁) (hle : F₁ ≤ F₂) :
    PrefixFrame F₁ hp₀ hp₁ mem₀ mem₁ :=
  let ⟨hF, hhp, hread⟩ := h
  ⟨hle.trans hF, hhp, fun a ha => hread a (lt_of_lt_of_le ha hle)⟩

/-- Prefix frames at the same bound `F` compose transitively. -/
theorem trans {F hp₀ hp₁ hp₂ : ℕ} {mem₀ mem₁ mem₂ : ℕ → ℕ}
    (h₁ : PrefixFrame F hp₀ hp₁ mem₀ mem₁) (h₂ : PrefixFrame F hp₁ hp₂ mem₁ mem₂) :
    PrefixFrame F hp₀ hp₂ mem₀ mem₂ :=
  let ⟨hF₁, hhp₁, hread₁⟩ := h₁
  let ⟨_, hhp₂, hread₂⟩ := h₂
  ⟨hF₁, hhp₁.trans hhp₂, fun a ha => (hread₂ a ha).trans (hread₁ a ha)⟩

/-- A step preserving all cells below the intermediate frontier `hp₁` composes with a prefix frame
from `hp₀`. -/
theorem trans_frontier {F hp₀ hp₁ hp₂ : ℕ} {mem₀ mem₁ mem₂ : ℕ → ℕ}
    (h₁ : PrefixFrame F hp₀ hp₁ mem₀ mem₁) (h₂ : PrefixFrame hp₁ hp₁ hp₂ mem₁ mem₂) :
    PrefixFrame F hp₀ hp₂ mem₀ mem₂ :=
  let ⟨hF₁, hhp₁, _⟩ := h₁
  h₁.trans (h₂.mono_bound (hF₁.trans hhp₁))

/-- A memory update modifying only addresses at or above `F` forms a prefix frame. -/
theorem of_modifies_ge {F hp₀ hp₁ : ℕ} {writes : Finset ℕ} {mem₀ mem₁ : ℕ → ℕ}
    (hF : F ≤ hp₀) (hle : hp₀ ≤ hp₁) (hge : ∀ a ∈ writes, F ≤ a)
    (hmod : Modifies writes mem₀ mem₁) :
    PrefixFrame F hp₀ hp₁ mem₀ mem₁ :=
  ⟨hF, hle, fun a ha => hmod a fun hm => Nat.not_lt.mpr (hge a hm) ha⟩

/-- Any block lying strictly below `F` keeps its realized words across a prefix frame. -/
theorem realizes_block {F hp₀ hp₁ : ℕ} {mem₀ mem₁ : ℕ → ℕ}
    (h : PrefixFrame F hp₀ hp₁ mem₀ mem₁) {b : Block} (hb : b.base + b.length ≤ F)
    {vs : Fin b.length → ℕ} (hr : b.Realizes mem₀ vs) : b.Realizes mem₁ vs :=
  fun i => (h.read_eq (by omega)).trans (hr i)

end PrefixFrame

end Cslib.WordRAM
