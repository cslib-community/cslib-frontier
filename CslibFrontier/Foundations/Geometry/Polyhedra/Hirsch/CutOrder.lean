/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.CutLoss

/-!
# Hirsch construction: `CutOrder`

Formalizes the `CutOrder` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `Before`, `Falls`, `Core`, `Cut`, `Good`, `Newer`.

## Main results

* `Hit.append_left`, `Before.missed`, `Falls.older`, `Good.symm`, `Good.at_key`, `Good.newer`, and
  1 further entries.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.CutOrder` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Trial

variable {I : Type*} {s t : Finset I}

open Classical in
/-- Theorem `Hit.append_left` in the `CutOrder` stage of [OpenAI2026Hirsch]. -/
theorem Hit.append_left {p q : List I} (hh : Hit s p) : Hit s (p ++ q) := by
  obtain ⟨g, hg, hm⟩ := hh
  exact ⟨g, List.mem_append_left _ hg, hm⟩

open Classical in
/-- Definition `Before` in the `CutOrder` stage of [OpenAI2026Hirsch]. -/
def Before (paths : Trial I) (s t : Finset I) :=
  ∀ pre g rest, pre ++ g :: rest ∈ paths → g ∈ t → Hit s pre

open Classical in
/-- Theorem `Before.missed` in the `CutOrder` stage of [OpenAI2026Hirsch]. -/
theorem Before.missed {paths : Trial I} (hb : paths.Before s t) {pre tail : List I}
    (hh : pre ++ tail ∈ paths) (hn : ¬Hit s pre) : ¬Hit t pre := by
  intro hit
  obtain ⟨a, g, b, rfl, _, hg⟩ := hit.first
  exact hn (hb a g (b ++ tail) (by simpa using hh) hg).append_left

open Classical in
/-- Definition `Falls` in the `CutOrder` stage of [OpenAI2026Hirsch]. -/
def Falls (rank : I → ℕ) (next : I → Trial I) :=
  ∀ g path, path ∈ next g → ∀ j ∈ path, rank j < rank g

open Classical in
/-- Theorem `Falls.older` in the `CutOrder` stage of [OpenAI2026Hirsch]. -/
theorem Falls.older {rank : I → ℕ} {next : I → Trial I} (hf : Falls rank next) {g : I}
    (hc : (next g).Covers s) (hm : (next g).Minimal s) : ∀ j ∈ s, rank j < rank g := by
  intro j hj
  obtain ⟨pre, rest, hp, _⟩ := hm.essential hc hj
  exact hf _ _ hp j (by simp)

open Classical in
/-- `Core` in the `CutOrder` stage of [OpenAI2026Hirsch]. -/
structure Core (rank : I → ℕ) where
  /-- Field `short` of `Core`. -/
  short : Trial I
  /-- Field `long` of `Core`. -/
  long : Trial I
  /-- Field `paths` of `Core`. -/
  paths : Trial I
  /-- Field `near` of `Core`. -/
  near : I → Trial I
  /-- Field `far` of `Core`. -/
  far : I → Trial I
  /-- Field `inhabited` of `Core`. -/
  inhabited : short.Nonempty
  /-- Field `includes` of `Core`. -/
  includes : short ⊆ paths
  /-- Field `refines` of `Core`. -/
  refines : short.Refines long
  /-- Field `transfer` of `Core`. -/
  transfer : paths.Transfers long far
  /-- Field `nested` of `Core`. -/
  nested : ∀ g, (near g).Refines (far g)
  /-- Field `falls` of `Core`. -/
  falls : Falls rank near

namespace Core

variable {rank : I → ℕ} (core : Core rank)

open Classical in
/-- Definition `Cut` in the `CutOrder` stage of [OpenAI2026Hirsch]. -/
def Cut (s : Finset I) := core.long.Covers s ∧ core.short.Minimal s

open Classical in
/-- Definition `Good` in the `CutOrder` stage of [OpenAI2026Hirsch]. -/
def Good (s t : Finset I) :=
  Disjoint s t ∧ (∀ g ∈ s, (core.near g).Minimal t) ∧ (∀ g ∈ t, (core.near g).Minimal s)

open Classical in
/-- Definition `Newer` in the `CutOrder` stage of [OpenAI2026Hirsch]. -/
def Newer (s t : Finset I) := core.Good s t ∧ core.paths.Before s t ∧
  ∀ g ∈ s, (core.far g).Covers t ∧ ∀ j ∈ t, rank j < rank g

variable {core}

open Classical in
/-- Theorem `Good.symm` in the `CutOrder` stage of [OpenAI2026Hirsch]. -/
theorem Good.symm (hg : core.Good s t) : core.Good t s := ⟨hg.1.symm, hg.2.2, hg.2.1⟩

open Classical in
/-- Theorem `Good.at_key` in the `CutOrder` stage of [OpenAI2026Hirsch]. -/
theorem Good.at_key (hg : core.Good s t) (ht : core.Cut t) {pre rest : List I} {g : I}
    (hp : pre ++ g :: rest ∈ core.paths) (hm : g ∈ s) (hn : ¬Hit t pre) :
    (core.far g).Covers t ∧ ∀ j ∈ t, rank j < rank g := by
  have hc := core.transfer _ _ _ hp _ ht.1 hn (Finset.disjoint_left.mp hg.1 hm)
  exact ⟨hc, core.falls.older (core.nested g _ hc) (hg.2.1 g hm)⟩

open Classical in
/-- Theorem `Good.newer` in the `CutOrder` stage of [OpenAI2026Hirsch]. -/
theorem Good.newer (hg : core.Good s t) (hs : core.Cut s) (ht : core.Cut t)
    (hn : ¬core.paths.Before t s) : core.Newer s t := by
  unfold Before at hn
  push Not at hn
  obtain ⟨pre, g, rest, hp, hm, hn⟩ := hn
  have hb := (hg.at_key ht hp hm hn).2
  have first : core.paths.Before s t := by
    intro a j b hh hj
    by_contra hmiss
    exact (hb j hj).not_gt ((hg.symm.at_key hs hh hj hmiss).2 g hm)
  refine ⟨hg, first, fun j hj => ?_⟩
  obtain ⟨a, b, hh, hmiss⟩ := hs.2.essential (core.refines _ hs.1) hj
  have hf := core.includes hh
  exact hg.at_key ht hf hj (first.missed hf hmiss)

open Classical in
/-- Theorem `Good.order` in the `CutOrder` stage of [OpenAI2026Hirsch]. -/
theorem Good.order (hg : core.Good s t) (hs : core.Cut s) (ht : core.Cut t) :
    core.Newer s t ∨ core.Newer t s := by
  by_cases hf : core.paths.Before t s
  swap
  · exact .inl (hg.newer hs ht hf)
  right
  apply hg.symm.newer ht hs
  intro hb
  obtain ⟨path, hp⟩ := core.inhabited
  obtain ⟨pre, g, rest, he, hn, hm⟩ := (core.refines _ hs.1 _ hp).first
  have hh := core.includes (he ▸ hp)
  exact hb.missed hh hn (hf _ _ _ hh hm)

end Core
end Cslib.Polyhedra.Hirsch.Layer.Trial
