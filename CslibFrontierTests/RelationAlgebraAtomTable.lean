/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.RelationAlgebra.Tiling.Reduction
import CslibFrontier.Foundations.RelationAlgebra.AtomTable
import CslibFrontier.Foundations.RelationAlgebra.Finite
import Cslib.Foundations.RelationAlgebra.Group
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Defs

/-!
# Relation algebra atom tables and tiling reduction: checked instances

Covers a representable group table (`cyclicTwo`), the 4-atom non-representable relation algebra
`14₃₇` (`fourAtoms`), a malformed table that presents nothing, and concrete frame/table/tiling
checks for `RA(τ)`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.RelationAlgebraAtomTable

open Cslib Cslib.RelationAlgebra Cslib.WangTile

/-! ### Atom tables: representable, non-representable `14₃₇`, and malformed -/

section AtomTables

private def cyclicTwo : AtomTable :=
  ⟨2, [0, 1], [0], [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]⟩

private def cyclicTwoStructure : AtomStructure (Fin 2) :=
  (AtomStructure.ofGroup (Multiplicative (ZMod 2))).map Multiplicative.toAdd

private instance : LawfulAtomStructure cyclicTwoStructure :=
  AtomStructure.instLawfulAtomStructureMap _ _

private theorem presents_cyclicTwo : cyclicTwo.Presents cyclicTwoStructure where
  conv := by decide
  id := by
    change ∀ a : Fin 2, Multiplicative.ofAdd (a : ZMod 2) = 1 ↔ a.val ∈ [0]
    decide
  cycles := by
    change ∀ a b c : Fin 2, Multiplicative.ofAdd (a : ZMod 2) * Multiplicative.ofAdd b =
      Multiplicative.ofAdd c ↔ (a.val, b.val, c.val) ∈ cyclicTwo.cycles
    decide

example : cyclicTwo.IsRepresentable := by
  change ∃ A : AtomStructure (Fin 2), cyclicTwo.Presents A ∧
    ∃ _ : LawfulAtomStructure A, Representable (ComplexAlgebra A)
  have h : Representable (ComplexAlgebra
      ((AtomStructure.ofGroup (Multiplicative (ZMod 2))).map Multiplicative.toAdd)) :=
    (ComplexAlgebra.congr Multiplicative.toAdd fun _ _ _ => by simp).representable_iff.mp
      (ComplexAlgebra.representable_ofGroup _)
  exact ⟨cyclicTwoStructure, presents_cyclicTwo, inferInstance, h⟩

private def fourAtoms : AtomTable := ⟨4, [0, 2, 1, 3], [0],
  [(0, 0, 0), (0, 1, 1), (0, 2, 2), (0, 3, 3), (1, 0, 1), (1, 1, 1), (1, 2, 0), (1, 2, 1),
    (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 3), (2, 0, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2),
    (2, 1, 3), (2, 2, 2), (2, 3, 2), (2, 3, 3), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 2, 2),
    (3, 2, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2)]⟩

private def fourAtomsStructure : AtomStructure (Fin 4) where
  conv := ![0, 2, 1, 3]
  id := {a | a.val ∈ fourAtoms.id}
  cycles := {(a, b, c) | (a.val, b.val, c.val) ∈ fourAtoms.cycles}

set_option synthInstance.maxSize 1024 in
private instance : LawfulAtomStructure fourAtomsStructure where
  assoc {r q p s t} :=
    (by decide : ∀ r q p s t : Fin 4, (r.val, q.val, p.val) ∈ fourAtoms.cycles →
      (s.val, t.val, q.val) ∈ fourAtoms.cycles → ∃ q' : Fin 4,
        (q'.val, t.val, p.val) ∈ fourAtoms.cycles ∧ (r.val, s.val, q'.val) ∈ fourAtoms.cycles)
      r q p s t
  id_cycle_right {s r p} :=
    (by decide : ∀ s r p : Fin 4, s.val ∈ fourAtoms.id →
      (r.val, s.val, p.val) ∈ fourAtoms.cycles → p = r) s r p
  exists_id_cycle_right :=
    (by decide : ∀ r : Fin 4, ∃ s : Fin 4, s.val ∈ fourAtoms.id ∧
      (r.val, s.val, r.val) ∈ fourAtoms.cycles)
  cycle_left {r s t} :=
    (by decide : ∀ r s t : Fin 4, (r.val, s.val, t.val) ∈ fourAtoms.cycles →
      ((![0, 2, 1, 3] r : Fin 4).val, t.val, s.val) ∈ fourAtoms.cycles) r s t

private theorem presents_fourAtoms : fourAtoms.Presents fourAtomsStructure where
  conv := by decide
  id _ := .rfl
  cycles _ _ _ := .rfl

example : ¬fourAtoms.IsRepresentable := by
  change ¬∃ A : AtomStructure (Fin 4), fourAtoms.Presents A ∧
    ∃ _ : LawfulAtomStructure A, Representable (ComplexAlgebra A)
  rintro ⟨A, hA, _, hrep⟩
  obtain rfl := hA.unique presents_fourAtoms
  obtain ⟨D, N, hN, m, n, hmn⟩ :=
    ((representable_complexAlgebra_iff _).mp hrep).exists_saturated (1 : Fin 4)
  have mem (x y z : Fin 4) (h : (x.val, y.val, z.val) ∈ fourAtoms.cycles) :
      (x, y, z) ∈ fourAtomsStructure.cycles := h
  obtain ⟨p₂, h₁, h₂⟩ := hN (m := m) (n := n) (by rw [hmn]; exact mem 1 3 1 (by decide))
  obtain ⟨p₃, h₃, h₄⟩ := hN (m := m) (n := n) (by rw [hmn]; exact mem 3 3 1 (by decide))
  obtain ⟨p₄, h₅, h₆⟩ := hN (m := m) (n := p₂) (by rw [h₁]; exact mem 3 3 1 (by decide))
  have key : ∀ x y z : Fin 4, ¬(((1 : Fin 4).val, y.val, (3 : Fin 4).val) ∈ fourAtoms.cycles ∧
      ((1 : Fin 4).val, x.val, (3 : Fin 4).val) ∈ fourAtoms.cycles ∧
      ((3 : Fin 4).val, x.val, (3 : Fin 4).val) ∈ fourAtoms.cycles ∧
      ((3 : Fin 4).val, (3 : Fin 4).val, y.val) ∈ fourAtoms.cycles ∧
      ((3 : Fin 4).val, z.val, y.val) ∈ fourAtoms.cycles ∧
      ((3 : Fin 4).val, z.val, (3 : Fin 4).val) ∈ fourAtoms.cycles ∧
      (x.val, z.val, (3 : Fin 4).val) ∈ fourAtoms.cycles) := by
    set_option synthInstance.maxSize 1024 in decide
  have hn₂ : N n p₂ = (3 : Fin 4) := by rw [← N.conv_label, h₂]; rfl
  have hn₃ : N n p₃ = (3 : Fin 4) := by rw [← N.conv_label, h₄]; rfl
  have h₂₄ : N p₂ p₄ = (3 : Fin 4) := by rw [← N.conv_label, h₆]; rfl
  have t₁ := N.label_mem_cycles m n p₄
  have t₂ := N.label_mem_cycles m p₂ p₃
  have t₃ := N.label_mem_cycles n p₂ p₃
  have t₄ := N.label_mem_cycles n p₂ p₄
  have t₅ := N.label_mem_cycles n p₃ p₄
  have t₆ := N.label_mem_cycles m p₃ p₄
  have t₇ := N.label_mem_cycles p₂ p₃ p₄
  rw [hmn, h₅] at t₁
  rw [h₁, h₃] at t₂
  rw [hn₂, hn₃] at t₃
  rw [hn₂, h₂₄] at t₄
  rw [hn₃] at t₅
  rw [h₃, h₅] at t₆
  rw [h₂₄] at t₇
  exact key _ _ _ ⟨t₁, t₂, t₃, t₄, t₅, t₆, t₇⟩

example : ¬(⟨1, [], [0], [(0, 0, 0)]⟩ : AtomTable).IsRepresentable := fun ⟨_, h, _⟩ =>
  nomatch h.conv (0 : Fin 1)

end AtomTables

/-! ### Tiling reduction frame and table checks -/

section Tiling

open Tiling Tiling.Atom

private def tiles : List WangTile := [⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 3⟩]
private def t₀ : Fin tiles.length := ⟨0, by decide⟩
private def t₁ : Fin tiles.length := ⟨1, by decide⟩

example :
    (green .one .reverse, green .two .forward, tile t₁ .forward) ∈ (tilingFrame tiles).cycles ∧
    (green .one .reverse, green .two .forward, white .one .two) ∉ (tilingFrame tiles).cycles ∧
    (tile t₁ .forward, tile t₀ .reverse, step .one .reverse) ∈ (tilingFrame tiles).cycles ∧
    (tile t₀ .forward, tile t₁ .reverse, step .one .reverse) ∉ (tilingFrame tiles).cycles ∧
    (tile t₁ .reverse, tile t₁ .forward, step .two .reverse) ∉ (tilingFrame tiles).cycles ∧
    (u .one .reverse, green .two .forward, tile t₁ .forward) ∉ (tilingFrame tiles).cycles ∧
    (u .one .reverse, green .two .forward, tile t₀ .forward) ∈ (tilingFrame tiles).cycles ∧
    (green .one .forward, step .one .reverse, v .one .forward) ∉ (tilingFrame tiles).cycles := by
  decide

private def sample : List (Atom (Fin tiles.length)) :=
  [unit .one, white .one .two, white .two .one, green .one .forward, green .one .reverse,
    green .two .forward, u .one .reverse, u .two .reverse, v .one .reverse, v .two .forward,
    step .one .forward, step .one .reverse, step .two .reverse, tile t₀ .forward,
    tile t₀ .reverse, tile t₁ .forward, tile t₁ .reverse]

example : (tilingTable tiles).size = 32 ∧
    (tilingTable tiles).conv =
      [0, 1, 2, 3, 6, 9, 4, 7, 10, 5, 8, 11, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22,
        25, 24, 27, 26, 29, 28, 31, 30] ∧
    ∀ r ∈ sample, ∀ s ∈ sample, ∀ t ∈ sample,
      (CycleCode tiles r.code s.code t.code ↔ (r, s, t) ∈ (tilingFrame tiles).cycles) := by
  decide

example : freshTile tiles = ⟨4, 4, 4, 4⟩ := rfl

example : ¬EveryTileOccurs [⟨0, 1, 0, 0⟩] ∧ ¬(tilingTable [⟨0, 1, 0, 0⟩]).IsRepresentable := by
  have h : ¬EveryIndexOccurs [⟨0, 1, 0, 0⟩] := fun h => by
    obtain ⟨F, -, hF⟩ := h ⟨0, by decide⟩
    have := (hF 0 0).2
    simp [Fin.fin_one_eq_zero] at this
  exact ⟨fun h' => h (everyTileOccurs_iff_everyIndexOccurs.mp h'),
    fun h' => h (everyIndexOccurs_of_hasWinningStrategy (isRepresentable_tilingTable_iff.mp h'))⟩

end Tiling

end CslibFrontierTests.RelationAlgebraAtomTable
