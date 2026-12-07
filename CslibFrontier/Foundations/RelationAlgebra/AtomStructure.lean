/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.RelationAlgebra.AtomStructure

/-!
# Bijections between the atoms of atom structures

Additions to `Cslib.Foundations.RelationAlgebra.AtomStructure`. A bijection between the atoms of
two lawful atom structures that preserves the cycles induces an isomorphism of their complex
algebras; nothing has to be assumed about the converse or the identity atoms, because the cycles
of a lawful atom structure determine both. The laws themselves transport along a bijection that
preserves the converse, the identity atoms and the cycles, and in particular to the atom structure
obtained by renaming the atoms.

## Main definitions

* `Cslib.RelationAlgebra.ComplexAlgebra.congr`: the isomorphism of complex algebras induced by a
  bijection between the atoms of two lawful atom structures that preserves the cycles.
* `Cslib.RelationAlgebra.AtomStructure.map`: the atom structure with its atoms renamed along a
  bijection.

## Main results

* `Cslib.RelationAlgebra.AtomStructure.mem_id_iff`,
  `Cslib.RelationAlgebra.AtomStructure.eq_conv_iff`: the cycles of a lawful atom structure
  determine its identity atoms and its converse.
* `Cslib.RelationAlgebra.LawfulAtomStructure.of_equiv`: the laws of an atom structure transport
  along a bijection of atoms that preserves the converse, the identity atoms and the cycles.
-/

public section

namespace Cslib.RelationAlgebra

variable {α β : Type*}

namespace AtomStructure

variable (A : AtomStructure α) [LawfulAtomStructure A]

/-- The cycles of a lawful atom structure determine its identity atoms: they are the atoms `s`
with `r;s ≤ r` for every atom `r`. -/
theorem mem_id_iff {s : α} : s ∈ A.id ↔ ∀ r p, (r, s, p) ∈ A.cycles → p = r :=
  ⟨fun hs _ _ => A.id_cycle_right hs, fun h =>
    let ⟨u, hu, hus⟩ := A.exists_id_cycle_left s
    h u s hus ▸ hu⟩

/-- The cycles of a lawful atom structure determine its converse: the converse of `a` is the only
atom `b` for which some identity atom lies below `a;b`. -/
theorem eq_conv_iff {a b : α} : b = A.conv a ↔ ∃ t ∈ A.id, (a, b, t) ∈ A.cycles := by
  constructor
  · rintro rfl
    obtain ⟨t, ht, h⟩ := A.exists_id_cycle_right (A.conv a)
    exact ⟨t, ht, by simpa using A.cycle_left h⟩
  · rintro ⟨t, ht, h⟩
    exact A.id_cycle_right ht (A.cycle_left h)

end AtomStructure

/-- The laws of an atom structure transport along a bijection of atoms that preserves the
converse, the identity atoms and the cycles. The atom structure `A` is not assumed lawful, so its
converse and identity atoms are not determined by its cycles and all three hypotheses are
needed. -/
theorem LawfulAtomStructure.of_equiv (e : α ≃ β) {A : AtomStructure α} {B : AtomStructure β}
    [LawfulAtomStructure B] (hconv : ∀ a, e (A.conv a) = B.conv (e a))
    (hid : ∀ a, a ∈ A.id ↔ e a ∈ B.id)
    (hcyc : ∀ a b c, (a, b, c) ∈ A.cycles ↔ (e a, e b, e c) ∈ B.cycles) :
    LawfulAtomStructure A where
  assoc h₁ h₂ :=
    let ⟨q, hq₁, hq₂⟩ := B.assoc ((hcyc _ _ _).mp h₁) ((hcyc _ _ _).mp h₂)
    ⟨e.symm q, (hcyc _ _ _).mpr (by simpa using hq₁), (hcyc _ _ _).mpr (by simpa using hq₂)⟩
  id_cycle_right hs h := e.injective (B.id_cycle_right ((hid _).mp hs) ((hcyc _ _ _).mp h))
  exists_id_cycle_right r :=
    let ⟨s, hs, h⟩ := B.exists_id_cycle_right (e r)
    ⟨e.symm s, (hid _).mpr (by simpa using hs), (hcyc _ _ _).mpr (by simpa using h)⟩
  cycle_left h := (hcyc _ _ _).mpr (hconv _ ▸ B.cycle_left ((hcyc _ _ _).mp h))

/-- A bijection between the atoms of two lawful atom structures that preserves the cycles
preserves the converse. -/
private theorem apply_conv_of_cycles (e : α ≃ β) {A : AtomStructure α} {B : AtomStructure β}
    [LawfulAtomStructure A] [LawfulAtomStructure B]
    (hcyc : ∀ a b c, (a, b, c) ∈ A.cycles ↔ (e a, e b, e c) ∈ B.cycles) (a : α) :
    e (A.conv a) = B.conv (e a) := by
  obtain ⟨t, ht, h⟩ := A.eq_conv_iff.mp rfl
  refine B.eq_conv_iff.mpr ⟨e t, B.mem_id_iff.mpr fun r p hr => ?_, (hcyc a _ t).mp h⟩
  exact e.symm.injective (A.id_cycle_right ht ((hcyc _ _ _).mpr (by simpa using hr)))

/-- The isomorphism of complex algebras induced by a bijection between the atoms of two lawful
atom structures that preserves the cycles. The converse and the identity atoms need no
hypothesis: the cycles determine them (`AtomStructure.eq_conv_iff`,
`AtomStructure.mem_id_iff`). -/
def ComplexAlgebra.congr (e : α ≃ β) {A : AtomStructure α} {B : AtomStructure β}
    [LawfulAtomStructure A] [LawfulAtomStructure B]
    (hcyc : ∀ a b c, (a, b, c) ∈ A.cycles ↔ (e a, e b, e c) ∈ B.cycles) :
    RelationAlgebraEquiv (ComplexAlgebra A) (ComplexAlgebra B) where
  toFun x := ⟨e.symm ⁻¹' x⟩
  invFun y := ⟨e ⁻¹' y⟩
  left_inv x := by
    ext
    simp
  right_inv y := by
    ext
    simp
  map_rel_iff' {x y} := by
    refine ⟨fun h a ha => ?_, fun h _ ha => h ha⟩
    have : e.symm (e a) ∈ y := h (a := e a) (show e.symm (e a) ∈ x by rwa [e.symm_apply_apply])
    rwa [e.symm_apply_apply] at this
  map_mul' x y := by
    ext c
    simp only [ComplexAlgebra.mem_mul, ComplexAlgebra.mem_mk, Set.mem_preimage, SetLike.mem_coe]
    exact ⟨fun ⟨r, hr, s, hs, h⟩ =>
        ⟨e r, by simpa using hr, e s, by simpa using hs, by simpa using (hcyc _ _ _).mp h⟩,
      fun ⟨r, hr, s, hs, h⟩ => ⟨e.symm r, hr, e.symm s, hs, (hcyc _ _ _).mpr (by simpa using h)⟩⟩
  map_star' x := by
    ext c
    have h : e.symm (B.conv c) = A.conv (e.symm c) :=
      e.symm_apply_eq.mpr (by simpa using (apply_conv_of_cycles e hcyc (e.symm c)).symm)
    simp [h]

section

variable {e : α ≃ β} {A : AtomStructure α} {B : AtomStructure β} [LawfulAtomStructure A]
  [LawfulAtomStructure B] {hcyc : ∀ a b c, (a, b, c) ∈ A.cycles ↔ (e a, e b, e c) ∈ B.cycles}

@[simp]
theorem ComplexAlgebra.mem_congr {x : ComplexAlgebra A} {b : β} :
    b ∈ ComplexAlgebra.congr e hcyc x ↔ e.symm b ∈ x := .rfl

@[simp]
theorem ComplexAlgebra.mem_congr_symm {y : ComplexAlgebra B} {a : α} :
    a ∈ (ComplexAlgebra.congr e hcyc).symm y ↔ e a ∈ y := .rfl

end

/-- The atom structure obtained by renaming the atoms along a bijection. -/
@[expose, simps]
def AtomStructure.map (A : AtomStructure α) (e : α ≃ β) : AtomStructure β where
  conv b := e (A.conv (e.symm b))
  id := e.symm ⁻¹' A.id
  cycles := {(r, s, t) | (e.symm r, e.symm s, e.symm t) ∈ A.cycles}

instance AtomStructure.instLawfulAtomStructureMap (A : AtomStructure α) [LawfulAtomStructure A]
    (e : α ≃ β) : LawfulAtomStructure (A.map e) :=
  .of_equiv e.symm (B := A) (fun _ => by simp) (fun _ => by simp) (fun _ _ _ => by simp)

@[simp]
theorem AtomStructure.map_map_symm (A : AtomStructure α) (e : α ≃ β) :
    (A.map e).map e.symm = A := by
  obtain ⟨conv, id, cycles⟩ := A
  simp only [AtomStructure.map, AtomStructure.mk.injEq]
  exact ⟨funext fun a => by simp, Set.ext fun a => by simp, Set.ext fun a => by simp⟩

end Cslib.RelationAlgebra
