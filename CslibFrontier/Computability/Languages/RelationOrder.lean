/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.WellFounded

import CslibFrontier.Computability.Languages.TestSet
import Mathlib.Data.Set.Finite.Lattice

/-!
# The relation quasi-ordering `≼_r` on finite sets of words

Choffrut and Karhumäki [ChoffrutKarhumaki1997, Chapter 6, §7.8, p. 405] order finite sets of words
by the relations they satisfy: `X ≼_r Y` if there is a bijection `φ : X → Y` such that every
equation (over unknowns indexed by `X`) satisfied by `φ(X)` is also satisfied by `X`. Theorem 7.8
states that every chain for `≼_r` is finite; the text after it explains this as "`≼_r` is
well-founded, and also its reverse is well-founded", obtained from the compactness theorem for
systems of equations (Theorem 7.5, `Cslib.Language.exists_finite_equivalent_subsystem`).

This module proves the first half: the strict part of `≼_r` is well-founded
(`Cslib.Language.wellFounded_relationsLT`). The proof is the standard Noetherian argument: along a
strictly descending chain the relation sets (relabelled along the composed bijections) strictly
increase, and a finite equivalent subsystem of their union lies in one of them.

Not covered: the well-foundedness of the reverse of `≼_r` (no infinite strictly ascending chain).
It does not follow from compactness by the same argument, and the chapter gives no proof.

## Main definitions

* `Cslib.Language.wordRelations`: the set `R_x` of equations satisfied by a family of words.
* `Cslib.Language.RelationsLE`: the quasi-ordering `X ≼_r Y` on finite sets of words.

## Main results

* `Cslib.Language.RelationsLE.refl` and `Cslib.Language.RelationsLE.trans`: `≼_r` is a
  quasi-ordering.
* `Cslib.Language.exists_wordRelations_succ_subset`: an increasing sequence of relation sets
  of families indexed by a finite type does not increase strictly forever.
* `Cslib.Language.wellFounded_relationsLT`: the strict part of `≼_r` is well-founded
  (Theorem 7.8, first half).

## References

* [C. Choffrut and J. Karhumäki, *Combinatorics of Words*, Handbook of Formal Languages, Vol. 1,
  Chapter 6, §7.8][ChoffrutKarhumaki1997]
-/

public section

namespace Cslib.Language

universe u

variable {β : Type u}

/-- The relations `R_x` of a family of words `x : ι → FreeMonoid β`: the equations `(s, t)` over
the unknowns `ι` that `x` satisfies (`[ChoffrutKarhumaki1997]`, Vol. 1, Chapter 6, §7.8,
p. 405). -/
@[expose] def wordRelations {ι : Type*} (x : ι → FreeMonoid β) :
    Set (FreeMonoid ι × FreeMonoid ι) :=
  {p | FreeMonoid.lift x p.1 = FreeMonoid.lift x p.2}

/-- The relation quasi-ordering `X ≼_r Y` on finite sets of words (`[ChoffrutKarhumaki1997]`,
Vol. 1, Chapter 6, §7.8, p. 405): there is a bijection `φ : X ≃ Y` such that every equation over
the unknowns `X` satisfied by `φ(X)` is satisfied by `X`. -/
@[expose] def RelationsLE (X Y : Finset (FreeMonoid β)) : Prop :=
  ∃ φ : X ≃ Y, wordRelations (fun a : X => (φ a : FreeMonoid β)) ⊆
    wordRelations (fun a : X => (a : FreeMonoid β))

/-- Inclusion of relation sets is preserved by substituting the unknowns along any map. -/
theorem wordRelations_comp_subset {ι κ : Type*} {x y : κ → FreeMonoid β}
    (h : wordRelations x ⊆ wordRelations y) (e : ι → κ) :
    wordRelations (x ∘ e) ⊆ wordRelations (y ∘ e) := by
  have key : ∀ z : κ → FreeMonoid β,
      FreeMonoid.lift (z ∘ e) = (FreeMonoid.lift z).comp (FreeMonoid.map e) :=
    fun _ => FreeMonoid.hom_eq fun _ => rfl
  intro p hp
  have hp' : (FreeMonoid.map e p.1, FreeMonoid.map e p.2) ∈ wordRelations x := by
    simpa only [wordRelations, Set.mem_ofPred_eq, key, MonoidHom.comp_apply] using hp
  simpa only [wordRelations, Set.mem_ofPred_eq, key, MonoidHom.comp_apply] using h hp'

/-- `≼_r` is reflexive. -/
theorem RelationsLE.refl (X : Finset (FreeMonoid β)) : RelationsLE X X :=
  ⟨Equiv.refl _, subset_rfl⟩

/-- `≼_r` is transitive. -/
theorem RelationsLE.trans {X Y Z : Finset (FreeMonoid β)} (hXY : RelationsLE X Y)
    (hYZ : RelationsLE Y Z) : RelationsLE X Z := by
  obtain ⟨φ, hφ⟩ := hXY
  obtain ⟨χ, hχ⟩ := hYZ
  exact ⟨φ.trans χ, (wordRelations_comp_subset hχ φ).trans hφ⟩

/-- An increasing sequence of relation sets of families of words indexed by a finite type does not
increase strictly forever: some step is an equality. This is the Noetherian form of the
compactness theorem `Cslib.Language.exists_finite_equivalent_subsystem`. -/
theorem exists_wordRelations_succ_subset {ι : Type u} [Finite ι] (x : ℕ → ι → FreeMonoid β)
    (hx : ∀ k, wordRelations (x k) ⊆ wordRelations (x (k + 1))) :
    ∃ K, wordRelations (x (K + 1)) ⊆ wordRelations (x K) := by
  have hmono : Monotone fun k => wordRelations (x k) := monotone_nat_of_le_succ hx
  obtain ⟨F, hFE, hFfin, hF⟩ := exists_finite_equivalent_subsystem (⋃ k, wordRelations (x k))
  choose! k hk using fun p (hp : p ∈ F) => Set.mem_iUnion.mp (hFE hp)
  obtain ⟨K, hK⟩ := Set.Finite.bddAbove (hFfin.image k)
  refine ⟨K, fun p hp => (hF (FreeMonoid.lift (x K))).mpr (fun q hq => ?_) p
    (Set.mem_iUnion.mpr ⟨K + 1, hp⟩)⟩
  exact hmono (hK (Set.mem_image_of_mem k hq)) (hk q hq)

/-- **Chains for `≼_r` are finite, descending half** (`[ChoffrutKarhumaki1997]`, Vol. 1,
Chapter 6, §7.8, Theorem 7.8, p. 405): the strict part of the relation quasi-ordering `≼_r` on
finite sets of words is well-founded, i.e. there is no infinite strictly descending chain
`X₀ ≻_r X₁ ≻_r ⋯`. The reverse half of Theorem 7.8 (no infinite strictly ascending chain) is not
covered. The source defines `≼_r` on `Fin(Σ*)` (§7.1, p. 391), which already admits the empty
word, and Theorem 7.8 uses that quasi-order; the restriction to nonempty words appears only in the
ordered-set preliminaries on p. 341. The only generalization here is to arbitrary alphabets (the
source takes `Σ` finite). -/
theorem wellFounded_relationsLT :
    WellFounded fun X Y : Finset (FreeMonoid β) => RelationsLE X Y ∧ ¬ RelationsLE Y X := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨X, hX⟩ => ?_⟩
  choose φ hφ using fun k => (hX k).1
  let ψ : ∀ k, X 0 ≃ X k := fun k =>
    Nat.rec (motive := fun k => X 0 ≃ X k) (Equiv.refl _) (fun k e => e.trans (φ k).symm) k
  let y : ℕ → X 0 → FreeMonoid β := fun k a => (ψ k a : FreeMonoid β)
  have hy : ∀ k, wordRelations (y k) ⊆ wordRelations (y (k + 1)) := fun k => by
    have h := wordRelations_comp_subset (hφ k) (ψ (k + 1))
    have e : (fun a : X (k + 1) => (φ k a : FreeMonoid β)) ∘ ψ (k + 1) = y k :=
      funext fun a => congrArg Subtype.val ((φ k).apply_symm_apply (ψ k a))
    rwa [e] at h
  obtain ⟨K, hK⟩ := exists_wordRelations_succ_subset y hy
  have h := wordRelations_comp_subset hK (ψ K).symm
  have e₁ : y (K + 1) ∘ (ψ K).symm = fun a : X K => ((φ K).symm a : FreeMonoid β) :=
    funext fun a => congrArg (fun b => ((φ K).symm b : FreeMonoid β)) ((ψ K).apply_symm_apply a)
  have e₂ : y K ∘ (ψ K).symm = fun a : X K => (a : FreeMonoid β) :=
    funext fun a => congrArg Subtype.val ((ψ K).apply_symm_apply a)
  rw [e₁, e₂] at h
  exact (hX K).2 ⟨(φ K).symm, h⟩

end Cslib.Language
