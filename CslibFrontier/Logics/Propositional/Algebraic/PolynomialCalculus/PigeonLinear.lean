/-
Copyright (c) 2026 Josh Liebow-Feeser, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sort

/-!
# Pigeon-linear functions on the bit pigeonhole cube

The variables of the bit pigeonhole principle are `y (u, t)` for pigeons `u : Fin m` and bit
positions `t : Fin ℓ`. Following Definition 3.5 of
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026], a multilinear function is *pigeon-linear* if
each of its monomials mentions at most one variable of each pigeon. The pigeon-linear functions of
degree at most `k` form the subspace `pigeonLinear m ℓ k`, spanned by the monomials of the
coordinate sets on which the pigeon coordinate is injective.

Since squarefree monomials are linearly independent on the cube, the dimension of
`pigeonLinear m ℓ k` is the number of such sets (`finrank_pigeonLinear`); choosing `k` pigeons and
one bit for each gives the lower bound `C(m, k) ℓ ^ k ≤ dim` used in the annihilator count
(`choose_mul_pow_le_finrank_pigeonLinear`).

## Main definitions

* `Cslib.Logic.PL.SemanticPC.pigeonLinear`: Definition 3.5.

## Main results

* `Cslib.Logic.PL.SemanticPC.finrank_pigeonLinear`: the exact dimension.
* `Cslib.Logic.PL.SemanticPC.choose_mul_pow_le_finrank_pigeonLinear`: `C(m, k) ℓ ^ k ≤ dim`.
* `Cslib.Logic.PL.SemanticPC.pigeonLinear_le_lowDegree`: pigeon-linear functions of degree at most
  `k` have degree at most `k`.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard Instances for
  Strong Semantic Proof Systems*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026],
  Definition 3.5 (p. 21).
-/

@[expose] public section

namespace Cslib.Logic.PL.SemanticPC

open Finset Module Cslib.BitString

/-- The coordinate sets of at most `k` variables mentioning each pigeon at most once. -/
def IsPigeonSet (k : ℕ) {m ℓ : ℕ} (S : Finset (Fin m × Fin ℓ)) : Prop :=
  Set.InjOn Prod.fst (S : Set (Fin m × Fin ℓ)) ∧ #S ≤ k

/-- **Pigeon-linear functions of degree at most `k`** (Definition 3.5): the span of the monomials
mentioning each pigeon at most once and at most `k` variables in total. -/
noncomputable def pigeonLinear (m ℓ k : ℕ) :
    Submodule (ZMod 2) ((Fin m × Fin ℓ → Bool) → ZMod 2) :=
  Submodule.span (ZMod 2) (monomial (ZMod 2) '' {S | IsPigeonSet k S})

/-- Pigeon-linear functions of degree at most `k` have degree at most `k`. -/
theorem pigeonLinear_le_lowDegree (m ℓ k : ℕ) :
    pigeonLinear m ℓ k ≤ lowDegree (ZMod 2) (Fin m × Fin ℓ) k :=
  Submodule.span_mono (Set.image_mono fun _ hS => hS.2)

open Classical in
/-- The dimension of `pigeonLinear m ℓ k` is the number of pigeon sets of at most `k` variables. -/
theorem finrank_pigeonLinear (m ℓ k : ℕ) :
    finrank (ZMod 2) (pigeonLinear m ℓ k) = #{S : Finset (Fin m × Fin ℓ) | IsPigeonSet k S} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hli := (linearIndependent_monomial (K := ZMod 2) (ι := Fin m × Fin ℓ)).comp
    (fun S : {S : Finset (Fin m × Fin ℓ) // IsPigeonSet k S} => S.val) Subtype.val_injective
  have hrange : Set.range (fun S : {S : Finset (Fin m × Fin ℓ) // IsPigeonSet k S} =>
      monomial (ZMod 2) S.val) = monomial (ZMod 2) '' {S | IsPigeonSet k S} := by
    ext f; simp
  change LinearIndependent (ZMod 2)
    (fun S : {S : Finset (Fin m × Fin ℓ) // IsPigeonSet k S} => monomial (ZMod 2) S.val) at hli
  have hdim := (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
  rw [Set.finrank, hrange] at hdim
  rw [pigeonLinear, hdim, Fintype.card_subtype]

open Classical in
/-- Choosing `k` pigeons and one bit position for each gives `C(m, k) ℓ ^ k` pigeon sets. -/
theorem choose_mul_pow_le_card_isPigeonSet (m ℓ k : ℕ) :
    m.choose k * ℓ ^ k ≤ #{S : Finset (Fin m × Fin ℓ) | IsPigeonSet k S} := by
  -- The set of pigeons `I` (listed increasingly) together with the bit of each listed pigeon.
  let F : Finset (Fin m) × (Fin k → Fin ℓ) → Finset (Fin m × Fin ℓ) := fun p =>
    if h : #p.1 = k then univ.image fun j : Fin k => (p.1.orderEmbOfFin h j, p.2 j) else ∅
  have hinj : Set.InjOn F ((powersetCard k (univ : Finset (Fin m))) ×ˢ univ :
      Finset (Finset (Fin m) × (Fin k → Fin ℓ))) := by
    rintro ⟨I, t⟩ hIt ⟨J, s⟩ hJs hF
    rw [mem_coe, mem_product, mem_powersetCard] at hIt hJs
    replace hIt := hIt.1
    replace hJs := hJs.1
    simp only [F, hIt.2, hJs.2, dite_true] at hF
    -- The pigeons of the image are `I` and `J`.
    have hIJ : I = J := by
      ext i
      constructor
      · intro hi
        have hr : i ∈ Set.range (I.orderEmbOfFin hIt.2) := by
          rw [range_orderEmbOfFin]; exact hi
        obtain ⟨j, hj⟩ := hr
        have : (i, t j) ∈ univ.image fun j : Fin k => (J.orderEmbOfFin hJs.2 j, s j) := by
          rw [← hF]; exact mem_image.mpr ⟨j, mem_univ _, by rw [hj]⟩
        obtain ⟨j', -, hj'⟩ := mem_image.mp this
        rw [← (Prod.mk.inj hj').1]; exact orderEmbOfFin_mem J hJs.2 j'
      · intro hi
        have hr : i ∈ Set.range (J.orderEmbOfFin hJs.2) := by
          rw [range_orderEmbOfFin]; exact hi
        obtain ⟨j, hj⟩ := hr
        have : (i, s j) ∈ univ.image fun j : Fin k => (I.orderEmbOfFin hIt.2 j, t j) := by
          rw [hF]; exact mem_image.mpr ⟨j, mem_univ _, by rw [hj]⟩
        obtain ⟨j', -, hj'⟩ := mem_image.mp this
        rw [← (Prod.mk.inj hj').1]; exact orderEmbOfFin_mem I hIt.2 j'
    subst hIJ
    refine Prod.ext rfl (funext fun j => ?_)
    have : (I.orderEmbOfFin hIt.2 j, t j) ∈
        univ.image fun j : Fin k => (I.orderEmbOfFin hJs.2 j, s j) := by
      rw [← hF]; exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
    obtain ⟨j', -, hj'⟩ := mem_image.mp this
    have hjj : j' = j := (I.orderEmbOfFin hIt.2).injective (Prod.mk.inj hj').1
    subst hjj
    exact (Prod.mk.inj hj').2.symm
  have hmaps : ∀ p ∈ ((powersetCard k (univ : Finset (Fin m))) ×ˢ univ :
      Finset (Finset (Fin m) × (Fin k → Fin ℓ))),
      F p ∈ ({S : Finset (Fin m × Fin ℓ) | IsPigeonSet k S} : Finset _) := by
    rintro ⟨I, t⟩ hp
    simp only [mem_product, mem_powersetCard, mem_univ, and_true] at hp
    simp only [F, hp.2, dite_true]
    rw [mem_filter]
    refine ⟨mem_univ _, ?_, card_image_le.trans (by simp)⟩
    rintro _ ha _ hb hab
    obtain ⟨j, -, rfl⟩ := mem_image.mp ha
    obtain ⟨j', -, rfl⟩ := mem_image.mp hb
    have : j = j' := (I.orderEmbOfFin hp.2).injective hab
    rw [this]
  have := card_le_card_of_injOn F hmaps hinj
  simpa [card_product, card_powersetCard, Fintype.card_fun] using this

/-- **Dimension of the pigeon-linear space**: `C(m, k) ℓ ^ k ≤ dim pigeonLinear m ℓ k`. -/
theorem choose_mul_pow_le_finrank_pigeonLinear (m ℓ k : ℕ) :
    m.choose k * ℓ ^ k ≤ finrank (ZMod 2) (pigeonLinear m ℓ k) := by
  classical
  rw [finrank_pigeonLinear]
  exact choose_mul_pow_le_card_isPigeonSet m ℓ k

end Cslib.Logic.PL.SemanticPC
