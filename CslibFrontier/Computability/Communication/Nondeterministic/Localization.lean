/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Nondeterministic.Basic
public import CslibFrontier.Probability.KLocality
import CslibFrontier.Computability.Communication.Nondeterministic.Functions
import CslibFrontier.Probability.KLocality.DirectProduct
import CslibFrontier.Probability.KLocality.Triple

/-!
# Nondeterministic communication bounds for pairwise localization

Add one visible bit to a Boolean communication problem. With that bit off, only
accepting inputs are supported. With it on, all inputs are supported.

Pair each accepting input with the word obtained by flipping the control and all
of Alice's bits. All pairs have the same XOR. Equal hidden differences force
both crossed inputs to be accepted, giving one monochromatic rectangle per
hidden difference. Thus a pairwise lift supplies a nondeterministic protocol.

## Main definitions

* `controlled` adds the visible control bit.

## Main results

* `Nondeterministic.ecomplexityFun_le_localizationComplexity` holds for any masses
  realizing the prescribed support.
* `localizationComplexity_controlled_equality` and
  `localizationComplexity_controlled_disjointness` show that one shared control
  across all coordinate tests still costs exactly one hidden bit per test.
-/

public section

namespace Cslib.Communication

open Cslib.BitString Cslib.Probability.PMF

variable {ι κ : Type*}

/-- A visible control bit set to true accepts unconditionally. Otherwise evaluate `f`
on the two visible input blocks. -/
@[expose] def controlled (f : (ι → Bool) → (κ → Bool) → Bool)
    (w : Unit ⊕ ι ⊕ κ → Bool) : Bool :=
  w (.inl ()) || f (fun i => w (.inr (.inl i))) (fun j => w (.inr (.inr j)))

namespace Nondeterministic

/-- Every order-two lift of a controlled support gives a one-cover using at most
as many guess bits as the lift has hidden bits. -/
theorem ecomplexityFun_le_localizationComplexity [Finite ι] [Finite κ]
    (f : (ι → Bool) → (κ → Bool) → Bool) {p : PMF (Unit ⊕ ι ⊕ κ → Bool)}
    (hp : ∀ w, w ∈ p.support ↔ controlled f w = true) :
    ecomplexityFun true f Set.univ Set.univ ≤ localizationComplexity 2 p := by
  by_cases ht : localizationComplexity 2 p = ⊤
  · rw [ht]
    exact le_top
  let U := {q : (ι → Bool) × (κ → Bool) // f q.1 q.2 = true}
  let a (u : U) := Sum.elim (fun _ : Unit => false) (Sum.elim u.val.1 u.val.2)
  let b (u : U) := Sum.elim (fun _ : Unit => true) (Sum.elim (fun i => !u.val.1 i) u.val.2)
  have ha (u : U) : a u ∈ p.support := (hp _).mpr u.property
  have hb (u : U) : b u ∈ p.support := (hp _).mpr rfl
  have hx (u v : U) (i) : (a u i ^^ b u i) = (a v i ^^ b v i) := by
    rcases i with _ | (i | j) <;> simp [a, b]
  obtain ⟨l, hl, color, hcolor⟩ :=
    exists_exchange_coloring a b ha hb hx (ENat.le_natCast_toNat_self_iff.mpr ht)
  refine le_trans (b := (l : ℕ∞)) (ecomplexityFun_le_iff.mpr ?_)
    ((Nat.cast_le.mpr hl).trans (ENat.natCast_toNat_le_self _))
  let C (s : BitString l) : Set (ι → Bool) × Set (κ → Bool) :=
    ({x | ∃ u : U, color u = s ∧ u.val.1 = x},
     {y | ∃ u : U, color u = s ∧ u.val.2 = y})
  refine ⟨C, isCover_fun_iff.mpr ⟨?_, ?_⟩⟩
  · rintro s _ _ ⟨u, hu, rfl⟩ _ _ ⟨v, hv, rfl⟩
    have h := (hp _).mp (hcolor u v (hu.trans hv.symm))
    simpa [controlled, pairExchange, a, b] using h
  intro x _ y _ h
  let u : U := ⟨(x, y), h⟩
  exact ⟨color u, ⟨u, rfl, rfl⟩, ⟨u, rfl, rfl⟩⟩

end Nondeterministic

variable {n : ℕ} {A : Finset (Unit ⊕ Fin n ⊕ Fin n → Bool)}

private theorem controlled_product (hA : A.Nonempty)
    (f : BitString n → BitString n → Bool)
    (ha : ∀ w, w ∈ A ↔ controlled f w = true)
    (r : Bool → Bool → Prop) (hr : ∀ x y, f x y = true ↔ ∀ i, r (x i) (y i))
    (hc : Nondeterministic.ecomplexityFun true f Set.univ Set.univ = n) :
    localizationComplexity 2 (uniformOfFinset A hA) = n := by
  refine le_antisymm ?_ ?_
  · let g (i : Fin n) : Fin 3 → Unit ⊕ Fin n ⊕ Fin n :=
      ![.inl (), .inr (.inl i), .inr (.inr i)]
    let S : Set (BitString 3) := {x | x 0 = true ∨ r (x 1) (x 2)}
    have hs (w) : w ∈ A ↔ ∀ i, w ∘ g i ∈ S := by
      rw [ha, controlled, Bool.or_eq_true, hr]
      change _ ↔ ∀ i, w (.inl ()) = true ∨ r (w (.inr (.inl i))) (w (.inr (.inr i)))
      exact forall_or_left.symm
    simpa only [Finset.card_univ, Fintype.card_fin] using
      localizationComplexity_uniform_ternary_le A hA g (fun _ => S) hs Finset.univ
        (fun _ _ => Finset.mem_univ _)
  · rw [← hc]
    exact Nondeterministic.ecomplexityFun_le_localizationComplexity f fun w =>
      (mem_support_uniformOfFinset_iff hA w).trans (ha w)

/-- Equality of two `n`-bit strings, disabled by a single visible control bit,
has pairwise localization complexity exactly `n` under the uniform satisfying law. -/
theorem localizationComplexity_controlled_equality (hA : A.Nonempty)
    (ha : ∀ w, w ∈ A ↔ controlled equality w = true) :
    localizationComplexity 2 (uniformOfFinset A hA) = n := by
  refine controlled_product hA equality ha Eq ?_ (Nondeterministic.ecomplexityFun_equality n)
  intro x y
  simp [equality, funext_iff]

/-- The `n` disjointness tests may share a control bit. Their uniform satisfying
law still needs exactly `n` hidden bits at order two. -/
theorem localizationComplexity_controlled_disjointness (hA : A.Nonempty)
    (ha : ∀ w, w ∈ A ↔ controlled disjointness w = true) :
    localizationComplexity 2 (uniformOfFinset A hA) = n := by
  refine controlled_product hA disjointness ha (fun a b => (a && b) = false) ?_
    (Nondeterministic.ecomplexityFun_disjointness n)
  intro x y
  simp [disjointness]

end Cslib.Communication
