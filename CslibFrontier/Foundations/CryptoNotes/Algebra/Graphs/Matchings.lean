/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-! # Matchings in bipartite graphs, and balanced orientations

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

open _root_.Finset

namespace Bipartite
variable {L R E : Type*}

/-- Hall's theorem, for a matching that covers a given set `A`. -/
theorem exists_injOn [DecidableEq R] [Nonempty R] (N : L → Finset R) (A : Finset L) (h : ∀ S ⊆ A,
    #S ≤ #(S.biUnion N)) :
    ∃ f : L → R, Set.InjOn f A ∧ ∀ i ∈ A, f i ∈ N i := by
  classical
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective fun i : A =>
      N i).1 fun S => by
    have := h (S.image Subtype.val) (image_subset_iff.2 fun i _ => i.property)
    rwa [card_image_of_injective _ Subtype.val_injective, image_biUnion] at this
  refine ⟨fun i =>
      if hi : i ∈ A then f ⟨i, hi⟩ else Classical.arbitrary R,
      fun i (hi : i ∈ A) j (hj : j ∈ A) e => ?_,
    fun i hi => by simpa [hi] using hf ⟨i, hi⟩⟩
  simpa [hi, hj, inj.eq_iff] using e

/-- The Mendelsohn–Dulmage theorem: from a matching `f` that covers `A` and a matching `g` that
covers `B`, one can select a
matching that covers both. -/
theorem mendelsohn_dulmage {A : Set L} {B : Set R} {f : L → R} {g : R
    → L} (hf : A.InjOn f) (hg : B.InjOn g) :
    ∃ M : L → R → Prop, (∀ a b, M a b → a ∈ A ∧ f a = b ∨ b ∈ B ∧ g b = a) ∧
      (∀ a b a' b', M a b → M a' b' → (a = a' ↔ b = b')) ∧ (∀ a ∈ A, ∃ b, M a b) ∧ ∀ b ∈ B, ∃ a,
          M a b := by
  -- A set `X` uses `f`, what it misses of `B` uses `g`, and what that misses of `A` must be `X`
  -- again.
  let Φ (X : L → Prop) (a : L) : Prop := a ∈ A ∧ ∀ b ∈ B, g b = a → ∃ a', X a' ∧ f a' = b
  have mono {X Y : L → Prop} (h : ∀ a, X a → Y a) (a) (ha : Φ X a) : Φ Y a :=
    ⟨ha.1, fun b hb e => (ha.2 b hb e).imp fun _ => And.imp_left (h _)⟩
  obtain ⟨X, hX⟩ : ∃ X : L → Prop, ∀ a, X a ↔ a ∈ A ∧ ∀ b ∈ B, g b = a → ∃ a', X a' ∧ f a' = b := by
    let X (a : L) : Prop := ∃ Y : L → Prop, (∀ a, Y a → Φ Y a) ∧ Y a
    have up (a) : X a → Φ X a := fun ⟨Y, hY, ha⟩ => mono (fun _ h => ⟨Y, hY, h⟩) a (hY a ha)
    exact ⟨X, fun a => ⟨up a, fun h => ⟨Φ X, mono up, h⟩⟩⟩
  refine ⟨fun a b => X a ∧ f a = b ∨ (b ∈ B ∧ ¬∃ a', X a' ∧ f a' = b) ∧ g b = a,
    fun a b =>
        Or.imp (And.imp_left fun h =>
        ((hX a).1 h).1) (And.imp_left And.left), ?_, fun a ha => ?_, fun b hb => ?_⟩
  · rintro a b a' b' (⟨h, rfl⟩ | ⟨h, rfl⟩) (⟨h', rfl⟩ | ⟨h', rfl⟩)
    · exact ⟨congrArg f, hf ((hX _).1 h).1 ((hX _).1 h').1⟩
    · exact iff_of_false (fun e => h'.2 (((hX _).1 h).2 _ h'.1 e.symm)) fun e => h'.2 ⟨_, h, e⟩
    · exact iff_of_false (fun e => h.2 (((hX _).1 h').2 _ h.1 e)) fun e => h.2 ⟨_, h', e.symm⟩
    · exact ⟨hg h.1 h'.1, congrArg g⟩
  · by_contra no
    exact no ⟨f a, .inl ⟨(hX a).2 ⟨ha, fun b hb e =>
        by_contra fun h => no ⟨b, .inr ⟨⟨hb, h⟩, e⟩⟩⟩, rfl⟩⟩
  · by_cases h : ∃ a', X a' ∧ f a' = b
    exacts [h.imp fun _ => .inl, ⟨g b, .inr ⟨⟨hb, h⟩, rfl⟩⟩]

end Bipartite

end Cslib.CryptoNotes
