/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Pigeons
public import CslibFrontier.Foundations.CryptoNotes.Algebra.Graphs.Margulis
import Mathlib.Tactic.Positivity.Finset

/-!
# The expander

The pigeons and the holes are the points of a torus, and the edges are the walks of length eight in
the Margulis–Gabber–Galil
graph. The bound on the eigenvalues of that graph is proved in the shared library.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes



namespace MonotoneMatching

open _root_.Finset _root_.Equiv

/-- The vertices of the Margulis–Gabber–Galil graph. -/
abbrev Torus (q : ℕ) := ZMod q × ZMod q

/-- A name for one of its four shears, or for the inverse of one. -/
abbrev Generator := Fin 4 ⊕ Fin 4

/-- The permutation of the torus that a word in the generators describes. -/
def walk (q : ℕ) (word : List Generator) : Perm (Torus q) := (word.map (Margulis.family q)).prod

@[simp] theorem walk_nil (q : ℕ) : walk q [] = 1 := rfl

theorem walk_cons (q : ℕ) (g : Generator) (word : List Generator) : walk q (g :: word)
    = Margulis.family q g * walk q word :=
  List.prod_cons

/-- The word that undoes a word. -/
def backwards (word : List Generator) : List Generator := (word.map Sum.swap).reverse

theorem walk_backwards (q : ℕ) (word : List Generator) : walk q (backwards word)
    = (walk q word)⁻¹ := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    have : Margulis.family q g.swap = (Margulis.family q g)⁻¹ := by cases g <;> rfl
    rw [walk_cons, mul_inv_rev, ← ih, ← this]
    simp [walk, backwards]

/-- Tanner's bound: if the nontrivial singular values are at most half of the degree, then small
sets have three times as many
neighbors. -/
theorem expands_of_isExpandingFamily {A P : Type} [Fintype A] [Nonempty A] [Fintype P] [DecidableEq
    P] {π : A → Perm P}
    (h : IsExpandingFamily π (1 / 2)) : Expands π := by
  suffices ∀ π : A → Perm P, IsExpandingFamily π (1 / 2) → ∀ T : Finset P, 9 * #T ≤ Fintype.card P →
      3 * #T ≤ #(T.biUnion fun p => univ.image fun i => π i p) from ⟨this _ h, this _ h.symm⟩
  intro π h T small
  have tanner := h.tanner (T := T) (N := T.biUnion fun p => univ.image fun i => π i p) fun i p hp =>
    mem_biUnion.2 ⟨p, hp, mem_image_of_mem _ (mem_univ i)⟩
  generalize #(T.biUnion fun p => univ.image fun i => π i p) = N at tanner ⊢
  have density : (#T : ℝ) / Fintype.card P ≤ 1 / 9 := by
    have : (9 * #T : ℝ) ≤ Fintype.card P := by exact_mod_cast small
    exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) (by linarith)
  rw [mul_div_assoc] at tanner
  have : (3 * #T : ℝ) ≤ N := by linarith [mul_le_mul_of_nonneg_left density (Nat.cast_nonneg N)]
  exact_mod_cast this

/-- **Lemma 4.2.** The `8 ^ 8` words of length eight make every torus an expander. -/
theorem expands_walk (q : ℕ) [NeZero q] : Expands fun word : Fin 8 → Generator =>
    walk q (List.ofFn word) := by
  simp only [walk, List.map_ofFn]
  exact expands_of_isExpandingFamily (((Margulis.isExpandingFamily q).words 8).mono (by
      norm_num) (by norm_num))

end MonotoneMatching

end Cslib.CryptoNotes
