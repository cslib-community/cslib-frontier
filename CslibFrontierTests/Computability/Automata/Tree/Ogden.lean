/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Tree.Ogden

/-!
# Tests for Ogden's Lemma and Pumping Lemma for Regular Tree Languages

Strict `module` client tests exercising the canonical non-regularity examples over
`{f/2, g/1, h/1, a/0}` from [Kuhlmann2008] — the balanced unary-chain language
`{ f(g^n(a), g^n(a)) | n ≥ 1 }` and the padded language
`{ f(g^n(h^{m₁}(a)), g^n(h^{m₂}(a))) | n, m₁, m₂ ≥ 1 }` refuted via selective marking of `g`-nodes,
together with concrete regular-language applications of
`MarkedRTree.exists_marked_chain_decomposition`, `IsRegular.ogden_strong`, `IsRegular.ogden`,
`IsRegular.ogden_countSym`, and `IsRegular.pumping`.
-/

public section

namespace CslibFrontierTests.Computability.Automata.Tree.Ogden

open Cslib.Automata.Tree

/-- Four-symbol alphabet `{f/2, g/1, h/1, a/0}` [Kuhlmann2008]. -/
inductive Sym : Type
  | f | g | h | a
  deriving DecidableEq

instance : Fintype Sym where
  elems := {.f, .g, .h, .a}
  complete x := by cases x <;> simp

/-- Rank assignment: `f` is binary, `g` and `h` are unary, and `a` is nullary. -/
def symRank : Sym → ℕ
  | .f => 2
  | .g => 1
  | .h => 1
  | .a => 0

/-- Ranked alphabet `{f/2, g/1, h/1, a/0}`. -/
abbrev alphabet : RankedAlphabet.{0} where
  Symbol := Sym
  rank := symRank

/-- Nullary leaf `a`. -/
def leafA : RTree alphabet := .node .a Fin.elim0

/-- Unary application of `g`. -/
def appG (t : RTree alphabet) : RTree alphabet := .node .g fun _ => t

/-- Unary application of `h`. -/
def appH (t : RTree alphabet) : RTree alphabet := .node .h fun _ => t

/-- Binary application of `f`. -/
def appF (l r : RTree alphabet) : RTree alphabet :=
  .node .f fun i => if i.val = 0 then l else r

/-- `n`-fold unary application `g^n(t)`. -/
def iterG : ℕ → RTree alphabet → RTree alphabet
  | 0, t => t
  | n + 1, t => appG (iterG n t)

/-- `n`-fold unary application `h^n(t)`. -/
def iterH : ℕ → RTree alphabet → RTree alphabet
  | 0, t => t
  | n + 1, t => appH (iterH n t)

private theorem countG_iterG (n : ℕ) (t : RTree alphabet) :
    (iterG n t).countSym (· == Sym.g) = n + t.countSym (· == Sym.g) := by
  induction n with
  | zero => simp [iterG]
  | succ n ih =>
    have h1 : (Finset.univ : Finset (Fin (alphabet.rank .g))).card = 1 := by decide
    simp only [iterG, appG, RTree.countSym, beq_self_eq_true, ↓reduceIte, Finset.sum_const, h1,
      smul_eq_mul, one_mul, ih]
    omega

private theorem countG_iterH (n : ℕ) (t : RTree alphabet) :
    (iterH n t).countSym (· == Sym.g) = t.countSym (· == Sym.g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : (Finset.univ : Finset (Fin (alphabet.rank .h))).card = 1 := by decide
    simp [iterH, appH, h1, ih]

/-- Balanced unary-chain tree language `{ f(g^n(a), g^n(a)) | n ≥ 1 }`. -/
def balancedG : Set (RTree alphabet) :=
  { t | ∃ n : ℕ, 1 ≤ n ∧ t = appF (iterG n leafA) (iterG n leafA) }

/-- Padded balanced language `{ f(g^n(h^{m₁}(a)), g^n(h^{m₂}(a))) | n, m₁, m₂ ≥ 1 }`, resolved by
selective marking of `g`-nodes via Ogden's lemma [Kuhlmann2008]. -/
def paddedBalancedG : Set (RTree alphabet) :=
  { t | ∃ n m₁ m₂ : ℕ, 1 ≤ n ∧ 1 ≤ m₁ ∧ 1 ≤ m₂ ∧
      t = appF (iterG n (iterH m₁ leafA)) (iterG n (iterH m₂ leafA)) }

/-- Non-vacuity and non-regularity of `balancedG` via `not_isRegular_of_balanced_countSym`. -/
theorem witness_balancedG_not_regular : balancedG.Nonempty ∧ ¬ IsRegular balancedG := by
  refine ⟨⟨_, 1, le_rfl, rfl⟩, ?_⟩
  apply not_isRegular_of_balanced_countSym (A := alphabet) .f rfl (· == Sym.g)
  · rintro ch ⟨n, _, heq⟩
    simp only [appF, RTree.node.injEq, heq_eq_eq, true_and] at heq
    have h0 := congrFun heq ⟨0, by decide⟩
    have h1 := congrFun heq ⟨1, by decide⟩
    simp only [↓reduceIte] at h0
    simp only [one_ne_zero, ↓reduceIte] at h1
    rw [h0, h1]
  · intro p hp
    exact ⟨fun i => if i.val = 0 then iterG p leafA else iterG p leafA,
      ⟨p, hp, rfl⟩, by simp [countG_iterG], by simp [countG_iterG]⟩

/-- Non-vacuity and non-regularity of `paddedBalancedG` via selective `g`-marking. -/
theorem witness_paddedBalancedG_not_regular :
    paddedBalancedG.Nonempty ∧ ¬ IsRegular paddedBalancedG := by
  refine ⟨⟨_, 1, 1, 1, le_rfl, le_rfl, le_rfl, rfl⟩, ?_⟩
  apply not_isRegular_of_balanced_countSym (A := alphabet) .f rfl (· == Sym.g)
  · rintro ch ⟨n, m₁, m₂, _, _, _, heq⟩
    simp only [appF, RTree.node.injEq, heq_eq_eq, true_and] at heq
    have h0 := congrFun heq ⟨0, by decide⟩
    have h1 := congrFun heq ⟨1, by decide⟩
    simp only [↓reduceIte] at h0
    simp only [one_ne_zero, ↓reduceIte] at h1
    rw [h0, h1, countG_iterG, countG_iterG, countG_iterH, countG_iterH]
  · intro p hp
    exact ⟨fun i => if i.val = 0 then iterG p (iterH 1 leafA) else iterG p (iterH 1 leafA),
      ⟨p, 1, 1, hp, le_rfl, le_rfl, rfl⟩, by simp [countG_iterG], by simp [countG_iterG]⟩

/-- Concrete regular-language witness exercising `IsRegular.pumping` on `Set.univ`. -/
theorem witness_univ_pumping :
    ∃ p : ℕ, 1 ≤ p ∧
      ∃ (c' c : Context alphabet) (t' : RTree alphabet),
        iterG p leafA = c'.subst (c.subst t') ∧ 1 ≤ c.size ∧
        (c.subst t').size ≤ p ∧ (∀ n : ℕ, c'.subst (c.iter n t') ∈ (Set.univ : Set _)) := by
  obtain ⟨p, hp, h⟩ := (IsRegular.univ (A := alphabet)).pumping
  have hsz : ∀ n : ℕ, (iterG n leafA).size = n + leafA.size := by
    intro n
    induction n with
    | zero => simp [iterG]
    | succ n ih =>
      have h1 : (Finset.univ : Finset (Fin (alphabet.rank .g))).card = 1 := by decide
      simp only [iterG, appG, RTree.size, Finset.sum_const, h1, smul_eq_mul, one_mul, ih]
      omega
  obtain ⟨c', c, t', hdeq, hcsz, hctsz, hpump⟩ :=
    h (iterG p leafA) trivial (by rw [hsz p]; omega)
  exact ⟨p, hp, c', c, t', hdeq, hcsz, hctsz, hpump⟩

/-- Concrete regular-language witness exercising `IsRegular.ogden_strong` (`m = 2`),
`IsRegular.ogden`, `MarkedRTree.exists_marked_chain_decomposition`, `RTree.markBy`,
`Context.iterList_one`, `MarkedContext.forget_subst`, and `MarkedContext.forget_substList`. -/
theorem witness_univ_ogden_strong_and_chain :
    (∃ (c' : MarkedContext alphabet) (cs : List (MarkedContext alphabet))
        (t' : MarkedRTree alphabet),
      cs.length = 2 ∧
      (∀ c ∈ cs, 1 ≤ c.markedCount) ∧
      c'.forget.subst (Context.iterList (cs.map MarkedContext.forget) 1 t'.forget) =
        (c'.subst (MarkedContext.substList cs t')).forget) ∧
    (∃ (c' c : MarkedContext alphabet) (t' : MarkedRTree alphabet),
      1 ≤ c.markedCount ∧
      (∀ n : ℕ, c'.forget.subst (c.forget.iter n t'.forget) ∈ (Set.univ : Set _))) ∧
    (∃ (c' : MarkedContext alphabet) (cs : List (MarkedContext alphabet))
        (t' : MarkedRTree alphabet),
      cs.length = 2 ∧ (∀ c ∈ cs, 1 ≤ c.markedCount) ∧
      2 ≤ (c'.subst (MarkedContext.substList cs t')).markedCount) := by
  obtain ⟨p₁, _, hstrong⟩ := (IsRegular.univ (A := alphabet)).ogden_strong 2 (by decide)
  obtain ⟨c'₁, cs₁, t'₁, hlen₁, _, hmc₁, _, _⟩ :=
    hstrong ((iterG p₁ leafA).markBy (· == Sym.g)) trivial
      (by rw [RTree.markedCount_markBy, countG_iterG]; omega)
  obtain ⟨p₂, _, hogden⟩ := (IsRegular.univ (A := alphabet)).ogden
  obtain ⟨c'₂, c₂, t'₂, _, hmc₂, _, hpump₂⟩ :=
    hogden ((iterG p₂ leafA).markBy (· == Sym.g)) trivial
      (by rw [RTree.markedCount_markBy, countG_iterG]; omega)
  obtain ⟨p₃, _, hchain⟩ := MarkedRTree.exists_marked_chain_decomposition alphabet 2 (by decide)
  obtain ⟨c'₃, cs₃, t'₃, hlen₃, heq₃, hmc₃, _⟩ :=
    hchain ((iterG (max p₃ 2) leafA).markBy (· == Sym.g))
      (by rw [RTree.markedCount_markBy, countG_iterG]; omega)
  have hmc_tot : 2 ≤ (c'₃.subst (MarkedContext.substList cs₃ t'₃)).markedCount := by
    rw [← heq₃, RTree.markedCount_markBy, countG_iterG]
    omega
  exact ⟨⟨c'₁, cs₁, t'₁, hlen₁, hmc₁, by
      rw [Context.iterList_one, ← MarkedContext.forget_substList, ← MarkedContext.forget_subst]⟩,
    ⟨c'₂, c₂, t'₂, hmc₂, hpump₂⟩,
    ⟨c'₃, cs₃, t'₃, hlen₃, hmc₃, hmc_tot⟩⟩

end CslibFrontierTests.Computability.Automata.Tree.Ogden
