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
# Tests for Bottom-Up Finite Tree Automata, Myhill–Nerode, and Ogden's Lemma

Strict `module` client tests exercising NFTA determinization, Boolean closure, non-regularity of
perfect binary trees via Myhill–Nerode, and Ogden's / pumping lemma witnesses on `balancedG`,
`paddedBalancedG`, and `evenG`.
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

/-- Two-state deterministic bottom-up tree automaton tracking the parity (`false` = even,
`true` = odd) of the number of `g`-nodes in a tree. -/
def evenGAutomaton : TreeAutomaton alphabet where
  State := Bool
  delta
    | .a, _ => false
    | .g, ch => !(ch ⟨0, by decide⟩)
    | .h, ch => ch ⟨0, by decide⟩
    | .f, ch => xor (ch ⟨0, by decide⟩) (ch ⟨1, by decide⟩)
  accept := {false}

/-- Non-trivial regular tree language of trees with an even number of `g`-nodes. -/
def evenG : Set (RTree alphabet) := evenGAutomaton.language

private theorem evenG_isRegular : IsRegular evenG := ⟨evenGAutomaton, rfl⟩

private theorem eval_evenGAutomaton_iterG (n : ℕ) (t : RTree alphabet) :
    evenGAutomaton.eval (iterG n t) = xor (decide (n % 2 = 1)) (evenGAutomaton.eval t) := by
  induction n with
  | zero =>
    simp only [iterG]
    cases evenGAutomaton.eval t <;> rfl
  | succ n ih =>
    have hstep : evenGAutomaton.eval (iterG (n + 1) t) = !evenGAutomaton.eval (iterG n t) := by
      simp only [iterG, appG, TreeAutomaton.eval_node]
      rfl
    rw [hstep, ih]
    have hmod : (n + 1) % 2 = 1 ↔ ¬(n % 2 = 1) := by omega
    by_cases hn : n % 2 = 1
    · simp only [hmod, hn, not_true_eq_false, decide_true, decide_false]
      cases evenGAutomaton.eval t <;> rfl
    · simp only [hmod, hn, not_false_eq_true, decide_true, decide_false]
      cases evenGAutomaton.eval t <;> rfl

private theorem iterG_even_mem_evenG (k : ℕ) : iterG (2 * k) leafA ∈ evenG := by
  change evenGAutomaton.eval (iterG (2 * k) leafA) ∈ evenGAutomaton.accept
  rw [eval_evenGAutomaton_iterG]
  have hleaf : evenGAutomaton.eval leafA = false := rfl
  have hmod : (2 * k) % 2 = 0 := by omega
  rw [hleaf, hmod]
  change false ∈ ({false} : Finset Bool)
  exact Finset.mem_singleton_self false

/-- `evenG` is a proper non-empty regular tree language (`leafA ∈ evenG` and `appG leafA ∉ evenG`).
-/
theorem witness_evenG_nontrivial : leafA ∈ evenG ∧ appG leafA ∉ evenG := by
  refine ⟨iterG_even_mem_evenG 0, ?_⟩
  change true ∉ ({false} : Finset Bool)
  simp

/-- Non-trivial regular-language witness exercising `IsRegular.pumping` and
`IsRegular.ogden_countSym` on `evenG`, where membership of pumped trees requires preserving
even `g`-parity. -/
theorem witness_evenG_pumping_and_ogden_countSym :
    (∃ p : ℕ, 1 ≤ p ∧
      ∃ (c' c : Context alphabet) (t' : RTree alphabet),
        iterG (2 * p) leafA = c'.subst (c.subst t') ∧ 1 ≤ c.size ∧
        (c.subst t').size ≤ p ∧ ∀ n : ℕ, c'.subst (c.iter n t') ∈ evenG) ∧
    (∃ p : ℕ, 1 ≤ p ∧
      ∃ (c' c : Context alphabet) (t' : RTree alphabet),
        iterG (2 * p) leafA = c'.subst (c.subst t') ∧ 1 ≤ c.countSym (· == Sym.g) ∧
        (c.subst t').countSym (· == Sym.g) ≤ p ∧ ∀ n : ℕ, c'.subst (c.iter n t') ∈ evenG) := by
  have hsz : ∀ n : ℕ, (iterG n leafA).size = n + leafA.size := by
    intro n
    induction n with
    | zero => simp [iterG]
    | succ n ih =>
      have h1 : (Finset.univ : Finset (Fin (alphabet.rank .g))).card = 1 := by decide
      simp only [iterG, appG, RTree.size, Finset.sum_const, h1, smul_eq_mul, one_mul, ih]
      omega
  obtain ⟨p₁, hp₁, h₁⟩ := evenG_isRegular.pumping
  have hsz₁ : p₁ ≤ (iterG (2 * p₁) leafA).size := by
    rw [hsz]
    omega
  obtain ⟨c'₁, c₁, t'₁, hdeq₁, hcsz₁, hctsz₁, hpump₁⟩ :=
    h₁ (iterG (2 * p₁) leafA) (iterG_even_mem_evenG p₁) hsz₁
  obtain ⟨p₂, hp₂, h₂⟩ := evenG_isRegular.ogden_countSym (· == Sym.g)
  have hcnt_ge : p₂ ≤ (iterG (2 * p₂) leafA).countSym (· == Sym.g) := by
    rw [countG_iterG]
    omega
  obtain ⟨c'₂, c₂, t'₂, hdeq₂, hcnt₂, hctcnt₂, hpump₂⟩ :=
    h₂ (iterG (2 * p₂) leafA) (iterG_even_mem_evenG p₂) hcnt_ge
  exact ⟨⟨p₁, hp₁, c'₁, c₁, t'₁, hdeq₁, hcsz₁, hctsz₁, hpump₁⟩,
    ⟨p₂, hp₂, c'₂, c₂, t'₂, hdeq₂, hcnt₂, hctcnt₂, hpump₂⟩⟩

/-- Non-trivial regular-language witness exercising `IsRegular.ogden_strong` (`m = 2` and `m = 0`),
`IsRegular.ogden`, and `MarkedRTree.exists_marked_chain_decomposition` (`k = 2` and `k = 0`) on
`evenG`. -/
theorem witness_evenG_ogden_strong_and_chain :
    (∃ (c' : MarkedContext alphabet) (cs : List (MarkedContext alphabet))
        (t' : MarkedRTree alphabet),
      cs.length = 2 ∧
      (∀ c ∈ cs, 1 ≤ c.markedCount) ∧
      (∀ n : ℕ, c'.forget.subst (Context.iterList (cs.map MarkedContext.forget) n t'.forget) ∈
        evenG) ∧
      c'.forget.subst (Context.iterList (cs.map MarkedContext.forget) 1 t'.forget) =
        (c'.subst (MarkedContext.substList cs t')).forget) ∧
    (∃ (c' : MarkedContext alphabet) (t' : MarkedRTree alphabet),
      ∀ n : ℕ, c'.forget.subst (Context.iterList [] n t'.forget) ∈ evenG) ∧
    (∃ (c' c : MarkedContext alphabet) (t' : MarkedRTree alphabet),
      1 ≤ c.markedCount ∧
      ∀ n : ℕ, c'.forget.subst (c.forget.iter n t'.forget) ∈ evenG) ∧
    (∃ (c' : MarkedContext alphabet) (cs : List (MarkedContext alphabet))
        (t' : MarkedRTree alphabet),
      cs.length = 2 ∧ (∀ c ∈ cs, 1 ≤ c.markedCount) ∧
      2 ≤ (c'.subst (MarkedContext.substList cs t')).markedCount) ∧
    (∃ (p : ℕ) (c' : MarkedContext alphabet) (t' : MarkedRTree alphabet),
      1 ≤ p ∧
      (iterG p leafA).markBy (· == Sym.g) = c'.subst (MarkedContext.substList [] t')) := by
  have hmc_ge : ∀ n : ℕ, n ≤ ((iterG n leafA).markBy (· == Sym.g)).markedCount := fun n => by
    rw [RTree.markedCount_markBy, countG_iterG]
    omega
  obtain ⟨p₁, _, hstrong₂⟩ := evenG_isRegular.ogden_strong 2
  obtain ⟨c'₁, cs₁, t'₁, hlen₁, _, hmc₁, _, hpump₁⟩ :=
    hstrong₂ ((iterG (2 * p₁) leafA).markBy (· == Sym.g))
      (by simpa [RTree.forget_markBy] using iterG_even_mem_evenG p₁)
      ((Nat.le_mul_of_pos_left p₁ (by decide)).trans (hmc_ge (2 * p₁)))
  obtain ⟨p₀, _, hstrong₀⟩ := evenG_isRegular.ogden_strong 0
  obtain ⟨c'₀, cs₀, t'₀, hlen₀, _, _, _, hpump₀⟩ :=
    hstrong₀ ((iterG (2 * p₀) leafA).markBy (· == Sym.g))
      (by simpa [RTree.forget_markBy] using iterG_even_mem_evenG p₀)
      ((Nat.le_mul_of_pos_left p₀ (by decide)).trans (hmc_ge (2 * p₀)))
  have hcs₀ : cs₀ = [] := List.eq_nil_of_length_eq_zero hlen₀
  subst hcs₀
  obtain ⟨p₂, _, hogden⟩ := evenG_isRegular.ogden
  obtain ⟨c'₂, c₂, t'₂, _, hmc₂, _, hpump₂⟩ :=
    hogden ((iterG (2 * p₂) leafA).markBy (· == Sym.g))
      (by simpa [RTree.forget_markBy] using iterG_even_mem_evenG p₂)
      ((Nat.le_mul_of_pos_left p₂ (by decide)).trans (hmc_ge (2 * p₂)))
  obtain ⟨p₃, _, hchain₂⟩ := MarkedRTree.exists_marked_chain_decomposition alphabet 2
  obtain ⟨c'₃, cs₃, t'₃, hlen₃, heq₃, hmc₃, _⟩ :=
    hchain₂ ((iterG (max p₃ 2) leafA).markBy (· == Sym.g))
      ((le_max_left p₃ 2).trans (hmc_ge (max p₃ 2)))
  have hmc_tot : 2 ≤ (c'₃.subst (MarkedContext.substList cs₃ t'₃)).markedCount := by
    rw [← heq₃]
    exact (le_max_right p₃ 2).trans (hmc_ge (max p₃ 2))
  obtain ⟨p₄, hp₄, hchain₀⟩ := MarkedRTree.exists_marked_chain_decomposition alphabet 0
  obtain ⟨c'₄, cs₄, t'₄, hlen₄, heq₄, _, _⟩ :=
    hchain₀ ((iterG p₄ leafA).markBy (· == Sym.g)) (hmc_ge p₄)
  have hcs₄ : cs₄ = [] := List.eq_nil_of_length_eq_zero hlen₄
  subst hcs₄
  exact ⟨⟨c'₁, cs₁, t'₁, hlen₁, hmc₁, hpump₁, by
      rw [Context.iterList_one, ← MarkedContext.forget_substList, ← MarkedContext.forget_subst]⟩,
    ⟨c'₀, t'₀, by simpa using hpump₀⟩,
    ⟨c'₂, c₂, t'₂, hmc₂, hpump₂⟩,
    ⟨c'₃, cs₃, t'₃, hlen₃, hmc₃, hmc_tot⟩,
    ⟨p₄, c'₄, t'₄, hp₄, heq₄⟩⟩

end CslibFrontierTests.Computability.Automata.Tree.Ogden

end

namespace CslibFrontierTests.Computability.Automata.Tree.Basic

open Cslib.Automata.Tree

/-- Binary-and-leaf ranked alphabet with a nullary symbol `false` and a binary symbol `true`. -/
abbrev binAlpha : RankedAlphabet.{0} where
  Symbol := Bool
  rank b := if b then 2 else 0

/-- Leaf node over `binAlpha`. -/
def leaf : RTree binAlpha := .node false Fin.elim0

/-- Binary internal node over `binAlpha`. -/
def branch (l r : RTree binAlpha) : RTree binAlpha :=
  .node true fun i => if i.val = 0 then l else r

/-- Complete binary tree of height `n`. -/
def perfect : ℕ → RTree binAlpha
  | 0 => leaf
  | n + 1 => branch (perfect n) (perfect n)

/-- Height of a binary tree over `binAlpha`. -/
noncomputable def height : RTree binAlpha → ℕ
  | .node false _ => 0
  | .node true ch => 1 + max (height (ch ⟨0, by decide⟩)) (height (ch ⟨1, by decide⟩))

/-- Nondeterministic bottom-up tree automaton accepting trees containing at least one internal
binary node: exercises `NFTA.language_toDFTA`, `isRegular_iff_exists_nfta`, and Boolean closure
(`IsRegular.empty`, `IsRegular.univ`, `IsRegular.compl`, `IsRegular.inter`, `IsRegular.union`,
`IsRegular.sdiff`). -/
example :
    let N : NFTA binAlpha :=
      { State := Bool
        delta := fun b qs =>
          match b with
          | true =>
            if qs ⟨0, by decide⟩ || qs ⟨1, by decide⟩ then {true} else {false, true}
          | false => {false}
        accept := {true} }
    leaf ∉ N.toDFTA.language ∧ branch leaf leaf ∈ N.toDFTA.language ∧
      IsRegular ((N.languageᶜ ∪ N.language) \ (∅ ∩ Set.univ)) := by
  intro N
  have hreg : IsRegular N.language := (isRegular_iff_exists_nfta N.language).mpr ⟨N, rfl⟩
  have hleaf : leaf ∉ N.toDFTA.language := by
    rw [NFTA.language_toDFTA, NFTA.mem_language_iff]
    rintro ⟨q, hq, hr⟩
    cases hr with
    | node _ _ _ _ _ hs =>
      simp only [N, Finset.mem_singleton] at hq hs
      exact Bool.false_ne_true (hs.symm.trans hq)
  have hbr : branch leaf leaf ∈ N.toDFTA.language := by
    rw [NFTA.language_toDFTA, NFTA.mem_language_iff]
    have hl : N.Reaches leaf false :=
      NFTA.Reaches.node (N := N) false _ Fin.elim0 false (fun i => Fin.elim0 i) (by decide)
    exact ⟨true, Finset.mem_singleton_self _,
      NFTA.Reaches.node (N := N) true _ (fun _ => false) true (fun _ => by split_ifs <;> exact hl)
        (by decide)⟩
  exact ⟨hleaf, hbr, (hreg.compl.union hreg).sdiff (IsRegular.empty.inter IsRegular.univ)⟩

/-- **Non-regularity of perfect binary trees** via the Myhill–Nerode theorem
`isRegular_iff_finite_nerodeQuotient`: the trees `perfect n` (`n : ℕ`) occupy pairwise distinct
syntactic equivalence classes because `branch □ (perfect n)` belongs to `L` iff the hole contains
`perfect n`. -/
example : ¬ IsRegular {t : RTree binAlpha | ∃ n, t = perfect n} := by
  set L : Set (RTree binAlpha) := {t | ∃ n, t = perfect n}
  have hheight (n : ℕ) : height (perfect n) = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change 1 + max (height (perfect n)) (height (perfect n)) = n + 1
      rw [ih, max_self, Nat.add_comm]
  have hperf_inj : Function.Injective perfect := fun m n h => by
    simpa only [hheight] using congrArg height h
  rw [isRegular_iff_finite_nerodeQuotient]
  intro hfin
  refine not_injective_infinite_finite (fun n : ℕ => Quotient.mk (nerodeSetoid L) (perfect n)) ?_
  intro m n hmn
  let z : Fin (binAlpha.rank true) := ⟨0, by decide⟩
  let o : Fin (binAlpha.rank true) := ⟨1, by decide⟩
  let c : Context binAlpha := Context.node (A := binAlpha) true z .hole fun _ _ => perfect n
  have hmem : c.subst (perfect n) ∈ L := ⟨n + 1, by
    refine congrArg (RTree.node (A := binAlpha) true) (funext fun i => ?_)
    change (if h : i = z then perfect n else perfect n) =
      if i.val = 0 then perfect n else perfect n
    split_ifs <;> rfl⟩
  obtain ⟨k, hk⟩ := (Quotient.exact hmn c).mpr hmem
  cases k with
  | zero => cases hk
  | succ k =>
    have hch : (fun i : Fin (binAlpha.rank true) => if h : i = z then perfect m else perfect n) =
        fun i => if i.val = 0 then perfect k else perfect k := by
      injection hk with _ h
    have h0 : perfect m = perfect k := congrFun hch z
    have h1 : perfect n = perfect k := congrFun hch o
    exact hperf_inj (h0.trans h1.symm)

end CslibFrontierTests.Computability.Automata.Tree.Basic
