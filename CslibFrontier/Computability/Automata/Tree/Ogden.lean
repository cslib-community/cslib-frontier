/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Tree.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Ogden's Lemma and Pumping Lemma for Regular Tree Languages

This module establishes the standard and generalized (multi-context) forms of Ogden's lemma for
regular tree languages following Kuhlmann [Kuhlmann2008] (cf. Ogden [Ogden1968] and Bader–Moura
[BaderMoura1982] for context-free word languages, and Comon et al. [ComonEtAl2008] for the tree
pumping lemma):

* **Context chains and synchronized pumping** (`Context.substList`, `Context.iterList`,
  `TreeAutomaton.eval_iterList_eq`): sequential substitution of a list of single-hole contexts,
  synchronized `n`-fold pumping `c₁^n ⋯ c_m^n · t`, and invariance of bottom-up automaton
  evaluation when every context preserves the state at its hole.
* **Marked ranked trees and marked contexts** (`MarkedRTree`, `MarkedContext`, `RTree.markBy`):
  ranked trees and single-hole contexts carrying Boolean node markings, together with forgetful
  projections and additive marked-node counts.
* **Interesting-node chain decomposition** (`MarkedRTree.exists_marked_chain_decomposition`;
  [Kuhlmann2008]): for every finite ranked alphabet `A` and `k ≥ 1`, there exists `p ≥ 1`
  (explicitly `∑_{i=0}^k A.maxRank ^ i` when `A.maxRank ≥ 1`, and `2` when `A.maxRank = 0`) such
  that every marked tree with at least `p` marked nodes decomposes into `c' · c₁ ⋯ c_k · t'` with
  at least one marked node in each `c_i` and at most `p` marked nodes in `c₁ ⋯ c_k · t'`.
* **Generalized and standard Ogden's lemmas and pumping lemma** (`IsRegular.ogden_strong`,
  `IsRegular.ogden`, `IsRegular.ogden_countSym`, `IsRegular.pumping`; [Kuhlmann2008],
  [ComonEtAl2008]): synchronized pumping of `m` marked contexts along a spine (for all `n : ℕ`,
  including `n = 0`), single-context Ogden's lemma, its direct unmarked symbol-predicate
  specialization, the classical size pumping lemma, and a balanced binary-root non-regularity
  criterion (`not_isRegular_of_balanced_countSym`).

## Main definitions

* `Cslib.Automata.Tree.Context.substList`, `Cslib.Automata.Tree.Context.iterList`: sequential
  context substitution and synchronized `n`-fold iteration.
* `Cslib.Automata.Tree.MarkedRTree`, `Cslib.Automata.Tree.MarkedContext`: ranked trees and
  single-hole contexts with Boolean node markings.
* `Cslib.Automata.Tree.RTree.markBy`: marking nodes of a ranked tree by a symbol predicate.

## Main results

* `Cslib.Automata.Tree.MarkedRTree.exists_marked_chain_decomposition`: marked-tree chain
  decomposition [Kuhlmann2008].
* `Cslib.Automata.Tree.IsRegular.ogden_strong`: generalized multi-context Ogden's lemma for regular
  tree languages ([Kuhlmann2008]; cf. [BaderMoura1982]).
* `Cslib.Automata.Tree.IsRegular.ogden`: Ogden's lemma for regular tree languages ([Kuhlmann2008];
  cf. [Ogden1968]).
* `Cslib.Automata.Tree.IsRegular.ogden_countSym`: symbol-predicate Ogden's lemma stated directly on
  unmarked trees and contexts.
* `Cslib.Automata.Tree.IsRegular.pumping`: pumping lemma for regular tree languages
  ([ComonEtAl2008], [Kuhlmann2008]).
* `Cslib.Automata.Tree.not_isRegular_of_balanced_countSym`: non-regularity criterion for tree
  languages enforcing equal symbol-predicate counts across the two children of a binary root.

## References

* [C. Bader and A. Moura, *A Generalization of Ogden's Lemma*][BaderMoura1982]
* [H. Comon, M. Dauchet, R. Gilleron, C. Löding, F. Jacquemard, D. Lugiez, S. Tison, and
  M. Tommasi, *Tree Automata Techniques and Applications*][ComonEtAl2008]
* [M. Kuhlmann, *Ogden's Lemma for Regular Tree Languages*][Kuhlmann2008]
* [W. Ogden, *A Helpful Result for Proving Inherent Ambiguity*][Ogden1968]
-/

public section

universe u

namespace Cslib.Automata.Tree

/-! ### Context chains and synchronized pumping -/

section ContextChains

variable {A : RankedAlphabet.{u}}

/-- Sequential substitution `c₁ · (c₂ · ⋯ (c_m · t))` of a list of contexts around a tree `t`. -/
@[expose] def Context.substList : List (Context A) → RTree A → RTree A
  | [], t => t
  | c :: cs, t => c.subst (Context.substList cs t)

/-- Synchronized `n`-fold pumping `c₁^n · (c₂^n · ⋯ (c_m^n · t))` of a context chain. -/
@[expose] def Context.iterList (cs : List (Context A)) (n : ℕ) (t : RTree A) : RTree A :=
  cs.foldr (fun c acc => c.iter n acc) t

/-- Synchronized `1`-fold iteration equals sequential substitution. -/
@[simp] theorem Context.iterList_one (cs : List (Context A)) (t : RTree A) :
    Context.iterList cs 1 t = Context.substList cs t := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [Context.iterList, List.foldr_cons, Context.iter, Context.substList] at ih ⊢
    rw [ih]

/-- If every context in `cs` fixes `M.eval t`, then synchronized `n`-fold pumping preserves
`M.eval` for every `n : ℕ`. -/
theorem TreeAutomaton.eval_iterList_eq (M : TreeAutomaton A) (cs : List (Context A)) (t : RTree A)
    (hfix : ∀ c ∈ cs, M.evalCtx c (M.eval t) = M.eval t) (n : ℕ) :
    M.eval (Context.iterList cs n t) = M.eval t := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [Context.iterList, List.foldr_cons] at ih ⊢
    have htail := ih fun d hd => hfix d (List.mem_cons_of_mem c hd)
    rw [M.eval_iter_eq c _ (by simpa [htail] using hfix c List.mem_cons_self) n, htail]

end ContextChains

/-! ### Marked ranked trees and marked contexts -/

/-- A ranked tree over `A` in which each node carries a Boolean marking indicating whether
it is distinguished. -/
inductive MarkedRTree (A : RankedAlphabet.{u}) : Type u
  /-- A node labeled by `f`, marked iff `marked = true`, with `A.rank f` marked children. -/
  | node (f : A.Symbol) (marked : Bool)
      (children : Fin (A.rank f) → MarkedRTree A) : MarkedRTree A

namespace MarkedRTree

variable {A : RankedAlphabet.{u}}

/-- Forget the Boolean markings of a `MarkedRTree`, yielding the underlying `RTree`. -/
@[expose] def forget : MarkedRTree A → RTree A
  | .node f _ children => .node f (fun i => (children i).forget)

/-- The number of marked (distinguished) nodes in a `MarkedRTree`. -/
@[expose] def markedCount : MarkedRTree A → ℕ
  | .node _ m children => (if m then 1 else 0) + ∑ i, (children i).markedCount

/-- Predicate stating that every node of a marked tree is marked iff its symbol satisfies `p`. -/
private def AllMarkedBy (p : A.Symbol → Bool) : MarkedRTree A → Prop
  | .node f m children => m = p f ∧ ∀ i, (children i).AllMarkedBy p

/-- When markings agree with a symbol predicate `p`, `markedCount` equals `countSym p`. -/
private theorem markedCount_eq_countSym_of_allMarkedBy {p : A.Symbol → Bool} {t : MarkedRTree A}
    (ht : t.AllMarkedBy p) : t.markedCount = t.forget.countSym p := by
  induction t with
  | node f m children ih =>
    obtain ⟨hm, hch⟩ := ht
    subst hm
    simp only [markedCount, forget, RTree.countSym]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ih i (hch i)

end MarkedRTree

namespace RTree

variable {A : RankedAlphabet.{u}}

/-- Mark every node of a ranked tree according to a symbol predicate `p`. -/
@[expose] def markBy (p : A.Symbol → Bool) : RTree A → MarkedRTree A
  | .node f children => .node f (p f) (fun i => (children i).markBy p)

/-- Forgetting markings after `markBy` recovers the original tree. -/
theorem forget_markBy (p : A.Symbol → Bool) (t : RTree A) :
    (t.markBy p).forget = t := by
  induction t with
  | node f children ih =>
    simp [markBy, MarkedRTree.forget, ih]

/-- The marked-node count of `t.markBy p` equals `t.countSym p`. -/
theorem markedCount_markBy (p : A.Symbol → Bool) (t : RTree A) :
    (t.markBy p).markedCount = t.countSym p := by
  induction t with
  | node f children ih =>
    simp [markBy, MarkedRTree.markedCount, countSym, ih]

/-- Every node of `t.markBy p` is marked according to `p`. -/
private theorem allMarkedBy_markBy (p : A.Symbol → Bool) (t : RTree A) :
    (t.markBy p).AllMarkedBy p := by
  induction t with
  | node f children ih =>
    exact ⟨rfl, ih⟩

end RTree

/-- A single-hole context over `A` whose non-hole nodes carry Boolean markings. -/
inductive MarkedContext (A : RankedAlphabet.{u}) : Type u
  /-- The empty marked context consisting solely of the hole. -/
  | hole : MarkedContext A
  /-- A marked node labeled by `f`, with the hole occurring in child `holeIdx`. -/
  | node (f : A.Symbol) (marked : Bool) (holeIdx : Fin (A.rank f))
      (holeChild : MarkedContext A)
      (otherChildren : (i : Fin (A.rank f)) → i ≠ holeIdx → MarkedRTree A) :
      MarkedContext A

namespace MarkedContext

variable {A : RankedAlphabet.{u}}

/-- Forget the Boolean markings of a `MarkedContext`, yielding a `Context`. -/
@[expose] def forget : MarkedContext A → Context A
  | .hole => .hole
  | .node f _ idx hc oc => .node f idx hc.forget (fun i h => (oc i h).forget)

/-- The number of marked non-hole nodes in a `MarkedContext`. -/
@[expose] def markedCount : MarkedContext A → ℕ
  | .hole => 0
  | .node f m idx hc oc =>
      (if m then 1 else 0) + hc.markedCount +
        ∑ i : Fin (A.rank f), if h : i = idx then 0 else (oc i h).markedCount

/-- Substitution of a marked tree into the hole of a marked context. -/
@[expose] def subst : MarkedContext A → MarkedRTree A → MarkedRTree A
  | .hole, t => t
  | .node f m idx hc oc, t =>
      .node f m (fun i => if h : i = idx then hc.subst t else oc i h)

/-- Sequential substitution of a list of marked contexts into a marked tree. -/
@[expose] def substList : List (MarkedContext A) → MarkedRTree A → MarkedRTree A
  | [], t => t
  | c :: cs, t => c.subst (substList cs t)

private def comp : MarkedContext A → MarkedContext A → MarkedContext A
  | .hole, c₂ => c₂
  | .node f m idx hc oc, c₂ => .node f m idx (hc.comp c₂) oc

private def compList : List (MarkedContext A) → MarkedContext A
  | [] => .hole
  | c :: cs => c.comp (compList cs)

private def suffixTree (cs : List (MarkedContext A)) (t' : MarkedRTree A) (i : ℕ) :
    MarkedRTree A :=
  substList (cs.drop i) t'

private def segment (cs : List (MarkedContext A)) (i j : ℕ) : MarkedContext A :=
  compList ((cs.drop i).take (j - i))

private def AllMarkedBy (p : A.Symbol → Bool) : MarkedContext A → Prop
  | .hole => True
  | .node f m idx hc oc =>
      m = p f ∧ hc.AllMarkedBy p ∧ ∀ i (h : i ≠ idx), (oc i h).AllMarkedBy p

/-- Forgetting markings commutes with context substitution. -/
theorem forget_subst (c : MarkedContext A) (t : MarkedRTree A) :
    (c.subst t).forget = c.forget.subst t.forget := by
  induction c with
  | hole => rfl
  | node f m idx hc oc ih =>
    simp only [subst, MarkedRTree.forget, forget, Context.subst]
    congr 1
    ext i
    split_ifs with h
    · exact ih
    · rfl

private theorem comp_subst (c₁ c₂ : MarkedContext A) (t : MarkedRTree A) :
    (c₁.comp c₂).subst t = c₁.subst (c₂.subst t) := by
  induction c₁ with
  | hole => rfl
  | node f m idx hc oc ih =>
    simp only [comp, subst]
    congr 1
    ext i
    split_ifs with h
    · exact ih
    · rfl

/-- Marked-node counts are additive under marked-context substitution. -/
theorem markedCount_subst (c : MarkedContext A) (t : MarkedRTree A) :
    (c.subst t).markedCount = c.markedCount + t.markedCount := by
  induction c with
  | hole => simp [subst, markedCount]
  | node f m idx hc oc ih =>
    simp only [subst, MarkedRTree.markedCount, markedCount]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
    rw [← Finset.add_sum_erase
      (f := fun i => if h : i = idx then 0 else (oc i h).markedCount)
      Finset.univ (Finset.mem_univ idx)]
    rw [dite_eq_left rfl, dite_eq_left rfl, ih]
    have hsum :
        ∑ i ∈ Finset.univ.erase idx, (if h : i = idx then hc.subst t else oc i h).markedCount =
        ∑ i ∈ Finset.univ.erase idx, if h : i = idx then 0 else (oc i h).markedCount := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ idx := Finset.ne_of_mem_erase hi
      simp [hne]
    rw [hsum]
    omega

private theorem markedCount_comp (c₁ c₂ : MarkedContext A) :
    (c₁.comp c₂).markedCount = c₁.markedCount + c₂.markedCount := by
  induction c₁ with
  | hole => simp [comp, markedCount]
  | node f m idx hc oc ih =>
    simp only [comp, markedCount, ih]
    omega

/-- Forgetting markings commutes with sequential substitution of a context list. -/
theorem forget_substList (cs : List (MarkedContext A)) (t : MarkedRTree A) :
    (substList cs t).forget = Context.substList (cs.map forget) t.forget := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [substList, Context.substList, forget_subst, ih]

private theorem substList_append (cs₁ cs₂ : List (MarkedContext A)) (t : MarkedRTree A) :
    substList (cs₁ ++ cs₂) t = (compList cs₁).subst (substList cs₂ t) := by
  induction cs₁ with
  | nil => rfl
  | cons c cs₁ ih =>
    simp only [List.cons_append, substList, compList, comp_subst, ih]

private theorem segment_subst_suffixTree (cs : List (MarkedContext A)) (t' : MarkedRTree A)
    {i j : ℕ} (hij : i ≤ j) :
    (segment cs i j).subst (suffixTree cs t' j) = suffixTree cs t' i := by
  simp only [segment, suffixTree]
  rw [← substList_append]
  congr 1
  have h : cs.drop j = (cs.drop i).drop (j - i) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [h, List.take_append_drop]

private theorem one_le_markedCount_segment (cs : List (MarkedContext A))
    (hcs : ∀ c ∈ cs, 1 ≤ c.markedCount)
    {i j : ℕ} (hij : i < j) (hj : j ≤ cs.length) :
    1 ≤ (segment cs i j).markedCount := by
  unfold segment
  have hlen : 0 < ((cs.drop i).take (j - i)).length := by
    simp only [List.length_take, List.length_drop]
    omega
  cases h : (cs.drop i).take (j - i) with
  | nil => simp [h] at hlen
  | cons c l =>
    have hc : c ∈ cs :=
      List.mem_of_mem_drop (i := i)
        (List.mem_of_mem_take (i := j - i) (h ▸ List.mem_cons_self))
    have h1 : 1 ≤ c.markedCount := hcs c hc
    simp only [compList, markedCount_comp]
    omega

private theorem markedCount_suffixTree_le (cs : List (MarkedContext A)) (t' : MarkedRTree A)
    (i : ℕ) : (suffixTree cs t' i).markedCount ≤ (substList cs t').markedCount := by
  have h := segment_subst_suffixTree cs t' (Nat.zero_le i)
  simp only [suffixTree, List.drop_zero] at h
  rw [← h, markedCount_subst]
  exact Nat.le_add_left _ _

private theorem allMarkedBy_subst_inv {p : A.Symbol → Bool} {c : MarkedContext A}
    {t : MarkedRTree A} (h : (c.subst t).AllMarkedBy p) :
    c.AllMarkedBy p ∧ t.AllMarkedBy p := by
  induction c with
  | hole => exact ⟨trivial, h⟩
  | node f m idx hc oc ih =>
    simp only [subst, MarkedRTree.AllMarkedBy] at h
    obtain ⟨hm, hch⟩ := h
    have hhc : (hc.subst t).AllMarkedBy p := by
      simpa using hch idx
    obtain ⟨hhc_ctx, ht⟩ := ih hhc
    refine ⟨⟨hm, hhc_ctx, fun i hi => ?_⟩, ht⟩
    simpa [hi] using hch i

private theorem markedCount_eq_countSym_of_allMarkedBy {p : A.Symbol → Bool}
    {c : MarkedContext A} (hc : c.AllMarkedBy p) : c.markedCount = c.forget.countSym p := by
  induction c with
  | hole => rfl
  | node f m idx hc' oc ih =>
    obtain ⟨hm, hhc, hoc⟩ := hc
    subst hm
    simp only [markedCount, forget, Context.countSym, ih hhc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · exact MarkedRTree.markedCount_eq_countSym_of_allMarkedBy (hoc i h)

end MarkedContext

/-! ### Geometric bound and interesting-node decomposition -/

private def geometricBound (m n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), m ^ i

private theorem geometricBound_zero (m : ℕ) : geometricBound m 0 = 1 := by
  simp [geometricBound]

private theorem geometricBound_succ (m n : ℕ) :
    geometricBound m (n + 1) = 1 + m * geometricBound m n := by
  unfold geometricBound
  rw [Finset.sum_range_succ', pow_zero, add_comm]
  congr 1
  rw [Finset.mul_sum]
  simp only [pow_succ']

private theorem geometricBound_pos (m n : ℕ) : 1 ≤ geometricBound m n := by
  cases n with
  | zero => simp [geometricBound_zero]
  | succ n =>
    rw [geometricBound_succ]
    omega

private theorem geometricBound_lt_succ {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    geometricBound m n < geometricBound m (n + 1) := by
  rw [geometricBound_succ]
  nlinarith

namespace MarkedRTree

variable {A : RankedAlphabet.{u}}

private def isInteresting : MarkedRTree A → Bool
  | .node _ m children =>
      m || decide (2 ≤ (Finset.univ.filter (fun i => 1 ≤ (children i).markedCount)).card)

private def maxInteresting : MarkedRTree A → ℕ
  | t@(.node _ _ children) =>
      (if t.isInteresting then 1 else 0) +
        Finset.univ.sup (fun i => (children i).maxInteresting)

private theorem maxInteresting_zero_iff (t : MarkedRTree A) :
    t.maxInteresting = 0 ↔ t.markedCount = 0 := by
  induction t with
  | node f m children ih =>
    simp only [maxInteresting, markedCount, isInteresting]
    constructor
    · intro h
      rcases Nat.add_eq_zero_iff.mp h with ⟨h1, h2⟩
      have hm : m = false := by
        cases m <;> simp_all
      have hch : ∀ i, (children i).markedCount = 0 := by
        intro i
        rw [← ih i]
        have hle : (children i).maxInteresting ≤
            Finset.univ.sup (fun j => (children j).maxInteresting) :=
          Finset.le_sup (f := fun j => (children j).maxInteresting) (Finset.mem_univ i)
        omega
      simp [hm, hch]
    · intro h
      rcases Nat.add_eq_zero_iff.mp h with ⟨hm_if, hsum⟩
      have hm : m = false := by
        cases m <;> simp_all
      have hch : ∀ i, (children i).markedCount = 0 := fun i =>
        Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
      have hch_max : ∀ i, (children i).maxInteresting = 0 := fun i => (ih i).mpr (hch i)
      have hsup : Finset.univ.sup (fun i => (children i).maxInteresting) = 0 :=
        Finset.sup_eq_zero.mpr fun i _ => hch_max i
      have hfilt : (Finset.univ.filter (fun i => 1 ≤ (children i).markedCount)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        have := hch i
        omega
      simp [hm, hsup, hfilt]

private theorem markedCount_le_of_not_isInteresting {f : A.Symbol} {m : Bool}
    {children : Fin (A.rank f) → MarkedRTree A} {bound : ℕ}
    (hfalse : (MarkedRTree.node f m children).isInteresting = false)
    (hch : ∀ i, (children i).markedCount ≤ bound) :
    (MarkedRTree.node f m children).markedCount ≤ bound := by
  simp only [isInteresting, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at hfalse
  obtain ⟨hm, hcard⟩ := hfalse
  set S := Finset.univ.filter (fun i : Fin (A.rank f) => 1 ≤ (children i).markedCount)
  have hsum : ∑ i, (children i).markedCount = ∑ i ∈ S, (children i).markedCount := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (A.rank f) => 1 ≤ (children i).markedCount)]
    have hzero : ∑ i ∈ Finset.univ.filter
        (fun i : Fin (A.rank f) => ¬ 1 ≤ (children i).markedCount),
        (children i).markedCount = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      omega
    rw [hzero, add_zero]
  have hS : S.card = 0 ∨ S.card = 1 := by omega
  rcases hS with hS0 | hS1
  · rw [Finset.card_eq_zero] at hS0
    simp only [markedCount, hm, Bool.false_eq_true, ↓reduceIte, zero_add,
      hsum, hS0, Finset.sum_empty]
    exact Nat.zero_le _
  · rw [Finset.card_eq_one] at hS1
    obtain ⟨i₀, hi₀⟩ := hS1
    simp only [markedCount, hm, Bool.false_eq_true, ↓reduceIte, zero_add,
      hsum, hi₀, Finset.sum_singleton]
    exact hch i₀

private theorem markedCount_le_geometricBound (t : MarkedRTree A) (n : ℕ)
    (h : t.maxInteresting ≤ n + 1) :
    t.markedCount ≤ geometricBound A.maxRank n := by
  induction t generalizing n with
  | node f m children ih =>
    have hmax : ∀ i, (children i).maxInteresting ≤
        Finset.univ.sup (fun j => (children j).maxInteresting) :=
      fun i => Finset.le_sup (f := fun j => (children j).maxInteresting) (Finset.mem_univ i)
    by_cases hint : (MarkedRTree.node f m children).isInteresting = true
    · simp only [maxInteresting, hint, ↓reduceIte] at h
      cases n with
      | zero =>
        have hzero : ∀ i, (children i).markedCount = 0 := by
          intro i
          rw [← maxInteresting_zero_iff]
          have := hmax i
          omega
        simp only [markedCount, hzero, Finset.sum_const_zero, add_zero, geometricBound_zero]
        split_ifs <;> omega
      | succ n' =>
        have hle : ∀ i, (children i).markedCount ≤ geometricBound A.maxRank n' := fun i =>
          ih i n' (by have := hmax i; omega)
        calc (MarkedRTree.node f m children).markedCount
            = (if m then 1 else 0) + ∑ i, (children i).markedCount := rfl
          _ ≤ 1 + ∑ _i : Fin (A.rank f), geometricBound A.maxRank n' := by
              gcongr
              · split_ifs <;> omega
              · exact hle _
          _ = 1 + A.rank f * geometricBound A.maxRank n' := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ 1 + A.maxRank * geometricBound A.maxRank n' := by
              gcongr
              exact A.rank_le_maxRank f
          _ = geometricBound A.maxRank (n' + 1) := (geometricBound_succ A.maxRank n').symm
    · have hfalse : (MarkedRTree.node f m children).isInteresting = false :=
        Bool.eq_false_iff.mpr hint
      simp only [maxInteresting, hfalse, Bool.false_eq_true, ↓reduceIte, zero_add] at h
      exact markedCount_le_of_not_isInteresting hfalse fun i => ih i n (le_trans (hmax i) h)

private theorem geometricBound_le_maxInteresting (hm : 1 ≤ A.maxRank) (t : MarkedRTree A) (k : ℕ)
    (h : geometricBound A.maxRank k ≤ t.markedCount) :
    k + 1 ≤ t.maxInteresting := by
  by_contra hlt
  have hle : t.maxInteresting ≤ k := by omega
  rcases Nat.eq_zero_or_pos t.maxInteresting with hz | hpos
  · rw [t.maxInteresting_zero_iff] at hz
    have := geometricBound_pos A.maxRank k
    omega
  · have hk : 1 ≤ k := by omega
    have h1 : t.maxInteresting ≤ (k - 1) + 1 := by omega
    have h2 : t.markedCount ≤ geometricBound A.maxRank (k - 1) :=
      t.markedCount_le_geometricBound (k - 1) h1
    have h3 : geometricBound A.maxRank (k - 1) < geometricBound A.maxRank k := by
      have := geometricBound_lt_succ hm (k - 1)
      rwa [Nat.sub_add_cancel hk] at this
    omega

private theorem extract_subtree_eq_maxInteresting (t : MarkedRTree A) (target : ℕ)
    (htarget : 1 ≤ target) (h : target ≤ t.maxInteresting) :
    ∃ (c : MarkedContext A) (u : MarkedRTree A),
      t = c.subst u ∧ u.maxInteresting = target := by
  induction t with
  | node f m children ih =>
    rcases Nat.eq_or_lt_of_le h with h_eq | h_lt
    · exact ⟨.hole, .node f m children, rfl, h_eq.symm⟩
    · simp only [maxInteresting] at h_lt
      have h_le_sup : target ≤ Finset.univ.sup fun i => (children i).maxInteresting := by
        split_ifs at h_lt <;> omega
      have h_ex : ∃ i, target ≤ (children i).maxInteresting := by
        by_contra h_neg
        push Not at h_neg
        have h_sup_le :
            Finset.univ.sup (fun i => (children i).maxInteresting) ≤ target - 1 :=
          Finset.sup_le fun i _ => Nat.le_sub_one_of_lt (h_neg i)
        omega
      obtain ⟨i, hi⟩ := h_ex
      obtain ⟨c', u, hc', hu⟩ := ih i hi
      refine ⟨.node f m i c' (fun j _ => children j), u, ?_, hu⟩
      simp only [MarkedContext.subst]
      congr 1
      ext j
      split_ifs with hji
      · rw [hji, hc']
      · rfl

private theorem one_le_markedCount_node_of_isInteresting {f : A.Symbol} {m : Bool}
    {children : Fin (A.rank f) → MarkedRTree A} (i₀ : Fin (A.rank f)) (c'₀ : MarkedContext A)
    (hm_int : (MarkedRTree.node f m children).isInteresting = true) :
    1 ≤ (MarkedContext.node f m i₀ c'₀ (fun i _ => children i)).markedCount := by
  simp only [isInteresting, Bool.or_eq_true, decide_eq_true_eq] at hm_int
  rcases hm_int with rfl | hcard
  · simp only [MarkedContext.markedCount, ↓reduceIte]
    omega
  · have hlt : 1 < (Finset.univ.filter (fun i => 1 ≤ (children i).markedCount)).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ⟨j, hjne, hjmc⟩ : ∃ j, j ≠ i₀ ∧ 1 ≤ (children j).markedCount := by
      by_cases ha0 : a = i₀
      · exact ⟨b, fun hb0 => hab (ha0.trans hb0.symm), hb⟩
      · exact ⟨a, ha0, ha⟩
    have hle : (children j).markedCount ≤
        ∑ i : Fin (A.rank f), if h : i = i₀ then 0 else (children i).markedCount := by
      calc (children j).markedCount
          = if h : j = i₀ then 0 else (children j).markedCount := by simp [hjne]
        _ ≤ ∑ i : Fin (A.rank f), if h : i = i₀ then 0 else (children i).markedCount :=
            Finset.single_le_sum
              (f := fun i => if _ : i = i₀ then 0 else (children i).markedCount)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simp only [MarkedContext.markedCount]
    omega

private theorem extract_marked_chain (r : ℕ) (s : MarkedRTree A) (h : r + 1 ≤ s.maxInteresting) :
    ∃ (c' : MarkedContext A) (cs : List (MarkedContext A)) (t' : MarkedRTree A),
      cs.length = r ∧
      s = c'.subst (MarkedContext.substList cs t') ∧
      (∀ c ∈ cs, 1 ≤ c.markedCount) := by
  induction s generalizing r with
  | node f m children ih =>
    cases r with
    | zero =>
      exact ⟨.hole, [], .node f m children, rfl, rfl, fun _ hc => nomatch hc⟩
    | succ r =>
      simp only [maxInteresting] at h
      by_cases hne : (Finset.univ : Finset (Fin (A.rank f))).Nonempty
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
          (fun i => (children i).maxInteresting)
        rw [hi₀] at h
        by_cases hm_int : (MarkedRTree.node f m children).isInteresting
        · simp only [hm_int, ↓reduceIte] at h
          have hr1 : r + 1 ≤ (children i₀).maxInteresting := by omega
          obtain ⟨c'₀, cs, t', hlen, heq, hmc⟩ := ih i₀ r hr1
          refine ⟨.hole,
            MarkedContext.node f m i₀ c'₀ (fun i _ => children i) :: cs,
            t', by simp [hlen], ?_, ?_⟩
          · simp only [MarkedContext.subst, MarkedContext.substList]
            congr 1
            ext i
            split_ifs with hi
            · subst hi
              exact heq
            · rfl
          · intro c hc
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hc
            · exact one_le_markedCount_node_of_isInteresting i₀ c'₀ hm_int
            · exact hmc c hc
        · simp only [hm_int, Bool.false_eq_true, ↓reduceIte, zero_add] at h
          obtain ⟨c'₀, cs, t', hlen, heq, hmc⟩ := ih i₀ (r + 1) h
          refine ⟨MarkedContext.node f m i₀ c'₀ (fun i _ => children i),
            cs, t', hlen, ?_, hmc⟩
          simp only [MarkedContext.subst]
          congr 1
          ext i
          split_ifs with hi
          · subst hi
            exact heq
          · rfl
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp only [hne, Finset.sup_empty, bot_eq_zero'] at h
        split_ifs at h <;> omega

/-- **Marked-tree chain decomposition** [Kuhlmann2008]:
For every ranked alphabet `A` and every `k ≥ 1`, there exists `p ≥ 1` such that every marked tree
`tm` with at least `p` marked nodes decomposes as `tm = c' · c₁ ⋯ c_k · t'` where each `c_i`
contains at least one marked node and `c₁ ⋯ c_k · t'` contains at most `p` marked nodes. -/
theorem exists_marked_chain_decomposition (A : RankedAlphabet.{u}) (k : ℕ) (hk : 1 ≤ k) :
    ∃ p : ℕ, 1 ≤ p ∧
      ∀ (tm : MarkedRTree A), p ≤ tm.markedCount →
        ∃ (c' : MarkedContext A) (cs : List (MarkedContext A)) (t' : MarkedRTree A),
          cs.length = k ∧
          tm = c'.subst (MarkedContext.substList cs t') ∧
          (∀ c ∈ cs, 1 ≤ c.markedCount) ∧
          (MarkedContext.substList cs t').markedCount ≤ p := by
  by_cases hm : A.maxRank = 0
  · refine ⟨2, by omega, fun tm hmc => ?_⟩
    cases tm with
    | node f m children =>
      have hrank : A.rank f = 0 := by
        have := A.rank_le_maxRank f
        omega
      have h_empty : IsEmpty (Fin (A.rank f)) := ⟨fun i => by have := i.isLt; omega⟩
      have hle : (MarkedRTree.node f m children).markedCount ≤ 1 := by
        simp only [MarkedRTree.markedCount, Fintype.sum_empty, add_zero]
        split_ifs <;> omega
      omega
  · have hm1 : 1 ≤ A.maxRank := Nat.one_le_iff_ne_zero.mpr hm
    refine ⟨geometricBound A.maxRank k, geometricBound_pos A.maxRank k, fun tm hmc => ?_⟩
    have hk_max : k + 1 ≤ tm.maxInteresting :=
      geometricBound_le_maxInteresting hm1 tm k hmc
    obtain ⟨c₁, u, htm, hu⟩ :=
      extract_subtree_eq_maxInteresting tm (k + 1) (by omega) hk_max
    obtain ⟨c₂, cs, t', hcs_len, hu_eq, hcs_mc⟩ :=
      extract_marked_chain k u (by omega)
    refine ⟨c₁.comp c₂, cs, t', hcs_len, ?_, hcs_mc, ?_⟩
    · rw [htm, hu_eq, MarkedContext.comp_subst]
    · have hu_le : u.markedCount ≤ geometricBound A.maxRank k :=
        markedCount_le_geometricBound u k (by omega)
      have hsub : (MarkedContext.substList cs t').markedCount ≤ u.markedCount := by
        rw [hu_eq, MarkedContext.markedCount_subst]
        omega
      omega

end MarkedRTree

/-! ### Generalized Ogden's lemma, Ogden's lemma, and pumping lemma -/

private theorem exists_pigeonhole_chain {Q : Type*} [Fintype Q] (m : ℕ)
    (f : Fin (m * Fintype.card Q + 1) → Q) :
    ∃ (g : Fin (m + 1) → Fin (m * Fintype.card Q + 1)),
      StrictMono g ∧ ∀ r : Fin (m + 1), f (g r) = f (g 0) := by
  classical
  let S : Q → Finset (Fin (m * Fintype.card Q + 1)) :=
    fun q => Finset.univ.filter (fun a => f a = q)
  have hsum : ∑ q : Q, (S q).card = m * Fintype.card Q + 1 := by
    have huniv : Finset.univ.biUnion S =
        (Finset.univ : Finset (Fin (m * Fintype.card Q + 1))) := by
      ext a
      simp [S]
    have hdisj : ∀ q₁ ∈ (Finset.univ : Finset Q), ∀ q₂ ∈ (Finset.univ : Finset Q),
        q₁ ≠ q₂ → Disjoint (S q₁) (S q₂) := by
      intro q₁ _ q₂ _ hne
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      exact hne (ha₁.symm.trans ha₂)
    rw [← Finset.card_biUnion hdisj, huniv, Finset.card_univ, Fintype.card_fin]
  have hex : ∃ q : Q, m + 1 ≤ (S q).card := by
    by_contra! hle
    have hle' : ∑ q : Q, (S q).card ≤ Fintype.card Q * m := by
      calc ∑ q : Q, (S q).card
          ≤ ∑ _q : Q, m := Finset.sum_le_sum fun q _ => Nat.lt_succ_iff.mp (hle q)
        _ = Fintype.card Q * m := by simp [Finset.sum_const, Finset.card_univ]
    nlinarith
  obtain ⟨q, hq⟩ := hex
  refine ⟨fun r => (S q).orderEmbOfFin rfl (Fin.castLE hq r), ?_, ?_⟩
  · intro a b hab
    exact ((S q).orderEmbOfFin rfl).strictMono hab
  · intro r
    have hr : (S q).orderEmbOfFin rfl (Fin.castLE hq r) ∈ S q :=
      Finset.orderEmbOfFin_mem (S q) rfl _
    have h0 : (S q).orderEmbOfFin rfl (Fin.castLE hq 0) ∈ S q :=
      Finset.orderEmbOfFin_mem (S q) rfl _
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr h0
    rw [hr, h0]

private theorem split_marked_chain {A : RankedAlphabet.{u}} (M : TreeAutomaton A)
    (cs : List (MarkedContext A)) (t' : MarkedRTree A)
    (m : ℕ) (g : Fin (m + 1) → Fin (cs.length + 1)) (hg : StrictMono g)
    (hcs : ∀ c ∈ cs, 1 ≤ c.markedCount)
    (hstate : ∀ r : Fin (m + 1),
      M.eval (MarkedContext.suffixTree cs t' (g r)).forget =
        M.eval (MarkedContext.suffixTree cs t' (g 0)).forget) :
    ∃ (cPre : MarkedContext A) (ds : List (MarkedContext A))
      (tTail : MarkedRTree A),
      ds.length = m ∧
      MarkedContext.substList cs t' =
        cPre.subst (MarkedContext.substList ds tTail) ∧
      (∀ d ∈ ds, 1 ≤ d.markedCount) ∧
      (MarkedContext.substList ds tTail).markedCount ≤
        (MarkedContext.substList cs t').markedCount ∧
      (∀ d ∈ ds, M.evalCtx d.forget (M.eval tTail.forget) =
        M.eval tTail.forget) := by
  have hsubst_eq : ∀ (k : ℕ) (g' : Fin (k + 1) → Fin (cs.length + 1)),
      StrictMono g' →
      MarkedContext.substList
        (List.ofFn (fun i : Fin k =>
          MarkedContext.segment cs (g' i.castSucc) (g' i.succ)))
        (MarkedContext.suffixTree cs t' (g' (Fin.last k))) =
        MarkedContext.suffixTree cs t' (g' 0) := by
    intro k
    induction k with
    | zero =>
      intro g' _
      simp [MarkedContext.substList]
    | succ k ih =>
      intro g' hg'
      rw [List.ofFn_succ, MarkedContext.substList]
      have ih' := ih (fun i : Fin (k + 1) => g' i.succ)
        (fun a b hab => hg' (Nat.succ_lt_succ hab))
      simp only [Fin.succ_last] at ih'
      have hfun :
          (fun i : Fin k =>
            MarkedContext.segment cs ↑(g' i.succ.castSucc) ↑(g' i.succ.succ)) =
          (fun i : Fin k =>
            MarkedContext.segment cs ↑(g' i.castSucc.succ) ↑(g' i.succ.succ)) := rfl
      rw [hfun, ih']
      exact MarkedContext.segment_subst_suffixTree cs t'
        (hg'.monotone (Fin.zero_le _))
  refine ⟨MarkedContext.segment cs 0 (g 0),
    List.ofFn (fun i : Fin m =>
      MarkedContext.segment cs (g i.castSucc) (g i.succ)),
    MarkedContext.suffixTree cs t' (g (Fin.last m)), ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [hsubst_eq m g hg]
    have h0 : MarkedContext.substList cs t' = MarkedContext.suffixTree cs t' 0 := by
      simp [MarkedContext.suffixTree]
    rw [h0]
    exact (MarkedContext.segment_subst_suffixTree cs t' (Nat.zero_le _)).symm
  · intro d hd
    rw [List.mem_ofFn] at hd
    rcases hd with ⟨i, rfl⟩
    exact MarkedContext.one_le_markedCount_segment cs hcs
      (hg Fin.castSucc_lt_succ)
      (Nat.lt_succ_iff.mp (g i.succ).isLt)
  · rw [hsubst_eq m g hg]
    exact MarkedContext.markedCount_suffixTree_le cs t' (g 0)
  · intro d hd
    rw [List.mem_ofFn] at hd
    rcases hd with ⟨i, rfl⟩
    rw [hstate (Fin.last m), ← hstate i.succ, ← TreeAutomaton.eval_subst,
      ← MarkedContext.forget_subst,
      MarkedContext.segment_subst_suffixTree cs t'
        (Nat.le_of_lt (hg Fin.castSucc_lt_succ)),
      hstate i.castSucc, hstate i.succ]

namespace IsRegular

variable {A : RankedAlphabet.{u}}

/-- **Generalized Ogden's lemma for regular tree languages** ([Kuhlmann2008]; cf.
[BaderMoura1982]): For every regular tree language `L` and every `m ≥ 1`, there exists `p ≥ 1`
such that every marked tree `tm` whose underlying tree lies in `L` and that has at least `p` marked
nodes decomposes as `tm = c' · c₁ ⋯ c_m · t'` where each `c_i` contains at least one marked node,
`c₁ ⋯ c_m · t'` contains at most `p` marked nodes, and `c' · c₁^n ⋯ c_m^n · t' ∈ L` for every
`n : ℕ`. -/
theorem ogden_strong {L : Set (RTree A)} (hL : IsRegular L) (m : ℕ) (hm : 1 ≤ m) :
    ∃ p : ℕ, 1 ≤ p ∧
      ∀ (tm : MarkedRTree A), tm.forget ∈ L → p ≤ tm.markedCount →
        ∃ (c' : MarkedContext A) (cs : List (MarkedContext A)) (t' : MarkedRTree A),
          cs.length = m ∧
          tm = c'.subst (MarkedContext.substList cs t') ∧
          (∀ c ∈ cs, 1 ≤ c.markedCount) ∧
          (MarkedContext.substList cs t').markedCount ≤ p ∧
          (∀ n : ℕ,
            c'.forget.subst
              (Context.iterList (cs.map MarkedContext.forget) n t'.forget) ∈ L) := by
  rcases hL with ⟨M, rfl⟩
  by_cases hcard : Fintype.card M.State = 0
  · refine ⟨1, le_refl 1, fun tm _ _ => ?_⟩
    have hempty : IsEmpty M.State := Fintype.card_eq_zero_iff.mp hcard
    exact (hempty.false (M.eval tm.forget)).elim
  · have hpos : 1 ≤ Fintype.card M.State := Nat.pos_of_ne_zero hcard
    have hk : 1 ≤ m * Fintype.card M.State := Nat.mul_pos hm hpos
    obtain ⟨p, hp, htech⟩ :=
      MarkedRTree.exists_marked_chain_decomposition A (m * Fintype.card M.State) hk
    refine ⟨p, hp, fun tm htm hmarked => ?_⟩
    obtain ⟨c₀, cs₀, t₀, hlen, htm_eq, hcs₀_marked, hsub_le⟩ := htech tm hmarked
    obtain ⟨g, hg_mono, hg_eq⟩ := exists_pigeonhole_chain m
      (fun i : Fin (m * Fintype.card M.State + 1) =>
        M.eval (MarkedContext.suffixTree cs₀ t₀ i).forget)
    obtain ⟨cPre, ds, tTail, hds_len, hsub_eq, hds_marked, hds_le, hfix⟩ :=
      split_marked_chain M cs₀ t₀ m (fun r => (g r).cast (by rw [hlen]))
        (fun _ _ hab => hg_mono hab) hcs₀_marked (fun r => hg_eq r)
    refine ⟨c₀.comp cPre, ds, tTail, hds_len, ?_, hds_marked, le_trans hds_le hsub_le, ?_⟩
    · rw [htm_eq, hsub_eq, MarkedContext.comp_subst]
    · have hiter (n : ℕ) :
          M.eval (Context.iterList (ds.map MarkedContext.forget) n tTail.forget) =
            M.eval tTail.forget :=
        TreeAutomaton.eval_iterList_eq M _ _ (fun c hc => by
          rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
          exact hfix d hd) n
      have hsub_eval :
          M.eval (MarkedContext.substList ds tTail).forget = M.eval tTail.forget := by
        rw [MarkedContext.forget_substList, ← Context.iterList_one]
        exact hiter 1
      have htm_eval :
          M.eval tm.forget =
            M.evalCtx (c₀.comp cPre).forget (M.eval tTail.forget) := by
        rw [htm_eq, hsub_eq, ← MarkedContext.comp_subst, MarkedContext.forget_subst,
          TreeAutomaton.eval_subst, hsub_eval]
      intro n
      change M.eval ((c₀.comp cPre).forget.subst
        (Context.iterList (ds.map MarkedContext.forget) n tTail.forget)) ∈ M.accept
      rw [TreeAutomaton.eval_subst, hiter n, ← htm_eval]
      exact htm

/-- **Ogden's lemma for regular tree languages** ([Kuhlmann2008]; cf. [Ogden1968]):
For every regular tree language `L`, there exists `p ≥ 1` such that every marked tree `tm` with
`tm.forget ∈ L` and at least `p` marked nodes decomposes as `tm = c' · c · t'` where `c` contains
at least one marked node, `c · t'` contains at most `p` marked nodes, and `c' · c^n · t' ∈ L` for
all `n : ℕ`. -/
theorem ogden {L : Set (RTree A)} (hL : IsRegular L) :
    ∃ p : ℕ, 1 ≤ p ∧
      ∀ (tm : MarkedRTree A), tm.forget ∈ L → p ≤ tm.markedCount →
        ∃ (c' c : MarkedContext A) (t' : MarkedRTree A),
          tm = c'.subst (c.subst t') ∧
          1 ≤ c.markedCount ∧
          (c.subst t').markedCount ≤ p ∧
          (∀ n : ℕ, c'.forget.subst (c.forget.iter n t'.forget) ∈ L) := by
  obtain ⟨p, hp, h⟩ := hL.ogden_strong 1 le_rfl
  refine ⟨p, hp, fun tm htm hcnt => ?_⟩
  obtain ⟨c', cs, t', hlen, htm_eq, hcs_cnt, hsub_cnt, hL_iter⟩ := h tm htm hcnt
  rcases cs with _ | ⟨c, _ | _⟩
  · simp at hlen
  · refine ⟨c', c, t', htm_eq, hcs_cnt c List.mem_cons_self, hsub_cnt, ?_⟩
    intro n
    simpa [Context.iterList] using hL_iter n
  · simp at hlen

/-- **Symbol-predicate Ogden's lemma**: For every regular tree language `L` and every
symbol predicate `q : A.Symbol → Bool`, there exists `p ≥ 1` such that every `t ∈ L`
with at least `p` nodes satisfying `q` decomposes as `t = c' · c · t'` where `c` contains
at least one `q`-node, `c · t'` contains at most `p` `q`-nodes, and `c' · c^n · t' ∈ L`
for all `n : ℕ`. -/
theorem ogden_countSym {L : Set (RTree A)} (hL : IsRegular L) (q : A.Symbol → Bool) :
    ∃ p : ℕ, 1 ≤ p ∧
      ∀ t ∈ L, p ≤ t.countSym q →
        ∃ (c' c : Context A) (t' : RTree A),
          t = c'.subst (c.subst t') ∧
          1 ≤ c.countSym q ∧
          (c.subst t').countSym q ≤ p ∧
          (∀ n : ℕ, c'.subst (c.iter n t') ∈ L) := by
  obtain ⟨p, hp, hOgden⟩ := hL.ogden
  refine ⟨p, hp, fun t ht hcnt => ?_⟩
  have hmem : (t.markBy q).forget ∈ L := by
    rw [RTree.forget_markBy]
    exact ht
  have hmc : p ≤ (t.markBy q).markedCount := by
    rw [RTree.markedCount_markBy]
    exact hcnt
  obtain ⟨c', c, t', htm, hc_pos, hct_le, hpump⟩ := hOgden (t.markBy q) hmem hmc
  have hall : (t.markBy q).AllMarkedBy q := RTree.allMarkedBy_markBy q t
  rw [htm] at hall
  obtain ⟨_, hct_all⟩ := MarkedContext.allMarkedBy_subst_inv hall
  obtain ⟨hc_all, _⟩ := MarkedContext.allMarkedBy_subst_inv hct_all
  refine ⟨c'.forget, c.forget, t'.forget, ?_, ?_, ?_, hpump⟩
  · have h := congrArg MarkedRTree.forget htm
    rw [RTree.forget_markBy, MarkedContext.forget_subst, MarkedContext.forget_subst] at h
    exact h
  · rwa [← MarkedContext.markedCount_eq_countSym_of_allMarkedBy hc_all]
  · rw [← MarkedContext.forget_subst,
      ← MarkedRTree.markedCount_eq_countSym_of_allMarkedBy hct_all]
    exact hct_le

/-- **Standard pumping lemma for regular tree languages** ([ComonEtAl2008], [Kuhlmann2008]):
obtained from `IsRegular.ogden_countSym` by taking the constantly true symbol predicate. -/
theorem pumping {L : Set (RTree A)} (hL : IsRegular L) :
    ∃ p : ℕ, 1 ≤ p ∧
      ∀ t ∈ L, p ≤ t.size →
        ∃ (c' c : Context A) (t' : RTree A),
          t = c'.subst (c.subst t') ∧
          1 ≤ c.size ∧
          (c.subst t').size ≤ p ∧
          (∀ n : ℕ, c'.subst (c.iter n t') ∈ L) := by
  obtain ⟨p, hp, h⟩ := hL.ogden_countSym (fun _ => true)
  refine ⟨p, hp, fun t ht hsz => ?_⟩
  obtain ⟨c', c, t', hteq, hcsz, hctsz, hpump⟩ := h t ht (by rwa [RTree.countSym_true])
  exact ⟨c', c, t', hteq, by rwa [Context.countSym_true] at hcsz,
    by rwa [RTree.countSym_true] at hctsz, hpump⟩

end IsRegular

/-! ### General non-regularity criterion -/

/-- **Balanced-subtree non-regularity criterion**: Let `f` be a binary symbol (`A.rank f = 2`)
and `q : A.Symbol → Bool` a symbol predicate. If every `f`-rooted tree in `L` has equal
`q`-counts in its left and right subtrees, while `L` contains `f`-rooted trees with
arbitrarily large `q`-count in both subtrees, then `L` is not regular. -/
theorem not_isRegular_of_balanced_countSym {A : RankedAlphabet.{u}}
    (f : A.Symbol) (hf : A.rank f = 2) (q : A.Symbol → Bool) {L : Set (RTree A)}
    (hbal : ∀ ch : Fin (A.rank f) → RTree A,
      RTree.node f ch ∈ L →
      (ch ⟨0, by omega⟩).countSym q = (ch ⟨1, by omega⟩).countSym q)
    (hunb : ∀ p : ℕ, 1 ≤ p →
      ∃ ch : Fin (A.rank f) → RTree A,
        RTree.node f ch ∈ L ∧
        p ≤ (ch ⟨0, by omega⟩).countSym q ∧
        p ≤ (ch ⟨1, by omega⟩).countSym q) :
    ¬ IsRegular L := by
  intro hL
  obtain ⟨p, hp, hOgden⟩ := hL.ogden_countSym q
  obtain ⟨ch, hmem, hl, hr⟩ := hunb p hp
  have hsum2 :
      ∑ i : Fin (A.rank f), (ch i).countSym q =
        (ch ⟨0, by omega⟩).countSym q + (ch ⟨1, by omega⟩).countSym q := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i : Fin (A.rank f) => (ch i).countSym q) (Finset.mem_univ (⟨0, by omega⟩ : Fin _))
    have herase :
        (Finset.univ : Finset (Fin (A.rank f))).erase ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton,
        ne_eq, Fin.ext_iff]
      omega
    rw [← hsplit, herase, Finset.sum_singleton]
  have htotal : 2 * p ≤ (RTree.node f ch).countSym q := by
    simp only [RTree.countSym, hsum2]
    omega
  obtain ⟨c', c, t', hteq, hc_pos, hct_le, hpump⟩ :=
    hOgden (RTree.node f ch) hmem (by omega)
  cases c' with
  | hole =>
    simp only [Context.subst] at hteq
    rw [← hteq] at hct_le
    omega
  | node s idx hc' oc' =>
    have hs : s = f := by
      have hroot := congrArg (fun x : RTree A => match x with | .node sym _ => sym) hteq
      simpa [Context.subst] using hroot.symm
    subst hs
    rcases idx with ⟨k, hk⟩
    have hne : (⟨1 - k, by omega⟩ : Fin (A.rank s)) ≠ ⟨k, hk⟩ := by
      simp only [ne_eq, Fin.ext_iff]
      omega
    have heq_other : ∀ n : ℕ,
        (if h : (⟨k, hk⟩ : Fin (A.rank s)) = ⟨k, hk⟩ then hc'.subst (c.iter n t')
          else oc' ⟨k, hk⟩ h).countSym q =
        (if h : (⟨1 - k, by omega⟩ : Fin (A.rank s)) = ⟨k, hk⟩ then hc'.subst (c.iter n t')
          else oc' ⟨1 - k, by omega⟩ h).countSym q := by
      intro n
      have hbn := hbal _ (hpump n)
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · exact hbn
      · exact hbn.symm
    have h1 := heq_other 1
    have h2 := heq_other 2
    simp only [↓reduceDIte, hne, Context.countSym_subst, Context.countSym_iter] at h1 h2
    omega

end Cslib.Automata.Tree
