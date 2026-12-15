/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Bottom-Up Finite Tree Automata and Regular Tree Languages

This module develops the basic theory of bottom-up finite tree automata and regular (recognizable)
tree languages over finite ranked alphabets [ThatcherWright1968, ComonEtAl2008]:

* **Ranked trees and single-hole contexts** (`RankedAlphabet`, `RTree`, `Context`): node counts and
  symbol-predicate counts, context substitution (`Context.subst`), composition (`Context.comp`), and
  iteration (`Context.iter`), with additivity and linearity laws (also laying the context foundation
  for pumping and Ogden's lemma for regular tree languages).
* **Deterministic and nondeterministic bottom-up tree automata** (`TreeAutomaton`, `NFTA`,
  `NFTA.toDFTA`, `NFTA.language_toDFTA`, `isRegular_iff_exists_nfta`): compositional bottom-up
  evaluation on trees and contexts, computable powerset determinization from `NFTA` to
  `TreeAutomaton`, and equivalence of deterministic and nondeterministic recognizability
  [ThatcherWright1968, ComonEtAl2008].
* **Boolean closure** (`IsRegular.empty`, `IsRegular.univ`, `IsRegular.compl`, `IsRegular.inter`,
  `IsRegular.union`, `IsRegular.sdiff`): closure of regular tree languages under all Boolean
  operations via complement and product automata [ComonEtAl2008].
* **Myhill–Nerode theorem for regular tree languages** (`nerodeSetoid`, `node_nerode`,
  `subst_nerode`, `isRegular_iff_finite_nerodeQuotient`): a tree language `L` is regular if and only
  if its syntactic context congruence `t₁ ≈ t₂ ↔ ∀ c, c.subst t₁ ∈ L ↔ c.subst t₂ ∈ L` has finite
  index [ComonEtAl2008].

## Main definitions

* `Cslib.Automata.Tree.RankedAlphabet`, `Cslib.Automata.Tree.RTree`, `Cslib.Automata.Tree.Context`:
  finite ranked alphabets, ranked trees, and single-hole tree contexts.
* `Cslib.Automata.Tree.TreeAutomaton`, `Cslib.Automata.Tree.IsRegular`: bottom-up complete
  deterministic finite tree automata and regular tree languages.
* `Cslib.Automata.Tree.NFTA`, `Cslib.Automata.Tree.NFTA.Reaches`, `Cslib.Automata.Tree.NFTA.toDFTA`:
  bottom-up nondeterministic finite tree automata, inductive run relation, and computable powerset
  determinization.
* `Cslib.Automata.Tree.nerodeSetoid`: the Myhill–Nerode syntactic context equivalence of a tree
  language.

## Main results

* `Cslib.Automata.Tree.Context.size_subst`, `Cslib.Automata.Tree.Context.countSym_subst`,
  `Cslib.Automata.Tree.Context.countSym_iter`: additivity and linearity of node and symbol counts.
* `Cslib.Automata.Tree.TreeAutomaton.eval_subst`, `Cslib.Automata.Tree.TreeAutomaton.evalCtx_comp`,
  `Cslib.Automata.Tree.TreeAutomaton.eval_iter_eq`: compositional semantics of bottom-up evaluation.
* `Cslib.Automata.Tree.NFTA.language_toDFTA`, `Cslib.Automata.Tree.isRegular_iff_exists_nfta`:
  powerset determinization and equivalence of `NFTA` and `TreeAutomaton` recognizability.
* `Cslib.Automata.Tree.IsRegular.compl`, `Cslib.Automata.Tree.IsRegular.inter`,
  `Cslib.Automata.Tree.IsRegular.union`, `Cslib.Automata.Tree.IsRegular.sdiff`: Boolean closure of
  regular tree languages.
* `Cslib.Automata.Tree.isRegular_iff_finite_nerodeQuotient`: Myhill–Nerode theorem characterizing
  regular tree languages by finiteness of the syntactic congruence quotient.

## References

* [H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, M. Tommasi,
  *Tree Automata Techniques and Applications*][ComonEtAl2008]
* [J. W. Thatcher, J. B. Wright, *Generalized finite automata theory with an application to a
  decision problem of second-order logic*][ThatcherWright1968]
-/

public section

universe u

namespace Cslib.Automata.Tree

/-! ### Finite Ranked Alphabets and Ranked Trees -/

/-- A finite ranked alphabet: a finite type of symbols equipped with an arity (`rank`) function
[ComonEtAl2008]. -/
structure RankedAlphabet : Type (u + 1) where
  /-- The underlying finite type of function symbols. -/
  Symbol : Type u
  [fintypeSymbol : Fintype Symbol]
  [decEqSymbol : DecidableEq Symbol]
  /-- The rank (number of ordered children) of each symbol; constants have rank `0`. -/
  rank : Symbol → ℕ

attribute [instance] RankedAlphabet.fintypeSymbol RankedAlphabet.decEqSymbol

/-- The maximal rank of any symbol in a ranked alphabet `A`, or `0` if `A` has no symbols. -/
@[expose] def RankedAlphabet.maxRank (A : RankedAlphabet.{u}) : ℕ :=
  Finset.univ.sup A.rank

/-- Every symbol's rank is at most the alphabet's maximal rank. -/
theorem RankedAlphabet.rank_le_maxRank (A : RankedAlphabet.{u}) (f : A.Symbol) :
    A.rank f ≤ A.maxRank :=
  Finset.le_sup (Finset.mem_univ f)

/-- A finite ordered ranked tree (ground term) over a ranked alphabet `A` [ComonEtAl2008]. -/
inductive RTree (A : RankedAlphabet.{u}) : Type u
  /-- A node labeled by `f` with `A.rank f` ordered child subtrees (a leaf when `A.rank f = 0`). -/
  | node (f : A.Symbol) (children : Fin (A.rank f) → RTree A) : RTree A

namespace RTree

variable {A : RankedAlphabet.{u}}

/-- The size of a ranked tree, defined as its total number of nodes. -/
@[expose] def size : RTree A → ℕ
  | .node _ children => 1 + ∑ i, (children i).size

@[simp] theorem size_node (f : A.Symbol) (children : Fin (A.rank f) → RTree A) :
    (node f children).size = 1 + ∑ i, (children i).size := rfl

/-- Every ranked tree has at least one node. -/
theorem size_pos (t : RTree A) : 1 ≤ t.size := by
  cases t
  simp

/-- The number of nodes in a tree whose symbol satisfies a Boolean predicate `p`. -/
@[expose] def countSym (p : A.Symbol → Bool) : RTree A → ℕ
  | .node f children => (if p f then 1 else 0) + ∑ i, (children i).countSym p

@[simp] theorem countSym_node (p : A.Symbol → Bool) (f : A.Symbol)
    (children : Fin (A.rank f) → RTree A) :
    (node f children).countSym p = (if p f then 1 else 0) + ∑ i, (children i).countSym p := rfl

/-- Counting with the constantly true predicate yields the tree size. -/
@[simp] theorem countSym_true (t : RTree A) : t.countSym (fun _ => true) = t.size := by
  fun_induction RTree.size t; simp_all

/-- The number of nodes satisfying `p` is at most the total tree size. -/
theorem countSym_le_size (p : A.Symbol → Bool) (t : RTree A) :
    t.countSym p ≤ t.size := by
  fun_induction t.countSym p with
  | case1 f children ih =>
    have hroot : (if p f then 1 else 0) ≤ 1 := by cases p f <;> simp
    have hsum : ∑ i, (children i).countSym p ≤ ∑ i, (children i).size :=
      Finset.sum_le_sum fun i _ => ih i
    simp only [size_node]
    omega

end RTree

/-! ### Single-Hole Tree Contexts -/

/-- A linear single-hole tree context over `A`: a ranked tree with a unique distinguished hole
position [ComonEtAl2008]. -/
inductive Context (A : RankedAlphabet.{u}) : Type u
  /-- The trivial context consisting solely of the hole. -/
  | hole : Context A
  /-- A node labeled by `f` whose hole lies in child `holeIdx`, with ground trees at all other
  child indices. -/
  | node (f : A.Symbol) (holeIdx : Fin (A.rank f)) (holeChild : Context A)
      (otherChildren : (i : Fin (A.rank f)) → i ≠ holeIdx → RTree A) : Context A

namespace Context

variable {A : RankedAlphabet.{u}}

/-- The number of non-hole nodes in a context. -/
@[expose] def size : Context A → ℕ
  | .hole => 0
  | .node f idx hc oc =>
      1 + hc.size + ∑ i : Fin (A.rank f), if h : i = idx then 0 else (oc i h).size

/-- The number of non-hole nodes in a context whose symbol satisfies `p`. -/
@[expose] def countSym (p : A.Symbol → Bool) : Context A → ℕ
  | .hole => 0
  | .node f idx hc oc =>
      (if p f then 1 else 0) + hc.countSym p +
        ∑ i : Fin (A.rank f), if h : i = idx then 0 else (oc i h).countSym p

/-- Substitution `c.subst t` (`c[t]`) placing the tree `t` into the unique hole of `c`. -/
@[expose] def subst : Context A → RTree A → RTree A
  | .hole, t => t
  | .node f idx hc oc, t => .node f fun i => if h : i = idx then hc.subst t else oc i h

/-- Composition `c₁.comp c₂` (`c₁[c₂]`) placing `c₂` into the unique hole of `c₁`. -/
@[expose] def comp : Context A → Context A → Context A
  | .hole, c₂ => c₂
  | .node f idx hc oc, c₂ => .node f idx (hc.comp c₂) oc

/-- Iterated substitution `c.iter n t` (`cⁿ[t]`) applying context `c` `n` times to `t`. -/
@[expose] def iter (c : Context A) : ℕ → RTree A → RTree A
  | 0, t => t
  | n + 1, t => c.subst (c.iter n t)

@[simp] theorem size_hole : (hole : Context A).size = 0 := rfl

@[simp] theorem countSym_hole (p : A.Symbol → Bool) : (hole : Context A).countSym p = 0 := rfl

@[simp] theorem subst_hole (t : RTree A) : (hole : Context A).subst t = t := rfl

@[simp] theorem subst_node (f : A.Symbol) (idx : Fin (A.rank f)) (hc : Context A)
    (oc : (i : Fin (A.rank f)) → i ≠ idx → RTree A) (t : RTree A) :
    (node f idx hc oc).subst t = .node f fun i => if h : i = idx then hc.subst t else oc i h := rfl

@[simp] theorem hole_comp (c : Context A) : hole.comp c = c := rfl

@[simp] theorem comp_hole (c : Context A) : c.comp .hole = c := by
  induction c with
  | hole => rfl
  | node _ _ _ _ ih => simp [comp, ih]

/-- Context composition is associative. -/
theorem comp_assoc (c₁ c₂ c₃ : Context A) :
    (c₁.comp c₂).comp c₃ = c₁.comp (c₂.comp c₃) := by
  fun_induction c₁.comp c₂ <;> simp_all [comp]

/-- Substituting into a composed context equals nested substitution: `(c₁[c₂])[t] = c₁[c₂[t]]`. -/
theorem comp_subst (c₁ c₂ : Context A) (t : RTree A) :
    (c₁.comp c₂).subst t = c₁.subst (c₂.subst t) := by
  fun_induction c₁.comp c₂ <;> simp_all [subst_node]

/-- Counting with the constantly true predicate yields the context size. -/
@[simp] theorem countSym_true (c : Context A) : c.countSym (fun _ => true) = c.size := by
  fun_induction c.countSym (fun _ => true) with
  | case1 => rfl
  | case2 _ _ _ oc ih =>
    simp only [size, ↓reduceIte, ih]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · exact (oc i h).countSym_true

/-- The number of non-hole nodes satisfying `p` in a context is at most its size. -/
theorem countSym_le_size (p : A.Symbol → Bool) (c : Context A) :
    c.countSym p ≤ c.size := by
  fun_induction c.countSym p with
  | case1 => exact le_rfl
  | case2 f idx hc oc ih =>
    simp only [size]
    have hroot : (if p f then 1 else 0) ≤ 1 := by cases p f <;> simp
    have hsum :
        (∑ i : Fin (A.rank f), if h : i = idx then 0 else (oc i h).countSym p) ≤
        ∑ i : Fin (A.rank f), if h : i = idx then 0 else (oc i h).size := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h
      · exact le_rfl
      · exact (oc i h).countSym_le_size p
    omega

/-- Symbol-predicate counts are additive under context substitution. -/
theorem countSym_subst (p : A.Symbol → Bool) (c : Context A) (t : RTree A) :
    (c.subst t).countSym p = c.countSym p + t.countSym p := by
  fun_induction c.subst t with
  | case1 => simp
  | case2 f idx hc oc t ih =>
    simp only [RTree.countSym_node, countSym]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
      ← Finset.add_sum_erase (f := fun i => if h : i = idx then 0 else (oc i h).countSym p)
        Finset.univ (Finset.mem_univ idx)]
    simp only [↓reduceDIte, ih]
    have hsum :
        ∑ x ∈ Finset.univ.erase idx, (if h : x = idx then hc.subst t else oc x h).countSym p =
        ∑ x ∈ Finset.univ.erase idx, if h : x = idx then 0 else (oc x h).countSym p :=
      Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
    rw [hsum]
    omega

/-- Symbol-predicate counts are additive under context composition. -/
theorem countSym_comp (p : A.Symbol → Bool) (c₁ c₂ : Context A) :
    (c₁.comp c₂).countSym p = c₁.countSym p + c₂.countSym p := by
  fun_induction c₁.comp c₂ <;> simp_all [countSym]
  omega

/-- Symbol-predicate counts scale linearly under iterated context substitution. -/
theorem countSym_iter (p : A.Symbol → Bool) (c : Context A) (n : ℕ) (t : RTree A) :
    (c.iter n t).countSym p = n * c.countSym p + t.countSym p := by
  fun_induction c.iter n t <;> simp_all [countSym_subst]
  ring

/-- Tree sizes are additive under context substitution. -/
theorem size_subst (c : Context A) (t : RTree A) :
    (c.subst t).size = c.size + t.size := by
  simpa only [← RTree.countSym_true, ← countSym_true] using countSym_subst (fun _ => true) c t

/-- Context sizes are additive under context composition. -/
theorem size_comp (c₁ c₂ : Context A) :
    (c₁.comp c₂).size = c₁.size + c₂.size := by
  simpa only [← countSym_true] using countSym_comp (fun _ => true) c₁ c₂

/-- Tree sizes scale linearly under iterated context substitution. -/
theorem size_iter (c : Context A) (n : ℕ) (t : RTree A) :
    (c.iter n t).size = n * c.size + t.size := by
  simpa only [← RTree.countSym_true, ← countSym_true] using countSym_iter (fun _ => true) c n t

@[simp] theorem iter_zero (c : Context A) (t : RTree A) : c.iter 0 t = t := rfl

@[simp] theorem iter_succ (c : Context A) (n : ℕ) (t : RTree A) :
    c.iter (n + 1) t = c.subst (c.iter n t) := rfl

/-- Iterated substitution splits across addition of exponents. -/
theorem iter_add (c : Context A) (m n : ℕ) (t : RTree A) :
    c.iter (m + n) t = c.iter m (c.iter n t) := by
  induction m with
  | zero => simp
  | succ _ ih => simp [Nat.succ_add, ih]

end Context

/-! ### Bottom-Up Deterministic Finite Tree Automata -/

/-- A complete bottom-up deterministic finite tree automaton (DFTA) over a ranked alphabet `A`
[ThatcherWright1968, ComonEtAl2008]. -/
structure TreeAutomaton (A : RankedAlphabet.{u}) : Type (max u 1) where
  /-- The finite type of automaton states. -/
  State : Type
  [fintypeState : Fintype State]
  [decEqState : DecidableEq State]
  /-- Bottom-up transition function assigning a state to each symbol and tuple of child states. -/
  delta : (f : A.Symbol) → (Fin (A.rank f) → State) → State
  /-- The set of accepting (final) states. -/
  accept : Finset State

attribute [instance] TreeAutomaton.fintypeState TreeAutomaton.decEqState

namespace TreeAutomaton

variable {A : RankedAlphabet.{u}}

/-- Bottom-up evaluation of a ranked tree by a deterministic tree automaton `M`. -/
@[expose] def eval (M : TreeAutomaton A) : RTree A → M.State
  | .node f children => M.delta f fun i => M.eval (children i)

@[simp] theorem eval_node (M : TreeAutomaton A) (f : A.Symbol)
    (children : Fin (A.rank f) → RTree A) :
    M.eval (.node f children) = M.delta f fun i => M.eval (children i) := rfl

/-- Bottom-up state transformer induced by a context `c`, mapping a hole state `q` to the root
state. -/
@[expose] def evalCtx (M : TreeAutomaton A) : Context A → M.State → M.State
  | .hole, q => q
  | .node f idx hc oc, q =>
      M.delta f fun i => if h : i = idx then M.evalCtx hc q else M.eval (oc i h)

@[simp] theorem evalCtx_hole (M : TreeAutomaton A) (q : M.State) : M.evalCtx .hole q = q := rfl

/-- The tree language recognized by `M`. -/
@[expose] def language (M : TreeAutomaton A) : Set (RTree A) :=
  {t | M.eval t ∈ M.accept}

@[simp] theorem mem_language_iff (M : TreeAutomaton A) (t : RTree A) :
    t ∈ M.language ↔ M.eval t ∈ M.accept := Iff.rfl

/-- Evaluating a substituted tree factors through context evaluation: `M.eval (c[t]) = M.evalCtx c
(M.eval t)`. -/
theorem eval_subst (M : TreeAutomaton A) (c : Context A) (t : RTree A) :
    M.eval (c.subst t) = M.evalCtx c (M.eval t) := by
  fun_induction c.subst t with
  | case1 => rfl
  | case2 _ _ _ _ _ ih => simp only [eval_node, evalCtx, apply_dite M.eval, ih]

/-- Evaluating a composed context equals composing state transformers. -/
theorem evalCtx_comp (M : TreeAutomaton A) (c₁ c₂ : Context A) (q : M.State) :
    M.evalCtx (c₁.comp c₂) q = M.evalCtx c₁ (M.evalCtx c₂ q) := by
  fun_induction c₁.comp c₂ <;> simp_all [evalCtx]

/-- Iterating a context that fixes `M.eval t` preserves the evaluated state of `t`. -/
theorem eval_iter_eq (M : TreeAutomaton A) (c : Context A) (t : RTree A)
    (hfix : M.evalCtx c (M.eval t) = M.eval t) (n : ℕ) :
    M.eval (c.iter n t) = M.eval t := by
  fun_induction c.iter n t <;> simp_all [eval_subst]

/-- Trees evaluating to the same state are indistinguishable in every context. -/
theorem eval_eq_imp_mem_language_subst_iff (M : TreeAutomaton A) {t₁ t₂ : RTree A}
    (h : M.eval t₁ = M.eval t₂) (c : Context A) :
    c.subst t₁ ∈ M.language ↔ c.subst t₂ ∈ M.language := by
  simp only [mem_language_iff, eval_subst, h]

/-- The complement of a complete deterministic bottom-up tree automaton. -/
@[expose] def compl (M : TreeAutomaton A) : TreeAutomaton A where
  State := M.State
  delta := M.delta
  accept := M.acceptᶜ

@[simp] theorem eval_compl (M : TreeAutomaton A) (t : RTree A) :
    M.compl.eval t = M.eval t := by
  fun_induction M.eval t; simp_all [eval, compl]

/-- The complement automaton recognizes `M.languageᶜ`. -/
@[simp] theorem language_compl (M : TreeAutomaton A) : M.compl.language = M.languageᶜ := by
  ext t
  simp only [Set.mem_compl_iff, mem_language_iff, eval_compl]
  exact Finset.mem_compl

/-- Product of two deterministic tree automata with a prescribed accepting state set. -/
@[expose] def prod (M₁ M₂ : TreeAutomaton A) (acc : Finset (M₁.State × M₂.State)) :
    TreeAutomaton A where
  State := M₁.State × M₂.State
  delta f q := (M₁.delta f (fun i => (q i).fst), M₂.delta f (fun i => (q i).snd))
  accept := acc

@[simp] theorem eval_prod (M₁ M₂ : TreeAutomaton A) (acc : Finset (M₁.State × M₂.State))
    (t : RTree A) :
    (M₁.prod M₂ acc).eval t = (M₁.eval t, M₂.eval t) := by
  fun_induction M₁.eval t; simp_all [eval, prod]

/-- Product automaton recognizing the intersection `M₁.language ∩ M₂.language`. -/
@[expose] def inter (M₁ M₂ : TreeAutomaton A) : TreeAutomaton A :=
  M₁.prod M₂ (M₁.accept ×ˢ M₂.accept)

/-- The intersection automaton recognizes `M₁.language ∩ M₂.language`. -/
@[simp] theorem language_inter (M₁ M₂ : TreeAutomaton A) :
    (M₁.inter M₂).language = M₁.language ∩ M₂.language := by
  ext t
  simp only [inter, Set.mem_inter_iff, mem_language_iff, eval_prod]
  exact Finset.mem_product

/-- Product automaton recognizing the union `M₁.language ∪ M₂.language`. -/
@[expose] def union (M₁ M₂ : TreeAutomaton A) : TreeAutomaton A :=
  M₁.prod M₂ (Finset.univ.filter fun p => p.fst ∈ M₁.accept ∨ p.snd ∈ M₂.accept)

/-- The union automaton recognizes `M₁.language ∪ M₂.language`. -/
@[simp] theorem language_union (M₁ M₂ : TreeAutomaton A) :
    (M₁.union M₂).language = M₁.language ∪ M₂.language := by
  ext t
  simp only [union, Set.mem_union, mem_language_iff, eval_prod]
  change (M₁.eval t, M₂.eval t) ∈
      Finset.univ.filter (fun p : M₁.State × M₂.State => p.fst ∈ M₁.accept ∨ p.snd ∈ M₂.accept) ↔ _
  simp

end TreeAutomaton

/-! ### Regular Tree Languages and Boolean Closure -/

/-- A tree language `L` over `A` is *regular* (recognizable) if it is recognized by some bottom-up
deterministic finite tree automaton [ThatcherWright1968, ComonEtAl2008] (equivalently, by some
bottom-up nondeterministic finite tree automaton — see `isRegular_iff_exists_nfta`). -/
@[expose] def IsRegular {A : RankedAlphabet.{u}} (L : Set (RTree A)) : Prop :=
  ∃ M : TreeAutomaton A, M.language = L

namespace IsRegular

variable {A : RankedAlphabet.{u}}

/-- The empty tree language is regular. -/
theorem empty : IsRegular (∅ : Set (RTree A)) := by
  refine ⟨{ State := Unit, delta := fun _ _ => (), accept := ∅ }, ?_⟩
  ext
  simp

/-- The universal tree language is regular. -/
theorem univ : IsRegular (Set.univ : Set (RTree A)) := by
  refine ⟨{ State := Unit, delta := fun _ _ => (), accept := Finset.univ }, ?_⟩
  ext
  simp

/-- Regular tree languages are closed under complement [ComonEtAl2008]. -/
theorem compl {L : Set (RTree A)} (hL : IsRegular L) : IsRegular Lᶜ := by
  rcases hL with ⟨M, rfl⟩
  exact ⟨M.compl, M.language_compl⟩

/-- Regular tree languages are closed under intersection [ComonEtAl2008]. -/
theorem inter {L₁ L₂ : Set (RTree A)} (h₁ : IsRegular L₁) (h₂ : IsRegular L₂) :
    IsRegular (L₁ ∩ L₂) := by
  rcases h₁ with ⟨M₁, rfl⟩
  rcases h₂ with ⟨M₂, rfl⟩
  exact ⟨M₁.inter M₂, M₁.language_inter M₂⟩

/-- Regular tree languages are closed under union [ComonEtAl2008]. -/
theorem union {L₁ L₂ : Set (RTree A)} (h₁ : IsRegular L₁) (h₂ : IsRegular L₂) :
    IsRegular (L₁ ∪ L₂) := by
  rcases h₁ with ⟨M₁, rfl⟩
  rcases h₂ with ⟨M₂, rfl⟩
  exact ⟨M₁.union M₂, M₁.language_union M₂⟩

/-- Regular tree languages are closed under set difference [ComonEtAl2008]. -/
theorem sdiff {L₁ L₂ : Set (RTree A)} (h₁ : IsRegular L₁) (h₂ : IsRegular L₂) :
    IsRegular (L₁ \ L₂) :=
  h₁.inter h₂.compl

end IsRegular

/-! ### Nondeterministic Bottom-Up Tree Automata and Powerset Determinization -/

/-- A bottom-up nondeterministic finite tree automaton (NFTA) over a ranked alphabet `A`
[ThatcherWright1968, ComonEtAl2008]. -/
structure NFTA (A : RankedAlphabet.{u}) : Type (max u 1) where
  /-- The finite type of automaton states. -/
  State : Type
  [fintypeState : Fintype State]
  [decEqState : DecidableEq State]
  /-- Nondeterministic bottom-up transition relation returning the set of target states for a symbol
  `f` and tuple of child states. -/
  delta : (f : A.Symbol) → (Fin (A.rank f) → State) → Finset State
  /-- The set of accepting (final) states. -/
  accept : Finset State

attribute [instance] NFTA.fintypeState NFTA.decEqState

namespace NFTA

variable {A : RankedAlphabet.{u}}

/-- Inductive bottom-up run relation: `N.Reaches t q` holds when `N` has a valid bottom-up run on
`t` reaching root state `q`. -/
inductive Reaches (N : NFTA A) : RTree A → N.State → Prop
  /-- If each child `i` can reach `qs i` and `q ∈ N.delta f qs`, then `.node f children` reaches
  `q`. -/
  | node (f : A.Symbol) (children : Fin (A.rank f) → RTree A) (qs : Fin (A.rank f) → N.State)
      (q : N.State) (hchildren : ∀ i, Reaches N (children i) (qs i)) (hstep : q ∈ N.delta f qs) :
      Reaches N (.node f children) q

/-- The tree language recognized by a nondeterministic tree automaton `N`. -/
@[expose] def language (N : NFTA A) : Set (RTree A) :=
  {t | ∃ q ∈ N.accept, N.Reaches t q}

@[simp] theorem mem_language_iff (N : NFTA A) (t : RTree A) :
    t ∈ N.language ↔ ∃ q ∈ N.accept, N.Reaches t q := Iff.rfl

/-- Computable bottom-up set of states reachable by `N` on a ranked tree `t`. -/
@[expose] def reachSet (N : NFTA A) : RTree A → Finset N.State
  | .node f children => (Fintype.piFinset fun i => N.reachSet (children i)).biUnion (N.delta f)

/-- `N.reachSet t` is the exact set of states reachable by `N` on `t`. -/
@[simp] theorem mem_reachSet_iff (N : NFTA A) (t : RTree A) (q : N.State) :
    q ∈ N.reachSet t ↔ N.Reaches t q := by
  fun_induction N.reachSet t generalizing q with
  | case1 f children ih =>
    simp only [Finset.mem_biUnion, Fintype.mem_piFinset, ih]
    exact ⟨fun ⟨qs, hqs, hq⟩ => .node f children qs q hqs hq,
      fun h => by cases h with | node _ _ qs _ hqs hq => exact ⟨qs, hqs, hq⟩⟩

/-- Computable bottom-up powerset (subset) determinization of an `NFTA`
[ThatcherWright1968, ComonEtAl2008]. -/
@[expose] def toDFTA (N : NFTA A) : TreeAutomaton A where
  State := Finset N.State
  delta f S := (Fintype.piFinset S).biUnion (N.delta f)
  accept := Finset.univ.filter fun Q => (Q ∩ N.accept).Nonempty

@[simp] theorem eval_toDFTA (N : NFTA A) (t : RTree A) : N.toDFTA.eval t = N.reachSet t := by
  fun_induction N.reachSet t; simp_all [TreeAutomaton.eval, toDFTA]

/-- **Powerset determinization for bottom-up tree automata** [ThatcherWright1968, ComonEtAl2008]:
`N.toDFTA` recognizes the exact same tree language as `N`. -/
@[simp] theorem language_toDFTA (N : NFTA A) : N.toDFTA.language = N.language := by
  ext t
  have hmem : t ∈ N.toDFTA.language ↔ (N.reachSet t ∩ N.accept).Nonempty := by
    rw [TreeAutomaton.mem_language_iff, eval_toDFTA]
    change N.reachSet t ∈ Finset.univ.filter (fun Q => (Q ∩ N.accept).Nonempty) ↔ _
    simp
  simp only [hmem, NFTA.mem_language_iff, Finset.Nonempty, Finset.mem_inter, mem_reachSet_iff,
    and_comm]

end NFTA

/-- View a deterministic bottom-up tree automaton as a nondeterministic one with singleton
transition sets. -/
@[expose] def TreeAutomaton.toNFTA {A : RankedAlphabet.{u}} (M : TreeAutomaton A) : NFTA A where
  State := M.State
  delta f qs := {M.delta f qs}
  accept := M.accept

@[simp] theorem TreeAutomaton.reaches_toNFTA_iff {A : RankedAlphabet.{u}} (M : TreeAutomaton A)
    (t : RTree A) (q : M.State) :
    M.toNFTA.Reaches t q ↔ q = M.eval t := by
  fun_induction M.eval t generalizing q with
  | case1 f children ih =>
    constructor
    · rintro ⟨_, _, qs, _, hqs, hq⟩
      have hfun : qs = fun i => M.eval (children i) := funext fun i => (ih i (qs i)).mp (hqs i)
      exact (Finset.mem_singleton.mp hq).trans (congrArg (M.delta f) hfun)
    · rintro rfl
      exact .node f children (fun i => M.eval (children i)) _
        (fun i => (ih i _).mpr rfl) (Finset.mem_singleton_self _)

@[simp] theorem TreeAutomaton.language_toNFTA {A : RankedAlphabet.{u}} (M : TreeAutomaton A) :
    M.toNFTA.language = M.language := by
  ext t
  constructor
  · rintro ⟨q, hq, hr⟩
    change M.eval t ∈ M.accept
    rwa [← (M.reaches_toNFTA_iff t q).mp hr]
  · intro h
    exact ⟨M.eval t, h, (M.reaches_toNFTA_iff t _).mpr rfl⟩

/-- **Equivalence of deterministic and nondeterministic bottom-up tree automata**
[ThatcherWright1968, ComonEtAl2008]: a tree language is regular if and only if it is recognized by
some bottom-up `NFTA`. -/
theorem isRegular_iff_exists_nfta {A : RankedAlphabet.{u}} (L : Set (RTree A)) :
    IsRegular L ↔ ∃ N : NFTA A, N.language = L :=
  ⟨fun ⟨M, hM⟩ => ⟨M.toNFTA, M.language_toNFTA.trans hM⟩,
    fun ⟨N, hN⟩ => ⟨N.toDFTA, N.language_toDFTA.trans hN⟩⟩

/-! ### Myhill–Nerode Theorem for Regular Tree Languages -/

/-- The Myhill–Nerode syntactic equivalence relation on ranked trees induced by `L`
[ComonEtAl2008]: `t₁ ≈ t₂` when `c.subst t₁ ∈ L ↔ c.subst t₂ ∈ L` for every single-hole context
`c`. -/
@[expose] def nerodeSetoid {A : RankedAlphabet.{u}} (L : Set (RTree A)) : Setoid (RTree A) where
  r t₁ t₂ := ∀ c : Context A, c.subst t₁ ∈ L ↔ c.subst t₂ ∈ L
  iseqv := ⟨fun _ _ => Iff.rfl, fun h c => (h c).symm, fun h₁ h₂ c => (h₁ c).trans (h₂ c)⟩

/-- The Myhill–Nerode relation is closed under context substitution. -/
theorem subst_nerode {A : RankedAlphabet.{u}} (L : Set (RTree A)) (c : Context A)
    {t₁ t₂ : RTree A} (h : (nerodeSetoid L).r t₁ t₂) :
    (nerodeSetoid L).r (c.subst t₁) (c.subst t₂) := fun c' => by
  simpa only [← Context.comp_subst] using h (c'.comp c)

/-- Any reflexive, transitive relation on ranked trees closed under single-hole context
substitution is a congruence with respect to every ranked symbol `f`. -/
theorem rel_node_of_rel_subst {A : RankedAlphabet.{u}} {R : RTree A → RTree A → Prop}
    (hrefl : ∀ t, R t t) (htrans : ∀ {t₁ t₂ t₃}, R t₁ t₂ → R t₂ t₃ → R t₁ t₃)
    (hctx : ∀ (c : Context A) {t₁ t₂}, R t₁ t₂ → R (c.subst t₁) (c.subst t₂))
    (f : A.Symbol) (u v : Fin (A.rank f) → RTree A) (h : ∀ i, R (u i) (v i)) :
    R (.node f u) (.node f v) := by
  let w (k : ℕ) (i : Fin (A.rank f)) : RTree A := if i.val < k then v i else u i
  have hstep : ∀ k ≤ A.rank f, R (.node f u) (.node f (w k)) := by
    intro k hk
    induction k with
    | zero => exact hrefl _
    | succ k ih =>
      refine htrans (ih (Nat.le_of_succ_le hk)) ?_
      let idx : Fin (A.rank f) := ⟨k, hk⟩
      let c₀ : Context A := .node f idx .hole fun i _ => w k i
      have hL : c₀.subst (u idx) = .node f (w k) := by
        simp only [c₀, Context.subst_node, Context.subst_hole]
        congr 1
        ext i
        split_ifs with hi
        · subst hi
          simp [w, idx]
        · rfl
      have hR : c₀.subst (v idx) = .node f (w (k + 1)) := by
        simp only [c₀, Context.subst_node, Context.subst_hole]
        congr 1
        ext i
        split_ifs with hi
        · subst hi
          simp [w, idx]
        · have hne : i.val ≠ k := fun hval => hi (Fin.ext hval)
          have hiff : i.val < k + 1 ↔ i.val < k := by omega
          simp only [w, hiff]
      rw [← hL, ← hR]
      exact hctx c₀ (h idx)
  have hend : w (A.rank f) = v := funext fun i => ite_eq_left i.isLt
  simpa only [hend] using hstep (A.rank f) le_rfl

/-- The Myhill–Nerode relation is a congruence with respect to every ranked symbol `f`
[ComonEtAl2008]. -/
theorem node_nerode {A : RankedAlphabet.{u}} (L : Set (RTree A)) (f : A.Symbol)
    (u v : Fin (A.rank f) → RTree A) (h : ∀ i, (nerodeSetoid L).r (u i) (v i)) :
    (nerodeSetoid L).r (.node f u) (.node f v) :=
  rel_node_of_rel_subst (nerodeSetoid L).refl (fun h₁ h₂ => (nerodeSetoid L).trans h₁ h₂)
    (fun c _ _ => subst_nerode L c) f u v h

/-- **Myhill–Nerode theorem for regular tree languages** [ComonEtAl2008]: a tree language `L` over
a finite ranked alphabet `A` is regular if and only if its syntactic congruence quotient
`Quotient (nerodeSetoid L)` is finite. -/
theorem isRegular_iff_finite_nerodeQuotient {A : RankedAlphabet.{u}} (L : Set (RTree A)) :
    IsRegular L ↔ Finite (Quotient (nerodeSetoid L)) := by
  constructor
  · rintro ⟨M, rfl⟩
    let g : {q : M.State // ∃ t, M.eval t = q} → Quotient (nerodeSetoid M.language) :=
      fun q => Quotient.mk _ q.property.choose
    refine Finite.of_surjective g fun x => Quotient.inductionOn x fun t => ?_
    have hex : ∃ t', M.eval t' = M.eval t := ⟨t, rfl⟩
    exact ⟨⟨M.eval t, hex⟩, Quotient.sound (M.eval_eq_imp_mem_language_subst_iff hex.choose_spec)⟩
  · intro hfin
    classical
    let _ : Fintype (Quotient (nerodeSetoid L)) := Fintype.ofFinite _
    let e := Fintype.equivFin (Quotient (nerodeSetoid L))
    let M : TreeAutomaton A :=
      { State := Fin (Fintype.card (Quotient (nerodeSetoid L)))
        delta := fun f qs => e (Quotient.mk _ (.node f fun i => (e.symm (qs i)).out))
        accept := Finset.univ.filter fun s => (e.symm s).out ∈ L }
    have heval (t : RTree A) : M.eval t = e (Quotient.mk _ t) := by
      induction t with
      | node f children ih =>
        simp only [TreeAutomaton.eval_node, M, ih, Equiv.symm_apply_apply]
        exact congrArg e (Quotient.sound
          (node_nerode L f _ _ fun i => Quotient.exact (Quotient.out_eq _)))
    refine ⟨M, Set.ext fun t => ?_⟩
    simp only [TreeAutomaton.mem_language_iff, heval, M, Finset.mem_filter, Finset.mem_univ,
      true_and, Equiv.symm_apply_apply]
    exact Quotient.exact (Quotient.out_eq (Quotient.mk (nerodeSetoid L) t)) .hole

end Cslib.Automata.Tree
