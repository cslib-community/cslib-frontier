/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Tree.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Positions and Subtrees of Finite Ranked Trees

This module defines the tree domain (`RTree.Pos`, i.e., valid Dewey/Gorn child-index addresses in
`List ℕ`), subtree indexing (`RTree.subtree?`, `RTree.subtreeAt`), node labels (`RTree.label`),
and child-address navigation (`RTree.rootPos`, `RTree.childShift`, `RTree.childPos`) for finite
ranked trees `Cslib.Automata.Tree.RTree` [ComonEtAl2008, Thomas1997].

These operations bridge the inductive term representation `RTree A` and the relational tree
structure `(dom(t), S_0, ..., S_{k-1}, (P_f)_{f ∈ A})` used by monadic second-order logic over
finite ranked trees (`Cslib.Logic.TreeMSO`).

## Main definitions

* `Cslib.Automata.Tree.RTree.rootSym`, `Cslib.Automata.Tree.Context.rootSym?`: the symbol at the
  root of a ranked tree or single-hole context.
* `Cslib.Automata.Tree.RTree.subtree?`: partial subtree lookup along a child-index address.
* `Cslib.Automata.Tree.RTree.Pos`: the type of valid positions (tree domain `dom(t)`) of `t`.
* `Cslib.Automata.Tree.RTree.rootPos`, `Cslib.Automata.Tree.RTree.childShift`,
  `Cslib.Automata.Tree.RTree.childPos`: root position, shifting a child subtree position into a
  parent node, and stepping from a node to its `k`-th child.
* `Cslib.Automata.Tree.RTree.subtreeAt`, `Cslib.Automata.Tree.RTree.label`: the subtree and label
  at a valid position.

## Main results

* `Cslib.Automata.Tree.RTree.subtree?_append`: address concatenation corresponds to nested subtree
  lookup.
* `Cslib.Automata.Tree.RTree.parent_of_append_singleton`: every non-root address `p ++ [k]` has a
  valid parent `p` with `k < A.rank (t.label p)`.
* `Cslib.Automata.Tree.RTree.eq_rootPos_iff`: a position is the root iff it is not a child of any
  position.
* `Cslib.Automata.Tree.RTree.countSym_eq_zero_iff`,
  `Cslib.Automata.Tree.RTree.countSym_eq_one_iff`: characterizations of `countSym = 0` and
  `countSym = 1` in terms of positions.

## References

* [H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, M. Tommasi,
  *Tree Automata Techniques and Applications*][ComonEtAl2008]
* [W. Thomas, *Languages, automata, and logic*][Thomas1997]
-/

public section

universe u

namespace Cslib.Automata.Tree.RTree

variable {A : RankedAlphabet.{u}}

/-- The symbol labeling the root node of a ranked tree. -/
@[expose] def rootSym : RTree A → A.Symbol
  | .node f _ => f

@[simp] theorem rootSym_node (f : A.Symbol) (children : Fin (A.rank f) → RTree A) :
    (node f children).rootSym = f := rfl

/-- The subtree of `t` at 0-based child-index address `p : List ℕ`, or `none` if `p` is not a
position of `t` [ComonEtAl2008]. -/
@[expose] def subtree? (t : RTree A) (p : List ℕ) : Option (RTree A) :=
  match p with
  | [] => some t
  | i :: p =>
      match t with
      | .node f children =>
          if h : i < A.rank f then (children ⟨i, h⟩).subtree? p else none
termination_by structural p

@[simp] theorem subtree?_nil (t : RTree A) : t.subtree? [] = some t := rfl

@[simp] theorem subtree?_cons (f : A.Symbol) (children : Fin (A.rank f) → RTree A) (i : ℕ)
    (p : List ℕ) :
    (node f children).subtree? (i :: p) =
      if h : i < A.rank f then (children ⟨i, h⟩).subtree? p else none := rfl

/-- Looking up a concatenated address `p ++ q` first descends to `p` and then to `q`. -/
theorem subtree?_append (t : RTree A) (p q : List ℕ) :
    t.subtree? (p ++ q) = (t.subtree? p).bind fun s => s.subtree? q := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    cases t with
    | node f children =>
      simp only [List.cons_append, subtree?_cons]
      split_ifs with h
      · exact ih (children ⟨i, h⟩)
      · rfl

/-- The type of valid positions (nodes / tree domain `dom(t)`) of a finite ranked tree `t`
[ComonEtAl2008, Thomas1997]. -/
@[expose] def Pos (t : RTree A) : Type :=
  { p : List ℕ // (t.subtree? p).isSome }

/-- The root position `[]` of a ranked tree. -/
@[expose] def rootPos (t : RTree A) : t.Pos :=
  ⟨[], rfl⟩

@[simp] theorem val_rootPos (t : RTree A) : (t.rootPos).val = [] := rfl

/-- The subtree of `t` rooted at position `x`. -/
@[expose] def subtreeAt (t : RTree A) (x : t.Pos) : RTree A :=
  (t.subtree? x.val).get x.property

/-- The symbol labeling position `x` in `t`. -/
@[expose] def label (t : RTree A) (x : t.Pos) : A.Symbol :=
  (t.subtreeAt x).rootSym

@[simp] theorem subtreeAt_rootPos (t : RTree A) : t.subtreeAt t.rootPos = t := rfl

@[simp] theorem label_rootPos (t : RTree A) : t.label t.rootPos = t.rootSym := rfl

/-- Lift a position of child `i` to the corresponding position of `node f children`. -/
@[expose] def childShift {f : A.Symbol} {children : Fin (A.rank f) → RTree A}
    (i : Fin (A.rank f)) (x : (children i).Pos) : (node f children).Pos :=
  ⟨i.val :: x.val, by simpa only [subtree?_cons, i.isLt, ↓reduceDIte] using x.property⟩

@[simp] theorem val_childShift {f : A.Symbol} {children : Fin (A.rank f) → RTree A}
    (i : Fin (A.rank f)) (x : (children i).Pos) :
    (childShift i x).val = i.val :: x.val := rfl

@[simp] theorem subtreeAt_childShift {f : A.Symbol} {children : Fin (A.rank f) → RTree A}
    (i : Fin (A.rank f)) (x : (children i).Pos) :
    (node f children).subtreeAt (childShift i x) = (children i).subtreeAt x := by
  simp only [subtreeAt, val_childShift, subtree?_cons, i.isLt, ↓reduceDIte, Fin.eta]

@[simp] theorem label_childShift {f : A.Symbol} {children : Fin (A.rank f) → RTree A}
    (i : Fin (A.rank f)) (x : (children i).Pos) :
    (node f children).label (childShift i x) = (children i).label x := by
  simp only [label, subtreeAt_childShift]

/-- Every position of `node f children` is either the root or a shifted position of some child. -/
theorem pos_cases_node {f : A.Symbol} {children : Fin (A.rank f) → RTree A}
    (x : (node f children).Pos) :
    x = rootPos _ ∨ ∃ (i : Fin (A.rank f)) (y : (children i).Pos), x = childShift i y := by
  rcases x with ⟨_ | ⟨i, p⟩, hx⟩
  · exact Or.inl rfl
  · simp only [subtree?_cons] at hx
    split_ifs at hx with hi
    · exact Or.inr ⟨⟨i, hi⟩, ⟨p, hx⟩, rfl⟩
    · simp at hx

/-- If `p ++ [k]` is a valid address of `t`, then `p` is valid and `k < A.rank (t.label p)`. -/
theorem parent_of_append_singleton (t : RTree A) {p : List ℕ} {k : ℕ}
    (h : (t.subtree? (p ++ [k])).isSome) :
    ∃ (hp : (t.subtree? p).isSome), k < A.rank (t.label ⟨p, hp⟩) := by
  rw [subtree?_append] at h
  have hp : (t.subtree? p).isSome := by
    cases hs : t.subtree? p
    · simp [hs] at h
    · rfl
  refine ⟨hp, ?_⟩
  have hget : t.subtree? p = some (t.subtreeAt ⟨p, hp⟩) := (Option.some_get hp).symm
  rw [hget, Option.bind_some] at h
  cases hs : t.subtreeAt ⟨p, hp⟩ with
  | node f children =>
    rw [hs, subtree?_cons] at h
    have hf : t.label ⟨p, hp⟩ = f := by simp only [label, hs, rootSym_node]
    rw [hf]
    split_ifs at h with hk
    · exact hk
    · simp at h

/-- The `k`-th child position of `x` in `t`, for `k < A.rank (t.label x)`. -/
@[expose] def childPos (t : RTree A) (x : t.Pos) (k : Fin (A.rank (t.label x))) : t.Pos :=
  ⟨x.val ++ [k.val], by
    rw [subtree?_append, (Option.some_get x.property).symm, Option.bind_some]
    cases hs : (t.subtree? x.val).get x.property with
    | node f children =>
      have hf : t.label x = f := by simp only [label, subtreeAt, hs, rootSym_node]
      have hk : k.val < A.rank f := hf ▸ k.isLt
      simp [hk]⟩

@[simp] theorem val_childPos (t : RTree A) (x : t.Pos) (k : Fin (A.rank (t.label x))) :
    (t.childPos x k).val = x.val ++ [k.val] := rfl

/-- The subtree at the `k`-th child of `x` is the `k`-th child of `t.subtreeAt x`. -/
theorem subtreeAt_childPos (t : RTree A) (x : t.Pos) {f : A.Symbol}
    {children : Fin (A.rank f) → RTree A} (hs : t.subtreeAt x = node f children)
    (k : Fin (A.rank (t.label x))) :
    t.subtreeAt (t.childPos x k) =
      children (k.cast (by simp only [label, hs, rootSym_node])) := by
  have hq : t.subtree? x.val = some (node f children) := by
    rw [← hs, subtreeAt, Option.some_get]
  have hf : t.label x = f := by simp only [label, hs, rootSym_node]
  have hk : k.val < A.rank f := hf ▸ k.isLt
  have hch : t.subtree? (x.val ++ [k.val]) =
      some (children (k.cast (by simp only [label, hs, rootSym_node]))) := by
    rw [subtree?_append, hq, Option.bind_some, subtree?_cons, dite_eq_left hk, subtree?_nil]
    rfl
  exact Option.some_inj.mp ((Option.some_get _).trans hch)

/-- Moving to a child strictly decreases the size of the subtree at that position. -/
theorem size_subtreeAt_childPos_lt (t : RTree A) (x : t.Pos) (k : Fin (A.rank (t.label x))) :
    (t.subtreeAt (t.childPos x k)).size < (t.subtreeAt x).size := by
  cases hs : t.subtreeAt x with
  | node f children =>
    rw [subtreeAt_childPos t x hs k, size_node]
    have hle : (children (k.cast (by simp only [label, hs, rootSym_node]))).size ≤
        ∑ i, (children i).size :=
      Finset.single_le_sum (f := fun i => (children i).size) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _)
    omega

/-- A position is the root if and only if it is not the `k`-th child of any position. -/
theorem eq_rootPos_iff (t : RTree A) (x : t.Pos) :
    x = t.rootPos ↔ ∀ (y : t.Pos) (k : Fin A.maxRank), x.val ≠ y.val ++ [k.val] := by
  constructor
  · rintro rfl y k h
    have hlen := congrArg List.length h
    simp at hlen
  · intro h
    rcases List.eq_nil_or_concat x.val with hx | ⟨p, k, hx⟩
    · exact Subtype.ext hx
    · rw [List.concat_eq_append] at hx
      obtain ⟨hp, hk⟩ := t.parent_of_append_singleton (hx ▸ x.property)
      exact (h ⟨p, hp⟩ ⟨k, lt_of_lt_of_le hk (A.rank_le_maxRank _)⟩ hx).elim

/-- `t.countSym p = 0` if and only if no position of `t` satisfies `p`. -/
theorem countSym_eq_zero_iff (p : A.Symbol → Bool) (t : RTree A) :
    t.countSym p = 0 ↔ ∀ x : t.Pos, p (t.label x) = false := by
  induction t with
  | node f children ih =>
    simp only [countSym_node, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, Finset.mem_univ,
      true_implies]
    constructor
    · rintro ⟨hf, hch⟩ x
      rcases pos_cases_node x with rfl | ⟨i, y, rfl⟩
      · cases hpf : p f <;> simp_all
      · rw [label_childShift]
        exact (ih i).mp (hch i) y
    · intro h
      have hf : p f = false := h (rootPos _)
      refine ⟨by simp [hf], fun i => (ih i).mpr fun y => ?_⟩
      simpa only [label_childShift] using h (childShift i y)

private theorem sum_fin_eq_one_iff {n : ℕ} (a : Fin n → ℕ) :
    ∑ i, a i = 1 ↔ ∃ i₀, a i₀ = 1 ∧ ∀ j, j ≠ i₀ → a j = 0 := by
  constructor
  · intro hsum
    have hne : ∑ i, a i ≠ 0 := by omega
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hle : a i₀ ≤ ∑ i, a i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    have ha : a i₀ = 1 := by omega
    refine ⟨i₀, ha, fun j hj => ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ha] at hsum
    have hrest : ∑ k ∈ Finset.univ.erase i₀, a k = 0 := by omega
    exact Finset.sum_eq_zero_iff.mp hrest j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  · rintro ⟨i₀, ha, hrest⟩
    rw [Finset.sum_eq_single i₀ (fun j _ hj => hrest j hj) (fun h => absurd (Finset.mem_univ _) h)]
    exact ha

/-- `t.countSym p = 1` if and only if a unique position of `t` satisfies `p`. -/
theorem countSym_eq_one_iff (p : A.Symbol → Bool) (t : RTree A) :
    t.countSym p = 1 ↔ ∃! x : t.Pos, p (t.label x) = true := by
  induction t with
  | node f children ih =>
    simp only [countSym_node]
    cases hpf : p f with
    | true =>
      simp only [↓reduceIte, Nat.add_eq_left, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
      constructor
      · intro hch
        refine ⟨rootPos _, hpf, fun x hx => ?_⟩
        rcases pos_cases_node x with rfl | ⟨i, y, rfl⟩
        · rfl
        · rw [label_childShift] at hx
          exact absurd hx (by
            rw [(countSym_eq_zero_iff p (children i)).mp (hch i) y]
            decide)
      · rintro ⟨x₀, hx₀, huniq⟩ i
        have hroot : x₀ = rootPos _ := (huniq (rootPos _) hpf).symm
        subst hroot
        refine (countSym_eq_zero_iff p (children i)).mpr fun y => ?_
        cases hy : p ((children i).label y) with
        | false => rfl
        | true =>
          have hne : childShift i y = rootPos _ := huniq (childShift i y) (by simpa)
          exact absurd (congrArg Subtype.val hne) (List.cons_ne_nil _ _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, sum_fin_eq_one_iff]
      constructor
      · rintro ⟨i₀, hi₀, hrest⟩
        obtain ⟨y₀, hy₀, huniq⟩ := (ih i₀).mp hi₀
        refine ⟨childShift i₀ y₀, by simpa only [label_childShift], fun x hx => ?_⟩
        rcases pos_cases_node x with rfl | ⟨j, y, rfl⟩
        · simp [hpf] at hx
        · rw [label_childShift] at hx
          by_cases hj : j = i₀
          · subst hj
            rw [huniq y hx]
          · exact absurd hx (by
              rw [(countSym_eq_zero_iff p (children j)).mp (hrest j hj) y]
              decide)
      · rintro ⟨x₀, hx₀, huniq⟩
        rcases pos_cases_node x₀ with rfl | ⟨i₀, y₀, rfl⟩
        · simp [hpf] at hx₀
        · rw [label_childShift] at hx₀
          refine ⟨i₀, (ih i₀).mpr ⟨y₀, hx₀, fun y hy => ?_⟩, fun j hj => ?_⟩
          · have heq := congrArg Subtype.val (huniq (childShift i₀ y) (by simpa))
            exact Subtype.ext (List.cons.inj heq).right
          · refine (countSym_eq_zero_iff p (children j)).mpr fun y => ?_
            cases hy : p ((children j).label y) with
            | false => rfl
            | true =>
              have heq := congrArg Subtype.val (huniq (childShift j y) (by simpa))
              exact absurd (Fin.ext (List.cons.inj heq).left) hj

end Cslib.Automata.Tree.RTree

namespace Cslib.Automata.Tree.Context

variable {A : RankedAlphabet.{u}}

/-- The root symbol of a single-hole context, or `none` for the trivial hole context. -/
@[expose] def rootSym? : Context A → Option A.Symbol
  | .hole => none
  | .node f _ _ _ => some f

@[simp] theorem rootSym?_hole : (Context.hole : Context A).rootSym? = none := rfl

@[simp] theorem rootSym?_node (f : A.Symbol) (idx : Fin (A.rank f)) (hc : Context A)
    (oc : (i : Fin (A.rank f)) → i ≠ idx → RTree A) :
    (Context.node f idx hc oc).rootSym? = some f := rfl

end Cslib.Automata.Tree.Context
