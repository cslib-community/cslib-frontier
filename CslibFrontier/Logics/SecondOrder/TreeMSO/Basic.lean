/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Tree.Position
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Monadic Second-Order Logic over Finite Ranked Trees

Monadic second-order logic (MSO) over finite ranked trees `Cslib.Automata.Tree.RTree A` over a
finite ranked alphabet `A` [Thomas, Vol. III, Ch. 7, §3.2][Thomas1997], [ThatcherWright1968],
[ComonEtAl2008].

A finite ranked tree `t : RTree A` is viewed as the relational structure
`(t.Pos, (S_k)_{k < A.maxRank}, (P_f)_{f : A.Symbol})` with equality:
* the domain `t.Pos` is the finite, nonempty, prefix-closed set of 0-based child-index addresses
  (`dom(t) ⊆ {0, ..., A.maxRank - 1}*`);
* for each symbol `f : A.Symbol`, the unary predicate `P_f(x)` holds iff `t.label x = f`;
* for each `k : Fin A.maxRank`, the binary `k`-th child (successor) relation `S_k(x, y)` holds iff
  `y.val = x.val ++ [k.val]` (0-based counterpart of Thomas's `S_1, ..., S_k`);
* first-order equality `x = y` and set membership `x ∈ X` are atomic formulas.

As in `Cslib.Logic.WordMSO`, variables are de Bruijn-indexed: `Formula A m n` has `m` free
first-order (position) variables and `n` free monadic second-order (set) variables, and quantifiers
bind `Fin.last`. The root predicate (`Formula.root`) and computable tree prefix/ancestor order
(`Formula.isPrefix`, built from `Formula.iSupList` over `List.finRange A.maxRank`) are derived
formulas in this signature.

## Main definitions

* `Cslib.Logic.TreeMSO.Formula`, `Cslib.Logic.TreeMSO.Formula.Realize`: MSO formulas over finite
  ranked trees and their satisfaction semantics.
* `Cslib.Logic.TreeMSO.Formula.size`, `Cslib.Logic.TreeMSO.Formula.qdepth`: syntax-tree size and
  quantifier depth of tree MSO formulas.
* `Cslib.Logic.TreeMSO.Formula.not`, `top`, `and`, `or`, `all`, `allSet`, `iInf`, `iSup`,
  `iSupList`, `exSets`: derived Boolean connectives, quantifiers, finite conjunctions/disjunctions
  (including computable list disjunction `iSupList`), and existential closure over set variables.
* `Cslib.Logic.TreeMSO.Formula.root`, `Cslib.Logic.TreeMSO.Formula.isPrefix`: the root predicate
  and computable prefix (ancestor) order definable from the child relations.
* `Cslib.Logic.TreeMSO.Sentence`, `Cslib.Logic.TreeMSO.Sentence.language`,
  `Cslib.Logic.TreeMSO.Definable`: sentences, the tree language they define, and MSO-definability
  of ranked-tree languages.

## Main results

* `Cslib.Logic.TreeMSO.Formula.realize_root`: `Formula.root` characterizes `t.rootPos`.
* `Cslib.Logic.TreeMSO.Formula.realize_isPrefix`, `Cslib.Logic.TreeMSO.Formula.size_isPrefix`,
  `Cslib.Logic.TreeMSO.Formula.qdepth_isPrefix`: `Formula.isPrefix` characterizes the tree
  prefix (ancestor) relation `(v x).val <+: (v y).val`, with exact size `4 * A.maxRank + 32` and
  quantifier depth `3`.
* `Cslib.Logic.TreeMSO.Formula.realize_exSets`: semantics of existential closure over all set
  variables.

## References

* [H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, M. Tommasi,
  *Tree Automata Techniques and Applications*][ComonEtAl2008]
* [J. W. Thatcher, J. B. Wright, *Generalized finite automata theory with an application to a
  decision problem of second-order logic*][ThatcherWright1968]
* [W. Thomas, *Languages, automata, and logic*][Thomas1997]
-/

public section

universe u

namespace Cslib.Logic.TreeMSO

open Cslib.Automata.Tree

/-- Formulas of monadic second-order logic over finite ranked trees with alphabet `A`, with `m`
free first-order (position) variables and `n` free monadic second-order (set) variables.
Quantifiers bind the last variable of their sort [Thomas, §3.2][Thomas1997]. -/
inductive Formula (A : RankedAlphabet.{u}) : ℕ → ℕ → Type u where
  /-- `P_f(x)`: position `x` carries symbol `f`. -/
  | symbol {m n : ℕ} (f : A.Symbol) (x : Fin m) : Formula A m n
  /-- `S_k(x, y)`: position `y` is the `k`-th child of position `x` (`0`-indexed). -/
  | child {m n : ℕ} (k : Fin A.maxRank) (x y : Fin m) : Formula A m n
  /-- `x = y`: equality of positions. -/
  | eq {m n : ℕ} (x y : Fin m) : Formula A m n
  /-- `x ∈ X`: position `x` belongs to set `X`. -/
  | mem {m n : ℕ} (x : Fin m) (X : Fin n) : Formula A m n
  /-- Falsity. -/
  | falsum {m n : ℕ} : Formula A m n
  /-- Implication. -/
  | imp {m n : ℕ} (φ ψ : Formula A m n) : Formula A m n
  /-- Existential quantification over positions, binding `Fin.last m`. -/
  | ex {m n : ℕ} (φ : Formula A (m + 1) n) : Formula A m n
  /-- Existential quantification over sets of positions, binding `Fin.last n`. -/
  | exSet {m n : ℕ} (φ : Formula A m (n + 1)) : Formula A m n

namespace Formula

variable {A : RankedAlphabet.{u}}

/-- Satisfaction of a tree MSO formula in the relational structure of a finite ranked tree `t`,
under position assignment `v : Fin m → t.Pos` and set assignment `V : Fin n → Set t.Pos`. -/
@[expose] def Realize (t : RTree A) : {m n : ℕ} → Formula A m n →
    (Fin m → t.Pos) → (Fin n → Set t.Pos) → Prop
  | _, _, symbol f x, v, _ => t.label (v x) = f
  | _, _, child k x y, v, _ => (v y).val = (v x).val ++ [k.val]
  | _, _, eq x y, v, _ => v x = v y
  | _, _, mem x X, v, V => v x ∈ V X
  | _, _, falsum, _, _ => False
  | _, _, imp φ ψ, v, V => Realize t φ v V → Realize t ψ v V
  | _, _, ex φ, v, V => ∃ p : t.Pos, Realize t φ (Fin.snoc v p) V
  | _, _, exSet φ, v, V => ∃ S : Set t.Pos, Realize t φ v (Fin.snoc V S)

/-- Syntax-tree size of a `TreeMSO` formula (always at least `1`). -/
@[expose] def size : {m n : ℕ} → Formula A m n → ℕ
  | _, _, symbol _ _ | _, _, child _ _ _ | _, _, eq _ _ | _, _, mem _ _ | _, _, falsum => 1
  | _, _, imp φ ψ => 1 + φ.size + ψ.size
  | _, _, ex φ | _, _, exSet φ => 1 + φ.size

/-- Quantifier depth of a `TreeMSO` formula. -/
@[expose] def qdepth : {m n : ℕ} → Formula A m n → ℕ
  | _, _, symbol _ _ | _, _, child _ _ _ | _, _, eq _ _ | _, _, mem _ _ | _, _, falsum => 0
  | _, _, imp φ ψ => max φ.qdepth ψ.qdepth
  | _, _, ex φ | _, _, exSet φ => φ.qdepth + 1

variable {m n : ℕ}

/-- Negation. -/
@[expose] def not (φ : Formula A m n) : Formula A m n := imp φ falsum

/-- Truth. -/
@[expose] def top : Formula A m n := imp falsum falsum

/-- Conjunction. -/
@[expose] def and (φ ψ : Formula A m n) : Formula A m n := not (imp φ (not ψ))

/-- Disjunction. -/
@[expose] def or (φ ψ : Formula A m n) : Formula A m n := imp (not φ) ψ

/-- Universal quantification over positions. -/
@[expose] def all (φ : Formula A (m + 1) n) : Formula A m n := not (ex (not φ))

/-- Universal quantification over sets of positions. -/
@[expose] def allSet (φ : Formula A m (n + 1)) : Formula A m n := not (exSet (not φ))

/-- Computable finite disjunction over a list of `TreeMSO` formulas. -/
@[expose] def iSupList (l : List (Formula A m n)) : Formula A m n :=
  l.foldr or falsum

/-- Finite conjunction over a `Finset`. -/
@[expose] noncomputable def iInf {ι : Type*} (s : Finset ι) (φ : ι → Formula A m n) :
    Formula A m n :=
  (s.toList.map φ).foldr and top

/-- Finite disjunction over a `Finset`. -/
@[expose] noncomputable def iSup {ι : Type*} (s : Finset ι) (φ : ι → Formula A m n) :
    Formula A m n :=
  iSupList (s.toList.map φ)

/-- Existential closure over all set variables: `∃ X₀ ... ∃ X_{n-1}, φ`. -/
@[expose] def exSets {m : ℕ} : {n : ℕ} → Formula A m n → Formula A m 0
  | 0, φ => φ
  | _ + 1, φ => exSets (exSet φ)

/-- `x` is the root position: no position has `x` as a child. -/
@[expose] noncomputable def root (x : Fin m) : Formula A m n :=
  all (iInf Finset.univ fun k : Fin A.maxRank => not (child k (Fin.last m) x.castSucc))

/-- `x` is a prefix (ancestor) of `y`: every set containing `x` and closed under all child
relations contains `y` [Thomas, §3.2][Thomas1997]. -/
@[expose] def isPrefix (x y : Fin m) : Formula A m n :=
  allSet (imp
    (and (mem x (Fin.last n))
      (all (all (imp
        (and (mem (Fin.castSucc (Fin.last m)) (Fin.last n))
          (iSupList ((List.finRange A.maxRank).map fun k : Fin A.maxRank =>
            child k (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)))))
        (mem (Fin.last (m + 1)) (Fin.last n))))))
    (mem y (Fin.last n)))

@[simp, scoped grind =] theorem iSupList_nil :
    (iSupList ([] : List (Formula A m n))) = falsum := rfl

@[simp, scoped grind =] theorem iSupList_cons (φ : Formula A m n) (l : List (Formula A m n)) :
    iSupList (φ :: l) = or φ (iSupList l) := rfl

section Realize

variable {t : RTree A} {v : Fin m → t.Pos} {V : Fin n → Set t.Pos}

@[simp] theorem realize_symbol (f : A.Symbol) (x : Fin m) :
    (symbol f x : Formula A m n).Realize t v V ↔ t.label (v x) = f := Iff.rfl

@[simp] theorem realize_child (k : Fin A.maxRank) (x y : Fin m) :
    (child k x y : Formula A m n).Realize t v V ↔ (v y).val = (v x).val ++ [k.val] := Iff.rfl

@[simp] theorem realize_eq (x y : Fin m) :
    (eq x y : Formula A m n).Realize t v V ↔ v x = v y := Iff.rfl

@[simp] theorem realize_mem (x : Fin m) (X : Fin n) :
    (mem x X : Formula A m n).Realize t v V ↔ v x ∈ V X := Iff.rfl

@[simp] theorem realize_falsum : (falsum : Formula A m n).Realize t v V ↔ False := Iff.rfl

@[simp] theorem realize_imp {φ ψ : Formula A m n} :
    (imp φ ψ).Realize t v V ↔ (φ.Realize t v V → ψ.Realize t v V) := Iff.rfl

@[simp] theorem realize_ex {φ : Formula A (m + 1) n} :
    (ex φ).Realize t v V ↔ ∃ p : t.Pos, φ.Realize t (Fin.snoc v p) V := Iff.rfl

@[simp] theorem realize_exSet {φ : Formula A m (n + 1)} :
    (exSet φ).Realize t v V ↔ ∃ S : Set t.Pos, φ.Realize t v (Fin.snoc V S) := Iff.rfl

@[simp] theorem realize_not {φ : Formula A m n} :
    (not φ).Realize t v V ↔ ¬ φ.Realize t v V := Iff.rfl

@[simp] theorem realize_top : (top : Formula A m n).Realize t v V := id

@[simp] theorem realize_and {φ ψ : Formula A m n} :
    (and φ ψ).Realize t v V ↔ φ.Realize t v V ∧ ψ.Realize t v V := by
  simp only [and, realize_not, realize_imp]
  tauto

@[simp] theorem realize_or {φ ψ : Formula A m n} :
    (or φ ψ).Realize t v V ↔ φ.Realize t v V ∨ ψ.Realize t v V := by
  simp only [or, realize_not, realize_imp]
  tauto

@[simp] theorem realize_all {φ : Formula A (m + 1) n} :
    (all φ).Realize t v V ↔ ∀ p : t.Pos, φ.Realize t (Fin.snoc v p) V := by
  simp only [all, realize_not, realize_ex, not_exists, not_not]

@[simp] theorem realize_allSet {φ : Formula A m (n + 1)} :
    (allSet φ).Realize t v V ↔ ∀ S : Set t.Pos, φ.Realize t v (Fin.snoc V S) := by
  simp only [allSet, realize_not, realize_exSet, not_exists, not_not]

@[simp, scoped grind =] theorem realize_iSupList (l : List (Formula A m n)) :
    (iSupList l).Realize t v V ↔ ∃ φ ∈ l, φ.Realize t v V := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

@[simp] theorem realize_iInf {ι : Type*} (s : Finset ι) (φ : ι → Formula A m n) :
    (iInf s φ).Realize t v V ↔ ∀ i ∈ s, (φ i).Realize t v V := by
  have hfold (l : List (Formula A m n)) :
      (l.foldr and top).Realize t v V ↔ ∀ ψ ∈ l, ψ.Realize t v V := by
    induction l with
    | nil => simp
    | cons ψ l ih => simp [ih]
  simp [iInf, hfold]

@[simp] theorem realize_iSup {ι : Type*} (s : Finset ι) (φ : ι → Formula A m n) :
    (iSup s φ).Realize t v V ↔ ∃ i ∈ s, (φ i).Realize t v V := by
  simp [iSup]

@[simp] theorem realize_exSets {V₀ : Fin 0 → Set t.Pos} (φ : Formula A m n) :
    (exSets φ).Realize t v V₀ ↔ ∃ W : Fin n → Set t.Pos, φ.Realize t v W := by
  induction n with
  | zero =>
    exact ⟨fun h => ⟨V₀, h⟩, fun ⟨W, h⟩ => Subsingleton.elim V₀ W ▸ h⟩
  | succ n ih =>
    rw [exSets, ih]
    simp only [realize_exSet]
    exact ⟨fun ⟨W, S, h⟩ => ⟨Fin.snoc W S, h⟩,
      fun ⟨W, h⟩ => ⟨Fin.init W, W (Fin.last n), (Fin.snoc_init_self W).symm ▸ h⟩⟩

@[simp] theorem realize_root (x : Fin m) :
    (root x : Formula A m n).Realize t v V ↔ v x = t.rootPos := by
  simp only [root, realize_all, realize_iInf, realize_not, realize_child, Finset.mem_univ,
    true_implies, Fin.snoc_last, Fin.snoc_castSucc]
  exact (t.eq_rootPos_iff (v x)).symm

@[simp, scoped grind =] theorem realize_isPrefix (x y : Fin m) :
    (isPrefix x y : Formula A m n).Realize t v V ↔ (v x).val <+: (v y).val := by
  simp only [isPrefix, realize_allSet, realize_imp, realize_and, realize_mem, realize_all,
    realize_iSupList, List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and,
    realize_child, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h
    refine h { z : t.Pos | (v x).val <+: z.val } ⟨List.prefix_refl _, fun u w ⟨hu, k, hw⟩ => ?_⟩
    exact hu.trans (hw ▸ List.prefix_append _ _)
  · rintro ⟨r, hr⟩ S ⟨hxS, hclosed⟩
    have hwalk : ∀ (r : List ℕ) (z : t.Pos), z.val = (v x).val ++ r → z ∈ S := by
      intro r
      induction r using List.reverseRecOn with
      | nil =>
        intro z hz
        rw [List.append_nil] at hz
        exact (Subtype.ext hz).symm ▸ hxS
      | append_singleton r k ih =>
        intro z hz
        rw [← List.append_assoc] at hz
        obtain ⟨hp, hk⟩ := t.parent_of_append_singleton (hz ▸ z.property)
        have huS : (⟨(v x).val ++ r, hp⟩ : t.Pos) ∈ S := ih ⟨(v x).val ++ r, hp⟩ rfl
        exact hclosed ⟨(v x).val ++ r, hp⟩ z ⟨huS, ⟨k, lt_of_lt_of_le hk (A.rank_le_maxRank _)⟩, hz⟩
    exact hwalk r (v y) hr.symm

end Realize

section SizeAndDepth

@[simp, scoped grind =] theorem size_symbol (f : A.Symbol) (x : Fin m) :
    (symbol f x : Formula A m n).size = 1 := rfl
@[simp, scoped grind =] theorem size_child (k : Fin A.maxRank) (x y : Fin m) :
    (child k x y : Formula A m n).size = 1 := rfl
@[simp, scoped grind =] theorem size_eq (x y : Fin m) :
    (eq x y : Formula A m n).size = 1 := rfl
@[simp, scoped grind =] theorem size_mem (x : Fin m) (X : Fin n) :
    (mem x X : Formula A m n).size = 1 := rfl
@[simp, scoped grind =] theorem size_falsum : (falsum : Formula A m n).size = 1 := rfl
@[simp, scoped grind =] theorem size_imp (φ ψ : Formula A m n) :
    (imp φ ψ).size = 1 + φ.size + ψ.size := rfl
@[simp, scoped grind =] theorem size_ex (φ : Formula A (m + 1) n) :
    (ex φ).size = 1 + φ.size := rfl
@[simp, scoped grind =] theorem size_exSet (φ : Formula A m (n + 1)) :
    (exSet φ).size = 1 + φ.size := rfl

/-- Every `TreeMSO` formula has size at least `1`. -/
theorem size_pos (φ : Formula A m n) : 1 ≤ φ.size := by
  cases φ <;> dsimp [size] <;> omega

scoped grind_pattern size_pos => φ.size

@[simp, scoped grind =] theorem size_not (φ : Formula A m n) :
    (not φ).size = φ.size + 2 := by
  dsimp [not, size]
  omega

@[simp, scoped grind =] theorem size_top : (top : Formula A m n).size = 3 := rfl

@[simp, scoped grind =] theorem size_and (φ ψ : Formula A m n) :
    (and φ ψ).size = φ.size + ψ.size + 5 := by
  dsimp [and, not, size]
  omega

@[simp, scoped grind =] theorem size_or (φ ψ : Formula A m n) :
    (or φ ψ).size = φ.size + ψ.size + 3 := by
  dsimp [or, not, size]
  omega

@[simp, scoped grind =] theorem size_all (φ : Formula A (m + 1) n) :
    (all φ).size = φ.size + 5 := by
  dsimp [all, not, size]
  omega

@[simp, scoped grind =] theorem size_allSet (φ : Formula A m (n + 1)) :
    (allSet φ).size = φ.size + 5 := by
  dsimp [allSet, not, size]
  omega

@[simp, scoped grind =] theorem qdepth_symbol (f : A.Symbol) (x : Fin m) :
    (symbol f x : Formula A m n).qdepth = 0 := rfl
@[simp, scoped grind =] theorem qdepth_child (k : Fin A.maxRank) (x y : Fin m) :
    (child k x y : Formula A m n).qdepth = 0 := rfl
@[simp, scoped grind =] theorem qdepth_eq (x y : Fin m) :
    (eq x y : Formula A m n).qdepth = 0 := rfl
@[simp, scoped grind =] theorem qdepth_mem (x : Fin m) (X : Fin n) :
    (mem x X : Formula A m n).qdepth = 0 := rfl
@[simp, scoped grind =] theorem qdepth_falsum : (falsum : Formula A m n).qdepth = 0 := rfl
@[simp, scoped grind =] theorem qdepth_imp (φ ψ : Formula A m n) :
    (imp φ ψ).qdepth = max φ.qdepth ψ.qdepth := rfl
@[simp, scoped grind =] theorem qdepth_ex (φ : Formula A (m + 1) n) :
    (ex φ).qdepth = φ.qdepth + 1 := rfl
@[simp, scoped grind =] theorem qdepth_exSet (φ : Formula A m (n + 1)) :
    (exSet φ).qdepth = φ.qdepth + 1 := rfl

/-- The quantifier depth of a `TreeMSO` formula is strictly less than its syntax-tree size. -/
theorem qdepth_lt_size {m n : ℕ} (φ : Formula A m n) : φ.qdepth < φ.size := by
  induction φ <;> simp only [qdepth, size] <;> omega

scoped grind_pattern qdepth_lt_size => φ.qdepth

@[simp, scoped grind =] theorem qdepth_not (φ : Formula A m n) :
    (not φ).qdepth = φ.qdepth := by
  simp [not]

@[simp, scoped grind =] theorem qdepth_top : (top : Formula A m n).qdepth = 0 := rfl

@[simp, scoped grind =] theorem qdepth_and (φ ψ : Formula A m n) :
    (and φ ψ).qdepth = max φ.qdepth ψ.qdepth := by
  simp [and]

@[simp, scoped grind =] theorem qdepth_or (φ ψ : Formula A m n) :
    (or φ ψ).qdepth = max φ.qdepth ψ.qdepth := by
  simp [or]

@[simp, scoped grind =] theorem qdepth_all (φ : Formula A (m + 1) n) :
    (all φ).qdepth = φ.qdepth + 1 := by
  simp [all]

@[simp, scoped grind =] theorem qdepth_allSet (φ : Formula A m (n + 1)) :
    (allSet φ).qdepth = φ.qdepth + 1 := by
  simp [allSet]

@[simp, scoped grind =] theorem size_iSupList (l : List (Formula A m n)) :
    (iSupList l).size = (l.map size).sum + 3 * l.length + 1 := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    simp only [iSupList_cons, size_or, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Upper bound characterization for the quantifier depth of `iSupList`. -/
theorem qdepth_iSupList_le_iff {l : List (Formula A m n)} {d : ℕ} :
    (iSupList l).qdepth ≤ d ↔ ∀ φ ∈ l, φ.qdepth ≤ d := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    simp only [iSupList_cons, qdepth_or, Nat.max_le, ih, List.mem_cons, forall_eq_or_imp]

/-- Exact syntax-tree size of `isPrefix x y`: `4 * A.maxRank + 32`. -/
@[simp, scoped grind =] theorem size_isPrefix (x y : Fin m) :
    (isPrefix x y : Formula A m n).size = 4 * A.maxRank + 32 := by
  simp only [isPrefix, size_allSet, size_imp, size_and, size_mem, size_all, size_iSupList,
    List.map_map, Function.comp_def, size_child, List.map_const', List.sum_replicate,
    smul_eq_mul, List.length_map, List.length_finRange]
  omega

/-- Exact quantifier depth of `isPrefix x y`: `3`. -/
@[simp, scoped grind =] theorem qdepth_isPrefix (x y : Fin m) :
    (isPrefix x y : Formula A m n).qdepth = 3 := by
  let sups : Formula A (m + 2) (n + 1) :=
    iSupList ((List.finRange A.maxRank).map fun k : Fin A.maxRank =>
      child k (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)))
  have hsup : sups.qdepth = 0 :=
    Nat.eq_zero_of_le_zero (qdepth_iSupList_le_iff.mpr fun _ h => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact le_rfl)
  simp only [isPrefix, qdepth_allSet, qdepth_imp, qdepth_and, qdepth_mem, qdepth_all]
  change max 0 (max 0 (max (max 0 sups.qdepth) 0 + 1 + 1)) + 1 = 3
  omega

end SizeAndDepth

end Formula

/-- A tree MSO sentence over the ranked alphabet `A`: a formula without free variables. -/
abbrev Sentence (A : RankedAlphabet.{u}) := Formula A 0 0

/-- The tree language defined by a sentence: the ranked trees whose relational structure satisfies
it [Thomas, §3.2][Thomas1997]. -/
@[expose] def Sentence.language {A : RankedAlphabet.{u}} (φ : Sentence A) : Set (RTree A) :=
  {t | φ.Realize t Fin.elim0 Fin.elim0}

/-- A ranked-tree language is **MSO-definable** when it is the language of some tree MSO sentence
[Thomas, §3.2][Thomas1997]. -/
@[expose] def Definable {A : RankedAlphabet.{u}} (L : Set (RTree A)) : Prop :=
  ∃ φ : Sentence A, φ.language = L

end Cslib.Logic.TreeMSO
