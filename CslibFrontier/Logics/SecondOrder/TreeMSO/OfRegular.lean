/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.SecondOrder.TreeMSO.Basic
import CslibFrontier.Logics.SecondOrder.TreeMSO.ToRegular

/-!
# The Thatcher–Wright / Doner Theorem for Finite Ranked Trees

Over any finite ranked alphabet `A`, a language of finite ranked trees `L : Set (RTree A)` is
recognizable by a finite bottom-up tree automaton (`Cslib.Automata.Tree.IsRegular L`) if and only
if it is definable in monadic second-order logic over finite tree structures
(`Cslib.Logic.TreeMSO.Definable L`) [Thomas, Vol. III, Ch. 7, §3.2, Theorem 3.6, p. 402]
[Thomas1997], [ThatcherWright1968], [ComonEtAl2008] (also established independently by Doner).

This module proves the direction "regular ⇒ MSO-definable" and combines it with
`Cslib.Logic.TreeMSO.Definable.isRegular` to obtain the full equivalence. Given a complete
deterministic bottom-up tree automaton `M : TreeAutomaton A`, the sentence `dftaSentence M`
existentially quantifies one set variable `X_q` per state `q : M.State` and asserts:
* **bottom-up transition closure:** at every position `x` carrying symbol `f`, if for each
  `i : Fin (A.rank f)` the `i`-th child of `x` belongs to `X_{qs i}`, then `x` belongs to
  `X_{M.delta f qs}` (for nullary leaves `A.rank f = 0`, the child conjunction is vacuous so every
  leaf `f` lies in `X_{M.delta f Fin.elim0}`);
* **root acceptance:** the root belongs to no `X_q` with `q ∉ M.accept`.

Bottom-up induction on subtrees shows that every satisfying tuple of sets contains the unique run
`x ↦ M.eval (t.subtreeAt x)`, forcing `M.eval t ∈ M.accept`; conversely, the exact run sets satisfy
both clauses whenever `t ∈ M.language`.

## Main definitions

* `Cslib.Logic.TreeMSO.dftaSentence`: the tree MSO sentence characterizing the tree language of a
  complete deterministic bottom-up tree automaton.

## Main results

* `Cslib.Logic.TreeMSO.dftaSentence_language`: `(dftaSentence M).language = M.language`.
* `Cslib.Logic.TreeMSO.definable_of_isRegular`: every regular ranked-tree language is
  MSO-definable.
* `Cslib.Logic.TreeMSO.definable_iff_isRegular`: **Theorem 3.6 (Thatcher–Wright / Doner)** — a
  language of finite ranked trees is MSO-definable if and only if it is regular
  [Thomas, Vol. III, Ch. 7, §3.2, p. 402][Thomas1997], [ThatcherWright1968].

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

open Cslib.Automata.Tree Formula

section DFTA

variable {A : RankedAlphabet.{u}}

open Classical in
/-- The tree MSO sentence describing the accepting bottom-up runs of a deterministic finite tree
automaton `M : TreeAutomaton A` [Thomas, Vol. III, Ch. 7, §3.2, Theorem 3.6][Thomas1997]. -/
noncomputable def dftaSentence (M : TreeAutomaton A) : Sentence A :=
  let X : M.State → Fin (Fintype.card M.State) := Fintype.equivFin M.State
  let trans : Formula A 1 (Fintype.card M.State) :=
    Formula.iInf Finset.univ fun f : A.Symbol =>
      Formula.iInf Finset.univ fun qs : Fin (A.rank f) → M.State =>
        imp (symbol f (Fin.last 0))
          (imp (Formula.iInf Finset.univ fun i : Fin (A.rank f) =>
            ex (and
              (child ⟨i.val, lt_of_lt_of_le i.isLt (A.rank_le_maxRank f)⟩
                (Fin.castSucc (Fin.last 0)) (Fin.last 1))
              (mem (Fin.last 1) (X (qs i)))))
            (mem (Fin.last 0) (X (M.delta f qs))))
  let final : Formula A 1 (Fintype.card M.State) :=
    imp (root (Fin.last 0))
      (Formula.iInf (Finset.univ.filter (· ∉ M.accept)) fun q =>
        not (mem (Fin.last 0) (X q)))
  exSets (and (all trans) (all final))

/-- **Regular ⇒ MSO.** The sentence `dftaSentence M` defines the exact tree language of `M`
[Thomas, Vol. III, Ch. 7, §3.2, Theorem 3.6, p. 402][Thomas1997]. -/
theorem dftaSentence_language (M : TreeAutomaton A) :
    (dftaSentence M).language = M.language := by
  classical
  ext t
  rw [TreeAutomaton.mem_language_iff]
  change (dftaSentence M).Realize t Fin.elim0 Fin.elim0 ↔ M.eval t ∈ M.accept
  let X : M.State → Fin (Fintype.card M.State) := Fintype.equivFin M.State
  have hX : ∀ q₁ q₂, X q₁ = X q₂ ↔ q₁ = q₂ :=
    fun q₁ q₂ => (Fintype.equivFin M.State).apply_eq_iff_eq
  simp only [dftaSentence, realize_exSets, realize_and, realize_all, realize_iInf, realize_imp,
    realize_symbol, realize_ex, realize_child, realize_mem, realize_root, realize_not,
    Finset.mem_univ, Finset.mem_filter, true_and, true_implies, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨W, htrans, hfinal⟩
    have hrun : ∀ (n : ℕ) (x : t.Pos), (t.subtreeAt x).size = n →
        x ∈ W (X (M.eval (t.subtreeAt x))) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro x hn
        cases hs : t.subtreeAt x with
        | node f children =>
          have hlab : t.label x = f := by simp only [RTree.label, hs, RTree.rootSym_node]
          rw [TreeAutomaton.eval_node]
          refine htrans x f (fun i => M.eval (children i)) hlab fun i => ?_
          let i' : Fin (A.rank (t.label x)) := i.cast (by rw [hlab])
          refine ⟨t.childPos x i', rfl, ?_⟩
          have hsub : t.subtreeAt (t.childPos x i') = children i := by
            simpa [i'] using t.subtreeAt_childPos x hs i'
          have hlt : (t.subtreeAt (t.childPos x i')).size < n := by
            rw [← hn]
            exact t.size_subtreeAt_childPos_lt x i'
          simpa only [hsub] using ih _ hlt (t.childPos x i') rfl
    have hroot : t.rootPos ∈ W (X (M.eval t)) := by
      simpa only [RTree.subtreeAt_rootPos] using hrun t.size t.rootPos rfl
    by_contra hacc
    exact hfinal t.rootPos rfl (M.eval t) hacc hroot
  · intro hacc
    refine ⟨fun c => {x : t.Pos | X (M.eval (t.subtreeAt x)) = c}, ?_, ?_⟩
    · intro x f qs hlab hch
      cases hs : t.subtreeAt x with
      | node g children =>
        have hgf : g = f := by simpa [RTree.label, hs] using hlab
        subst hgf
        have hchildren : (fun i => M.eval (children i)) = qs := by
          ext i
          obtain ⟨y, hy, hmem⟩ := hch i
          let i' : Fin (A.rank (t.label x)) :=
            i.cast (by simp only [RTree.label, hs, RTree.rootSym_node])
          have hy_eq : y = t.childPos x i' := Subtype.ext hy
          have hsub : t.subtreeAt y = children i := by
            rw [hy_eq]
            simpa [i'] using t.subtreeAt_childPos x hs i'
          rw [← hsub]
          exact (hX _ _).mp hmem
        change X (M.eval (t.subtreeAt x)) = X (M.delta g qs)
        rw [hs, TreeAutomaton.eval_node, hchildren]
    · intro x hx q hq hmem
      subst hx
      change X (M.eval (t.subtreeAt t.rootPos)) = X q at hmem
      rw [RTree.subtreeAt_rootPos] at hmem
      exact hq ((hX _ _).mp hmem ▸ hacc)

end DFTA

/-- **Regular ⇒ MSO.** Every regular ranked-tree language is MSO-definable
[Thomas, Vol. III, Ch. 7, §3.2, Theorem 3.6, p. 402][Thomas1997], [ThatcherWright1968]. -/
theorem definable_of_isRegular {A : RankedAlphabet.{u}} {L : Set (RTree A)} (h : IsRegular L) :
    Definable L := by
  obtain ⟨M, rfl⟩ := h
  exact ⟨dftaSentence M, dftaSentence_language M⟩

/-- **Finite ranked-tree automata ↔ MSO (Thatcher–Wright / Doner theorem)**
[Thomas, Vol. III, Ch. 7, §3.2, Theorem 3.6, p. 402][Thomas1997], [ThatcherWright1968],
[ComonEtAl2008]: over any finite ranked alphabet `A`, a tree language `L : Set (RTree A)` is
definable by an MSO sentence iff it is recognized by a finite bottom-up tree automaton. -/
theorem definable_iff_isRegular {A : RankedAlphabet.{u}} {L : Set (RTree A)} :
    Definable L ↔ IsRegular L :=
  ⟨Definable.isRegular, definable_of_isRegular⟩

/-! ### Non-vacuity and boundary witnesses -/

/-- Non-vacuity, child-order asymmetry, and `isPrefix` witness: on the ranked alphabet `{0, 1, 2}`
(constants `0 = false`, `1 = true` of rank `0`; implication `2` of rank `2`), `imp ff tt`
evaluates to `true` (accepted by `dftaSentence`), whereas `imp tt ff` evaluates to `false`
(rejected), confirming `child 0` vs `child 1` order sensitivity; furthermore, the root is a prefix
of its right child while the left child is not a prefix of the right child. -/
private example :
    let A : RankedAlphabet.{0} := ⟨Fin 3, fun s => if s = 2 then 2 else 0⟩
    let M : TreeAutomaton A :=
      { State := Bool
        delta := fun s q =>
          if h : s = 2 then !q ⟨0, by simp [A, h]⟩ || q ⟨1, by simp [A, h]⟩ else s == 1
        accept := {true} }
    let tAccept : RTree A :=
      .node (2 : Fin 3) ![.node (0 : Fin 3) Fin.elim0, .node (1 : Fin 3) Fin.elim0]
    let tReject : RTree A :=
      .node (2 : Fin 3) ![.node (1 : Fin 3) Fin.elim0, .node (0 : Fin 3) Fin.elim0]
    tAccept ∈ (dftaSentence M).language ∧
      tReject ∉ (dftaSentence M).language ∧
      (Formula.isPrefix (A := A) (m := 2) (n := 0) 0 1).Realize tAccept
        ![tAccept.rootPos, ⟨[1], rfl⟩] Fin.elim0 ∧
      ¬ (Formula.isPrefix (A := A) (m := 2) (n := 0) 0 1).Realize tAccept
        ![⟨[0], rfl⟩, ⟨[1], rfl⟩] Fin.elim0 := by
  intro A M tAccept tReject
  rw [dftaSentence_language]
  simp only [TreeAutomaton.mem_language_iff, M, Finset.mem_singleton, Formula.realize_isPrefix,
    Matrix.cons_val_zero, Matrix.cons_val_one, RTree.val_rootPos, List.nil_prefix, true_and]
  decide

/-- Degenerate `maxRank = 0` boundary witness: over a purely nullary ranked alphabet, single-node
languages are both regular and MSO-definable via `definable_iff_isRegular`. -/
private example :
    let A : RankedAlphabet.{0} := ⟨Bool, fun _ => 0⟩
    Definable ({t : RTree A | t.rootSym = true} : Set (RTree A)) ∧
      A.maxRank = 0 := by
  refine ⟨definable_iff_isRegular.mpr ⟨⟨Bool, fun b _ => b, {true}⟩, ?_⟩, ?_⟩
  · ext t
    cases t with
    | node b ch =>
      simp [TreeAutomaton.mem_language_iff, TreeAutomaton.eval_node, RTree.rootSym_node]
  · simp [RankedAlphabet.maxRank]

end Cslib.Logic.TreeMSO
