/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Languages.GraphGrammars.Treewidth
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds

/-!
# Canonical Hyperedge Replacement Graph Grammars

This module formalizes two canonical hyperedge replacement (HR) context-free graph grammars from
[Engelfriet, pp. 125–213][Engelfriet1997] and [Drewes–Kreowski–Habel][DrewesKreowskiHabel1997]
over unlabeled binary edges (`binaryRank : Unit → ℕ := fun _ => 2`), together with non-vacuity,
tightness, acyclicity, and separation witnesses:

* **Series–parallel graphs (`seriesParallelGrammar`):** A 2-terminal HR grammar with three
  productions (single edge, parallel composition, and series composition). Its treewidth bound is
  `2`, so every generated simple graph has treewidth at most `2` and `K_4` is not generated.
  Conversely, it generates all path hypergraphs `pathHypergraph n` and all cycle graphs
  `SimpleGraph.cycleGraph (n + 3)`, proving that the bound `2` is tight (via
  `SimpleGraph.treewidth_cycleGraph`) and that the generated graph language is infinite.
* **Rooted trees (`treeGrammar`):** A 1-terminal HR grammar with two productions (leaf and
  branching edge). Its treewidth bound is `1`, so every generated simple graph is acyclic
  (`SimpleGraph.IsAcyclic`, via `SimpleGraph.treewidth_le_one_iff`). It generates all star
  hypergraphs `starHypergraph n` of order `n + 1`, and cannot generate any cycle
  `SimpleGraph.cycleGraph (n + 3)`, strictly separating `treeGrammar` from
  `seriesParallelGrammar`.

## Main definitions

* `Cslib.GraphGrammars.binaryRank`: rank function assigning arity `2` to unlabeled graph edges.
* `Cslib.GraphGrammars.seriesParallelGrammar`: 2-terminal HR grammar for series–parallel graphs.
* `Cslib.GraphGrammars.pathHypergraph`, `Cslib.GraphGrammars.cycleHypergraph`: concrete path and
  cycle hypergraphs of arbitrary size.
* `Cslib.GraphGrammars.treeGrammar`: 1-terminal HR grammar for rooted trees.
* `Cslib.GraphGrammars.starHypergraph`: concrete star hypergraphs `K_{1, n}` of arbitrary size.

## Main results

* `Cslib.GraphGrammars.seriesParallelGrammar_treewidthBound`,
  `Cslib.GraphGrammars.seriesParallelGrammar_treewidth_le`,
  `Cslib.GraphGrammars.seriesParallelGrammar_not_generates_K4`.
* `Cslib.GraphGrammars.seriesParallelGrammar_generates_pathHypergraph`,
  `Cslib.GraphGrammars.seriesParallelGrammar_generates_cycleGraph`.
* `Cslib.GraphGrammars.treeGrammar_treewidthBound`,
  `Cslib.GraphGrammars.treeGrammar_isAcyclic`,
  `Cslib.GraphGrammars.treeGrammar_generates_starHypergraph`,
  `Cslib.GraphGrammars.treeGrammar_not_generates_cycleGraph`.
-/

public section

namespace Cslib.GraphGrammars

open Hypergraph HRGrammar

/-- Rank function for unlabeled binary graph edges (`T = Unit`, every edge has arity `2`). -/
abbrev binaryRank : Unit → ℕ := fun _ => 2

/-! ### Series–Parallel Graph Grammar -/

/-- Nonterminal rank function for `seriesParallelGrammar`: one 2-terminal nonterminal. -/
abbrev spNtRank : Unit → ℕ := fun _ => 2

/-- Combined symbol rank function for `seriesParallelGrammar`. -/
abbrev spSymRank : Symbol Unit Unit → ℕ := symbolRank binaryRank spNtRank

/-- Single terminal edge `•——•` between external nodes `0` and `1`. -/
def spEdgeRhs : Hypergraph spSymRank 2 where
  V := Fin 2
  E := Unit
  label _ := Symbol.terminal ()
  att _ := [0, 1]
  length_att _ := rfl
  ext := Function.Embedding.refl _

/-- Parallel composition `S ∥ S` of two nonterminal edges between external nodes `0` and `1`. -/
def spParallelRhs : Hypergraph spSymRank 2 where
  V := Fin 2
  E := Bool
  label _ := Symbol.nonterminal ()
  att _ := [0, 1]
  length_att _ := rfl
  ext := Function.Embedding.refl _

/-- Series composition `S ; S` joining external nodes `0` and `2` through internal vertex `1`. -/
def spSeriesRhs : Hypergraph spSymRank 2 where
  V := Fin 3
  E := Bool
  label _ := Symbol.nonterminal ()
  att
    | false => [0, 1]
    | true => [1, 2]
  length_att
    | false => rfl
    | true => rfl
  ext :=
    { toFun := fun i => if i = 0 then 0 else 2
      inj' := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all }

/-- The canonical 2-terminal HR grammar generating series–parallel graphs:
`S → •——• | S ∥ S | S ; S`. -/
@[expose] def seriesParallelGrammar : HRGrammar binaryRank where
  NT := Unit
  ntRank := spNtRank
  initial := ()
  rules :=
    [ { lhs := (), rhs := spEdgeRhs,
        finiteV := inferInstanceAs (Finite (Fin 2)),
        finiteE := inferInstanceAs (Finite Unit) },
      { lhs := (), rhs := spParallelRhs,
        finiteV := inferInstanceAs (Finite (Fin 2)),
        finiteE := inferInstanceAs (Finite Bool) },
      { lhs := (), rhs := spSeriesRhs,
        finiteV := inferInstanceAs (Finite (Fin 3)),
        finiteE := inferInstanceAs (Finite Bool) } ]

/-- The treewidth upper bound of `seriesParallelGrammar` is `2`. -/
theorem seriesParallelGrammar_treewidthBound :
    seriesParallelGrammar.treewidthBound = 2 := by
  simp only [treewidthBound, maxRhsVerts, seriesParallelGrammar, List.foldr_cons, List.foldr_nil,
    spEdgeRhs, spParallelRhs, spSeriesRhs, Nat.card_fin]
  rfl

/-- Every simple graph generated by `seriesParallelGrammar` has treewidth at most `2`. -/
theorem seriesParallelGrammar_treewidth_le {W : Type*} {S : SimpleGraph W}
    (h : seriesParallelGrammar.GeneratesSimpleGraph S) : S.treewidth ≤ 2 :=
  (simpleGraph_treewidth_le h).trans_eq seriesParallelGrammar_treewidthBound

/-- The complete graph `K_4` is not generated by `seriesParallelGrammar`. -/
theorem seriesParallelGrammar_not_generates_K4 :
    ¬ seriesParallelGrammar.GeneratesSimpleGraph (⊤ : SimpleGraph (Fin 4)) :=
  seriesParallelGrammar.not_generatesSimpleGraph_top
    (by rw [seriesParallelGrammar_treewidthBound])

/-- Path hypergraph on `n + 2` vertices (`0, 1, …, n + 1`) with `n + 1` edges `[i, i + 1]` and
external pins `0` and `n + 1`. -/
def pathHypergraph (n : ℕ) : Hypergraph binaryRank 2 where
  V := Fin (n + 2)
  E := Fin (n + 1)
  label _ := ()
  att i := [i.castSucc, i.succ]
  length_att _ := rfl
  ext :=
    { toFun := fun j => if j = 0 then 0 else Fin.last (n + 1)
      inj' := fun i j h => by
        fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff] }

/-- Cycle hypergraph on `n + 3` vertices (`0, 1, …, n + 2`) with edges `[0, 1], …, [n + 1, n + 2]`
and closing edge `[0, n + 2]`. -/
def cycleHypergraph (n : ℕ) : Hypergraph binaryRank 2 where
  V := Fin (n + 3)
  E := Fin (n + 3)
  label _ := ()
  att i :=
    if h : i.val < n + 2 then
      [⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩]
    else
      [0, Fin.last (n + 2)]
  length_att i := by
    split_ifs <;> rfl
  ext :=
    { toFun := fun j => if j = 0 then 0 else Fin.last (n + 2)
      inj' := fun i j h => by
        fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff] }

private theorem sp_step_one {R : Hypergraph spSymRank 2}
    (hr : ∃ r ∈ seriesParallelGrammar.rules, r.rhs = R) :
    seriesParallelGrammar.Derives (handle spSymRank (Symbol.nonterminal ())) R := by
  obtain ⟨r, hmem, hrhs⟩ := hr
  have hstep : seriesParallelGrammar.DirectStep (handle spSymRank (Symbol.nonterminal ())) R :=
    ⟨r, hmem, ⟨handleEdge spSymRank (Symbol.nonterminal ()), (), rfl⟩, rfl,
      ⟨hrhs ▸ (replaceHandleLeftIso (Symbol.nonterminal ()) r.rhs).symm⟩⟩
  exact Derives.single hstep

/-- Sentential hypergraph with vertices `0, 1, 2`, nonterminal edge `false : [0, 1]`, and
terminal edge `true : [1, 2]`. -/
private abbrev spStepRhs : Hypergraph spSymRank 2 where
  V := Fin 3
  E := Bool
  label
    | false => Symbol.nonterminal ()
    | true => Symbol.terminal ()
  att
    | false => [0, 1]
    | true => [1, 2]
  length_att
    | false => rfl
    | true => rfl
  ext := spSeriesRhs.ext

/-- Sentential hypergraph with vertices `0, 1`, nonterminal edge `false : [0, 1]`, and
terminal edge `true : [0, 1]`. -/
private abbrev spCloseRhs : Hypergraph spSymRank 2 where
  V := Fin 2
  E := Bool
  label
    | false => Symbol.nonterminal ()
    | true => Symbol.terminal ()
  att _ := [0, 1]
  length_att
    | false => rfl
    | true => rfl
  ext := Function.Embedding.refl _

private theorem spEdgeRhs_internal_empty : IsEmpty spEdgeRhs.Internal :=
  ⟨fun ⟨v, hv⟩ => hv ⟨(v : Fin 2), rfl⟩⟩

private theorem sp_derives_spStepRhs :
    seriesParallelGrammar.Derives (handle spSymRank (Symbol.nonterminal ())) spStepRhs := by
  have h1 : seriesParallelGrammar.Derives (handle spSymRank (Symbol.nonterminal ())) spSeriesRhs :=
    sp_step_one ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
  have h2 : seriesParallelGrammar.DirectStep spSeriesRhs
      (spSeriesRhs.replace (true : spSeriesRhs.E) spEdgeRhs) :=
    ⟨_, List.mem_cons_self, ⟨(true : spSeriesRhs.E), (), rfl⟩, rfl, ⟨Iso.refl _⟩⟩
  have hiso : spSeriesRhs.replace (true : spSeriesRhs.E) spEdgeRhs ≃ₕ spStepRhs :=
    { vertexEquiv :=
        { toFun := fun
            | .inl v => v
            | .inr u => spEdgeRhs_internal_empty.elim u
          invFun := Sum.inl
          left_inv := fun
            | .inl _ => rfl
            | .inr u => spEdgeRhs_internal_empty.elim u
          right_inv _ := rfl }
      edgeEquiv :=
        { toFun := fun
            | .inl _ => false
            | .inr _ => true
          invFun := fun
            | false => .inl ⟨false, Bool.false_ne_true⟩
            | true => .inr ()
          left_inv := fun
            | .inl ⟨false, _⟩ => rfl
            | .inl ⟨true, h⟩ => absurd rfl h
            | .inr () => rfl
          right_inv := fun
            | false => rfl
            | true => rfl }
      map_label := fun
        | .inl ⟨false, _⟩ => rfl
        | .inl ⟨true, h⟩ => absurd rfl h
        | .inr () => rfl
      map_att := fun
        | .inl ⟨false, _⟩ => rfl
        | .inl ⟨true, h⟩ => absurd rfl h
        | .inr () => by
          have hg0 : spSeriesRhs.glueMap (true : spSeriesRhs.E) spEdgeRhs (0 : Fin 2) =
              Sum.inl (1 : Fin 3) :=
            spSeriesRhs.glueMap_ext (true : spSeriesRhs.E) spEdgeRhs (0 : Fin 2)
          have hg1 : spSeriesRhs.glueMap (true : spSeriesRhs.E) spEdgeRhs (1 : Fin 2) =
              Sum.inl (2 : Fin 3) :=
            spSeriesRhs.glueMap_ext (true : spSeriesRhs.E) spEdgeRhs (1 : Fin 2)
          change [(1 : Fin 3), 2] =
            ([spSeriesRhs.glueMap (true : spSeriesRhs.E) spEdgeRhs (0 : Fin 2),
              spSeriesRhs.glueMap (true : spSeriesRhs.E) spEdgeRhs (1 : Fin 2)]).map _
          rw [hg0, hg1]
          rfl
      map_ext _ := rfl }
  exact h1.trans ((Derives.single h2).iso_right hiso)

private theorem sp_derives_spCloseRhs :
    seriesParallelGrammar.Derives (handle spSymRank (Symbol.nonterminal ())) spCloseRhs := by
  have h1 : seriesParallelGrammar.Derives (handle spSymRank (Symbol.nonterminal ()))
      spParallelRhs :=
    sp_step_one ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  have h2 : seriesParallelGrammar.DirectStep spParallelRhs
      (spParallelRhs.replace (true : spParallelRhs.E) spEdgeRhs) :=
    ⟨_, List.mem_cons_self, ⟨(true : spParallelRhs.E), (), rfl⟩, rfl, ⟨Iso.refl _⟩⟩
  have hiso : spParallelRhs.replace (true : spParallelRhs.E) spEdgeRhs ≃ₕ spCloseRhs :=
    { vertexEquiv :=
        { toFun := fun
            | .inl v => v
            | .inr u => spEdgeRhs_internal_empty.elim u
          invFun := Sum.inl
          left_inv := fun
            | .inl _ => rfl
            | .inr u => spEdgeRhs_internal_empty.elim u
          right_inv _ := rfl }
      edgeEquiv :=
        { toFun := fun
            | .inl _ => false
            | .inr _ => true
          invFun := fun
            | false => .inl ⟨false, Bool.false_ne_true⟩
            | true => .inr ()
          left_inv := fun
            | .inl ⟨false, _⟩ => rfl
            | .inl ⟨true, h⟩ => absurd rfl h
            | .inr () => rfl
          right_inv := fun
            | false => rfl
            | true => rfl }
      map_label := fun
        | .inl ⟨false, _⟩ => rfl
        | .inl ⟨true, h⟩ => absurd rfl h
        | .inr () => rfl
      map_att := fun
        | .inl ⟨false, _⟩ => rfl
        | .inl ⟨true, h⟩ => absurd rfl h
        | .inr () => by
          have hg0 : spParallelRhs.glueMap (true : spParallelRhs.E) spEdgeRhs (0 : Fin 2) =
              Sum.inl (0 : Fin 2) :=
            spParallelRhs.glueMap_ext (true : spParallelRhs.E) spEdgeRhs (0 : Fin 2)
          have hg1 : spParallelRhs.glueMap (true : spParallelRhs.E) spEdgeRhs (1 : Fin 2) =
              Sum.inl (1 : Fin 2) :=
            spParallelRhs.glueMap_ext (true : spParallelRhs.E) spEdgeRhs (1 : Fin 2)
          change [(0 : Fin 2), 1] =
            ([spParallelRhs.glueMap (true : spParallelRhs.E) spEdgeRhs (0 : Fin 2),
              spParallelRhs.glueMap (true : spParallelRhs.E) spEdgeRhs (1 : Fin 2)]).map _
          rw [hg0, hg1]
          rfl
      map_ext _ := rfl }
  exact h1.trans ((Derives.single h2).iso_right hiso)

private theorem mem_range_pathExt_iff (n : ℕ) (v : (pathHypergraph n).V) :
    v ∈ Set.range (pathHypergraph n).ext ↔ (v : Fin (n + 2)).val = 0 ∨
      (v : Fin (n + 2)).val = n + 1 := by
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · left; rfl
    · right; rfl
  · rintro (h0 | hl)
    · exact ⟨0, Fin.ext h0.symm⟩
    · exact ⟨1, Fin.ext hl.symm⟩

private def boolNeFalseSumFinEquiv (m : ℕ) :
    { b : Bool // b ≠ false } ⊕ Fin m ≃ Fin (m + 1) where
  toFun
    | .inl _ => Fin.last m
    | .inr i => i.castSucc
  invFun i :=
    if h : i.val < m then .inr ⟨i.val, h⟩ else .inl ⟨true, Bool.false_ne_true.symm⟩
  left_inv
    | .inl ⟨false, h⟩ => absurd rfl h
    | .inl ⟨true, _⟩ => by simp
    | .inr i => by simp [i.isLt]
  right_inv i := by
    dsimp only
    split_ifs with h
    · exact Fin.ext rfl
    · exact Fin.ext (by simp; omega)

private noncomputable def spStep_replace_path_iso (n : ℕ) :
    spStepRhs.replace false ((pathHypergraph n).ofTerminal spNtRank) ≃ₕ
      (pathHypergraph (n + 1)).ofTerminal spNtRank :=
  let P := (pathHypergraph n).ofTerminal spNtRank
  let toV : Fin 3 ⊕ P.Internal → Fin (n + 3)
    | .inl i =>
      if i = 0 then 0 else if i = 1 then ⟨n + 1, by omega⟩ else Fin.last (n + 2)
    | .inr u => ⟨(u.val : Fin (n + 2)).val, by omega⟩
  let invV : Fin (n + 3) → Fin 3 ⊕ P.Internal := fun k =>
    if h0 : k.val = 0 then .inl 0
    else if h1 : k.val = n + 1 then .inl 1
    else if h2 : k.val = n + 2 then .inl 2
    else .inr ⟨(⟨k.val, by omega⟩ : Fin (n + 2)), fun hmem => by
      have h := (mem_range_pathExt_iff n (⟨k.val, by omega⟩ : Fin (n + 2))).mp hmem
      dsimp only at h
      omega⟩
  have hglue : ∀ v : Fin (n + 2),
      toV (spStepRhs.glueMap false P v) = ⟨v.val, by omega⟩ := fun v => by
    by_cases h : (v : P.V) ∈ Set.range P.ext
    · rcases (mem_range_pathExt_iff n v).mp h with hv0 | hvl
      · have hg : spStepRhs.glueMap false P v = Sum.inl (0 : Fin 3) := by
          have hv : (v : P.V) = P.ext (0 : Fin 2) := Fin.ext hv0
          rw [hv]
          exact spStepRhs.glueMap_ext false P (0 : Fin 2)
        rw [hg]
        exact Fin.ext hv0.symm
      · have hg : spStepRhs.glueMap false P v = Sum.inl (1 : Fin 3) := by
          have hv : (v : P.V) = P.ext (1 : Fin 2) := Fin.ext hvl
          rw [hv]
          exact spStepRhs.glueMap_ext false P (1 : Fin 2)
        rw [hg]
        exact Fin.ext hvl.symm
    · rw [spStepRhs.glueMap_internal false P ⟨v, h⟩]
  { vertexEquiv :=
      { toFun := toV
        invFun := invV
        left_inv := fun
          | .inl i => by
            fin_cases i
            · simp [toV, invV]; rfl
            · simp [toV, invV]; rfl
            · simp [toV, invV]; rfl
          | .inr ⟨u, hu⟩ => by
            have h0 : (u : Fin (n + 2)).val ≠ 0 :=
              fun h => hu ((mem_range_pathExt_iff n u).mpr (Or.inl h))
            have h1 : (u : Fin (n + 2)).val ≠ n + 1 :=
              fun h => hu ((mem_range_pathExt_iff n u).mpr (Or.inr h))
            have hlt : (u : Fin (n + 2)).val < n + 2 := (u : Fin (n + 2)).isLt
            have h2 : (u : Fin (n + 2)).val ≠ n + 2 := by omega
            dsimp only [toV, invV]
            simp only [h0, h1, h2, ↓reduceDIte]
            rfl
        right_inv k := by
          dsimp only [invV]
          split_ifs with h0 h1 h2
          · exact Fin.ext h0.symm
          · exact Fin.ext h1.symm
          · exact Fin.ext h2.symm
          · rfl }
    edgeEquiv := boolNeFalseSumFinEquiv (n + 1)
    map_label := fun
      | .inl ⟨false, h⟩ => absurd rfl h
      | .inl ⟨true, _⟩ => rfl
      | .inr _ => rfl
    map_att := fun
      | .inl ⟨false, h⟩ => absurd rfl h
      | .inl ⟨true, _⟩ => by
        change [⟨n + 1, by omega⟩, Fin.last (n + 2)] =
          ([Sum.inl (1 : Fin 3), Sum.inl (2 : Fin 3)] : List (Fin 3 ⊕ P.Internal)).map toV
        rfl
      | .inr i => by
        let i' : Fin (n + 1) := i
        change [i'.castSucc.castSucc, i'.castSucc.succ] =
          [toV (spStepRhs.glueMap false P i'.castSucc),
            toV (spStepRhs.glueMap false P i'.succ)]
        exact congrArg₂ List.cons (hglue i'.castSucc).symm
          (congrArg₂ List.cons (hglue i'.succ).symm rfl)
    map_ext j := by
      fin_cases j <;> rfl }

/-- `seriesParallelGrammar` generates the path hypergraph `pathHypergraph n` for every `n : ℕ`. -/
theorem seriesParallelGrammar_generates_pathHypergraph (n : ℕ) :
    seriesParallelGrammar.Generates (pathHypergraph n) := by
  induction n with
  | zero =>
    have h1 : seriesParallelGrammar.Derives (handle spSymRank (Symbol.nonterminal ())) spEdgeRhs :=
      sp_step_one ⟨_, List.mem_cons_self, rfl⟩
    refine h1.iso_right
      { vertexEquiv := Equiv.refl (Fin 2)
        edgeEquiv :=
          { toFun := fun _ => (0 : Fin 1)
            invFun := fun _ => ()
            left_inv := fun _ => rfl
            right_inv := fun i => (Fin.eq_zero (i : Fin 1)).symm }
        map_label _ := rfl
        map_att _ := rfl
        map_ext j := by fin_cases j <;> rfl }
  | succ n ih =>
    exact Generates.of_replace_context sp_derives_spStepRhs false rfl ih
      (spStep_replace_path_iso n)

private noncomputable def spClose_replace_path_iso (n : ℕ) :
    spCloseRhs.replace false ((pathHypergraph (n + 1)).ofTerminal spNtRank) ≃ₕ
      (cycleHypergraph n).ofTerminal spNtRank :=
  let P := (pathHypergraph (n + 1)).ofTerminal spNtRank
  let toV : Fin 2 ⊕ P.Internal → Fin (n + 3)
    | .inl i => if i = 0 then 0 else Fin.last (n + 2)
    | .inr u => (u.val : Fin (n + 3))
  let invV : Fin (n + 3) → Fin 2 ⊕ P.Internal := fun k =>
    if h0 : k.val = 0 then .inl 0
    else if h1 : k.val = n + 2 then .inl 1
    else .inr ⟨k, fun hmem => by
      have h := (mem_range_pathExt_iff (n + 1) k).mp hmem
      omega⟩
  have hglue : ∀ v : Fin (n + 3),
      toV (spCloseRhs.glueMap false P v) = v := fun v => by
    by_cases h : (v : P.V) ∈ Set.range P.ext
    · rcases (mem_range_pathExt_iff (n + 1) v).mp h with hv0 | hvl
      · have hg : spCloseRhs.glueMap false P v = Sum.inl (0 : Fin 2) := by
          have hv : (v : P.V) = P.ext (0 : Fin 2) := Fin.ext hv0
          rw [hv]
          exact spCloseRhs.glueMap_ext false P (0 : Fin 2)
        rw [hg]
        exact Fin.ext hv0.symm
      · have hg : spCloseRhs.glueMap false P v = Sum.inl (1 : Fin 2) := by
          have hv : (v : P.V) = P.ext (1 : Fin 2) := Fin.ext hvl
          rw [hv]
          exact spCloseRhs.glueMap_ext false P (1 : Fin 2)
        rw [hg]
        exact Fin.ext hvl.symm
    · rw [spCloseRhs.glueMap_internal false P ⟨v, h⟩]
  { vertexEquiv :=
      { toFun := toV
        invFun := invV
        left_inv := fun
          | .inl i => by
            fin_cases i
            · simp [toV, invV]; rfl
            · simp [toV, invV]; rfl
          | .inr ⟨u, hu⟩ => by
            have h0 : (u : Fin (n + 3)).val ≠ 0 :=
              fun h => hu ((mem_range_pathExt_iff (n + 1) u).mpr (Or.inl h))
            have h1 : (u : Fin (n + 3)).val ≠ n + 2 :=
              fun h => hu ((mem_range_pathExt_iff (n + 1) u).mpr (Or.inr h))
            dsimp only [toV, invV]
            simp only [h0, h1, ↓reduceDIte]
            rfl
        right_inv k := by
          dsimp only [invV]
          split_ifs with h0 h1
          · exact Fin.ext h0.symm
          · exact Fin.ext h1.symm
          · rfl }
    edgeEquiv := boolNeFalseSumFinEquiv (n + 2)
    map_label := fun
      | .inl ⟨false, h⟩ => absurd rfl h
      | .inl ⟨true, _⟩ => rfl
      | .inr _ => rfl
    map_att := fun
      | .inl ⟨false, h⟩ => absurd rfl h
      | .inl ⟨true, _⟩ => by
        change (if h : (Fin.last (n + 2)).val < n + 2 then _ else [0, Fin.last (n + 2)]) =
          ([Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)] : List (Fin 2 ⊕ P.Internal)).map toV
        simp [toV]
      | .inr i => by
        let i' : Fin (n + 2) := i
        change (if h : i'.castSucc.val < n + 2 then _ else _) =
          [toV (spCloseRhs.glueMap false P i'.castSucc),
            toV (spCloseRhs.glueMap false P i'.succ)]
        split_ifs with h
        · exact congrArg₂ List.cons (hglue i'.castSucc).symm
            (congrArg₂ List.cons (hglue i'.succ).symm rfl)
        · exact absurd i'.isLt h
    map_ext j := by
      fin_cases j <;> rfl }

/-- `seriesParallelGrammar` generates the cycle hypergraph `cycleHypergraph n` for every `n : ℕ`. -/
theorem seriesParallelGrammar_generates_cycleHypergraph (n : ℕ) :
    seriesParallelGrammar.Generates (cycleHypergraph n) :=
  Generates.of_replace_context sp_derives_spCloseRhs false rfl
    (seriesParallelGrammar_generates_pathHypergraph (n + 1)) (spClose_replace_path_iso n)

private theorem mem_cycleHypergraph_att (n : ℕ) (i : Fin (n + 3)) (w : Fin (n + 3)) :
    w ∈ (cycleHypergraph n).att i ↔
      if i.val < n + 2 then w.val = i.val ∨ w.val = i.val + 1
      else w.val = 0 ∨ w.val = n + 2 := by
  change w ∈ (if h : i.val < n + 2 then [⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩]
    else [0, Fin.last (n + 2)]) ↔ _
  split_ifs with h
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, Fin.val_zero, Fin.val_last]

private theorem cycleHypergraph_primalIso (n : ℕ) :
    Nonempty ((cycleHypergraph n).primalGraph ≃g SimpleGraph.cycleGraph (n + 3)) := by
  refine ⟨⟨Equiv.refl (Fin (n + 3)), ?_⟩⟩
  intro u v
  let u' : Fin (n + 3) := u
  let v' : Fin (n + 3) := v
  have hkey : ∀ a b : Fin (n + 3),
      (a - b).val = 1 ↔ a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val = n + 2) := fun a b => by
    rcases le_or_gt b a with hab | hab
    · rw [Fin.sub_val_of_le hab]
      omega
    · rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega : n + 3 - b.val + a.val < n + 3)]
      omega
  change (SimpleGraph.cycleGraph (n + 3)).Adj u' v' ↔
    u' ≠ v' ∧ ∃ i : Fin (n + 3), u' ∈ (cycleHypergraph n).att i ∧ v' ∈ (cycleHypergraph n).att i
  rw [SimpleGraph.cycleGraph_adj', hkey, hkey]
  constructor
  · rintro ((h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩))
    · refine ⟨fun heq => by omega, ⟨v'.val, by omega⟩, ?_, ?_⟩
      · rw [mem_cycleHypergraph_att]
        simp [show v'.val < n + 2 by omega, h]
      · rw [mem_cycleHypergraph_att]
        simp [show v'.val < n + 2 by omega]
    · refine ⟨fun heq => by omega, Fin.last (n + 2), ?_, ?_⟩
      · rw [mem_cycleHypergraph_att]
        simp [h1]
      · rw [mem_cycleHypergraph_att]
        simp [h2]
    · refine ⟨fun heq => by omega, ⟨u'.val, by omega⟩, ?_, ?_⟩
      · rw [mem_cycleHypergraph_att]
        simp [show u'.val < n + 2 by omega]
      · rw [mem_cycleHypergraph_att]
        simp [show u'.val < n + 2 by omega, h]
    · refine ⟨fun heq => by omega, Fin.last (n + 2), ?_, ?_⟩
      · rw [mem_cycleHypergraph_att]
        simp [h2]
      · rw [mem_cycleHypergraph_att]
        simp [h1]
  · rintro ⟨hne, i, hu, hv⟩
    rw [mem_cycleHypergraph_att] at hu hv
    have hne' : u'.val ≠ v'.val := fun heq => hne (Fin.ext heq)
    split_ifs at hu hv with h <;> omega

/-- **`seriesParallelGrammar` generates every cycle graph `C_{n + 3}`**, demonstrating that the
generated language is infinite and that `seriesParallelGrammar_treewidthBound = 2` is tight. -/
theorem seriesParallelGrammar_generates_cycleGraph (n : ℕ) :
    seriesParallelGrammar.GeneratesSimpleGraph (SimpleGraph.cycleGraph (n + 3)) :=
  ⟨cycleHypergraph n, seriesParallelGrammar_generates_cycleHypergraph n,
    cycleHypergraph_primalIso n⟩

/-- Tightness witness for `seriesParallelGrammar`: the triangle `C_3` is generated and attains
treewidth `2`. -/
theorem seriesParallelGrammar_treewidth_tight :
    seriesParallelGrammar.GeneratesSimpleGraph (SimpleGraph.cycleGraph 3) ∧
      (SimpleGraph.cycleGraph 3).treewidth = 2 :=
  ⟨seriesParallelGrammar_generates_cycleGraph 0, SimpleGraph.treewidth_cycleGraph 0⟩

/-! ### Rooted-Tree Graph Grammar -/

/-- Nonterminal rank function for `treeGrammar`: one 1-terminal nonterminal (the root pin). -/
abbrev treeNtRank : Unit → ℕ := fun _ => 1

/-- Combined symbol rank function for `treeGrammar`. -/
abbrev treeSymRank : Symbol Unit Unit → ℕ := symbolRank binaryRank treeNtRank

/-- Leaf production `T → •`: single external root vertex, no edges. -/
def treeLeafRhs : Hypergraph treeSymRank 1 where
  V := Fin 1
  E := Empty
  label := Empty.elim
  att := Empty.elim
  length_att e := Empty.elim e
  ext := Function.Embedding.refl _

/-- Branching production `T → •——•` with a new child vertex `1`, terminal edge `[0, 1]`, and
recursive nonterminal edges at both root `0` and child `1`. -/
def treeBranchRhs : Hypergraph treeSymRank 1 where
  V := Fin 2
  E := Fin 3
  label
    | 0 => Symbol.nonterminal ()
    | 1 => Symbol.terminal ()
    | 2 => Symbol.nonterminal ()
  att
    | 0 => [0]
    | 1 => [0, 1]
    | 2 => [1]
  length_att
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  ext :=
    { toFun := fun _ => 0
      inj' := fun i j _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm }

/-- Canonical 1-terminal HR grammar generating rooted trees (treewidth `1`). -/
@[expose] def treeGrammar : HRGrammar binaryRank where
  NT := Unit
  ntRank := treeNtRank
  initial := ()
  rules :=
    [ { lhs := (), rhs := treeLeafRhs,
        finiteV := inferInstanceAs (Finite (Fin 1)),
        finiteE := inferInstanceAs (Finite Empty) },
      { lhs := (), rhs := treeBranchRhs,
        finiteV := inferInstanceAs (Finite (Fin 2)),
        finiteE := inferInstanceAs (Finite (Fin 3)) } ]

/-- The treewidth upper bound of `treeGrammar` is `1`. -/
theorem treeGrammar_treewidthBound : treeGrammar.treewidthBound = 1 := by
  simp only [treewidthBound, maxRhsVerts, treeGrammar, List.foldr_cons, List.foldr_nil,
    treeLeafRhs, treeBranchRhs, Nat.card_fin]
  rfl

/-- Every simple graph generated by `treeGrammar` is acyclic (`SimpleGraph.IsAcyclic`). -/
theorem treeGrammar_isAcyclic {W : Type*} {S : SimpleGraph W}
    (h : treeGrammar.GeneratesSimpleGraph S) : S.IsAcyclic := by
  have := h.finite
  exact SimpleGraph.treewidth_le_one_iff.mp
    ((simpleGraph_treewidth_le h).trans_eq treeGrammar_treewidthBound)

/-- Separation witness: `treeGrammar` generates no cycle graph `C_{n + 3}`, whereas
`seriesParallelGrammar` generates all of them. -/
theorem treeGrammar_not_generates_cycleGraph (n : ℕ) :
    ¬ treeGrammar.GeneratesSimpleGraph (SimpleGraph.cycleGraph (n + 3)) := by
  intro h
  have htw := (simpleGraph_treewidth_le h).trans_eq treeGrammar_treewidthBound
  rw [SimpleGraph.treewidth_cycleGraph] at htw
  omega

/-- Star hypergraph `K_{1, n}` on `n + 1` vertices (`0` center, `1, …, n` leaves) with external
pin `0`. -/
def starHypergraph (n : ℕ) : Hypergraph binaryRank 1 where
  V := Fin (n + 1)
  E := Fin n
  label _ := ()
  att i := [0, i.succ]
  length_att _ := rfl
  ext :=
    { toFun := fun _ => 0
      inj' := fun i j _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm }

private abbrev treeStepRhs : Hypergraph treeSymRank 1 where
  V := Fin 2
  E := Bool
  label
    | false => Symbol.nonterminal ()
    | true => Symbol.terminal ()
  att
    | false => [0]
    | true => [0, 1]
  length_att
    | false => rfl
    | true => rfl
  ext := treeBranchRhs.ext

private theorem treeLeafRhs_internal_empty : IsEmpty treeLeafRhs.Internal :=
  ⟨fun ⟨v, hv⟩ => hv ⟨(v : Fin 1), rfl⟩⟩

private theorem tree_derives_treeStepRhs :
    treeGrammar.Derives (handle treeSymRank (Symbol.nonterminal ())) treeStepRhs := by
  have h1 : treeGrammar.DirectStep (handle treeSymRank (Symbol.nonterminal ())) treeBranchRhs :=
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
      ⟨handleEdge treeSymRank (Symbol.nonterminal ()), (), rfl⟩, rfl,
      ⟨(replaceHandleLeftIso (Symbol.nonterminal ()) treeBranchRhs).symm⟩⟩
  have h2 : treeGrammar.DirectStep treeBranchRhs
      (treeBranchRhs.replace ((2 : Fin 3) : treeBranchRhs.E) treeLeafRhs) :=
    ⟨_, List.mem_cons_self, ⟨((2 : Fin 3) : treeBranchRhs.E), (), rfl⟩, rfl, ⟨Iso.refl _⟩⟩
  have hiso : treeBranchRhs.replace ((2 : Fin 3) : treeBranchRhs.E) treeLeafRhs ≃ₕ treeStepRhs :=
    { vertexEquiv :=
        { toFun := fun
            | .inl v => v
            | .inr u => treeLeafRhs_internal_empty.elim u
          invFun := Sum.inl
          left_inv := fun
            | .inl _ => rfl
            | .inr u => treeLeafRhs_internal_empty.elim u
          right_inv _ := rfl }
      edgeEquiv :=
        { toFun := fun
            | .inl ⟨e, _⟩ => if (e : Fin 3).val = 0 then false else true
            | .inr e => Empty.elim e
          invFun := fun
            | false => .inl ⟨((0 : Fin 3) : treeBranchRhs.E), fun h => by
                have := congrArg Fin.val (h : (0 : Fin 3) = 2); simp at this⟩
            | true => .inl ⟨((1 : Fin 3) : treeBranchRhs.E), fun h => by
                have := congrArg Fin.val (h : (1 : Fin 3) = 2); simp at this⟩
          left_inv := fun
            | .inl ⟨⟨0, _⟩, _⟩ => rfl
            | .inl ⟨⟨1, _⟩, _⟩ => rfl
            | .inl ⟨⟨2, _⟩, he⟩ => absurd rfl he
            | .inr e => Empty.elim e
          right_inv := fun
            | false => rfl
            | true => rfl }
      map_label := fun
        | .inl ⟨⟨0, _⟩, _⟩ => rfl
        | .inl ⟨⟨1, _⟩, _⟩ => rfl
        | .inl ⟨⟨2, _⟩, he⟩ => absurd rfl he
        | .inr e => Empty.elim e
      map_att := fun
        | .inl ⟨⟨0, _⟩, _⟩ => rfl
        | .inl ⟨⟨1, _⟩, _⟩ => rfl
        | .inl ⟨⟨2, _⟩, he⟩ => absurd rfl he
        | .inr e => Empty.elim e
      map_ext _ := rfl }
  exact .head h1 ((Derives.single h2).iso_right hiso)

private theorem mem_range_starExt_iff (n : ℕ) (v : (starHypergraph n).V) :
    v ∈ Set.range (starHypergraph n).ext ↔ (v : Fin (n + 1)).val = 0 := by
  constructor
  · rintro ⟨_, rfl⟩; rfl
  · intro h; exact ⟨0, Fin.ext h.symm⟩

private noncomputable def treeStep_replace_star_iso (n : ℕ) :
    treeStepRhs.replace false ((starHypergraph n).ofTerminal treeNtRank) ≃ₕ
      (starHypergraph (n + 1)).ofTerminal treeNtRank :=
  let S := (starHypergraph n).ofTerminal treeNtRank
  let toV : Fin 2 ⊕ S.Internal → Fin (n + 2)
    | .inl i => if i = 0 then 0 else Fin.last (n + 1)
    | .inr u => (u.val : Fin (n + 1)).castSucc
  let invV : Fin (n + 2) → Fin 2 ⊕ S.Internal := fun k =>
    if h0 : k.val = 0 then .inl 0
    else if h1 : k.val = n + 1 then .inl 1
    else .inr ⟨(⟨k.val, by omega⟩ : Fin (n + 1)), fun hmem => by
      have h := (mem_range_starExt_iff n (⟨k.val, by omega⟩ : Fin (n + 1))).mp hmem
      dsimp only at h
      omega⟩
  have hglue : ∀ v : Fin (n + 1),
      toV (treeStepRhs.glueMap false S v) = v.castSucc := fun v => by
    by_cases h : (v : S.V) ∈ Set.range S.ext
    · have hv0 : v.val = 0 := (mem_range_starExt_iff n v).mp h
      have hg : treeStepRhs.glueMap false S v = Sum.inl (0 : Fin 2) := by
        have hv : (v : S.V) = S.ext (0 : Fin 1) := Fin.ext hv0
        rw [hv]
        exact treeStepRhs.glueMap_ext false S (0 : Fin 1)
      rw [hg]
      exact Fin.ext hv0.symm
    · rw [treeStepRhs.glueMap_internal false S ⟨v, h⟩]
  { vertexEquiv :=
      { toFun := toV
        invFun := invV
        left_inv := fun
          | .inl i => by
            fin_cases i
            · simp [toV, invV]; rfl
            · simp [toV, invV]; rfl
          | .inr ⟨u, hu⟩ => by
            let u' : Fin (n + 1) := u
            have h0 : u'.val ≠ 0 :=
              fun h => hu ((mem_range_starExt_iff n u).mpr h)
            have h1 : u'.val ≠ n + 1 := by omega
            change invV u'.castSucc = Sum.inr ⟨u, hu⟩
            dsimp only [invV]
            simp only [Fin.val_castSucc, h0, h1, ↓reduceDIte]
            rfl
        right_inv k := by
          dsimp only [invV]
          split_ifs with h0 h1
          · exact Fin.ext h0.symm
          · exact Fin.ext h1.symm
          · rfl }
    edgeEquiv := boolNeFalseSumFinEquiv n
    map_label := fun
      | .inl ⟨false, h⟩ => absurd rfl h
      | .inl ⟨true, _⟩ => rfl
      | .inr _ => rfl
    map_att := fun
      | .inl ⟨false, h⟩ => absurd rfl h
      | .inl ⟨true, _⟩ => by
        change [0, (Fin.last n).succ] =
          ([Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)] : List (Fin 2 ⊕ S.Internal)).map toV
        rfl
      | .inr i => by
        let i' : Fin n := i
        change [0, i'.castSucc.succ] =
          [toV (treeStepRhs.glueMap false S (0 : Fin (n + 1))),
            toV (treeStepRhs.glueMap false S i'.succ)]
        exact congrArg₂ List.cons (hglue (0 : Fin (n + 1))).symm
          (congrArg₂ List.cons (hglue i'.succ).symm rfl)
    map_ext j := by
      have hj := Fin.eq_zero j
      subst hj
      rfl }

/-- `treeGrammar` generates the star hypergraph `starHypergraph n` (on `n + 1` vertices) for
every `n : ℕ`. -/
theorem treeGrammar_generates_starHypergraph (n : ℕ) :
    treeGrammar.Generates (starHypergraph n) := by
  induction n with
  | zero =>
    have hstep : treeGrammar.DirectStep (handle treeSymRank (Symbol.nonterminal ())) treeLeafRhs :=
      ⟨_, List.mem_cons_self, ⟨handleEdge treeSymRank (Symbol.nonterminal ()), (), rfl⟩, rfl,
        ⟨(replaceHandleLeftIso (Symbol.nonterminal ()) treeLeafRhs).symm⟩⟩
    exact (Derives.single hstep).iso_right
      { vertexEquiv := Equiv.refl (Fin 1)
        edgeEquiv :=
          { toFun := fun e => Empty.elim (e : Empty)
            invFun := fun i => Fin.elim0 (i : Fin 0)
            left_inv := fun e => Empty.elim (e : Empty)
            right_inv := fun i => Fin.elim0 (i : Fin 0) }
        map_label := fun e => Empty.elim (e : Empty)
        map_att := fun e => Empty.elim (e : Empty)
        map_ext j := by
          have hj := Fin.eq_zero j
          subst hj
          rfl }
  | succ n ih =>
    exact Generates.of_replace_context tree_derives_treeStepRhs false rfl ih
      (treeStep_replace_star_iso n)

end Cslib.GraphGrammars
