/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CFI.General
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.BijectiveGame
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI.LinearWidth
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI.Separator
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.PebbleGame
public import CslibFrontier.Logics.Propositional.Resolution.DecisionTreeDagObstruction
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import CslibFrontier.Logics.Propositional.Resolution.Space
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Maps
import CslibFrontier.Foundations.Data.Finset.CardCover
import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
import CslibFrontier.Logics.Propositional.Resolution.SizeWidth
import CslibFrontier.Logics.Propositional.Resolution.SpaceWidth
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Resolution width and size lower bounds for graph isomorphism

This module connects the repository's two formalized pebble-game frameworks — the finite-variable
first-order pebble games (`Cslib.Logic.FO.PebbleWinsForever` and
`Cslib.Logic.FO.BijPebbleWinsForever`) and the Atserias–Dalmau Boolean existential pebble game for
propositional resolution (`Cslib.Logic.PL.CNF.DuplicatorStrategy`, [AtseriasDalmau2008],
Definition 2 and Lemmas 2–3) — through the **color-restricted graph isomorphism CNF**
`Cslib.Logic.PL.CNF.coloredIsoCNF` ([ToranWorz2023]).

## Non-vacuity via color-restricted encoding

On uncolored `N`-vertex graphs, the totality clause `⋁_{w ∈ W} x_{v, w}` already has width `N`,
trivially forcing every resolution refutation to have width at least `N`. Restricting variables to
color-compatible pairs `(v, w)` with `colG v = colH w` yields totality and surjectivity clauses of
width at most the maximum color-class size `cMax`, while all functionality, injectivity, and
adjacency-preservation clauses are binary (`width ≤ 2`). Thus every axiom clause of
`coloredIsoCNF G H colG colH` has width at most `max 2 cMax`
(`Cslib.Logic.PL.CNF.width_le_of_mem_coloredIsoCNF`), and the formula mentions at most
`cMax * |V|` variables (`Cslib.Logic.PL.CNF.card_vars_coloredIsoCNF_le`).

For the two concrete CFI instantiations in this file:
* The discrete torus `Ω(√N)` family (`Cslib.Logic.PL.CNF.torusColoredIsoCNF_bounds`) uses
  `4`-regular torus base graphs, giving constant max color-class size `cMax ≤ 8` (axiom width
  `≤ 8`).
* The constant-degree expander `Ω(N)` linear-width / `2 ^ Ω(N)` exponential-size family
  (`Cslib.Logic.PL.CNF.exists_nonisomorphic_coloredIsoCNF_linear_width`) uses the `120`-degree
  expander base graphs of `SimpleGraph.exists_expander_haven`
  (`CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI.LinearWidth`), giving constant max
  color-class size witnessed by `cMax = 2 ^ 119` (independent of `N`).

The vertex-colored first-order graph language (`Cslib.Logic.FO.coloredGraphLanguage`,
`Cslib.Logic.FO.coloredGraphStructure`) and the fiber-preserving haven-driven bijective pebble-game
lower bound (`Cslib.Logic.FO.bijPebbleWinsForever_coloredGraph_cfiGraphOn_zero_single`) are
provided by `CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI.Separator`.

## Main definitions

* `Cslib.Logic.PL.CNF.coloredIsoTotalityClause`,
  `Cslib.Logic.PL.CNF.coloredIsoSurjectivityClause`,
  `Cslib.Logic.PL.CNF.coloredIsoPairClause`, `Cslib.Logic.PL.CNF.coloredIsoCNF`: the
  color-restricted graph isomorphism CNF formula.
* `Cslib.Logic.PL.CNF.torusColoredIsoCNF`: concrete `8`-CNF graph isomorphism formula over the
  `n × n` discrete torus CFI graphs (`cMax ≤ 8`).

## Main results

* `Cslib.Logic.PL.CNF.width_le_of_mem_coloredIsoCNF`,
  `Cslib.Logic.PL.CNF.card_vars_coloredIsoCNF_le`: explicit axiom-width and variable-count bounds.
* `Cslib.Logic.PL.CNF.satisfiable_coloredIsoCNF_iff`,
  `Cslib.Logic.PL.CNF.not_satisfiable_coloredIsoCNF_of_isEmpty`: soundness and completeness of
  `coloredIsoCNF`.
* `Cslib.Logic.PL.CNF.not_refutableInWidth_coloredIsoCNF_of_pebbleWinsForever`,
  `Cslib.Logic.PL.CNF.not_refutableInWidth_coloredIsoCNF_of_bijPebbleWinsForever`: **pebble-game
  bridge to resolution width** ([ToranWorz2023]; [AtseriasDalmau2008], Lemma 3 and Theorem 2).
* `Cslib.Logic.PL.CNF.le_clauseSpace_coloredIsoCNF_of_bijPebbleWinsForever`,
  `Cslib.Logic.PL.CNF.exp_le_size_coloredIsoCNF_of_bijPebbleWinsForever`: clause-space
  ([AtseriasDalmau2008], Theorem 3) and Ben-Sasson–Wigderson size ([BenSassonWigderson2001],
  Corollary 3.6) lower bounds from color-preserving bijective pebble strategies.
* `Cslib.Logic.PL.CNF.torusColoredIsoCNF_bounds`: **`Ω(√N)` torus resolution width and space
  lower bound** with constant max color-class size `cMax ≤ 8` (axiom width `≤ 8`).
* `Cslib.Logic.PL.CNF.exists_nonisomorphic_coloredIsoCNF_linear_width`: **expander `Ω(N)` linear
  resolution width, `Ω(N)` clause space, and `2 ^ Ω(N)` exponential resolution size lower bound**
  for bounded-width graph isomorphism formulas with constant max color-class size witnessed by
  `cMax = 2 ^ 119` ([ToranWorz2023]; [AtseriasDalmau2008], Lemma 3 and Theorem 3;
  [BenSassonWigderson2001], Corollary 3.6; [CaiFurerImmerman1992], Section 6).

## References

* [J. Torán, F. Wörz, *Number of Variables for Graph Differentiation and the Resolution of Graph
  Isomorphism Formulas*][ToranWorz2023].
* [A. Atserias, V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008], Definition 2, Lemmas 2–3, Theorems 2–3.
* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001], Corollary 3.6.
* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Section 6.
-/

public section

universe u

open FirstOrder Language Structure SimpleGraph

namespace Cslib.Logic.PL

open scoped Finset

namespace CNF

/-! ### Color-restricted graph isomorphism CNF -/

section ColoredIsoClauses

variable {V W : Type*} {C : Type u}

/-- The **totality clause** for vertex `v : V`: `⋁_{w : colH w = colG v} x_{v, w}`. -/
noncomputable def coloredIsoTotalityClause [Fintype W] [DecidableEq C]
    (colG : V → C) (colH : W → C) (v : V) :
    Clause (V × W) :=
  (Finset.univ.filter fun w : W => colH w = colG v).toList.map fun w => ((v, w), true)

/-- The **surjectivity clause** for vertex `w : W`: `⋁_{v : colG v = colH w} x_{v, w}`. -/
noncomputable def coloredIsoSurjectivityClause [Fintype V] [DecidableEq C]
    (colG : V → C) (colH : W → C) (w : W) :
    Clause (V × W) :=
  (Finset.univ.filter fun v : V => colG v = colH w).toList.map fun v => ((v, w), true)

/-- A **binary exclusion clause** `¬x_{v₁, w₁} ∨ ¬x_{v₂, w₂}` used for functionality, injectivity,
and adjacency preservation in `coloredIsoCNF`. -/
@[expose] def coloredIsoPairClause (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) : Clause (V × W) :=
  [((v₁, w₁), false), ((v₂, w₂), false)]

/-- Literals of a totality clause `coloredIsoTotalityClause colG colH v`. -/
theorem mem_coloredIsoTotalityClause [Fintype W] [DecidableEq C] {colG : V → C} {colH : W → C}
    {v : V} {l : Literal (V × W)} :
    l ∈ coloredIsoTotalityClause colG colH v ↔ ∃ w : W, colH w = colG v ∧ l = ((v, w), true) := by
  simp only [coloredIsoTotalityClause, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, eq_comm]

/-- Literals of a surjectivity clause `coloredIsoSurjectivityClause colG colH w`. -/
theorem mem_coloredIsoSurjectivityClause [Fintype V] [DecidableEq C] {colG : V → C} {colH : W → C}
    {w : W} {l : Literal (V × W)} :
    l ∈ coloredIsoSurjectivityClause colG colH w ↔
      ∃ v : V, colG v = colH w ∧ l = ((v, w), true) := by
  simp only [coloredIsoSurjectivityClause, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, eq_comm]

/-- Evaluation of a totality clause. -/
@[simp] theorem eval_coloredIsoTotalityClause [Fintype W] [DecidableEq C]
    (colG : V → C) (colH : W → C) (v : V) (σ : V × W → Bool) :
    (coloredIsoTotalityClause colG colH v).eval σ = true ↔
      ∃ w : W, colH w = colG v ∧ σ (v, w) = true := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hσ⟩
    obtain ⟨w, hw, rfl⟩ := mem_coloredIsoTotalityClause.1 hl
    exact ⟨w, hw, hσ⟩
  · rintro ⟨w, hw, hσ⟩
    exact ⟨((v, w), true), mem_coloredIsoTotalityClause.2 ⟨w, hw, rfl⟩, hσ⟩

/-- Evaluation of a surjectivity clause. -/
@[simp] theorem eval_coloredIsoSurjectivityClause [Fintype V] [DecidableEq C]
    (colG : V → C) (colH : W → C) (w : W) (σ : V × W → Bool) :
    (coloredIsoSurjectivityClause colG colH w).eval σ = true ↔
      ∃ v : V, colG v = colH w ∧ σ (v, w) = true := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hσ⟩
    obtain ⟨v, hv, rfl⟩ := mem_coloredIsoSurjectivityClause.1 hl
    exact ⟨v, hv, hσ⟩
  · rintro ⟨v, hv, hσ⟩
    exact ⟨((v, w), true), mem_coloredIsoSurjectivityClause.2 ⟨v, hv, rfl⟩, hσ⟩

/-- Evaluation of a binary exclusion clause `¬x_{v₁, w₁} ∨ ¬x_{v₂, w₂}`. -/
@[simp] theorem eval_coloredIsoPairClause (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W)
    (σ : V × W → Bool) :
    (coloredIsoPairClause v₁ w₁ v₂ w₂).eval σ = true ↔
      σ (v₁, w₁) = false ∨ σ (v₂, w₂) = false := by
  simp [coloredIsoPairClause]

/-- Width of a binary exclusion clause is at most `2`. -/
theorem width_coloredIsoPairClause_le [DecidableEq V] [DecidableEq W]
    (v₁ : V) (w₁ : W) (v₂ : V) (w₂ : W) :
    (coloredIsoPairClause v₁ w₁ v₂ w₂).width ≤ 2 :=
  (List.toFinset_card_le _).trans (by simp [coloredIsoPairClause])

end ColoredIsoClauses

section ColoredIsoCNF

variable {V W : Type*} {C : Type u}
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [DecidableEq C]

/-- The **color-restricted graph isomorphism CNF** for simple graphs `G` on `V` and `H` on `W`
with vertex colorings `colG : V → C` and `colH : W → C` ([ToranWorz2023]). Only color-compatible
variables `(v, w)` with `colG v = colH w` occur in its clauses:
1. totality `⋁_{colH w = colG v} x_{v, w}` for each `v : V`;
2. surjectivity `⋁_{colG v = colH w} x_{v, w}` for each `w : W`;
3. functionality `¬x_{v, w₁} ∨ ¬x_{v, w₂}` for `w₁ ≠ w₂` in `v`'s color class;
4. injectivity `¬x_{v₁, w} ∨ ¬x_{v₂, w}` for `v₁ ≠ v₂` in `w`'s color class;
5. adjacency preservation `¬x_{v₁, w₁} ∨ ¬x_{v₂, w₂}` whenever `colG v₁ = colH w₁`,
   `colG v₂ = colH w₂`, and `¬ (G.Adj v₁ v₂ ↔ H.Adj w₁ w₂)`. -/
noncomputable def coloredIsoCNF (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] (colG : V → C) (colH : W → C) :
    CNF (V × W) :=
  (Finset.univ : Finset V).toList.map (coloredIsoTotalityClause colG colH) ++
    (Finset.univ : Finset W).toList.map (coloredIsoSurjectivityClause colG colH) ++
    ((Finset.univ : Finset V).toList.flatMap fun v =>
      (Finset.univ.filter fun w₁ : W => colH w₁ = colG v).toList.flatMap fun w₁ =>
        (Finset.univ.filter fun w₂ : W => colH w₂ = colG v ∧ w₁ ≠ w₂).toList.map fun w₂ =>
          coloredIsoPairClause v w₁ v w₂) ++
    ((Finset.univ : Finset W).toList.flatMap fun w =>
      (Finset.univ.filter fun v₁ : V => colG v₁ = colH w).toList.flatMap fun v₁ =>
        (Finset.univ.filter fun v₂ : V => colG v₂ = colH w ∧ v₁ ≠ v₂).toList.map fun v₂ =>
          coloredIsoPairClause v₁ w v₂ w) ++
    ((Finset.univ : Finset V).toList.flatMap fun v₁ =>
      (Finset.univ.filter fun w₁ : W => colH w₁ = colG v₁).toList.flatMap fun w₁ =>
        (Finset.univ : Finset V).toList.flatMap fun v₂ =>
          (Finset.univ.filter fun w₂ : W =>
            colH w₂ = colG v₂ ∧ ¬ (G.Adj v₁ v₂ ↔ H.Adj w₁ w₂)).toList.map fun w₂ =>
              coloredIsoPairClause v₁ w₁ v₂ w₂)

/-- Membership characterization for `coloredIsoCNF`. -/
theorem mem_coloredIsoCNF {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] {colG : V → C} {colH : W → C}
    {cl : Clause (V × W)} :
    cl ∈ coloredIsoCNF G H colG colH ↔
      (∃ v : V, cl = coloredIsoTotalityClause colG colH v) ∨
      (∃ w : W, cl = coloredIsoSurjectivityClause colG colH w) ∨
      (∃ v w₁ w₂, colH w₁ = colG v ∧ colH w₂ = colG v ∧ w₁ ≠ w₂ ∧
        cl = coloredIsoPairClause v w₁ v w₂) ∨
      (∃ w v₁ v₂, colG v₁ = colH w ∧ colG v₂ = colH w ∧ v₁ ≠ v₂ ∧
        cl = coloredIsoPairClause v₁ w v₂ w) ∨
      (∃ v₁ w₁ v₂ w₂, colH w₁ = colG v₁ ∧ colH w₂ = colG v₂ ∧
        ¬ (G.Adj v₁ v₂ ↔ H.Adj w₁ w₂) ∧ cl = coloredIsoPairClause v₁ w₁ v₂ w₂) := by
  simp only [coloredIsoCNF, List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_univ, Finset.mem_filter, true_and]
  constructor
  · rintro (((((⟨v, rfl⟩ | ⟨w, rfl⟩) | ⟨v, w₁, hw₁, w₂, ⟨hw₂, hne⟩, rfl⟩) |
        ⟨w, v₁, hv₁, v₂, ⟨hv₂, hne⟩, rfl⟩) | ⟨v₁, w₁, hw₁, v₂, w₂, ⟨hw₂, hnadj⟩, rfl⟩))
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr (Or.inl ⟨w, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨v, w₁, w₂, hw₁, hw₂, hne, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w, v₁, v₂, hv₁, hv₂, hne, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v₁, w₁, v₂, w₂, hw₁, hw₂, hnadj, rfl⟩)))
  · rintro (⟨v, rfl⟩ | ⟨w, rfl⟩ | ⟨v, w₁, w₂, hw₁, hw₂, hne, rfl⟩ |
      ⟨w, v₁, v₂, hv₁, hv₂, hne, rfl⟩ | ⟨v₁, w₁, v₂, w₂, hw₁, hw₂, hnadj, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨v, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨w, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨v, w₁, hw₁, w₂, ⟨hw₂, hne⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨w, v₁, hv₁, v₂, ⟨hv₂, hne⟩, rfl⟩)
    · exact Or.inr ⟨v₁, w₁, hw₁, v₂, w₂, ⟨hw₂, hnadj⟩, rfl⟩

/-- **Explicit axiom-width bound for `coloredIsoCNF`**: when every color class of `colG` and `colH`
has size at most `cMax`, every clause of `coloredIsoCNF G H colG colH` has width at most
`max 2 cMax`. -/
theorem width_le_of_mem_coloredIsoCNF {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] {colG : V → C} {colH : W → C} {cMax : ℕ}
    (hcolG : ∀ c : C, (Finset.univ.filter fun v : V => colG v = c).card ≤ cMax)
    (hcolH : ∀ c : C, (Finset.univ.filter fun w : W => colH w = c).card ≤ cMax)
    {cl : Clause (V × W)} (hcl : cl ∈ coloredIsoCNF G H colG colH) :
    cl.width ≤ max 2 cMax := by
  rcases mem_coloredIsoCNF.1 hcl with ⟨v, rfl⟩ | ⟨w, rfl⟩ | ⟨v, w₁, w₂, -, -, -, rfl⟩ |
      ⟨w, v₁, v₂, -, -, -, rfl⟩ | ⟨v₁, w₁, v₂, w₂, -, -, -, rfl⟩
  · have hlen : (coloredIsoTotalityClause colG colH v).length ≤ cMax := by
      simpa only [coloredIsoTotalityClause, List.length_map, Finset.length_toList] using
        hcolH (colG v)
    exact ((List.toFinset_card_le _).trans hlen).trans (le_max_right 2 cMax)
  · have hlen : (coloredIsoSurjectivityClause colG colH w).length ≤ cMax := by
      simpa only [coloredIsoSurjectivityClause, List.length_map, Finset.length_toList] using
        hcolG (colH w)
    exact ((List.toFinset_card_le _).trans hlen).trans (le_max_right 2 cMax)
  · exact (width_coloredIsoPairClause_le v w₁ v w₂).trans (le_max_left 2 cMax)
  · exact (width_coloredIsoPairClause_le v₁ w v₂ w).trans (le_max_left 2 cMax)
  · exact (width_coloredIsoPairClause_le v₁ w₁ v₂ w₂).trans (le_max_left 2 cMax)

/-- Every variable occurring in `coloredIsoCNF G H colG colH` is color-compatible
(`colG p.1 = colH p.2`). -/
theorem mem_vars_coloredIsoCNF_imp {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] {colG : V → C} {colH : W → C}
    {p : V × W} (hp : p ∈ (coloredIsoCNF G H colG colH).vars) :
    colG p.1 = colH p.2 := by
  obtain ⟨cl, hcl, b, hb⟩ := CNF.mem_vars.1 hp
  rcases mem_coloredIsoCNF.1 hcl with ⟨v, rfl⟩ | ⟨w, rfl⟩ | ⟨v, w₁, w₂, hw₁, hw₂, -, rfl⟩ |
      ⟨w, v₁, v₂, hv₁, hv₂, -, rfl⟩ | ⟨v₁, w₁, v₂, w₂, hw₁, hw₂, -, rfl⟩
  · obtain ⟨w, hw, hEq⟩ := mem_coloredIsoTotalityClause.1 hb
    have hpEq : p = (v, w) := congrArg Prod.fst hEq
    rw [hpEq, hw]
  · obtain ⟨v, hv, hEq⟩ := mem_coloredIsoSurjectivityClause.1 hb
    have hpEq : p = (v, w) := congrArg Prod.fst hEq
    rw [hpEq, hv]
  · simp only [coloredIsoPairClause, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hw₁.symm, hw₂.symm]
  · simp only [coloredIsoPairClause, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hv₁, hv₂]
  · simp only [coloredIsoPairClause, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hw₁.symm, hw₂.symm]

/-- **Variable-count bound for `coloredIsoCNF`**: when every `colH` color class has size at most
`cMax`, `coloredIsoCNF G H colG colH` mentions at most `cMax * Fintype.card V` distinct
variables. -/
theorem card_vars_coloredIsoCNF_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] {colG : V → C} {colH : W → C} {cMax : ℕ}
    (hcolH : ∀ c : C, (Finset.univ.filter fun w : W => colH w = c).card ≤ cMax) :
    (coloredIsoCNF G H colG colH).vars.toFinset.card ≤ cMax * Fintype.card V :=
  (Finset.card_le_card_mul_of_forall_exists (t := (Finset.univ : Finset V))
    (fun v => (Finset.univ.filter fun w : W => colH w = colG v).image fun w => (v, w))
    (fun p hp =>
      ⟨p.1, Finset.mem_univ _, Finset.mem_image.2 ⟨p.2, Finset.mem_filter.2
        ⟨Finset.mem_univ _, (mem_vars_coloredIsoCNF_imp (List.mem_toFinset.1 hp)).symm⟩,
        Prod.eta p⟩⟩)
    fun v _ => Finset.card_image_le.trans (hcolH (colG v))).trans_eq
    (by simp [Nat.mul_comm])

/-- **Soundness and completeness of `coloredIsoCNF`**: `coloredIsoCNF G H colG colH` is satisfiable
if and only if there exists a color-preserving graph isomorphism `φ : G ≃g H`. -/
theorem satisfiable_coloredIsoCNF_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] {colG : V → C} {colH : W → C} :
    (coloredIsoCNF G H colG colH).Satisfiable ↔ ∃ φ : G ≃g H, ∀ v : V, colH (φ v) = colG v := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hclause := (CNF.eval_eq_true_iff σ _).1 hσ
    have htot : ∀ v : V, ∃ w : W, colH w = colG v ∧ σ (v, w) = true := fun v =>
      (eval_coloredIsoTotalityClause colG colH v σ).1
        (hclause _ (mem_coloredIsoCNF.2 (.inl ⟨v, rfl⟩)))
    have hsurj_raw : ∀ w : W, ∃ v : V, colG v = colH w ∧ σ (v, w) = true := fun w =>
      (eval_coloredIsoSurjectivityClause colG colH w σ).1
        (hclause _ (mem_coloredIsoCNF.2 (.inr (.inl ⟨w, rfl⟩))))
    have hfunc : ∀ v w₁ w₂, colH w₁ = colG v → colH w₂ = colG v →
        σ (v, w₁) = true → σ (v, w₂) = true → w₁ = w₂ := by
      intro v w₁ w₂ hw₁ hw₂ h₁ h₂
      by_contra hne
      have hpair := (eval_coloredIsoPairClause v w₁ v w₂ σ).1
        (hclause _ (mem_coloredIsoCNF.2 (.inr (.inr (.inl ⟨v, w₁, w₂, hw₁, hw₂, hne, rfl⟩)))))
      rw [h₁, h₂] at hpair
      simp at hpair
    have hinj_raw : ∀ w v₁ v₂, colG v₁ = colH w → colG v₂ = colH w →
        σ (v₁, w) = true → σ (v₂, w) = true → v₁ = v₂ := by
      intro w v₁ v₂ hv₁ hv₂ h₁ h₂
      by_contra hne
      have hpair := (eval_coloredIsoPairClause v₁ w v₂ w σ).1
        (hclause _ (mem_coloredIsoCNF.2
          (.inr (.inr (.inr (.inl ⟨w, v₁, v₂, hv₁, hv₂, hne, rfl⟩))))))
      rw [h₁, h₂] at hpair
      simp at hpair
    let f : V → W := fun v => (htot v).choose
    have hf_col : ∀ v : V, colH (f v) = colG v := fun v => (htot v).choose_spec.1
    have hf_true : ∀ v : V, σ (v, f v) = true := fun v => (htot v).choose_spec.2
    have hf_bij : Function.Bijective f := by
      refine ⟨fun v₁ v₂ heq => ?_, fun w => ?_⟩
      · exact hinj_raw (f v₁) v₁ v₂ (hf_col v₁).symm (heq ▸ (hf_col v₂).symm)
          (hf_true v₁) (heq ▸ hf_true v₂)
      · obtain ⟨v, hv, hσvw⟩ := hsurj_raw w
        exact ⟨v, hfunc v (f v) w (hf_col v) hv.symm (hf_true v) hσvw⟩
    refine ⟨{ toEquiv := Equiv.ofBijective f hf_bij, map_rel_iff' := fun {v₁ v₂} => ?_ }, hf_col⟩
    change H.Adj (f v₁) (f v₂) ↔ G.Adj v₁ v₂
    by_contra hne
    have hnot : ¬ (G.Adj v₁ v₂ ↔ H.Adj (f v₁) (f v₂)) := fun h => hne h.symm
    have hpair := (eval_coloredIsoPairClause v₁ (f v₁) v₂ (f v₂) σ).1
      (hclause _ (mem_coloredIsoCNF.2 (.inr (.inr (.inr (.inr
        ⟨v₁, f v₁, v₂, f v₂, hf_col v₁, hf_col v₂, hnot, rfl⟩))))))
    rw [hf_true v₁, hf_true v₂] at hpair
    simp at hpair
  · rintro ⟨φ, hφ⟩
    let σ : V × W → Bool := fun p => decide (φ p.1 = p.2)
    refine ⟨σ, (CNF.eval_eq_true_iff σ _).2 fun cl hcl => ?_⟩
    rcases mem_coloredIsoCNF.1 hcl with ⟨v, rfl⟩ | ⟨w, rfl⟩ | ⟨v, w₁, w₂, -, -, hne, rfl⟩ |
        ⟨w, v₁, v₂, -, -, hne, rfl⟩ | ⟨v₁, w₁, v₂, w₂, -, -, hnadj, rfl⟩
    · exact (eval_coloredIsoTotalityClause colG colH v σ).2 ⟨φ v, hφ v, by simp [σ]⟩
    · exact (eval_coloredIsoSurjectivityClause colG colH w σ).2
        ⟨φ.symm w, by rw [← hφ (φ.symm w), φ.apply_symm_apply], by simp [σ]⟩
    · rw [eval_coloredIsoPairClause]
      by_cases h1 : φ v = w₁
      · refine Or.inr ?_
        simp only [σ, decide_eq_false_iff_not]
        exact fun h2 => hne (h1.symm.trans h2)
      · exact Or.inl (by simp [σ, h1])
    · rw [eval_coloredIsoPairClause]
      by_cases h1 : φ v₁ = w
      · refine Or.inr ?_
        simp only [σ, decide_eq_false_iff_not]
        exact fun h2 => hne (φ.injective (h1.trans h2.symm))
      · exact Or.inl (by simp [σ, h1])
    · rw [eval_coloredIsoPairClause]
      by_cases h1 : φ v₁ = w₁
      · refine Or.inr ?_
        simp only [σ, decide_eq_false_iff_not]
        intro h2
        exact hnadj (by rw [← h1, ← h2]; exact φ.map_adj_iff.symm)
      · exact Or.inl (by simp [σ, h1])

/-- If `G` and `H` are non-isomorphic, then `coloredIsoCNF G H colG colH` is unsatisfiable for
every pair of colorings `colG`, `colH`. -/
theorem not_satisfiable_coloredIsoCNF_of_isEmpty {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (h : IsEmpty (G ≃g H))
    (colG : V → C) (colH : W → C) :
    ¬ (coloredIsoCNF G H colG colH).Satisfiable := fun hsat =>
  let ⟨φ, _⟩ := satisfiable_coloredIsoCNF_iff.1 hsat
  h.false φ

end ColoredIsoCNF

/-! ### Bridge from first-order pebble games to resolution width -/

section PebbleBridge

variable {V W : Type*} {C : Type u}
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
  {colG : V → C} {colH : W → C}

/-- Downward closure of a `k`-pebble back-and-forth invariant `I` under subsets of placed
pebbles. -/
private def pebbleDownward {k : ℕ}
    (I : Set (Fin k) → (Fin k → V) → (Fin k → W) → Prop)
    (S : Set (Fin k)) (a : Fin k → V) (b : Fin k → W) : Prop :=
  ∃ T, S ⊆ T ∧ I T a b

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
private theorem isPebbleBackAndForth_pebbleDownward (L : FirstOrder.Language)
    [L.Structure V] [L.Structure W] {k : ℕ}
    {I : Set (Fin k) → (Fin k → V) → (Fin k → W) → Prop}
    (hI : Cslib.Logic.FO.IsPebbleBackAndForth L I) :
    Cslib.Logic.FO.IsPebbleBackAndForth L (pebbleDownward I) where
  partialIsoOn := fun ⟨_, hST, hT⟩ => (hI.partialIsoOn hT).mono hST
  step := fun ⟨T, hST, hT⟩ i =>
    ⟨fun c =>
        let ⟨d, hd⟩ := hI.forth hT i c
        ⟨d, insert i T, Set.insert_subset_insert hST, hd⟩,
      fun d =>
        let ⟨c, hc⟩ := hI.back hT i d
        ⟨c, insert i T, Set.insert_subset_insert hST, hc⟩⟩

private abbrev ColoredIsoMem {k : ℕ} (J : Set (Fin k) → (Fin k → V) → (Fin k → W) → Prop)
    (σ : V × W → Bool) (d : Finset (V × W)) : Prop :=
  d.card ≤ k ∧
    ∃ (S : Finset (Fin k)) (a : Fin k → V) (b : Fin k → W),
      J (S : Set (Fin k)) a b ∧ S.card ≤ d.card ∧
        ∀ x ∈ d, (∃ i ∈ S, a i = x.1) ∧ (σ x = true ↔ ∃ i ∈ S, a i = x.1 ∧ b i = x.2)

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [DecidableEq C]
  [DecidableRel G.Adj] [DecidableRel H.Adj] in
private theorem coloredIsoDuplicator_restrict {k : ℕ}
    {J : Set (Fin k) → (Fin k → V) → (Fin k → W) → Prop}
    (hJ_mono : ∀ ⦃S₁ S₂ : Set (Fin k)⦄ ⦃a b⦄, S₁ ⊆ S₂ → J S₂ a b → J S₁ a b)
    (hJ_piso : ∀ ⦃S : Finset (Fin k)⦄ ⦃a b⦄, J (S : Set (Fin k)) a b →
      (∀ i ∈ S, colG (a i) = colH (b i)) ∧
      (∀ i ∈ S, ∀ j ∈ S, (a i = a j ↔ b i = b j) ∧ (G.Adj (a i) (a j) ↔ H.Adj (b i) (b j))))
    {σ : V × W → Bool} {d e : Finset (V × W)}
    (h : ColoredIsoMem J σ d) (hed : e ⊆ d) : ColoredIsoMem J σ e := by
  obtain ⟨hd, S, a, b, hJS, -, hcov⟩ := h
  have hcol_graph := hJ_piso hJS
  have hex : ∀ x : {x // x ∈ e}, ∃ i ∈ S, a i = x.val.1 := fun x => (hcov x.val (hed x.property)).1
  let pick : {x // x ∈ e} → Fin k := fun x => (hex x).choose
  have hpick_mem : ∀ x : {x // x ∈ e}, pick x ∈ S := fun x => (hex x).choose_spec.1
  have hpick_eq : ∀ x : {x // x ∈ e}, a (pick x) = x.val.1 := fun x => (hex x).choose_spec.2
  let S' : Finset (Fin k) := e.attach.image pick
  have hS'_sub : S' ⊆ S := fun i hi => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
    exact hpick_mem x
  have hS'_card : S'.card ≤ e.card := Finset.card_image_le.trans_eq Finset.card_attach
  refine ⟨(Finset.card_le_card hed).trans hd, S', a, b,
    hJ_mono (Finset.coe_subset.2 hS'_sub) hJS, hS'_card, fun x hx => ?_⟩
  refine ⟨⟨pick ⟨x, hx⟩, Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩,
    hpick_eq ⟨x, hx⟩⟩, ?_⟩
  rw [(hcov x (hed hx)).2]
  constructor
  · rintro ⟨i, hiS, hai, hbi⟩
    refine ⟨pick ⟨x, hx⟩, Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩,
      hpick_eq ⟨x, hx⟩, ?_⟩
    have heq_a : a (pick ⟨x, hx⟩) = a i := (hpick_eq ⟨x, hx⟩).trans hai.symm
    exact ((hcol_graph.2 (pick ⟨x, hx⟩) (hpick_mem ⟨x, hx⟩) i hiS).1.1 heq_a).trans hbi
  · rintro ⟨i, hiS', hai, hbi⟩
    exact ⟨i, hS'_sub hiS', hai, hbi⟩

omit [Fintype V] [Fintype W] [DecidableEq C] [DecidableRel G.Adj] [DecidableRel H.Adj] in
private theorem coloredIsoDuplicator_extend {k : ℕ}
    {J : Set (Fin k) → (Fin k → V) → (Fin k → W) → Prop}
    (hJ : @Cslib.Logic.FO.IsPebbleBackAndForth (Cslib.Logic.FO.coloredGraphLanguage C) V W
      (Cslib.Logic.FO.coloredGraphStructure G colG)
      (Cslib.Logic.FO.coloredGraphStructure H colH) k J)
    (hJ_piso : ∀ ⦃S : Finset (Fin k)⦄ ⦃a b⦄, J (S : Set (Fin k)) a b →
      (∀ i ∈ S, colG (a i) = colH (b i)) ∧
      (∀ i ∈ S, ∀ j ∈ S, (a i = a j ↔ b i = b j) ∧ (G.Adj (a i) (a j) ↔ H.Adj (b i) (b j))))
    {σ : V × W → Bool} {d : Finset (V × W)}
    (h : ColoredIsoMem J σ d) (hd : d.card < k) (x : V × W) :
    ∃ τ, (∀ y ∈ d, τ y = σ y) ∧ ColoredIsoMem J τ (insert x d) := by
  let _ : (Cslib.Logic.FO.coloredGraphLanguage C).Structure V :=
    Cslib.Logic.FO.coloredGraphStructure G colG
  let _ : (Cslib.Logic.FO.coloredGraphLanguage C).Structure W :=
    Cslib.Logic.FO.coloredGraphStructure H colH
  by_cases hx : x ∈ d
  · exact ⟨σ, fun _ _ => rfl, by rwa [Finset.insert_eq_of_mem hx]⟩
  · obtain ⟨-, S, a, b, hJS, hScard, hcov⟩ := h
    have hStep : ∃ (S₁ : Finset (Fin k)) (a₁ : Fin k → V) (b₁ : Fin k → W),
        J (S₁ : Set (Fin k)) a₁ b₁ ∧ S ⊆ S₁ ∧
          (∀ i ∈ S, a₁ i = a i ∧ b₁ i = b i) ∧
          S₁.card ≤ (insert x d).card ∧ (∃ i ∈ S₁, a₁ i = x.1) := by
      by_cases hpeb : ∃ i ∈ S, a i = x.1
      · exact ⟨S, a, b, hJS, Finset.Subset.rfl, fun _ _ => ⟨rfl, rfl⟩,
          hScard.trans (Finset.card_le_card (Finset.subset_insert x d)), hpeb⟩
      · have hlt : S.card < (Finset.univ : Finset (Fin k)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        obtain ⟨w', hJw'⟩ := hJ.forth hJS i₀ x.1
        refine ⟨insert i₀ S, Function.update a i₀ x.1, Function.update b i₀ w',
          by simpa only [Finset.coe_insert] using hJw', Finset.subset_insert i₀ S,
          fun i hi => ?_, ?_, ⟨i₀, Finset.mem_insert_self i₀ S, Function.update_self ..⟩⟩
        · have hne : i ≠ i₀ := fun heq => hi₀ (heq ▸ hi)
          exact ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩
        · rw [Finset.card_insert_of_notMem hi₀, Finset.card_insert_of_notMem hx]
          omega
    obtain ⟨S₁, a₁, b₁, hJS₁, hSS₁, hag, hS₁card, hxpeb⟩ := hStep
    have hcol_graph₁ := hJ_piso hJS₁
    let τ : V × W → Bool := Function.update σ x (decide (∃ i ∈ S₁, a₁ i = x.1 ∧ b₁ i = x.2))
    refine ⟨τ, fun y hy => Function.update_of_ne (by rintro rfl; exact hx hy) _ _,
      by rw [Finset.card_insert_of_notMem hx]; omega, S₁, a₁, b₁, hJS₁, hS₁card, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hyd
    · refine ⟨hxpeb, ?_⟩
      simp only [τ, Function.update_self, decide_eq_true_eq]
    · have hne : y ≠ x := fun heq => hx (heq ▸ hyd)
      obtain ⟨⟨i₀, hi₀S, hai₀⟩, hσy⟩ := hcov y hyd
      refine ⟨⟨i₀, hSS₁ hi₀S, (hag i₀ hi₀S).1.trans hai₀⟩, ?_⟩
      rw [show τ y = σ y from Function.update_of_ne hne _ _, hσy]
      constructor
      · rintro ⟨i, hiS, hai, hbi⟩
        exact ⟨i, hSS₁ hiS, (hag i hiS).1.trans hai, (hag i hiS).2.trans hbi⟩
      · rintro ⟨i, hiS₁, hai, hbi⟩
        have ha_eq : a₁ i₀ = a₁ i := ((hag i₀ hi₀S).1.trans hai₀).trans hai.symm
        have hb_eq : b₁ i₀ = b₁ i := (hcol_graph₁.2 i₀ (hSS₁ hi₀S) i hiS₁).1.1 ha_eq
        exact ⟨i₀, hi₀S, hai₀, (hag i₀ hi₀S).2.symm.trans (hb_eq.trans hbi)⟩

private theorem coloredIsoDuplicator_not_falsifies {k : ℕ}
    {J : Set (Fin k) → (Fin k → V) → (Fin k → W) → Prop}
    (hcard : ∀ c : C, (Finset.univ.filter fun v : V => colG v = c).card =
      (Finset.univ.filter fun w : W => colH w = c).card)
    (hJ_piso : ∀ ⦃S : Finset (Fin k)⦄ ⦃a b⦄, J (S : Set (Fin k)) a b →
      (∀ i ∈ S, colG (a i) = colH (b i)) ∧
      (∀ i ∈ S, ∀ j ∈ S, (a i = a j ↔ b i = b j) ∧ (G.Adj (a i) (a j) ↔ H.Adj (b i) (b j))))
    {σ : V × W → Bool} {d : Finset (V × W)}
    (h : ColoredIsoMem J σ d) {cl : Clause (V × W)}
    (hcl : cl ∈ coloredIsoCNF G H colG colH) (hf : Falsifies σ d cl) : False := by
  obtain ⟨-, S, a, b, hJS, -, hcov⟩ := h
  have hcol_graph := hJ_piso hJS
  rcases mem_coloredIsoCNF.1 hcl with ⟨v, rfl⟩ | ⟨w, rfl⟩ |
      ⟨v, w₁, w₂, -, -, hne, rfl⟩ | ⟨w, v₁, v₂, -, -, hne, rfl⟩ |
      ⟨v₁, w₁, v₂, w₂, -, -, hnadj, rfl⟩
  · have hBpos : 0 < (Finset.univ.filter fun w : W => colH w = colG v).card := by
      rw [← hcard (colG v)]
      exact Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩⟩
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.1 hBpos
    have hw₀_col : colH w₀ = colG v := (Finset.mem_filter.1 hw₀).2
    have hmem₀ : (v, w₀) ∈ d :=
      (hf ((v, w₀), true) (mem_coloredIsoTotalityClause.2 ⟨w₀, hw₀_col, rfl⟩)).1
    obtain ⟨i, hiS, hai⟩ := (hcov (v, w₀) hmem₀).1
    have hbi_col : colH (b i) = colG v := (hcol_graph.1 i hiS).symm.trans (congrArg colG hai)
    have hf_star := hf ((v, b i), true) (mem_coloredIsoTotalityClause.2 ⟨b i, hbi_col, rfl⟩)
    have htrue : σ (v, b i) = true := (hcov (v, b i) hf_star.1).2.2 ⟨i, hiS, hai, rfl⟩
    exact hf_star.2 htrue
  · let A : Finset V := Finset.univ.filter fun v : V => colG v = colH w
    let B : Finset W := Finset.univ.filter fun w' : W => colH w' = colH w
    have hAB : A.card = B.card := hcard (colH w)
    have hA_in_d : ∀ v ∈ A, (v, w) ∈ d ∧ σ (v, w) ≠ true := fun v hv =>
      hf ((v, w), true)
        (mem_coloredIsoSurjectivityClause.2 ⟨v, (Finset.mem_filter.1 hv).2, rfl⟩)
    have hA_peb : ∀ v ∈ A, ∃ i ∈ S, a i = v := fun v hv => (hcov (v, w) (hA_in_d v hv).1).1
    let g : V → W := fun v => if hv : v ∈ A then b (hA_peb v hv).choose else w
    have hg_mem : ∀ v ∈ A, g v ∈ B := fun v hv => by
      have hchoose := (hA_peb v hv).choose_spec
      simp only [g, dite_eq_left hv, B, Finset.mem_filter, Finset.mem_univ, true_and]
      calc colH (b (hA_peb v hv).choose)
          = colG (a (hA_peb v hv).choose) := (hcol_graph.1 _ hchoose.1).symm
        _ = colG v := congrArg colG hchoose.2
        _ = colH w := (Finset.mem_filter.1 hv).2
    have hg_inj : Set.InjOn g (A : Set V) := fun v₁ hv₁ v₂ hv₂ heq => by
      have hv₁' : v₁ ∈ A := hv₁
      have hv₂' : v₂ ∈ A := hv₂
      simp only [g, dite_eq_left hv₁', dite_eq_left hv₂'] at heq
      have h1 := (hA_peb v₁ hv₁').choose_spec
      have h2 := (hA_peb v₂ hv₂').choose_spec
      have ha_eq : a (hA_peb v₁ hv₁').choose = a (hA_peb v₂ hv₂').choose :=
        (hcol_graph.2 _ h1.1 _ h2.1).1.2 heq
      exact h1.2.symm.trans (ha_eq.trans h2.2)
    have him_eq : A.image g = B := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 hg_mem)
      (by rw [Finset.card_image_of_injOn hg_inj, hAB])
    have hw_im : w ∈ A.image g := him_eq ▸ Finset.mem_filter.2 ⟨Finset.mem_univ w, rfl⟩
    obtain ⟨v, hvA, hgv⟩ := Finset.mem_image.1 hw_im
    simp only [g, dite_eq_left hvA] at hgv
    have hchoose := (hA_peb v hvA).choose_spec
    have htrue : σ (v, w) = true :=
      (hcov (v, w) (hA_in_d v hvA).1).2.2 ⟨(hA_peb v hvA).choose, hchoose.1, hchoose.2, hgv⟩
    exact (hA_in_d v hvA).2 htrue
  · have h1 := hf ((v, w₁), false) (by simp [coloredIsoPairClause])
    have h2 := hf ((v, w₂), false) (by simp [coloredIsoPairClause])
    obtain ⟨i₁, hi₁, hai₁, hbi₁⟩ := (hcov (v, w₁) h1.1).2.1 (Bool.eq_true_of_not_eq_false h1.2)
    obtain ⟨i₂, hi₂, hai₂, hbi₂⟩ := (hcov (v, w₂) h2.1).2.1 (Bool.eq_true_of_not_eq_false h2.2)
    have hb_eq : b i₁ = b i₂ := (hcol_graph.2 i₁ hi₁ i₂ hi₂).1.1 (hai₁.trans hai₂.symm)
    exact hne (hbi₁.symm.trans (hb_eq.trans hbi₂))
  · have h1 := hf ((v₁, w), false) (by simp [coloredIsoPairClause])
    have h2 := hf ((v₂, w), false) (by simp [coloredIsoPairClause])
    obtain ⟨i₁, hi₁, hai₁, hbi₁⟩ := (hcov (v₁, w) h1.1).2.1 (Bool.eq_true_of_not_eq_false h1.2)
    obtain ⟨i₂, hi₂, hai₂, hbi₂⟩ := (hcov (v₂, w) h2.1).2.1 (Bool.eq_true_of_not_eq_false h2.2)
    have ha_eq : a i₁ = a i₂ := (hcol_graph.2 i₁ hi₁ i₂ hi₂).1.2 (hbi₁.trans hbi₂.symm)
    exact hne (hai₁.symm.trans (ha_eq.trans hai₂))
  · have h1 := hf ((v₁, w₁), false) (by simp [coloredIsoPairClause])
    have h2 := hf ((v₂, w₂), false) (by simp [coloredIsoPairClause])
    obtain ⟨i₁, hi₁, hai₁, hbi₁⟩ := (hcov (v₁, w₁) h1.1).2.1 (Bool.eq_true_of_not_eq_false h1.2)
    obtain ⟨i₂, hi₂, hai₂, hbi₂⟩ := (hcov (v₂, w₂) h2.1).2.1 (Bool.eq_true_of_not_eq_false h2.2)
    have hadj := (hcol_graph.2 i₁ hi₁ i₂ hi₂).2
    rw [hai₁, hai₂, hbi₁, hbi₂] at hadj
    exact hnadj hadj

/-- **First-order pebble game → Boolean existential pebble game** ([ToranWorz2023];
[AtseriasDalmau2008], Definition 2): if Duplicator wins the infinite color-preserving `k`-pebble
game between `(G, colG)` and `(H, colH)` from the empty position and corresponding color classes
have equal sizes, then Duplicator has a `k`-pebble winning strategy in the Boolean existential
pebble game on `coloredIsoCNF G H colG colH`.

Each Boolean position `(σ, d)` with `#d ≤ k` is backed by a winning `k`-pebble position
`(S, a, b)` with `#S ≤ #d` covering every left endpoint `x.1` (`x ∈ d`) and agreeing with `σ` via
`σ (v, w) = true ↔ ∃ i ∈ S, a i = v ∧ b i = w`. -/
private noncomputable def coloredIsoDuplicatorStrategyOfPebble {k : ℕ}
    {a₀ : Fin k → V} {b₀ : Fin k → W}
    (hcard : ∀ c : C, (Finset.univ.filter fun v : V => colG v = c).card =
      (Finset.univ.filter fun w : W => colH w = c).card)
    (hwin : @Cslib.Logic.FO.PebbleWinsForever (Cslib.Logic.FO.coloredGraphLanguage C) V W
      (Cslib.Logic.FO.coloredGraphStructure G colG)
      (Cslib.Logic.FO.coloredGraphStructure H colH) k ∅ a₀ b₀) :
    DuplicatorStrategy (coloredIsoCNF G H colG colH) k :=
  let _ : (Cslib.Logic.FO.coloredGraphLanguage C).Structure V :=
    Cslib.Logic.FO.coloredGraphStructure G colG
  let _ : (Cslib.Logic.FO.coloredGraphLanguage C).Structure W :=
    Cslib.Logic.FO.coloredGraphStructure H colH
  have hexI := Cslib.Logic.FO.genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth.1 hwin
  let I : Set (Fin k) → (Fin k → V) → (Fin k → W) → Prop := hexI.choose
  have hI : @Cslib.Logic.FO.IsPebbleBackAndForth (Cslib.Logic.FO.coloredGraphLanguage C) V W
      (Cslib.Logic.FO.coloredGraphStructure G colG)
      (Cslib.Logic.FO.coloredGraphStructure H colH) k I :=
    hexI.choose_spec.1
  have hI₀ : I ∅ a₀ b₀ := hexI.choose_spec.2
  let J := pebbleDownward I
  have hJ : @Cslib.Logic.FO.IsPebbleBackAndForth (Cslib.Logic.FO.coloredGraphLanguage C) V W
      (Cslib.Logic.FO.coloredGraphStructure G colG)
      (Cslib.Logic.FO.coloredGraphStructure H colH) k J :=
    @isPebbleBackAndForth_pebbleDownward V W (Cslib.Logic.FO.coloredGraphLanguage C)
      (Cslib.Logic.FO.coloredGraphStructure G colG)
      (Cslib.Logic.FO.coloredGraphStructure H colH) k I hI
  have hJ_mono : ∀ ⦃S₁ S₂ : Set (Fin k)⦄ ⦃a b⦄, S₁ ⊆ S₂ → J S₂ a b → J S₁ a b :=
    fun _ _ _ _ hsub ⟨T, hTsub, hT⟩ => ⟨T, hsub.trans hTsub, hT⟩
  have hJ_piso : ∀ ⦃S : Finset (Fin k)⦄ ⦃a b⦄, J (S : Set (Fin k)) a b →
      (∀ i ∈ S, colG (a i) = colH (b i)) ∧
      (∀ i ∈ S, ∀ j ∈ S, (a i = a j ↔ b i = b j) ∧ (G.Adj (a i) (a j) ↔ H.Adj (b i) (b j))) :=
    fun _ _ _ h => Cslib.Logic.FO.partialIsoOn_coloredGraph_iff.1 (hJ.partialIsoOn h)
  { Mem := ColoredIsoMem J
    nonempty := ⟨fun _ => false, ∅, Nat.zero_le k, ∅, a₀, b₀,
      ⟨∅, by simp, hI₀⟩, le_rfl, fun _ hx => False.elim (Finset.notMem_empty _ hx)⟩
    card_le := fun h => h.1
    restrict := fun h hed => coloredIsoDuplicator_restrict hJ_mono hJ_piso h hed
    extend := fun h hd x => coloredIsoDuplicator_extend hJ hJ_piso h hd x
    not_falsifies := fun h cl hcl hf =>
      coloredIsoDuplicator_not_falsifies hcard hJ_piso h hcl hf }

/-- **Resolution width lower bound from the infinite color-preserving pebble game**
([ToranWorz2023]; [AtseriasDalmau2008], Lemma 3): if Duplicator wins the infinite color-preserving
`(w + 1)`-pebble game between `(G, colG)` and `(H, colH)` and corresponding color classes have
equal sizes, then `coloredIsoCNF G H colG colH` has no resolution refutation of width at most
`w`. -/
theorem not_refutableInWidth_coloredIsoCNF_of_pebbleWinsForever {w : ℕ}
    {a₀ : Fin (w + 1) → V} {b₀ : Fin (w + 1) → W}
    (hcard : ∀ c : C, (Finset.univ.filter fun v : V => colG v = c).card =
      (Finset.univ.filter fun w' : W => colH w' = c).card)
    (hwin : @Cslib.Logic.FO.PebbleWinsForever (Cslib.Logic.FO.coloredGraphLanguage C) V W
      (Cslib.Logic.FO.coloredGraphStructure G colG)
      (Cslib.Logic.FO.coloredGraphStructure H colH) (w + 1) ∅ a₀ b₀) :
    ¬ (coloredIsoCNF G H colG colH).RefutableInWidth w :=
  (coloredIsoDuplicatorStrategyOfPebble hcard hwin).not_refutableInWidth

omit [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] in
/-- A color-preserving bijective pebble-game win with at least one pebble forces equal color-class
sizes across `colG` and `colH`. -/
theorem card_colorClass_eq_of_bijPebbleWinsForever {k : ℕ} (hk : 0 < k)
    {a₀ : Fin k → V} {b₀ : Fin k → W}
    (hwin : @Cslib.Logic.FO.BijPebbleWinsForever (Cslib.Logic.FO.coloredGraphLanguage C) V W
      (Cslib.Logic.FO.coloredGraphStructure G colG)
      (Cslib.Logic.FO.coloredGraphStructure H colH) k ∅ a₀ b₀)
    (c : C) :
    (Finset.univ.filter fun v : V => colG v = c).card =
      (Finset.univ.filter fun w : W => colH w = c).card := by
  let := Cslib.Logic.FO.coloredGraphStructure G colG
  let := Cslib.Logic.FO.coloredGraphStructure H colH
  obtain ⟨I, hI, hI₀⟩ :=
    Cslib.Logic.FO.genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth.1 hwin
  obtain ⟨f, hf⟩ := hI.step hI₀ ⟨0, hk⟩
  have hf_col : ∀ v : V, colG v = colH (f v) := fun v => by
    have hpiso := Cslib.Logic.FO.partialIsoOn_coloredGraph_iff.1 (hI.partialIsoOn (hf v))
    have h0 := hpiso.1 ⟨0, hk⟩ (Set.mem_insert _ _)
    simpa only [Function.update_self] using h0
  refine Finset.card_bij (fun v _ => f v) ?_ (fun _ _ _ _ h => f.injective h) ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [← hf_col v, hv]
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨f.symm w, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, f.apply_symm_apply w⟩
    rw [hf_col (f.symm w), f.apply_symm_apply, hw]

/-- **Bijective pebble game → Boolean existential pebble game**: a color-preserving winning
strategy for Duplicator in the infinite bijective `(w + 1)`-pebble game automatically yields a
`(w + 1)`-pebble `CNF.DuplicatorStrategy` on `coloredIsoCNF G H colG colH`. -/
private noncomputable def coloredIsoDuplicatorStrategyOfBijPebble {w : ℕ}
    {a₀ : Fin (w + 1) → V} {b₀ : Fin (w + 1) → W}
    (hwin : @Cslib.Logic.FO.BijPebbleWinsForever (Cslib.Logic.FO.coloredGraphLanguage C) V W
      (Cslib.Logic.FO.coloredGraphStructure G colG)
      (Cslib.Logic.FO.coloredGraphStructure H colH) (w + 1) ∅ a₀ b₀) :
    DuplicatorStrategy (coloredIsoCNF G H colG colH) (w + 1) :=
  coloredIsoDuplicatorStrategyOfPebble
    (card_colorClass_eq_of_bijPebbleWinsForever (Nat.succ_pos w) hwin)
    (@Cslib.Logic.FO.BijPebbleWinsForever.pebbleWinsForever
      (Cslib.Logic.FO.coloredGraphLanguage C) V W
      (Cslib.Logic.FO.coloredGraphStructure G colG)
      (Cslib.Logic.FO.coloredGraphStructure H colH) (w + 1) ∅ a₀ b₀ hwin)

/-- **Resolution width lower bound from the infinite color-preserving bijective pebble game**
([ToranWorz2023]; [AtseriasDalmau2008], Lemma 3). -/
theorem not_refutableInWidth_coloredIsoCNF_of_bijPebbleWinsForever {w : ℕ}
    {a₀ : Fin (w + 1) → V} {b₀ : Fin (w + 1) → W}
    (hwin : @Cslib.Logic.FO.BijPebbleWinsForever (Cslib.Logic.FO.coloredGraphLanguage C) V W
      (Cslib.Logic.FO.coloredGraphStructure G colG)
      (Cslib.Logic.FO.coloredGraphStructure H colH) (w + 1) ∅ a₀ b₀) :
    ¬ (coloredIsoCNF G H colG colH).RefutableInWidth w :=
  (coloredIsoDuplicatorStrategyOfBijPebble hwin).not_refutableInWidth

/-- **Resolution clause-space lower bound from the infinite color-preserving bijective pebble
game** ([AtseriasDalmau2008], Theorem 3; [ToranWorz2023]). -/
theorem le_clauseSpace_coloredIsoCNF_of_bijPebbleWinsForever {w cMax s : ℕ}
    {a₀ : Fin (w + 1) → V} {b₀ : Fin (w + 1) → W}
    (hcolG : ∀ c : C, (Finset.univ.filter fun v : V => colG v = c).card ≤ cMax)
    (hcolH : ∀ c : C, (Finset.univ.filter fun w' : W => colH w' = c).card ≤ cMax)
    (hwin : @Cslib.Logic.FO.BijPebbleWinsForever (Cslib.Logic.FO.coloredGraphLanguage C) V W
      (Cslib.Logic.FO.coloredGraphStructure G colG)
      (Cslib.Logic.FO.coloredGraphStructure H colH) (w + 1) ∅ a₀ b₀)
    (hs : (coloredIsoCNF G H colG colH).RefutableInSpace s) :
    w + 4 ≤ s + max 2 cMax :=
  (coloredIsoDuplicatorStrategyOfBijPebble hwin).add_three_le
    (fun _ hcl => width_le_of_mem_coloredIsoCNF hcolG hcolH hcl) hs

/-- **Ben-Sasson–Wigderson resolution size lower bound from the infinite color-preserving bijective
pebble game** ([BenSassonWigderson2001], Corollary 3.6; [ToranWorz2023]). -/
theorem exp_le_size_coloredIsoCNF_of_bijPebbleWinsForever {w cMax s : ℕ}
    {a₀ : Fin (w + 1) → V} {b₀ : Fin (w + 1) → W}
    (hcolG : ∀ c : C, (Finset.univ.filter fun v : V => colG v = c).card ≤ cMax)
    (hcolH : ∀ c : C, (Finset.univ.filter fun w' : W => colH w' = c).card ≤ cMax)
    (hw : max 2 cMax + 2 ≤ w + 1)
    (hwin : @Cslib.Logic.FO.BijPebbleWinsForever (Cslib.Logic.FO.coloredGraphLanguage C) V W
      (Cslib.Logic.FO.coloredGraphStructure G colG)
      (Cslib.Logic.FO.coloredGraphStructure H colH) (w + 1) ∅ a₀ b₀)
    (hs : (coloredIsoCNF G H colG colH).RefutableInSize s) :
    Real.exp ((((w + 1 : ℕ) : ℝ) - (max 2 cMax : ℕ) - 2) ^ 2 /
      (8 * (cMax * Fintype.card V : ℕ))) ≤ s := by
  have hW : ∀ w', (coloredIsoCNF G H colG colH).RefutableInWidth w' → w + 1 ≤ w' := by
    intro w' hw'
    by_contra hlt
    exact not_refutableInWidth_coloredIsoCNF_of_bijPebbleWinsForever hwin (hw'.mono (by omega))
  exact CNF.exp_le_of_refutableInSize
    (fun _ hcl => width_le_of_mem_coloredIsoCNF hcolG hcolH hcl)
    (card_vars_coloredIsoCNF_le hcolH) hW hw hs

end PebbleBridge

/-! ### Fiber-preserving haven game and CFI resolution lower bounds -/

section CFIBounds

/-- Transporting a color-preserving bijective pebble-game win backwards along vertex equivalences
and an injective color relabelling. -/
private theorem bijPebbleWinsForever_coloredGraph_comap {V W V' W' : Type*} {C C' : Type u}
    {G : SimpleGraph V} {H : SimpleGraph W} {colG : V → C} {colH : W → C}
    (e₀ : V' ≃ V) (e₁ : W' ≃ W) (enc : C ↪ C') {k : ℕ}
    {a : Fin k → V'} {b : Fin k → W'}
    (hwin : @Cslib.Logic.FO.BijPebbleWinsForever (Cslib.Logic.FO.coloredGraphLanguage C) V W
      (Cslib.Logic.FO.coloredGraphStructure G colG)
      (Cslib.Logic.FO.coloredGraphStructure H colH) k ∅ (e₀ ∘ a) (e₁ ∘ b)) :
    @Cslib.Logic.FO.BijPebbleWinsForever (Cslib.Logic.FO.coloredGraphLanguage C') V' W'
      (Cslib.Logic.FO.coloredGraphStructure (G.comap e₀) (enc ∘ colG ∘ e₀))
      (Cslib.Logic.FO.coloredGraphStructure (H.comap e₁) (enc ∘ colH ∘ e₁)) k ∅ a b := by
  let := Cslib.Logic.FO.coloredGraphStructure G colG
  let := Cslib.Logic.FO.coloredGraphStructure H colH
  let := Cslib.Logic.FO.coloredGraphStructure (G.comap e₀) (enc ∘ colG ∘ e₀)
  let := Cslib.Logic.FO.coloredGraphStructure (H.comap e₁) (enc ∘ colH ∘ e₁)
  obtain ⟨I, hI, hI₀⟩ :=
    Cslib.Logic.FO.genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth.1 hwin
  refine Cslib.Logic.FO.IsGenPebbleBackAndForth.genPebbleWinsForever
    (I := fun S a' b' => I S (e₀ ∘ a') (e₁ ∘ b')) ⟨?_, ?_⟩ hI₀
  · intro S a' b' hS
    have hp := Cslib.Logic.FO.partialIsoOn_coloredGraph_iff.1 (hI.partialIsoOn hS)
    refine Cslib.Logic.FO.partialIsoOn_coloredGraph_iff.2 ⟨fun i hi => congrArg enc (hp.1 i hi),
      fun i hi j hj => ?_⟩
    obtain ⟨heq, hadj⟩ := hp.2 i hi j hj
    exact ⟨by simpa only [Function.comp_apply, e₀.injective.eq_iff, e₁.injective.eq_iff] using heq,
      hadj⟩
  · intro S a' b' hS j
    obtain ⟨f, hf⟩ := hI.step hS j
    refine ⟨e₀.trans (f.trans e₁.symm), fun c => ?_⟩
    have hstep := hf (e₀ c)
    have ha' : e₀ ∘ Function.update a' j c = Function.update (e₀ ∘ a') j (e₀ c) :=
      Function.comp_update e₀ a' j c
    have hb' : e₁ ∘ Function.update b' j (e₁.symm (f (e₀ c))) =
        Function.update (e₁ ∘ b') j (f (e₀ c)) := by
      rw [Function.comp_update e₁ b' j (e₁.symm (f (e₀ c))), e₁.apply_symm_apply]
    simpa only [Equiv.trans_apply, ha', hb'] using hstep

variable {V : Type*} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]

/-- Every fiber of `CFIVertexOn B f` has size at most `max 2 (2 ^ (Δ - 1))` whenever every base
vertex has positive degree at most `Δ`. -/
private theorem card_fiber_cfiVertexOn_le {Δ : ℕ}
    (hpos : ∀ v : V, ∃ w : V, B.Adj v w) (hdeg : ∀ v : V, B.degree v ≤ Δ)
    (f : V → ZMod 2)
    (c : V ⊕ ({e : Sym2 V // e ∈ B.edgeSet} ⊕ {e : Sym2 V // e ∈ B.edgeSet})) :
    (Finset.univ.filter fun x : CFIVertexOn B f => x.fiber = c).card ≤ max 2 (2 ^ (Δ - 1)) := by
  classical
  rcases c with v | ⟨⟨e, he⟩ | ⟨e, he⟩⟩
  · obtain ⟨w₀, hw₀⟩ := hpos v
    let dir₀ : {w : V // B.Adj v w} := ⟨w₀, hw₀⟩
    let toFun : CFIVertexOn B f → ({w : {w : V // B.Adj v w} // w ≠ dir₀} → ZMod 2)
      | .gadget v' α _ => fun w => if h : v' = v then α ⟨w.val.val, h ▸ w.val.property⟩ else 0
      | _ => fun _ => 0
    have hinj : Set.InjOn toFun
        ((Finset.univ.filter fun x : CFIVertexOn B f => x.fiber = .inl v) : Set _) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hf₁ := (Finset.mem_filter.1 hx₁).2
      have hf₂ := (Finset.mem_filter.1 hx₂).2
      cases x₁ with
      | gadget v₁ α₁ hα₁ =>
        simp only [CFIVertexOn.fiber_gadget, Sum.inl.injEq] at hf₁
        subst hf₁
        cases x₂ with
        | gadget v₂ α₂ hα₂ =>
          simp only [CFIVertexOn.fiber_gadget, Sum.inl.injEq] at hf₂
          subst hf₂
          have hne : ∀ w : {w : V // B.Adj v₂ w}, w ≠ dir₀ → α₁ w = α₂ w := fun w hw => by
            simpa only [toFun, ↓reduceDIte] using congrFun heq ⟨w, hw⟩
          have hα : α₁ = α₂ := by
            funext w
            by_cases hw : w = dir₀
            · subst hw
              have hsum := hα₁.trans hα₂.symm
              have hrest : (∑ u : {w : {w : V // B.Adj v₂ w} // w ≠ dir₀}, α₁ u.val) =
                  ∑ u : {w : {w : V // B.Adj v₂ w} // w ≠ dir₀}, α₂ u.val :=
                Fintype.sum_congr _ _ fun u => hne u.val u.property
              rw [Fintype.sum_eq_add_sum_subtype_ne α₁ dir₀,
                Fintype.sum_eq_add_sum_subtype_ne α₂ dir₀, hrest] at hsum
              exact add_right_cancel hsum
            · exact hne w hw
          subst hα
          rfl
        | _ => simp only [CFIVertexOn.fiber_edge, CFIVertexOn.fiber_apex, reduceCtorEq] at hf₂
      | _ => simp only [CFIVertexOn.fiber_edge, CFIVertexOn.fiber_apex, reduceCtorEq] at hf₁
    have hcard_le : (Finset.univ.filter fun x : CFIVertexOn B f => x.fiber = .inl v).card ≤
        Fintype.card ({w : {w : V // B.Adj v w} // w ≠ dir₀} → ZMod 2) := by
      simpa only [Finset.card_univ] using
        Finset.card_le_card_of_injOn toFun (fun _ _ => Finset.mem_univ _) hinj
    have hcard_eq : Fintype.card ({w : {w : V // B.Adj v w} // w ≠ dir₀} → ZMod 2) =
        2 ^ (B.degree v - 1) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      congr 2
      rw [← B.card_neighborSet_eq_degree v]
      rfl
    rw [hcard_eq] at hcard_le
    exact (hcard_le.trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right (hdeg v) 1))).trans
      (le_max_right 2 _)
  · let toBit : CFIVertexOn B f → ZMod 2
      | .edge _ _ b => b
      | _ => 0
    have hinj : Set.InjOn toBit
        ((Finset.univ.filter fun x : CFIVertexOn B f =>
          x.fiber = .inr (.inl ⟨e, he⟩)) : Set _) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hf₁ := (Finset.mem_filter.1 hx₁).2
      have hf₂ := (Finset.mem_filter.1 hx₂).2
      cases x₁ <;> cases x₂ <;>
        simp only [CFIVertexOn.fiber_gadget, CFIVertexOn.fiber_edge, CFIVertexOn.fiber_apex,
          Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq, reduceCtorEq] at hf₁ hf₂
      subst hf₁ hf₂
      exact congrArg _ heq
    have hcard_le : (Finset.univ.filter fun x : CFIVertexOn B f =>
        x.fiber = .inr (.inl ⟨e, he⟩)).card ≤ Fintype.card (ZMod 2) := by
      simpa only [Finset.card_univ] using
        Finset.card_le_card_of_injOn toBit (fun _ _ => Finset.mem_univ _) hinj
    rw [ZMod.card] at hcard_le
    exact hcard_le.trans (le_max_left 2 _)
  · have hsub : (Finset.univ.filter fun x : CFIVertexOn B f =>
        x.fiber = .inr (.inr ⟨e, he⟩)) ⊆ {.apex e he} := by
      intro x hx
      have hf := (Finset.mem_filter.1 hx).2
      cases x <;>
        simp only [CFIVertexOn.fiber_gadget, CFIVertexOn.fiber_edge, CFIVertexOn.fiber_apex,
          Sum.inr.injEq, Subtype.mk.injEq, reduceCtorEq] at hf
      subst hf
      exact Finset.mem_singleton_self _
    exact ((Finset.card_le_card hsub).trans (by simp)).trans
      ((by decide : 1 ≤ 2).trans (le_max_left 2 _))

/-- **General CFI haven resolution width lower bound**: if `B` is connected and admits a
Seymour–Thomas haven `H` of order `t ≥ 2 * d + 2` with `u₀ ∈ H.β ∅`, then the fiber-restricted
graph isomorphism CNF of `cfiGraphOn B 0` and `cfiGraphOn B (Pi.single u₀ 1)` is unsatisfiable
yet has no resolution refutation of width at most `d`. -/
theorem not_refutableInWidth_coloredIsoCNF_cfiGraphOn {d t : ℕ} (hB : B.Connected)
    (H : B.Haven t) (ht : 2 * d + 2 ≤ t) {u₀ : V} (hu₀ : u₀ ∈ H.β ∅) :
    ¬ (coloredIsoCNF (cfiGraphOn B 0) (cfiGraphOn B (Pi.single u₀ 1))
        CFIVertexOn.fiber CFIVertexOn.fiber).Satisfiable ∧
      ¬ (coloredIsoCNF (cfiGraphOn B 0) (cfiGraphOn B (Pi.single u₀ 1))
        CFIVertexOn.fiber CFIVertexOn.fiber).RefutableInWidth d := by
  have hV : 3 ≤ Fintype.card V := by
    have := H.lt_card
    omega
  obtain ⟨x₀⟩ := CFIVertexOn.nonempty_of_connected hB (by omega) (0 : V → ZMod 2)
  obtain ⟨x₁⟩ := CFIVertexOn.nonempty_of_connected hB (by omega) (Pi.single u₀ 1)
  have hnoniso : IsEmpty (cfiGraphOn B 0 ≃g cfiGraphOn B (Pi.single u₀ 1)) := by
    refine isEmpty_iso_cfiGraphOn_of_sum_ne hB ?_
    simp only [Pi.zero_apply, Finset.sum_const_zero, Fintype.sum_pi_single']
    decide
  exact ⟨not_satisfiable_coloredIsoCNF_of_isEmpty hnoniso _ _,
    not_refutableInWidth_coloredIsoCNF_of_bijPebbleWinsForever
      (Cslib.Logic.FO.bijPebbleWinsForever_coloredGraph_cfiGraphOn_zero_single H ht hu₀
        (fun _ => x₀) (fun _ => x₁))⟩

end CFIBounds

/-! ### Discrete torus `Ω(√N)` resolution width and clause-space lower bound -/

section TorusLowerBound

/-- The fiber-restricted graph isomorphism CNF for the non-isomorphic pair of CFI graphs
`cfiGraphOn (torusGraph n) 0` and `cfiGraphOn (torusGraph n) (Pi.single (0, 0) 1)` over the
`n × n` discrete torus (`4`-regular, max fiber size `cMax ≤ 8`). -/
@[expose] noncomputable def torusColoredIsoCNF (n : ℕ) [NeZero n] :
    CNF (CFIVertexOn (torusGraph n) 0 ×
      CFIVertexOn (torusGraph n) (Pi.single ((0 : ZMod n), (0 : ZMod n)) 1)) :=
  coloredIsoCNF (cfiGraphOn (torusGraph n) 0)
    (cfiGraphOn (torusGraph n) (Pi.single ((0 : ZMod n), (0 : ZMod n)) 1))
    CFIVertexOn.fiber CFIVertexOn.fiber

/-- The color-preserving bijective strategy on the torus gives a Boolean strategy
with one more pebble than the excluded resolution width. -/
private noncomputable def duplicatorStrategy_torusColoredIsoCNF {n d : ℕ} [NeZero n]
    (hd : 2 * d + 3 ≤ n) : DuplicatorStrategy (torusColoredIsoCNF n) (d + 1) := by
  have hn3 : 3 ≤ n := by omega
  have hconn : (torusGraph n).Connected := torusGraph_connected (by omega)
  have hcardV : 2 ≤ Fintype.card (ZMod n × ZMod n) := by
    rw [Fintype.card_prod, ZMod.card]
    nlinarith
  have hu₀ : ((0 : ZMod n), (0 : ZMod n)) ∈ (torusHaven n (by omega)).β ∅ :=
    (mem_torusHaven_β (by omega) ∅ (0, 0)).2
      ⟨0, 0, fun _ => Finset.notMem_empty _, fun _ => Finset.notMem_empty _,
        Walk.nil, fun _ _ => Finset.notMem_empty _⟩
  obtain ⟨x₀⟩ := CFIVertexOn.nonempty_of_connected hconn hcardV (0 : ZMod n × ZMod n → ZMod 2)
  obtain ⟨x₁⟩ := CFIVertexOn.nonempty_of_connected hconn hcardV
    (Pi.single ((0 : ZMod n), (0 : ZMod n)) 1)
  have hgame := Cslib.Logic.FO.bijPebbleWinsForever_coloredGraph_cfiGraphOn_zero_single
    (torusHaven n (by omega)) (d := d) (by omega) hu₀ (fun _ => x₀) (fun _ => x₁)
  exact coloredIsoDuplicatorStrategyOfBijPebble hgame

/-- Original semantic extension of the torus width obstruction. Any two-premise
refutation needs a line of decision-tree depth greater than `w` if `6w + 1 ≤ n`.
The initial clauses have width at most eight by `torusColoredIsoCNF_bounds`. -/
theorem not_isSemanticRefutation_torusColoredIsoCNF {n w s : ℕ} [NeZero n]
    (hw : 0 < w) (hn : 6 * w + 1 ≤ n)
    {init : Set (Set ((CFIVertexOn (torusGraph n) 0 ×
      CFIVertexOn (torusGraph n) (Pi.single ((0 : ZMod n), (0 : ZMod n)) 1)) → Bool))}
    {D : Fin s → Set ((CFIVertexOn (torusGraph n) 0 ×
      CFIVertexOn (torusGraph n) (Pi.single ((0 : ZMod n), (0 : ZMod n)) 1)) → Bool)}
    (hinit : ∀ A ∈ init, ∃ c ∈ torusColoredIsoCNF n, ∀ z, c.eval z = true → z ∈ A)
    (hD : IsSemanticRefutation init D)
    (hcomp : ∀ v, ∃ t : DecisionTree _ Bool, t.depth ≤ w ∧ ∀ z, z ∈ D v ↔ t.eval z = true) :
    False := by
  have S : DuplicatorStrategy (torusColoredIsoCNF n) (3 * w) := by
    rw [show 3 * w = 3 * w - 1 + 1 by omega]
    exact duplicatorStrategy_torusColoredIsoCNF (by omega)
  exact S.not_isSemanticRefutation_of_depth_le hinit hD hcomp

/-- **Torus `Ω(√N)` resolution width and clause-space lower bound** ([ToranWorz2023];
[AtseriasDalmau2008], Lemma 3 and Theorem 3; [CaiFurerImmerman1992], Section 6): for every `n, d`
with `2 * d + 3 ≤ n`, the fiber-restricted graph isomorphism formula `torusColoredIsoCNF n` over
`14 * n ^ 2`-vertex CFI graphs has:
1. **constant axiom width `≤ 8`** (max color-class size `cMax ≤ 8`; non-vacuous: width lower
   bound `d + 1 > 8` for all `n ≥ 21`),
2. **at most `112 * n ^ 2` variables**,
3. **unsatisfiability**,
4. **no resolution refutation of width `≤ d`** (so every refutation has width `≥ d + 1`), and
5. **clause space `s` satisfying `d + 4 ≤ s + 8`**. -/
theorem torusColoredIsoCNF_bounds {n d : ℕ} [NeZero n] (hd : 2 * d + 3 ≤ n) :
    (∀ cl ∈ torusColoredIsoCNF n, cl.width ≤ 8) ∧
      (torusColoredIsoCNF n).vars.toFinset.card ≤ 112 * n ^ 2 ∧
      ¬ (torusColoredIsoCNF n).Satisfiable ∧
      ¬ (torusColoredIsoCNF n).RefutableInWidth d ∧
      (∀ w, (torusColoredIsoCNF n).RefutableInWidth w → d + 1 ≤ w) ∧
      ∀ s, (torusColoredIsoCNF n).RefutableInSpace s → d + 4 ≤ s + 8 := by
  have hn3 : 3 ≤ n := by omega
  have hconn : (torusGraph n).Connected := torusGraph_connected (by omega)
  have hreg : (torusGraph n).IsRegularOfDegree 4 := torusGraph_isRegularOfDegree hn3
  have hcardV : 2 ≤ Fintype.card (ZMod n × ZMod n) := by
    rw [Fintype.card_prod, ZMod.card]
    nlinarith
  have hpos : ∀ v : ZMod n × ZMod n, ∃ w, (torusGraph n).Adj v w := fun v =>
    have : Nontrivial (ZMod n × ZMod n) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    (torusGraph n).mem_support.1 (hconn.preconnected.support_eq_univ.symm ▸ Set.mem_univ v)
  have hdeg : ∀ v : ZMod n × ZMod n, (torusGraph n).degree v ≤ 4 := fun v => (hreg v).le
  have hfib : ∀ (f : ZMod n × ZMod n → ZMod 2) c,
      (Finset.univ.filter fun x : CFIVertexOn (torusGraph n) f => x.fiber = c).card ≤ 8 :=
    fun f c => (card_fiber_cfiVertexOn_le hpos hdeg f c).trans (by decide)
  have hu₀ : ((0 : ZMod n), (0 : ZMod n)) ∈ (torusHaven n (by omega)).β ∅ :=
    (mem_torusHaven_β (by omega) ∅ (0, 0)).2
      ⟨0, 0, fun _ => Finset.notMem_empty _, fun _ => Finset.notMem_empty _,
        Walk.nil, fun _ _ => Finset.notMem_empty _⟩
  obtain ⟨hunsat, hnowidth⟩ := not_refutableInWidth_coloredIsoCNF_cfiGraphOn
    hconn (torusHaven n (by omega)) (d := d) (by omega) hu₀
  have hwidth_ax : ∀ cl ∈ torusColoredIsoCNF n, cl.width ≤ 8 := fun cl hcl =>
    (width_le_of_mem_coloredIsoCNF (hfib 0) (hfib _) hcl).trans (by decide)
  have hvars : (torusColoredIsoCNF n).vars.toFinset.card ≤ 112 * n ^ 2 := by
    have h1 := card_vars_coloredIsoCNF_le
      (G := cfiGraphOn (torusGraph n) 0)
      (H := cfiGraphOn (torusGraph n) (Pi.single ((0 : ZMod n), (0 : ZMod n)) 1))
      (colG := CFIVertexOn.fiber) (colH := CFIVertexOn.fiber) (hfib _)
    rw [card_cfiVertexOn_torusGraph hn3 0] at h1
    change (torusColoredIsoCNF n).vars.toFinset.card ≤ 8 * (14 * n ^ 2) at h1
    omega
  refine ⟨hwidth_ax, hvars, hunsat, hnowidth, fun w hw => ?_, fun s hs => ?_⟩
  · by_contra hlt
    exact hnowidth (hw.mono (by omega))
  · exact (duplicatorStrategy_torusColoredIsoCNF hd).add_three_le hwidth_ax hs

end TorusLowerBound

/-! ### Expander `Ω(N)` linear width, `Ω(N)` clause space, and `2 ^ Ω(N)` exponential size -/

section ExpanderLowerBound

private theorem card_filter_comp_equiv_le {α β γ δ : Type*} [Fintype α] [Fintype β]
    [DecidableEq γ] [DecidableEq δ] (e : α ≃ β) (f : β → γ) (enc : γ ↪ δ) {M : ℕ}
    (hf : ∀ c : γ, (Finset.univ.filter fun y : β => f y = c).card ≤ M) (c : δ) :
    (Finset.univ.filter fun x : α => enc (f (e x)) = c).card ≤ M := by
  by_cases hmem : ∃ c₀, enc c₀ = c
  · obtain ⟨c₀, rfl⟩ := hmem
    have heq : (Finset.univ.filter fun x : α => enc (f (e x)) = enc c₀).card =
        (Finset.univ.filter fun y : β => f y = c₀).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro x hx
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, enc.injective (Finset.mem_filter.1 hx).2⟩
      · intro y hy
        refine ⟨e.symm y, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply y⟩
        rw [e.apply_symm_apply, (Finset.mem_filter.1 hy).2]
    exact heq ▸ hf c₀
  · have hempty : (Finset.univ.filter fun x : α => enc (f (e x)) = c) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hEq
      exact hmem ⟨f (e x), hEq⟩
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le M

private theorem exp_linear_size_le_bsw {cMax N d : ℕ} {cW : ℝ} (hcMax : 0 < cMax) (hN : 0 < N)
    (hcW : 0 < cW) (hcWN_big : 2 * ((cMax : ℝ) + 2) ≤ cW * (N : ℝ))
    (hd1_gt : cW * (N : ℝ) < (d : ℝ) + 1) :
    Real.exp (cW ^ 2 / (32 * (cMax : ℝ)) * (N : ℝ)) ≤
      Real.exp ((((d + 1 : ℕ) : ℝ) - (cMax : ℝ) - 2) ^ 2 / (8 * ((cMax * N : ℕ) : ℝ))) := by
  refine Real.exp_le_exp.2 ?_
  have hcMax_pos : (0 : ℝ) < (cMax : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1 : (cMax : ℝ) + 2 ≤ cW * (N : ℝ) / 2 := by linarith
  have hdiff : cW * (N : ℝ) / 2 ≤ ((d + 1 : ℕ) : ℝ) - (cMax : ℝ) - 2 := by
    cast_linarith [h1, hd1_gt]
  have hsq : (cW * (N : ℝ) / 2) ^ 2 ≤ (((d + 1 : ℕ) : ℝ) - (cMax : ℝ) - 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiff 2
  have hdenom_pos : (0 : ℝ) < 8 * ((cMax * N : ℕ) : ℝ) := by
    push_cast
    positivity
  rw [le_div_iff₀ hdenom_pos]
  push_cast at hsq ⊢
  have halg : cW ^ 2 / (32 * (cMax : ℝ)) * (N : ℝ) * (8 * ((cMax : ℝ) * (N : ℝ))) =
      (cW * (N : ℝ) / 2) ^ 2 := by
    field_simp
    ring
  linarith

/-- **Linear resolution width, linear clause space, and exponential resolution size for
bounded-width graph isomorphism formulas** ([ToranWorz2023]; [AtseriasDalmau2008], Lemma 3 and
Theorem 3; [BenSassonWigderson2001], Corollary 3.6; [CaiFurerImmerman1992], Section 6):

There exist universal constants `cMax` (witnessed by `cMax = 2 ^ 119`, arising from the
`120`-degree expander base graphs of `SimpleGraph.exists_expander_haven` in
`CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI.LinearWidth`), `cW > 0`, and `cS > 0` such that
for every `n : ℕ`, there exist `N ≥ n`, non-isomorphic simple graphs `G, H : SimpleGraph (Fin N)`,
and vertex colorings `colG, colH : Fin N → ℕ` such that the color-restricted graph isomorphism
formula `φ := coloredIsoCNF G H colG colH` satisfies:
1. every clause of `φ` has width at most `cMax` (constant `2 ^ 119`, independent of `N`);
2. `φ` mentions at most `cMax * N` distinct variables;
3. `φ` is unsatisfiable;
4. every resolution refutation of `φ` has width at least `cW * N` (in particular, `φ` has no
   refutation of width `⌊cW * N⌋₊`);
5. every resolution refutation of `φ` requires clause space at least `cW * N - cMax`;
6. every resolution refutation of `φ` has size at least `exp (cS * N)`. -/
theorem exists_nonisomorphic_coloredIsoCNF_linear_width :
    ∃ (cMax : ℕ) (cW cS : ℝ), 0 < cW ∧ 0 < cS ∧
      ∀ n : ℕ, ∃ (N : ℕ) (G H : SimpleGraph (Fin N))
        (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj) (colG colH : Fin N → ℕ),
        n ≤ N ∧ IsEmpty (G ≃g H) ∧
          (∀ cl ∈ coloredIsoCNF G H colG colH, cl.width ≤ cMax) ∧
          (coloredIsoCNF G H colG colH).vars.toFinset.card ≤ cMax * N ∧
          ¬ (coloredIsoCNF G H colG colH).Satisfiable ∧
          ¬ (coloredIsoCNF G H colG colH).RefutableInWidth ⌊cW * (N : ℝ)⌋₊ ∧
          (∀ w, (coloredIsoCNF G H colG colH).RefutableInWidth w → cW * (N : ℝ) ≤ w) ∧
          (∀ s, (coloredIsoCNF G H colG colH).RefutableInSpace s →
            cW * (N : ℝ) - (cMax : ℝ) ≤ s) ∧
          ∀ s, (coloredIsoCNF G H colG colH).RefutableInSize s →
            Real.exp (cS * (N : ℝ)) ≤ s := by
  let cMax : ℕ := 2 ^ 119
  let K : ℕ := 2 ^ 119 + 360
  let cW : ℝ := 1 / (6000000 * (K : ℝ))
  let cS : ℝ := cW ^ 2 / (32 * (cMax : ℝ))
  have hcW_pos : 0 < cW := by positivity
  refine ⟨cMax, cW, cS, hcW_pos, by positivity, fun n => ?_⟩
  let m₀ : ℕ := max n (12000000 * K * (2 * cMax + 4))
  have hm₀_ge_big : 12000000 * K * (2 * cMax + 4) ≤ m₀ := le_max_right _ _
  have hm₀_30 : 30000000 ≤ m₀ :=
    (show 30000000 ≤ 12000000 * K * (2 * cMax + 4) by dsimp only [K, cMax]; norm_num).trans
      hm₀_ge_big
  obtain ⟨B, hdecB, hconn, hB_deg, ⟨H_haven⟩, hN_ge, hN_le⟩ :=
    SimpleGraph.exists_expander_haven hm₀_30
  let := hdecB
  let N : ℕ := Fintype.card (CFIVertexOn B 0)
  have hB_card : 2 ≤ Fintype.card (Fin m₀) := by rw [Fintype.card_fin]; omega
  have hB_pos : ∀ v : Fin m₀, ∃ w : Fin m₀, B.Adj v w := fun v =>
    have : Nontrivial (Fin m₀) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    B.mem_support.1 (hconn.preconnected.support_eq_univ.symm ▸ Set.mem_univ v)
  obtain ⟨u₀, hu₀⟩ := H_haven.exists_mem_empty
  let d : ℕ := ⌊cW * (N : ℝ)⌋₊
  have hd_le : 2 * d + 2 ≤ m₀ / 2200000 :=
    Cslib.Logic.FO.two_mul_floor_expander_le (by positivity) hN_le hm₀_30
  have hcWN_big : 2 * ((cMax : ℝ) + 2) ≤ cW * (N : ℝ) := by
    dsimp only [cW]
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    cast_nlinarith [hm₀_ge_big, hN_ge]
  have hd1_gt : cW * (N : ℝ) < (d : ℝ) + 1 := Nat.lt_floor_add_one (cW * (N : ℝ))
  have hcMax_ge2 : max 2 cMax = cMax := Nat.max_eq_right (by dsimp only [cMax]; norm_num)
  have hd1_ge : max 2 cMax + 2 ≤ d + 1 := by
    rw [hcMax_ge2]
    have : ((cMax + 2 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by cast_linarith
    exact_mod_cast this
  have hcard_eq :
      Fintype.card (CFIVertexOn B 0) = Fintype.card (CFIVertexOn B (Pi.single u₀ 1)) := by
    rw [card_cfiVertexOn_eq B hB_pos, card_cfiVertexOn_eq B hB_pos]
  let e₀ : Fin N ≃ CFIVertexOn B 0 := (Fintype.equivFin (CFIVertexOn B 0)).symm
  let e₁ : Fin N ≃ CFIVertexOn B (Pi.single u₀ 1) := (Fintype.equivFinOfCardEq hcard_eq.symm).symm
  let G : SimpleGraph (Fin N) := (cfiGraphOn B 0).comap e₀
  let H : SimpleGraph (Fin N) := (cfiGraphOn B (Pi.single u₀ 1)).comap e₁
  let φ₀ : G ≃g cfiGraphOn B 0 := { toEquiv := e₀, map_rel_iff' := Iff.rfl }
  let φ₁ : H ≃g cfiGraphOn B (Pi.single u₀ 1) := { toEquiv := e₁, map_rel_iff' := Iff.rfl }
  let enc : (Fin m₀ ⊕ ({e : Sym2 (Fin m₀) // e ∈ B.edgeSet} ⊕
      {e : Sym2 (Fin m₀) // e ∈ B.edgeSet})) ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  let colG : Fin N → ℕ := enc ∘ CFIVertexOn.fiber ∘ e₀
  let colH : Fin N → ℕ := enc ∘ CFIVertexOn.fiber ∘ e₁
  have hnoniso_cfi : IsEmpty (cfiGraphOn B 0 ≃g cfiGraphOn B (Pi.single u₀ 1)) := by
    refine isEmpty_iso_cfiGraphOn_of_sum_ne hconn ?_
    simp only [Pi.zero_apply, Finset.sum_const_zero, Fintype.sum_pi_single']
    decide
  have hnoniso : IsEmpty (G ≃g H) := ⟨fun ψ => hnoniso_cfi.false ((φ₀.symm.trans ψ).trans φ₁)⟩
  have hcolG : ∀ c : ℕ, (Finset.univ.filter fun x : Fin N => colG x = c).card ≤ cMax :=
    card_filter_comp_equiv_le e₀ CFIVertexOn.fiber enc fun c₀ =>
      (card_fiber_cfiVertexOn_le hB_pos hB_deg 0 c₀).trans (by rw [hcMax_ge2])
  have hcolH : ∀ c : ℕ, (Finset.univ.filter fun x : Fin N => colH x = c).card ≤ cMax :=
    card_filter_comp_equiv_le e₁ CFIVertexOn.fiber enc fun c₀ =>
      (card_fiber_cfiVertexOn_le hB_pos hB_deg (Pi.single u₀ 1) c₀).trans (by rw [hcMax_ge2])
  obtain ⟨x₀⟩ := CFIVertexOn.nonempty_of_connected hconn hB_card (0 : Fin m₀ → ZMod 2)
  obtain ⟨x₁⟩ := CFIVertexOn.nonempty_of_connected hconn hB_card (Pi.single u₀ 1)
  have hgame : @Cslib.Logic.FO.BijPebbleWinsForever
      (Cslib.Logic.FO.coloredGraphLanguage ℕ) (Fin N) (Fin N)
      (Cslib.Logic.FO.coloredGraphStructure G colG)
      (Cslib.Logic.FO.coloredGraphStructure H colH) (d + 1) ∅
      (fun _ : Fin (d + 1) => e₀.symm x₀) (fun _ : Fin (d + 1) => e₁.symm x₁) :=
    bijPebbleWinsForever_coloredGraph_comap e₀ e₁ enc
      (Cslib.Logic.FO.bijPebbleWinsForever_coloredGraph_cfiGraphOn_zero_single H_haven hd_le hu₀
        (e₀ ∘ fun _ : Fin (d + 1) => e₀.symm x₀) (e₁ ∘ fun _ : Fin (d + 1) => e₁.symm x₁))
  have hnowidth : ¬ (coloredIsoCNF G H colG colH).RefutableInWidth d :=
    not_refutableInWidth_coloredIsoCNF_of_bijPebbleWinsForever hgame
  refine ⟨N, G, H, inferInstance, inferInstance, colG, colH, (le_max_left n _).trans hN_ge, hnoniso,
    fun cl hcl => (width_le_of_mem_coloredIsoCNF hcolG hcolH hcl).trans (by rw [hcMax_ge2]),
    by simpa only [Fintype.card_fin] using card_vars_coloredIsoCNF_le (G := G) (H := H) hcolH,
    not_satisfiable_coloredIsoCNF_of_isEmpty hnoniso colG colH, hnowidth, ?_, ?_, ?_⟩
  · intro w hw
    have hdw : d + 1 ≤ w := by
      by_contra hlt
      exact hnowidth (hw.mono (by omega))
    cast_linarith [hdw, hd1_gt]
  · intro s hs
    have hsp := le_clauseSpace_coloredIsoCNF_of_bijPebbleWinsForever hcolG hcolH hgame hs
    rw [hcMax_ge2] at hsp
    cast_linarith [hsp, hd1_gt]
  · intro s hs
    have hsize := exp_le_size_coloredIsoCNF_of_bijPebbleWinsForever hcolG hcolH hd1_ge hgame hs
    rw [hcMax_ge2, Fintype.card_fin] at hsize
    exact (exp_linear_size_le_bsw (by positivity) (by omega) hcW_pos hcWN_big hd1_gt).trans hsize

end ExpanderLowerBound

end CNF

end Cslib.Logic.PL
