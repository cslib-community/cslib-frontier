/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Basic
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Erdos
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Ramsey CNF formulas, query search problems, and exact small thresholds

This module defines the propositional Ramsey formula `RAMSEY_{N, k, l}` and the total query
search problem `RAMSEY(N, k, l)` over unordered edges of the complete graph `K_N`, connected
directly to `SimpleGraph.ramseyNumber` and `Cslib.Logic.PL.CNF`:

1. **Edge variables and graph correspondence**:
   - `Cslib.Complexity.Ramsey.RamseyEdge N`: unordered non-diagonal pairs of vertices in `Fin N`,
     together with `mkEdge`, `edgeVerts`, and `cliqueEdges`.
   - `graphOfColoring` and `coloringOfGraph`: bijection between `RamseyEdge N → Bool` and
     `SimpleGraph (Fin N)`.
2. **Ramsey CNF formula and total query search problem**:
   - `Cslib.Complexity.Ramsey.ramseyFormula N k l`: the CNF forbidding red (`true`) `k`-cliques
     and blue (`false`) `l`-independent sets. It is satisfiable iff
     `N < SimpleGraph.ramseyNumber k l` (`ramseyFormula_satisfiable_iff`).
   - `Cslib.Complexity.Ramsey.RamseyWitness N` and
     `Cslib.Complexity.Ramsey.ramseyQueryProblem N k l`: given `x : RamseyEdge N → Bool`, find a
     monochromatic `k`-clique (`isRed = true`) or `l`-independent set (`isRed = false`), which is
     total whenever `SimpleGraph.ramseyNumber k l ≤ N` (`exists_ramseyQueryProblem`) and
     corresponds to a falsified clause of `ramseyFormula N k l`
     (`ramseyQueryProblem_falsifies_clause`).
3. **Exact small Ramsey thresholds and classical bounds**:
   - `ramseyNumber_succ_succ_le_add`: `R(k + 1, l + 1) ≤ R(k, l + 1) + R(k + 1, l)` for
     `0 < k + l`.
   - `ramseyNumber_three_three` (`R(3, 3) = 6`), `ramseyNumber_three_four` (`R(3, 4) = 9`),
     `ramseyNumber_three_five` (`R(3, 5) = 14`), and `ramseyNumber_four_four` (`R(4, 4) = 18`),
     proved via explicit Cayley witness graphs on `ZMod 5`, `ZMod 8`, `ZMod 13`, and `ZMod 17`
     together with the neighborhood recurrence and degree-parity upper bounds.
   - `floor_two_rpow_half_succ_le_ramseyNumber`: `⌊2^(k/2)⌋ + 1 ≤ R(k, k)` for `k ≥ 3`,
     derived from `SimpleGraph.two_rpow_half_lt_ramseyNumber` [Erdos1947].

## Main definitions

* `Cslib.Complexity.Ramsey.RamseyEdge`: edge variables of `K_N`.
* `Cslib.Complexity.Ramsey.RamseyWitness`: structured monochromatic clique/independent-set witness.
* `Cslib.Complexity.Ramsey.ramseyFormula`: the CNF formula `RAMSEY_{N, k, l}`.
* `Cslib.Complexity.Ramsey.ramseyQueryProblem`: the query search problem `RAMSEY(N, k, l)`.

## Main results

* `Cslib.Complexity.Ramsey.ramseyFormula_satisfiable_iff`: satisfiability characterizes
  `N < SimpleGraph.ramseyNumber k l`.
* `Cslib.Complexity.Ramsey.exists_ramseyQueryProblem`: totality for `R(k, l) ≤ N`.
* `Cslib.Complexity.Ramsey.ramseyQueryProblem_falsifies_clause`: every solution yields a falsified
  clause of `ramseyFormula N k l`.
* `Cslib.Complexity.Ramsey.ramseyNumber_three_three`,
  `Cslib.Complexity.Ramsey.ramseyNumber_three_four`,
  `Cslib.Complexity.Ramsey.ramseyNumber_three_five`,
  `Cslib.Complexity.Ramsey.ramseyNumber_four_four`: exact small Ramsey thresholds.

## References

* [P. Erdős, G. Szekeres, *A combinatorial problem in geometry*][ErdosSzekeres1935]
* [P. Erdős, *Some remarks on the theory of graphs*][Erdos1947]
-/

public section

open Finset SimpleGraph Cslib.Logic.PL

namespace Cslib.Complexity.Ramsey

/-! ### Edge variables of `K_N` -/

/-- Unordered edges of the complete graph `K_N` on `Fin N`. -/
abbrev RamseyEdge (N : ℕ) := {e : Sym2 (Fin N) // ¬ e.IsDiag}

/-- Construct an edge variable from two distinct vertices `u ≠ v`. -/
@[expose] def mkEdge {N : ℕ} (u v : Fin N) (h : u ≠ v) : RamseyEdge N :=
  ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩

theorem mkEdge_comm {N : ℕ} {u v : Fin N} (h : u ≠ v) : mkEdge u v h = mkEdge v u h.symm :=
  Subtype.ext Sym2.eq_swap

/-- The two incident vertices of an edge `e : RamseyEdge N`. -/
@[expose] def edgeVerts {N : ℕ} (e : RamseyEdge N) : Finset (Fin N) :=
  Finset.univ.filter fun v => v ∈ e.val

@[simp] theorem mem_edgeVerts {N : ℕ} {e : RamseyEdge N} {v : Fin N} :
    v ∈ edgeVerts e ↔ v ∈ e.val := by
  simp [edgeVerts]

theorem edgeVerts_mkEdge {N : ℕ} {u v : Fin N} (h : u ≠ v) :
    edgeVerts (mkEdge u v h) = {u, v} := by
  ext w
  simp [edgeVerts, mkEdge, Sym2.mem_iff]

theorem exists_endpoints {N : ℕ} (e : RamseyEdge N) :
    ∃ u v : Fin N, ∃ h : u ≠ v, e = mkEdge u v h := by
  rcases e with ⟨e, hnd⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
    exact ⟨u, v, hne, rfl⟩

@[simp] theorem card_edgeVerts {N : ℕ} (e : RamseyEdge N) : #(edgeVerts e) = 2 := by
  obtain ⟨u, v, hne, rfl⟩ := exists_endpoints e
  rw [edgeVerts_mkEdge, Finset.card_pair hne]

/-- All edges of `K_N` with both endpoints inside `S`. -/
@[expose] def cliqueEdges {N : ℕ} (S : Finset (Fin N)) : Finset (RamseyEdge N) :=
  Finset.univ.filter fun e => edgeVerts e ⊆ S

@[simp] theorem mem_cliqueEdges {N : ℕ} {S : Finset (Fin N)} {e : RamseyEdge N} :
    e ∈ cliqueEdges S ↔ edgeVerts e ⊆ S := by
  simp [cliqueEdges]

theorem mkEdge_mem_cliqueEdges {N : ℕ} {S : Finset (Fin N)} {u v : Fin N} (h : u ≠ v) :
    mkEdge u v h ∈ cliqueEdges S ↔ u ∈ S ∧ v ∈ S := by
  simp [mem_cliqueEdges, edgeVerts_mkEdge, Finset.insert_subset_iff]

@[simp] theorem card_cliqueEdges {N : ℕ} (S : Finset (Fin N)) :
    #(cliqueEdges S) = (#S).choose 2 := by
  have hbij : #(cliqueEdges S) = #(S.offDiag.image (Function.uncurry Sym2.mk)) := by
    refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
    · intro e he
      obtain ⟨u, v, hne, rfl⟩ := exists_endpoints e
      obtain ⟨hu, hv⟩ := (mkEdge_mem_cliqueEdges hne).mp he
      exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, hne⟩, rfl⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro x hx
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hu, hv, hne⟩ := Finset.mem_offDiag.mp huv
      exact ⟨mkEdge u v hne, (mkEdge_mem_cliqueEdges hne).mpr ⟨hu, hv⟩, rfl⟩
  rw [hbij]
  exact Sym2.card_image_offDiag S

theorem card_ramseyEdge (N : ℕ) : Fintype.card (RamseyEdge N) = N.choose 2 := by
  have h : (Finset.univ : Finset (RamseyEdge N)) = cliqueEdges Finset.univ := by
    ext e; simp [mem_cliqueEdges]
  rw [← Finset.card_univ, h, card_cliqueEdges, Finset.card_univ, Fintype.card_fin]

/-! ### Correspondence with `SimpleGraph (Fin N)` -/

/-- Simple graph on `Fin N` whose edges are the pairs colored `true` (Red). -/
@[expose] def graphOfColoring {N : ℕ} (x : RamseyEdge N → Bool) : SimpleGraph (Fin N) where
  Adj u v := ∃ h : u ≠ v, x (mkEdge u v h) = true
  symm := ⟨fun u v ⟨h, hx⟩ => ⟨h.symm, by rwa [← mkEdge_comm h]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

instance instDecidableRelGraphOfColoring {N : ℕ} (x : RamseyEdge N → Bool) :
    DecidableRel (graphOfColoring x).Adj := fun u v =>
  if h : u = v then isFalse fun ⟨hne, _⟩ => hne h
  else if hx : x (mkEdge u v h) = true then isTrue ⟨h, hx⟩
  else isFalse fun ⟨_, hx'⟩ => hx hx'

/-- Edge coloring `RamseyEdge N → Bool` induced by a simple graph on `Fin N`. -/
@[expose] def coloringOfGraph {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    RamseyEdge N → Bool := fun e =>
  e.val.lift ⟨fun u v => decide (G.Adj u v), fun u v => by simp [G.adj_comm]⟩

@[simp] theorem coloringOfGraph_mkEdge {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {u v : Fin N} (h : u ≠ v) :
    coloringOfGraph G (mkEdge u v h) = decide (G.Adj u v) := rfl

@[simp] theorem graphOfColoring_coloringOfGraph {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    graphOfColoring (coloringOfGraph G) = G := by
  ext u v
  simp only [graphOfColoring, coloringOfGraph_mkEdge, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨G.ne_of_adj h, h⟩⟩

@[simp] theorem coloringOfGraph_graphOfColoring {N : ℕ} (x : RamseyEdge N → Bool) :
    coloringOfGraph (graphOfColoring x) = x := by
  funext e
  obtain ⟨u, v, hne, rfl⟩ := exists_endpoints e
  rw [coloringOfGraph_mkEdge]
  cases hx : x (mkEdge u v hne)
  · exact decide_eq_false fun ⟨_, h⟩ => Bool.false_ne_true (hx.symm.trans h)
  · exact decide_eq_true ⟨hne, hx⟩

theorem isClique_graphOfColoring_iff {N : ℕ} (x : RamseyEdge N → Bool) (S : Finset (Fin N)) :
    (graphOfColoring x).IsClique (S : Set (Fin N)) ↔ ∀ e ∈ cliqueEdges S, x e = true := by
  constructor
  · intro h e he
    obtain ⟨u, v, hne, rfl⟩ := exists_endpoints e
    obtain ⟨hu, hv⟩ := (mkEdge_mem_cliqueEdges hne).mp he
    exact (h hu hv hne).2
  · intro h u hu v hv hne
    exact ⟨hne, h (mkEdge u v hne) ((mkEdge_mem_cliqueEdges hne).mpr ⟨hu, hv⟩)⟩

theorem isIndepSet_graphOfColoring_iff {N : ℕ} (x : RamseyEdge N → Bool) (S : Finset (Fin N)) :
    (graphOfColoring x).IsIndepSet (S : Set (Fin N)) ↔ ∀ e ∈ cliqueEdges S, x e = false := by
  constructor
  · intro h e he
    obtain ⟨u, v, hne, rfl⟩ := exists_endpoints e
    obtain ⟨hu, hv⟩ := (mkEdge_mem_cliqueEdges hne).mp he
    exact Bool.eq_false_iff.mpr fun ht => h hu hv hne ⟨hne, ht⟩
  · intro h u hu v hv hne ⟨_, ht⟩
    have hf := h (mkEdge u v hne) ((mkEdge_mem_cliqueEdges hne).mpr ⟨hu, hv⟩)
    exact Bool.false_ne_true (hf.symm.trans ht)

/-! ### The Ramsey CNF formula `RAMSEY_{N, k, l}` and search problem `RAMSEY(N, k, l)` -/

/-- The all-negative clause forbidding a red (`true`) clique on `S`. -/
@[expose] noncomputable def redCliqueClause {N : ℕ} (S : Finset (Fin N)) : Clause (RamseyEdge N) :=
  (cliqueEdges S).toList.map fun e => (e, false)

/-- The all-positive clause forbidding a blue (`false`) independent set on `T`. -/
@[expose] noncomputable def blueCliqueClause {N : ℕ} (T : Finset (Fin N)) :
    Clause (RamseyEdge N) :=
  (cliqueEdges T).toList.map fun e => (e, true)

/-- The Ramsey CNF formula `RAMSEY_{N, k, l}` over edge variables `RamseyEdge N`:
forbids every red `k`-clique and every blue `l`-independent set. -/
@[expose] noncomputable def ramseyFormula (N k l : ℕ) : CNF (RamseyEdge N) :=
  ((Finset.powersetCard k (Finset.univ : Finset (Fin N))).toList.map redCliqueClause) ++
    ((Finset.powersetCard l (Finset.univ : Finset (Fin N))).toList.map blueCliqueClause)

private theorem mem_map_cliqueEdges {N : ℕ} {S : Finset (Fin N)} {pol : Bool}
    {lit : Literal (RamseyEdge N)} :
    lit ∈ (cliqueEdges S).toList.map (fun e => (e, pol)) ↔ lit.1 ∈ cliqueEdges S ∧ lit.2 = pol := by
  simp only [List.mem_map, Finset.mem_toList]
  exact ⟨by rintro ⟨e, he, rfl⟩; exact ⟨he, rfl⟩,
    by rintro ⟨he, hb⟩; exact ⟨lit.1, he, Prod.ext rfl hb.symm⟩⟩

private theorem width_map_cliqueEdges {N : ℕ} (S : Finset (Fin N)) (pol : Bool) :
    Clause.width ((cliqueEdges S).toList.map fun e => (e, pol)) = (#S).choose 2 := by
  have heq : ((cliqueEdges S).toList.map fun e => (e, pol)).toFinset =
      (cliqueEdges S).image (·, pol) := by
    ext ⟨e, b⟩
    simp only [List.mem_toFinset, mem_map_cliqueEdges, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨he, hb⟩ => ⟨e, he, rfl, hb.symm⟩, fun ⟨e', he', h1, h2⟩ => ⟨h1 ▸ he', h2.symm⟩⟩
  rw [Clause.width, heq, Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h]
  exact card_cliqueEdges S

private theorem eval_map_cliqueEdges_eq_false_iff {N : ℕ} (x : RamseyEdge N → Bool)
    (S : Finset (Fin N)) (pol : Bool) :
    Clause.eval x ((cliqueEdges S).toList.map fun e => (e, pol)) = false ↔
      ∀ e ∈ cliqueEdges S, x e = !pol := by
  let cl : Clause (RamseyEdge N) := (cliqueEdges S).toList.map fun e => (e, pol)
  change cl.eval x = false ↔ _
  constructor
  · intro hf e he
    have hnot : ¬ cl.eval x = true := by simp [hf]
    rw [Clause.eval_eq_true_iff] at hnot
    push Not at hnot
    have hlit := hnot (e, pol) (mem_map_cliqueEdges.mpr ⟨he, rfl⟩)
    cases pol <;> cases hx : x e <;> simp_all
  · intro h
    cases hev : cl.eval x
    · rfl
    · obtain ⟨lit, hlit, hsat⟩ := (Clause.eval_eq_true_iff _ _).mp hev
      obtain ⟨he, hpol⟩ := mem_map_cliqueEdges.mp hlit
      have hx := h lit.1 he
      cases pol <;> simp_all

theorem mem_redCliqueClause {N : ℕ} {S : Finset (Fin N)} {lit : Literal (RamseyEdge N)} :
    lit ∈ redCliqueClause S ↔ lit.1 ∈ cliqueEdges S ∧ lit.2 = false :=
  mem_map_cliqueEdges

theorem mem_blueCliqueClause {N : ℕ} {T : Finset (Fin N)} {lit : Literal (RamseyEdge N)} :
    lit ∈ blueCliqueClause T ↔ lit.1 ∈ cliqueEdges T ∧ lit.2 = true :=
  mem_map_cliqueEdges

theorem mem_ramseyFormula_iff {N k l : ℕ} {c : Clause (RamseyEdge N)} :
    c ∈ ramseyFormula N k l ↔
      (∃ S : Finset (Fin N), #S = k ∧ c = redCliqueClause S) ∨
        (∃ T : Finset (Fin N), #T = l ∧ c = blueCliqueClause T) := by
  simp only [ramseyFormula, List.mem_append, List.mem_map, Finset.mem_toList,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor <;> rintro (⟨S, hS, rfl⟩ | ⟨T, hT, rfl⟩)
  · exact Or.inl ⟨S, hS, rfl⟩
  · exact Or.inr ⟨T, hT, rfl⟩
  · exact Or.inl ⟨S, hS, rfl⟩
  · exact Or.inr ⟨T, hT, rfl⟩

theorem redCliqueClause_mem_ramseyFormula {N k l : ℕ} {S : Finset (Fin N)} (hS : #S = k) :
    redCliqueClause S ∈ ramseyFormula N k l :=
  mem_ramseyFormula_iff.mpr (Or.inl ⟨S, hS, rfl⟩)

theorem blueCliqueClause_mem_ramseyFormula {N k l : ℕ} {T : Finset (Fin N)} (hT : #T = l) :
    blueCliqueClause T ∈ ramseyFormula N k l :=
  mem_ramseyFormula_iff.mpr (Or.inr ⟨T, hT, rfl⟩)

@[simp] theorem width_redCliqueClause {N : ℕ} (S : Finset (Fin N)) :
    (redCliqueClause S).width = (#S).choose 2 :=
  width_map_cliqueEdges S false

@[simp] theorem width_blueCliqueClause {N : ℕ} (T : Finset (Fin N)) :
    (blueCliqueClause T).width = (#T).choose 2 :=
  width_map_cliqueEdges T true

@[simp] theorem length_redCliqueClause {N : ℕ} (S : Finset (Fin N)) :
    (redCliqueClause S).length = (#S).choose 2 := by
  simp [redCliqueClause]

@[simp] theorem length_blueCliqueClause {N : ℕ} (T : Finset (Fin N)) :
    (blueCliqueClause T).length = (#T).choose 2 := by
  simp [blueCliqueClause]

theorem ramseyFormula_nodup_vars {N k l : ℕ} {c : Clause (RamseyEdge N)}
    (hc : c ∈ ramseyFormula N k l) : (c.map Prod.fst).Nodup := by
  rcases mem_ramseyFormula_iff.mp hc with ⟨S, _, rfl⟩ | ⟨T, _, rfl⟩
  · simpa [redCliqueClause, List.map_map, Function.comp_def] using
      Finset.nodup_toList (cliqueEdges S)
  · simpa [blueCliqueClause, List.map_map, Function.comp_def] using
      Finset.nodup_toList (cliqueEdges T)

theorem eval_redCliqueClause_eq_false_iff {N : ℕ} (x : RamseyEdge N → Bool) (S : Finset (Fin N)) :
    (redCliqueClause S).eval x = false ↔ (graphOfColoring x).IsClique (S : Set (Fin N)) :=
  (eval_map_cliqueEdges_eq_false_iff x S false).trans (isClique_graphOfColoring_iff x S).symm

theorem eval_blueCliqueClause_eq_false_iff {N : ℕ} (x : RamseyEdge N → Bool)
    (T : Finset (Fin N)) :
    (blueCliqueClause T).eval x = false ↔ (graphOfColoring x).IsIndepSet (T : Set (Fin N)) :=
  (eval_map_cliqueEdges_eq_false_iff x T true).trans (isIndepSet_graphOfColoring_iff x T).symm

/-- `x` satisfies `ramseyFormula N k l` iff `graphOfColoring x` is `k`-clique-free and
`l`-independent-set-free. -/
theorem ramseyFormula_eval_iff {N k l : ℕ} (x : RamseyEdge N → Bool) :
    (ramseyFormula N k l).eval x = true ↔
      (graphOfColoring x).CliqueFree k ∧ (graphOfColoring x).IndepSetFree l := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h
    refine ⟨fun S hS => ?_, fun T hT => ?_⟩
    · have ht := h _ (redCliqueClause_mem_ramseyFormula hS.card_eq)
      have hf := (eval_redCliqueClause_eq_false_iff x S).mpr hS.isClique
      exact Bool.false_ne_true (hf.symm.trans ht)
    · have ht := h _ (blueCliqueClause_mem_ramseyFormula hT.card_eq)
      have hf := (eval_blueCliqueClause_eq_false_iff x T).mpr hT.isIndepSet
      exact Bool.false_ne_true (hf.symm.trans ht)
  · rintro ⟨hcf, hif⟩ c hc
    rcases mem_ramseyFormula_iff.mp hc with ⟨S, hS, rfl⟩ | ⟨T, hT, rfl⟩
    · cases hev : (redCliqueClause S).eval x
      · exact absurd ⟨(eval_redCliqueClause_eq_false_iff x S).mp hev, hS⟩ (hcf S)
      · rfl
    · cases hev : (blueCliqueClause T).eval x
      · exact absurd ⟨(eval_blueCliqueClause_eq_false_iff x T).mp hev, hT⟩ (hif T)
      · rfl

/-- `ramseyFormula N k l` is satisfiable iff `N < SimpleGraph.ramseyNumber k l`. -/
theorem ramseyFormula_satisfiable_iff {N k l : ℕ} :
    (ramseyFormula N k l).Satisfiable ↔ N < SimpleGraph.ramseyNumber k l := by
  have hcard := SimpleGraph.card_lt_ramseyNumber_iff (V := Fin N) (k := k) (l := l)
  rw [Fintype.card_fin] at hcard
  rw [hcard]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨graphOfColoring x, (ramseyFormula_eval_iff x).mp hx⟩
  · rintro ⟨G, hcf, hif⟩
    classical
    refine ⟨coloringOfGraph G, (ramseyFormula_eval_iff _).mpr ?_⟩
    simpa [graphOfColoring_coloringOfGraph] using And.intro hcf hif

/-- A witness for the Ramsey search problem `RAMSEY(N, k, l)`: a vertex subset `verts` together
with its claimed monochromatic color (`isRed = true` for a red clique, `isRed = false` for a
blue independent set). -/
structure RamseyWitness (N : ℕ) where
  /-- The vertex subset forming the candidate clique or independent set. -/
  verts : Finset (Fin N)
  /-- Claimed color: `true` for a red clique, `false` for a blue independent set. -/
  isRed : Bool

/-- The Ramsey total query search problem `RAMSEY(N, k, l)`: given a `2`-coloring
`x : RamseyEdge N → Bool`, find a `RamseyWitness N` whose `verts` is either a red `k`-clique
(`isRed = true`) or a blue `l`-independent set (`isRed = false`). -/
@[expose] def ramseyQueryProblem (N k l : ℕ) (x : RamseyEdge N → Bool)
    (w : RamseyWitness N) : Prop :=
  (w.isRed = true ∧ (graphOfColoring x).IsNClique k w.verts) ∨
    (w.isRed = false ∧ (graphOfColoring x).IsNIndepSet l w.verts)

/-- Totality of `RAMSEY(N, k, l)` whenever `SimpleGraph.ramseyNumber k l ≤ N`. -/
theorem exists_ramseyQueryProblem {N k l : ℕ} (hN : SimpleGraph.ramseyNumber k l ≤ N)
    (x : RamseyEdge N → Bool) :
    ∃ w : RamseyWitness N, ramseyQueryProblem N k l x w := by
  have h := SimpleGraph.exists_isNClique_or_isNIndepSet (graphOfColoring x)
    (by simpa [Fintype.card_fin] using hN)
  rcases h with ⟨S, hS⟩ | ⟨T, hT⟩
  · exact ⟨⟨S, true⟩, Or.inl ⟨rfl, hS⟩⟩
  · exact ⟨⟨T, false⟩, Or.inr ⟨rfl, hT⟩⟩

/-- Every valid `RAMSEY(N, k, l)` solution `w` corresponds to a falsified axiom clause of
`ramseyFormula N k l`. -/
theorem ramseyQueryProblem_falsifies_clause {N k l : ℕ} {x : RamseyEdge N → Bool}
    {w : RamseyWitness N} (hw : ramseyQueryProblem N k l x w) :
    let cl := if w.isRed then redCliqueClause w.verts else blueCliqueClause w.verts
    cl ∈ ramseyFormula N k l ∧ cl.eval x = false := by
  rcases hw with ⟨h1, hcl⟩ | ⟨h0, hind⟩
  · simp only [h1, ↓reduceIte]
    exact ⟨redCliqueClause_mem_ramseyFormula hcl.card_eq,
      (eval_redCliqueClause_eq_false_iff x w.verts).mpr hcl.isClique⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    exact ⟨blueCliqueClause_mem_ramseyFormula hind.card_eq,
      (eval_blueCliqueClause_eq_false_iff x w.verts).mpr hind.isIndepSet⟩

/-! ### Classical Ramsey bounds and exact small thresholds -/

/-- `k ≤ R(k, l)` whenever `2 ≤ l` (the complete graph on `k - 1` vertices has no `k`-clique and
no `l`-independent set). -/
theorem le_ramseyNumber_left {k l : ℕ} (hl : 2 ≤ l) : k ≤ SimpleGraph.ramseyNumber k l := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  · have hlt : k - 1 < SimpleGraph.ramseyNumber k l := by
      have h := (SimpleGraph.card_lt_ramseyNumber_iff (V := Fin (k - 1)) (k := k) (l := l)).mpr
      rw [Fintype.card_fin] at h
      refine h ⟨⊤, fun s hs => ?_, fun s hs => ?_⟩
      · have hle : #s ≤ Fintype.card (Fin (k - 1)) := Finset.card_le_univ s
        rw [hs.card_eq, Fintype.card_fin] at hle
        omega
      · obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (by rw [hs.card_eq]; omega)
        exact hs.isIndepSet hu hv hne hne
    omega

/-- `l ≤ R(k, l)` whenever `2 ≤ k`. -/
theorem le_ramseyNumber_right {k l : ℕ} (hk : 2 ≤ k) : l ≤ SimpleGraph.ramseyNumber k l := by
  rw [SimpleGraph.ramseyNumber_comm]
  exact le_ramseyNumber_left hk

/-- Integer floor form of Erdős's lower bound: `⌊2^(k/2)⌋ + 1 ≤ R(k, k)` for `k ≥ 3`
[Erdos1947]. -/
theorem floor_two_rpow_half_succ_le_ramseyNumber {k : ℕ} (hk : 3 ≤ k) :
    Nat.floor ((2 : ℝ) ^ ((k : ℝ) / 2)) + 1 ≤ SimpleGraph.ramseyNumber k k := by
  have hlt : (Nat.floor ((2 : ℝ) ^ ((k : ℝ) / 2)) : ℝ) < (SimpleGraph.ramseyNumber k k : ℝ) :=
    (Nat.floor_le (by positivity)).trans_lt (SimpleGraph.two_rpow_half_lt_ramseyNumber hk)
  exact_mod_cast hlt

/-- Shared neighborhood-split helper: if `v` has at least `R(k, l + 1)` neighbors or at least
`R(k + 1, l)` non-neighbors, then `G` has a `(k + 1)`-clique or an `(l + 1)`-independent set. -/
private theorem exists_clique_or_indep_of_vert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k l : ℕ} (v : V)
    (h : SimpleGraph.ramseyNumber k (l + 1) ≤ #(G.neighborFinset v) ∨
      SimpleGraph.ramseyNumber (k + 1) l ≤
        #((Finset.univ.erase v).filter fun w => ¬ G.Adj v w)) :
    (∃ s, G.IsNClique (k + 1) s) ∨ (∃ s, G.IsNIndepSet (l + 1) s) := by
  rcases h with hR | hB
  · let A := G.neighborFinset v
    rcases SimpleGraph.exists_isNClique_or_isNIndepSet (k := k) (l := l + 1)
        (G.induce (A : Set V)) (by simpa only [Finset.coe_sort_coe, Fintype.card_coe] using hR) with
      ⟨s, hs⟩ | ⟨s, hs⟩
    · let t := s.map ⟨Subtype.val, Subtype.val_injective⟩
      have hvt : v ∉ t := fun hv => by
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hv
        exact G.ne_of_adj ((G.mem_neighborFinset v a.val).mp a.property) ha.symm
      refine Or.inl ⟨insert v t, ⟨?_, by
        rw [Finset.card_insert_of_notMem hvt]; simp [t, hs.card_eq]⟩⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨b', _, rfl⟩ := Finset.mem_map.mp hb'
        exact (G.mem_neighborFinset a b'.val).mp b'.property
      · obtain ⟨a', _, rfl⟩ := Finset.mem_map.mp ha'
        exact ((G.mem_neighborFinset b a'.val).mp a'.property).symm
      · obtain ⟨a', ha'', rfl⟩ := Finset.mem_map.mp ha'
        obtain ⟨b', hb'', rfl⟩ := Finset.mem_map.mp hb'
        exact hs.isClique ha'' hb'' fun h => hab (congrArg Subtype.val h)
    · refine Or.inr ⟨s.map ⟨Subtype.val, Subtype.val_injective⟩, ⟨?_, by simp [hs.card_eq]⟩⟩
      intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
      exact hs.isIndepSet ha' hb' fun h => hab (congrArg Subtype.val h)
  · let B := (Finset.univ.erase v).filter fun w => ¬ G.Adj v w
    rcases SimpleGraph.exists_isNClique_or_isNIndepSet (k := k + 1) (l := l)
        (G.induce (B : Set V)) (by simpa [Fintype.card_coe] using hB) with ⟨s, hs⟩ | ⟨s, hs⟩
    · refine Or.inl ⟨s.map ⟨Subtype.val, Subtype.val_injective⟩, ⟨?_, by simp [hs.card_eq]⟩⟩
      intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
      exact hs.isClique ha' hb' fun h => hab (congrArg Subtype.val h)
    · let t := s.map ⟨Subtype.val, Subtype.val_injective⟩
      have hvt : v ∉ t := fun hv => by
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hv
        exact (Finset.mem_erase.mp (Finset.mem_filter.mp a.property).1).1 ha
      refine Or.inr ⟨insert v t, ⟨?_, by
        rw [Finset.card_insert_of_notMem hvt]; simp [t, hs.card_eq]⟩⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨b', _, rfl⟩ := Finset.mem_map.mp hb'
        exact (Finset.mem_filter.mp b'.property).2
      · obtain ⟨a', _, rfl⟩ := Finset.mem_map.mp ha'
        exact fun h => (Finset.mem_filter.mp a'.property).2 h.symm
      · obtain ⟨a', ha'', rfl⟩ := Finset.mem_map.mp ha'
        obtain ⟨b', hb'', rfl⟩ := Finset.mem_map.mp hb'
        exact hs.isIndepSet ha'' hb'' fun h => hab (congrArg Subtype.val h)

/-- Helper: `#(neighborFinset v) + #((univ.erase v).filter (¬ G.Adj v ·)) = Fintype.card V - 1`. -/
private theorem card_neighbor_add_nonneighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #(G.neighborFinset v) + #((Finset.univ.erase v).filter fun w => ¬ G.Adj v w) =
      Fintype.card V - 1 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase v) (G.Adj v)
  have hnb : (Finset.univ.erase v).filter (G.Adj v) = G.neighborFinset v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      G.mem_neighborFinset]
    exact ⟨And.right, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
  rw [hnb] at hpart
  simpa [Finset.card_erase_of_mem] using hpart

private theorem ramseyNumber_pos {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    1 ≤ SimpleGraph.ramseyNumber k l := by
  have hlt : 0 < SimpleGraph.ramseyNumber k l := by
    have h := (SimpleGraph.card_lt_ramseyNumber_iff (V := Fin 0) (k := k) (l := l)).mpr
    rw [Fintype.card_fin] at h
    refine h ⟨⊥, fun s hs => ?_, fun s hs => ?_⟩
    · have := Finset.card_le_univ s; rw [hs.card_eq, Fintype.card_fin] at this; omega
    · have := Finset.card_le_univ s; rw [hs.card_eq, Fintype.card_fin] at this; omega
  omega

/-- Classical neighborhood recurrence `R(k + 1, l + 1) ≤ R(k, l + 1) + R(k + 1, l)` whenever
`0 < k + l` (necessary since `R(1, 1) = 1 > 0 = R(0, 1) + R(1, 0)`). -/
theorem ramseyNumber_succ_succ_le_add {k l : ℕ} (hkl : 0 < k + l) :
    SimpleGraph.ramseyNumber (k + 1) (l + 1) ≤
      SimpleGraph.ramseyNumber k (l + 1) + SimpleGraph.ramseyNumber (k + 1) l := by
  set M := SimpleGraph.ramseyNumber k (l + 1) + SimpleGraph.ramseyNumber (k + 1) l
  have hMpos : 0 < M := by
    by_cases hk : 1 ≤ k
    · have := ramseyNumber_pos hk (by omega : 1 ≤ l + 1); omega
    · have := ramseyNumber_pos (by omega : 1 ≤ k + 1) (by omega : 1 ≤ l); omega
  rw [← Fintype.card_fin M, SimpleGraph.ramseyNumber_le_card_iff]
  intro G
  classical
  have hsplit := card_neighbor_add_nonneighbor G (⟨0, hMpos⟩ : Fin M)
  rw [Fintype.card_fin] at hsplit
  refine exists_clique_or_indep_of_vert G (k := k) (l := l) ⟨0, hMpos⟩ ?_
  omega

private theorem ramseyNumber_two_right (l : ℕ) : SimpleGraph.ramseyNumber 2 l = l := by
  rcases l with _ | l
  · exact Nat.eq_zero_of_le_zero ((Fintype.card_fin 0 ▸
      SimpleGraph.ramseyNumber_le_card_iff (V := Fin 0)).mpr fun _ =>
      Or.inr ⟨∅, by simp [isNIndepSet_iff]⟩)
  · refine le_antisymm ?_ (le_ramseyNumber_right le_rfl)
    simpa [Nat.choose_one_right, Nat.add_comm] using SimpleGraph.ramseyNumber_succ_succ_le 1 l

/-- Cayley graph on `ZMod M` defined by a symmetric subset `S` not containing `0`. -/
private def cayleyGraph {M : ℕ} (S : Finset (ZMod M)) (h0 : (0 : ZMod M) ∉ S)
    (hsym : ∀ a ∈ S, -a ∈ S) : SimpleGraph (ZMod M) where
  Adj u v := v - u ∈ S
  symm := ⟨fun u v h => by
    have hneg : -(v - u) ∈ S := hsym (v - u) h
    simpa [neg_sub] using hneg⟩
  loopless := ⟨fun u hu => h0 (by simpa using hu)⟩

/-- A `3`-clique in `cayleyGraph S` is ruled out whenever `S` is sum-free. -/
private theorem cayleyGraph_cliqueFree_three {M : ℕ} {S : Finset (ZMod M)}
    {h0 : (0 : ZMod M) ∉ S} {hsym : ∀ a ∈ S, -a ∈ S}
    (hsum : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) :
    (cayleyGraph S h0 hsym).CliqueFree 3 := by
  intro t ht
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have h1 : v - u ∈ S := ht.isClique (by simp) (by simp) huv
  have h2 : w - v ∈ S := ht.isClique (by simp) (by simp) hvw
  have h3 : w - u ∈ S := ht.isClique (by simp) (by simp) huw
  have heq : (v - u) + (w - v) = w - u := by ring
  exact hsum (v - u) h1 (w - v) h2 (heq ▸ h3)

/-- Translation invariance of `cayleyGraph` lets us assume `0 ∈ t` in any independent set. -/
private theorem cayleyGraph_indepSet_translate {M : ℕ} {S : Finset (ZMod M)}
    {h0 : (0 : ZMod M) ∉ S} {hsym : ∀ a ∈ S, -a ∈ S} {l : ℕ} (hl : 1 ≤ l)
    {t : Finset (ZMod M)} (ht : (cayleyGraph S h0 hsym).IsNIndepSet l t) :
    ∃ t' : Finset (ZMod M), (cayleyGraph S h0 hsym).IsNIndepSet l t' ∧ (0 : ZMod M) ∈ t' := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [ht.card_eq]; omega)
  let t' : Finset (ZMod M) := t.image (· - a)
  have hinj : Function.Injective (fun x : ZMod M => x - a) := sub_left_injective
  refine ⟨t', ⟨?_, by rw [Finset.card_image_of_injective t hinj, ht.card_eq]⟩,
    Finset.mem_image.mpr ⟨a, ha, sub_self a⟩⟩
  intro x hx y hy hxy hadj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  have huv : u ≠ v := fun h => hxy (congrArg (· - a) h)
  have hadj' : v - u ∈ S := by
    have : (v - a) - (u - a) = v - u := by ring
    exact this ▸ hadj
  exact ht.isIndepSet hu hv huv hadj'

/-- Helper: an independent set in `cayleyGraph S` meets any red edge `{x, y}` in at most one
vertex. -/
private theorem indep_pair_inter_le_one {M : ℕ} {S : Finset (ZMod M)}
    {h0 : (0 : ZMod M) ∉ S} {hsym : ∀ a ∈ S, -a ∈ S} {R : Finset (ZMod M)}
    (hR : (cayleyGraph S h0 hsym).IsIndepSet (R : Set (ZMod M)))
    {x y : ZMod M} (hxy : y - x ∈ S) :
    #(R ∩ ({x, y} : Finset (ZMod M))) ≤ 1 := by
  by_contra hgt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hgt)
  have haR := (Finset.mem_inter.mp ha).1
  have hbR := (Finset.mem_inter.mp hb).1
  have haP := Finset.mem_insert.mp (Finset.mem_inter.mp ha).2
  have hbP := Finset.mem_insert.mp (Finset.mem_inter.mp hb).2
  rcases haP with rfl | haP <;> rcases hbP with rfl | hbP
  · exact hab rfl
  · obtain rfl := Finset.mem_singleton.mp hbP
    exact hR haR hbR hab hxy
  · obtain rfl := Finset.mem_singleton.mp haP
    exact hR haR hbR hab (by simpa [cayleyGraph, neg_sub] using hsym _ hxy)
  · obtain rfl := Finset.mem_singleton.mp haP
    obtain rfl := Finset.mem_singleton.mp hbP
    exact hab rfl

/-- Exact Ramsey threshold `R(3, 3) = 6`. -/
theorem ramseyNumber_three_three : SimpleGraph.ramseyNumber 3 3 = 6 := by
  refine le_antisymm (SimpleGraph.ramseyNumber_succ_succ_le 2 2) ?_
  have hlt := (SimpleGraph.card_lt_ramseyNumber_iff (V := ZMod 5) (k := 3) (l := 3)).mpr
  rw [ZMod.card 5] at hlt
  let S : Finset (ZMod 5) := {1, 4}
  have hcheck : ∀ u v : ZMod 5, u ≠ 0 → v ≠ 0 → u ≠ v → u ∉ S → v ∉ S → v - u ∉ S → False := by
    decide
  refine hlt ⟨cayleyGraph S (by decide) (by decide), cayleyGraph_cliqueFree_three (by decide), ?_⟩
  intro t ht
  obtain ⟨t', ht', h0t'⟩ := cayleyGraph_indepSet_translate (by decide) ht
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp
    (by rw [Finset.card_erase_of_mem h0t', ht'.card_eq]; decide : 1 < #(t'.erase 0))
  obtain ⟨hu0, hut⟩ := Finset.mem_erase.mp hu
  obtain ⟨hv0, hvt⟩ := Finset.mem_erase.mp hv
  exact hcheck u v hu0 hv0 huv
    (by simpa [cayleyGraph] using ht'.isIndepSet h0t' hut hu0.symm)
    (by simpa [cayleyGraph] using ht'.isIndepSet h0t' hvt hv0.symm)
    (ht'.isIndepSet hut hvt huv)

/-- Upper bound `R(3, 4) ≤ 9` via degree-parity (no `3`-regular graph on `9` vertices). -/
private theorem ramseyNumber_three_four_le : SimpleGraph.ramseyNumber 3 4 ≤ 9 := by
  rw [← Fintype.card_fin 9, SimpleGraph.ramseyNumber_le_card_iff]
  intro G
  classical
  by_contra hno
  have hdeg : ∀ v : Fin 9, G.degree v = 3 := by
    intro v
    have hsplit := card_neighbor_add_nonneighbor G v
    rw [Fintype.card_fin, G.card_neighborFinset_eq_degree] at hsplit
    have hle : G.degree v ≤ 3 := by
      by_contra hgt
      exact hno (exists_clique_or_indep_of_vert G (k := 2) (l := 3) v
        (Or.inl (by rw [ramseyNumber_two_right, G.card_neighborFinset_eq_degree]; omega)))
    have hge : 3 ≤ G.degree v := by
      by_contra hlt
      exact hno (exists_clique_or_indep_of_vert G (k := 2) (l := 3) v
        (Or.inr (by rw [ramseyNumber_three_three]; omega)))
    omega
  have hsum : ∑ v : Fin 9, G.degree v = 27 := by
    calc ∑ v : Fin 9, G.degree v = ∑ _v : Fin 9, 3 := Finset.sum_congr rfl fun v _ => hdeg v
      _ = 27 := by simp
  have heven := G.sum_degrees_eq_twice_card_edges
  omega

/-- Shared red-pair covering lemma for Cayley graphs: if `R` is an independent set covered by a
list `ps` of red pairs, then `#R ≤ ps.length`, and equality forces every pair to meet `R`. -/
private theorem indep_card_le_pairs_and_hits {M : ℕ} {S : Finset (ZMod M)}
    {h0 : (0 : ZMod M) ∉ S} {hsym : ∀ a ∈ S, -a ∈ S} {R : Finset (ZMod M)}
    (hR : (cayleyGraph S h0 hsym).IsIndepSet (R : Set (ZMod M)))
    (ps : List (ZMod M × ZMod M))
    (hred : ∀ p ∈ ps, p.2 - p.1 ∈ S)
    (hcov : ∀ u ∈ R, ∃ p ∈ ps, u = p.1 ∨ u = p.2) :
    #R ≤ ps.length ∧ (#R = ps.length → ∀ p ∈ ps, p.1 ∈ R ∨ p.2 ∈ R) := by
  have hle : #R ≤ (ps.map fun p => #(R ∩ ({p.1, p.2} : Finset (ZMod M)))).sum := by
    have hsub : R ⊆ ps.foldr (fun p acc => (R ∩ {p.1, p.2}) ∪ acc) ∅ := by
      intro u hu
      obtain ⟨p, hp, hup⟩ := hcov u hu
      clear hcov hred
      induction ps with
      | nil => cases hp
      | cons q qs ih =>
        simp only [List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.mp hp with rfl | hq
        · left; exact Finset.mem_inter.mpr ⟨hu, by simpa using hup⟩
        · right; exact ih hq
    refine (Finset.card_le_card hsub).trans ?_
    clear hcov hred hsub
    induction ps with
    | nil => simp
    | cons q qs ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)
  have h1 : ∀ p ∈ ps, #(R ∩ ({p.1, p.2} : Finset (ZMod M))) ≤ 1 := fun p hp =>
    indep_pair_inter_le_one hR (hred p hp)
  have hbd : ∀ l : List (ZMod M × ZMod M),
      (∀ q ∈ l, #(R ∩ ({q.1, q.2} : Finset (ZMod M))) ≤ 1) →
      (l.map fun q => #(R ∩ ({q.1, q.2} : Finset (ZMod M)))).sum ≤ l.length := by
    intro l; induction l with
    | nil => simp
    | cons q qs ih =>
      intro hq; simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := hq q (List.mem_cons_self ..)
      have := ih fun r hr => hq r (List.mem_cons_of_mem _ hr); omega
  refine ⟨hle.trans (hbd ps h1), fun heq p hp => ?_⟩
  have hpos : 0 < #(R ∩ ({p.1, p.2} : Finset (ZMod M))) := by
    by_contra h0'
    have hzero : #(R ∩ ({p.1, p.2} : Finset (ZMod M))) = 0 := by omega
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hp
    have hpre := hbd pre fun q hq => h1 q (by simp [hq])
    have hpost := hbd post fun q hq => h1 q (by simp [hq])
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      List.length_append, List.length_cons, hzero] at hle heq
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  rcases Finset.mem_insert.mp (Finset.mem_inter.mp ha).2 with rfl | ha'
  · exact Or.inl (Finset.mem_inter.mp ha).1
  · exact Or.inr (Finset.mem_singleton.mp ha' ▸ (Finset.mem_inter.mp ha).1)

/-- Translate any `l`-independent set in `cayleyGraph S` to contain `0`, erase `0`, and apply
`indep_card_le_pairs_and_hits`. -/
private theorem cayleyGraph_indep_exists_erased {M : ℕ} {S : Finset (ZMod M)}
    {h0 : (0 : ZMod M) ∉ S} {hsym : ∀ a ∈ S, -a ∈ S} {l : ℕ} (hl : 1 ≤ l)
    (ps : List (ZMod M × ZMod M))
    (hred : ∀ p ∈ ps, p.2 - p.1 ∈ S)
    (hcov : ∀ u : ZMod M, u ≠ 0 → u ∉ S → ∃ p ∈ ps, u = p.1 ∨ u = p.2)
    {t : Finset (ZMod M)} (ht : (cayleyGraph S h0 hsym).IsNIndepSet l t) :
    ∃ R : Finset (ZMod M), (cayleyGraph S h0 hsym).IsIndepSet (R : Set (ZMod M)) ∧
      #R = l - 1 ∧ #R ≤ ps.length ∧ (#R = ps.length → ∀ p ∈ ps, p.1 ∈ R ∨ p.2 ∈ R) := by
  obtain ⟨t', ht', h0t'⟩ := cayleyGraph_indepSet_translate hl ht
  let R := t'.erase 0
  have hRind : (cayleyGraph S h0 hsym).IsIndepSet (R : Set (ZMod M)) :=
    ht'.isIndepSet.mono (Finset.erase_subset 0 t')
  have hRcard : #R = l - 1 := by rw [Finset.card_erase_of_mem h0t', ht'.card_eq]
  have hpair := indep_card_le_pairs_and_hits hRind ps hred fun u hu => by
    obtain ⟨hu0, hut⟩ := Finset.mem_erase.mp hu
    exact hcov u hu0 (by simpa [cayleyGraph] using ht'.isIndepSet h0t' hut hu0.symm)
  exact ⟨R, hRind, hRcard, hpair.1, hpair.2⟩

/-- Exact Ramsey threshold `R(3, 4) = 9` (witnessed by `Cay(ZMod 8, {1, 4, 7})`). -/
theorem ramseyNumber_three_four : SimpleGraph.ramseyNumber 3 4 = 9 := by
  refine le_antisymm ramseyNumber_three_four_le ?_
  have hlt := (SimpleGraph.card_lt_ramseyNumber_iff (V := ZMod 8) (k := 3) (l := 4)).mpr
  rw [ZMod.card 8] at hlt
  let S : Finset (ZMod 8) := {1, 4, 7}
  let ps : List (ZMod 8 × ZMod 8) := [(2, 3), (5, 6)]
  refine hlt ⟨cayleyGraph S (by decide) (by decide), cayleyGraph_cliqueFree_three (by decide),
    fun _ ht => ?_⟩
  obtain ⟨_, _, hcard, hle, _⟩ := cayleyGraph_indep_exists_erased (by decide) ps
    (by decide) (by decide) ht
  simp only [ps, List.length_cons, List.length_nil] at hle
  omega

/-- Exact Ramsey threshold `R(3, 5) = 14` (upper bound `R(3, 5) ≤ R(2, 5) + R(3, 4) = 14`;
lower bound witnessed by `Cay(ZMod 13, {1, 5, 8, 12})`). -/
theorem ramseyNumber_three_five : SimpleGraph.ramseyNumber 3 5 = 14 := by
  have hle : SimpleGraph.ramseyNumber 3 5 ≤ 14 := by
    have h := ramseyNumber_succ_succ_le_add (k := 2) (l := 4) (by decide)
    rw [ramseyNumber_two_right, ramseyNumber_three_four] at h
    exact h
  refine le_antisymm hle ?_
  have hlt := (SimpleGraph.card_lt_ramseyNumber_iff (V := ZMod 13) (k := 3) (l := 5)).mpr
  rw [ZMod.card 13] at hlt
  let S : Finset (ZMod 13) := {1, 5, 8, 12}
  let ps : List (ZMod 13 × ZMod 13) := [(2, 7), (3, 4), (6, 11), (9, 10)]
  have hred : ∀ p ∈ ps, p.2 - p.1 ∈ S := by
    intro p hp
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  refine hlt ⟨cayleyGraph S (by decide) (by decide), cayleyGraph_cliqueFree_three (by decide),
    fun _ ht => ?_⟩
  obtain ⟨R, hRind, hRcard, _, hhits⟩ := cayleyGraph_indep_exists_erased (by decide) ps
    hred (by decide) ht
  have hall := hhits hRcard
  have hp1 : (2 : ZMod 13) ∈ R ∨ (7 : ZMod 13) ∈ R := hall (2, 7) (by simp [ps])
  have hp2 : (3 : ZMod 13) ∈ R ∨ (4 : ZMod 13) ∈ R := hall (3, 4) (by simp [ps])
  have hp3 : (6 : ZMod 13) ∈ R ∨ (11 : ZMod 13) ∈ R := hall (6, 11) (by simp [ps])
  have hp4 : (9 : ZMod 13) ∈ R ∨ (10 : ZMod 13) ∈ R := hall (9, 10) (by simp [ps])
  have hnoAdj (a b : ZMod 13) (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) (hba : b - a ∈ S) : False :=
    hRind ha hb hab hba
  rcases hp1 with h2R | h7R
  · have h4R := hp2.resolve_left fun h3R => hnoAdj 2 3 h2R h3R (by decide) (by decide)
    have h9R := hp4.resolve_right fun h10R => hnoAdj 2 10 h2R h10R (by decide) (by decide)
    exact hnoAdj 4 9 h4R h9R (by decide) (by decide)
  · have h11R := hp3.resolve_left fun h6R => hnoAdj 6 7 h6R h7R (by decide) (by decide)
    have h4R := hp2.resolve_left fun h3R => hnoAdj 3 11 h3R h11R (by decide) (by decide)
    have h9R := hp4.resolve_right fun h10R => hnoAdj 10 11 h10R h11R (by decide) (by decide)
    exact hnoAdj 4 9 h4R h9R (by decide) (by decide)

/-- The Paley graph on `ZMod 17` has no `4`-clique (via affine edge transitivity). -/
private theorem paley17_cliqueFree_four :
    let Q : Finset (ZMod 17) := {1, 2, 4, 8, 9, 13, 15, 16}
    (cayleyGraph Q (by decide) (by decide)).CliqueFree 4 := by
  intro Q t ht
  have hex_inv : ∀ d ∈ Q, ∃ e ∈ Q, e * d = 1 := by decide
  have hmulQ : ∀ a ∈ Q, ∀ b ∈ Q, a * b ∈ Q := by decide
  have hnoPair : ∀ a b : ZMod 17, a ≠ b → a ∈ Q → a - 1 ∈ Q → b ∈ Q → b - 1 ∈ Q →
      b - a ∈ Q → False := by decide
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by rw [ht.card_eq]; decide)
  have hvu : v - u ∈ Q := ht.isClique hu hv huv
  obtain ⟨invd, hinvQ, hinv_mul⟩ := hex_inv (v - u) hvu
  let f : ZMod 17 → ZMod 17 := fun x => invd * (x - u)
  have hf_inj : Function.Injective f := fun a b hab => by
    have hsub : a - u = b - u := by
      calc a - u = (v - u) * (invd * (a - u)) := by
            rw [← mul_assoc, mul_comm (v - u) invd, hinv_mul, one_mul]
        _ = (v - u) * (invd * (b - u)) := congrArg ((v - u) * ·) hab
        _ = b - u := by rw [← mul_assoc, mul_comm (v - u) invd, hinv_mul, one_mul]
    exact sub_left_injective hsub
  let t' := t.image f
  have ht'_card : #t' = 4 := by rw [Finset.card_image_of_injective t hf_inj, ht.card_eq]
  have h0t' : (0 : ZMod 17) ∈ t' := Finset.mem_image.mpr ⟨u, hu, by simp [f]⟩
  have h1t' : (1 : ZMod 17) ∈ t' := Finset.mem_image.mpr ⟨v, hv, by simp [f, hinv_mul]⟩
  have ht'_cl : ∀ a ∈ t', ∀ b ∈ t', a ≠ b → b - a ∈ Q := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxy : x ≠ y := fun h => hab (congrArg f h)
    have heq : f y - f x = invd * (y - x) := by dsimp [f]; ring
    exact heq ▸ hmulQ invd hinvQ (y - x) (ht.isClique hx hy hxy)
  let R := (t'.erase 0).erase 1
  have hRcard : #R = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, h1t'⟩),
      Finset.card_erase_of_mem h0t', ht'_card]
  obtain ⟨a, b, hab, hRab⟩ := Finset.card_eq_two.mp hRcard
  have haR : a ∈ R := hRab ▸ by simp
  have hbR : b ∈ R := hRab ▸ by simp
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp haR).2).1
  have ha1 : a ≠ 1 := (Finset.mem_erase.mp haR).1
  have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hbR).2).1
  have hb1 : b ≠ 1 := (Finset.mem_erase.mp hbR).1
  have hat : a ∈ t' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase haR)
  have hbt : b ∈ t' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hbR)
  exact hnoPair a b hab (by simpa using ht'_cl 0 h0t' a hat ha0.symm)
    (ht'_cl 1 h1t' a hat ha1.symm) (by simpa using ht'_cl 0 h0t' b hbt hb0.symm)
    (ht'_cl 1 h1t' b hbt hb1.symm) (ht'_cl a hat b hbt hab)

/-- Exact Ramsey threshold `R(4, 4) = 18` (upper bound `R(4, 4) ≤ R(3, 4) + R(4, 3) = 18`;
lower bound witnessed by the self-complementary Paley graph on `ZMod 17`). -/
theorem ramseyNumber_four_four : SimpleGraph.ramseyNumber 4 4 = 18 := by
  have hle : SimpleGraph.ramseyNumber 4 4 ≤ 18 := by
    have h := ramseyNumber_succ_succ_le_add (k := 3) (l := 3) (by decide)
    rw [SimpleGraph.ramseyNumber_comm 4 3, ramseyNumber_three_four] at h
    exact h
  refine le_antisymm hle ?_
  have hlt := (SimpleGraph.card_lt_ramseyNumber_iff (V := ZMod 17) (k := 4) (l := 4)).mpr
  rw [ZMod.card 17] at hlt
  let Q : Finset (ZMod 17) := {1, 2, 4, 8, 9, 13, 15, 16}
  have hmul3 : ∀ x : ZMod 17, x ≠ 0 → (x ∉ Q → 3 * x ∈ Q) := by decide
  have hinj3 : Function.Injective (fun x : ZMod 17 => 3 * x) := fun a b hab => by
    have h6 : (6 : ZMod 17) * 3 = 1 := by decide
    calc a = 6 * (3 * a) := by rw [← mul_assoc, h6, one_mul]
      _ = 6 * (3 * b) := congrArg (6 * ·) hab
      _ = b := by rw [← mul_assoc, h6, one_mul]
  refine hlt ⟨cayleyGraph Q (by decide) (by decide), paley17_cliqueFree_four, ?_⟩
  intro t ht
  refine paley17_cliqueFree_four (t.image (3 * ·)) ⟨?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    have huv : u ≠ v := fun h => hab (congrArg (3 * ·) h)
    have hnot : v - u ∉ Q := ht.isIndepSet hu hv huv
    change 3 * v - 3 * u ∈ Q
    rw [← mul_sub]
    exact hmul3 (v - u) (sub_ne_zero.mpr huv.symm) hnot
  · rw [Finset.card_image_of_injective t hinj3, ht.card_eq]

end Cslib.Complexity.Ramsey

end
