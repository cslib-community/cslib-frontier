/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.Expander.GodsilAndStrictRamanujan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Checked Witnesses and Axiom Guards for `GodsilAndStrictRamanujan`

Exercises all `14 / 14` public declarations in `Cslib.InterlacingFamilies` added by
`GodsilAndStrictRamanujan` on concrete, binder-free graphs (`K₃`, the non-regular bipartite path
`P₃`, and strict `3`-regular bipartite Ramanujan graphs on `6` and `12` vertices), together with
standard-axiom `#guard_msgs in #print axioms` audits for every public declaration.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Combinatorics.Expander.GodsilAndStrictRamanujan

open Cslib.InterlacingFamilies Finset

/-- Complete graph `K₃` on `Fin 3`. -/
private abbrev k3Graph : SimpleGraph (Fin 3) := ⊤

/-- Non-regular bipartite path graph `P₃` (`0 - 1 - 2`) on `Fin 3`. -/
private def p3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h => by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

private instance : DecidableRel p3Graph.Adj :=
  fun u v => inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

private theorem k3Graph_degree_le : ∀ v : Fin 3, k3Graph.degree v ≤ 2 := by
  intro v; fin_cases v <;> decide

private theorem k3Graph_connected : k3Graph.Connected := by
  refine ⟨fun u v => ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable huv

private theorem p3Graph_degree_le : ∀ v : Fin 3, p3Graph.degree v ≤ 2 := by
  intro v; fin_cases v <;> decide

private theorem p3Graph_isAcyclic : p3Graph.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  have hstay : ∀ {a b : Fin 3} (S : Set (Fin 3)),
      (∀ x y : Fin 3, (p3Graph.deleteEdges {s(u, v)}).Adj x y → x ∈ S → y ∈ S) →
      (p3Graph.deleteEdges {s(u, v)}).Walk a b → a ∈ S → b ∈ S := by
    intro a b S hcl w₀
    induction w₀ with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hcl _ _ hadj ha)
  fin_cases u <;> fin_cases v <;> simp only [p3Graph] at huv <;> try exact absurd huv (by decide)
  · have := hstay {(0 : Fin 3)} (fun x y hxy hx => by
      subst hx
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy
      fin_cases y <;> simp [p3Graph] at hxy) w rfl
    exact absurd this (by decide)
  · have := hstay {(1 : Fin 3), 2} (fun x y hxy hx => by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy
      rcases hx with rfl | rfl <;> fin_cases y <;> simp [p3Graph] at hxy ⊢) w (Or.inl rfl)
    exact absurd this (by decide)
  · have := hstay {(0 : Fin 3), 1} (fun x y hxy hx => by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy
      rcases hx with rfl | rfl <;> fin_cases y <;> simp [p3Graph] at hxy ⊢) w (Or.inr rfl)
    exact absurd this (by decide)
  · have := hstay {(2 : Fin 3)} (fun x y hxy hx => by
      subst hx
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy
      fin_cases y <;> simp [p3Graph] at hxy) w rfl
    exact absurd this (by decide)

/-! ### 1. Concrete `godsilPathTree`, Sachs forest, and Heilmann–Lieb witnesses -/

example : (extendSimplePaths k3Graph {[(0 : Fin 3)]}).card = 3 := by decide

example : (pathTreeFinset k3Graph 0).card = 5 := by decide

example :
    (godsilPathTree k3Graph 0).Adj
      ⟨[(0 : Fin 3)], by decide⟩ ⟨[(0 : Fin 3), 1], by decide⟩ := by
  decide

example :
    (godsilPathTree k3Graph 0).IsAcyclic ∧
    ∀ p : pathTreeFinset k3Graph 0, (godsilPathTree k3Graph 0).degree p ≤ 2 :=
  godsilPathTree_isAcyclic_and_degree_le k3Graph 0 k3Graph_degree_le

example :
    Cslib.Ramanujan.matchingPoly p3Graph = (p3Graph.adjMatrix ℝ).charpoly ∧
    ((p3Graph.adjMatrix ℝ).charpoly.roots.card = 3) ∧
    ∀ r ∈ (p3Graph.adjMatrix ℝ).charpoly.roots, |r| < 2 * Real.sqrt ((2 : ℕ) - 1) := by
  have heq := matchingPoly_eq_charpoly_of_isAcyclic p3Graph p3Graph_isAcyclic
  obtain ⟨hrr, hdeg, _⟩ := matchingPoly_isRealRooted_and_interlaces p3Graph
  refine ⟨heq, ?_, fun _ hr => abs_lt_two_mul_sqrt_of_isAcyclic p3Graph p3Graph_isAcyclic le_rfl
    p3Graph_degree_le hr⟩
  rw [← heq, hrr.right, hdeg]
  rfl

example :
    Cslib.Ramanujan.matchingPoly k3Graph *
        Cslib.Ramanujan.matchingPoly
          ((godsilPathTree k3Graph 0).induce {p : pathTreeFinset k3Graph 0 | p.val ≠ [0]}) =
      Cslib.Ramanujan.matchingPoly (k3Graph.induce {v : Fin 3 | v ≠ 0}) *
        Cslib.Ramanujan.matchingPoly (godsilPathTree k3Graph 0) ∧
    Cslib.Ramanujan.matchingPoly k3Graph ∣
      Cslib.Ramanujan.matchingPoly (godsilPathTree k3Graph 0) :=
  let h := godsil_matchingPoly_mul_eq_and_dvd k3Graph 0
  ⟨h.left, h.right k3Graph_connected⟩

example :
    IsRealRooted (Cslib.Ramanujan.matchingPoly k3Graph) ∧
    (Cslib.Ramanujan.matchingPoly k3Graph).natDegree = 3 ∧
    Interlaces (Cslib.Ramanujan.matchingPoly (k3Graph.induce {v : Fin 3 | v ≠ 0}))
      (Cslib.Ramanujan.matchingPoly k3Graph) ∧
    ∀ r ∈ (Cslib.Ramanujan.matchingPoly k3Graph).roots,
      |r| < 2 * Real.sqrt ((2 : ℕ) - 1) := by
  obtain ⟨hrr, hdeg, hint⟩ := matchingPoly_isRealRooted_and_interlaces k3Graph
  exact ⟨hrr, hdeg, hint 0, fun _ hr =>
    abs_lt_two_mul_sqrt_of_mem_roots_matchingPoly k3Graph le_rfl k3Graph_degree_le hr⟩

/-! ### 2. Regularity-free signing interlacing family & strict Ramanujan bipartite witnesses -/

private def p3EdgeEquiv : Fin 2 ≃ {e : Sym2 (Fin 3) // e ∈ p3Graph.edgeFinset} where
  toFun i := match i with
    | ⟨0, _⟩ => ⟨s(0, 1), by decide⟩
    | ⟨1, _⟩ => ⟨s(1, 2), by decide⟩
  invFun e := if e.val = s(0, 1) then ⟨0, by decide⟩ else ⟨1, by decide⟩
  left_inv i := by fin_cases i <;> decide
  right_inv e := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      fin_cases a <;> fin_cases b <;>
        first | exact absurd he (by decide) | exact Subtype.ext (by decide +revert)

example :
    IsInterlacingFamily (fun _ : Fin 2 => Bool) (fun _ _ => (1 / 2 : ℝ))
      (fun σ => (Cslib.Ramanujan.signedAdjMatrix p3Graph
        (fun e => if h : e ∈ p3Graph.edgeFinset then σ (p3EdgeEquiv.symm ⟨e, h⟩)
          else false)).charpoly) 3 :=
  signedAdj_charpoly_isInterlacingFamily p3Graph p3EdgeEquiv

example :
    (∃ s : Sym2 (Fin 3) → Bool,
      ∀ r ∈ (Cslib.Ramanujan.signedAdjMatrix p3Graph s).charpoly.roots,
        |r| < 2 * Real.sqrt ((2 : ℕ) - 1)) ∧
    (∃ s : Sym2 (Fin 3) → Bool,
      ∀ r ∈ (Cslib.Ramanujan.signedAdjMatrix k3Graph s).charpoly.roots,
        r < 2 * Real.sqrt ((2 : ℕ) - 1)) := by
  obtain ⟨s₁, _, hs₁_bip⟩ := exists_signing_charpoly_roots_lt p3Graph le_rfl p3Graph_degree_le
  obtain ⟨s₂, hs₂_up, _⟩ := exists_signing_charpoly_roots_lt k3Graph le_rfl k3Graph_degree_le
  let c₃ : p3Graph.Coloring Bool :=
    SimpleGraph.Coloring.mk (fun v => v = 1) fun {a b} hab => by
      fin_cases a <;> fin_cases b <;> simp [p3Graph] at hab ⊢
  exact ⟨⟨s₁, hs₁_bip ⟨c₃⟩⟩, ⟨s₂, hs₂_up⟩⟩

/-- Concrete strict `3`-regular bipartite Ramanujan graph witnesses on `6` and `12` vertices. -/
example :
    (∃ (G : SimpleGraph (Fin (2 ^ (0 + 1) * 3))) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsStrictRamanujanBipartite G 3 ∧ Cslib.Ramanujan.IsRamanujanBipartite G 3) ∧
    (∃ (G : SimpleGraph (Fin (2 ^ (1 + 1) * 3))) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsStrictRamanujanBipartite G 3 ∧ Cslib.Ramanujan.IsRamanujanBipartite G 3) :=
  ⟨exists_strict_bipartite_ramanujan_family (d := 3) le_rfl 0,
   exists_strict_bipartite_ramanujan_family (d := 3) le_rfl 1⟩

/-! ### 3. Standard-axiom `#guard_msgs` audits for all `14 / 14` public declarations -/

/--
info: 'Cslib.InterlacingFamilies.extendSimplePaths'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.InterlacingFamilies.extendSimplePaths

/--
info: 'Cslib.InterlacingFamilies.pathTreeFinset'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.InterlacingFamilies.pathTreeFinset

/--
info: 'Cslib.InterlacingFamilies.godsilPathTree'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.InterlacingFamilies.godsilPathTree

/--
info: 'Cslib.InterlacingFamilies.instDecidableRelGodsilPathTreeAdj'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.InterlacingFamilies.instDecidableRelGodsilPathTreeAdj

/--
info: 'Cslib.InterlacingFamilies.godsilPathTree_isAcyclic_and_degree_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.InterlacingFamilies.godsilPathTree_isAcyclic_and_degree_le

/--
info: 'Cslib.InterlacingFamilies.matchingPoly_eq_charpoly_of_isAcyclic'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.InterlacingFamilies.matchingPoly_eq_charpoly_of_isAcyclic

/--
info: 'Cslib.InterlacingFamilies.abs_lt_two_mul_sqrt_of_isAcyclic'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.InterlacingFamilies.abs_lt_two_mul_sqrt_of_isAcyclic

/--
info: 'Cslib.InterlacingFamilies.godsil_matchingPoly_mul_eq_and_dvd'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.InterlacingFamilies.godsil_matchingPoly_mul_eq_and_dvd

/--
info: 'Cslib.InterlacingFamilies.matchingPoly_isRealRooted_and_interlaces'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.InterlacingFamilies.matchingPoly_isRealRooted_and_interlaces

/--
info: 'Cslib.InterlacingFamilies.abs_lt_two_mul_sqrt_of_mem_roots_matchingPoly'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.InterlacingFamilies.abs_lt_two_mul_sqrt_of_mem_roots_matchingPoly

/--
info: 'Cslib.InterlacingFamilies.signedAdj_charpoly_isInterlacingFamily'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.InterlacingFamilies.signedAdj_charpoly_isInterlacingFamily

/--
info: 'Cslib.InterlacingFamilies.exists_signing_charpoly_roots_lt'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.InterlacingFamilies.exists_signing_charpoly_roots_lt

/--
info: 'Cslib.InterlacingFamilies.IsStrictRamanujanBipartite'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.InterlacingFamilies.IsStrictRamanujanBipartite

/--
info: 'Cslib.InterlacingFamilies.exists_strict_bipartite_ramanujan_family'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.InterlacingFamilies.exists_strict_bipartite_ramanujan_family

end CslibFrontierTests.Foundations.Combinatorics.Expander.GodsilAndStrictRamanujan
