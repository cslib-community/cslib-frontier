/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ClauseRestriction
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ExpansionReduction
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.GraphFunctionalPigeonhole
public import CslibFrontier.Logics.Propositional.Pigeonhole.GraphOnto
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PCRProjection

/-!
# Degree lower bounds for the graph pigeonhole principles with slack

Theorem 5.4 of Mikša and Nordström [MiksaNordstrom2024]: for a bipartite graph `G` between
pigeons and holes in which every small set of pigeons can be matched into the holes and has at
least `c |J| - ξ` boundary holes (holes with exactly one neighbour in `J`), every polynomial
calculus refutation of the graph pigeonhole formula `PHP(G)`, and of the onto version
`Onto-PHP(G)` when no hole is isolated, has large degree. The additive slack `ξ` is the reason the
method needs the matching: with slack a small set of pigeons may have an empty boundary, and the
matching shows that the axioms of such a set, together with the background, are satisfiable.

## Proof

The clustered representation `Cslib.Logic.PL.PC.graphPigeonholeCluster` has one left cluster for
each pigeon (its pigeon axiom), the hole axioms (and the onto axioms) as the background, and the
variable `x_{u,v}` in the single right cluster `V_v` of the hole `v`. The respectful assignment
for the edge `(u, v)` puts `u` in `v` and no other pigeon: it satisfies the pigeon axiom of `u`
and the onto axiom of `v`, satisfies the hole axioms of `v` and leaves the clauses of the other
holes unchanged. The matching gives, for every set `J` of at most `s` pigeons, an assignment that
satisfies the background and the pigeon axioms of `J`: pigeons of `J` go to their matched holes
and every hole outside the matching receives one adjacent pigeon (so that the onto axioms hold; a
pigeon may thus sit in several holes, as there are no functionality axioms). The result is the
degree bound of `ClusteredAxioms.one_notMem_cubeDerivableModulo_slack`.

## Main definitions

* `Cslib.Logic.PL.PC.graphPigeonholeCluster`: the clustered representation.

## Main results

* `Cslib.Logic.PL.PC.not_refutableInDegree_graphPigeonhole`,
  `Cslib.Logic.PL.PC.not_refutableInDegree_graphOntoPigeonhole`: degree bounds for `PHP(G)` and
  `Onto-PHP(G)`, and their `PCR` forms `_pcr`.
* `Cslib.Logic.PL.PC.le_of_refutableInDegree_graphPigeonhole`,
  `Cslib.Logic.PL.PC.le_of_refutableInDegree_graphOntoPigeonhole`: the same as lower bounds on the
  degree of a refutation.

## Implementation notes

* **One degree weaker than the source (a stated deviation).** The source (Theorem 5.4, via
  Theorem 4.11) proves degree `> c s / 2 - ξ`. Here `K + 1 + ξ ≤ c s / 2` excludes degree `K`, so
  refutations have degree `≥ ⌊c s / 2 - ξ⌋`; for an integer degree this is one degree less, not a
  rounding of the same statement. It is the gap of
  `Cslib.Logic.PL.PC.ClusteredAxioms.one_notMem_cubeDerivableModulo_slack`; see the implementation
  notes of `ExpansionReduction.lean`.
* The graph `G : Fin m → Fin n → Bool` is arbitrary: the source's `|U| = n`, `|V| = n - 1` and
  absence of isolated holes only make the formula unsatisfiable and are not used by the degree
  bound, except that an isolated hole is excluded for `Onto-PHP(G)` (its onto clause would be
  empty). The matching hypothesis is Hall's condition in the form of an injective map along edges.
* The background contains each hole axiom once for every pair of distinct pigeons, not only for
  `a < a'`.

## References

* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024], Section 5, Theorem 5.4
-/

public section

namespace Cslib.Logic.PL.PC

open Finset Cslib.BitString Cslib.Bipartite Cslib.Logic.PL.CNF Cslib.Logic.PL.Algebraic

variable {m n : ℕ} {𝕜 : Type*}

section Cluster

variable [CommRing 𝕜]

/-- The clustered representation of the graph pigeonhole formulas of a bipartite graph `G`
[Mikša and Nordström, Theorem 5.4][MiksaNordstrom2024], with the onto axioms of the holes in `H`.
The variables are the edges of `G`. The left cluster of a pigeon `u` is its pigeon axiom; the
background is the hole axioms and the onto axioms of the holes in `H`; the variable `x_{u,v}` lies
in the single right cluster `V_v` of the hole `v`. Axioms are functions on the cube. -/
@[expose] noncomputable def graphPigeonholeCluster (G : Fin m → Fin n → Bool) (H : Finset (Fin n))
    (𝕜 : Type*) [CommRing 𝕜] :
    ClusteredAxioms 𝕜 {e : Fin m × Fin n // G e.1 e.2 = true} (Fin m) (Fin n) where
  axioms u := {evalCubeHom _ 𝕜 ((graphPigeonClause G u).toBoolPoly 𝕜)}
  background :=
    {f | ∃ (a a' : Fin m) (w : Fin n) (ha : G a w = true) (ha' : G a' w = true), a ≠ a' ∧
        f = evalCubeHom _ 𝕜 ((graphHoleClause G a a' w ha ha').toBoolPoly 𝕜)} ∪
    {f | ∃ w ∈ H, f = evalCubeHom _ 𝕜 ((graphOntoClause G w).toBoolPoly 𝕜)}
  clusters e := {e.val.2}
  nbrs u := {v | G u v = true}

variable {G : Fin m → Fin n → Bool} {H : Finset (Fin n)}

@[simp] theorem mem_nbrs_graphPigeonholeCluster (u : Fin m) (v : Fin n) :
    v ∈ (graphPigeonholeCluster G H 𝕜).nbrs u ↔ G u v = true := by
  simp [graphPigeonholeCluster]

@[simp] theorem mem_vars_graphPigeonholeCluster (v : Fin n)
    (e : {e : Fin m × Fin n // G e.1 e.2 = true}) :
    e ∈ (graphPigeonholeCluster G H 𝕜).vars v ↔ e.val.2 = v := by
  simp only [ClusteredAxioms.mem_vars, graphPigeonholeCluster, Finset.mem_singleton]
  exact eq_comm

/-- The functions of the clauses of a formula whose clauses are those of `PHP(G)` and onto clauses
of holes in `H` lie among the axioms and the background. -/
theorem graphPigeonholeCluster_subset {φ : CNF {e : Fin m × Fin n // G e.1 e.2 = true}}
    (hφ : ∀ c ∈ φ, c ∈ graphPigeonhole G ∨ ∃ w ∈ H, c = graphOntoClause G w) :
    evalCubeHom _ 𝕜 '' {g | g ∈ φ.toBoolPolys 𝕜} ⊆
      (graphPigeonholeCluster G H 𝕜).background ∪
        ⋃ u, (graphPigeonholeCluster G H 𝕜).axioms u := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
  rcases hφ c hc with h | ⟨w, hw, rfl⟩
  · rcases mem_graphPigeonhole.1 h with ⟨u, rfl⟩ | ⟨u, u', v, hu, hu', hlt, rfl⟩
    · exact Or.inr (Set.mem_iUnion.2 ⟨u, rfl⟩)
    · exact Or.inl (Or.inl ⟨u, u', v, hu, hu', hlt.ne, rfl⟩)
  · exact Or.inl (Or.inr ⟨w, hw, rfl⟩)

/-- The pigeon axioms depend only on the variables of their own pigeon. -/
theorem graphPigeonholeCluster_isCompatible : (graphPigeonholeCluster G H 𝕜).IsCompatible := by
  intro u f hf x y hxy
  obtain rfl := Set.mem_singleton_iff.1 hf
  have key : ∀ v (h : G u v = true), x ⟨(u, v), h⟩ = y ⟨(u, v), h⟩ := fun v h =>
    hxy ⟨(u, v), h⟩ (by simp [graphPigeonholeCluster, h])
  have : (graphPigeonClause G u).eval x = (graphPigeonClause G u).eval y := by
    rw [Bool.eq_iff_iff, eval_graphPigeonClause, eval_graphPigeonClause]
    simp only [key]
  rw [evalCubeHom_toBoolPoly_apply, evalCubeHom_toBoolPoly_apply, this]

/-- Boundary expansion with slack of the graph `G` is that of the clustered representation. -/
theorem graphPigeonholeCluster_isSlackExpander {s c ξ : ℝ}
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ) :
    (graphPigeonholeCluster G H 𝕜).IsSlackExpander s c ξ := by
  intro J hJ
  have hbd : (graphPigeonholeCluster G H 𝕜).boundary J =
      uniqueNeighbors (fun u v => G u v = true) J := by
    ext v
    rw [ClusteredAxioms.boundary, mem_uniqueNeighbors_iff, mem_uniqueNeighbors_iff]
    simp
  rw [hbd]
  exact hexp J hJ

/-- Every variable lies in one cluster. -/
theorem card_clusters_graphPigeonholeCluster_le
    (e : {e : Fin m × Fin n // G e.1 e.2 = true}) :
    #((graphPigeonholeCluster G H 𝕜).clusters e) ≤ 1 := by
  simp [graphPigeonholeCluster]

/-- **The matching gives satisfiable small subformulas**: if a set `J` of pigeons can be matched
along edges injectively and every hole of `H` has a neighbour, the background and the pigeon axioms
of `J` have a common zero: the pigeons of `J` sit in their matched holes, and every other hole of
`H` receives one adjacent pigeon. -/
theorem graphPigeonholeCluster_one_notMem_ideal [Nontrivial 𝕜] {J : Finset (Fin m)}
    (hhole : ∀ w ∈ H, ∃ u, G u w = true) {f : Fin m → Fin n}
    (hf : ∀ u ∈ J, G u (f u) = true) (hinj : Set.InjOn f J) :
    (1 : ({e : Fin m × Fin n // G e.1 e.2 = true} → Bool) → 𝕜) ∉
      (graphPigeonholeCluster G H 𝕜).ideal J := by
  classical
  choose g hg using hhole
  let x : {e : Fin m × Fin n // G e.1 e.2 = true} → Bool := fun e =>
    decide ((e.val.1 ∈ J ∧ e.val.2 = f e.val.1) ∨
      ∃ h : e.val.2 ∈ H, e.val.2 ∉ J.image f ∧ e.val.1 = g e.val.2 h)
  have hx : ∀ (u w : _) (h : G u w = true), x ⟨(u, w), h⟩ = true ↔
      (u ∈ J ∧ w = f u) ∨ ∃ h : w ∈ H, w ∉ J.image f ∧ u = g w h := fun u w h => by
    simp [x]
  refine ClusteredAxioms.one_notMem_ideal (x := x) ?_ ?_
  · rintro _ (⟨a, a', w, ha, ha', hne, rfl⟩ | ⟨w, hw, rfl⟩) <;> rw [evalCubeHom_toBoolPoly_apply]
    · have hc : (graphHoleClause G a a' w ha ha').eval x = true :=
        (eval_graphHoleClause G x a a' w ha ha').2 (by
          by_contra hcon
          rw [not_or] at hcon
          have h1 := (hx a w ha).1 (by simpa using hcon.1)
          have h2 := (hx a' w ha').1 (by simpa using hcon.2)
          rcases h1 with ⟨ha1, hw1⟩ | ⟨hwH, hwn, hga⟩ <;>
            rcases h2 with ⟨ha2, hw2⟩ | ⟨hwH', hwn', hga'⟩
          · exact hne (hinj ha1 ha2 (hw1.symm.trans hw2))
          · exact hwn' (mem_image.2 ⟨a, ha1, hw1.symm⟩)
          · exact hwn (mem_image.2 ⟨a', ha2, hw2.symm⟩)
          · exact hne (hga.trans hga'.symm))
      simp [hc]
    · have hc : (graphOntoClause G w).eval x = true := (eval_graphOntoClause G x w).2 (by
        by_cases hw' : w ∈ J.image f
        · obtain ⟨u, hu, rfl⟩ := mem_image.1 hw'
          exact ⟨u, hf u hu, (hx u (f u) (hf u hu)).2 (Or.inl ⟨hu, rfl⟩)⟩
        · exact ⟨g w hw, hg w hw, (hx _ w (hg w hw)).2 (Or.inr ⟨hw, hw', rfl⟩)⟩)
      simp [hc]
  · rintro u hu _ rfl
    have hc : (graphPigeonClause G u).eval x = true := (eval_graphPigeonClause G x u).2
      ⟨f u, hf u hu, (hx u (f u) (hf u hu)).2 (Or.inl ⟨hu, rfl⟩)⟩
    rw [evalCubeHom_toBoolPoly_apply]
    simp [hc]

end Cluster

section Respectful

variable [Field 𝕜] {G : Fin m → Fin n → Bool} {H : Finset (Fin n)}

/-- **The respectful assignment of the source**: for every edge `(u, v)`, putting `u` in `v` and
no other pigeon in `v` falsifies the pigeon axiom of `u` and satisfies or does not touch every hole
axiom and onto axiom. -/
theorem graphPigeonholeCluster_isRespectful : (graphPigeonholeCluster G H 𝕜).IsRespectful := by
  intro u v hv
  have hGv : G u v = true := by simpa using hv
  have hb : ∀ (a : Fin m) (w : Fin n) (h : G a w = true), w = v →
      (fun e : {e : Fin m × Fin n // G e.1 e.2 = true} => decide (e.val = (u, v))) ⟨(a, w), h⟩ =
        decide (a = u) := fun a w h hw => by simp [hw]
  refine ⟨fun e => decide (e.val = (u, v)), ?_, ?_⟩
  · rintro f rfl
    refine restrictOn_evalCubeHom_toBoolPoly_eq_zero fun x => ?_
    refine (eval_graphPigeonClause G _ u).2 ⟨v, hGv, ?_⟩
    rw [Finset.piecewise_eq_of_mem _ _ _ (by simp)]
    simp
  · rintro g (⟨a, a', w, ha, ha', hne, rfl⟩ | ⟨w, hw, rfl⟩)
    · by_cases hwv : w = v
      · refine Or.inl (restrictOn_evalCubeHom_toBoolPoly_eq_zero fun x => ?_)
        refine (eval_graphHoleClause G _ a a' w ha ha').2 ?_
        subst hwv
        rw [Finset.piecewise_eq_of_mem _ _ _ (by simp), Finset.piecewise_eq_of_mem _ _ _ (by simp)]
        by_cases hau : a = u
        · exact Or.inr (by simp [hau ▸ hne.symm])
        · exact Or.inl (by simp [hau])
      · refine Or.inr (restrictOn_evalCubeHom_toBoolPoly_eq_self fun x => ?_)
        rw [Bool.eq_iff_iff, eval_graphHoleClause, eval_graphHoleClause,
          Finset.piecewise_eq_of_notMem _ _ _ (by simpa using hwv),
          Finset.piecewise_eq_of_notMem _ _ _ (by simpa using hwv)]
    · by_cases hwv : w = v
      · refine Or.inl (restrictOn_evalCubeHom_toBoolPoly_eq_zero fun x => ?_)
        refine (eval_graphOntoClause G _ w).2 ⟨u, hwv ▸ hGv, ?_⟩
        subst hwv
        rw [Finset.piecewise_eq_of_mem _ _ _ (by simp)]
        simp
      · refine Or.inr (restrictOn_evalCubeHom_toBoolPoly_eq_self fun x => ?_)
        rw [Bool.eq_iff_iff, eval_graphOntoClause, eval_graphOntoClause]
        refine exists_congr fun a => exists_congr fun ha => ?_
        rw [Finset.piecewise_eq_of_notMem _ _ _ (by simpa using hwv)]

end Respectful

section Degree

variable [Field 𝕜] {G : Fin m → Fin n → Bool}

/-- The degree bound for the formulas of `PHP(G)` and the onto clauses of holes in `H`. -/
private theorem not_refutableInDegree_core {H : Finset (Fin n)}
    {φ : CNF {e : Fin m × Fin n // G e.1 e.2 = true}}
    (hφ : ∀ c ∈ φ, c ∈ graphPigeonhole G ∨ ∃ w ∈ H, c = graphOntoClause G w)
    (hhole : ∀ w ∈ H, ∃ u, G u w = true) {s c ξ : ℝ} {K : ℕ}
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ)
    (hmatch : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      ∃ f : Fin m → Fin n, (∀ u ∈ J, G u (f u) = true) ∧ Set.InjOn f J)
    (hs : 1 ≤ s) (hξ : 0 ≤ ξ) (hK : (K : ℝ) + 1 + ξ ≤ c * s / 2) :
    ¬ RefutableInDegree (φ.toBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) K := by
  intro h
  exact (graphPigeonholeCluster G H 𝕜).one_notMem_cubeDerivableModulo_slack le_rfl
    card_clusters_graphPigeonholeCluster_le (graphPigeonholeCluster_isSlackExpander hexp) hξ hs
    graphPigeonholeCluster_isCompatible graphPigeonholeCluster_isRespectful (by simpa using hK)
    (fun J hJ => let ⟨_, hf, hinj⟩ := hmatch J hJ
      graphPigeonholeCluster_one_notMem_ideal hhole hf hinj)
    (cubeDerivable_le_cubeDerivableModulo (graphPigeonholeCluster_subset hφ)
      h.one_mem_cubeDerivable)

/-- **Theorem 5.4 of [MiksaNordstrom2024], degree, for `PHP(G)`.** Let `G` be a bipartite graph
between `m` pigeons and `n` holes such that every set `J` of at most `s ≥ 1` pigeons can be matched
into the holes (an injective map along edges) and has at least `c |J| - ξ` boundary holes, the holes
with exactly one neighbour in `J`. If `K + 1 + ξ ≤ c s / 2`, no polynomial calculus refutation of
`PHP(G)` has degree `K`.

**Deviation from the source:** the source's bound is `> c s / 2 - ξ`; this one is
`≥ ⌊c s / 2 - ξ⌋`, one degree weaker (the gap of `one_notMem_cubeDerivableModulo_slack`; see the
module documentation). -/
theorem not_refutableInDegree_graphPigeonhole {s c ξ : ℝ} {K : ℕ}
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ)
    (hmatch : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      ∃ f : Fin m → Fin n, (∀ u ∈ J, G u (f u) = true) ∧ Set.InjOn f J)
    (hs : 1 ≤ s) (hξ : 0 ≤ ξ) (hK : (K : ℝ) + 1 + ξ ≤ c * s / 2) :
    ¬ RefutableInDegree ((graphPigeonhole G).toBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) K :=
  not_refutableInDegree_core (H := ∅) (fun _ hc => Or.inl hc) (by simp) hexp hmatch hs hξ hK

/-- **Theorem 5.4 of [MiksaNordstrom2024], degree, for `Onto-PHP(G)`**: the bound of
`not_refutableInDegree_graphPigeonhole` also holds for the onto version when no hole is isolated.
The same deviation from the source applies. -/
theorem not_refutableInDegree_graphOntoPigeonhole {s c ξ : ℝ} {K : ℕ}
    (hhole : ∀ w, ∃ u, G u w = true)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ)
    (hmatch : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      ∃ f : Fin m → Fin n, (∀ u ∈ J, G u (f u) = true) ∧ Set.InjOn f J)
    (hs : 1 ≤ s) (hξ : 0 ≤ ξ) (hK : (K : ℝ) + 1 + ξ ≤ c * s / 2) :
    ¬ RefutableInDegree ((graphOntoPigeonhole G).toBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) K :=
  not_refutableInDegree_core (H := univ)
    (fun _ hc => (mem_graphOntoPigeonhole.1 hc).imp_right fun ⟨v, hv⟩ => ⟨v, mem_univ v, hv⟩)
    (fun w _ => hhole w) hexp hmatch hs hξ hK

/-- **Theorem 5.4 of [MiksaNordstrom2024], degree, for `PHP(G)` and `PCR`.** -/
theorem not_refutableInDegree_graphPigeonhole_pcr {s c ξ : ℝ} {K : ℕ}
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ)
    (hmatch : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      ∃ f : Fin m → Fin n, (∀ u ∈ J, G u (f u) = true) ∧ Set.InjOn f J)
    (hs : 1 ≤ s) (hξ : 0 ≤ ξ) (hK : (K : ℝ) + 1 + ξ ≤ c * s / 2) :
    ¬ RefutableInDegree ((graphPigeonhole G).toPCRPolys 𝕜) K := fun h =>
  not_refutableInDegree_graphPigeonhole hexp hmatch hs hξ hK
    (h.of_pcr fun _ hc => nodup_of_mem_graphPigeonhole hc)

/-- **Theorem 5.4 of [MiksaNordstrom2024], degree, for `Onto-PHP(G)` and `PCR`.** -/
theorem not_refutableInDegree_graphOntoPigeonhole_pcr {s c ξ : ℝ} {K : ℕ}
    (hhole : ∀ w, ∃ u, G u w = true)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ)
    (hmatch : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      ∃ f : Fin m → Fin n, (∀ u ∈ J, G u (f u) = true) ∧ Set.InjOn f J)
    (hs : 1 ≤ s) (hξ : 0 ≤ ξ) (hK : (K : ℝ) + 1 + ξ ≤ c * s / 2) :
    ¬ RefutableInDegree ((graphOntoPigeonhole G).toPCRPolys 𝕜) K := fun h =>
  not_refutableInDegree_graphOntoPigeonhole hhole hexp hmatch hs hξ hK
    (h.of_pcr fun _ hc => nodup_of_mem_graphOntoPigeonhole hc)

/-- **Theorem 5.4 of [MiksaNordstrom2024], degree, as a lower bound.** Under the hypotheses of
`not_refutableInDegree_graphPigeonhole`, every polynomial calculus refutation of `PHP(G)` has degree
at least `D` when `D + ξ ≤ c s / 2`. -/
theorem le_of_refutableInDegree_graphPigeonhole {s c ξ : ℝ} {D e : ℕ}
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ)
    (hmatch : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      ∃ f : Fin m → Fin n, (∀ u ∈ J, G u (f u) = true) ∧ Set.InjOn f J)
    (hs : 1 ≤ s) (hξ : 0 ≤ ξ) (hD : (D : ℝ) + ξ ≤ c * s / 2)
    (he : RefutableInDegree ((graphPigeonhole G).toBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) e) : D ≤ e := by
  by_contra! hlt
  refine not_refutableInDegree_graphPigeonhole hexp hmatch hs hξ (K := e) ?_ he
  have : (e : ℝ) + 1 ≤ D := by exact_mod_cast hlt
  linarith

/-- The lower bound of `le_of_refutableInDegree_graphPigeonhole` for `PCR`. -/
theorem le_of_refutableInDegree_graphPigeonhole_pcr {s c ξ : ℝ} {D e : ℕ}
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ)
    (hmatch : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      ∃ f : Fin m → Fin n, (∀ u ∈ J, G u (f u) = true) ∧ Set.InjOn f J)
    (hs : 1 ≤ s) (hξ : 0 ≤ ξ) (hD : (D : ℝ) + ξ ≤ c * s / 2)
    (he : RefutableInDegree ((graphPigeonhole G).toPCRPolys 𝕜) e) : D ≤ e :=
  le_of_refutableInDegree_graphPigeonhole hexp hmatch hs hξ hD
    (he.of_pcr fun _ hc => nodup_of_mem_graphPigeonhole hc)

/-- The lower bound of `not_refutableInDegree_graphOntoPigeonhole`. -/
theorem le_of_refutableInDegree_graphOntoPigeonhole {s c ξ : ℝ} {D e : ℕ}
    (hhole : ∀ w, ∃ u, G u w = true)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ)
    (hmatch : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      ∃ f : Fin m → Fin n, (∀ u ∈ J, G u (f u) = true) ∧ Set.InjOn f J)
    (hs : 1 ≤ s) (hξ : 0 ≤ ξ) (hD : (D : ℝ) + ξ ≤ c * s / 2)
    (he : RefutableInDegree ((graphOntoPigeonhole G).toBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) e) : D ≤ e := by
  by_contra! hlt
  refine not_refutableInDegree_graphOntoPigeonhole hhole hexp hmatch hs hξ (K := e) ?_ he
  have : (e : ℝ) + 1 ≤ D := by exact_mod_cast hlt
  linarith

/-- The lower bound of `not_refutableInDegree_graphOntoPigeonhole_pcr`. -/
theorem le_of_refutableInDegree_graphOntoPigeonhole_pcr {s c ξ : ℝ} {D e : ℕ}
    (hhole : ∀ w, ∃ u, G u w = true)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ)
    (hmatch : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      ∃ f : Fin m → Fin n, (∀ u ∈ J, G u (f u) = true) ∧ Set.InjOn f J)
    (hs : 1 ≤ s) (hξ : 0 ≤ ξ) (hD : (D : ℝ) + ξ ≤ c * s / 2)
    (he : RefutableInDegree ((graphOntoPigeonhole G).toPCRPolys 𝕜) e) : D ≤ e :=
  le_of_refutableInDegree_graphOntoPigeonhole hhole hexp hmatch hs hξ hD
    (he.of_pcr fun _ hc => nodup_of_mem_graphOntoPigeonhole hc)

end Degree

section Examples

/-- Two pigeons with disjoint private blocks of four holes. -/
private def twoBlocks (u : Fin 2) (v : Fin 8) : Bool := decide (v.val / 4 = u.val)

/-- In the graph of two pigeons with disjoint private blocks of four holes, every pigeon has four
boundary holes and can be matched, so there is no polynomial calculus refutation of the onto
pigeonhole formula of degree `2` (`s = 2`, `c = 4`, `ξ = 1`, `K = 2`). -/
example : ¬ RefutableInDegree ((graphOntoPigeonhole twoBlocks).toBoolPolys (ZMod 2) ++
    boolAxioms {e : Fin 2 × Fin 8 // twoBlocks e.1 e.2 = true} (ZMod 2)) 2 := by
  refine not_refutableInDegree_graphOntoPigeonhole (s := 2) (c := 4) (ξ := 1) (K := 2)
    (fun w => ⟨⟨w.val / 4, by have := w.isLt; omega⟩, by simp [twoBlocks]⟩) (fun J hJ => ?_)
    (fun J hJ => ?_) (by norm_num) (by norm_num) (by norm_num)
  · have h : ∀ J : Finset (Fin 2),
        4 * #J ≤ #(uniqueNeighbors (fun u v => twoBlocks u v = true) J) := by decide
    have h' : (4 : ℝ) * #J ≤ #(uniqueNeighbors (fun u v => twoBlocks u v = true) J) := by
      exact_mod_cast h J
    linarith
  · exact ⟨fun u => ⟨4 * u.val, by have := u.isLt; omega⟩, fun u _ => by simp [twoBlocks],
      fun a _ b _ h => by simpa [Fin.ext_iff] using h⟩

end Examples

end Cslib.Logic.PL.PC
