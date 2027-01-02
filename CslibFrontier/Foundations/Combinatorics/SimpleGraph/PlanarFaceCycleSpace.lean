/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Orientation
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.PlanarDualSpanningTree
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.RotationSystems
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.CycleCover
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.EulerPoincare
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EndpointIncidence
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Lemma

/-!
# Planar Simple-Cycle Interiors, Interior Euler Identity, and Odd Dual Orientations

Zero-topology simple-cycle interior decomposition, combinatorial Jordan separation, interior-vertex
Euler identity, and bottom-up dual-spanning-tree clockwise-odd face orientations (the planar-dual
face-orbit counterpart of Little (1973), Section 2, Lemma 1) for `GraphRotationSystem G`,
re-exporting `PlanarDualSpanningTree`.

## Main definitions

* `Cslib.Combinatorics.PlanarAndRotationSystems.interiorEdges`, `boundaryDarts`,
  `SimpleCycleInterior`, `simpleCycleInterior`, `SimpleCycleInterior.interiorIncidence`,
  `SimpleCycleInterior.complement`: simple-cycle interior decomposition and complement.
* `Cslib.Combinatorics.PlanarAndRotationSystems.flipEdge`, `faceForwardCount`,
  `canonicalOrientation`, `boundaryForwardCount`, `orientFromDualTree`,
  `dualTreeOddFaceOrientation`: bottom-up dual-spanning-tree clockwise-odd graph orientation on
  `Cslib.ForMathlib.SimpleGraph.GraphOrientation` (planar-dual face-orbit counterpart of
  Little (1973), Section 2, Lemma 1).

## Main results

* `SimpleCycleInterior.boundaryDarts_outDeg_eq_one`, `boundaryDarts_inDeg_eq_one`,
  `boundaryDarts_eq_darts_or_reverse`, `boundaryDarts_card`: boundary traversal of simple cycles.
* `SimpleCycleInterior.jordan_separation`, `euler_le`, `euler_identity`: combinatorial Jordan
  separation and exact interior-vertex Euler identity `|V_strict_in| + |X| = |E_int| + 1`.
* `sum_faceForwardCount_eq`, `odd_faceForwardCount_orientFromDualTree`,
  `odd_faceForwardCount_dualTreeOddFaceOrientation`, `exists_oddFaceOrientation`: face-sum identity
  and dual face-orbit clockwise-odd orientation existence and construction.

## Attribution

Builds atop in-repo `cslib-community/cslib-frontier` modules at commit
`5254e8fa416bddf7860043efdfc6f37998daa2e8` (Apache-2.0,
`https://github.com/cslib-community/cslib-frontier`):

* Samuel Schlesinger: `Orientation.lean`, `RotationSystems.lean`, `EulerPoincare.lean`,
  `CycleCover.lean`, and `FiniteCount.lean` (with maintenance refactors by Win Wang).
* Erik Demaine: `EndpointIncidence.lean` (with maintenance refactors by Samuel Schlesinger and
  Brandon Weeks).

## References

* Charles H. C. Little, *Kasteleyn's Theorem and Arbitrary Graphs*, *Canad. J. Math.*
  25(4):758-764 (1973), DOI `10.4153/CJM-1973-077-1`, Section 2, Lemma 1 (printed p. 759;
  Cambridge Core open-access PDF, 7 pp.). Lemma 1 states the primal vertex-outvalency form (odd
  outvalency at each non-root vertex of a connected graph); this module proves its planar-dual
  face-orbit counterpart directly via a rooted dual spanning tree. As background context only,
  Little's Theorem 1 (pp. 759-760) derives an outgoing boundary parity identity for every non-root
  vertex subset before passing to planar duality; `sum_faceForwardCount_eq` supplies the counting
  identity used to derive a face-subset parity statement, while the subset-parity theorem itself
  is not registered here.
* Robin Thomas, *A survey of Pfaffian orientations of graphs*, ICM 2006 Vol. III, pp. 963-984,
  European Mathematical Society (2006), DOI `10.4171/022-3/47` (Section 1, Theorem 1.1, p. 2 /
  ICM p. 964; background survey on planar Pfaffian orientations).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PlanarAndRotationSystems

open scoped BigOperators
open Cslib.ForMathlib.SimpleGraph (GraphOrientation)

universe u

/-! ### Simple cycle interior, boundary darts, Jordan separation, and interior Euler identity -/

section CycleInterior

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Interior edges of a face set `X`: edges of `G` both of whose darts lie in faces of `X`. -/
def interiorEdges (R : GraphRotationSystem G) (X : Finset (Finset G.Dart)) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ d : G.Dart, d.edge = e → dartFace R d ∈ X

/-- Membership characterization of `interiorEdges`. -/
@[simp, scoped grind =]
lemma mem_interiorEdges_iff (R : GraphRotationSystem G) (X : Finset (Finset G.Dart)) (e : Sym2 V) :
    e ∈ interiorEdges R X ↔ e ∈ G.edgeFinset ∧ ∀ d : G.Dart, d.edge = e → dartFace R d ∈ X := by
  simp [interiorEdges]

/-- Dart-level characterization of `interiorEdges`. -/
lemma dart_edge_mem_interiorEdges_iff (R : GraphRotationSystem G) (X : Finset (Finset G.Dart))
    (d : G.Dart) :
    d.edge ∈ interiorEdges R X ↔ dartFace R d ∈ X ∧ dartFace R d.symm ∈ X := by
  rw [mem_interiorEdges_iff]
  refine ⟨fun ⟨_, h⟩ => ⟨h d rfl, h d.symm (SimpleGraph.Dart.edge_symm d)⟩, fun ⟨h1, h2⟩ =>
    ⟨SimpleGraph.mem_edgeFinset.mpr d.adj, fun x hx => ?_⟩⟩
  rcases (SimpleGraph.dart_edge_eq_iff x d).mp hx with rfl | rfl <;> assumption

/-- Boundary darts of `X`: darts in a face of `X` whose reversal lies outside `X`. -/
def boundaryDarts (R : GraphRotationSystem G) (X : Finset (Finset G.Dart)) : Finset G.Dart :=
  Finset.univ.filter fun d : G.Dart => dartFace R d ∈ X ∧ dartFace R d.symm ∉ X

/-- Membership characterization of `boundaryDarts`. -/
@[simp, scoped grind =]
lemma mem_boundaryDarts_iff (R : GraphRotationSystem G) (X : Finset (Finset G.Dart)) (d : G.Dart) :
    d ∈ boundaryDarts R X ↔ dartFace R d ∈ X ∧ dartFace R d.symm ∉ X := by
  simp [boundaryDarts]

/-- The reversal of a boundary dart is never a boundary dart. -/
lemma symm_notMem_boundaryDarts {R : GraphRotationSystem G} {X : Finset (Finset G.Dart)}
    {d : G.Dart} (hd : d ∈ boundaryDarts R X) : d.symm ∉ boundaryDarts R X := by
  rw [mem_boundaryDarts_iff] at hd ⊢
  exact fun h => hd.2 h.1

/-- Combinatorial interior decomposition of a simple cycle `C` in a connected genus-`0` rotation
system `(G, R)` relative to an outer face `f₀`. -/
structure SimpleCycleInterior (R : GraphRotationSystem G) {v₀ : V} (C : G.Walk v₀ v₀)
    (f₀ : Finset G.Dart) where
  /-- The outer face belongs to `dartFaceSet R`. -/
  root_mem : f₀ ∈ dartFaceSet R
  /-- Unique `ZMod 2` face coloring vanishing on `f₀` whose coboundary is `C`. -/
  faceColor : ↥(dartFaceSet R) → ZMod 2
  /-- Interior faces (color `1`). -/
  interiorFaces : Finset (Finset G.Dart)
  /-- Interior edges (both darts in `interiorFaces`). -/
  interiorEdges : Finset (Sym2 V)
  /-- Interior vertices (`V(C) ∪ strictInteriorVertices`). -/
  interiorVertices : Finset V
  /-- Strict interior vertices (`interiorVertices \ V(C)`). -/
  strictInteriorVertices : Finset V
  /-- Boundary darts of `C` whose face lies in `interiorFaces`. -/
  boundaryDarts : Finset G.Dart
  /-- The outer face receives color `0`. -/
  faceColor_root : faceColor ⟨f₀, root_mem⟩ = 0
  /-- The coboundary of `faceColor` equals the edge indicator of `C`. -/
  faceColor_coboundary : (dualIncidence R).transpose.mulVec faceColor = cycleEdgeVec C
  /-- Every interior face belongs to `dartFaceSet R`. -/
  interiorFaces_subset : interiorFaces ⊆ dartFaceSet R
  /-- Characterization of `interiorFaces` via `faceColor`. -/
  mem_interiorFaces_iff : ∀ f : ↥(dartFaceSet R), f.val ∈ interiorFaces ↔ faceColor f = 1
  /-- `interiorEdges` matches `PlanarAndRotationSystems.interiorEdges R interiorFaces`. -/
  interiorEdges_eq : interiorEdges = PlanarAndRotationSystems.interiorEdges R interiorFaces
  /-- `boundaryDarts` matches `PlanarAndRotationSystems.boundaryDarts R interiorFaces`. -/
  boundaryDarts_eq : boundaryDarts = PlanarAndRotationSystems.boundaryDarts R interiorFaces
  /-- `strictInteriorVertices` is `interiorVertices \ C.support.toFinset`. -/
  strictInteriorVertices_eq : strictInteriorVertices = interiorVertices \ C.support.toFinset
  /-- Every cycle vertex belongs to `interiorVertices`. -/
  cycle_subset_interiorVertices : C.support.toFinset ⊆ interiorVertices
  /-- Strict interior vertices are vertices off `C` incident to a dart of an interior face. -/
  mem_strictInteriorVertices_iff : ∀ u : V, u ∈ strictInteriorVertices ↔
    u ∉ C.support ∧ ∃ d : G.Dart, d.fst = u ∧ dartFace R d ∈ interiorFaces

/-- Construct the canonical `SimpleCycleInterior` of a closed trail (in particular, any simple
cycle) `C` in a dual-connected genus-`0` rotation system relative to an outer face `f₀`. -/
noncomputable def simpleCycleInterior (R : GraphRotationSystem G)
    (hconn : (dualGraph R).Connected) (hplan : orientableGenus R = 0) {v₀ : V} {C : G.Walk v₀ v₀}
    (hnd : C.edges.Nodup) {f₀ : Finset G.Dart} (hf₀ : f₀ ∈ dartFaceSet R) :
    SimpleCycleInterior R C f₀ :=
  have hex : ∃ q : ↥(dartFaceSet R) → ZMod 2,
      q ⟨f₀, hf₀⟩ = 0 ∧ (dualIncidence R).transpose.mulVec q = cycleEdgeVec C :=
    ((mem_cycleSpace_iff_existsUnique_faceColors R hconn hplan ⟨f₀, hf₀⟩ (cycleEdgeVec C)).mp
      (cycleEdgeVec_mem_cycleSpace hnd)).exists
  let q := Classical.choose hex
  have hq := Classical.choose_spec hex
  let X : Finset (Finset G.Dart) :=
    (dartFaceSet R).filter fun f => ∃ hf : f ∈ dartFaceSet R, q ⟨f, hf⟩ = 1
  let Vstrict : Finset V :=
    Finset.univ.filter fun u => u ∉ C.support ∧ ∃ d : G.Dart, d.fst = u ∧ dartFace R d ∈ X
  { root_mem := hf₀, faceColor := q, interiorFaces := X, interiorEdges := interiorEdges R X,
    interiorVertices := C.support.toFinset ∪ Vstrict, strictInteriorVertices := Vstrict,
    boundaryDarts := boundaryDarts R X, faceColor_root := hq.1, faceColor_coboundary := hq.2,
    interiorFaces_subset := Finset.filter_subset _ _,
    mem_interiorFaces_iff := fun f => by simp [X, f.property],
    interiorEdges_eq := rfl, boundaryDarts_eq := rfl,
    strictInteriorVertices_eq := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, Vstrict, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    cycle_subset_interiorVertices := Finset.subset_union_left,
    mem_strictInteriorVertices_iff := fun u => by simp [Vstrict] }

private lemma zmod2_eq_zero_of_ne_one {a : ZMod 2} (h : a ≠ 1) : a = 0 := by
  fin_cases a
  · rfl
  · exact absurd rfl h

omit [Fintype V] [DecidableRel G.Adj] in
private lemma cycle_support_toFinset_card {v₀ : V} {C : G.Walk v₀ v₀} (hC : C.IsCycle) :
    C.support.toFinset.card = C.length := by
  have htail : C.support.toFinset = C.support.tail.toFinset := by
    ext x
    cases h : C with
    | nil => exact absurd h hC.ne_nil
    | cons _ p =>
      simp only [List.mem_toFinset, SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_cons]
      exact ⟨fun hx => hx.elim (fun h1 => h1 ▸ p.end_mem_support) id, Or.inr⟩
  rw [htail, List.toFinset_card_of_nodup hC.support_nodup, List.length_tail,
    SimpleGraph.Walk.length_support, Nat.add_sub_cancel]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma walk_darts_snd_eq_next_fst {v₀ : V} (W : G.Walk v₀ v₀) {m : ℕ}
    (hm : m + 1 < W.darts.length) : W.darts[m].snd = W.darts[m + 1].fst := by
  have hs1 : some W.darts[m].snd = W.support[m + 1]? := by
    have h := congrArg (·[m]?) W.map_snd_darts
    rwa [List.getElem?_map, List.getElem?_eq_getElem (by omega), List.getElem?_tail] at h
  have hs2 : some W.darts[m + 1].fst = W.support[m + 1]? := by
    have h := congrArg (·[m + 1]?) W.map_fst_darts
    have hlt : m + 1 < W.support.length - 1 := by
      rw [SimpleGraph.Walk.length_support, Nat.add_sub_cancel, ← SimpleGraph.Walk.length_darts]
      exact hm
    rwa [List.getElem?_map, List.getElem?_eq_getElem hm, List.getElem?_dropLast,
      ite_eq_left hlt] at h
  exact Option.some.inj (hs1.trans hs2.symm)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma isCycle_incident_edges_eq_pair {v₀ : V} {C : G.Walk v₀ v₀} (hC : C.IsCycle)
    {u : V} (hu : u ∈ C.support) :
    ∃ y z : V, y ≠ z ∧ G.Adj u y ∧ G.Adj u z ∧ ∀ w : V, s(u, w) ∈ C.edges ↔ w = y ∨ w = z := by
  classical
  have hC' : (C.rotate u hu).IsCycle := hC.rotate hu
  have hperm := (C.rotate_edges u hu).perm
  cases hC'_eq : C.rotate u hu with
  | nil => exact absurd hC'_eq hC'.ne_nil
  | @cons _ y _ huy p =>
    rw [hC'_eq] at hC' hperm
    obtain ⟨hp, hnot⟩ := (SimpleGraph.Walk.cons_isCycle_iff p huy).mp hC'
    have hp_ne : ¬ p.Nil := fun | .nil => G.ne_of_adj huy rfl
    have hsz : s(u, p.penultimate) ∈ p.edges := hp.mk_end_mem_edges_iff.mpr ⟨rfl, hp_ne⟩
    refine ⟨y, p.penultimate, fun h => hnot ((congrArg (s(u, ·) ∈ p.edges) h).mpr hsz),
      huy, p.edges_subset_edgeSet hsz, ?_⟩
    intro w
    simp [← hperm.mem_iff, hp.mk_end_mem_edges_iff, G.ne_of_adj huy, hp_ne]

section SimpleCycleInteriorLemmas

variable {R : GraphRotationSystem G} {v₀ : V} {C : G.Walk v₀ v₀} {f₀ : Finset G.Dart}

/-- The outer face `f₀` does not belong to `I.interiorFaces`. -/
lemma SimpleCycleInterior.root_notMem_interiorFaces (I : SimpleCycleInterior R C f₀) :
    f₀ ∉ I.interiorFaces := fun h =>
  zero_ne_one (I.faceColor_root.symm.trans ((I.mem_interiorFaces_iff ⟨f₀, I.root_mem⟩).mp h))

/-- A dart's face belongs to `I.interiorFaces` iff `I.faceColor` assigns `1` to `dartFaceVal R d`.
-/
@[simp, scoped grind =]
lemma SimpleCycleInterior.dartFace_mem_interiorFaces_iff (I : SimpleCycleInterior R C f₀)
    (d : G.Dart) : dartFace R d ∈ I.interiorFaces ↔ I.faceColor (dartFaceVal R d) = 1 :=
  dartFaceVal_val R d ▸ I.mem_interiorFaces_iff (dartFaceVal R d)

/-- Rotating a dart around its tail vertex toggles `faceColor` iff the dart's edge lies on `C`. -/
lemma SimpleCycleInterior.faceColor_rot (I : SimpleCycleInterior R C f₀) (d : G.Dart) :
    I.faceColor (dartFaceVal R (R.rot d)) =
      I.faceColor (dartFaceVal R d) + if d.edge ∈ C.edges then 1 else 0 := by
  have h1 := congrFun I.faceColor_coboundary ⟨d.edge, SimpleGraph.mem_edgeFinset.mpr d.adj⟩
  rw [dualIncidence_transpose_mulVec_dart, cycleEdgeVec_apply] at h1
  rw [dartFaceVal_rot_eq_symm, ← h1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Off `C`, reversing a dart preserves membership in `I.interiorFaces`. -/
lemma SimpleCycleInterior.symm_mem_interiorFaces_of_notMem_edges (I : SimpleCycleInterior R C f₀)
    {d : G.Dart} (hnot : d.edge ∉ C.edges) (hd : dartFace R d ∈ I.interiorFaces) :
    dartFace R d.symm ∈ I.interiorFaces := by
  have hr := I.faceColor_rot d
  rw [ite_eq_right hnot, add_zero, dartFaceVal_rot_eq_symm] at hr
  exact (I.dartFace_mem_interiorFaces_iff d.symm).mpr
    (hr.trans ((I.dartFace_mem_interiorFaces_iff d).mp hd))

/-- A dart belongs to `I.boundaryDarts` iff its edge lies on `C` and its face lies in
`I.interiorFaces`. -/
lemma SimpleCycleInterior.mem_boundaryDarts_iff_edge_mem (I : SimpleCycleInterior R C f₀)
    (d : G.Dart) : d ∈ I.boundaryDarts ↔ d.edge ∈ C.edges ∧ dartFace R d ∈ I.interiorFaces := by
  rw [I.boundaryDarts_eq, mem_boundaryDarts_iff]
  have hcob := congrFun I.faceColor_coboundary ⟨d.edge, SimpleGraph.mem_edgeFinset.mpr d.adj⟩
  rw [dualIncidence_transpose_mulVec_dart, cycleEdgeVec_apply] at hcob
  rw [I.dartFace_mem_interiorFaces_iff d, I.dartFace_mem_interiorFaces_iff d.symm]
  refine ⟨fun ⟨hd, hds⟩ => ⟨Classical.byContradiction fun hnot => ?_, hd⟩,
    fun ⟨he, hd⟩ => ⟨hd, fun hds => ?_⟩⟩
  · rw [ite_eq_right hnot, CharTwo.add_eq_zero] at hcob
    exact hds (hcob.symm.trans hd)
  · rw [ite_eq_left he, hd, hds, CharTwo.add_self_eq_zero] at hcob
    exact zero_ne_one hcob

/-- Face colors are constant on all darts outgoing from any vertex off `C`. -/
lemma SimpleCycleInterior.faceColor_eq_of_notMem_support (I : SimpleCycleInterior R C f₀) {u : V}
    (hu : u ∉ C.support) {d₁ d₂ : G.Dart} (h₁ : d₁.fst = u) (h₂ : d₂.fst = u) :
    I.faceColor (dartFaceVal R d₁) = I.faceColor (dartFaceVal R d₂) := by
  have hiter : ∀ k : ℕ, (R.rot^[k] d₁).fst = u ∧
      I.faceColor (dartFaceVal R (R.rot^[k] d₁)) = I.faceColor (dartFaceVal R d₁) := fun k => by
    induction k with
    | zero => exact ⟨h₁, rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hnot : (R.rot^[m] d₁).edge ∉ C.edges := fun hm =>
        hu (ih.1 ▸ SimpleGraph.Walk.fst_mem_support_of_mem_edges C hm)
      exact ⟨(R.rot_fst _).trans ih.1, by rw [I.faceColor_rot, ite_eq_right hnot, add_zero, ih.2]⟩
  obtain ⟨k, hk⟩ :=
    (mem_permOrbitFinset_iff R.rot d₁ d₂).mp (R.rot_single_orbit d₁ d₂ (h₁.trans h₂.symm))
  exact (hk ▸ (hiter k).2).symm

/-- Combinatorial Jordan separation: every edge incident to a strict interior vertex of `C` stays
inside `I.interiorVertices` and belongs to `I.interiorEdges`. -/
theorem SimpleCycleInterior.jordan_separation (I : SimpleCycleInterior R C f₀) {u w : V}
    (hu : u ∈ I.strictInteriorVertices) (huw : G.Adj u w) :
    w ∈ I.interiorVertices ∧ s(u, w) ∈ I.interiorEdges := by
  obtain ⟨hu_not, d₀, hd₀_fst, hd₀_in⟩ := (I.mem_strictInteriorVertices_iff u).mp hu
  let d : G.Dart := ⟨(u, w), huw⟩
  have hd_in : dartFace R d ∈ I.interiorFaces := (I.dartFace_mem_interiorFaces_iff d).mpr
    ((I.faceColor_eq_of_notMem_support hu_not rfl hd₀_fst).trans
      ((I.dartFace_mem_interiorFaces_iff d₀).mp hd₀_in))
  have hds_in : dartFace R d.symm ∈ I.interiorFaces :=
    I.symm_mem_interiorFaces_of_notMem_edges
      (fun hm => hu_not (SimpleGraph.Walk.fst_mem_support_of_mem_edges C hm)) hd_in
  refine ⟨?_, I.interiorEdges_eq ▸ (dart_edge_mem_interiorEdges_iff R _ d).mpr ⟨hd_in, hds_in⟩⟩
  by_cases hw : w ∈ C.support
  · exact I.cycle_subset_interiorVertices (List.mem_toFinset.mpr hw)
  · exact (Finset.mem_sdiff.mp (I.strictInteriorVertices_eq ▸
      (I.mem_strictInteriorVertices_iff w).mpr ⟨hw, d.symm, rfl, hds_in⟩)).1

private lemma SimpleCycleInterior.dart_or_symm_mem_boundaryDarts (I : SimpleCycleInterior R C f₀)
    {d : G.Dart} (hd : d.edge ∈ C.edges) : d ∈ I.boundaryDarts ∨ d.symm ∈ I.boundaryDarts := by
  have hc := congrFun I.faceColor_coboundary ⟨d.edge, SimpleGraph.mem_edgeFinset.mpr d.adj⟩
  rw [dualIncidence_transpose_mulVec_dart, cycleEdgeVec_apply, ite_eq_left hd] at hc
  by_cases h1 : I.faceColor (dartFaceVal R d) = 1
  · exact Or.inl ((I.mem_boundaryDarts_iff_edge_mem d).mpr
      ⟨hd, (I.dartFace_mem_interiorFaces_iff d).mpr h1⟩)
  · rw [zmod2_eq_zero_of_ne_one h1, zero_add] at hc
    exact Or.inr ((I.mem_boundaryDarts_iff_edge_mem d.symm).mpr
      ⟨by simpa using hd, (I.dartFace_mem_interiorFaces_iff d.symm).mpr hc⟩)

private lemma SimpleCycleInterior.vertex_cycle_darts_split (I : SimpleCycleInterior R C f₀)
    (hC : C.IsCycle) {u : V} (hu : u ∈ C.support) :
    ∃ d_out d_in_rev : G.Dart,
      d_out.fst = u ∧ d_in_rev.fst = u ∧ d_out ≠ d_in_rev ∧
      d_out ∈ I.boundaryDarts ∧ d_in_rev.symm ∈ I.boundaryDarts ∧
      ∀ d : G.Dart, d.fst = u → (d.edge ∈ C.edges ↔ d = d_out ∨ d = d_in_rev) := by
  classical
  obtain ⟨y, z, hyz, huy, huz, hpair⟩ := isCycle_incident_edges_eq_pair hC hu
  let dy : G.Dart := ⟨(u, y), huy⟩
  let dz : G.Dart := ⟨(u, z), huz⟩
  have hdyz : dy ≠ dz := fun h => hyz (congrArg (fun x : G.Dart => x.snd) h)
  have hcd : ∀ d : G.Dart, d.fst = u → (d.edge ∈ C.edges ↔ d = dy ∨ d = dz) := fun d hd => by
    rw [show d.edge = s(u, d.snd) from hd ▸ rfl, hpair d.snd]
    exact ⟨fun h => h.imp (fun hy => SimpleGraph.Dart.ext _ _ (Prod.ext hd hy))
        (fun hz => SimpleGraph.Dart.ext _ _ (Prod.ext hd hz)),
      fun h => h.imp (congrArg (fun x : G.Dart => x.snd)) (congrArg (fun x : G.Dart => x.snd))⟩
  have hfst : ∀ m : ℕ, (R.rot^[m] dy).fst = u := fun m => by
    induction m with
    | zero => rfl
    | succ _ ih => rw [Function.iterate_succ_apply', R.rot_fst, ih]
  have hex : ∃ m : ℕ, 0 < m ∧ R.rot^[m] dy = dz := by
    obtain ⟨m, hm⟩ := (mem_permOrbitFinset_iff R.rot dy dz).mp (R.rot_single_orbit dy dz rfl)
    exact ⟨m, Nat.pos_of_ne_zero fun hz => hdyz (by simpa [hz] using hm), hm⟩
  let m := Nat.find hex
  obtain ⟨hm_pos, hm_eq⟩ := Nat.find_spec hex
  have hval : ∀ j, 0 < j → j ≤ m →
      I.faceColor (dartFaceVal R (R.rot^[j] dy)) = I.faceColor (dartFaceVal R dy) + 1 :=
    fun j hj1 hjm => by
      induction j with
      | zero => omega
      | succ r ih =>
        rw [Function.iterate_succ_apply', I.faceColor_rot]
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · simp [(hcd dy rfl).mpr (Or.inl rfl)]
        · have hnot : (R.rot^[r] dy).edge ∉ C.edges := fun hm' => by
            rcases (hcd _ (hfst r)).mp hm' with hy' | hz'
            · refine Nat.find_min hex (m := m - r) (by omega) ⟨by omega, ?_⟩
              rw [← hy', ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hm_eq]
            · exact Nat.find_min hex (m := r) (by omega) ⟨hr, hz'⟩
          rw [ite_eq_right hnot, add_zero, ih hr (by omega)]
  have hdiff : I.faceColor (dartFaceVal R dz) = I.faceColor (dartFaceVal R dy) + 1 :=
    hm_eq ▸ hval m hm_pos le_rfl
  have hbd : ∀ a b : G.Dart, a.edge ∈ C.edges → b.edge ∈ C.edges →
      I.faceColor (dartFaceVal R a) = 1 → I.faceColor (dartFaceVal R b) = 0 →
      a ∈ I.boundaryDarts ∧ b.symm ∈ I.boundaryDarts := fun a b ha hb ha1 hb0 =>
    ⟨(I.mem_boundaryDarts_iff_edge_mem a).mpr ⟨ha, (I.dartFace_mem_interiorFaces_iff a).mpr ha1⟩,
      (I.dart_or_symm_mem_boundaryDarts hb).resolve_left fun hm' => zero_ne_one (hb0.symm.trans
        ((I.dartFace_mem_interiorFaces_iff b).mp ((I.mem_boundaryDarts_iff_edge_mem _).mp hm').2))⟩
  by_cases hy1 : I.faceColor (dartFaceVal R dy) = 1
  · obtain ⟨h1, h2⟩ := hbd dy dz ((hcd dy rfl).mpr (Or.inl rfl)) ((hcd dz rfl).mpr (Or.inr rfl))
      hy1 (by rw [hdiff, hy1]; decide)
    exact ⟨dy, dz, rfl, rfl, hdyz, h1, h2, hcd⟩
  · have hy0 := zmod2_eq_zero_of_ne_one hy1
    obtain ⟨h1, h2⟩ := hbd dz dy ((hcd dz rfl).mpr (Or.inr rfl)) ((hcd dy rfl).mpr (Or.inl rfl))
      (by rw [hdiff, hy0]; decide) hy0
    exact ⟨dz, dy, rfl, rfl, hdyz.symm, h1, h2, fun d hd => by rw [hcd d hd, or_comm]⟩

/-- Every vertex on the simple cycle `C` has out-degree `1` in `I.boundaryDarts`. -/
theorem SimpleCycleInterior.boundaryDarts_outDeg_eq_one (I : SimpleCycleInterior R C f₀)
    (hC : C.IsCycle) {u : V} (hu : u ∈ C.support) :
    (I.boundaryDarts.filter fun d => d.fst = u).card = 1 := by
  obtain ⟨d_out, d_in_rev, hout_f, -, -, hout_mem, hin_mem, hcd⟩ :=
    I.vertex_cycle_darts_split hC hu
  have heq : I.boundaryDarts.filter (fun d => d.fst = u) = {d_out} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hd_b, hd_f⟩ => ?_, fun h => h ▸ ⟨hout_mem, hout_f⟩⟩
    rcases (hcd d hd_f).mp ((I.mem_boundaryDarts_iff_edge_mem d).mp hd_b).1 with rfl | rfl
    · rfl
    · have hnot : d.symm.symm ∉ I.boundaryDarts :=
        I.boundaryDarts_eq ▸ symm_notMem_boundaryDarts (I.boundaryDarts_eq ▸ hin_mem)
      exact absurd hd_b (by simpa only [SimpleGraph.Dart.symm_symm] using hnot)
  rw [heq, Finset.card_singleton]

/-- Every vertex on the simple cycle `C` has in-degree `1` in `I.boundaryDarts`. -/
theorem SimpleCycleInterior.boundaryDarts_inDeg_eq_one (I : SimpleCycleInterior R C f₀)
    (hC : C.IsCycle) {u : V} (hu : u ∈ C.support) :
    (I.boundaryDarts.filter fun d => d.snd = u).card = 1 := by
  obtain ⟨d_out, d_in_rev, -, hin_f, -, hout_mem, hin_mem, hcd⟩ :=
    I.vertex_cycle_darts_split hC hu
  have heq : I.boundaryDarts.filter (fun d => d.snd = u) = {d_in_rev.symm} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hd_b, hd_s⟩ => ?_, fun h => h ▸ ⟨hin_mem, hin_f⟩⟩
    have hsym_e : d.symm.edge ∈ C.edges :=
      SimpleGraph.Dart.edge_symm d ▸ ((I.mem_boundaryDarts_iff_edge_mem d).mp hd_b).1
    rcases (hcd d.symm hd_s).mp hsym_e with h | h
    · exact absurd (h ▸ I.boundaryDarts_eq ▸ hout_mem)
        (symm_notMem_boundaryDarts (I.boundaryDarts_eq ▸ hd_b))
    · rw [← SimpleGraph.Dart.symm_symm d, h]
  rw [heq, Finset.card_singleton]

/-- `I.boundaryDarts` is either `C.darts.toFinset` or `C.reverse.darts.toFinset`. -/
theorem SimpleCycleInterior.boundaryDarts_eq_darts_or_reverse (I : SimpleCycleInterior R C f₀)
    (hC : C.IsCycle) :
    I.boundaryDarts = C.darts.toFinset ∨ I.boundaryDarts = C.reverse.darts.toFinset := by
  have hlen : 0 < C.darts.length := by
    rw [SimpleGraph.Walk.length_darts]
    have := hC.three_le_length
    omega
  have hnd_e : (C.darts.map SimpleGraph.Dart.edge).Nodup := C.edges_eq_map_darts ▸ hC.edges_nodup
  have hmem_e : ∀ d : G.Dart, d.edge ∈ C.edges → d ∈ C.darts ∨ d.symm ∈ C.darts := fun d hd => by
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp (C.edges_eq_map_darts ▸ hd)
    rcases (SimpleGraph.dart_edge_eq_iff x d).mp hxe with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr (by simpa only [SimpleGraph.Dart.symm_symm] using hx)
  have hstep : ∀ (m : ℕ) (hm : m + 1 < C.darts.length),
      C.darts[m] ∈ I.boundaryDarts ↔ C.darts[m + 1] ∈ I.boundaryDarts := fun m hm => by
    have hm0 : m < C.darts.length := by omega
    have hne : C.darts[m + 1] ≠ C.darts[m].symm := fun heq => by
      have := (List.nodup_iff_injective_getElem.mp hnd_e)
        (a₁ := ⟨m, by simpa using hm0⟩) (a₂ := ⟨m + 1, by simpa using hm⟩) (by simp [heq])
      simp at this
    have he_next : C.darts[m + 1].edge ∈ C.edges :=
      C.edges_eq_map_darts.symm ▸ List.mem_map.mpr ⟨_, List.getElem_mem hm, rfl⟩
    have he_prev : C.darts[m].symm.edge ∈ C.edges :=
      SimpleGraph.Dart.edge_symm _ ▸ C.edges_eq_map_darts.symm ▸
        List.mem_map.mpr ⟨_, List.getElem_mem hm0, rfl⟩
    obtain ⟨d_out, d_in_rev, -, -, -, hout, hin, hcd⟩ :=
      I.vertex_cycle_darts_split hC (SimpleGraph.Walk.fst_mem_support_of_mem_edges C he_next)
    have hnot_in : d_in_rev ∉ I.boundaryDarts := by
      have h' : d_in_rev.symm.symm ∉ I.boundaryDarts :=
        I.boundaryDarts_eq ▸ symm_notMem_boundaryDarts (I.boundaryDarts_eq ▸ hin)
      simpa only [SimpleGraph.Dart.symm_symm] using h'
    rcases (hcd _ (walk_darts_snd_eq_next_fst C hm)).mp he_prev with h1 | h1 <;>
      rcases (hcd _ rfl).mp he_next with h2 | h2
    · exact absurd (h2.trans h1.symm) hne
    · rw [← SimpleGraph.Dart.symm_symm C.darts[m], h1, h2]
      exact iff_of_false
        (I.boundaryDarts_eq ▸ symm_notMem_boundaryDarts (I.boundaryDarts_eq ▸ hout)) hnot_in
    · rw [← SimpleGraph.Dart.symm_symm C.darts[m], h1, h2]
      exact iff_of_true hin hout
    · exact absurd (h2.trans h1.symm) hne
  have hall : ∀ d ∈ C.darts, d ∈ I.boundaryDarts ↔ C.darts[0] ∈ I.boundaryDarts := fun d hd => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    induction i with
    | zero => exact Iff.rfl
    | succ m ih => exact (hstep m hi).symm.trans (ih (by omega) (List.getElem_mem _))
  by_cases h0 : C.darts[0] ∈ I.boundaryDarts
  · refine Or.inl (Finset.ext fun d => ?_)
    rw [List.mem_toFinset]
    exact ⟨fun hd => (hmem_e d ((I.mem_boundaryDarts_iff_edge_mem d).mp hd).1).resolve_right
      fun hds => symm_notMem_boundaryDarts (I.boundaryDarts_eq ▸ hd)
        (I.boundaryDarts_eq ▸ (hall _ hds).mpr h0), fun hd => (hall d hd).mpr h0⟩
  · refine Or.inr (Finset.ext fun d => ?_)
    rw [List.mem_toFinset, SimpleGraph.Walk.mem_darts_reverse]
    refine ⟨fun hd => (hmem_e d ((I.mem_boundaryDarts_iff_edge_mem d).mp hd).1).resolve_left
      fun hdc => h0 ((hall d hdc).mp hd), fun hds => ?_⟩
    have he : d.symm.edge ∈ C.edges := C.edges_eq_map_darts.symm ▸ List.mem_map.mpr ⟨_, hds, rfl⟩
    simpa only [SimpleGraph.Dart.symm_symm] using
      (I.dart_or_symm_mem_boundaryDarts he).resolve_left (mt (hall _ hds).mp h0)

/-- The cardinality of `I.boundaryDarts` equals `C.edges.toFinset.card` (hence `C.length`
whenever `C.edges.Nodup`). -/
lemma SimpleCycleInterior.boundaryDarts_card (I : SimpleCycleInterior R C f₀) :
    I.boundaryDarts.card = C.edges.toFinset.card := by
  refine Finset.card_bij (fun d _ => d.edge)
    (fun d hd => List.mem_toFinset.mpr ((I.mem_boundaryDarts_iff_edge_mem d).mp hd).1)
    (fun d₁ hd₁ d₂ hd₂ heq => ((SimpleGraph.dart_edge_eq_iff d₁ d₂).mp heq).elim id fun h =>
      absurd (h ▸ I.boundaryDarts_eq ▸ hd₁)
        (symm_notMem_boundaryDarts (I.boundaryDarts_eq ▸ hd₂)))
    (fun e he => ?_)
  have heC : e ∈ C.edges := List.mem_toFinset.mp he
  let d := edgeDart ⟨e, G.mem_edgeFinset.mpr (C.edges_subset_edgeSet heC)⟩
  have hde : d.edge = e := edgeDart_edge _
  rcases I.dart_or_symm_mem_boundaryDarts (hde.symm ▸ heC) with hd | hds
  · exact ⟨d, hd, hde⟩
  · exact ⟨d.symm, hds, by simpa using hde⟩

/-- Cycle edges and interior edges are disjoint. -/
lemma SimpleCycleInterior.disjoint_edges_interiorEdges (I : SimpleCycleInterior R C f₀) :
    Disjoint C.edges.toFinset I.interiorEdges :=
  Finset.disjoint_left.mpr fun e h1 h2 => by
    have heG : e ∈ G.edgeFinset := ((mem_interiorEdges_iff R _ e).mp (I.interiorEdges_eq ▸ h2)).1
    let d := edgeDart ⟨e, heG⟩
    have hde : d.edge = e := edgeDart_edge _
    have heC : d.edge ∈ C.edges := hde.symm ▸ List.mem_toFinset.mp h1
    have hboth := (dart_edge_mem_interiorEdges_iff R I.interiorFaces d).mp
      (hde.symm ▸ I.interiorEdges_eq ▸ h2)
    have hcob := congrFun I.faceColor_coboundary ⟨d.edge, SimpleGraph.mem_edgeFinset.mpr d.adj⟩
    rw [dualIncidence_transpose_mulVec_dart, cycleEdgeVec_apply, ite_eq_left heC,
      (I.dartFace_mem_interiorFaces_iff d).mp hboth.1,
      (I.dartFace_mem_interiorFaces_iff d.symm).mp hboth.2, CharTwo.add_self_eq_zero] at hcob
    exact zero_ne_one hcob

/-- Every endpoint of an edge in `C.edges ∪ I.interiorEdges` belongs to `I.interiorVertices`. -/
lemma SimpleCycleInterior.mem_interiorVertices_of_mem_edge (I : SimpleCycleInterior R C f₀)
    {e : Sym2 V} (he : e ∈ C.edges.toFinset ∪ I.interiorEdges) {v : V} (hv : v ∈ e) :
    v ∈ I.interiorVertices := by
  by_cases hvC : v ∈ C.support
  · exact I.cycle_subset_interiorVertices (List.mem_toFinset.mpr hvC)
  · rcases Finset.mem_union.mp he with hC | hint
    · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact absurd (SimpleGraph.Walk.fst_mem_support_of_mem_edges C (List.mem_toFinset.mp hC)) hvC
    · have heG : e ∈ G.edgeFinset :=
        ((mem_interiorEdges_iff R _ e).mp (I.interiorEdges_eq ▸ hint)).1
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
      let d : G.Dart := ⟨(v, w), G.mem_edgeFinset.mp heG⟩
      have hd_in : dartFace R d ∈ I.interiorFaces :=
        ((dart_edge_mem_interiorEdges_iff R _ d).mp (I.interiorEdges_eq ▸ hint)).1
      exact (Finset.mem_sdiff.mp (I.strictInteriorVertices_eq ▸
        (I.mem_strictInteriorVertices_iff v).mpr ⟨hvC, d, rfl, hd_in⟩)).1

/-- The `ZMod 2` incidence matrix of the interior submap `(I.interiorVertices, C.edges ∪
I.interiorEdges)`. -/
def SimpleCycleInterior.interiorIncidence (I : SimpleCycleInterior R C f₀) :
    Matrix ↥I.interiorVertices ↥(C.edges.toFinset ∪ I.interiorEdges) (ZMod 2) :=
  fun v e => if v.val ∈ e.val then 1 else 0

/-- Defining equation for entries of `SimpleCycleInterior.interiorIncidence`. -/
@[simp, scoped grind =]
lemma SimpleCycleInterior.interiorIncidence_apply (I : SimpleCycleInterior R C f₀)
    (v : ↥I.interiorVertices) (e : ↥(C.edges.toFinset ∪ I.interiorEdges)) :
    I.interiorIncidence v e = if v.val ∈ e.val then 1 else 0 := by rfl

/-- Every edge of `C` or `I.interiorEdges` belongs to `G.edgeFinset`. -/
lemma SimpleCycleInterior.edges_union_interiorEdges_subset (I : SimpleCycleInterior R C f₀) :
    C.edges.toFinset ∪ I.interiorEdges ⊆ G.edgeFinset := Finset.union_subset
  (fun _ he => G.mem_edgeFinset.mpr (C.edges_subset_edgeSet (List.mem_toFinset.mp he)))
  (fun e he => ((mem_interiorEdges_iff R _ e).mp (I.interiorEdges_eq ▸ he)).1)

/-- The interior incidence matrix has rank `C.length + |V_strict_in| - 1`. -/
lemma SimpleCycleInterior.rank_interiorIncidence_add_one (I : SimpleCycleInterior R C f₀)
    (hconn : G.Connected) (hC : C.IsCycle) :
    I.interiorIncidence.rank + 1 = C.length + I.strictInteriorVertices.card := by
  let E_H := C.edges.toFinset ∪ I.interiorEdges
  let eDart (e : ↥E_H) : G.Dart := edgeDart ⟨e.val, I.edges_union_interiorEdges_subset e.property⟩
  have hde : ∀ e : ↥E_H, (eDart e).edge = e.val := fun e => edgeDart_edge _
  let uH : ↥E_H → ↥I.interiorVertices := fun e => ⟨(eDart e).fst,
    I.mem_interiorVertices_of_mem_edge e.property (hde e ▸ Sym2.mem_mk_left _ _)⟩
  let vH : ↥E_H → ↥I.interiorVertices := fun e => ⟨(eDart e).snd,
    I.mem_interiorVertices_of_mem_edge e.property (hde e ▸ Sym2.mem_mk_right _ _)⟩
  have hmat : I.interiorIncidence = Cslib.ForMathlib.Matrix.endpointIncidence uH vH := by
    ext w e
    simp only [SimpleCycleInterior.interiorIncidence_apply,
      Cslib.ForMathlib.Matrix.endpointIncidence, Subtype.ext_iff, uH, vH, ← hde e]
    change (if w.val ∈ s((eDart e).fst, (eDart e).snd) then (1 : ZMod 2) else 0) = _
    by_cases h1 : w.val = (eDart e).fst
    · simp [h1, (eDart e).fst_ne_snd, -SimpleGraph.Dart.sym2Mk_fst_snd, Sym2.mem_iff]
    · by_cases h2 : w.val = (eDart e).snd <;>
        simp [h1, h2, -SimpleGraph.Dart.sym2Mk_fst_snd, Sym2.mem_iff]
  have hv₀ : v₀ ∈ I.interiorVertices :=
    I.cycle_subset_interiorVertices (List.mem_toFinset.mpr C.start_mem_support)
  have hhr := Cslib.ForMathlib.Matrix.rank_endpointIncidence_add_one uH vH ⟨v₀, hv₀⟩
    fun s hs a b => by
      have hstep : ∀ {x y : V} (hx : x ∈ I.interiorVertices) (hy : y ∈ I.interiorVertices),
          s(x, y) ∈ E_H → s ⟨x, hx⟩ = s ⟨y, hy⟩ := fun {x y} hx hy hxy => by
        let e : ↥E_H := ⟨s(x, y), hxy⟩
        have hxyG : G.Adj x y := G.mem_edgeFinset.mp (I.edges_union_interiorEdges_subset hxy)
        rcases (SimpleGraph.dart_edge_eq_iff (eDart e) ⟨(x, y), hxyG⟩).mp (hde e) with h | h
        · simpa only [uH, vH, h] using hs e
        · simpa [uH, vH, h] using (hs e).symm
      have hwalk : ∀ {p₁ p₂ : V} (w : G.Walk p₁ p₂), (∀ e ∈ w.edges, e ∈ E_H) →
          ∀ (h₁ : p₁ ∈ I.interiorVertices) (h₂ : p₂ ∈ I.interiorVertices),
            s ⟨p₁, h₁⟩ = s ⟨p₂, h₂⟩ := fun w => by
        induction w with
        | nil => exact fun _ _ _ => rfl
        | @cons x₁ y₁ _ _ w ih =>
          intro hw h₁ h₂
          have hy₁ := I.mem_interiorVertices_of_mem_edge (hw _ List.mem_cons_self)
            (Sym2.mem_mk_right _ _)
          exact (hstep h₁ hy₁ (hw _ List.mem_cons_self)).trans
            (ih (fun e h => hw e (List.mem_cons_of_mem _ h)) hy₁ h₂)
      have hreach : ∀ {x y : V} (q : G.Walk x y), y = v₀ → ∀ (hx : x ∈ I.interiorVertices),
          s ⟨x, hx⟩ = s ⟨v₀, hv₀⟩ := fun q => by
        induction q with
        | nil => exact fun h _ => congrArg s (Subtype.ext h)
        | @cons x y _ hxy q ih =>
          intro hyv hx
          by_cases hxC : x ∈ C.support
          · exact hwalk (C.takeUntil x hxC).reverse
              (fun e he => Finset.mem_union_left _ (List.mem_toFinset.mpr
                (C.edges_takeUntil_subset_edges hxC
                  (List.mem_reverse.mp (SimpleGraph.Walk.edges_reverse _ ▸ he))))) hx hv₀
          · have hx_s : x ∈ I.strictInteriorVertices :=
              I.strictInteriorVertices_eq ▸ Finset.mem_sdiff.mpr ⟨hx, mt List.mem_toFinset.mp hxC⟩
            obtain ⟨hy_in, hxy_int⟩ := I.jordan_separation hx_s hxy
            exact (hstep hx hy_in (Finset.mem_union_right _ hxy_int)).trans (ih hyv hy_in)
      exact (hreach (hconn a.val v₀).some rfl a.property).trans
        (hreach (hconn b.val v₀).some rfl b.property).symm
  have hsdiff := Finset.card_sdiff_add_card_eq_card I.cycle_subset_interiorVertices
  rw [← I.strictInteriorVertices_eq, cycle_support_toFinset_card hC] at hsdiff
  rw [← hmat, Fintype.card_coe] at hhr
  omega

/-- A face vector supported on `I.interiorFaces` has zero coboundary off
`C.edges ∪ I.interiorEdges`. -/
lemma SimpleCycleInterior.dualIncidence_transpose_mulVec_eq_zero_outside
    (I : SimpleCycleInterior R C f₀) {q : ↥(dartFaceSet R) → ZMod 2}
    (hq : ∀ f : ↥(dartFaceSet R), f.val ∉ I.interiorFaces → q f = 0)
    {e : ↥G.edgeFinset} (hnot : e.val ∉ C.edges.toFinset ∪ I.interiorEdges) :
    (dualIncidence R).transpose.mulVec q e = 0 := by
  let d := edgeDart e
  have hde : d.edge = e.val := edgeDart_edge e
  have hnotC : d.edge ∉ C.edges :=
    fun h => hnot (hde ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr h))
  have hnot1 : dartFace R d ∉ I.interiorFaces := fun h => hnot (hde ▸ Finset.mem_union_right _
    (I.interiorEdges_eq ▸ (dart_edge_mem_interiorEdges_iff R _ d).mpr
      ⟨h, I.symm_mem_interiorFaces_of_notMem_edges hnotC h⟩))
  have hnot2 : dartFace R d.symm ∉ I.interiorFaces := fun h =>
    hnot1 (by simpa only [SimpleGraph.Dart.symm_symm] using
      I.symm_mem_interiorFaces_of_notMem_edges (by simpa using hnotC) h)
  have heq : e = ⟨d.edge, SimpleGraph.mem_edgeFinset.mpr d.adj⟩ := Subtype.ext hde.symm
  rw [heq, dualIncidence_transpose_mulVec_dart, hq _ (by rwa [dartFaceVal_val]),
    hq _ (by rwa [dartFaceVal_val]), add_zero]

/-- The kernel of `I.interiorIncidence` has `ZMod 2`-dimension at least `I.interiorFaces.card`. -/
lemma SimpleCycleInterior.card_interiorFaces_le_finrank_ker (I : SimpleCycleInterior R C f₀)
    (hconn : (dualGraph R).Connected) :
    I.interiorFaces.card ≤ Module.finrank (ZMod 2) I.interiorIncidence.mulVecLin.ker := by
  let E_H := C.edges.toFinset ∪ I.interiorEdges
  let extQ : (↥I.interiorFaces → ZMod 2) → (↥(dartFaceSet R) → ZMod 2) :=
    fun qX f => if hf : f.val ∈ I.interiorFaces then qX ⟨f.val, hf⟩ else 0
  have hextQ_out : ∀ qX (e : ↥G.edgeFinset), e.val ∉ E_H →
      (dualIncidence R).transpose.mulVec (extQ qX) e = 0 := fun qX _ hnot =>
    I.dualIncidence_transpose_mulVec_eq_zero_outside (fun _ hf => dite_eq_right hf) hnot
  let emb : ↥E_H → ↥G.edgeFinset := fun e => ⟨e.val, I.edges_union_interiorEdges_subset e.property⟩
  have hemb_inj : Function.Injective emb := fun _ _ h => Subtype.ext (by
    simpa [emb] using congrArg Subtype.val h)
  let Φ : (↥I.interiorFaces → ZMod 2) →ₗ[ZMod 2] I.interiorIncidence.mulVecLin.ker :=
    { toFun := fun qX =>
        ⟨fun e => (dualIncidence R).transpose.mulVec (extQ qX) (emb e), by
          rw [LinearMap.mem_ker]
          funext w
          let z := (dualIncidence R).transpose.mulVec (extQ qX)
          change ∑ e : ↥E_H, (if w.val ∈ e.val then (1 : ZMod 2) else 0) * z (emb e) = 0
          have hsum := Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))
            (f := fun e : ↥G.edgeFinset => (if w.val ∈ e.val then (1 : ZMod 2) else 0) * z e)
            fun e _ hnot => by
              have hnotE : e.val ∉ E_H :=
                fun he => hnot (Finset.mem_image.mpr ⟨⟨e.val, he⟩, Finset.mem_univ _, rfl⟩)
              simp only [z, hextQ_out qX e hnotE, mul_zero]
          have himg : ∑ e ∈ Finset.univ.image emb,
              (if w.val ∈ e.val then (1 : ZMod 2) else 0) * z e =
              ∑ e : ↥E_H, (if w.val ∈ e.val then (1 : ZMod 2) else 0) * z (emb e) :=
            Finset.sum_image (fun _ _ _ _ h => hemb_inj h)
          rw [← himg, hsum]
          have hmul : (primalIncidence G).mulVec z w.val = 0 := by
            simp only [z, Matrix.mulVec_mulVec, primalIncidence_mul_dualIncidence_transpose,
              Matrix.zero_mulVec, Pi.zero_apply]
          simpa only [Matrix.mulVec, dotProduct, primalIncidence_apply] using hmul⟩
      map_add' := fun q₁ q₂ => Subtype.ext (funext fun e => by
        have hadd : extQ (q₁ + q₂) = extQ q₁ + extQ q₂ :=
          funext fun f => by by_cases hf : f.val ∈ I.interiorFaces <;> simp [extQ, hf]
        simp only [hadd, Matrix.mulVec_add, Pi.add_apply, Submodule.coe_add])
      map_smul' := fun c q₁ => Subtype.ext (funext fun e => by
        have hsmul : extQ (c • q₁) = c • extQ q₁ :=
          funext fun f => by by_cases hf : f.val ∈ I.interiorFaces <;> simp [extQ, hf]
        simp only [hsmul, Matrix.mulVec_smul, Pi.smul_apply, SetLike.val_smul, RingHom.id_apply]) }
  have hΦ_inj : Function.Injective Φ := fun q₁ q₂ h => funext fun f => by
    have hker : extQ q₁ - extQ q₂ ∈ LinearMap.ker (dualIncidence R).transpose.mulVecLin := by
      rw [LinearMap.mem_ker, map_sub, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, sub_eq_zero]
      funext e
      by_cases he : e.val ∈ E_H
      · exact congrFun (congrArg Subtype.val h) ⟨e.val, he⟩
      · rw [hextQ_out q₁ e he, hextQ_out q₂ e he]
    have hf' := eq_of_mem_ker_dualIncidence_transpose R hker
      (hconn ⟨f.val, I.interiorFaces_subset f.property⟩ ⟨f₀, I.root_mem⟩)
    simpa only [Pi.sub_apply, extQ, dite_eq_left f.property,
      dite_eq_right I.root_notMem_interiorFaces, sub_self, sub_eq_zero] using hf'
  have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  rwa [Module.finrank_pi, Fintype.card_coe] at hle

/-- Interior-vertex Euler upper bound (valid for any connected rotation system):
`|V_strict_in| + |X| ≤ |E_int| + 1`. -/
lemma SimpleCycleInterior.euler_le (I : SimpleCycleInterior R C f₀) (hconn : G.Connected)
    (hC : C.IsCycle) :
    I.strictInteriorVertices.card + I.interiorFaces.card ≤ I.interiorEdges.card + 1 := by
  have hrank := I.rank_interiorIncidence_add_one hconn hC
  obtain ⟨d₀, -⟩ := nonempty_of_mem_dartFaceSet I.root_mem
  have hdual := dual_connected_of_connected R hconn
    (Finset.card_pos.mpr ⟨d₀.edge, SimpleGraph.mem_edgeFinset.mpr d₀.adj⟩)
  have hker := I.card_interiorFaces_le_finrank_ker hdual
  have hnull := Matrix.rank_add_finrank_ker_mulVecLin I.interiorIncidence
  rw [Fintype.card_coe, Finset.card_union_of_disjoint I.disjoint_edges_interiorEdges,
    List.toFinset_card_of_nodup hC.edges_nodup, SimpleGraph.Walk.length_edges] at hnull
  omega

/-- Complement `SimpleCycleInterior` swapping interior and exterior faces across `C` relative to an
interior dart `d₁` (assuming only that `G` has no isolated vertices, `isoCount G = 0`). -/
def SimpleCycleInterior.complement (I : SimpleCycleInterior R C f₀) (hiso : isoCount G = 0)
    {d₁ : G.Dart} (hd₁ : dartFace R d₁ ∈ I.interiorFaces) :
    SimpleCycleInterior R C (dartFace R d₁) where
  root_mem := dartFace_mem_dartFaceSet R d₁
  faceColor := fun f => I.faceColor f + 1
  interiorFaces := dartFaceSet R \ I.interiorFaces
  interiorEdges := PlanarAndRotationSystems.interiorEdges R (dartFaceSet R \ I.interiorFaces)
  interiorVertices := C.support.toFinset ∪ (Finset.univ \ I.interiorVertices)
  strictInteriorVertices := Finset.univ \ I.interiorVertices
  boundaryDarts := PlanarAndRotationSystems.boundaryDarts R (dartFaceSet R \ I.interiorFaces)
  faceColor_root := by
    rw [show (⟨dartFace R d₁, dartFace_mem_dartFaceSet R d₁⟩ : ↥(dartFaceSet R)) = dartFaceVal R d₁
        from Subtype.ext (dartFaceVal_val R d₁).symm,
      (I.dartFace_mem_interiorFaces_iff d₁).mp hd₁, CharTwo.add_self_eq_zero]
  faceColor_coboundary :=
    (dualIncidence_transpose_mulVec_add_const R I.faceColor 1).trans I.faceColor_coboundary
  interiorFaces_subset := Finset.sdiff_subset
  mem_interiorFaces_iff := fun f => by
    rw [Finset.mem_sdiff, I.mem_interiorFaces_iff f]
    simp only [f.property, true_and]
    by_cases hc : I.faceColor f = 1
    · simp [hc, CharTwo.add_self_eq_zero]
    · simp [zmod2_eq_zero_of_ne_one hc]
  interiorEdges_eq := rfl
  boundaryDarts_eq := rfl
  strictInteriorVertices_eq := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]
    exact ⟨fun hu => ⟨Or.inr hu, fun h => hu (I.cycle_subset_interiorVertices h)⟩,
      fun ⟨hu, hnot⟩ => hu.resolve_left hnot⟩
  cycle_subset_interiorVertices := Finset.subset_union_left
  mem_strictInteriorVertices_iff := fun u => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    refine ⟨fun hu => ⟨fun h => hu (I.cycle_subset_interiorVertices (List.mem_toFinset.mpr h)), ?_⟩,
      fun ⟨huC, d, hdf, hd_out⟩ hu_in => ?_⟩
    · have hadj : ∃ w : V, G.Adj u w := by
        by_contra h
        have hmem : u ∈ Finset.univ.filter fun v : V => ∀ w : V, ¬ G.Adj v w :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun w hw => h ⟨w, hw⟩⟩
        rw [isoCount, Finset.card_eq_zero] at hiso
        exact Finset.notMem_empty u (hiso ▸ hmem)
      obtain ⟨w, huw⟩ := hadj
      refine ⟨⟨(u, w), huw⟩, rfl, dartFace_mem_dartFaceSet R _, fun hin => hu ?_⟩
      have huC : u ∉ C.support := fun h =>
        hu (I.cycle_subset_interiorVertices (List.mem_toFinset.mpr h))
      exact (Finset.mem_sdiff.mp (I.strictInteriorVertices_eq ▸
        (I.mem_strictInteriorVertices_iff u).mpr ⟨huC, ⟨(u, w), huw⟩, rfl, hin⟩)).1
    · obtain ⟨-, d', hd'f, hd'_in⟩ := (I.mem_strictInteriorVertices_iff u).mp
        (I.strictInteriorVertices_eq ▸ Finset.mem_sdiff.mpr ⟨hu_in, mt List.mem_toFinset.mp huC⟩)
      have h1 := (I.faceColor_eq_of_notMem_support huC hdf hd'f).trans
        ((I.dartFace_mem_interiorFaces_iff d').mp hd'_in)
      exact hd_out.2 ((I.dartFace_mem_interiorFaces_iff d).mpr h1)

/-- Defining equation for `SimpleCycleInterior.complement`'s interior faces. -/
@[simp, scoped grind =]
lemma SimpleCycleInterior.complement_interiorFaces (I : SimpleCycleInterior R C f₀)
    (hiso : isoCount G = 0) {d₁ : G.Dart} (hd₁ : dartFace R d₁ ∈ I.interiorFaces) :
    (I.complement hiso hd₁).interiorFaces = dartFaceSet R \ I.interiorFaces := by rfl

/-- Defining equation for `SimpleCycleInterior.complement`'s strict interior vertices. -/
@[simp, scoped grind =]
lemma SimpleCycleInterior.complement_strictInteriorVertices (I : SimpleCycleInterior R C f₀)
    (hiso : isoCount G = 0) {d₁ : G.Dart} (hd₁ : dartFace R d₁ ∈ I.interiorFaces) :
    (I.complement hiso hd₁).strictInteriorVertices = Finset.univ \ I.interiorVertices := by rfl

/-- Exact interior-vertex Euler identity for any simple cycle `C` in a connected genus-`0`
rotation system: `|V_strict_in| + |X| = |E_int| + 1`. -/
theorem SimpleCycleInterior.euler_identity (I : SimpleCycleInterior R C f₀)
    (hconn : G.Connected) (hplan : orientableGenus R = 0) (hC : C.IsCycle) :
    I.strictInteriorVertices.card + I.interiorFaces.card = I.interiorEdges.card + 1 := by
  have hlen : 0 < C.darts.length := by
    rw [SimpleGraph.Walk.length_darts]
    have := hC.three_le_length
    omega
  have he0 : C.darts[0].edge ∈ C.edges :=
    C.edges_eq_map_darts.symm ▸ List.mem_map.mpr ⟨_, List.getElem_mem hlen, rfl⟩
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : G.Dart, dartFace R d₁ ∈ I.interiorFaces :=
    (I.dart_or_symm_mem_boundaryDarts he0).elim
      (fun h => ⟨_, ((I.mem_boundaryDarts_iff_edge_mem _).mp h).2⟩)
      (fun h => ⟨_, ((I.mem_boundaryDarts_iff_edge_mem _).mp h).2⟩)
  have hedge : 0 < G.edgeFinset.card :=
    Finset.card_pos.mpr ⟨C.darts[0].edge, SimpleGraph.mem_edgeFinset.mpr C.darts[0].adj⟩
  let Iext := I.complement (isoCount_eq_zero_of_connected G hconn hedge) hd₁
  have hV : I.strictInteriorVertices.card + Iext.strictInteriorVertices.card + C.length =
      Fintype.card V := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I.interiorVertices)
    have h2 := Finset.card_sdiff_add_card_eq_card I.cycle_subset_interiorVertices
    rw [← I.strictInteriorVertices_eq, cycle_support_toFinset_card hC] at h2
    rw [Finset.card_univ, ← h2,
      ← SimpleCycleInterior.complement_strictInteriorVertices I _ hd₁] at h1
    rw [← h1, add_assoc, Nat.add_left_comm]
  have hF : I.interiorFaces.card + Iext.interiorFaces.card = (dartFaceSet R).card := by
    rw [SimpleCycleInterior.complement_interiorFaces, add_comm]
    exact Finset.card_sdiff_add_card_eq_card I.interiorFaces_subset
  have hE : C.length + I.interiorEdges.card + Iext.interiorEdges.card = G.edgeFinset.card := by
    have hunion : (C.edges.toFinset ∪ I.interiorEdges) ∪ Iext.interiorEdges = G.edgeFinset :=
      Finset.Subset.antisymm (Finset.union_subset I.edges_union_interiorEdges_subset
        (fun e ho => ((mem_interiorEdges_iff R _ e).mp (Iext.interiorEdges_eq ▸ ho)).1))
        fun e heG => by
          by_cases heC : e ∈ C.edges
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr heC))
          · let d := edgeDart ⟨e, heG⟩
            have hde : d.edge = e := edgeDart_edge _
            have hnotC : d.edge ∉ C.edges := hde.symm ▸ heC
            by_cases h1 : dartFace R d ∈ I.interiorFaces
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (I.interiorEdges_eq ▸ hde ▸
                (dart_edge_mem_interiorEdges_iff R _ d).mpr
                  ⟨h1, I.symm_mem_interiorFaces_of_notMem_edges hnotC h1⟩))
            · refine Finset.mem_union_right _ (Iext.interiorEdges_eq ▸ hde ▸
                (dart_edge_mem_interiorEdges_iff R _ d).mpr
                  ⟨Finset.mem_sdiff.mpr ⟨dartFace_mem_dartFaceSet R d, h1⟩,
                    Finset.mem_sdiff.mpr ⟨dartFace_mem_dartFaceSet R d.symm, fun h2 => h1 ?_⟩⟩)
              simpa only [SimpleGraph.Dart.symm_symm] using
                I.symm_mem_interiorFaces_of_notMem_edges (by simpa using hnotC) h2
    have hdisj : Disjoint (C.edges.toFinset ∪ I.interiorEdges) Iext.interiorEdges :=
      Finset.disjoint_union_left.mpr ⟨Iext.disjoint_edges_interiorEdges,
        Finset.disjoint_left.mpr fun e h1 h2 => by
          let d := edgeDart ⟨e, ((mem_interiorEdges_iff R _ e).mp (I.interiorEdges_eq ▸ h1)).1⟩
          have hde : d.edge = e := edgeDart_edge _
          exact (Finset.mem_sdiff.mp ((dart_edge_mem_interiorEdges_iff R _ d).mp
              (hde.symm ▸ Iext.interiorEdges_eq ▸ h2)).1).2
            ((dart_edge_mem_interiorEdges_iff R _ d).mp (hde.symm ▸ I.interiorEdges_eq ▸ h1)).1⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_union_of_disjoint I.disjoint_edges_interiorEdges,
      List.toFinset_card_of_nodup hC.edges_nodup, SimpleGraph.Walk.length_edges]
  have h1 := I.euler_le hconn hC
  have h2 := Iext.euler_le hconn hC
  have heul : Fintype.card V + (dartFaceSet R).card = G.edgeFinset.card + 2 :=
    card_vertices_add_dartFaceSet_eq R hconn hplan hedge
  omega

end SimpleCycleInteriorLemmas

end CycleInterior

/-! ### Bottom-up dual-tree clockwise-odd orientations (dual form of Little 1973, Lemma 1) -/

section LittleOddOrientation

variable {V : Type u} {G : SimpleGraph V}

private lemma graphOrientation_arc_symm (D : GraphOrientation G) (d : G.Dart) :
    D.arc d.snd d.fst = !D.arc d.fst d.snd := by
  cases h : D.arc d.fst d.snd
  · exact ((D.adj_iff_arc d.fst d.snd).mp d.adj).resolve_left (by simp [h])
  · exact D.arc_antisymm d.fst d.snd h

/-- Reverses the orientation of a single undirected edge `e` in `D : GraphOrientation G`. -/
def flipEdge [DecidableEq V] (D : GraphOrientation G) (e : Sym2 V) : GraphOrientation G where
  arc u v := if s(u, v) = e then D.arc v u else D.arc u v
  arc_irrefl v := by simp [D.arc_irrefl]
  arc_antisymm u v huv := by
    by_cases he : s(u, v) = e
    · have he' : s(v, u) = e := Sym2.eq_swap.trans he
      simp only [he, he', ↓reduceIte] at huv ⊢
      exact D.arc_antisymm v u huv
    · have he' : s(v, u) ≠ e := fun h => he (Sym2.eq_swap.trans h)
      simp only [he, he', ↓reduceIte] at huv ⊢
      exact D.arc_antisymm u v huv
  adj_iff_arc u v := by
    by_cases he : s(u, v) = e
    · have he' : s(v, u) = e := Sym2.eq_swap.trans he
      simp only [he, he', ↓reduceIte, or_comm]
      exact D.adj_iff_arc u v
    · have he' : s(v, u) ≠ e := fun h => he (Sym2.eq_swap.trans h)
      simp only [he, he', ↓reduceIte]
      exact D.adj_iff_arc u v

/-- Defining equation for `flipEdge`. -/
@[simp, scoped grind =]
lemma flipEdge_arc [DecidableEq V] (D : GraphOrientation G) (e : Sym2 V) (u v : V) :
    (flipEdge D e).arc u v = if s(u, v) = e then D.arc v u else D.arc u v := by
  rfl

/-- Number of forward darts of `D` in a dart finset `f` (in particular, a face orbit). -/
def faceForwardCount (D : GraphOrientation G) (f : Finset G.Dart) : ℕ :=
  (f.filter fun d => D.arc d.fst d.snd = true).card

/-- Defining equation for `faceForwardCount`. -/
@[scoped grind =]
lemma faceForwardCount_def (D : GraphOrientation G) (f : Finset G.Dart) :
    faceForwardCount D f = (f.filter fun d => D.arc d.fst d.snd = true).card := by rfl

/-- Flipping an edge absent from `f` leaves `faceForwardCount` unchanged. -/
lemma faceForwardCount_flipEdge_of_notMem [DecidableEq V] (D : GraphOrientation G)
    {f : Finset G.Dart} {e : Sym2 V} (hnot : ∀ d ∈ f, d.edge ≠ e) :
    faceForwardCount (flipEdge D e) f = faceForwardCount D f := by
  simp only [faceForwardCount_def]
  congr 1
  exact Finset.filter_congr fun d hd => by
    rw [flipEdge_arc, show s(d.fst, d.snd) = d.edge from rfl, ite_eq_right (hnot d hd)]

/-- Flipping an edge appearing on a unique dart `d₀ ∈ f` toggles the parity of `faceForwardCount`.
-/
lemma faceForwardCount_flipEdge_odd_iff [DecidableEq V] (D : GraphOrientation G)
    {f : Finset G.Dart} {d₀ : G.Dart} (hd₀ : d₀ ∈ f) (huniq : ∀ d ∈ f, d.edge = d₀.edge → d = d₀) :
    Odd (faceForwardCount (flipEdge D d₀.edge) f) ↔ ¬ Odd (faceForwardCount D f) := by
  have hsplit : ∀ o : GraphOrientation G,
      faceForwardCount o f =
        faceForwardCount o (f.erase d₀) + if o.arc d₀.fst d₀.snd = true then 1 else 0 := fun o => by
    simp only [faceForwardCount_def]
    rw [← Finset.insert_erase hd₀, Finset.filter_insert]
    split_ifs <;> simp [Finset.mem_filter]
  have hrest : faceForwardCount (flipEdge D d₀.edge) (f.erase d₀) =
      faceForwardCount D (f.erase d₀) :=
    faceForwardCount_flipEdge_of_notMem D fun d hd he =>
      (Finset.mem_erase.mp hd).1 (huniq d (Finset.mem_of_mem_erase hd) he)
  rw [hsplit (flipEdge D d₀.edge), hsplit D, hrest, flipEdge_arc,
    show s(d₀.fst, d₀.snd) = d₀.edge from rfl, ite_eq_left rfl, graphOrientation_arc_symm D d₀]
  cases D.arc d₀.fst d₀.snd <;> simp [Nat.odd_iff] <;> omega

/-- Canonical computable orientation of `G` induced by a linear order on `V`
(`G.Adj u v ∧ u < v`). -/
def canonicalOrientation [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    GraphOrientation G where
  arc u v := decide (G.Adj u v ∧ u < v)
  arc_irrefl v := by simp
  arc_antisymm u v huv := by
    have h := of_decide_eq_true huv
    simp [not_lt_of_gt h.2]
  adj_iff_arc u v := by
    simp only [decide_eq_true_eq]
    refine ⟨fun huv => ?_, fun h => h.elim And.left fun h => h.1.symm⟩
    rcases lt_or_gt_of_ne (G.ne_of_adj huv) with hlt | hgt
    · exact Or.inl ⟨huv, hlt⟩
    · exact Or.inr ⟨huv.symm, hgt⟩

/-- Defining equation for `canonicalOrientation`. -/
@[simp, scoped grind =]
lemma canonicalOrientation_arc [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (canonicalOrientation G).arc u v = decide (G.Adj u v ∧ u < v) := by rfl

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Number of forward boundary darts of `X` under `D`. -/
def boundaryForwardCount (R : GraphRotationSystem G) (D : GraphOrientation G)
    (X : Finset (Finset G.Dart)) : ℕ :=
  faceForwardCount D (boundaryDarts R X)

/-- Defining equation for `boundaryForwardCount`. -/
@[scoped grind =]
lemma boundaryForwardCount_def (R : GraphRotationSystem G) (D : GraphOrientation G)
    (X : Finset (Finset G.Dart)) :
    boundaryForwardCount R D X = faceForwardCount D (boundaryDarts R X) := by rfl

/-- Exact face-sum identity for any face subset `X ⊆ dartFaceSet R` and any orientation
`D : GraphOrientation G`:
`∑ f ∈ X, faceForwardCount D f = (interiorEdges R X).card + boundaryForwardCount R D X`.
Supplies the counting identity used to derive a face-subset parity statement in the style of
Little (1973), Section 2, Theorem 1 (pp. 759-760, background context; the subset-parity theorem
itself is not registered here). -/
theorem sum_faceForwardCount_eq (R : GraphRotationSystem G) (D : GraphOrientation G)
    {X : Finset (Finset G.Dart)} (hX : X ⊆ dartFaceSet R) :
    ∑ f ∈ X, faceForwardCount D f =
      (interiorEdges R X).card + boundaryForwardCount R D X := by
  let I_X : Finset G.Dart :=
    Finset.univ.filter fun d : G.Dart => dartFace R d ∈ X ∧ dartFace R d.symm ∈ X
  have hsum_bi : ∑ f ∈ X, faceForwardCount D f =
      (X.biUnion fun f => f.filter fun d => D.arc d.fst d.snd = true).card := by
    simp only [faceForwardCount_def]
    exact (Finset.card_biUnion fun f₁ hf₁ f₂ hf₂ hne =>
      Finset.disjoint_filter_filter (dartFace_disjoint_of_ne (hX hf₁) (hX hf₂) hne)).symm
  have hbi_eq : (X.biUnion fun f => f.filter fun d => D.arc d.fst d.snd = true) =
      (I_X.filter fun d => D.arc d.fst d.snd = true) ∪
        ((boundaryDarts R X).filter fun d => D.arc d.fst d.snd = true) := by
    ext d
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      I_X, mem_boundaryDarts_iff]
    refine ⟨?_, by rintro (⟨⟨hfd, -⟩, hfwd⟩ | ⟨⟨hfd, -⟩, hfwd⟩) <;>
      exact ⟨dartFace R d, hfd, mem_dartFace_self R d, hfwd⟩⟩
    rintro ⟨f, hfX, hdf, hfwd⟩
    have hfd : dartFace R d ∈ X := (dartFace_eq_of_mem_face (hX hfX) hdf).symm ▸ hfX
    by_cases hs : dartFace R d.symm ∈ X
    · exact Or.inl ⟨⟨hfd, hs⟩, hfwd⟩
    · exact Or.inr ⟨⟨hfd, hs⟩, hfwd⟩
  have hdisj_IB : Disjoint (I_X.filter fun d => D.arc d.fst d.snd = true)
      ((boundaryDarts R X).filter fun d => D.arc d.fst d.snd = true) :=
    Finset.disjoint_left.mpr fun d h1 h2 =>
      ((mem_boundaryDarts_iff R X d).mp (Finset.mem_filter.mp h2).1).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2
  have hcard_I :
      (I_X.filter fun d => D.arc d.fst d.snd = true).card = (interiorEdges R X).card := by
    refine Finset.card_bij (fun d _ => d.edge)
      (fun d hd => (dart_edge_mem_interiorEdges_iff R X d).mpr
        (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2)
      (fun d₁ hd₁ d₂ hd₂ heq => ((SimpleGraph.dart_edge_eq_iff d₁ d₂).mp heq).elim id fun h => by
        subst h
        have h1 : D.arc d₂.snd d₂.fst = true := (Finset.mem_filter.mp hd₁).2
        rw [D.arc_antisymm _ _ (Finset.mem_filter.mp hd₂).2] at h1
        exact Bool.noConfusion h1)
      (fun e he => ?_)
    let d := edgeDart ⟨e, ((mem_interiorEdges_iff R X e).mp he).1⟩
    have hde : d.edge = e := edgeDart_edge _
    have hboth := (dart_edge_mem_interiorEdges_iff R X d).mp (hde ▸ he)
    cases hfwd : D.arc d.fst d.snd
    · exact ⟨d.symm, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hboth.2, by simpa using hboth.1⟩, by
        simp [SimpleGraph.Dart.symm, graphOrientation_arc_symm D d, hfwd]⟩, by simpa using hde⟩
    · exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth⟩, hfwd⟩, hde⟩
  rw [hsum_bi, hbi_eq, Finset.card_union_of_disjoint hdisj_IB, hcard_I, boundaryForwardCount_def,
    faceForwardCount_def]

private def orientDualStep {R : GraphRotationSystem G} {f₀ : Finset G.Dart}
    (T : DualBFSTree R f₀) (D : GraphOrientation G) (f : Finset G.Dart) : GraphOrientation G :=
  match T.parentDart f with
  | none => D
  | some d => if faceForwardCount D f % 2 = 0 then flipEdge D d.edge else D

/-- Bottom-up clockwise-odd graph orientation from a rooted dual spanning tree `T`
(`DualBFSTree` accepts any rooted-tree depth; `DualBFSTree.build` supplies exact BFS `dualDepth`).
Planar-dual face-orbit counterpart of Little (1973), Section 2, Lemma 1 (printed p. 759), which
states the primal vertex-outvalency form (odd outvalency at each non-root vertex). -/
def orientFromDualTree {R : GraphRotationSystem G} {f₀ : Finset G.Dart}
    (T : DualBFSTree R f₀) (base : GraphOrientation G) : GraphOrientation G :=
  T.order.foldl (orientDualStep T) base

/-- Defining equation for `orientFromDualTree`. -/
lemma orientFromDualTree_def {R : GraphRotationSystem G} {f₀ : Finset G.Dart}
    (T : DualBFSTree R f₀) (base : GraphOrientation G) :
    orientFromDualTree T base = T.order.foldl (fun o f =>
      match T.parentDart f with
      | none => o
      | some d => if faceForwardCount o f % 2 = 0 then flipEdge o d.edge else o) base := by rfl

/-- Planar-dual face-orbit counterpart of Little (1973), Section 2, Lemma 1 (printed p. 759):
`orientFromDualTree T base` makes every non-root face `f ∈ (dartFaceSet R).erase f₀` have odd
`faceForwardCount`. Whereas Little's Lemma 1 states the primal vertex-outvalency form (odd
outvalency at each non-root vertex of a connected graph), this theorem proves its planar-dual
face-orbit counterpart directly along `T` without a planarity assumption. (Little's Theorem 1 on
pp. 759-760, giving the outgoing boundary parity identity for every non-root subset, is background
context only and is not registered here.) -/
theorem odd_faceForwardCount_orientFromDualTree {R : GraphRotationSystem G} {f₀ : Finset G.Dart}
    (T : DualBFSTree R f₀) (base : GraphOrientation G) :
    ∀ f ∈ (dartFaceSet R).erase f₀, Odd (faceForwardCount (orientFromDualTree T base) f) := by
  have hstep : ∀ (o : GraphOrientation G) {f h : Finset G.Dart},
      f ∈ dartFaceSet R → h ∈ dartFaceSet R → h ≠ f → T.depth h ≤ T.depth f →
      faceForwardCount (orientDualStep T o h) f = faceForwardCount o f := by
    intro o f h hf hh hne hd
    by_cases hh0 : h = f₀
    · simp [orientDualStep, hh0, T.parentDart_root]
    · obtain ⟨d, hpd, hdh, hdp, hpmem, hpdep⟩ := T.parent_spec h (Finset.mem_erase.mpr ⟨hh0, hh⟩)
      simp only [orientDualStep, hpd]
      split_ifs
      · refine faceForwardCount_flipEdge_of_notMem o fun x hxf hxe => ?_
        rcases (SimpleGraph.dart_edge_eq_iff x d).mp hxe with rfl | rfl
        · exact Finset.disjoint_left.mp (dartFace_disjoint_of_ne hf hh hne.symm) hxf hdh
        · exact Finset.disjoint_left.mp
            (dartFace_disjoint_of_ne hf hpmem fun heq => by rw [← heq] at hpdep; omega) hxf hdp
      · rfl
  have hfold : ∀ (l : List (Finset G.Dart)),
      (∀ f ∈ l, f ∈ dartFaceSet R) → l.Nodup → (l.Pairwise fun f₁ f₂ => T.depth f₂ ≤ T.depth f₁) →
      ∀ (o : GraphOrientation G) (f : Finset G.Dart), f ∈ l → f ≠ f₀ →
        Odd (faceForwardCount (l.foldl (orientDualStep T) o) f) := fun l => by
    induction l with
    | nil => exact fun _ _ _ _ _ hf => absurd hf List.not_mem_nil
    | cons g tl ih =>
      intro hsub hnd hpw o f hf hf0
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hf with rfl | htl
      · have hf_mem : f ∈ dartFaceSet R := hsub f List.mem_cons_self
        obtain ⟨d, hpd, hdf, hdp, hpmem, hpdep⟩ :=
          T.parent_spec f (Finset.mem_erase.mpr ⟨hf0, hf_mem⟩)
        have huniq : ∀ x ∈ f, x.edge = d.edge → x = d := fun x hxf hxe =>
          ((SimpleGraph.dart_edge_eq_iff x d).mp hxe).elim id fun h =>
            absurd (h ▸ hxf) (Finset.disjoint_left.mp
              (dartFace_disjoint_of_ne hpmem hf_mem fun heq => by rw [heq] at hpdep; omega) hdp)
        have hodd : Odd (faceForwardCount (orientDualStep T o f) f) := by
          simp only [orientDualStep, hpd]
          split_ifs with hev
          · exact (faceForwardCount_flipEdge_odd_iff o hdf huniq).mpr (by rw [Nat.odd_iff]; omega)
          · rw [Nat.odd_iff]
            omega
        have hpres : faceForwardCount (tl.foldl (orientDualStep T) (orientDualStep T o f)) f =
            faceForwardCount (orientDualStep T o f) f :=
          List.foldlRecOn (motive := fun o' => faceForwardCount o' f =
            faceForwardCount (orientDualStep T o f) f) tl (orientDualStep T) rfl fun o' ih' h hh =>
            (hstep o' hf_mem (hsub h (List.mem_cons_of_mem _ hh))
              (fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hh))
              ((List.pairwise_cons.mp hpw).1 h hh)).trans ih'
        exact hpres.symm ▸ hodd
      · exact ih (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) (List.nodup_cons.mp hnd).2
          (List.pairwise_cons.mp hpw).2 (orientDualStep T o g) f htl hf0
  intro f hf
  rcases Finset.mem_erase.mp hf with ⟨hf0, hfm⟩
  exact hfold T.order (fun y hy => T.order_toFinset ▸ List.mem_toFinset.mpr hy)
    T.order_nodup T.order_pairwise base f (List.mem_toFinset.mp (T.order_toFinset.symm ▸ hfm)) hf0

/-- Computable bottom-up dual-BFS-tree clockwise-odd graph orientation instantiating
`orientFromDualTree` with `DualBFSTree.build` and `canonicalOrientation G`. -/
def dualTreeOddFaceOrientation [LinearOrder V] (R : GraphRotationSystem G)
    (hconn : (dualGraph R).Connected) (f₀ : Finset G.Dart) (hf₀ : f₀ ∈ dartFaceSet R) :
    GraphOrientation G :=
  orientFromDualTree (DualBFSTree.build R hconn f₀ hf₀) (canonicalOrientation G)

/-- Defining equation for `dualTreeOddFaceOrientation`. -/
@[scoped grind =]
lemma dualTreeOddFaceOrientation_def [LinearOrder V] (R : GraphRotationSystem G)
    (hconn : (dualGraph R).Connected) (f₀ : Finset G.Dart) (hf₀ : f₀ ∈ dartFaceSet R) :
    dualTreeOddFaceOrientation R hconn f₀ hf₀ =
      orientFromDualTree (DualBFSTree.build R hconn f₀ hf₀) (canonicalOrientation G) := by rfl

/-- Every non-root face of `R` has odd `faceForwardCount` under
`dualTreeOddFaceOrientation R hconn f₀ hf₀` (computable specialization of
`odd_faceForwardCount_orientFromDualTree` via `DualBFSTree.build`). -/
theorem odd_faceForwardCount_dualTreeOddFaceOrientation [LinearOrder V] (R : GraphRotationSystem G)
    (hconn : (dualGraph R).Connected) (f₀ : Finset G.Dart) (hf₀ : f₀ ∈ dartFaceSet R) :
    ∀ f ∈ (dartFaceSet R).erase f₀,
      Odd (faceForwardCount (dualTreeOddFaceOrientation R hconn f₀ hf₀) f) :=
  odd_faceForwardCount_orientFromDualTree (DualBFSTree.build R hconn f₀ hf₀)
    (canonicalOrientation G)

/-- Order-free existence of a `GraphOrientation G` making every non-root face of a dual-connected
rotation system `R` have odd `faceForwardCount` (planar-dual face-orbit counterpart of
Little (1973), Section 2, Lemma 1, printed p. 759). -/
theorem exists_oddFaceOrientation (R : GraphRotationSystem G) (hconn : (dualGraph R).Connected)
    {f₀ : Finset G.Dart} (hf₀ : f₀ ∈ dartFaceSet R) :
    ∃ D : GraphOrientation G, ∀ f ∈ (dartFaceSet R).erase f₀,
      Odd (faceForwardCount D f) := by
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  let _ : LinearOrder V := LinearOrder.lift' e e.injective
  exact ⟨dualTreeOddFaceOrientation R hconn f₀ hf₀,
    odd_faceForwardCount_dualTreeOddFaceOrientation R hconn f₀ hf₀⟩

end LittleOddOrientation

/-! ### Boundary witnesses (`K_4` triangulation and `C_4`) -/

section BoundaryWitnesses

private lemma genus_zero_of_counts {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (R : GraphRotationSystem G) (hconn : G.Connected) {F : ℕ}
    (hiso : isoCount G = 0) (horb : permOrbitCount (faceNext R) = F)
    (hE : Fintype.card V + F = G.edgeFinset.card + 2) :
    orientableGenus R = 0 ∧ (dartFaceSet R).card = F := by
  have he := (euler_poincare_and_deleteEdge_laws R).2.2.1
  have hC1 : graphCompCount G = 1 := (rotationSystem_basic_and_bridge_laws G).2.1.mpr hconn
  have hF : faceCount R = F := by rw [faceCount, horb, hiso, add_zero]
  have hcard : (dartFaceSet R).card = F :=
    (((rotationSystem_basic_and_bridge_laws G).2.2.2 R).2 hiso).symm.trans hF
  exact ⟨by omega, hcard⟩

/-- Boundary witness on the planar `K_4` triangulation: outer triangle `0-1-2-0` encloses the
single strict interior vertex `3`, `3` interior faces, and `3` interior edges (`1 + 3 = 3 + 1`),
and admits a clockwise-odd dual-BFS-tree orientation. -/
private example :
    ∃ (R : GraphRotationSystem (⊤ : SimpleGraph (Fin 4)))
      (hdual : (dualGraph R).Connected) (hplan : orientableGenus R = 0)
      (C : (⊤ : SimpleGraph (Fin 4)).Walk (0 : Fin 4) 0) (hC : C.IsCycle)
      (f₀ : Finset (⊤ : SimpleGraph (Fin 4)).Dart) (hf₀ : f₀ ∈ dartFaceSet R),
      let I := simpleCycleInterior R hdual hplan hC.edges_nodup hf₀
      I.strictInteriorVertices = {3} ∧ I.interiorFaces.card = 3 ∧ I.interiorEdges.card = 3 ∧
        ∀ f ∈ (dartFaceSet R).erase f₀,
          Odd (faceForwardCount (dualTreeOddFaceOrientation R hdual f₀ hf₀) f) := by
  let nxt : Fin 4 → Fin 4 → Fin 4
    | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 1 | 1, 0 => 3 | 1, 3 => 2 | 1, 2 => 0
    | 2, 0 => 1 | 2, 1 => 3 | 2, 3 => 0 | 3, 0 => 2 | 3, 2 => 1 | 3, 1 => 0 | _, v => v
  let R : GraphRotationSystem (⊤ : SimpleGraph (Fin 4)) := rotOfNext nxt
    (fun u v => nxt u (nxt u v)) (by decide) (by decide) (by decide) (by decide)
    (fun u v w huv huw => ((by decide : ∀ u v w : Fin 4, u ≠ v → u ≠ w →
        ∃ k < 3, (nxt u)^[k] v = w) u v w huv huw).imp fun _ h => h.2)
  have hconn : (⊤ : SimpleGraph (Fin 4)).Connected :=
    ⟨fun u v => if h : u = v then h ▸ .rfl else SimpleGraph.Adj.reachable h⟩
  have hdual : (dualGraph R).Connected := dual_connected_of_connected R hconn (by decide)
  have hspec := faceSet_of_cycle_cover R (fun p => (p.2, nxt p.2 p.1))
    (fun _ => rfl) [[0, 2, 1], [0, 1, 3], [1, 2, 3], [2, 0, 3]] (by decide) (by decide)
    (fun ⟨⟨u, v⟩, h⟩ => by
      change ∃ c ∈ [[0, 2, 1], [0, 1, 3], [1, 2, 3], [2, 0, 3]], (u, v) ∈ cyclePairs c
      fin_cases u <;> fin_cases v <;> first | exact absurd h (by decide) | decide) (by decide)
  obtain ⟨hplan, h4⟩ := genus_zero_of_counts R hconn (by decide)
    (by simpa using hspec.orbit_count : permOrbitCount (faceNext R) = 4) (by decide)
  let C : (⊤ : SimpleGraph (Fin 4)).Walk (0 : Fin 4) 0 :=
    .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (by decide) .nil))
  have hC : C.IsCycle := (SimpleGraph.Walk.isCycle_def C).mpr ⟨⟨by decide⟩, by decide, by decide⟩
  let d01 : (⊤ : SimpleGraph (Fin 4)).Dart := ⟨(0, 1), by decide⟩
  let d12 : (⊤ : SimpleGraph (Fin 4)).Dart := ⟨(1, 2), by decide⟩
  let f₀ := dartFace R ⟨(0, 2), by decide⟩
  have hf₀ : f₀ ∈ dartFaceSet R := dartFace_mem_dartFaceSet R _
  let I := simpleCycleInterior R hdual hplan hC.edges_nodup hf₀
  have hstep : ∀ d₁ d₂ : (⊤ : SimpleGraph (Fin 4)).Dart,
      (faceNext R d₁).toProd = d₂.toProd → dartFace R d₂ = dartFace R d₁ :=
    fun d₁ d₂ h => SimpleGraph.Dart.ext _ _ h ▸ dartFace_faceNext R d₁
  have hf1 : dartFace R d01 ∈ I.interiorFaces := by
    have h1 := congrFun I.faceColor_coboundary ⟨d01.edge, SimpleGraph.mem_edgeFinset.mpr d01.adj⟩
    have h10 : dartFace R d01.symm = f₀ :=
      (hstep d12.symm d01.symm rfl).trans (hstep ⟨(0, 2), by decide⟩ d12.symm rfl)
    rw [dualIncidence_transpose_mulVec_dart, cycleEdgeVec_apply, ite_eq_left (by decide),
      show dartFaceVal R d01.symm = ⟨f₀, hf₀⟩ from
        Subtype.ext ((dartFaceVal_val R d01.symm).trans h10),
      I.faceColor_root, add_zero] at h1
    exact (I.dartFace_mem_interiorFaces_iff d01).mpr h1
  have hV3 : I.strictInteriorVertices = {3} := Finset.ext fun u => by
    rw [I.mem_strictInteriorVertices_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hu, _⟩ => by
      fin_cases u <;> first | rfl | exact absurd (by decide : _ ∈ C.support) hu, ?_⟩
    rintro rfl
    exact ⟨by decide, ⟨(3, 0), by decide⟩, rfl,
      ((hstep ⟨(1, 3), by decide⟩ ⟨(3, 0), by decide⟩ rfl).trans
        (hstep d01 ⟨(1, 3), by decide⟩ rfl)).symm ▸ hf1⟩
  have hE_ge : 3 ≤ I.interiorEdges.card := by
    have h3in : (3 : Fin 4) ∈ I.strictInteriorVertices := hV3 ▸ Finset.mem_singleton_self 3
    exact le_trans (by decide) (Finset.card_le_card
      (s := {s((3 : Fin 4), 0), s(3, 1), s(3, 2)}) (t := I.interiorEdges) fun e he => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> exact (I.jordan_separation h3in (by decide)).2)
  have hX_le : I.interiorFaces.card ≤ 3 := by
    simpa [Finset.card_erase_of_mem hf₀, h4] using Finset.card_le_card
      (Finset.subset_erase.mpr ⟨I.interiorFaces_subset, I.root_notMem_interiorFaces⟩)
  have heu := I.euler_identity hconn hplan hC
  rw [hV3, Finset.card_singleton] at heu
  exact ⟨R, hdual, hplan, C, hC, f₀, hf₀, hV3, show I.interiorFaces.card = 3 by omega,
    show I.interiorEdges.card = 3 by omega,
    odd_faceForwardCount_dualTreeOddFaceOrientation R hdual f₀ hf₀⟩

/-- Boundary witness on `C_4`: the 4-cycle encloses `0` strict interior vertices, `1` interior
face, and `0` interior edges (`0 + 1 = 0 + 1`), and admits a clockwise-odd dual-BFS orientation. -/
private example :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (R : GraphRotationSystem G)
      (hdual : (dualGraph R).Connected) (hplan : orientableGenus R = 0) (C : G.Walk (0 : Fin 4) 0)
      (hC : C.IsCycle) (f₀ : Finset G.Dart) (hf₀ : f₀ ∈ dartFaceSet R),
      let I := simpleCycleInterior R hdual hplan hC.edges_nodup hf₀
      I.strictInteriorVertices = ∅ ∧ I.interiorFaces.card = 1 ∧ I.interiorEdges = ∅ ∧
        ∀ f ∈ (dartFaceSet R).erase f₀,
          Odd (faceForwardCount (dualTreeOddFaceOrientation R hdual f₀ hf₀) f) := by
  let G : SimpleGraph (Fin 4) :=
    { Adj u v := v = u + 1 ∨ v = u + 3
      symm := ⟨fun u v h => by fin_cases u <;> fin_cases v <;> simp_all⟩
      loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩ }
  let _ : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (v = u + 1 ∨ v = u + 3))
  let R : GraphRotationSystem G := rotOfNext (fun _ v => v + 2) (fun _ v => v + 2)
    (fun u v h => by fin_cases u <;> fin_cases v <;> simp_all [G])
    (fun u v h => by fin_cases u <;> fin_cases v <;> simp_all [G])
    (fun _ v _ => by fin_cases v <;> decide) (fun _ v _ => by fin_cases v <;> decide)
    (fun u v w huv huw => let ⟨k, _, hk⟩ := (by decide : ∀ u v w : Fin 4, (v = u + 1 ∨ v = u + 3) →
        (w = u + 1 ∨ w = u + 3) → ∃ k < 2, (fun x : Fin 4 => x + 2)^[k] v = w) u v w huv huw;
      ⟨k, hk⟩)
  have hconn : G.Connected := ⟨fun u v => by
    have h0 : ∀ x : Fin 4, G.Reachable 0 x := fun x => by
      fin_cases x
      · exact .rfl
      · exact SimpleGraph.Adj.reachable (by decide : G.Adj 0 1)
      · exact (SimpleGraph.Adj.reachable (by decide : G.Adj 0 1)).trans
          (SimpleGraph.Adj.reachable (by decide : G.Adj 1 2))
      · exact SimpleGraph.Adj.reachable (by decide : G.Adj 0 3)
    exact (h0 u).symm.trans (h0 v)⟩
  have hdual : (dualGraph R).Connected := dual_connected_of_connected R hconn (by decide)
  have hspec := faceSet_of_cycle_cover R (fun p => (p.2, p.1 + 2)) (fun _ => rfl)
    [[0, 1, 2, 3], [0, 3, 2, 1]] (by decide) (by decide)
    (fun ⟨⟨u, v⟩, h⟩ => by
      change ∃ c ∈ [[0, 1, 2, 3], [0, 3, 2, 1]], (u, v) ∈ cyclePairs c
      fin_cases u <;> fin_cases v <;> first | exact absurd h (by decide) | decide) (by decide)
  obtain ⟨hplan, -⟩ := genus_zero_of_counts R hconn (by decide) hspec.orbit_count (by decide)
  let C : G.Walk (0 : Fin 4) 0 :=
    .cons (v := 1) (by decide) (.cons (v := 2) (by decide)
      (.cons (v := 3) (by decide) (.cons (by decide) .nil)))
  have hC : C.IsCycle := (SimpleGraph.Walk.isCycle_def C).mpr ⟨⟨by decide⟩, by decide, by decide⟩
  let f₀ := dartFace R ⟨(0, 3), by decide⟩
  have hf₀ : f₀ ∈ dartFaceSet R := dartFace_mem_dartFaceSet R _
  let I := simpleCycleInterior R hdual hplan hC.edges_nodup hf₀
  have hV0 : I.strictInteriorVertices = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu =>
    ((I.mem_strictInteriorVertices_iff u).mp hu).1 (by fin_cases u <;> decide)
  have hE0 : I.interiorEdges = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
    have heC : e ∈ C.edges.toFinset := by
      have heG := G.mem_edgeFinset.mp ((mem_interiorEdges_iff R _ e).mp (I.interiorEdges_eq ▸ he)).1
      refine Sym2.ind (fun u v huv => ?_) e heG
      change s(u, v) ∈ C.edges.toFinset
      fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
    exact Finset.disjoint_left.mp I.disjoint_edges_interiorEdges heC he
  have hX1 : I.interiorFaces.card = 1 := by
    have heu := I.euler_identity hconn hplan hC
    rw [hV0, hE0, Finset.card_empty, Finset.card_empty] at heu
    omega
  exact ⟨G, inferInstance, R, hdual, hplan, C, hC, f₀, hf₀, hV0, hX1, hE0,
    odd_faceForwardCount_dualTreeOddFaceOrientation R hdual f₀ hf₀⟩

end BoundaryWitnesses

end Cslib.Combinatorics.PlanarAndRotationSystems
