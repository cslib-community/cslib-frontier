/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.RotationSystems
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.WalkTransport
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.EulerPoincare
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EndpointIncidence
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Lemma

/-!
# Planar Dual Spanning Trees and Mod-2 Cycle-Space Exactness

Zero-topology combinatorial duality, computable BFS dual spanning trees, and mod-2 primal/dual
incidence exactness for `GraphRotationSystem G`.

## Main definitions

* `Cslib.Combinatorics.PlanarAndRotationSystems.dartFace`, `dartFaceVal`, `dualAdj`, `dualGraph`:
  dart-face orbits and the simple dual graph on `dartFaceSet R`.
* `Cslib.Combinatorics.PlanarAndRotationSystems.dualDepth`, `DualBFSTree`,
  `DualBFSTree.parentEdge`, `DualBFSTree.build`: computable BFS dual spanning tree with depths,
  parent pointers, and descending-depth face order.
* `Cslib.Combinatorics.PlanarAndRotationSystems.primalIncidence`, `dualIncidence`, `cycleEdgeVec`:
  `ZMod 2` primal/dual incidence matrices and closed-walk edge indicators.

## Main results

* `dual_connected_of_connected`: connectivity of `dualGraph R` for connected maps with an edge.
* `exists_dualBFSTree`: order-free existence of a BFS dual spanning tree rooted at any face.
* `primalIncidence_mul_dualIncidence_transpose`: mod-2 orthogonality of primal and dual incidence
  matrices.
* `rank_primalIncidence_add_graphCompCount`, `rank_dualIncidence_add_graphCompCount`,
  `eq_of_mem_ker_dualIncidence_transpose`, `card_vertices_add_dartFaceSet_eq`,
  `range_dualIncidence_transpose_eq_ker`, `mem_cycleSpace_iff_existsUnique_faceColors`,
  `cycleEdgeVec_mem_cycleSpace`: unconditional ranks, dual constancy, unconditional planar
  cycle-space exactness, and closed trail membership.

## Attribution

Builds read-only atop in-repo `cslib-community/cslib-frontier` modules at commit
`ec416b984e036ac253d5421b5b2241a9bc47e7c6` (Apache-2.0,
`https://github.com/cslib-community/cslib-frontier`):

* Samuel Schlesinger: `RotationSystems.lean`, `EulerPoincare.lean`, `WalkTransport.lean`, and
  `FiniteCount.lean` (with maintenance refactors by Win Wang and Phillipp Schoppmann).
* Erik Demaine: `EndpointIncidence.lean` (with maintenance refactors by Samuel Schlesinger and
  Brandon Weeks).

## References

* Charles H. C. Little, *Kasteleyn's Theorem and Arbitrary Graphs*, *Canad. J. Math.*
  25(4):758-764 (1973), Section 2 (pp. 759-760).
* Robin Thomas, *A survey of Pfaffian orientations of graphs*, ICM 2006 Vol. III, pp. 963-984,
  European Mathematical Society (2006).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PlanarAndRotationSystems

open scoped BigOperators
open Cslib.ForMathlib.SimpleGraph.Reachable (imp_of_adj)

universe u

section DartFacesAndDual

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The dart-face orbit of a dart `d` under `faceNext R`. -/
def dartFace (R : GraphRotationSystem G) (d : G.Dart) : Finset G.Dart :=
  permOrbitFinset (faceNext R) d

/-- Defining equation for `dartFace`. -/
lemma dartFace_def (R : GraphRotationSystem G) (d : G.Dart) :
    dartFace R d = permOrbitFinset (faceNext R) d := by rfl

/-- Every dart belongs to its own dart-face orbit. -/
@[simp]
lemma mem_dartFace_self (R : GraphRotationSystem G) (d : G.Dart) : d ∈ dartFace R d :=
  mem_permOrbitFinset_self (faceNext R) d

/-- Every dart's face orbit belongs to `dartFaceSet R`. -/
@[simp]
lemma dartFace_mem_dartFaceSet (R : GraphRotationSystem G) (d : G.Dart) :
    dartFace R d ∈ dartFaceSet R :=
  Finset.mem_image_of_mem _ (Finset.mem_univ d)

/-- The face of `d` as an element of `↥(dartFaceSet R)`. -/
def dartFaceVal (R : GraphRotationSystem G) (d : G.Dart) : ↥(dartFaceSet R) :=
  ⟨dartFace R d, dartFace_mem_dartFaceSet R d⟩

/-- Underlying finset of `dartFaceVal R d`. -/
@[simp, scoped grind =]
lemma dartFaceVal_val (R : GraphRotationSystem G) (d : G.Dart) :
    (dartFaceVal R d).val = dartFace R d := by rfl

/-- A face orbit `f ∈ dartFaceSet R` equals `dartFace R d` whenever `d ∈ f`. -/
lemma dartFace_eq_of_mem_face {R : GraphRotationSystem G} {f : Finset G.Dart}
    (hf : f ∈ dartFaceSet R) {d : G.Dart} (hd : d ∈ f) : dartFace R d = f := by
  rcases Finset.mem_image.mp hf with ⟨_, -, rfl⟩
  exact permOrbitFinset_eq_of_mem hd

/-- Membership in a face `f ∈ dartFaceSet R` is equivalent to `dartFace R d = f`. -/
lemma mem_face_iff_dartFace_eq {R : GraphRotationSystem G} {f : Finset G.Dart}
    (hf : f ∈ dartFaceSet R) (d : G.Dart) : d ∈ f ↔ dartFace R d = f :=
  ⟨dartFace_eq_of_mem_face hf, fun h => h ▸ mem_dartFace_self R d⟩

/-- Advancing a dart by `faceNext R` stays in the same face orbit. -/
@[simp, scoped grind =]
lemma dartFace_faceNext (R : GraphRotationSystem G) (d : G.Dart) :
    dartFace R (faceNext R d) = dartFace R d :=
  permOrbitFinset_eq_of_mem ((mem_permOrbitFinset_iff (faceNext R) d _).mpr ⟨1, rfl⟩)

/-- Rotating a dart around its tail vertex enters the face of its reversal. -/
@[simp, scoped grind =]
lemma dartFace_rot_eq_symm (R : GraphRotationSystem G) (d : G.Dart) :
    dartFace R (R.rot d) = dartFace R d.symm := by
  have hfn : faceNext R d.symm = R.rot d := by
    change R.rot d.symm.symm = R.rot d
    rw [SimpleGraph.Dart.symm_symm]
  rw [← hfn, dartFace_faceNext]

/-- Rotating a dart around its tail vertex equals the face element of its reversal. -/
@[simp, scoped grind =]
lemma dartFaceVal_rot_eq_symm (R : GraphRotationSystem G) (d : G.Dart) :
    dartFaceVal R (R.rot d) = dartFaceVal R d.symm :=
  Subtype.ext (dartFace_rot_eq_symm R d)

/-- Distinct face orbits in `dartFaceSet R` are disjoint. -/
lemma dartFace_disjoint_of_ne {R : GraphRotationSystem G} {f₁ f₂ : Finset G.Dart}
    (hf₁ : f₁ ∈ dartFaceSet R) (hf₂ : f₂ ∈ dartFaceSet R) (hne : f₁ ≠ f₂) : Disjoint f₁ f₂ :=
  Finset.disjoint_left.mpr fun _ hd₁ hd₂ =>
    hne ((dartFace_eq_of_mem_face hf₁ hd₁).symm.trans (dartFace_eq_of_mem_face hf₂ hd₂))

/-- Every face orbit in `dartFaceSet R` is nonempty. -/
lemma nonempty_of_mem_dartFaceSet {R : GraphRotationSystem G} {f : Finset G.Dart}
    (hf : f ∈ dartFaceSet R) : f.Nonempty := by
  rcases Finset.mem_image.mp hf with ⟨d, -, rfl⟩
  exact ⟨d, mem_dartFace_self R d⟩

/-- Dual face adjacency on `dartFaceSet R`: distinct faces joined across an edge. -/
def dualAdj (R : GraphRotationSystem G) (f₁ f₂ : Finset G.Dart) : Prop :=
  f₁ ∈ dartFaceSet R ∧ f₂ ∈ dartFaceSet R ∧ f₁ ≠ f₂ ∧ ∃ d : G.Dart, d ∈ f₁ ∧ d.symm ∈ f₂

/-- Defining equivalence for `dualAdj`. -/
@[scoped grind =]
lemma dualAdj_iff (R : GraphRotationSystem G) (f₁ f₂ : Finset G.Dart) :
    dualAdj R f₁ f₂ ↔
      f₁ ∈ dartFaceSet R ∧ f₂ ∈ dartFaceSet R ∧ f₁ ≠ f₂ ∧ ∃ d : G.Dart, d ∈ f₁ ∧ d.symm ∈ f₂ := by
  rfl

/-- Computable decidability of `dualAdj R`. -/
instance instDecidableRelDualAdj (R : GraphRotationSystem G) : DecidableRel (dualAdj R) :=
  fun f₁ f₂ => decidable_of_iff
    (f₁ ∈ dartFaceSet R ∧ f₂ ∈ dartFaceSet R ∧ f₁ ≠ f₂ ∧ ∃ d ∈ f₁, d.symm ∈ f₂)
    (by rw [dualAdj_iff])

/-- `dualAdj R` is symmetric. -/
lemma dualAdj_symm {R : GraphRotationSystem G} {f₁ f₂ : Finset G.Dart}
    (h : dualAdj R f₁ f₂) : dualAdj R f₂ f₁ := by
  rcases (dualAdj_iff R f₁ f₂).mp h with ⟨h₁, h₂, hne, d, hd₁, hd₂⟩
  exact (dualAdj_iff R f₂ f₁).mpr ⟨h₂, h₁, hne.symm, d.symm, hd₂, by simpa using hd₁⟩

/-- The simple dual graph of `R` on `↥(dartFaceSet R)`. -/
def dualGraph (R : GraphRotationSystem G) : SimpleGraph ↥(dartFaceSet R) where
  Adj f₁ f₂ := dualAdj R f₁.val f₂.val
  symm := ⟨fun _ _ h => dualAdj_symm h⟩
  loopless := ⟨fun _ h => ((dualAdj_iff R _ _).mp h).2.2.1 rfl⟩

/-- Defining equivalence for adjacency in `dualGraph R`. -/
@[simp, scoped grind =]
lemma dualGraph_adj_iff (R : GraphRotationSystem G) (f₁ f₂ : ↥(dartFaceSet R)) :
    (dualGraph R).Adj f₁ f₂ ↔ dualAdj R f₁.val f₂.val := by rfl

/-- Computable decidability of adjacency in `dualGraph R`. -/
instance instDecidableRelDualGraphAdj (R : GraphRotationSystem G) :
    DecidableRel (dualGraph R).Adj :=
  fun f₁ f₂ => decidable_of_iff (dualAdj R f₁.val f₂.val) (dualGraph_adj_iff R f₁ f₂).symm

private lemma dualReachable_of_reachable (R : GraphRotationSystem G) {d₁ d₂ : G.Dart}
    (h : G.Reachable d₁.fst d₂.fst) :
    (dualGraph R).Reachable (dartFaceVal R d₁) (dartFaceVal R d₂) := by
  have hsym : ∀ d : G.Dart, (dualGraph R).Reachable (dartFaceVal R d) (dartFaceVal R d.symm) :=
    fun d => by
      by_cases heq : dartFace R d = dartFace R d.symm
      · exact (Subtype.ext heq : dartFaceVal R d = dartFaceVal R d.symm) ▸ .rfl
      · exact SimpleGraph.Adj.reachable ((dualGraph_adj_iff R _ _).mpr ((dualAdj_iff R _ _).mpr
          ⟨dartFace_mem_dartFaceSet R d, dartFace_mem_dartFaceSet R d.symm, heq, d,
            mem_dartFace_self R d, mem_dartFace_self R d.symm⟩))
  have hfst : ∀ {a b : G.Dart}, a.fst = b.fst →
      (dualGraph R).Reachable (dartFaceVal R a) (dartFaceVal R b) := fun {a b} hab => by
    have hiter : ∀ k, (dualGraph R).Reachable (dartFaceVal R a) (dartFaceVal R (R.rot^[k] a)) :=
      fun k => by
        induction k with
        | zero => exact .rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', dartFaceVal_rot_eq_symm]
          exact ih.trans (hsym _)
    obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff R.rot a b).mp (R.rot_single_orbit a b hab)
    exact hk ▸ hiter k
  exact imp_of_adj h
    (P := fun u => ∀ b : G.Dart, b.fst = u →
      (dualGraph R).Reachable (dartFaceVal R d₁) (dartFaceVal R b))
    (fun x y hxy hx b hb =>
      ((hx ⟨(x, y), hxy⟩ rfl).trans (hsym ⟨(x, y), hxy⟩)).trans (hfst hb.symm))
    (fun _ hb => hfst hb.symm) d₂ rfl

/-- For any connected graph with at least one edge, `dualGraph R` is connected. -/
theorem dual_connected_of_connected (R : GraphRotationSystem G) (hconn : G.Connected)
    (hedge : 0 < G.edgeFinset.card) : (dualGraph R).Connected := by
  obtain ⟨d₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card G.Dart by
    have := (rotationSystem_basic_and_bridge_laws G).2.2.1
    omega)
  have : Nonempty ↥(dartFaceSet R) := ⟨dartFaceVal R d₀⟩
  refine ⟨fun f₁ f₂ => ?_⟩
  obtain ⟨d₁, hd₁⟩ := nonempty_of_mem_dartFaceSet f₁.property
  obtain ⟨d₂, hd₂⟩ := nonempty_of_mem_dartFaceSet f₂.property
  rw [show f₁ = dartFaceVal R d₁ from Subtype.ext (dartFace_eq_of_mem_face f₁.property hd₁).symm,
    show f₂ = dartFaceVal R d₂ from Subtype.ext (dartFace_eq_of_mem_face f₂.property hd₂).symm]
  exact dualReachable_of_reachable R (hconn d₁.fst d₂.fst)

end DartFacesAndDual

/-! ### Computable BFS dual spanning trees -/

section DualBFS

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A BFS spanning tree of `dualGraph R` rooted at `f₀` with depths, parent pointers, and a
descending-depth face order. -/
structure DualBFSTree (R : GraphRotationSystem G) (f₀ : Finset G.Dart) where
  /-- The root face belongs to `dartFaceSet R`. -/
  root_mem : f₀ ∈ dartFaceSet R
  /-- BFS distance from `f₀` in `dualGraph R`. -/
  depth : Finset G.Dart → ℕ
  /-- The root face has depth `0`. -/
  depth_root : depth f₀ = 0
  /-- Parent face in the dual BFS tree. -/
  parent : Finset G.Dart → Finset G.Dart
  /-- Parent dart in `f` whose reversal lies in `parent f` (`none` at `f₀`). -/
  parentDart : Finset G.Dart → Option G.Dart
  /-- The root face has no parent dart. -/
  parentDart_root : parentDart f₀ = none
  /-- Every non-root face has a parent dart to a face of strictly smaller depth. -/
  parent_spec : ∀ f ∈ (dartFaceSet R).erase f₀,
    ∃ d : G.Dart, parentDart f = some d ∧ d ∈ f ∧ d.symm ∈ parent f ∧
      parent f ∈ dartFaceSet R ∧ depth (parent f) + 1 = depth f
  /-- All faces of `dartFaceSet R` listed in descending depth order. -/
  order : List (Finset G.Dart)
  /-- `order` has no duplicates. -/
  order_nodup : order.Nodup
  /-- `order` covers exactly `dartFaceSet R`. -/
  order_toFinset : order.toFinset = dartFaceSet R
  /-- Depths are non-increasing along `order`. -/
  order_pairwise : order.Pairwise fun f₁ f₂ => depth f₂ ≤ depth f₁

/-- Undirected parent edge of a face `f` in a `DualBFSTree` (`none` at `f₀`). -/
def DualBFSTree.parentEdge {R : GraphRotationSystem G} {f₀ : Finset G.Dart}
    (T : DualBFSTree R f₀) (f : Finset G.Dart) : Option (Sym2 V) :=
  (T.parentDart f).map SimpleGraph.Dart.edge

/-- Defining equation for `DualBFSTree.parentEdge`. -/
@[simp, scoped grind =]
lemma DualBFSTree.parentEdge_eq {R : GraphRotationSystem G} {f₀ : Finset G.Dart}
    (T : DualBFSTree R f₀) (f : Finset G.Dart) :
    T.parentEdge f = (T.parentDart f).map SimpleGraph.Dart.edge := by rfl

private lemma reachBall_mono_nat {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (r : W) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    reachBall H r k₁ ⊆ reachBall H r k₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

/-- Computable BFS distance from `f₀` to `f` in `dualGraph R` (`0` outside `dartFaceSet R`). -/
def dualDepth (R : GraphRotationSystem G) (f₀ f : Finset G.Dart) : ℕ :=
  if h : f₀ ∈ dartFaceSet R ∧ f ∈ dartFaceSet R then
    ((Finset.range (Fintype.card ↥(dartFaceSet R))).filter fun k =>
      (⟨f, h.2⟩ : ↥(dartFaceSet R)) ∉ reachBall (dualGraph R) ⟨f₀, h.1⟩ k).card
  else 0

/-- Defining equation for `dualDepth`. -/
lemma dualDepth_def (R : GraphRotationSystem G) (f₀ f : Finset G.Dart) :
    dualDepth R f₀ f = if h : f₀ ∈ dartFaceSet R ∧ f ∈ dartFaceSet R then
      ((Finset.range (Fintype.card ↥(dartFaceSet R))).filter fun k =>
        (⟨f, h.2⟩ : ↥(dartFaceSet R)) ∉ reachBall (dualGraph R) ⟨f₀, h.1⟩ k).card
    else 0 := by rfl

/-- The BFS distance from a face to itself is `0`. -/
@[simp, scoped grind =]
lemma dualDepth_self (R : GraphRotationSystem G) (f₀ : Finset G.Dart) :
    dualDepth R f₀ f₀ = 0 := by
  by_cases h : f₀ ∈ dartFaceSet R
  · rw [dualDepth_def, dite_eq_left (And.intro h h), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    exact fun k _ hn => hn (reachBall_mono_nat _ _ (Nat.zero_le k) (Finset.mem_singleton_self _))
  · simp [dualDepth_def, h]

/-- Reachability and minimality characterization of `dualDepth`. -/
lemma dualDepth_spec (R : GraphRotationSystem G) {f₀ f : Finset G.Dart}
    (hf₀ : f₀ ∈ dartFaceSet R) (hf : f ∈ dartFaceSet R)
    (hreach : (dualGraph R).Reachable ⟨f₀, hf₀⟩ ⟨f, hf⟩) :
    (⟨f, hf⟩ : ↥(dartFaceSet R)) ∈ reachBall (dualGraph R) ⟨f₀, hf₀⟩ (dualDepth R f₀ f) ∧
      ∀ k < dualDepth R f₀ f,
        (⟨f, hf⟩ : ↥(dartFaceSet R)) ∉ reachBall (dualGraph R) ⟨f₀, hf₀⟩ k := by
  classical
  have hball : (⟨f, hf⟩ : ↥(dartFaceSet R)) ∈
      reachBall (dualGraph R) ⟨f₀, hf₀⟩ (Fintype.card ↥(dartFaceSet R)) :=
    (mem_compFinset_iff_reachable (dualGraph R) ⟨f₀, hf₀⟩ ⟨f, hf⟩).mpr hreach
  have hex : ∃ k, (⟨f, hf⟩ : ↥(dartFaceSet R)) ∈ reachBall (dualGraph R) ⟨f₀, hf₀⟩ k := ⟨_, hball⟩
  have hfilt : (Finset.range (Fintype.card ↥(dartFaceSet R))).filter (fun k =>
      (⟨f, hf⟩ : ↥(dartFaceSet R)) ∉ reachBall (dualGraph R) ⟨f₀, hf₀⟩ k) =
      Finset.range (Nat.find hex) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨_, hn⟩ => lt_of_not_ge fun hge =>
        hn (reachBall_mono_nat _ _ hge (Nat.find_spec hex)),
      fun hk => ⟨lt_of_lt_of_le hk (Nat.find_min' hex hball), Nat.find_min hex hk⟩⟩
  have heq : dualDepth R f₀ f = Nat.find hex := by
    rw [dualDepth_def, dite_eq_left (And.intro hf₀ hf), hfilt, Finset.card_range]
  exact heq.symm ▸ ⟨Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩

/-- Every non-root face reachable from `f₀` in `dualGraph R` has a dual-adjacent parent face of
strictly smaller `dualDepth`. -/
lemma dualDepth_parent_exists (R : GraphRotationSystem G) {f₀ f : Finset G.Dart}
    (hf₀ : f₀ ∈ dartFaceSet R) (hf : f ∈ dartFaceSet R) (hne : f ≠ f₀)
    (hreach : (dualGraph R).Reachable ⟨f₀, hf₀⟩ ⟨f, hf⟩) :
    ∃ d : G.Dart, d ∈ f ∧ dualDepth R f₀ (dartFace R d.symm) + 1 = dualDepth R f₀ f := by
  obtain ⟨hmem, hmin⟩ := dualDepth_spec R hf₀ hf hreach
  have hpos : 0 < dualDepth R f₀ f := Nat.pos_of_ne_zero fun hz => by
    rw [hz, reachBall, Finset.mem_singleton] at hmem
    exact hne (congrArg Subtype.val hmem)
  obtain ⟨m, hm⟩ : ∃ m, dualDepth R f₀ f = m + 1 := ⟨dualDepth R f₀ f - 1, by omega⟩
  rcases Finset.mem_union.mp (hm ▸ hmem) with hold | hnew
  · exact absurd hold (hmin m (by omega))
  · rcases Finset.mem_filter.mp hnew with ⟨-, p, hp, hpadj⟩
    obtain ⟨-, -, -, d, hdf, hdp⟩ :=
      (dualAdj_iff R _ _).mp (dualAdj_symm ((dualGraph_adj_iff R _ _).mp hpadj))
    obtain ⟨hp_mem, hp_min⟩ := dualDepth_spec R hf₀ p.property (hreach.trans hpadj.symm.reachable)
    have hle : dualDepth R f₀ p.val ≤ m := le_of_not_gt fun hgt => hp_min m hgt hp
    have hge : m ≤ dualDepth R f₀ p.val := le_of_not_gt fun hlt =>
      hmin (dualDepth R f₀ p.val + 1) (by omega)
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp_mem, hpadj⟩))
    refine ⟨d, hdf, ?_⟩
    rw [dartFace_eq_of_mem_face p.property hdp]
    omega

@[instance_reducible]
private def dartLinearOrder [LinearOrder V] : LinearOrder G.Dart :=
  LinearOrder.lift' (fun d : G.Dart => toLex d.toProd)
    (fun _ _ h => SimpleGraph.Dart.ext _ _ (toLex.injective h))

/-- Computable BFS dual spanning tree constructor on a linearly ordered vertex type. -/
def DualBFSTree.build [LinearOrder V] (R : GraphRotationSystem G)
    (hconn : (dualGraph R).Connected) (f₀ : Finset G.Dart) (hf₀ : f₀ ∈ dartFaceSet R) :
    DualBFSTree R f₀ :=
  letI : LinearOrder G.Dart := dartLinearOrder
  let cand (f : Finset G.Dart) : Finset G.Dart :=
    f.filter fun d => dualDepth R f₀ (dartFace R d.symm) + 1 = dualDepth R f₀ f
  let pDart (f : Finset G.Dart) : Option G.Dart :=
    if h : f ∈ (dartFaceSet R).erase f₀ ∧ (cand f).Nonempty then some ((cand f).min' h.2) else none
  let key (f : ↥(dartFaceSet R)) : OrderDual ℕ ×ₗ G.Dart :=
    toLex (OrderDual.toDual (dualDepth R f₀ f.val),
      f.val.min' (nonempty_of_mem_dartFaceSet f.property))
  have hkey_inj : Function.Injective key := fun f₁ f₂ h => Subtype.ext (by
    have hmin : f₁.val.min' (nonempty_of_mem_dartFaceSet f₁.property) =
        f₂.val.min' (nonempty_of_mem_dartFaceSet f₂.property) :=
      congrArg Prod.snd (toLex.injective h)
    exact (dartFace_eq_of_mem_face f₁.property (Finset.min'_mem _ _)).symm.trans
      (hmin ▸ dartFace_eq_of_mem_face f₂.property (Finset.min'_mem _ _)))
  let r : ↥(dartFaceSet R) → ↥(dartFaceSet R) → Prop := fun a b => key a ≤ key b
  letI : DecidableRel r := fun a b => inferInstanceAs (Decidable (key a ≤ key b))
  letI : Std.Total r := ⟨fun a b => le_total (key a) (key b)⟩
  letI : Std.Antisymm r := ⟨fun a b hab hba => hkey_inj (le_antisymm hab hba)⟩
  letI : IsTrans ↥(dartFaceSet R) r := ⟨fun _ _ _ => le_trans⟩
  { root_mem := hf₀
    depth := dualDepth R f₀
    depth_root := dualDepth_self R f₀
    parent := fun f => match pDart f with | some d => dartFace R d.symm | none => f₀
    parentDart := pDart
    parentDart_root := by simp [pDart]
    parent_spec := fun f hf => by
      obtain ⟨hne, hfm⟩ := Finset.mem_erase.mp hf
      obtain ⟨d, hdf, hdep⟩ := dualDepth_parent_exists R hf₀ hfm hne (hconn _ _)
      have hne_c : (cand f).Nonempty := ⟨d, Finset.mem_filter.mpr ⟨hdf, hdep⟩⟩
      rcases Finset.mem_filter.mp (Finset.min'_mem _ hne_c) with ⟨hdm_f, hdm_dep⟩
      have hpd : pDart f = some ((cand f).min' hne_c) := by
        simp only [pDart, dite_eq_left (And.intro hf hne_c)]
      exact ⟨_, hpd, hdm_f, by simpa only [hpd] using mem_dartFace_self R _,
        by simpa only [hpd] using dartFace_mem_dartFaceSet R _, by simpa only [hpd] using hdm_dep⟩
    order := ((Finset.univ : Finset ↥(dartFaceSet R)).sort r).map Subtype.val
    order_nodup := (Finset.sort_nodup _ _).map Subtype.val_injective
    order_toFinset := by
      ext f
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_sort, Finset.mem_univ, true_and]
      exact ⟨fun ⟨g, hg⟩ => hg ▸ g.property, fun hf => ⟨(⟨f, hf⟩ : ↥(dartFaceSet R)), rfl⟩⟩
    order_pairwise := by
      rw [List.pairwise_map]
      refine (Finset.pairwise_sort (Finset.univ : Finset ↥(dartFaceSet R)) r).imp ?_
      intro a b hab
      rcases Prod.Lex.le_iff.mp hab with hlt | ⟨heq, -⟩
      · exact le_of_lt hlt
      · exact le_of_eq (OrderDual.ofDual.injective heq).symm }

/-- Public defining equation for the depth function of `DualBFSTree.build`. -/
@[simp, scoped grind =]
lemma DualBFSTree.build_depth [LinearOrder V] (R : GraphRotationSystem G)
    (hconn : (dualGraph R).Connected) (f₀ : Finset G.Dart) (hf₀ : f₀ ∈ dartFaceSet R) :
    (DualBFSTree.build R hconn f₀ hf₀).depth = dualDepth R f₀ := by rfl

/-- Every dual-connected rotation system admits a `DualBFSTree` rooted at any face `f₀`. -/
theorem exists_dualBFSTree (R : GraphRotationSystem G) (hconn : (dualGraph R).Connected)
    {f₀ : Finset G.Dart} (hf₀ : f₀ ∈ dartFaceSet R) : Nonempty (DualBFSTree R f₀) := by
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  let _ : LinearOrder V := LinearOrder.lift' e e.injective
  exact ⟨DualBFSTree.build R hconn f₀ hf₀⟩

end DualBFS

/-! ### Mod-2 primal/dual incidence matrices and planar cycle-space exactness -/

section IncidenceAndCycleSpace

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The `ZMod 2` primal vertex-edge incidence matrix of `G`. -/
def primalIncidence (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V ↥G.edgeFinset (ZMod 2) :=
  fun v e => if v ∈ e.val then 1 else 0

/-- Defining equation for entries of `primalIncidence`. -/
@[simp, scoped grind =]
lemma primalIncidence_apply (v : V) (e : ↥G.edgeFinset) :
    primalIncidence G v e = if v ∈ e.val then 1 else 0 := by rfl

/-- The `ZMod 2` dual face-edge incidence matrix of `R` (a bridge contributes `0`). -/
def dualIncidence (R : GraphRotationSystem G) :
    Matrix ↥(dartFaceSet R) ↥G.edgeFinset (ZMod 2) :=
  fun f e => ((f.val.filter fun d : G.Dart => d.edge = e.val).card : ZMod 2)

/-- Defining equation for entries of `dualIncidence`. -/
@[simp, scoped grind =]
lemma dualIncidence_apply (R : GraphRotationSystem G) (f : ↥(dartFaceSet R)) (e : ↥G.edgeFinset) :
    dualIncidence R f e = ((f.val.filter fun d : G.Dart => d.edge = e.val).card : ZMod 2) := by rfl

private noncomputable def edgeDart (e : ↥G.edgeFinset) : G.Dart :=
  ⟨e.val.out, by
    have hmem : e.val ∈ G.edgeSet := G.mem_edgeFinset.mp e.property
    rwa [← Sym2.mk_fst_out_snd_out e.val] at hmem⟩

omit [DecidableEq V] in
private lemma edgeDart_edge (e : ↥G.edgeFinset) : (edgeDart e).edge = e.val :=
  Sym2.mk_fst_out_snd_out e.val

omit [Fintype V] in
private lemma indicator_mem_sym2_eq {v a b : V} (hab : a ≠ b) :
    (if v ∈ s(a, b) then (1 : ZMod 2) else 0) =
      (if v = a then 1 else 0) + if v = b then 1 else 0 := by
  by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all [Sym2.mem_iff]

private lemma primalIncidence_eq_endpointIncidence :
    primalIncidence G = Cslib.ForMathlib.Matrix.endpointIncidence
      (fun e : ↥G.edgeFinset => (edgeDart e).fst) (fun e : ↥G.edgeFinset => (edgeDart e).snd) := by
  ext v e
  rw [primalIncidence_apply, Cslib.ForMathlib.Matrix.endpointIncidence, ← edgeDart_edge e]
  exact indicator_mem_sym2_eq (edgeDart e).fst_ne_snd

private lemma dualIncidence_eq_endpointIncidence (R : GraphRotationSystem G) :
    dualIncidence R = Cslib.ForMathlib.Matrix.endpointIncidence
      (fun e : ↥G.edgeFinset => dartFaceVal R (edgeDart e))
      (fun e : ↥G.edgeFinset => dartFaceVal R (edgeDart e).symm) := by
  ext f e
  rw [dualIncidence_apply, Cslib.ForMathlib.Matrix.endpointIncidence]
  let d := edgeDart e
  have hfilt : f.val.filter (fun x : G.Dart => x.edge = e.val) =
      ({d, d.symm} : Finset G.Dart).filter (· ∈ f.val) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, ← edgeDart_edge e,
      SimpleGraph.dart_edge_eq_iff, and_comm, d]
  have hmem : ∀ x : G.Dart, x ∈ f.val ↔ f = dartFaceVal R x := fun x => by
    rw [mem_face_iff_dartFace_eq f.property, Subtype.ext_iff, dartFaceVal_val, eq_comm]
  rw [hfilt, Finset.card_filter, Finset.sum_pair d.symm_ne.symm, Nat.cast_add]
  simp only [hmem]
  split_ifs <;> simp

/-- Action of `(dualIncidence R).transpose` on a face-color vector at any dart's edge. -/
lemma dualIncidence_transpose_mulVec_dart (R : GraphRotationSystem G)
    (q : ↥(dartFaceSet R) → ZMod 2) (d : G.Dart) :
    (dualIncidence R).transpose.mulVec q ⟨d.edge, SimpleGraph.mem_edgeFinset.mpr d.adj⟩ =
      q (dartFaceVal R d) + q (dartFaceVal R d.symm) := by
  let e : ↥G.edgeFinset := ⟨d.edge, SimpleGraph.mem_edgeFinset.mpr d.adj⟩
  rw [dualIncidence_eq_endpointIncidence,
    Cslib.ForMathlib.Matrix.endpointIncidence_transpose_mulVec]
  rcases (SimpleGraph.dart_edge_eq_iff (edgeDart e) d).mp (edgeDart_edge e) with h | h
  · rw [h]
  · rw [h, SimpleGraph.Dart.symm_symm, add_comm]

/-- Adding a constant `c : ZMod 2` to all face colors preserves the coboundary. -/
lemma dualIncidence_transpose_mulVec_add_const (R : GraphRotationSystem G)
    (q : ↥(dartFaceSet R) → ZMod 2) (c : ZMod 2) :
    (dualIncidence R).transpose.mulVec (fun f => q f + c) =
      (dualIncidence R).transpose.mulVec q := funext fun e => by
  rw [dualIncidence_eq_endpointIncidence,
    Cslib.ForMathlib.Matrix.endpointIncidence_transpose_mulVec,
    Cslib.ForMathlib.Matrix.endpointIncidence_transpose_mulVec,
    add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]

/-- Orthogonality of primal and dual incidence matrices over `ZMod 2`. -/
theorem primalIncidence_mul_dualIncidence_transpose (R : GraphRotationSystem G) :
    primalIncidence G * (dualIncidence R).transpose = 0 := by
  ext v f
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, primalIncidence_apply,
    dualIncidence_apply]
  let toEdge : G.Dart → ↥G.edgeFinset := fun d => ⟨d.edge, SimpleGraph.mem_edgeFinset.mpr d.adj⟩
  have hterm : ∀ e : ↥G.edgeFinset,
      (if v ∈ e.val then (1 : ZMod 2) else 0) *
          ((f.val.filter fun d : G.Dart => d.edge = e.val).card : ZMod 2) =
        ∑ d ∈ f.val.filter fun d : G.Dart => toEdge d = e,
          ((if v = d.fst then (1 : ZMod 2) else 0) + if v = d.snd then 1 else 0) := fun e => by
    have hfeq : (f.val.filter fun d : G.Dart => d.edge = e.val) =
        f.val.filter fun d : G.Dart => toEdge d = e :=
      Finset.filter_congr fun d _ => by simp [toEdge, Subtype.ext_iff]
    rw [hfeq, Finset.sum_congr rfl fun d hd => by
      have hde : s(d.fst, d.snd) = e.val := congrArg Subtype.val (Finset.mem_filter.mp hd).2
      exact (hde ▸ indicator_mem_sym2_eq (v := v) d.fst_ne_snd).symm,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl fun e _ => hterm e,
    Finset.sum_fiberwise_of_maps_to (g := toEdge) (fun _ _ => Finset.mem_univ _),
    Finset.sum_add_distrib]
  have hbij : ∑ d ∈ f.val, (if v = d.snd then (1 : ZMod 2) else 0) =
      ∑ d ∈ f.val, (if v = d.fst then (1 : ZMod 2) else 0) :=
    Finset.sum_bij (fun d _ => faceNext R d)
      (fun d hd => (mem_face_iff_dartFace_eq f.property _).mpr
        ((dartFace_faceNext R d).trans (dartFace_eq_of_mem_face f.property hd)))
      (fun _ _ _ _ h => (faceNext R).injective h)
      (fun d hd => ⟨(faceNext R).symm d, (mem_face_iff_dartFace_eq f.property _).mpr (by
        rw [← dartFace_faceNext R, Equiv.apply_symm_apply]
        exact dartFace_eq_of_mem_face f.property hd), Equiv.apply_symm_apply _ _⟩)
      (fun d _ => by rw [faceNext_fst])
  rw [hbij, CharTwo.add_self_eq_zero]

/-- Any face coloring in `ker (dualIncidence R)ᵀ` is constant on each connected component of
`dualGraph R`. -/
theorem eq_of_mem_ker_dualIncidence_transpose (R : GraphRotationSystem G)
    {q : ↥(dartFaceSet R) → ZMod 2}
    (hq : q ∈ LinearMap.ker (dualIncidence R).transpose.mulVecLin)
    {a b : ↥(dartFaceSet R)} (h : (dualGraph R).Reachable a b) : q a = q b := by
  rw [dualIncidence_eq_endpointIncidence,
    Cslib.ForMathlib.Matrix.mem_ker_endpointIncidence_transpose] at hq
  refine h.apply_eq_of_adj fun f₁ f₂ hadj => ?_
  obtain ⟨-, -, -, d, hd₁, hd₂⟩ := (dualAdj_iff R _ _).mp ((dualGraph_adj_iff R _ _).mp hadj)
  let e : ↥G.edgeFinset := ⟨d.edge, SimpleGraph.mem_edgeFinset.mpr d.adj⟩
  rw [show f₁ = dartFaceVal R d from Subtype.ext (dartFace_eq_of_mem_face f₁.property hd₁).symm,
    show f₂ = dartFaceVal R d.symm from Subtype.ext (dartFace_eq_of_mem_face f₂.property hd₂).symm]
  rcases (SimpleGraph.dart_edge_eq_iff (edgeDart e) d).mp (edgeDart_edge e) with he | he
  · simpa only [he] using hq e
  · simpa only [he, SimpleGraph.Dart.symm_symm] using (hq e).symm

/-- For any finite simple graph `G`, `(primalIncidence G).rank + graphCompCount G = |V|`. -/
theorem rank_primalIncidence_add_graphCompCount (G : SimpleGraph V) [DecidableRel G.Adj] :
    (primalIncidence G).rank + graphCompCount G = Fintype.card V := by
  classical
  let C := (Finset.univ : Finset V).image (compFinset G)
  have hmem_ker : ∀ s : V → ZMod 2,
      s ∈ (primalIncidence G).transpose.mulVecLin.ker ↔ ∀ a b : V, G.Adj a b → s a = s b := by
    intro s
    rw [primalIncidence_eq_endpointIncidence,
      Cslib.ForMathlib.Matrix.mem_ker_endpointIncidence_transpose]
    refine ⟨fun hs a b hab => ?_, fun hs e => hs _ _ (edgeDart e).adj⟩
    let e : ↥G.edgeFinset := ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab⟩
    rcases (SimpleGraph.dart_edge_eq_iff (edgeDart e) ⟨(a, b), hab⟩).mp (edgeDart_edge e) with h | h
    · simpa only [h] using hs e
    · simpa [h] using (hs e).symm
  let rep (c : ↥C) : V := (Finset.mem_image.mp c.property).choose
  have hrep : ∀ c : ↥C, compFinset G (rep c) = c.val :=
    fun c => (Finset.mem_image.mp c.property).choose_spec.2
  let e : (↥C → ZMod 2) ≃ₗ[ZMod 2] (primalIncidence G).transpose.mulVecLin.ker :=
    { toFun := fun g => ⟨fun v => g ⟨compFinset G v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩,
        (hmem_ker _).mpr fun a b hab =>
          congrArg g (Subtype.ext (compFinset_eq_of_reachable hab.reachable))⟩
      invFun := fun s c => s.val (rep c)
      left_inv := fun g => funext fun c => congrArg g (Subtype.ext (hrep c))
      right_inv := fun s => Subtype.ext (funext fun v => by
        have hreach : G.Reachable
            (rep ⟨compFinset G v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩) v :=
          (mem_compFinset_iff_reachable G _ v).mp
            (hrep _ ▸ (mem_compFinset_iff_reachable G v v).mpr .rfl)
        exact hreach.apply_eq_of_adj ((hmem_ker s.val).mp s.property))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hk : Module.finrank (ZMod 2) (primalIncidence G).transpose.mulVecLin.ker =
      graphCompCount G := by
    rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_coe]
    rfl
  have h := Matrix.rank_add_finrank_ker_mulVecLin (primalIncidence G).transpose
  rwa [Matrix.rank_transpose, hk] at h

/-- For any rotation system `R`, `(dualIncidence R).rank + graphCompCount G = faceCount R`. -/
theorem rank_dualIncidence_add_graphCompCount (R : GraphRotationSystem G) :
    (dualIncidence R).rank + graphCompCount G = faceCount R := by
  classical
  let C_noniso := (Finset.univ : Finset G.Dart).image fun d => compFinset G d.fst
  have hmem : ∀ {u v : V}, compFinset G u = compFinset G v → G.Reachable u v := fun h =>
    (mem_compFinset_iff_reachable G _ _).mp (h ▸ (mem_compFinset_iff_reachable G _ _).mpr .rfl)
  have hcomp_eq : C_noniso.card + isoCount G = graphCompCount G := by
    have hreq : ∀ {u x}, (∀ w, ¬ G.Adj u w) → G.Reachable u x → u = x := fun hv ⟨p⟩ =>
      match p with | .nil => rfl | .cons h _ => absurd h (hv _)
    have hsub : C_noniso ⊆ (Finset.univ : Finset V).image (compFinset G) :=
      Finset.image_subset_iff.mpr fun d _ => Finset.mem_image_of_mem _ (Finset.mem_univ d.fst)
    have hiso : isoCount G = (((Finset.univ : Finset V).image (compFinset G)) \ C_noniso).card :=
      Finset.card_bij (fun v _ => compFinset G v)
        (fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun h =>
          let ⟨d, _, hd⟩ := Finset.mem_image.mp h
          (Finset.mem_filter.mp hv).2 d.snd
            (hreq (Finset.mem_filter.mp hv).2 (hmem hd.symm) ▸ d.adj)⟩)
        (fun _ hu _ _ heq => hreq (Finset.mem_filter.mp hu).2 (hmem heq))
        (fun _ hc =>
          let ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hc).1
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hvw => (Finset.mem_sdiff.mp hc).2
            (Finset.mem_image.mpr ⟨⟨(v, w), hvw⟩, Finset.mem_univ _, hv⟩)⟩, hv⟩)
    rw [hiso, add_comm]
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hreach_orb : ∀ (d : G.Dart) (k : ℕ), G.Reachable d.fst ((faceNext R)^[k] d).fst := fun d k =>
    Nat.rec .rfl (fun m ih => by
      rw [Function.iterate_succ_apply', faceNext_fst]
      exact ih.trans ((faceNext R)^[m] d).adj.reachable) k
  let faceComp (f : ↥(dartFaceSet R)) : ↥C_noniso :=
    let d := (nonempty_of_mem_dartFaceSet f.property).choose
    ⟨compFinset G d.fst, Finset.mem_image_of_mem _ (Finset.mem_univ d)⟩
  have hfc_dart : ∀ d : G.Dart, (faceComp (dartFaceVal R d)).val = compFinset G d.fst := fun d =>
    let d' := (nonempty_of_mem_dartFaceSet (dartFaceVal R d).property).choose
    let ⟨k, hk⟩ := (mem_permOrbitFinset_iff (faceNext R) d d').mp
      (nonempty_of_mem_dartFaceSet (dartFaceVal R d).property).choose_spec
    compFinset_eq_of_reachable (hk ▸ hreach_orb d k).symm
  let rep (c : ↥C_noniso) : G.Dart := (Finset.mem_image.mp c.property).choose
  have hrep : ∀ c : ↥C_noniso, compFinset G (rep c).fst = c.val :=
    fun c => (Finset.mem_image.mp c.property).choose_spec.2
  let e : (↥C_noniso → ZMod 2) ≃ₗ[ZMod 2] (dualIncidence R).transpose.mulVecLin.ker :=
    { toFun := fun g => ⟨fun f => g (faceComp f), (dualIncidence_eq_endpointIncidence R ▸
        Cslib.ForMathlib.Matrix.mem_ker_endpointIncidence_transpose _ _ _).mpr fun ed =>
          congrArg g (Subtype.ext ((hfc_dart (edgeDart ed)).trans ((compFinset_eq_of_reachable
            (edgeDart ed).adj.reachable).trans (hfc_dart (edgeDart ed).symm).symm)))⟩
      invFun := fun q c => q.val (dartFaceVal R (rep c))
      left_inv := fun g => funext fun c =>
        congrArg g (Subtype.ext ((hfc_dart (rep c)).trans (hrep c)))
      right_inv := fun q => Subtype.ext (funext fun f => by
        let d₁ := (nonempty_of_mem_dartFaceSet f.property).choose
        have hq := eq_of_mem_ker_dualIncidence_transpose R q.property
          (dualReachable_of_reachable R (hmem (hrep (faceComp f))))
        rwa [show dartFaceVal R d₁ = f from Subtype.ext (dartFace_eq_of_mem_face f.property
          (nonempty_of_mem_dartFaceSet f.property).choose_spec)] at hq)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hnull := Matrix.rank_add_finrank_ker_mulVecLin (dualIncidence R).transpose
  rw [Matrix.rank_transpose, ← e.finrank_eq, Module.finrank_pi, Fintype.card_coe,
    Fintype.card_coe] at hnull
  change _ = (dartFaceSet R).card + isoCount G
  omega

/-- Euler's formula in `dartFaceSet R` form for a connected genus-`0` map with an edge. -/
lemma card_vertices_add_dartFaceSet_eq (R : GraphRotationSystem G) (hconn : G.Connected)
    (hplan : orientableGenus R = 0) (hedge : 0 < G.edgeFinset.card) :
    Fintype.card V + (dartFaceSet R).card = G.edgeFinset.card + 2 := by
  have hbasic := rotationSystem_basic_and_bridge_laws G
  obtain ⟨d₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card G.Dart by
    have := hbasic.2.2.1
    omega)
  have hiso0 : isoCount G = 0 := isoCount_eq_zero_of_forall_adj G fun v => by
    by_cases hv : v = d₀.fst
    · exact ⟨d₀.snd, hv ▸ d₀.adj⟩
    · obtain ⟨p⟩ := hconn v d₀.fst
      cases p with
      | nil => exact absurd rfl hv
      | cons hadj _ => exact ⟨_, hadj⟩
  have hcomp1 : graphCompCount G = 1 := hbasic.2.1.mpr hconn
  have hF_eq : faceCount R = (dartFaceSet R).card := (hbasic.2.2.2 R).2 hiso0
  have heuler := (euler_poincare_and_deleteEdge_laws R).2.2.1
  omega

/-- Exactness of the `ZMod 2` planar face-boundary space and cycle space for any genus-`0`
rotation system (including disconnected and empty graphs):
`range (dualIncidence R)ᵀ = ker (primalIncidence G)`. -/
theorem range_dualIncidence_transpose_eq_ker (R : GraphRotationSystem G)
    (hplan : orientableGenus R = 0) :
    LinearMap.range (dualIncidence R).transpose.mulVecLin =
      LinearMap.ker (primalIncidence G).mulVecLin := by
  have hle : LinearMap.range (dualIncidence R).transpose.mulVecLin ≤
      LinearMap.ker (primalIncidence G).mulVecLin := by
    rintro _ ⟨q, rfl⟩
    rw [LinearMap.mem_ker]
    change (primalIncidence G).mulVec ((dualIncidence R).transpose.mulVec q) = 0
    rw [Matrix.mulVec_mulVec, primalIncidence_mul_dualIncidence_transpose R, Matrix.zero_mulVec]
  apply Submodule.eq_of_le_of_finrank_eq (K := ZMod 2) hle
  have hP := rank_primalIncidence_add_graphCompCount G
  have hD := rank_dualIncidence_add_graphCompCount R
  have heul := (euler_poincare_and_deleteEdge_laws R).2.2.1
  have hnull := Matrix.rank_add_finrank_ker_mulVecLin (primalIncidence G)
  rw [Fintype.card_coe] at hnull
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  omega

/-- Planar cycle-space exactness with unique root-normalized face coloring. -/
theorem mem_cycleSpace_iff_existsUnique_faceColors (R : GraphRotationSystem G)
    (hconn : (dualGraph R).Connected) (hplan : orientableGenus R = 0) (f₀ : ↥(dartFaceSet R))
    (x : ↥G.edgeFinset → ZMod 2) :
    x ∈ LinearMap.ker (primalIncidence G).mulVecLin ↔
      ∃! q : ↥(dartFaceSet R) → ZMod 2, q f₀ = 0 ∧ (dualIncidence R).transpose.mulVec q = x := by
  rw [← range_dualIncidence_transpose_eq_ker R hplan, LinearMap.mem_range]
  refine ⟨?_, fun ⟨q, ⟨_, hqx⟩, _⟩ => ⟨q, hqx⟩⟩
  rintro ⟨q₁, hq₁⟩
  rw [Matrix.mulVecLin_apply] at hq₁
  refine ⟨fun f => q₁ f + q₁ f₀, ⟨CharTwo.add_self_eq_zero _,
    (dualIncidence_transpose_mulVec_add_const R q₁ _).trans hq₁⟩, ?_⟩
  rintro q₂ ⟨hq₂0, hq₂x⟩
  have hker : q₂ - (fun f => q₁ f + q₁ f₀) ∈
      LinearMap.ker (dualIncidence R).transpose.mulVecLin := by
    rw [LinearMap.mem_ker, map_sub, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hq₂x,
      dualIncidence_transpose_mulVec_add_const, hq₁, sub_self]
  funext f
  have hf := eq_of_mem_ker_dualIncidence_transpose R hker (hconn f f₀)
  simpa only [Pi.sub_apply, hq₂0, CharTwo.add_self_eq_zero, sub_self, sub_eq_zero] using hf

/-- The `ZMod 2` edge indicator vector of a closed walk `C`. -/
def cycleEdgeVec {v₀ : V} (C : G.Walk v₀ v₀) : ↥G.edgeFinset → ZMod 2 :=
  fun e => if e.val ∈ C.edges then 1 else 0

/-- Defining equation for `cycleEdgeVec`. -/
@[simp, scoped grind =]
lemma cycleEdgeVec_apply {v₀ : V} (C : G.Walk v₀ v₀) (e : ↥G.edgeFinset) :
    cycleEdgeVec C e = if e.val ∈ C.edges then 1 else 0 := by rfl

/-- Any closed trail (in particular any simple cycle) lies in the mod-2 cycle space. -/
theorem cycleEdgeVec_mem_cycleSpace {v₀ : V} {C : G.Walk v₀ v₀} (hnd : C.edges.Nodup) :
    cycleEdgeVec C ∈ LinearMap.ker (primalIncidence G).mulVecLin := by
  have hwalk : ∀ {a b : V} (p : G.Walk a b) (v : V),
      (p.edges.map fun e => if v ∈ e then (1 : ZMod 2) else 0).sum =
        (if v = a then 1 else 0) + if v = b then 1 else 0 := fun p v => by
    induction p with
    | nil => exact (CharTwo.add_self_eq_zero _).symm
    | @cons x y z hxy q ih =>
      rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, ih,
        indicator_mem_sym2_eq (G.ne_of_adj hxy), add_assoc,
        ← add_assoc (if v = y then (1 : ZMod 2) else 0), CharTwo.add_self_eq_zero, zero_add]
  rw [LinearMap.mem_ker]
  funext v
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, primalIncidence_apply,
    cycleEdgeVec_apply, ite_mul, one_mul, zero_mul, Pi.zero_apply]
  have hsub : C.edges.toFinset ⊆ G.edgeFinset := fun e he =>
    G.mem_edgeFinset.mpr (C.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hsum : (∑ e : ↥G.edgeFinset, if v ∈ e.val then if e.val ∈ C.edges then (1 : ZMod 2) else 0
      else 0) = ∑ e ∈ C.edges.toFinset, if v ∈ e then (1 : ZMod 2) else 0 := by
    rw [Finset.sum_coe_sort G.edgeFinset (fun e => if v ∈ e then
        (if e ∈ C.edges then (1 : ZMod 2) else 0) else 0),
      ← Finset.sum_subset hsub (fun e _ hnot => by simp [mt List.mem_toFinset.mpr hnot])]
    exact Finset.sum_congr rfl fun e he => by simp [List.mem_toFinset.mp he]
  rw [hsum, List.sum_toFinset _ hnd]
  simpa only [CharTwo.add_self_eq_zero] using hwalk C v

end IncidenceAndCycleSpace

end Cslib.Combinatorics.PlanarAndRotationSystems
