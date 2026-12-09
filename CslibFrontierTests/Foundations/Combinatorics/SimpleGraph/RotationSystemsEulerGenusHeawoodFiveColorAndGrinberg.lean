/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg

/-!
# Client tests and axiom guards for rotation systems, Euler genus, Heawood, and Grinberg

Exercises concrete binder-free witnesses across every public theorem and conjunct of
`RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg`:

1. Explicit planar rotation system on `K_3`, computable evaluation of `reachBall`, `compFinset`,
   `graphCompCount`, `isoCount`, `permOrbitCount`, `faceCount`, `eulerGenus`, and `deleteEdgeRot`,
   plus full-conjunct witnesses for `rotationSystem_basic_and_bridge_laws`,
   `euler_poincare_and_deleteEdge_laws`, `planar_and_genus_edge_and_degree_bounds`, and
   `grinberg_hamiltonian_face_identity` (including the signed face-balance sum).
2. All 13 conjuncts of `nonplanarity_and_exact_toroidal_genus_k5_k33_k7` (nonplanarity of
   `K_5` and `K_{3,3}`, minimal toroidal genus `1`, face counts, and face-length regularity of
   `K_5`, `K_{3,3}`, and `K_7`).
3. Both halves of `platonic_spherical_maps_classification_iff`: existence of all five Platonic
   spherical maps `(3, 3), (3, 4), (4, 3), (3, 5), (5, 3)`, impossibility of `(3, 6)` and `(4, 4)`,
   and uniqueness of `(V, E, F)` parameters.
4. Heawood's planar `5`-color theorem and every conjunct of
   `heawood_positive_genus_colorable_and_torus_sharp` (arithmetic `iff`, general `g ≥ 1`
   min-degree and colorability at `g = 1, 2` and toroidal `7`-coloring instantiated on the
   nontrivial `46`-vertex graph `grinberg46Graph` where `|V| = 46 > 8 > 7 > 5`, plus
   `heawoodNumber 1..3` and `K_7` sharpness).
5. All 11 conjuncts of `grinberg46_cubic_threeConnected_planar_not_hamiltonian` (connectedness,
   `3`-connectedness, cubic degree, `69` edges, genus `0`, `25` faces with `21/3/1` split,
   `5`-colorability, and non-Hamiltonicity).
6. `#guard_msgs` axiom guards on all `31` public declarations confirming pure standard axioms
   (`propext`, `Classical.choice`, `Quot.sound` only, or `0` axioms).
-/

assert_not_exists Real
assert_not_exists Complex

public section

open Cslib.Combinatorics.PlanarAndRotationSystems
open scoped Cslib.Combinatorics.PlanarAndRotationSystems

namespace Cslib.Tests.PlanarAndRotationSystems

/-! ### 1. Concrete planar `K_3` rotation system, edge deletion, and Grinberg identity witness -/

/-- Cyclic neighbor successor on `K_3`. -/
@[expose] def k3Next (u v : Fin 3) : Fin 3 :=
  if v = u + 1 then u + 2 else u + 1

/-- Explicit planar rotation system on `K_3`. -/
@[expose] def k3Rot : GraphRotationSystem (⊤ : SimpleGraph (Fin 3)) where
  rot :=
    { toFun := fun d => ⟨(d.fst, k3Next d.fst d.snd), by revert d; decide⟩
      invFun := fun d => ⟨(d.fst, k3Next d.fst d.snd), by revert d; decide⟩
      left_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext rfl (by revert d; decide))
      right_inv := fun d => SimpleGraph.Dart.ext _ _ (Prod.ext rfl (by revert d; decide)) }
  rot_fst := fun _ => rfl
  rot_single_orbit := fun d₁ d₂ hfst => by
    revert d₁ d₂ hfst; decide

example :
    (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 ∧
    graphCompCount (⊤ : SimpleGraph (Fin 3)) = 1 ∧
    isoCount (⊤ : SimpleGraph (Fin 3)) = 0 ∧
    (reachBall (⊤ : SimpleGraph (Fin 3)) 0 1).card = 3 ∧
    (compFinset (⊤ : SimpleGraph (Fin 3)) 0).card = 3 ∧
    permOrbitCount (faceNext k3Rot) = 2 ∧
    faceCount k3Rot = 2 ∧
    eulerGenus k3Rot = 0 := by
  decide

example :
    ((2 : Fin 3) ∈ compFinset (⊤ : SimpleGraph (Fin 3)) 0 ↔
      (⊤ : SimpleGraph (Fin 3)).Reachable 0 2) ∧
    (graphCompCount (⊤ : SimpleGraph (Fin 3)) = 1 ↔ (⊤ : SimpleGraph (Fin 3)).Connected) ∧
    Fintype.card (⊤ : SimpleGraph (Fin 3)).Dart = 2 * (⊤ : SimpleGraph (Fin 3)).edgeFinset.card ∧
    (∑ O ∈ dartFaceSet k3Rot, O.card = 2 * (⊤ : SimpleGraph (Fin 3)).edgeFinset.card) ∧
    faceCount k3Rot = permOrbitCount (faceNext k3Rot) := by
  obtain ⟨hreach, hconn, hdart, hface⟩ :=
    rotationSystem_basic_and_bridge_laws (⊤ : SimpleGraph (Fin 3))
  obtain ⟨hsum, hiso⟩ := hface k3Rot
  exact ⟨hreach 0 2, hconn, hdart, hsum, hiso (by decide)⟩

example :
    let G := (⊤ : SimpleGraph (Fin 3))
    let h01 : G.Adj 0 1 := by decide
    let G' := G.deleteEdges {s((0 : Fin 3), 1)}
    let R' := deleteEdgeRot k3Rot h01
    Fintype.card (Fin 3) + faceCount k3Rot ≤ G.edgeFinset.card + 2 * graphCompCount G ∧
    Even (G.edgeFinset.card + 2 * graphCompCount G - (Fintype.card (Fin 3) + faceCount k3Rot)) ∧
    Fintype.card (Fin 3) + faceCount k3Rot + 2 * eulerGenus k3Rot =
      G.edgeFinset.card + 2 * graphCompCount G ∧
    G'.edgeFinset.card = 2 ∧
    graphCompCount G' = 1 ∧
    faceCount R' = 1 ∧
    eulerGenus R' = 0 := by
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  obtain ⟨hle, hev, heul, hdel, _⟩ := euler_poincare_and_deleteEdge_laws k3Rot
  have hlaw := hdel h01
  have hE3 : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  have hC1 : graphCompCount (⊤ : SimpleGraph (Fin 3)) = 1 := by decide
  have hF2 : faceCount k3Rot = 2 := by decide
  have hg0 : eulerGenus k3Rot = 0 := by decide
  have hreach : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s((0 : Fin 3), 1)}).Reachable 0 1 := by
    have h02 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s((0 : Fin 3), 1)}).Adj 0 2 := by decide
    have h21 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s((0 : Fin 3), 1)}).Adj 2 1 := by decide
    exact h02.reachable.trans h21.reachable
  obtain ⟨_, _, _, _, hforest⟩ :=
    euler_poincare_and_deleteEdge_laws (deleteEdgeRot k3Rot h01)
  rcases hlaw with ⟨hE', hg_le, ⟨hnr, -⟩ | ⟨-, hC', ⟨hF', hg'⟩ | ⟨-, hg'⟩⟩⟩
  · exact absurd hreach hnr
  · have hfor := hforest (by rw [Fintype.card_fin]; omega)
    exact ⟨hle, hev, heul, by omega, by omega, hfor.left.trans (by omega), hfor.right⟩
  · omega

example :
    let P3 := (⊤ : SimpleGraph (Fin 3)).deleteEdges {s((0 : Fin 3), 1)}
    (⊤ : SimpleGraph (Fin 3)).edgeFinset.card ≤ 3 * Fintype.card (Fin 3) - 6 ∧
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
    (∀ O ∈ dartFaceSet k3Rot, O.card = 3) ∧
    P3.edgeFinset.card ≤ 2 * Fintype.card (Fin 3) - 4 ∧
    (∃ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v ≤ 5) ∧
    (⊤ : SimpleGraph (Fin 7)).edgeFinset.card ≤ 3 * Fintype.card (Fin 7) + 6 * (1 - 1) := by
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  let P3 := (⊤ : SimpleGraph (Fin 3)).deleteEdges {s((0 : Fin 3), 1)}
  obtain ⟨hplan3, _, hdeg3, _⟩ := planar_and_genus_edge_and_degree_bounds (⊤ : SimpleGraph (Fin 3))
  obtain ⟨hE3, htri3⟩ := hplan3 k3Rot (by decide) (by decide)
  obtain ⟨hconn3, hfaces3⟩ := htri3.mp (by decide)
  obtain ⟨_, htf, _, _⟩ := planar_and_genus_edge_and_degree_bounds P3
  have hP3_plan : IsCombPlanar P3 := by
    have hle := ((euler_poincare_and_deleteEdge_laws k3Rot).right.right.right.left h01).right.left
    have hg0 : eulerGenus k3Rot = 0 := by decide
    exact ⟨deleteEdgeRot k3Rot h01, by omega⟩
  have hP3_tf : P3.CliqueFree 3 := by
    intro s hs
    have hs_eq : s = Finset.univ :=
      Finset.eq_univ_of_card s (by rw [Fintype.card_fin]; exact hs.card_eq)
    have h01_adj : P3.Adj 0 1 := hs.isClique (hs_eq ▸ Finset.mem_univ 0)
      (hs_eq ▸ Finset.mem_univ 1) (by decide)
    exact absurd h01_adj (by decide)
  obtain ⟨_, _, _, hgen7⟩ := planar_and_genus_edge_and_degree_bounds (⊤ : SimpleGraph (Fin 7))
  have hconn7 : (⊤ : SimpleGraph (Fin 7)).Connected :=
    (rotationSystem_basic_and_bridge_laws (⊤ : SimpleGraph (Fin 7))).right.left.mp (by decide)
  obtain ⟨_, _, _, _, _, _, _, _, _, hg7, _, _, _⟩ :=
    nonplanarity_and_exact_toroidal_genus_k5_k33_k7
  exact ⟨hE3, hconn3, hfaces3, htf hP3_plan (by decide) hP3_tf,
    hdeg3 ⟨k3Rot, by decide⟩ (by decide),
    hgen7 k7ToroidalRot 1 le_rfl (le_of_eq hg7) hconn7 (by decide)⟩

-- Nontrivial `|V| = 46 > 5` planar 5-coloring witness via `heawood_planar_five_colorable`.
example : grinberg46Graph.Colorable 5 :=
  heawood_planar_five_colorable grinberg46Graph
    ⟨grinberg46Rot, grinberg46_cubic_threeConnected_planar_not_hamiltonian.2.2.2.2.1⟩

example :
    ∃ Fin_set Fout_set : Finset (Finset (⊤ : SimpleGraph (Fin 3)).Dart),
      Disjoint Fin_set Fout_set ∧
      Fin_set ∪ Fout_set = dartFaceSet k3Rot ∧
      Fin_set.Nonempty ∧ Fout_set.Nonempty ∧
      (∑ O ∈ Fin_set, (O.card - 2)) = 1 ∧
      (∑ O ∈ Fout_set, (O.card - 2)) = 1 ∧
      (∑ k ∈ (dartFaceSet k3Rot).image Finset.card,
        ((k : ℤ) - 2) *
          (((Fin_set.filter fun O => O.card = k).card : ℤ) -
            ((Fout_set.filter fun O => O.card = k).card : ℤ))) = 0 := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected :=
    (rotationSystem_basic_and_bridge_laws (⊤ : SimpleGraph (Fin 3))).right.left.mp (by decide)
  let w : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
        (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0) .nil))
  have hw : w.IsHamiltonianCycle := by
    rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card]
    refine ⟨fun x => ?_, by simp⟩
    revert x; decide
  obtain ⟨Fin_set, Fout_set, hdisj, hunion, hne1, hne2, hs1, hs2, hbal⟩ :=
    grinberg_hamiltonian_face_identity k3Rot hconn (by decide) hw
  exact ⟨Fin_set, Fout_set, hdisj, hunion, hne1, hne2, by simpa using hs1, by simpa using hs2, hbal⟩

/-! ### 2. Nonplanarity of `K_5`, `K_{3,3}`, and toroidal `K_7` witnesses (all 13 conjuncts) -/

example :
    ¬ IsCombPlanar (⊤ : SimpleGraph (Fin 5)) ∧
    ¬ IsCombPlanar (completeBipartiteGraph (Fin 3) (Fin 3)) ∧
    ¬ IsCombPlanar (⊤ : SimpleGraph (Fin 7)) ∧
    eulerGenus k5ToroidalRot = 1 ∧ faceCount k5ToroidalRot = 5 ∧
    (∀ O ∈ dartFaceSet k5ToroidalRot, O.card = 4) ∧
    eulerGenus k33ToroidalRot = 1 ∧ faceCount k33ToroidalRot = 3 ∧
    (∀ O ∈ dartFaceSet k33ToroidalRot, O.card = 6) ∧
    eulerGenus k7ToroidalRot = 1 ∧ (⊤ : SimpleGraph (Fin 7)).edgeFinset.card = 21 ∧
    faceCount k7ToroidalRot = 14 ∧ (∀ O ∈ dartFaceSet k7ToroidalRot, O.card = 3) :=
  nonplanarity_and_exact_toroidal_genus_k5_k33_k7

/-! ### 3. All five Platonic spherical maps (`iff`), nonexistence, and `(V, E, F)` uniqueness -/

example :
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (R : @GraphRotationSystem (Fin n) inferInstance inferInstance G inst),
      @IsPlatonicSphericalMap (Fin n) inferInstance inferInstance 3 3 G inst R ∧
        n = 4 ∧ G.edgeFinset.card = 6 ∧ faceCount R = 4) ∧
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (R : @GraphRotationSystem (Fin n) inferInstance inferInstance G inst),
      @IsPlatonicSphericalMap (Fin n) inferInstance inferInstance 3 4 G inst R ∧
        n = 6 ∧ G.edgeFinset.card = 12 ∧ faceCount R = 8) ∧
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (R : @GraphRotationSystem (Fin n) inferInstance inferInstance G inst),
      @IsPlatonicSphericalMap (Fin n) inferInstance inferInstance 4 3 G inst R ∧
        n = 8 ∧ G.edgeFinset.card = 12 ∧ faceCount R = 6) ∧
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (R : @GraphRotationSystem (Fin n) inferInstance inferInstance G inst),
      @IsPlatonicSphericalMap (Fin n) inferInstance inferInstance 3 5 G inst R ∧
        n = 12 ∧ G.edgeFinset.card = 30 ∧ faceCount R = 20) ∧
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (R : @GraphRotationSystem (Fin n) inferInstance inferInstance G inst),
      @IsPlatonicSphericalMap (Fin n) inferInstance inferInstance 5 3 G inst R ∧
        n = 20 ∧ G.edgeFinset.card = 30 ∧ faceCount R = 12) ∧
    ¬ (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (R : @GraphRotationSystem (Fin n) inferInstance inferInstance G inst),
      @IsPlatonicSphericalMap (Fin n) inferInstance inferInstance 3 6 G inst R) ∧
    ¬ (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (R : @GraphRotationSystem (Fin n) inferInstance inferInstance G inst),
      @IsPlatonicSphericalMap (Fin n) inferInstance inferInstance 4 4 G inst R) := by
  have h33 := platonic_spherical_maps_classification_iff.{0} 3 3 (by decide) (by decide)
  have h34 := platonic_spherical_maps_classification_iff.{0} 3 4 (by decide) (by decide)
  have h43 := platonic_spherical_maps_classification_iff.{0} 4 3 (by decide) (by decide)
  have h35 := platonic_spherical_maps_classification_iff.{0} 3 5 (by decide) (by decide)
  have h53 := platonic_spherical_maps_classification_iff.{0} 5 3 (by decide) (by decide)
  have h36 := platonic_spherical_maps_classification_iff.{0} 3 6 (by decide) (by decide)
  have h44 := platonic_spherical_maps_classification_iff.{0} 4 4 (by decide) (by decide)
  obtain ⟨n1, G1, i1, R1, hm1⟩ := h33.left.mpr (by decide)
  obtain ⟨n2, G2, i2, R2, hm2⟩ := h34.left.mpr (by decide)
  obtain ⟨n3, G3, i3, R3, hm3⟩ := h43.left.mpr (by decide)
  obtain ⟨n4, G4, i4, R4, hm4⟩ := h35.left.mpr (by decide)
  obtain ⟨n5, G5, i5, R5, hm5⟩ := h53.left.mpr (by decide)
  have hu1 := h33.right G1 R1 hm1
  have hu2 := h34.right G2 R2 hm2
  have hu3 := h43.right G3 R3 hm3
  have hu4 := h35.right G4 R4 hm4
  have hu5 := h53.right G5 R5 hm5
  simp only [Fintype.card_fin] at hu1 hu2 hu3 hu4 hu5
  refine ⟨⟨n1, G1, i1, R1, hm1, by omega, by omega, by omega⟩,
    ⟨n2, G2, i2, R2, hm2, by omega, by omega, by omega⟩,
    ⟨n3, G3, i3, R3, hm3, by omega, by omega, by omega⟩,
    ⟨n4, G4, i4, R4, hm4, by omega, by omega, by omega⟩,
    ⟨n5, G5, i5, R5, hm5, by omega, by omega, by omega⟩,
    fun h => by have hm := h36.left.mp h; revert hm; decide,
    fun h => by have hm := h44.left.mp h; revert hm; decide⟩

/-! ### 4. Heawood's all-genus coloring theorem and toroidal `K_7` sharpness (all conjuncts) -/

-- Nontrivial `|V| = 46 > h` witnesses for `hgen` (`g = 1, h = 7` and `g = 2, h = 8`) and `htor`
-- (`g = 1, h = 7`) on `grinberg46Graph` (`eulerGenus = 0 ≤ 1 ≤ 2`), alongside `K_7` sharpness.
example :
    (heawoodNumber 2 ≤ 8 ↔ 6 * (8 + 1) + 12 * (2 - 1) < 8 * (8 + 1)) ∧
    heawoodNumber 2 ≤ 9 ∧
    (∃ v : Fin 46, grinberg46Graph.degree v < 7) ∧
    grinberg46Graph.Colorable 7 ∧
    (∃ v : Fin 46, grinberg46Graph.degree v < 8) ∧
    grinberg46Graph.Colorable 8 ∧
    (⊤ : SimpleGraph (Fin 7)).Colorable 7 ∧
    heawoodNumber 1 = 7 ∧ heawoodNumber 2 = 8 ∧ heawoodNumber 3 = 9 ∧
    ¬ (⊤ : SimpleGraph (Fin 7)).Colorable 6 := by
  obtain ⟨harith, hgen, htor, hH1, hH2, hH3, hK7_7, hK7_6⟩ :=
    heawood_positive_genus_colorable_and_torus_sharp.{0}
  have hg46 : eulerGenus grinberg46Rot = 0 :=
    grinberg46_cubic_threeConnected_planar_not_hamiltonian.2.2.2.2.1
  obtain ⟨hdeg1, _⟩ :=
    hgen grinberg46Graph grinberg46Rot (g := 1) (h := 7)
      (by decide) (by omega) (by rw [hH1])
  obtain ⟨hdeg2, hcol2⟩ :=
    hgen grinberg46Graph grinberg46Rot (g := 2) (h := 8)
      (by decide) (by omega) (by rw [hH2])
  exact ⟨(harith 2 8 (by decide) (by decide)).left,
    (harith 2 9 (by decide) (by decide)).right (by decide),
    hdeg1 (by decide), htor grinberg46Graph grinberg46Rot (by omega),
    hdeg2 (by decide), hcol2, hK7_7,
    hH1, hH2, hH3, hK7_6⟩

/-! ### 5. Grinberg's `46`-vertex `3`-connected cubic planar non-Hamiltonian graph (all 11) -/

example :
    grinberg46Graph.Connected ∧
    (∀ (a b u v : Fin 46), a ≠ b →
      ∀ (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b),
      (grinberg46Graph.induce {x : Fin 46 | x ≠ a ∧ x ≠ b}).Reachable
        ⟨u, ⟨hua, hub⟩⟩ ⟨v, ⟨hva, hvb⟩⟩) ∧
    (∀ v : Fin 46, grinberg46Graph.degree v = 3) ∧
    grinberg46Graph.edgeFinset.card = 69 ∧
    eulerGenus grinberg46Rot = 0 ∧
    faceCount grinberg46Rot = 25 ∧
    ((dartFaceSet grinberg46Rot).filter fun O => O.card = 5).card = 21 ∧
    ((dartFaceSet grinberg46Rot).filter fun O => O.card = 8).card = 3 ∧
    ((dartFaceSet grinberg46Rot).filter fun O => O.card = 9).card = 1 ∧
    grinberg46Graph.Colorable 5 ∧
    ¬ grinberg46Graph.IsHamiltonian :=
  grinberg46_cubic_threeConnected_planar_not_hamiltonian

/-! ### 6. Axiom guards (`#print axioms`) on all `31` public declarations -/

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.instDecidableRelCompleteBipartiteGraphAdj'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableRelCompleteBipartiteGraphAdj

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.permOrbitFinset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms permOrbitFinset

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.permOrbitCount'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms permOrbitCount

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.reachBall'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reachBall

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.compFinset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compFinset

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.graphCompCount'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms graphCompCount

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.isoCount'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isoCount

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.GraphRotationSystem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphRotationSystem

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.faceNext'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms faceNext

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.dartFaceSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dartFaceSet

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.faceCount'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms faceCount

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.eulerGenus'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eulerGenus

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.rotationSystem_basic_and_bridge_laws'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rotationSystem_basic_and_bridge_laws

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.deleteEdgeRot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms deleteEdgeRot

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.euler_poincare_and_deleteEdge_laws'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms euler_poincare_and_deleteEdge_laws

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.IsCombPlanar'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsCombPlanar

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.planar_and_genus_edge_and_degree_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms planar_and_genus_edge_and_degree_bounds

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.k5ToroidalRot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms k5ToroidalRot

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.k33ToroidalRot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms k33ToroidalRot

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.k7ToroidalRot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms k7ToroidalRot

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.nonplanarity_and_exact_toroidal_genus_k5_k33_k7'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonplanarity_and_exact_toroidal_genus_k5_k33_k7

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.IsPlatonicSphericalMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsPlatonicSphericalMap

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.platonic_spherical_maps_classification_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms platonic_spherical_maps_classification_iff

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.heawood_planar_five_colorable'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms heawood_planar_five_colorable

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.heawoodNumber'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms heawoodNumber

/--
info:
'Cslib.Combinatorics.PlanarAndRotationSystems.heawood_positive_genus_colorable_and_torus_sharp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms heawood_positive_genus_colorable_and_torus_sharp

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.grinberg_hamiltonian_face_identity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms grinberg_hamiltonian_face_identity

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.grinberg46Graph'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms grinberg46Graph

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.instDecidableRelGrinberg46GraphAdj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableRelGrinberg46GraphAdj

/--
info: 'Cslib.Combinatorics.PlanarAndRotationSystems.grinberg46Rot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms grinberg46Rot

/--
info:
'Cslib.Combinatorics.PlanarAndRotationSystems.grinberg46_cubic_threeConnected_planar_not_hamiltonian'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms grinberg46_cubic_threeConnected_planar_not_hamiltonian

end Cslib.Tests.PlanarAndRotationSystems

end
