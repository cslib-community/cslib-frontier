/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CertificateCornerSwap
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CertificateTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeEndJoin
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexJoinGenus

/-! Different-component vertex joins retain parallel occurrences, a closed loop and points. -/

set_option linter.privateModule false

namespace CslibFrontierTests.RotationVertexJoin

open Cslib.Complexity Graph.RotationSystem

private abbrev G : Graph :=
  ⟨[0, 1, 2, 3, 4, 5, 6, 6], [(0, 1), (0, 1), (2, 3), (2, 3), (4, 4)]⟩

private abbrev c : Graph.RotationCertificate := ⟨[2, 3, 0, 1, 6, 7, 4, 5, 9, 8]⟩

private noncomputable def r : Graph.RotationSystem G :=
  Graph.RotationCertificate.decode G c (by decide)

private theorem encode_r : Graph.RotationCertificate.ofRotation r = c :=
  Graph.RotationCertificate.ofRotation_decode (by decide)

private theorem genus : r.NumericalGenusZero :=
  (Graph.RotationCertificate.verifyEuler_eq_true_iff (by decide :
    Graph.RotationCertificate.verifyRotation G c = true)).mp (by decide)

private abbrev h : Graph.Dart G := (0, false)
private abbrev k : Graph.Dart G := (2, false)

-- The source has two genuinely nontrivial, distinct components, plus a loop and two points.
private theorem different : ¬ Graph.RotationCertificate.SameComponent G h.vertex k.vertex := by
  rw [← Graph.RotationCertificate.componentBool_eq_true_iff (by decide)]
  decide

example : (r.mergeVertices h k (by decide)).NumericalGenusZero :=
  numericalGenusZero_mergeVertices_of_not_sameComponent r (by decide) genus h k
    (by decide) different

-- The exact successor list is the source list with precisely the two outgoing entries swapped.
example : Graph.RotationCertificate.ofRotation (r.mergeVertices h k (by decide)) =
    ⟨[6, 3, 0, 1, 2, 7, 4, 5, 9, 8]⟩ := by
  rw [ofRotation_mergeVertices, encode_r]
  exact congrArg Graph.RotationCertificate.mk
    (by decide : (c.swapSuccessors h.index k.index).successor = [6, 3, 0, 1, 2, 7, 4, 5, 9, 8])

example : Graph.RotationCertificate.verifyGenusZero (mergeGraph h k)
    ⟨[6, 3, 0, 1, 2, 7, 4, 5, 9, 8]⟩ = true := by decide

example : (mergeGraph h k).edges = [(0, 1), (0, 1), (0, 3), (0, 3), (4, 4)] := rfl

example : (mergeGraph h k).vertices = [0, 1, 0, 3, 4, 5, 6, 6] := rfl

-- Both parallel-edge components are joined, while the loop remains separate.
example : Graph.RotationCertificate.SameComponent (mergeGraph h k)
    (mergeDartEquiv h k (1, true)).vertex (mergeDartEquiv h k (3, true)).vertex := by
  rw [← Graph.RotationCertificate.componentBool_eq_true_iff (by decide)]
  decide

example : ¬ Graph.RotationCertificate.SameComponent (mergeGraph h k)
    (mergeDartEquiv h k h).vertex (mergeDartEquiv h k (4, false)).vertex := by
  rw [← Graph.RotationCertificate.componentBool_eq_true_iff (by decide)]
  decide

example : 5 ∉ (mergeGraph h k).incidenceVertices := by decide

-- Different components are essential: opposite corners of this planar dipole share no face.
private abbrev dipole : Graph := ⟨[0, 1], [(0, 1), (0, 1), (0, 1)]⟩
private abbrev dipoleTable : Graph.RotationCertificate := ⟨[2, 5, 4, 1, 0, 3]⟩
private noncomputable def dipoleRotation : Graph.RotationSystem dipole :=
  Graph.RotationCertificate.decode dipole dipoleTable (by decide)

example : Graph.RotationCertificate.verifyGenusZero dipole dipoleTable = true := by decide

example : Graph.RotationCertificate.verifyGenusZero
    (mergeGraph (G := dipole) (0, false) (0, true))
    (Graph.RotationCertificate.ofRotation
      (dipoleRotation.mergeVertices (0, false) (0, true) (by decide))) = false := by
  rw [ofRotation_mergeVertices, dipoleRotation, Graph.RotationCertificate.ofRotation_decode]
  decide

private theorem faceFromTable (d e : Graph.Dart G)
    (he : (Graph.RotationCertificate.faceTable G c).getD d.index 0 = e.index) :
    r.faceNext d = e := by
  apply (Graph.Dart.indexEquiv G).injective
  apply Fin.ext
  exact (Graph.RotationCertificate.getD_faceTable (by decide) d).symm.trans he

-- Joining both ends retains four distinct parallel edges and the unrelated loop.
example :
    let a := r.faceNext h.reverse
    let b := r.faceNext k.reverse
    let e := mergeDartEquiv a b
    let h' := e h.reverse
    let k' := e k.reverse
    ∃ (hne : a.vertex ≠ b.vertex) (hne' : h'.vertex ≠ k'.vertex),
      ((r.mergeVertices a b hne).mergeVertices h' k' hne').NumericalGenusZero ∧
        (mergeGraph h' k').edges = [(0, 1), (0, 1), (0, 1), (0, 1), (4, 4)] := by
  obtain ⟨hne, hne', hz, _, _, _⟩ :=
    r.numericalGenusZero_mergeEdgeEnds (by decide) genus h k (by decide) (by decide) different
  refine ⟨hne, hne', hz, ?_⟩
  rw [faceFromTable h.reverse (1, false) (by decide),
    faceFromTable k.reverse (3, false) (by decide)]
  decide +kernel

-- In original dart indices, the two payload blocks occur in opposite orders at the ends
-- of the retained marker. These equalities also check the start and length of each word.
example : ∃ (H : Graph) (s : Graph.RotationSystem H) (lift : Graph.Dart H ↪ Graph.Dart G),
    s.NumericalGenusZero ∧ H.edges = [(0, 1), (0, 1), (0, 1), (4, 4)] ∧
      ∃ u, lift u = h ∧ lift u.reverse = h.reverse ∧
        (lift u).index :: ((s.sourceTail u).map lift).map Graph.Dart.index = [0, 2, 6] ∧
        (lift u.reverse).index :: ((s.sourceTail u.reverse).map lift).map Graph.Dart.index =
          [1, 7, 3] := by
  obtain ⟨H, s, lift, _, hedges, hz, _, _, _, u, hu, hv, hf, hb⟩ :=
    r.exists_numericalGenusZero_glueMarkerEdges (by decide) genus h k
      (by decide) (by decide) different
  refine ⟨H, s, lift, hz, hedges.trans (by decide +kernel), u, hu, hv, ?_, ?_⟩
  · rw [hu, hf, List.map_append, r.sourceTail_map_index (by decide),
      r.sourceTail_map_index (by decide), encode_r]
    decide
  · rw [hv, hb, List.map_append, r.sourceTail_map_index (by decide),
      r.sourceTail_map_index (by decide), encode_r]
    decide

-- Gluing three copies of a dipole keeps the indexed ends in each piece.
-- At the opposite terminal the three blocks reverse but each block keeps its order.
example :
    let index (d : Σ _ : Fin 3, Graph.Dart dipole) := 6 * d.1.val + d.2.index
    ∃ (K : Graph) (t : Graph.RotationSystem K)
      (lift : Graph.Dart K ↪ Σ _ : Fin 3, Graph.Dart dipole) (u : Graph.Dart K),
      t.NumericalGenusZero ∧ ((t.sourceTail u).map lift).map index = [2, 4, 8, 10, 14, 16] ∧
        ((t.sourceTail u.reverse).map lift).map index = [17, 15, 11, 9, 5, 3] := by
  intro index
  have hz : dipoleRotation.NumericalGenusZero :=
    (Graph.RotationCertificate.verifyEuler_eq_true_iff (by decide :
      Graph.RotationCertificate.verifyRotation dipole dipoleTable = true)).mp (by decide)
  obtain ⟨glued⟩ :=
    exists_numericalGenusZero_glueMarkerList (fun _ : Fin 3 => dipole)
      (fun _ => dipoleRotation) (fun _ => (0, false)) 0 [1, 2]
      (fun _ _ => by decide) (fun _ _ => hz) (fun _ _ => by decide) (by decide)
  have info (tag : Bool) :
      (dipoleRotation.sourceTail (0, tag)).map Graph.Dart.index =
        if tag then [5, 3] else [2, 4] := by
    rw [dipoleRotation.sourceTail_map_index (by decide), dipoleRotation,
      Graph.RotationCertificate.ofRotation_decode]
    cases tag <;> decide
  have block (i : Fin 3) (tag : Bool) :
      ((dipoleRotation.sourceTail (0, tag)).map (Sigma.mk i)).map index =
        (if tag then [5, 3] else [2, 4]).map (fun j => 6 * i.val + j) := by
    rw [← info, List.map_map, List.map_map]; rfl
  refine ⟨glued.graph, glued.rotation, glued.liftDart, glued.rootDart, glued.genusZero, ?_, ?_⟩
  · rw [glued.tail_forward]
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_append, block]; decide
  · rw [glued.tail_reverse, show ([0, 1, 2] : List (Fin 3)).reverse = [2, 1, 0] by decide]
    change (([2, 1, 0] : List (Fin 3)).flatMap (fun i =>
      (dipoleRotation.sourceTail (0, true)).map (Sigma.mk i))).map index = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_append, block]; decide

end CslibFrontierTests.RotationVertexJoin
