/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

-- upstream: candidate

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.DisjointGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeEndJoin
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexJoinGenus

/-! Exact disjoint blocks include sparse names, loops, repeated declarations and empty blocks. -/

namespace CslibFrontierTests.RotationDisjoint

open Cslib.Complexity Graph.RotationSystem

private abbrev G : Graph := ⟨[1000, 100000, 7, 9, 9], [(1000, 100000), (7, 7)]⟩
private abbrev c : Graph.RotationCertificate := ⟨[0, 1, 3, 2]⟩
private noncomputable def r : Graph.RotationSystem G :=
  Graph.RotationCertificate.decode G c (by decide)

private theorem genus : r.NumericalGenusZero :=
  (Graph.RotationCertificate.verifyEuler_eq_true_iff (by decide :
    Graph.RotationCertificate.verifyRotation G c = true)).mp (by decide)

-- Two copies with equal old names occupy disjoint parity-tagged blocks, without deduplication.
example : (G.disjointUnion G).vertices =
    [2000, 200000, 14, 18, 18, 2001, 200001, 15, 19, 19] := rfl

example : (G.disjointUnion G).edges =
    [(2000, 200000), (14, 14), (2001, 200001), (15, 15)] := rfl

example : Graph.RotationCertificate.ofRotation (r.disjointUnion r) =
    ⟨[0, 1, 3, 2, 4, 5, 7, 6]⟩ := by decide +kernel

example : (r.disjointUnion r).NumericalGenusZero :=
  numericalGenusZero_disjointUnion r r (by decide) (by decide) genus genus

example : Graph.RotationCertificate.verifyGenusZero (G.disjointUnion G)
    ⟨[0, 1, 3, 2, 4, 5, 7, 6]⟩ = true := by decide

-- The same loop end is carried to its own occurrence in each tagged copy.
example :
    (r.disjointUnion r).sourceTail (Graph.disjointDartEquiv G G (.inl (1, false))) =
      [Graph.disjointDartEquiv G G (.inl (1, true))] ∧
    (r.disjointUnion r).sourceTail (Graph.disjointDartEquiv G G (.inr (1, false))) =
      [Graph.disjointDartEquiv G G (.inr (1, true))] := by
  have indexInjective : Function.Injective (Graph.Dart.index (G := G)) :=
    fun _ _ h => (Graph.Dart.indexEquiv G).injective (Fin.ext h)
  have tail : r.sourceTail (1, false) = [(1, true)] := by
    apply List.map_injective_iff.mpr indexInjective
    rw [r.sourceTail_map_index (by decide), show Graph.RotationCertificate.ofRotation r = c by
      decide +kernel]
    decide
  rw [r.sourceTail_disjointUnion_inl, r.sourceTail_disjointUnion_inr, tail]
  exact ⟨rfl, rfl⟩

private abbrev h : Graph.Dart (G.disjointUnion G) :=
  Graph.disjointDartEquiv G G (Sum.inl (0, false))
private abbrev k : Graph.Dart (G.disjointUnion G) :=
  Graph.disjointDartEquiv G G (Sum.inr (0, false))

private theorem different : ¬ Graph.RotationCertificate.SameComponent
    (G.disjointUnion G) h.vertex k.vertex := by
  rw [sameComponent_disjointUnion_iff (by decide) (by decide)]
  exact not_false

-- The join's different-component premise is derived from the actual disjoint coordinates.
example : ((r.disjointUnion r).mergeVertices h k (by decide)).NumericalGenusZero :=
  numericalGenusZero_mergeVertices_of_not_sameComponent _
    (Graph.endpoints_declared_disjointUnion G G (by decide) (by decide))
    (numericalGenusZero_disjointUnion r r (by decide) (by decide) genus genus)
    h k (by decide) different

example : Graph.RotationCertificate.ofRotation
    ((r.disjointUnion r).mergeVertices h k (by decide)) =
      ⟨[4, 1, 3, 2, 0, 5, 7, 6]⟩ := by decide +kernel

example : Graph.RotationCertificate.verifyGenusZero (mergeGraph h k)
    ⟨[4, 1, 3, 2, 0, 5, 7, 6]⟩ = true := by decide

-- The two copies of the loop have the same old vertex label. Joining the bridge markers
-- keeps those interior vertices distinct and preserves the successor on the right loop.
-- The third piece has a loop marker and is excluded from the selected list.
example : ∃ (K : Graph) (t : Graph.RotationSystem K)
    (lift : Graph.Dart K ↪ Σ _ : Fin 3, Graph.Dart G),
    t.NumericalGenusZero ∧ (⟨1, (0, false)⟩ : Σ _ : Fin 3, Graph.Dart G) ∉ Set.range lift ∧
      ∃ d e : Graph.Dart K, lift d = ⟨1, (1, false)⟩ ∧ lift e = ⟨0, (1, false)⟩ ∧
        d.vertex ≠ e.vertex ∧ lift (t.rotate d) = ⟨1, (1, true)⟩ := by
  let marker (i : Fin 3) : Graph.Dart G := if i = 2 then (1, false) else (0, false)
  have chosen : ∀ i : Fin 3, i ∈ ([0, 1] : List (Fin 3)) →
      (marker i).vertex ≠ (marker i).reverse.vertex := by decide
  obtain ⟨glued⟩ := exists_numericalGenusZero_glueMarkerList (fun _ : Fin 3 => G) (fun _ => r)
    marker 0 [1] (fun _ _ => by decide) (fun _ _ => genus) chosen (by decide)
  obtain ⟨d, hd⟩ := (glued.mem_range_liftDart ⟨1, (1, false)⟩).mpr (by decide)
  obtain ⟨e, he⟩ := (glued.mem_range_liftDart ⟨0, (1, false)⟩).mpr (by decide)
  have hf : d.vertex ≠ glued.rootDart.vertex := fun h => by
    have hsame := (glued.vertex_at_terminals d).1.mp h
    rw [hd] at hsame
    exact (by decide : (7 : ℕ) ≠ 1000) hsame
  have hb : d.vertex ≠ glued.rootDart.reverse.vertex := fun h => by
    have hsame := (glued.vertex_at_terminals d).2.mp h
    rw [hd] at hsame
    exact (by decide : (7 : ℕ) ≠ 100000) hsame
  have hne : d.vertex ≠ e.vertex := fun h => by
    have hsame := (glued.vertex_interior d e hf hb).mp h
    rw [hd, he] at hsame
    exact (by decide : (1 : Fin 3) ≠ 0) (congrArg Prod.fst hsame)
  have hstep := glued.rotate_interior d hf hb
  rw [hd] at hstep
  have loop : r.rotate (1, false) = (1, true) := by decide +kernel
  refine ⟨glued.graph, glued.rotation, glued.liftDart, glued.genusZero, ?_, d, e, hd, he, hne, ?_⟩
  · intro hm
    exact ((glued.mem_range_liftDart _).mp hm).2 (by decide) |>.1 rfl
  · simpa only [loop] using hstep

private def emptyRotation : Graph.RotationSystem (⟨[99, 99], []⟩ : Graph) where
  rotate := Equiv.refl _
  sameCycle_iff d := Fin.elim0 d.1

private theorem emptyGenus : emptyRotation.NumericalGenusZero := by
  apply (emptyRotation.numericalGenusZero_iff_component_cards (by decide)).mpr
  intro d
  exact Fin.elim0 d.1

example : (emptyRotation.disjointUnion r).NumericalGenusZero :=
  numericalGenusZero_disjointUnion _ _ (by decide) (by decide) emptyGenus genus

example : Graph.RotationCertificate.ofRotation (emptyRotation.disjointUnion r) =
    ⟨[0, 1, 3, 2]⟩ := by decide +kernel

example : (r.disjointUnion emptyRotation).NumericalGenusZero :=
  numericalGenusZero_disjointUnion _ _ (by decide) (by decide) genus emptyGenus

end CslibFrontierTests.RotationDisjoint
