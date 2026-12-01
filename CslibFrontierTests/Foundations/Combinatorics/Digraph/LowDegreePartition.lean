/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/
module

public import CslibFrontier.Foundations.Combinatorics.Digraph.LowDegreePartition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for low-degree layered DAG partitioning

Kernel-checked witnesses exercising
`CslibFrontier.Foundations.Combinatorics.Digraph.LowDegreePartition`:

* `skipDAG` (`s = 6, d = 2, d' = 2, b = 2`): a long edge `(0, 5)` produces four intermediate cable
  subdivision vertices, explicit cable blocks across layers `1..4`, a length-5 path in
  `cableLayeredDigraph`, tight quotient in-degree `2`, and applications of
  `exists_lowDegree_dag_partition_two` and `IsSubdivision.transGen_lift`.
* `laneDAG` (`s = 6, d = 2, d' = 3, b = 2`): four long edges into block `B_2 = {4, 5}` populate
  both parallel cable lanes `ℓ = 0` and `ℓ = 1`, each at capacity `b = 2`.
* `cableNumLayers` rounding boundary (`s = 2, d = 2, d' = 2, b = 3`), naive interval quotient,
  and a negative acyclicity witness on a 2-cycle.
-/

public section

namespace Cslib.Tests.LowDegreePartition

open Cslib.Digraph

/-! ### 1. Cable with intermediate vertices (`d = 2, d' = 2, b = 2`) -/

/-- Six-vertex topologically ordered DAG with spine `0 → 1 → 2 → 3 → 4 → 5` and long edges
`0 → 3`, `0 → 5`, `1 → 4`. Maximum in-degree is `2`. -/
abbrev skipDAG : Digraph (Fin 6) where
  Adj u v :=
    (u.val + 1 = v.val) ∨
    (u = 0 ∧ v = 3) ∨
    (u = 0 ∧ v = 5) ∨
    (u = 1 ∧ v = 4)

instance : DecidableRel skipDAG.Adj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private theorem skipDAG_top : ∀ u v : Fin 6, skipDAG.Adj u v → u < v := by
  intro u v h
  fin_cases u <;> fin_cases v <;> simp_all

private theorem skipDAG_acyclic : Relation.Acyclic skipDAG.Adj :=
  Relation.acyclic_of_rank (f := Fin.val) fun u v h ↦ skipDAG_top u v h

private theorem skipDAG_inDegree_le : ∀ v : Fin 6, skipDAG.inDegree v ≤ 2 := by
  intro v
  rw [← Digraph.card_inNeighbors]
  fin_cases v
  · have h : skipDAG.inNeighbors 0 = ∅ := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : skipDAG.inNeighbors 1 = {0} := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : skipDAG.inNeighbors 2 = {1} := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : skipDAG.inNeighbors 3 = {0, 2} := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : skipDAG.inNeighbors 4 = {1, 3} := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : skipDAG.inNeighbors 5 = {0, 4} := by ext u; fin_cases u <;> simp
    simp [h]

private theorem skipDAG_adj_0_5 : skipDAG.Adj 0 5 := by
  simp

private theorem skipDAG_cableLen_0_5 : cableLen skipDAG 1 0 5 = 4 := by
  simp [cableLen]

/-- The four intermediate vertices on the subdivided edge `(0, 5)` in `cableSubdivision skipDAG 1`
form a length-5 directed chain `orig 0 → sub 4 → sub 3 → sub 2 → sub 1 → orig 5` mapped into
strictly increasing layers `0, 1, 2, 3, 4, 5` of `cableLayeredDigraph`. -/
example :
    let G' := cableSubdivision skipDAG (initBlockSize 2 2 2)
    let P := cablePartition skipDAG 2 2 2 (by decide) skipDAG_inDegree_le (by decide)
    let L := cableLayeredDigraph skipDAG 2 2 2 (by decide) skipDAG_top skipDAG_inDegree_le
      (by decide)
    ∃ (p : L.Path (.init ⟨0, by decide⟩) (.init ⟨5, by decide⟩)),
      p.length = 5 ∧
      (∀ B, (Finset.univ.filter fun x ↦ P x = B).card ≤ 2) ∧
      (quotientDigraph G' P).inDegree (.init ⟨5, by decide⟩) = 2 := by
  let b₀ := initBlockSize 2 2 2
  let G' := cableSubdivision skipDAG b₀
  let P := cablePartition skipDAG 2 2 2 (by decide) skipDAG_inDegree_le (by decide)
  let L := cableLayeredDigraph skipDAG 2 2 2 (by decide) skipDAG_top skipDAG_inDegree_le (by decide)
  have hlen : cableLen skipDAG b₀ 0 5 = 4 := skipDAG_cableLen_0_5
  let v0 : MultiSubVertex skipDAG (cableLen skipDAG b₀) := .orig 0
  let v4 : MultiSubVertex skipDAG (cableLen skipDAG b₀) :=
    .sub 0 5 skipDAG_adj_0_5 4 (by decide) (by rw [hlen])
  let v3 : MultiSubVertex skipDAG (cableLen skipDAG b₀) :=
    .sub 0 5 skipDAG_adj_0_5 3 (by decide) (by rw [hlen]; decide)
  let v2 : MultiSubVertex skipDAG (cableLen skipDAG b₀) :=
    .sub 0 5 skipDAG_adj_0_5 2 (by decide) (by rw [hlen]; decide)
  let v1 : MultiSubVertex skipDAG (cableLen skipDAG b₀) :=
    .sub 0 5 skipDAG_adj_0_5 1 (by decide) (by rw [hlen]; decide)
  let v5 : MultiSubVertex skipDAG (cableLen skipDAG b₀) := .orig 5
  have hr05 : inEdgeRank skipDAG 0 5 = 0 := by
    simp [inEdgeRank]
  have hP0 : P v0 = .init ⟨0, by decide⟩ := rfl
  have hP4 : P v4 = .cable ⟨5, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩ := by
    simp [P, v4, cablePartition, initBlockSize, hr05]
  have hP3 : P v3 = .cable ⟨5, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ := by
    simp [P, v3, cablePartition, initBlockSize, hr05]
  have hP2 : P v2 = .cable ⟨5, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ := by
    simp [P, v2, cablePartition, initBlockSize, hr05]
  have hP1 : P v1 = .cable ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ := by
    simp [P, v1, cablePartition, initBlockSize, hr05]
  have hP5 : P v5 = .init ⟨5, by decide⟩ := rfl
  have he04 : L.Adj (.init ⟨0, by decide⟩) (.cable ⟨5, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩) :=
    ⟨by simp, v0, v4, hP0, hP4, ⟨rfl, hlen.symm⟩⟩
  have he43 : L.Adj (.cable ⟨5, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩)
      (.cable ⟨5, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩) :=
    ⟨by simp, v4, v3, hP4, hP3, ⟨rfl, rfl, rfl⟩⟩
  have he32 : L.Adj (.cable ⟨5, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩)
      (.cable ⟨5, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩) :=
    ⟨by simp, v3, v2, hP3, hP2, ⟨rfl, rfl, rfl⟩⟩
  have he21 : L.Adj (.cable ⟨5, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩)
      (.cable ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩) :=
    ⟨by simp, v2, v1, hP2, hP1, ⟨rfl, rfl, rfl⟩⟩
  have he15 : L.Adj (.cable ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩) (.init ⟨5, by decide⟩) :=
    ⟨by simp, v1, v5, hP1, hP5, ⟨rfl, rfl⟩⟩
  let p : L.Path (.init ⟨0, by decide⟩) (.init ⟨5, by decide⟩) :=
    ((((Cslib.LayeredDigraph.Path.ofAdj he04).comp (.ofAdj he43)).comp (.ofAdj he32)).comp
      (.ofAdj he21)).comp (.ofAdj he15)
  have hlen_p : p.length = 5 := by
    have := p.layer_end
    simpa [L, cableLayeredDigraph, cableBlockLayer] using this.symm
  have hindeg_le : (quotientDigraph G' P).inDegree (.init ⟨5, by decide⟩) ≤ 2 :=
    inDegree_cableQuotient_le skipDAG (by decide) skipDAG_top skipDAG_inDegree_le (by decide) _
  have h45_orig : G'.Adj (.orig 4) (.orig 5) := by
    refine ⟨by simp, ?_⟩
    simp [cableLen, b₀, initBlockSize]
  have he45 : (quotientDigraph G' P).Adj (.init ⟨4, by decide⟩) (.init ⟨5, by decide⟩) :=
    ⟨by simp, .orig 4, .orig 5, rfl, rfl, h45_orig⟩
  have hpair_sub :
      ({.init ⟨4, by decide⟩, .cable ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩} :
        Finset (CableBlock (cableNumLayers 6 2 2 2) 2)) ⊆
        (quotientDigraph G' P).inNeighbors (.init ⟨5, by decide⟩) := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact Digraph.mem_inNeighbors.mpr he45
    · exact Digraph.mem_inNeighbors.mpr he15
  have hindeg_ge : 2 ≤ (quotientDigraph G' P).inDegree (.init ⟨5, by decide⟩) := by
    rw [← Digraph.card_inNeighbors]
    have h2 : ({.init ⟨4, by decide⟩, .cable ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩} :
        Finset (CableBlock (cableNumLayers 6 2 2 2) 2)).card = 2 :=
      Finset.card_pair (by simp)
    exact h2.symm.le.trans (Finset.card_le_card hpair_sub)
  exact ⟨p, hlen_p,
    card_cablePartition_fiber_le skipDAG (by decide) skipDAG_inDegree_le (by decide) (by decide),
    le_antisymm hindeg_le hindeg_ge⟩

/-- `IsSubdivision.transGen_lift` lifts edge `(0, 5)` of `skipDAG` to a directed path in
`cableSubdivision skipDAG 1`. -/
example :
    Relation.TransGen (cableSubdivision skipDAG 1).Adj
      (multiSubEmbed skipDAG (cableLen skipDAG 1) 0)
      (multiSubEmbed skipDAG (cableLen skipDAG 1) 5) :=
  (isSubdivision_cableSubdivision skipDAG 1).transGen_lift skipDAG_adj_0_5

/-- Exercise `exists_lowDegree_dag_partition_two` directly on `skipDAG`. -/
example :
    ∃ (V' Q : Type) (_ : Fintype V') (_ : Fintype Q) (_ : DecidableEq Q)
      (G' : Digraph V') (_ : DecidableRel G'.Adj) (ι : Fin 6 ↪ V') (P : V' → Q)
      (L : Cslib.LayeredDigraph Q),
      IsSubdivision skipDAG G' ι ∧
      L.toDigraph = quotientDigraph G' P ∧
      (∀ q : Q, (Finset.univ.filter fun x : V' ↦ P x = q).card ≤ 2) ∧
      (∀ q : Q, (quotientDigraph G' P).inDegree q ≤ 2) ∧
      (∀ (a c : Q) (p : L.Path a c), p.length < 6) :=
  exists_lowDegree_dag_partition_two skipDAG skipDAG_acyclic (d := 2) (b := 2)
    (by decide) skipDAG_inDegree_le (by decide)

/-! ### 2. Multi-lane cable splitting (`d = 2, d' = 3, b = 2`) -/

/-- Six-vertex DAG with four long edges from `B_0 = {0, 1}` into `B_2 = {4, 5}`, skipping
`B_1 = {2, 3}`. With `d = 2, d' = 3, b = 2`, we have `b₀ = 2` and `d' - 1 = 2` cable lanes. -/
abbrev laneDAG : Digraph (Fin 6) where
  Adj u v := (u = 0 ∨ u = 1) ∧ (v = 4 ∨ v = 5)

instance : DecidableRel laneDAG.Adj := fun _ _ ↦
  inferInstanceAs (Decidable ((_ ∨ _) ∧ (_ ∨ _)))

private theorem laneDAG_inDegree_le : ∀ v : Fin 6, laneDAG.inDegree v ≤ 2 := by
  intro v
  rw [← Digraph.card_inNeighbors]
  fin_cases v
  · have h : laneDAG.inNeighbors 0 = ∅ := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : laneDAG.inNeighbors 1 = ∅ := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : laneDAG.inNeighbors 2 = ∅ := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : laneDAG.inNeighbors 3 = ∅ := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : laneDAG.inNeighbors 4 = {0, 1} := by ext u; fin_cases u <;> simp
    simp [h]
  · have h : laneDAG.inNeighbors 5 = {0, 1} := by ext u; fin_cases u <;> simp
    simp [h]

/-- All four subdivided edges `(0, 4), (1, 4), (0, 5), (1, 5)` occupy both cable lanes `ℓ = 0`
and `ℓ = 1` of `B_{2, 1}^ℓ`, with exact cardinality `2 = b` in each lane. -/
example :
    let P := cablePartition laneDAG 2 3 2 (by decide) laneDAG_inDegree_le (by decide)
    (Finset.univ.filter fun x ↦
      P x = .cable ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩).card = 2 ∧
    (Finset.univ.filter fun x ↦
      P x = .cable ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩).card = 2 := by
  let b₀ := initBlockSize 2 3 2
  let P := cablePartition laneDAG 2 3 2 (by decide) laneDAG_inDegree_le (by decide)
  have h04 : laneDAG.Adj 0 4 := by simp
  have h14 : laneDAG.Adj 1 4 := by simp
  have h05 : laneDAG.Adj 0 5 := by simp
  have h15 : laneDAG.Adj 1 5 := by simp
  have hl04 : cableLen laneDAG b₀ 0 4 = 1 := by simp [cableLen, b₀, initBlockSize]
  have hl14 : cableLen laneDAG b₀ 1 4 = 1 := by simp [cableLen, b₀, initBlockSize]
  have hl05 : cableLen laneDAG b₀ 0 5 = 1 := by simp [cableLen, b₀, initBlockSize]
  have hl15 : cableLen laneDAG b₀ 1 5 = 1 := by simp [cableLen, b₀, initBlockSize]
  let x04 : MultiSubVertex laneDAG (cableLen laneDAG b₀) := .sub 0 4 h04 1 le_rfl (by rw [hl04])
  let x14 : MultiSubVertex laneDAG (cableLen laneDAG b₀) := .sub 1 4 h14 1 le_rfl (by rw [hl14])
  let x05 : MultiSubVertex laneDAG (cableLen laneDAG b₀) := .sub 0 5 h05 1 le_rfl (by rw [hl05])
  let x15 : MultiSubVertex laneDAG (cableLen laneDAG b₀) := .sub 1 5 h15 1 le_rfl (by rw [hl15])
  have hr04 : inEdgeRank laneDAG 0 4 = 0 := by
    change ((laneDAG.inNeighbors 4).filter fun w ↦ w < 0).card = 0
    simp
  have hr14 : inEdgeRank laneDAG 1 4 = 1 := by
    change ((laneDAG.inNeighbors 4).filter fun w ↦ w < 1).card = 1
    have hsing : (laneDAG.inNeighbors 4).filter (fun w ↦ w < 1) = {0} := by
      ext w; fin_cases w <;> simp
    simp [hsing]
  have hr05 : inEdgeRank laneDAG 0 5 = 0 := by
    change ((laneDAG.inNeighbors 5).filter fun w ↦ w < 0).card = 0
    simp
  have hr15 : inEdgeRank laneDAG 1 5 = 1 := by
    change ((laneDAG.inNeighbors 5).filter fun w ↦ w < 1).card = 1
    have hsing : (laneDAG.inNeighbors 5).filter (fun w ↦ w < 1) = {0} := by
      ext w; fin_cases w <;> simp
    simp [hsing]
  have hP04 : P x04 = .cable ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ := by
    simp [P, x04, cablePartition, initBlockSize, hr04]
  have hP14 : P x14 = .cable ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ := by
    simp [P, x14, cablePartition, initBlockSize, hr14]
  have hP05 : P x05 = .cable ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ := by
    simp [P, x05, cablePartition, initBlockSize, hr05]
  have hP15 : P x15 = .cable ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ := by
    simp [P, x15, cablePartition, initBlockSize, hr15]
  have hle := card_cablePartition_fiber_le laneDAG (by decide) laneDAG_inDegree_le
    (d' := 3) (b := 2) (by decide) (by decide)
  constructor
  · have hsub : ({x04, x14} : Finset _) ⊆
        Finset.univ.filter fun x ↦ P x = .cable ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP04⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP14⟩
    have hne : x04 ≠ x14 := by
      intro h
      dsimp only [x04, x14] at h
      have := (MultiSubVertex.sub.injEq ..).mp h
      exact absurd this.1 (by decide)
    exact le_antisymm (hle _) ((Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub))
  · have hsub : ({x05, x15} : Finset _) ⊆
        Finset.univ.filter fun x ↦ P x = .cable ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP05⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP15⟩
    have hne : x05 ≠ x15 := by
      intro h
      dsimp only [x05, x15] at h
      have := (MultiSubVertex.sub.injEq ..).mp h
      exact absurd this.1 (by decide)
    exact le_antisymm (hle _) ((Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub))

/-! ### 3. Layer-count rounding boundary, naive quotient, and non-DAG witness -/

/-- Non-divisible rounding boundary (`s = 2, d = 2, d' = 2, b = 3`): `b₀ = ⌊3 / 2⌋ = 1`, so
`cableNumLayers = 2` exceeds the unrounded rational `(d / (d' - 1)) * (s / b) = 4 / 3`, while
satisfying the general bound `≤ 2 * d * s / ((d' - 1) * b) + 1 = 3` from `cableNumLayers_bounds`. -/
example :
    cableNumLayers 2 2 2 3 = 2 ∧
    ((2 : ℚ) / (2 - 1 : ℚ)) * ((2 : ℚ) / (3 : ℚ)) < (cableNumLayers 2 2 2 3 : ℚ) ∧
    cableNumLayers 2 2 2 3 ≤ 2 * 2 * 2 / ((2 - 1) * 3) + 1 := by
  refine ⟨rfl, ?_, (cableNumLayers_bounds (s := 2) (d := 2) (d' := 2) (b := 3)
    (by decide) (by decide)).1⟩
  change ((2 : ℚ) / (2 - 1 : ℚ)) * ((2 : ℚ) / (3 : ℚ)) < (2 : ℚ)
  norm_num

/-- Exact divisibility case of `cableNumLayers_bounds` (`s = 6, d = 2, d' = 3, b = 2`). -/
example :
    (cableNumLayers 6 2 3 2 : ℚ) = ((2 : ℚ) / (3 - 1 : ℚ)) * ((6 : ℚ) / (2 : ℚ)) :=
  (cableNumLayers_bounds (s := 6) (d := 2) (d' := 3) (b := 2) (by decide) (by decide)).2.2
    (by decide) (by decide)

/-- Naive interval quotient on `skipDAG` with block size `2`. -/
example :
    (∀ p q, (quotientDigraph skipDAG (naiveBlockPartition 6 2 (by decide))).Adj p q → p < q) ∧
    ∀ q, (quotientDigraph skipDAG (naiveBlockPartition 6 2 (by decide))).inDegree q ≤ 4 :=
  naiveQuotient_dag_and_inDegree_le (by decide) skipDAG skipDAG_top skipDAG_inDegree_le

/-- Negative acyclicity witness: a directed 2-cycle on `Fin 2` is not acyclic. -/
example : ¬ Relation.Acyclic ({ Adj := fun u v : Fin 2 ↦ u ≠ v } : Digraph (Fin 2)).Adj := by
  intro h
  have h01 : ({ Adj := fun u v : Fin 2 ↦ u ≠ v } : Digraph (Fin 2)).Adj 0 1 := by decide
  have h10 : ({ Adj := fun u v : Fin 2 ↦ u ≠ v } : Digraph (Fin 2)).Adj 1 0 := by decide
  exact h.irrefl 0 (Relation.TransGen.tail (Relation.TransGen.single h01) h10)

end Cslib.Tests.LowDegreePartition
