/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.CompressionBlocks
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import CslibFrontier.Tactic.LRATTauto

/-!
# Compressions of multigraphs

Laying out a multigraph of bounded degree reduces to laying out a smaller multigraph, its
*quotient* by a compression. Fix a budget `d`, at least the maximum degree. Partition the
vertices into *blocks*, each listing its vertices in order, starting from single vertices. Two
distinct blocks joined by an edge may be *merged* when at most `d` edges leave their union; the
merged block lists the longer block first. A `Compression` records the invariants of this
process:

* at most `d` edges leave a block;
* at most `d log₂ |B|` edges leave a proper prefix of a block `B`. A proper prefix of a merged
  block is a proper prefix of its first part, or all of its first part followed by a proper
  prefix of its second part, which has at most half as many vertices;
* there are at least as many blocks and edges inside blocks as vertices, since a merge loses
  one block and moves at least one edge inside.

Each merge loses a block, so merging ends in a *saturated* compression, to which no merge
applies (`Compression.exists_saturated`).

The *quotient* of a compression is the multigraph whose vertices are the blocks and whose edges
are the edges of the original multigraph between distinct blocks. By the counting invariant its
cycle rank is at most that of the original multigraph (`Compression.card_add_card_external_le`).
A layout of the quotient *expands* to a layout of the original multigraph, block by block and
each block in its own order; the frontiers of the expanded layout exceed those of the layout of
the quotient by at most `d log₂ |V|` edges (`Compression.exists_width_le`).

## Main definitions

* `Cslib.Circuits.Frontier.Multigraph.Compression`: a partition into ordered blocks, with the
  invariants of merging.
* `Cslib.Circuits.Frontier.Multigraph.Compression.Saturated`: no merge applies.
* `CompressionBlocks.blockOf` and `CompressionBlocks.quotient`: the block of a vertex and
  the quotient multigraph on the blocks, shared with weight-capped compression.

## Main results

* `Cslib.Circuits.Frontier.Multigraph.Compression.exists_saturated`: merging terminates.
* `Cslib.Circuits.Frontier.Multigraph.Compression.card_add_card_external_le`: the cycle rank of
  the quotient is at most that of the multigraph.
* `Cslib.Circuits.Frontier.Multigraph.Compression.exists_width_le`: expanding a layout of the
  quotient.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.Multigraph

open Set

variable {V E : Type*}

/-- A *compression* of `G` with budget `d`: a partition of its vertices into *blocks*, each
listing its vertices in order, with the invariants maintained by merging. A block `B` is
identified with its vertex set `{v | v ∈ B}`. -/
structure Compression (G : Multigraph V E) (d : ℕ) extends CompressionBlocks G d where
  /-- At most `d log₂ |B|` edges leave a proper prefix of a block `B`. -/
  ncard_edgeCut_take_le : ∀ B ∈ blocks, ∀ k < B.length,
    (G.edgeCut {v | v ∈ B.take k}).ncard ≤ d * Nat.log 2 B.length
  /-- There are at least as many blocks and edges inside blocks as vertices. -/
  card_le : Nat.card V ≤ blocks.card + {e | ∃ B ∈ blocks, G.src e ∈ B ∧ G.tgt e ∈ B}.ncard

namespace Compression

open CompressionBlocks

variable {G : Multigraph V E} {d : ℕ}

/-! ### Merging -/

/-- The compression into single vertices. -/
def singletons [Fintype V] [DecidableEq V] [Finite E] (hG : G.MaxDegreeLE d) :
    Compression G d where
  toCompressionBlocks := CompressionBlocks.singletons hG
  ncard_edgeCut_take_le := by simp [CompressionBlocks.blocks_singletons]
  card_le := by
    rw [CompressionBlocks.blocks_singletons,
      Finset.card_image_of_injective _ List.singleton_injective, Finset.card_univ,
      Nat.card_eq_fintype_card]
    exact Nat.le_add_right _ _

@[simp]
theorem blocks_singletons [Fintype V] [DecidableEq V] [Finite E] (hG : G.MaxDegreeLE d) :
    (singletons hG).blocks = Finset.univ.image fun v => [v] :=
  CompressionBlocks.blocks_singletons hG

variable (c : Compression G d)

theorem ncard_internal_add_join_le [DecidableEq V] [Finite E] {B B' : List V}
    (hB : B ∈ c.blocks) (hB' : B' ∈ c.blocks) (hne : B ≠ B') :
    {e | ∃ D ∈ c.blocks, G.src e ∈ D ∧ G.tgt e ∈ D}.ncard +
        (G.edgeCut {v | v ∈ B} ∩ G.edgeCut {v | v ∈ B'}).ncard ≤
      {e | ∃ D ∈ insert (B ++ B') ((c.blocks.erase B).erase B'),
        G.src e ∈ D ∧ G.tgt e ∈ D}.ncard := by
  have hd (v : V) (hv : v ∈ B) : v ∉ B' := fun hv' => hne (c.eq_of_mem B hB B' hB' v hv hv')
  have hsub : {e | ∃ D ∈ c.blocks, G.src e ∈ D ∧ G.tgt e ∈ D} ∪
      (G.edgeCut {v | v ∈ B} ∩ G.edgeCut {v | v ∈ B'}) ⊆
      {e | ∃ D ∈ insert (B ++ B') ((c.blocks.erase B).erase B'), G.src e ∈ D ∧ G.tgt e ∈ D} := by
    rintro e (⟨C, hC, hs, ht⟩ | ⟨h₁, h₂⟩)
    · obtain ⟨D, hD, hCD⟩ := c.exists_mergedBlock_superset hB hB' hC
      exact ⟨D, hD, hCD _ hs, hCD _ ht⟩
    · refine ⟨B ++ B', Finset.mem_insert_self _ _, ?_⟩
      simp only [mem_edgeCut, mem_ofPred_eq] at h₁ h₂
      simp only [List.mem_append]
      lrat_tauto [hd (G.src e), hd (G.tgt e)]
  have hdisj : Disjoint {e | ∃ D ∈ c.blocks, G.src e ∈ D ∧ G.tgt e ∈ D}
      (G.edgeCut {v | v ∈ B} ∩ G.edgeCut {v | v ∈ B'}) := by
    refine disjoint_left.2 ?_
    rintro e ⟨D, hD, hs, ht⟩ ⟨h₁, h₂⟩
    have key (C : List V) (hC : C ∈ c.blocks) (h : e ∈ G.edgeCut {v | v ∈ C}) : D = C := by
      simp only [mem_edgeCut, mem_ofPred_eq] at h
      by_cases hs' : G.src e ∈ C
      · exact c.eq_of_mem D hD C hC _ hs hs'
      · exact c.eq_of_mem D hD C hC _ ht (by tauto)
    exact hne ((key B hB h₁).symm.trans (key B' hB' h₂))
  exact (ncard_union_eq hdisj).symm.trans_le (ncard_le_ncard hsub)

/-- **Ordered merge.** Replace two distinct blocks `B` and `B'` joined by an edge (with
`B'.length ≤ B.length` and at most `d` edges leaving their union) by `B ++ B'`. -/
def merge [DecidableEq V] [Finite E] {B B' : List V} (hB : B ∈ c.blocks) (hB' : B' ∈ c.blocks)
    (hne : B ≠ B') (hlen : B'.length ≤ B.length)
    (hjoin : (G.edgeCut {v | v ∈ B} ∩ G.edgeCut {v | v ∈ B'}).Nonempty)
    (hcut : (G.edgeCut ({v | v ∈ B} ∪ {v | v ∈ B'})).ncard ≤ d) : Compression G d := by
  have hmem {C : List V} : C ∈ insert (B ++ B') ((c.blocks.erase B).erase B') ↔
      C = B ++ B' ∨ (C ≠ B' ∧ C ≠ B ∧ C ∈ c.blocks) := by
    simp only [Finset.mem_insert, Finset.mem_erase]
  have happ (L L' : List V) : {v | v ∈ L ++ L'} = {v | v ∈ L} ∪ {v | v ∈ L'} :=
    Set.ext fun _ => List.mem_append
  refine { toCompressionBlocks := c.toCompressionBlocks.merge hB hB' hne hcut
           ncard_edgeCut_take_le := ?_, card_le := ?_ }
  all_goals rw [CompressionBlocks.blocks_merge]
  · simp only [hmem]
    rintro C (rfl | ⟨-, -, hC⟩) k hk
    · rw [List.length_append] at hk ⊢
      rw [List.take_append]
      rcases lt_or_ge k B.length with hk' | hk'
      · rw [Nat.sub_eq_zero_of_le hk'.le, List.take_zero, List.append_nil]
        exact (c.ncard_edgeCut_take_le B hB k hk').trans
          (Nat.mul_le_mul_left d (Nat.log_mono_right (by omega)))
      · rw [List.take_of_length_le hk']
        have hb : B'.length ≠ 0 := by omega
        have h₁ := G.ncard_edgeCut_union_le {v | v ∈ B} {v | v ∈ B'.take (k - B.length)}
        have h₃ := c.ncard_edgeCut_le B hB
        have h₄ := c.ncard_edgeCut_take_le B' hB' (k - B.length) (by omega)
        have h₅ : Nat.log 2 B'.length + 1 ≤ Nat.log 2 (B.length + B'.length) := by
          rw [← Nat.log_mul_base one_lt_two hb]
          exact Nat.log_mono_right (by omega)
        have h₆ := Nat.mul_le_mul_left d h₅
        simp only [Nat.mul_add, Nat.mul_one] at h₆
        rw [happ]
        omega
    · exact c.ncard_edgeCut_take_le C hC k hk
  · have hcard := c.card_insert_append_erase_add_one hB hB' hne
    have hinc := c.ncard_internal_add_join_le hB hB' hne
    have := hjoin.ncard_pos
    have := c.card_le
    omega

@[simp]
theorem blocks_merge [DecidableEq V] [Finite E] {B B' : List V} (hB : B ∈ c.blocks)
    (hB' : B' ∈ c.blocks) (hne : B ≠ B') (hlen : B'.length ≤ B.length)
    (hjoin : (G.edgeCut {v | v ∈ B} ∩ G.edgeCut {v | v ∈ B'}).Nonempty)
    (hcut : (G.edgeCut ({v | v ∈ B} ∪ {v | v ∈ B'})).ncard ≤ d) :
    (c.merge hB hB' hne hlen hjoin hcut).blocks =
      insert (B ++ B') ((c.blocks.erase B).erase B') :=
  c.toCompressionBlocks.blocks_merge hB hB' hne hcut

/-- **Merging.** Two distinct blocks joined by an edge, with at most `d` edges leaving their
union, may be replaced by their union, listing the longer block first. -/
private theorem exists_merge [Finite E] {B B' : List V} (hB : B ∈ c.blocks) (hB' : B' ∈ c.blocks)
    (hne : B ≠ B') (hjoin : (G.edgeCut {v | v ∈ B} ∩ G.edgeCut {v | v ∈ B'}).Nonempty)
    (hcut : (G.edgeCut ({v | v ∈ B} ∪ {v | v ∈ B'})).ncard ≤ d) :
    ∃ c' : Compression G d, c'.blocks.card < c.blocks.card := by
  classical
  rcases le_total B'.length B.length with hlen | hlen
  · refine ⟨c.merge hB hB' hne hlen hjoin hcut, ?_⟩
    rw [blocks_merge]
    exact Nat.lt_of_succ_le (c.card_insert_append_erase_add_one hB hB' hne).le
  · rw [inter_comm] at hjoin
    rw [union_comm] at hcut
    refine ⟨c.merge hB' hB hne.symm hlen hjoin hcut, ?_⟩
    rw [blocks_merge]
    exact Nat.lt_of_succ_le (c.card_insert_append_erase_add_one hB' hB hne.symm).le

/-- A compression is *saturated* when no merge applies: more than `d` edges leave the union of
any two distinct blocks joined by an edge. -/
def Saturated : Prop :=
  ∀ B ∈ c.blocks, ∀ B' ∈ c.blocks, B ≠ B' →
    (G.edgeCut {v | v ∈ B} ∩ G.edgeCut {v | v ∈ B'}).Nonempty →
      d < (G.edgeCut ({v | v ∈ B} ∪ {v | v ∈ B'})).ncard

/-- **Merging terminates.** Every finite multigraph of maximum degree `d` has a saturated
compression with budget `d`: one with the fewest blocks. -/
theorem exists_saturated [Finite V] [Finite E] (hG : G.MaxDegreeLE d) :
    ∃ c : Compression G d, c.Saturated := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨c, -, hmin⟩ := (measure fun c : Compression G d => c.blocks.card).wf.has_min univ
    ⟨singletons hG, trivial⟩
  refine ⟨c, fun B hB B' hB' hne hjoin => ?_⟩
  by_contra! h
  obtain ⟨c', hc'⟩ := c.exists_merge hB hB' hne hjoin h
  exact hmin c' trivial hc'

/-! ### The quotient -/

/-- The cuts of the blocks count every external edge twice. -/
theorem sum_ncard_edgeCut [Finite E] :
    ∑ B : c.blocks, (G.edgeCut {v | v ∈ B.val}).ncard = 2 * Nat.card c.external := by
  simp only [← c.ncard_incidenceSet_quotient]
  exact c.quotient.sum_ncard_incidenceSet c.quotient_loopless

/-- **The quotient is no more cyclic than the multigraph**: `|V| - |B| ≤ |E| - |E_B|`, where
`B` is the set of blocks and `E_B` the set of external edges. -/
theorem card_add_card_external_le [Finite E] :
    Nat.card V + Nat.card c.external ≤ Nat.card c.blocks + Nat.card E := by
  have h := ncard_add_ncard_compl c.external
  rw [c.compl_external] at h
  have := c.card_le
  rw [Nat.card_coe_set_eq, Nat.card_eq_finsetCard]
  omega

/-! ### Expansion -/

/-- **Expansion.** Lay out the vertices block by block, ordering the blocks by a layout `σ` of
the quotient and each block by its list. Each frontier consists of whole blocks, which are cut
by a frontier of `σ`, and a proper prefix of one more block. So the width exceeds that of `σ`
by at most `d log₂ |V|`. -/
theorem exists_width_le [Finite V] [Finite E] (σ : Layout c.blocks) :
    ∃ π : Layout V, G.width π ≤ c.quotient.width σ + d * Nat.log 2 (Nat.card V) := by
  classical
  have := Fintype.ofFinite V
  let f (v : V) : ℕ ×ₗ ℕ := toLex ((σ (c.blockOf v) : ℕ), (c.blockOf v).val.idxOf v)
  have hσ {B B' : c.blocks} : (σ B : ℕ) = σ B' ↔ B = B' :=
    Fin.val_inj.trans σ.injective.eq_iff
  have hf : f.Injective := by
    intro v w h
    simp only [f, toLex_inj, Prod.mk.injEq, hσ] at h
    obtain ⟨hb, hi⟩ := h
    rw [hb] at hi
    exact (List.idxOf_inj (c.mem_iff_blockOf_eq.2 hb)).1 hi
  obtain ⟨π, hπ⟩ := Layout.exists_lt_iff hf
  refine ⟨π, Finset.sup_le fun t ht => ?_⟩
  have ht := Finset.mem_range.mp ht
  set w := π.symm ⟨t, ht⟩
  set B := c.blockOf w
  -- The frontier: the blocks before that of `w`, and the vertices of its block before `w`.
  have hL : π.initial t =
      c.blockOf ⁻¹' σ.initial (σ B) ∪ {v | v ∈ B.val.take (B.val.idxOf w)} := by
    rw [Layout.initial_eq_of_lt_iff hπ ht]
    ext v
    simp only [f, mem_ofPred_eq, mem_union, mem_preimage, Layout.mem_initial,
      Prod.Lex.toLex_lt_toLex, hσ]
    refine or_congr Iff.rfl ⟨fun ⟨hb, hi⟩ => ?_, fun hv => ?_⟩
    · rw [hb] at hi
      exact (List.mem_take_iff_idxOf_lt (c.mem_iff_blockOf_eq.2 hb)).2 hi
    · have hb := c.mem_iff_blockOf_eq.1 (List.mem_of_mem_take hv)
      refine ⟨hb, ?_⟩
      rw [hb]
      exact (List.mem_take_iff_idxOf_lt (List.mem_of_mem_take hv)).1 hv
  have hwhole : (G.edgeCut (c.blockOf ⁻¹' σ.initial (σ B))).ncard ≤ c.quotient.width σ := by
    rw [c.ncard_edgeCut_preimage]
    exact c.quotient.ncard_frontier_le_width σ _
  have hpart : (G.edgeCut {v | v ∈ B.val.take (B.val.idxOf w)}).ncard ≤
      d * Nat.log 2 (Nat.card V) := by
    refine (c.ncard_edgeCut_take_le _ B.property _ (List.idxOf_lt_length_of_mem
      (c.mem_blockOf w))).trans (Nat.mul_le_mul_left d (Nat.log_mono_right ?_))
    rw [Nat.card_eq_fintype_card]
    exact (c.nodup _ B.property).length_le_card
  rw [frontier, hL]
  exact (G.ncard_edgeCut_union_le _ _).trans (Nat.add_le_add hwhole hpart)

end Compression

end Cslib.Circuits.Frontier.Multigraph

namespace Cslib.Circuits.Frontier

/-- **Layout bounds from saturated quotients.** For `0 ≤ A`, the layout hypothesis
`LayoutBound d A` follows once, for each `η > 0` and some `N₀`, every saturated compression of a
connected multigraph into more than `max 1 N₀` blocks has a quotient layout of width at most
`(A + η) β₁`. Smaller quotients have at most `d (N₀ + 1)` edges, and expanding a quotient layout
costs `d log₂ |V|`. -/
theorem LayoutBound.of_saturated {d : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ η > 0, ∃ N₀ : ℕ, ∀ (V E : Type) [Finite V] [Finite E] (G : Multigraph V E)
      (Q : G.Compression d), G.toSimpleGraph.Connected → Q.Saturated →
        1 < Nat.card Q.blocks → N₀ < Nat.card Q.blocks →
        ∃ σ : Layout Q.blocks, (Q.quotient.width σ : ℝ) ≤ (A + η) * G.cycleRank) :
    LayoutBound d A := by
  refine LayoutBound.of_natLog (D := d) fun η hη => ?_
  obtain ⟨N₀, hN₀⟩ := h η hη
  refine ⟨d * (N₀ + 1), fun V E _ _ G hG _ hdeg => ?_⟩
  obtain ⟨Q, hQ⟩ := Multigraph.Compression.exists_saturated hdeg
  have hβ : 0 ≤ (A + η) * G.cycleRank := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  -- A layout of the quotient.
  obtain ⟨σ, hσ⟩ : ∃ σ : Layout Q.blocks,
      (Q.quotient.width σ : ℝ) ≤ (A + η) * G.cycleRank + d * (N₀ + 1) := by
    by_cases hbig : 1 < Nat.card Q.blocks ∧ N₀ < Nat.card Q.blocks
    · obtain ⟨σ, hσ⟩ := hN₀ V E G Q hG hQ hbig.1 hbig.2
      exact ⟨σ, hσ.trans (le_add_of_nonneg_right (by positivity))⟩
    · -- A small quotient has few edges.
      refine ⟨Classical.arbitrary _, ?_⟩
      have hw := Q.quotient.width_le_card (Classical.arbitrary _)
      have hsum := Q.sum_ncard_edgeCut
      have hle : ∑ B : Q.blocks, (G.edgeCut {v | v ∈ B.val}).ncard ≤ ∑ _B : Q.blocks, d :=
        Finset.sum_le_sum fun B _ => Q.ncard_edgeCut_le _ B.property
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at hle
      have hv := Nat.mul_le_mul_right d (show Nat.card Q.blocks ≤ N₀ + 1 by omega)
      have : Q.quotient.width (Classical.arbitrary _) ≤ d * (N₀ + 1) := by
        rw [Nat.mul_comm d]
        omega
      have : (Q.quotient.width (Classical.arbitrary _) : ℝ) ≤ d * (N₀ + 1) := by
        exact_mod_cast this
      linarith
  -- Expand it.
  obtain ⟨τ, hτ⟩ := Q.exists_width_le σ
  refine ⟨τ, ?_⟩
  have : (G.width τ : ℝ) ≤ Q.quotient.width σ + d * Nat.log 2 (Nat.card V) := by
    exact_mod_cast hτ
  linarith

end Cslib.Circuits.Frontier
