/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.Outer
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontierTests.Algorithms.WordRAM.MinimumSpanningForest.GraphOpsTestSupport

/-!
# Tests for Word-RAM Minimum Spanning Forest Outer Partition Layer

Exercises `partitionProg_spec`, `realizes_partitionProg`, and `Bridges.partition_optDepth_sum_le`
under `module` encapsulation across:

1. Empty vertex graph (`n = 0, m = 0, maxsize = 1`).
2. Simple `m > n` graph (`K_4 \ e`, `n = 4, m = 5, maxsize = 4`).
3. Deterministic width-blind `Program .standard` lowering on `K_2` via
   `realizes_partitionProg.exists_standard_basis_init_program_state_from_words` and `stripRand`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.WordRAM.MinimumSpanningForest.PartitionOuter

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Query.MinimumSpanningForest
open Cslib.Algorithms.WordRAM.MinimumSpanningForest
open CslibFrontierTests.Algorithms.WordRAM.MinimumSpanningForest.GraphOpsTestSupport

private theorem isSimple_of_pairs {n : ℕ} {es : List (IndexedEdge n)}
    (hdiag : ∀ i : Fin es.length, (es[i.val]'i.isLt).u ≠ (es[i.val]'i.isLt).v)
    (hinj : ∀ i j : Fin es.length, i.val < j.val →
      let ei := es[i.val]'i.isLt
      let ej := es[j.val]'j.isLt
      ¬((ei.u = ej.u ∧ ei.v = ej.v) ∨ (ei.u = ej.v ∧ ei.v = ej.u))) :
    IsSimple (edgeEnds (es.map IndexedEdge.toWeighted)) := by
  refine (isSimple_iff _).mpr ⟨fun i => ?_, fun i j hij => ?_⟩
  · simpa [edgeEnds, IndexedEdge.toWeighted, Sym2.mk_isDiag_iff] using
      hdiag ⟨i.val, by simpa using i.isLt⟩
  · by_contra hne
    have h_sym : s((es[i.val]'(by simpa using i.isLt)).u,
        (es[i.val]'(by simpa using i.isLt)).v) =
        s((es[j.val]'(by simpa using j.isLt)).u,
        (es[j.val]'(by simpa using j.isLt)).v) := by
      simpa [edgeEnds, IndexedEdge.toWeighted] using hij
    rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact hinj ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩ hlt
        (Sym2.eq_iff.mp h_sym)
    · exact hne (Fin.ext heq)
    · exact hinj ⟨j.val, by simpa using j.isLt⟩ ⟨i.val, by simpa using i.isLt⟩ hgt
        (Sym2.eq_iff.mp h_sym.symm)

private theorem subperm_compGlobal_of_perm {n : ℕ} {rounds : List (PartitionRoundWitness n)}
    {H_rem es : List (IndexedEdge n)}
    (hperm : ((rounds.flatMap PartitionRoundWitness.compGlobal) ++ H_rem ++
      (rounds.flatMap PartitionRoundWitness.corrEdges)).Perm es) :
    (rounds.flatMap PartitionRoundWitness.compGlobal).Subperm es :=
  ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).subperm.trans hperm.subperm

/-! ## 1. Boundary: `n = 0` Empty Vertex Graph -/

example :
    let s0 : Memory.State := ⟨fun _ => 0, 0⟩
    let d : PartSetupArgs := ⟨0, 0, 0, 1⟩
    let r := execWordRAM s0 (partitionProg d)
    partitionProgSafe 16 d s0 ∧
    (Memory.spec 16).ValidHistory s0 ((Memory.spec 16).clientHistory s0 (partitionProg d)) ∧
    r.1 = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ∧ r.2.1 = s0 ∧ r.2.2 = 0 := by
  intro s0 d r
  let es : List (IndexedEdge 0) := []
  have h16 : Fits 16 16 := by decide
  have hwf : Memory.WellFormed 16 s0 := ⟨by decide, fun _ => by dsimp only [s0]; decide⟩
  have hin : HoldsIndexedEdges 0 es s0.mem := fun i hi => absurd hi (Nat.not_lt_zero _)
  have hsimp : IsSimple (edgeEnds (es.map IndexedEdge.toWeighted)) :=
    isSimple_of_pairs (fun i => Fin.elim0 (Fin.cast (by simp [es]) i))
      (fun i => Fin.elim0 (Fin.cast (by simp [es]) i))
  have hspec := partitionProg_spec h16 hwf (by decide : 1 ≤ 1) hin (by decide) (by decide) hsimp
  have hprog : partitionProg d = pure ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
    rw [partitionProg_def]; simp [d]
  refine ⟨hspec.1, hspec.2.1, ?_, ?_, ?_⟩
  · dsimp only [r, execWordRAM]; rw [hprog, StateTransitionSpec.clientResult_pure]
  · dsimp only [r, execWordRAM]; rw [hprog, StateTransitionSpec.clientState_pure]
  · dsimp only [r, execWordRAM]; rw [hprog, memoryCost_pure]

/-! ## 2. Simple `m > n` Graph (`K_4 \ e`) -/

private def esK4m1 : List (IndexedEdge 4) :=
  [⟨⟨0, by decide⟩, ⟨1, by decide⟩, 2, 0⟩,
   ⟨⟨1, by decide⟩, ⟨2, by decide⟩, 3, 1⟩,
   ⟨⟨2, by decide⟩, ⟨3, by decide⟩, 4, 2⟩,
   ⟨⟨0, by decide⟩, ⟨2, by decide⟩, 5, 3⟩,
   ⟨⟨1, by decide⟩, ⟨3, by decide⟩, 6, 4⟩]

private theorem isSimple_esK4m1 : IsSimple (edgeEnds (esK4m1.map IndexedEdge.toWeighted)) := by
  refine isSimple_of_pairs (fun i => by fin_cases i <;> decide) fun i j hij => ?_
  fin_cases i <;> fin_cases j <;> simp_all [esK4m1]

example :
    let s0 := mkInitState esK4m1
    let d : PartSetupArgs := ⟨4, 5, 0, 4⟩
    let r := execWordRAM s0 (partitionProg d)
    partitionProgSafe 16 d s0 ∧
    (Memory.spec 16).ValidHistory s0 ((Memory.spec 16).clientHistory s0 (partitionProg d)) ∧
    Memory.WellFormed 16 r.2.1 ∧ r.2.2 ≤ 6000 * 9 ∧
    1 ≤ r.1.numComps ∧ r.1.numComps ≤ 4 ∧ r.1.mcLen = 0 ∧
    (∃ (rounds : List (PartitionRoundWitness 4)),
      (rounds.map fun q => optDepth (edgeEnds (q.compLocal.map IndexedEdge.toWeighted))).sum ≤
        optDepthMN 5 4) := by
  intro s0 d r
  have hinit := mkInitState_spec (w := 16) esK4m1 (by decide) (by decide)
    (fun e he => by simp only [esK4m1, List.mem_cons, List.not_mem_nil, or_false] at he
                    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩)
  have hspec := partitionProg_spec (by decide) hinit.1 (maxsize := 4) (by decide) hinit.2.2
    (by rw [hinit.2.1]; decide) (by rw [hinit.2.1]; decide) isSimple_esK4m1
  rcases hspec with ⟨hsafe, hvh, hwf', _, _, _, hcost, hnc_le, hmc_le, _, _, _, _, _, _, _, _,
    rounds, _, _, hrl, _, _, hperm, _, _, _, _, _, _, hcov, hmeta, _, _, _, _, _⟩
  have hmc0 : r.1.mcLen = 0 :=
    Nat.eq_zero_of_le_zero (by simpa [r, execWordRAM, s0, d, esK4m1] using hmc_le)
  have h1_le : 1 ≤ r.1.numComps := by
    obtain ⟨q, hq, _⟩ := hcov ⟨0, by decide⟩
    exact Nat.succ_le_of_lt (by
      simpa [r, execWordRAM, s0, d, esK4m1, hrl] using List.length_pos_of_mem hq)
  have hopt := partition_optDepth_sum_le isSimple_esK4m1 (subperm_compGlobal_of_perm hperm)
    fun i => ⟨hmeta.lift_injective i, hmeta.compGlobal_verts i,
      hmeta.inter_prev_card_le_one i⟩
  exact ⟨by simpa [s0, d, esK4m1] using hsafe, by simpa [s0, d, esK4m1] using hvh,
    by simpa [r, execWordRAM, s0, d, esK4m1] using hwf',
    by simpa [r, execWordRAM, s0, d, esK4m1] using hcost,
    h1_le, by simpa [r, execWordRAM, s0, d, esK4m1] using hnc_le, hmc0, rounds, hopt⟩

/-! ## 3. Deterministic Width-Blind `Program .standard` Lowering -/

example :
    let words : List ℕ := [2, 1, 5, 2, 0, 1, 5, 0]
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∃ frontier : Fin r, ∃ y, ∃ n nr : ℕ,
        Runs 16 prog (State.init words) ⟨pc, y⟩ n ∧
        step 16 prog ⟨pc, y⟩ = .halt nr ∧
        1 ≤ nr ∧ nr ≤ 2 ∧
        (memoryState frontier y).frontier ≤ 297 ∧
        n + 1 ≤ C * (6000 * 3 + 1) + 1 := by
  intro words
  obtain ⟨r, C, pc, prog, hnw, frontier, _, hrun⟩ :=
    realizes_partitionProg.exists_standard_basis_init_program_state_from_words (0 : Fin 9)
  have hprog_rf : (stripRand prog).IsRandFree := isRandFree_stripRand prog
  have hprog_nw : ¬(stripRand prog).ReadsWidth := not_readsWidth_stripRand hnw
  let d : PartSetupArgs := ⟨2, 1, 5, 2⟩
  let es : List (IndexedEdge 2) := [⟨⟨0, by decide⟩, ⟨1, by decide⟩, 5, 0⟩]
  have hlayout : ∀ j : Fin 4, words.getD j.val 0 = WordEncoding.encode d j := by
    intro j; fin_cases j <;> rfl
  have hwf : Memory.WellFormed 16 (Memory.State.init words) :=
    Memory.wellFormed_init (by dsimp only [words]; decide) (by dsimp only [words]; decide)
  have hin : HoldsIndexedEdges 5 es (Memory.State.init words).mem := fun i hi => by
    have hi0 : i = 0 := by simp [es] at hi; omega
    subst hi0
    dsimp only [es, words]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl
  have hsimp : IsSimple (edgeEnds (es.map IndexedEdge.toWeighted)) :=
    isSimple_of_pairs (fun i => by fin_cases i; decide)
      (fun i j hij => by fin_cases i; fin_cases j; omega)
  have hspec := partitionProg_spec (by decide) hwf (maxsize := 2) (by decide) hin
    (by dsimp only [es, words, Memory.State.init]; decide)
    (by dsimp only [es, words, Memory.State.init]; decide) hsimp
  rcases hspec with ⟨hsafe, hvh, _, _, _, hfr_ub, hcost, hnc_le, _, _, _, _, _, _, _, _, _,
    rounds, _, _, hrl, _, _, _, _, _, _, _, _, _, hcov, _⟩
  have hvh16 : (Memory.spec 16).ValidHistory (Memory.State.init words)
      ((Memory.spec 16).clientHistory (Memory.State.init words) (partitionProg d)) := by
    simpa [es] using hvh
  obtain ⟨y, n, hruns, hhalt, hmem_eq, _, hsteps⟩ :=
    hrun 16 d words hlayout (by dsimp only [words]; decide)
      (by dsimp only [words]; decide) (by dsimp only [words]; decide) hsafe hvh16
  let res0 := (Memory.spec 0).clientResult (Memory.State.init words) (partitionProg d)
  have hres_eq : WordEncoding.encode
      ((Memory.spec 16).clientResult (Memory.State.init words) (partitionProg d)) (0 : Fin 9) =
      res0.numComps := by
    rw [clientResult_width 16]; rfl
  have hst_eq :
      ((Memory.spec 16).clientState (Memory.State.init words) (partitionProg d)).frontier =
      ((Memory.spec 0).clientState (Memory.State.init words) (partitionProg d)).frontier := by
    rw [clientState_width 16]
  have hhalt' : step 16 prog ⟨pc, y⟩ = .halt res0.numComps := by
    rw [hres_eq] at hhalt; exact hhalt
  have hfr' : (memoryState frontier y).frontier ≤ 297 := by
    rw [hmem_eq, hst_eq]
    exact hfr_ub.trans (by dsimp only [words, Memory.State.init, es]; decide)
  have h1_le : 1 ≤ res0.numComps := by
    obtain ⟨q, hq, _⟩ := hcov ⟨0, by decide⟩
    exact Nat.succ_le_of_lt (by simpa [res0, d, es, hrl] using List.length_pos_of_mem hq)
  have hnc_le' : res0.numComps ≤ 2 := by simpa [res0, d, es] using hnc_le
  have hsteps' : n + 1 ≤ C * (6000 * 3 + 1) + 1 := by
    rw [Nat.add_zero] at hsteps
    have hcost' : memoryCost (partitionProg d) (Memory.State.init words) ≤ 6000 * 3 := by
      simpa [es] using hcost
    exact hsteps.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left C (Nat.add_le_add_right hcost' 1)) 1)
  exact ⟨r, C, pc, stripRand prog, hprog_nw, hprog_rf, frontier, y, n, res0.numComps,
    runs_stripRand hruns, step_stripRand_of_halt hhalt', h1_le, hnc_le', hfr', hsteps'⟩

end CslibFrontierTests.Algorithms.WordRAM.MinimumSpanningForest.PartitionOuter
