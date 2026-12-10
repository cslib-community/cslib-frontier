/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.IndependentSet.NodeLayout
import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.IndependentSet.ChildPass
import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.IndependentSet.MaskOps
import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.IndependentSet.ParentPass
import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.IndependentSet.WeightScan
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Bottom-up node-processing loop (`processNodesProg`)

This module certifies `processNodesProg`, which visits all nonroot decomposition nodes
`numNodes, numNodes - 1, …, 1` in reverse index order, allocates the `2 ^ |LP|`-word scratch
array `best`, runs `childPassProg` and `parentPassProg`, preserves `NodeLayout`, maintains the
telescoping entry bound `prefixMaxSum tblList k ≤ (numNodes - k) * maxBagLen * maxWeight`, and
agrees pointwise with `tablesInst`.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.ProcessNodesArgs`: register arguments for
  `processNodesProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.processNodesProg`: reverse-index bottom-up DP loop.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.processNodesProg_spec`: layout preservation,
  telescoping table-entry bound, pointwise agreement with `tablesInst`, and cost bound.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.processNodesProg_realizes`: exact-basis Word-RAM
  realization certificate.
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open Cslib.Algorithms.Lean.TreeDecomposition
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- Register arguments for `processNodesProg`. -/
structure ProcessNodesArgs where
  /-- Number of graph vertices `m`. -/
  numVerts : ℕ
  /-- Base memory address of the `m × m` adjacency matrix. -/
  adjPtr : ℕ
  /-- Base memory address of the `m`-word weight array. -/
  wtPtr : ℕ
  /-- Base memory address of the `(numNodes + 1)`-word parent array. -/
  parPtr : ℕ
  /-- Base memory address of the `4 * (numNodes + 1)`-word node descriptor block. -/
  descBase : ℕ
  /-- Number `n` of nonroot nodes (`1 .. n`). -/
  numNodes : ℕ

/-- Faithful six-word encoding of `ProcessNodesArgs`. -/
word_enc_structure encProcessNodesArgs : ProcessNodesArgs where
  numVerts : wordWords, adjPtr : wordWords, wtPtr : wordWords, parPtr : wordWords,
  descBase : wordWords, numNodes : wordWords

instance : WordEncoding ProcessNodesArgs := ⟨6, encProcessNodesArgs⟩

private def processNodeStep (q : ProcessNodesArgs × ℕ) : Memory.Prog ℕ := do
  let a := q.1
  let curNode := q.2
  let p ← Memory.read (a.parPtr + curNode)
  let dJ := a.descBase + 4 * curNode
  let bagBPtr ← Memory.read dJ
  let bagBLen ← Memory.read (dJ + 1)
  let tblBPtr ← Memory.read (dJ + 2)
  let tblBLen ← Memory.read (dJ + 3)
  let dP := a.descBase + 4 * p
  let bagPPtr ← Memory.read dP
  let bagPLen ← Memory.read (dP + 1)
  let tblPPtr ← Memory.read (dP + 2)
  let tblPLen ← Memory.read (dP + 3)
  let bestPtr ← Memory.alloc tblPLen
  let _ ← childPassProg
    ⟨a.numVerts, a.adjPtr, a.wtPtr, bagBPtr, bagBLen, tblBPtr, tblBLen,
      bagPPtr, bagPLen, bestPtr⟩
  let _ ← parentPassProg
    ⟨bagBPtr, bagBLen, bagPPtr, bagPLen, tblPPtr, tblPLen, bestPtr⟩
  pure (curNode - 1)

/-- Process all `args.numNodes` nonroot nodes `n, n - 1, …, 1` bottom-up. -/
def processNodesProg (args : ProcessNodesArgs) : Memory.Prog Unit := do
  let _ ← iterate processNodeStep args args.numNodes args.numNodes
  pure ()

private theorem step_cost_bound {bj bp M P t c₁ c₂ : ℕ} (hj : bj ≤ M) (hp : bp ≤ M) (ht : t ≤ P)
    (h1 : c₁ ≤ P * (bj * (2 * bj + 1) + bp * (bj + 1) + bj * (bp + 2) + 3))
    (h2 : c₂ ≤ P * (bp * (bj + 1) + 3)) :
    c₁ + c₂ + t ≤ P * (5 * M ^ 2 + 5 * M + 7) := by
  have hm1 := Nat.mul_le_mul hj hj
  have hm2 := Nat.mul_le_mul hp hj
  have hm3 := Nat.mul_le_mul hj hp
  have h1' : c₁ ≤ P * (4 * M ^ 2 + 4 * M + 3) := h1.trans (Nat.mul_le_mul_left P <| by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm bj 2, Nat.mul_one, Nat.mul_one,
      sq]
    omega)
  have h2' : c₂ ≤ P * (M ^ 2 + M + 3) := h2.trans (Nat.mul_le_mul_left P <| by
    rw [Nat.mul_add, Nat.mul_one, sq]
    omega)
  have hsum : P * (4 * M ^ 2 + 4 * M + 3) + P * (M ^ 2 + M + 3) + P =
      P * (5 * M ^ 2 + 5 * M + 7) := by
    rw [← Nat.mul_add, ← Nat.mul_add_one]
    congr 1
    omega
  omega

private theorem fits_quad {w a b : ℕ} (h : Fits w b) (h3 : a + 3 ≤ b) :
    Fits w a ∧ Fits w (a + 1) ∧ Fits w (a + 2) ∧ Fits w (a + 3) :=
  ⟨h.of_le (by omega), h.of_le (by omega), h.of_le (by omega), h.of_le h3⟩

private theorem read_quad_bind {α : Type} {w d c : ℕ} {t : Memory.State} {S : Set ℕ}
    {Q : α → Memory.State → Prop} {k : ℕ → ℕ → ℕ → ℕ → Memory.Prog α}
    (hd3 : d + 3 < t.frontier)
    (hk : Memory.FramedTriple w t (k (t.mem d) (t.mem (d + 1)) (t.mem (d + 2)) (t.mem (d + 3)))
      c S Q) :
    Memory.FramedTriple w t
      (do let x0 ← Memory.read d; let x1 ← Memory.read (d + 1)
          let x2 ← Memory.read (d + 2); let x3 ← Memory.read (d + 3); k x0 x1 x2 x3)
      (c + 1 + 1 + 1 + 1) S Q :=
  .read_bind (Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) hd3)
    (.read_bind (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hd3)
    (.read_bind (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hd3)
    (.read_bind hd3 hk)))

private abbrev ChildPassPre (w : ℕ) (args : ChildPassArgs) (s : Memory.State) : Prop :=
  Fits w 2 ∧
  ∃ m adjL wtL LB LP tblB initL cap,
    adjL.length = m * m ∧ wtL.length = m ∧ args.numVerts = m ∧
    HoldsIn args.adjPtr adjL s ∧ args.adjPtr + adjL.length ≤ args.bestPtr ∧
    HoldsIn args.wtPtr wtL s ∧ args.wtPtr + wtL.length ≤ args.bestPtr ∧
    HoldsIn args.bagBPtr LB s ∧ LB.length = args.bagBLen ∧
    args.bagBPtr + args.bagBLen ≤ args.bestPtr ∧ (∀ u ∈ LB, u < m) ∧
    HoldsIn args.tblBPtr tblB s ∧ tblB.length = args.tblBLen ∧
    args.tblBPtr + args.tblBLen ≤ args.bestPtr ∧
    HoldsIn args.bagPPtr LP s ∧ LP.length = args.bagPLen ∧
    args.bagPPtr + args.bagPLen ≤ args.bestPtr ∧
    HoldsIn args.bestPtr initL s ∧ initL.length = 2 ^ args.bagPLen ∧
    args.bagBLen * wtL.foldl max 0 + tblB.foldl max 0 ≤ cap ∧
    Fits w (args.adjPtr + m * m) ∧ Fits w (args.wtPtr + m) ∧
    Fits w (args.bagBPtr + args.bagBLen) ∧ Fits w (args.tblBPtr + args.tblBLen) ∧
    Fits w (args.bagPPtr + args.bagPLen) ∧ Fits w (2 ^ args.bagPLen) ∧
    Fits w (args.bestPtr + 2 ^ args.bagPLen) ∧ Fits w cap

private abbrev ParentPassPre (w : ℕ) (args : ParentPassArgs) (s : Memory.State) : Prop :=
  Fits w 2 ∧
  ∃ LB LP oldL bestL capO capB,
    HoldsIn args.bagBPtr LB s ∧ LB.length = args.bagBLen ∧
    args.bagBPtr + args.bagBLen ≤ args.tblPPtr ∧
    HoldsIn args.bagPPtr LP s ∧ LP.length = args.bagPLen ∧
    args.bagPPtr + args.bagPLen ≤ args.tblPPtr ∧
    HoldsIn args.tblPPtr oldL s ∧ oldL.length = args.tblPLen ∧
    args.tblPLen = 2 ^ args.bagPLen ∧
    args.tblPPtr + args.tblPLen ≤ args.bestPtr ∧
    HoldsIn args.bestPtr bestL s ∧ bestL.length = 2 ^ args.bagPLen ∧
    oldL.foldl max 0 ≤ capO ∧ bestL.foldl max 0 ≤ capB ∧
    Fits w (args.bagBPtr + args.bagBLen) ∧ Fits w (args.bagPPtr + args.bagPLen) ∧
    Fits w (args.tblPPtr + args.tblPLen) ∧ Fits w (2 ^ args.bagPLen) ∧
    Fits w (args.bestPtr + 2 ^ args.bagPLen) ∧ Fits w (capO + capB)

/-- The DP tables after node `j`'s child pass has been folded into its parent's table. -/
private def nextTables (inst : MWISInstance) (tblList : Fin (inst.numNodes + 1) → List ℕ)
    (j : Fin (inst.numNodes + 1)) : Fin (inst.numNodes + 1) → List ℕ :=
  let p := inst.parFin j
  Function.update tblList p <| parentPassPrefix (inst.bagAt j) (inst.bagAt p) (tblList p)
    (childPassList inst.adj inst.wt (inst.bagAt j) (inst.bagAt p) (tblList j)
      (List.replicate (2 ^ (inst.bagAt p).length) 0) (2 ^ (inst.bagAt j).length))
    (2 ^ (inst.bagAt p).length)

private theorem processNodeStep_full {w : ℕ} (inst : MWISInstance) (descBase : ℕ)
    {a : ProcessNodesArgs}
    (ha : a = ⟨inst.numVerts, 3 + inst.numVerts, 3,
      3 + inst.numVerts + inst.numVerts * inst.numVerts, descBase, inst.numNodes⟩)
    {k : ℕ} (hk : k + 1 ≤ inst.numNodes)
    {tblList : Fin (inst.numNodes + 1) → List ℕ} {s₀ t : Memory.State}
    (hlay : NodeLayout inst descBase tblList t)
    (hpfx : prefixMaxSum tblList (k + 1) ≤
      (inst.numNodes - (k + 1)) * (inst.maxBagLen * inst.maxWeight))
    (hfr : t.frontier ≤ s₀.frontier + (inst.numNodes - (k + 1)) * 2 ^ inst.maxBagLen)
    (hfit_peak : Fits w (s₀.frontier + inst.numNodes * 2 ^ inst.maxBagLen))
    (hfit_val : Fits w ((inst.numNodes + 1) * inst.maxBagLen * inst.maxWeight)) :
    let t' := (Memory.spec 0).clientState t (processNodeStep (a, k + 1))
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (processNodeStep (a, k + 1))) ∧
    (Memory.spec 0).clientResult t (processNodeStep (a, k + 1)) = k ∧
    t'.frontier ≤ s₀.frontier + (inst.numNodes - k) * 2 ^ inst.maxBagLen ∧
    NodeLayout inst descBase (nextTables inst tblList ⟨k + 1, by omega⟩) t' ∧
    prefixMaxSum (nextTables inst tblList ⟨k + 1, by omega⟩) k ≤
      (inst.numNodes - k) * (inst.maxBagLen * inst.maxWeight) ∧
    memoryCost (processNodeStep (a, k + 1)) t ≤
      10 + 2 ^ inst.maxBagLen * (5 * inst.maxBagLen ^ 2 + 5 * inst.maxBagLen + 7) ∧
    (Fits w 4 →
      let dJ := a.descBase + 4 * (k + 1)
      let p := t.mem (a.parPtr + (k + 1))
      let dP := a.descBase + 4 * p
      let t_alloc : Memory.State :=
        { mem := clear t.mem t.frontier (t.mem (dP + 3))
          frontier := t.frontier + t.mem (dP + 3) }
      let cpA : ChildPassArgs :=
        ⟨a.numVerts, a.adjPtr, a.wtPtr,
          t.mem dJ, t.mem (dJ + 1), t.mem (dJ + 2), t.mem (dJ + 3),
          t.mem dP, t.mem (dP + 1), t.frontier⟩
      let t_cp := (Memory.spec 0).clientState t_alloc (childPassProg cpA)
      let ppA : ParentPassArgs :=
        ⟨t.mem dJ, t.mem (dJ + 1), t.mem dP, t.mem (dP + 1),
          t.mem (dP + 2), t.mem (dP + 3), t.frontier⟩
      Fits w (a.parPtr + (k + 1)) ∧
      Fits w dJ ∧ Fits w (dJ + 1) ∧ Fits w (dJ + 2) ∧ Fits w (dJ + 3) ∧
      Fits w dP ∧ Fits w (dP + 1) ∧ Fits w (dP + 2) ∧ Fits w (dP + 3) ∧
      ChildPassPre w cpA t_alloc ∧
      ParentPassPre w ppA t_cp ∧
      1 ≤ k + 1) := by
  subst ha
  let a : ProcessNodesArgs := ⟨inst.numVerts, 3 + inst.numVerts, 3,
    3 + inst.numVerts + inst.numVerts * inst.numVerts, descBase, inst.numNodes⟩
  let jFin : Fin (inst.numNodes + 1) := ⟨k + 1, by omega⟩
  let pFin := inst.parFin jFin
  have hp_idx : k + 1 < inst.parents.length := by rw [inst.parents_len]; omega
  obtain ⟨hp_lt, hp_read⟩ : pFin.val < k + 1 ∧
      t.mem (3 + inst.numVerts + inst.numVerts * inst.numVerts + (k + 1)) = pFin.val := by
    dsimp only [pFin, MWISInstance.parFin, jFin]
    rw [dite_eq_left (by omega), hlay.par_holds.get (k + 1) hp_idx]
    exact ⟨inst.parents_lt ⟨k + 1, hp_idx⟩ (Nat.le_add_left 1 k), rfl⟩
  have hdesc_lo := hlay.desc_lo
  have hdesc_hi := hlay.desc_hi
  have hpFin_lt := pFin.isLt
  obtain ⟨hj_len_m, hj_pow_m, hj_blo, hj_bag⟩ := hlay.bags_holds jFin
  rw [show jFin.val = k + 1 from rfl] at hj_len_m hj_pow_m hj_blo
  obtain ⟨hj_tlen, hj_tlo, hj_tbl⟩ := hlay.tbl_holds jFin
  obtain ⟨hp_len_m, hp_pow_m, hp_blo, hp_bag⟩ := hlay.bags_holds pFin
  obtain ⟨hp_tlen, hp_tlo, hp_tbl⟩ := hlay.tbl_holds pFin
  have hj_len_le := inst.bagAt_length_le jFin
  have hp_len_le := inst.bagAt_length_le pFin
  have hj_pow_le : 2 ^ (inst.bagAt jFin).length ≤ 2 ^ inst.maxBagLen :=
    Nat.pow_le_pow_right (by decide) hj_len_le
  have hp_pow_le : 2 ^ (inst.bagAt pFin).length ≤ 2 ^ inst.maxBagLen :=
    Nat.pow_le_pow_right (by decide) hp_len_le
  have hsucc (X : ℕ) : (inst.numNodes - (k + 1)) * X + X = (inst.numNodes - k) * X := by
    rw [show inst.numNodes - k = inst.numNodes - (k + 1) + 1 by omega, Nat.succ_mul]
  have hfit_fr : Fits w (t.frontier + 2 ^ inst.maxBagLen) := hfit_peak.of_le <| by
    have := hsucc (2 ^ inst.maxBagLen)
    have := Nat.mul_le_mul_right (2 ^ inst.maxBagLen) (Nat.sub_le inst.numNodes k)
    omega
  -- Allocation of the `2 ^ |bag p|`-word scratch array `best` at the old frontier.
  let tblPLen := 2 ^ (inst.bagAt pFin).length
  let t_a := (Memory.spec 0).clientState t (Memory.alloc tblPLen)
  have hp_a : PreservesBelow t.frontier t t_a := preservesBelow_alloc t tblPLen
  have hbest_init : HoldsIn t.frontier (List.replicate tblPLen 0) t_a :=
    holdsIn_alloc_zero t tblPLen
  -- Entry caps: `capB` bounds the child pass, `capO + capB` the parent pass.
  let capB := inst.maxBagLen * inst.maxWeight + (tblList jFin).foldl max 0
  let capO := (tblList pFin).foldl max 0
  have hsum_caps_le : capO + capB ≤ (inst.numNodes + 1) * inst.maxBagLen * inst.maxWeight := by
    have h1 := prefixMaxSum_succ tblList hk
    have h2 : capO ≤ prefixMaxSum tblList k := foldl_max_le_prefixMaxSum tblList pFin (by omega)
    have h3 := hsucc (inst.maxBagLen * inst.maxWeight)
    have h4 := Nat.mul_le_mul_right (inst.maxBagLen * inst.maxWeight)
      (show inst.numNodes - k ≤ inst.numNodes + 1 by omega)
    rw [Nat.mul_assoc]
    dsimp only [capO, capB, jFin] at h1 h2 ⊢
    omega
  have hcand_le (mask : ℕ) (_ : mask < 2 ^ (inst.bagAt jFin).length) :
      forgetWeight inst.wt (inst.bagAt pFin) (inst.bagAt jFin) mask +
        (tblList jFin).getD mask 0 ≤ capB :=
    Nat.add_le_add
      ((forgetWeight_le_foldl_max inst.weights (inst.bagAt pFin) (inst.bagAt jFin) mask
        (inst.weights_len ▸ inst.bagAt_mem_lt jFin)).trans
          (Nat.mul_le_mul_right inst.maxWeight hj_len_le))
      (List.getD_le_of_forall_le (fun _ hx => List.mem_le_foldl_max hx) mask)
  -- Child pass: `best` accumulates the forget-maximised child table.
  have hjB_a := hj_bag.mono_frontier hp_a
  have hjB_end : t.mem (descBase + 4 * (k + 1)) + (inst.bagAt jFin).length ≤ t.frontier := by
    omega
  have hjT_a := hj_tbl.mono_frontier hp_a
  have hjT_end : t.mem (descBase + 4 * (k + 1) + 2) + 2 ^ (inst.bagAt jFin).length ≤
      t.frontier := by simpa only [hj_tlen] using hj_tbl.1
  have hpB_a := hp_bag.mono_frontier hp_a
  have hpB_end : t.mem (descBase + 4 * pFin.val) + (inst.bagAt pFin).length ≤ t.frontier := by
    omega
  let cpArgs : ChildPassArgs :=
    ⟨inst.numVerts, 3 + inst.numVerts, 3, t.mem (descBase + 4 * (k + 1)),
      (inst.bagAt jFin).length, t.mem (descBase + 4 * (k + 1) + 2), 2 ^ (inst.bagAt jFin).length,
      t.mem (descBase + 4 * pFin.val), (inst.bagAt pFin).length, t.frontier⟩
  have hlay_a := hlay.mono_frontier hp_a
  have hinit_le : ∀ x ∈ List.replicate tblPLen 0, x ≤ capB :=
    fun _ hx => List.eq_of_mem_replicate hx ▸ Nat.zero_le _
  have hfit_sum : Fits w (capO + capB) := hfit_val.of_le hsum_caps_le
  have hfit_capB : Fits w capB := hfit_sum.of_le (Nat.le_add_left _ _)
  obtain ⟨hv_cp, hfr_cp, hp_cp, hbest_cp, hc_cp⟩ :=
    childPassProg_spec (w := w) cpArgs (inst := inst) (s := t_a) hlay_a.adj_holds
      hlay.adj_holds.1 hlay_a.wt_holds hlay.wt_holds.1 rfl hjB_a rfl hjB_end
      (inst.bagAt_mem_lt jFin) hjT_a hj_tlen hjT_end hpB_a rfl hpB_end hbest_init
      List.length_replicate hinit_le hcand_le hfit_capB
  let t_c := (Memory.spec 0).clientState t_a (childPassProg cpArgs)
  have hp_ac := hp_a.trans hp_cp
  let bestL := childPassList inst.adj inst.wt (inst.bagAt jFin) (inst.bagAt pFin)
    (tblList jFin) (List.replicate tblPLen 0) (2 ^ (inst.bagAt jFin).length)
  have hbestL_le : ∀ x ∈ bestL, x ≤ capB := mem_childPassList_le hinit_le hcand_le
  have hbestL_len : bestL.length = tblPLen := by
    rw [length_childPassList, List.length_replicate]
  -- Parent pass: fold `best` into the parent table in place.
  have hjB_c := hj_bag.mono_frontier hp_ac
  have hpB_c := hp_bag.mono_frontier hp_ac
  have hpT_c := hp_tbl.mono_frontier hp_ac
  have hpT_end : t.mem (descBase + 4 * pFin.val + 2) + tblPLen ≤ t.frontier := by
    simpa only [hp_tlen] using hp_tbl.1
  have hjB_tP : t.mem (descBase + 4 * (k + 1)) + (inst.bagAt jFin).length ≤
      t.mem (descBase + 4 * pFin.val + 2) := by omega
  have hpB_tP : t.mem (descBase + 4 * pFin.val) + (inst.bagAt pFin).length ≤
      t.mem (descBase + 4 * pFin.val + 2) := by omega
  let ppArgs : ParentPassArgs :=
    ⟨t.mem (descBase + 4 * (k + 1)), (inst.bagAt jFin).length,
      t.mem (descBase + 4 * pFin.val), (inst.bagAt pFin).length,
      t.mem (descBase + 4 * pFin.val + 2), tblPLen, t.frontier⟩
  obtain ⟨hv_pp, hfr_pp, hout_pp, hpfx_pp, hc_pp⟩ := parentPassProg_spec (w := w) ppArgs
    (capO := capO) (s := t_c) hjB_c rfl hjB_tP hpB_c rfl hpB_tP hpT_c hp_tlen rfl
    hpT_end hbest_cp hbestL_len (fun _ hx => List.mem_le_foldl_max hx) hbestL_le hfit_sum
  let t_p := (Memory.spec 0).clientState t_c (parentPassProg ppArgs)
  have hp_mem_c : t_c.mem (descBase + 4 * pFin.val + 2) = t.mem (descBase + 4 * pFin.val + 2) :=
    hp_ac.2.2 _ (by omega)
  have hlay_p : NodeLayout inst descBase (nextTables inst tblList jFin) t_p :=
    (show NodeLayout inst descBase tblList t_c from hlay.mono_frontier hp_ac).update_table pFin _
      (by rw [length_parentPassPrefix, hp_tlen]) hfr_pp
      (by simpa only [hp_mem_c] using hout_pp) (by simpa only [hp_mem_c] using hpfx_pp)
  have hpfx_next : prefixMaxSum (nextTables inst tblList jFin) k ≤
      (inst.numNodes - k) * (inst.maxBagLen * inst.maxWeight) :=
    (prefixMaxSum_update_le tblList hk pFin hp_lt _ <| (List.foldl_max_le (Nat.zero_le _)
      (mem_parentPassPrefix_le (fun _ hx => List.mem_le_foldl_max (a := 0) hx) hbestL_le)).trans
        (Nat.add_assoc _ _ _).symm.le).trans
      (by have := hsucc (inst.maxBagLen * inst.maxWeight); omega)
  -- Compose the nine descriptor reads, the allocation and the two passes.
  have hcost := step_cost_bound hj_len_le hp_len_le hp_pow_le
    (hc_cp.trans (Nat.mul_le_mul_right _ hj_pow_le))
    (hc_pp.trans (Nat.mul_le_mul_right _ hp_pow_le))
  have hfit_best : Fits w (t.frontier + tblPLen) := hfit_fr.of_le (Nat.add_le_add_left hp_pow_le _)
  have hpar_lt : 3 + inst.numVerts + inst.numVerts * inst.numVerts + (k + 1) < t.frontier := by
    omega
  have hdJ3_lt : descBase + 4 * (k + 1) + 3 < t.frontier := by omega
  have hdP3_lt : descBase + 4 * pFin.val + 3 < t.frontier := by omega
  have hft : Memory.FramedTriple w t (processNodeStep (a, k + 1))
      ((memoryCost (childPassProg cpArgs) t_a + (memoryCost (parentPassProg ppArgs) t_c + 0)) +
        (tblPLen + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
      Set.univ fun r t' => r = k ∧ t' = t_p := by
    unfold processNodeStep
    dsimp only [a]
    refine .read_bind hpar_lt ?_
    rw [hp_read]
    refine read_quad_bind hdJ3_lt ?_
    rw [hj_len_m, hj_pow_m]
    refine read_quad_bind hdP3_lt ?_
    rw [hp_len_m, hp_pow_m]
    exact .alloc_bind hfit_best
      (.call_eq (Memory.FramedTriple.univ_of_realization hv_cp le_rfl rfl rfl) subset_rfl
        (.call_eq (Memory.FramedTriple.univ_of_realization hv_pp le_rfl rfl rfl) subset_rfl
          (.pure ⟨rfl, rfl⟩)))
  obtain ⟨hv_step, hc_step, -, hres, hst_eq⟩ := framedTriple_iff_realization.mp hft
  refine ⟨hv_step, hres, ?_, hst_eq ▸ hlay_p, hpfx_next, hc_step.trans (by omega), fun h4 => ?_⟩
  · rw [hst_eq, hfr_pp, hfr_cp]
    exact (Nat.add_le_add_left hp_pow_le _).trans (by have := hsucc (2 ^ inst.maxBagLen); omega)
  · dsimp only
    rw [hp_read, hj_len_m, hj_pow_m, hp_len_m, hp_pow_m]
    have hfit_tfr : Fits w t.frontier := hfit_fr.of_le (Nat.le_add_right _ _)
    have hfit_2 : Fits w 2 := h4.of_le (by decide)
    have hfit_pow : Fits w tblPLen := hfit_fr.of_le (hp_pow_le.trans (Nat.le_add_left _ _))
    have ⟨hdJ0, hdJ1, hdJ2, hdJ3⟩ := fits_quad hfit_tfr hdJ3_lt.le
    have ⟨hdP0, hdP1, hdP2, hdP3⟩ := fits_quad hfit_tfr hdP3_lt.le
    exact ⟨hfit_tfr.of_le hpar_lt.le, hdJ0, hdJ1, hdJ2, hdJ3, hdP0, hdP1, hdP2, hdP3,
      ⟨hfit_2, inst.numVerts, inst.adjMatrix, inst.weights, inst.bagAt jFin, inst.bagAt pFin,
        tblList jFin, List.replicate tblPLen 0, capB, inst.adjMatrix_len, inst.weights_len, rfl,
        hlay_a.adj_holds, hlay.adj_holds.1, hlay_a.wt_holds, hlay.wt_holds.1,
        hjB_a, rfl, hjB_end, inst.bagAt_mem_lt jFin, hjT_a, hj_tlen, hjT_end,
        hpB_a, rfl, hpB_end, hbest_init, List.length_replicate,
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hj_len_le) _,
        hfit_tfr.of_le (inst.adjMatrix_len ▸ hlay.adj_holds.1),
        hfit_tfr.of_le (inst.weights_len ▸ hlay.wt_holds.1), hfit_tfr.of_le hjB_end,
        hfit_tfr.of_le hjT_end, hfit_tfr.of_le hpB_end, hfit_pow, hfit_best, hfit_capB⟩,
      ⟨hfit_2, inst.bagAt jFin, inst.bagAt pFin, tblList pFin, bestL, capO, capB,
        hjB_c, rfl, hjB_tP, hpB_c, rfl, hpB_tP, hpT_c, hp_tlen, rfl, hpT_end,
        hbest_cp, hbestL_len, le_rfl, List.foldl_max_le (Nat.zero_le _) hbestL_le,
        hfit_tfr.of_le hjB_end, hfit_tfr.of_le hpB_end, hfit_tfr.of_le hpT_end,
        hfit_pow, hfit_best, hfit_sum⟩,
      Nat.le_add_left 1 k⟩

/-- Layout preservation, telescoping table-entry bound, agreement with `tablesInst`, and cost bound
for `processNodesProg`. -/
theorem processNodesProg_spec {w : ℕ} (inst : MWISInstance) (descBase : ℕ)
    {s₁ : Memory.State}
    (hlay₁ : NodeLayout inst descBase
      (fun i => List.replicate (2 ^ (inst.bagAt i).length) 0) s₁)
    (hfit_peak : Fits w (s₁.frontier + inst.numNodes * 2 ^ inst.maxBagLen))
    (hfit_val : Fits w ((inst.numNodes + 1) * inst.maxBagLen * inst.maxWeight)) :
    let m := inst.numVerts
    let n := inst.numNodes
    let M := inst.maxBagLen
    let args : ProcessNodesArgs := ⟨m, 3 + m, 3, 3 + m + m * m, descBase, n⟩
    let s₂ := (Memory.spec 0).clientState s₁ (processNodesProg args)
    (Memory.spec w).ValidHistory s₁
      ((Memory.spec w).clientHistory s₁ (processNodesProg args)) ∧
    s₂.frontier ≤ s₁.frontier + n * 2 ^ M ∧
    (∃ tblFinal : Fin (n + 1) → List ℕ,
      NodeLayout inst descBase tblFinal s₂ ∧
      prefixMaxSum tblFinal 0 ≤ n * (M * inst.maxWeight) ∧
      (∀ i : Fin (n + 1), ∀ s < 2 ^ (inst.bagAt i).length,
        (tblFinal i).getD s 0 =
          (tablesInst inst.adj inst.wt n inst.parFin inst.bagAt n)[i].getD s 0)) ∧
    memoryCost (processNodesProg args) s₁ ≤
      n * (10 + 2 ^ M * (5 * M ^ 2 + 5 * M + 7)) := by
  let m := inst.numVerts
  let n := inst.numNodes
  let M := inst.maxBagLen
  let B := M * inst.maxWeight
  let args : ProcessNodesArgs := ⟨m, 3 + m, 3, 3 + m + m * m, descBase, n⟩
  let Qf (t : Memory.State) : Prop := t.frontier ≤ s₁.frontier + n * 2 ^ M ∧
    ∃ tblFinal : Fin (n + 1) → List ℕ,
      NodeLayout inst descBase tblFinal t ∧ prefixMaxSum tblFinal 0 ≤ n * B ∧
      (∀ i : Fin (n + 1), ∀ s < 2 ^ (inst.bagAt i).length,
        (tblFinal i).getD s 0 =
          (tablesInst inst.adj inst.wt n inst.parFin inst.bagAt n)[i].getD s 0)
  obtain ⟨-, hloop⟩ := Memory.FramedTriple.iterate (w := w) (s := s₁) (body := processNodeStep)
    (c := 10 + 2 ^ M * (5 * M ^ 2 + 5 * M + 7)) (S := Set.univ) (safe := fun _ _ _ => True)
    (d := args) (n := n) (a₀ := n) (Q := fun _ t => Qf t)
    (fun j cur t => cur = n - j ∧ t.frontier ≤ s₁.frontier + j * 2 ^ M ∧
      ∃ tblList : Fin (n + 1) → List ℕ, NodeLayout inst descBase tblList t ∧
        prefixMaxSum tblList (n - j) ≤ j * B ∧
        ∀ i : Fin (n + 1), ∀ s < 2 ^ (inst.bagAt i).length,
          (tblList i).getD s 0 =
            (tablesInst inst.adj inst.wt n inst.parFin inst.bagAt j)[i].getD s 0)
    ⟨rfl, by simp, _, hlay₁, (prefixMaxSum_replicate_zero _ _).trans_le (Nat.zero_le _),
      fun i s hs => by
        simp [tablesInst_zero, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, hs]⟩
    (fun j hj cur st ⟨hcur, hfr, tblList, hlay, hpfx, hagree⟩ _ => ⟨trivial, by
      obtain ⟨k, hk_eq⟩ : ∃ k, n - j = k + 1 := ⟨n - j - 1, by omega⟩
      have hk : k + 1 ≤ n := by omega
      rw [hk_eq] at hcur hpfx
      subst hcur
      obtain rfl : j = n - (k + 1) := by omega
      obtain ⟨hv_step, hres_step, hfr_step, hlay_next, hpfx_next, hc_step, _⟩ :=
        processNodeStep_full (w := w) inst descBase rfl hk hlay hpfx hfr hfit_peak hfit_val
      let jFin : Fin (n + 1) := ⟨k + 1, by omega⟩
      let pFin := inst.parFin jFin
      have hagree_next (i : Fin (n + 1)) (s : ℕ) (hs : s < 2 ^ (inst.bagAt i).length) :
          (nextTables inst tblList jFin i).getD s 0 =
            (tablesInst inst.adj inst.wt n inst.parFin inst.bagAt (n - k))[i].getD s 0 := by
        have hj_ofNat : Fin.ofNat (n + 1) (n - (n - (k + 1))) = jFin := Fin.ext <| by
          rw [Fin.val_ofNat, show n - (n - (k + 1)) = k + 1 by omega, Nat.mod_eq_of_lt (by omega)]
        rw [show n - k = n - (k + 1) + 1 by omega, tablesInst_succ]
        simp only [hj_ofNat]
        dsimp only [nextTables]
        rcases eq_or_ne i pFin with rfl | hip
        · have hs_lt_old : s < (tblList pFin).length := (hlay.tbl_holds pFin).1.symm ▸ hs
          have hold_eq : (tblList pFin)[s] =
              (tablesInst inst.adj inst.wt n inst.parFin inst.bagAt
                (n - (k + 1)))[pFin].getD s 0 := by
            rw [← hagree pFin s hs, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hs_lt_old, Option.getD_some]
          rw [Function.update_self, Fin.getElem_fin, Vector.getElem_set_self,
            getD_parentPass_raw _ _ _ _ hs,
            getD_parentPassPrefix _ _ _ _ hs_lt_old hs, hold_eq,
            getD_childPassList_eq inst.adj inst.wt (inst.bagAt jFin) (inst.bagAt pFin)
              (tblList jFin) _ (2 ^ (inst.bagAt jFin).length) (hagree jFin) _
              (restrictMask_lt_two_pow _ _ s)]
        · rw [Function.update_of_ne hip, Fin.getElem_fin,
            Vector.getElem_set_ne _ _ fun h => hip (Fin.ext h).symm]
          exact hagree i s hs
      refine (Memory.FramedTriple.univ_of_realization hv_step hc_step rfl rfl).mono le_rfl
        fun r t' ⟨hr, ht⟩ => ?_
      subst hr ht
      rw [show n - (k + 1) + 1 = n - k by omega, show n - (n - k) = k by omega]
      exact ⟨hres_step, hfr_step, _, hlay_next, hpfx_next, hagree_next⟩⟩)
    fun _ t ⟨_, hfr, tblList, hlay, hpfx, hagree⟩ _ =>
      ⟨hfr, tblList, hlay, by rw [Nat.sub_self] at hpfx; exact hpfx, hagree⟩
  have hft : Memory.FramedTriple w s₁ (processNodesProg args)
      (n * (10 + 2 ^ M * (5 * M ^ 2 + 5 * M + 7))) Set.univ fun _ t => Qf t :=
    Memory.FramedTriple.mono (Memory.FramedTriple.call (c₂ := 0) hloop subset_rfl
      fun _ _ h _ => Memory.FramedTriple.pure h) (by rw [Nat.add_zero, Nat.mul_comm _ n])
      fun _ _ => id
  obtain ⟨hv, hc, -, hfr, hfin⟩ := framedTriple_iff_realization.mp hft
  exact ⟨hv, hfr, hfin, hc⟩

/-- Exact-basis Word-RAM realization certificate for `processNodesProg`. -/
theorem processNodesProg_realizes :
    Realizes .exact processNodesProg WordEncoding.encode WordEncoding.encode
      (fun w args s =>
        Fits w 4 ∧
        ∃ (inst : MWISInstance) (tblList : Fin (inst.numNodes + 1) → List ℕ),
          args.numVerts = inst.numVerts ∧
          args.adjPtr = 3 + inst.numVerts ∧
          args.wtPtr = 3 ∧
          args.parPtr = 3 + inst.numVerts + inst.numVerts * inst.numVerts ∧
          args.numNodes = inst.numNodes ∧
          NodeLayout inst args.descBase tblList s ∧
          prefixMaxSum tblList inst.numNodes = 0 ∧
          Fits w (s.frontier + inst.numNodes * 2 ^ inst.maxBagLen) ∧
          Fits w ((inst.numNodes + 1) * inst.maxBagLen * inst.maxWeight))
      (fun _ _ => 0) := by
  unfold processNodesProg
  realize [childPassProg_realizes, parentPassProg_realizes]
  obtain ⟨h4, inst, tblInit, hnv, hadjP, hwtP, hparP, hnn, hlay₀, hpfx₀, hfit_peak, hfit_val⟩ := h
  rcases d with ⟨_, _, _, _, descBase, _⟩
  dsimp only at hnv hadjP hwtP hparP hnn
  subst hnv hadjP hwtP hparP hnn
  let M := inst.maxBagLen
  refine iterationSafe_of_stepInv _ _ w _
    (fun (j : ℕ) (curNode : ℕ) (t : Memory.State) =>
      j ≤ inst.numNodes ∧ curNode = j ∧
      t.frontier ≤ s.frontier + (inst.numNodes - j) * 2 ^ M ∧
      ∃ tblList : Fin (inst.numNodes + 1) → List ℕ,
        NodeLayout inst descBase tblList t ∧
        prefixMaxSum tblList j ≤ (inst.numNodes - j) * (M * inst.maxWeight))
    (fun j curNode t ⟨hj_le, hcur_eq, hfr_t, tblList, hlay_t, hpfx_t⟩ => ?_)
    ⟨le_rfl, rfl, Nat.le_add_right _ _, tblInit, hlay₀, hpfx₀.le.trans (Nat.zero_le _)⟩
  subst hcur_eq
  obtain ⟨_, hres_s, hfr_s, hlay_s, hpfx_s, _, hsafe_fn⟩ :=
    processNodeStep_full (w := w) inst descBase rfl hj_le hlay_t hpfx_t hfr_t hfit_peak hfit_val
  exact ⟨hsafe_fn h4, Nat.le_of_succ_le hj_le, hres_s, hfr_s, _, hlay_s, hpfx_s⟩

end Cslib.Algorithms.WordRAM.TreeDecomposition
