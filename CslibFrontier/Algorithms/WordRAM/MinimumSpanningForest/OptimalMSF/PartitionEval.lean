/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DecisionTree.Layout
public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.Bridges
public import CslibFrontier.Foundations.Data.Nat.IterLog
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DecisionTree.Eval
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.Driver
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.Components
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.OptimalMSF.BaseOps
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.DjpLoop
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.Subperm
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith

/-!
# Partition Component Evaluation and Remainder MSF Solver

Word-RAM partition-round decision-tree evaluation and remainder-graph contraction subroutines toward
Section 5 (pp. 23–24) and Section 5.1 (pp. 25–27, Theorem 5.8 p. 27) of
[PettieRamachandran2002] (#8624):

1. Component decision-tree evaluation (`pr02EvalDTLoop`): reads per-round `(numVerts, numEdges,
   edgeBase)` and vertex-lift metadata, evaluates each simple partition component using
   `evalDecisionTreeProg`, lifts the resulting local MSF edges to global indices via
   `liftEdgesProg`, and concatenates them into `fcBase` in `O(m' + optDepthMN m' n + n)` time.
2. Remainder-graph solver (`pr02SolveHRemProg`): retags uncorrupted remainder edges `H_rem`,
   contracts endpoints onto conglomerate labels (`contractEdgesProg`, `compactVerticesProg`), solves
   the dense contracted graph via `denseCaseProg`, and lifts selected original `H_rem` edges via
   `liftHRemProg` in `O(|H_rem| + n')` time.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.EvalDTLoopArgs`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encEvalDTLoopArgs`: argument bundle and encoding
  for `pr02EvalDTLoop`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.SolveHRemArgs`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encSolveHRemArgs`: argument bundle and encoding
  for `pr02SolveHRemProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.SolveHRemResult`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encSolveHRemResult`: result bundle and encoding
  for `pr02SolveHRemProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.pr02EvalDTLoop`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.pr02EvalDTLoopSafe`: partition-round decision-tree
  evaluation loop and its safety domain.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.pr02SolveHRemProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.pr02SolveHRemProgSafe`: remainder-graph MSF
  subroutine returning a `SolveHRemResult` and its safety domain.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_pr02EvalDTLoop`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.pr02EvalDTLoop_spec`: uniform `Realizes .exact`
  (`work = 0`) and `Memory.FramedTriple` specification for `pr02EvalDTLoop`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_pr02SolveHRemProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.pr02SolveHRemProg_spec`: uniform
  `Realizes .exact` (`work = 0`) and `Memory.FramedTriple` specification for `pr02SolveHRemProg`.

## References

* [S. Pettie and V. Ramachandran, *An Optimal Minimum Spanning Tree
  Algorithm*][PettieRamachandran2002], Section 5 (pp. 23–24) and Section 5.1 (pp. 25–27,
  Theorem 5.8 p. 27).
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Query.MinimumSpanningForest
open Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase

/-! ## Public Argument Bundles -/

/-- Input arguments for `pr02EvalDTLoop`: round count, decision-tree lookup table base, component
metadata array base, lift-table metadata array base, and global output buffer base. -/
structure EvalDTLoopArgs where
  /-- Number of partition rounds `rounds.length`. -/
  numRounds : ℕ
  /-- Base address of precomputed decision-tree lookup table. -/
  tableBase : ℕ
  /-- Base address of 3-word `(numVerts, numEdges, edgeBase)` component metadata records. -/
  compMetaBase : ℕ
  /-- Base address of per-round vertex-lift array pointers. -/
  liftMetaBase : ℕ
  /-- Base address of global output stride-4 `IndexedEdge` buffer. -/
  fcBase : ℕ
  deriving DecidableEq

/-- Faithful 5-word encoding of `EvalDTLoopArgs` as
`[numRounds, tableBase, compMetaBase, liftMetaBase, fcBase]`. -/
word_enc_structure encEvalDTLoopArgs : EvalDTLoopArgs where
  numRounds : wordWords,
  tableBase : wordWords,
  compMetaBase : wordWords,
  liftMetaBase : wordWords,
  fcBase : wordWords

/-- Registered `WordEncoding` instance for `EvalDTLoopArgs`. -/
instance : WordEncoding EvalDTLoopArgs := ⟨5, encEvalDTLoopArgs⟩

/-- Input arguments for `pr02SolveHRemProg`: conglomerate count, base and length of remaining
uncorrupted edges `H_rem`, and conglomerate label map base. -/
structure SolveHRemArgs where
  /-- Number of conglomerate vertices `nConglom`. -/
  numConglom : ℕ
  /-- Base address of stride-4 remaining edges `H_rem`. -/
  hRemBase : ℕ
  /-- Number of edges in `H_rem`. -/
  hRemLen : ℕ
  /-- Base address of `n'`-word array mapping each vertex to its conglomerate label. -/
  conglomBase : ℕ
  deriving DecidableEq

/-- Faithful 4-word encoding of `SolveHRemArgs` as
`[numConglom, hRemBase, hRemLen, conglomBase]`. -/
word_enc_structure encSolveHRemArgs : SolveHRemArgs where
  numConglom : wordWords,
  hRemBase : wordWords,
  hRemLen : wordWords,
  conglomBase : wordWords

/-- Registered `WordEncoding` instance for `SolveHRemArgs`. -/
instance : WordEncoding SolveHRemArgs := ⟨4, encSolveHRemArgs⟩

/-- Output of `pr02SolveHRemProg`: base address and edge count of the lifted stride-4 `H_lift`
edge array. -/
structure SolveHRemResult where
  /-- Base address of the freshly allocated stride-4 lifted `H_lift` edge array. -/
  edgeBase : ℕ
  /-- Number of edges in `H_lift`. -/
  numEdges : ℕ
  deriving DecidableEq

/-- Faithful 2-word encoding of `SolveHRemResult` as `[edgeBase, numEdges]`. -/
word_enc_structure encSolveHRemResult : SolveHRemResult where
  edgeBase : wordWords,
  numEdges : wordWords

/-- Registered `WordEncoding` instance for `SolveHRemResult`. -/
instance : WordEncoding SolveHRemResult := ⟨2, encSolveHRemResult⟩

/-! ## Private Helper Records and Combinatorial Lemmas -/

private structure CompMetaArgs where
  compMetaBase : ℕ
  liftMetaBase : ℕ
  idx : ℕ
  deriving DecidableEq

private word_enc_structure encCompMetaArgs : CompMetaArgs where
  compMetaBase : wordWords,
  liftMetaBase : wordWords,
  idx : wordWords

private instance : WordEncoding CompMetaArgs := ⟨3, encCompMetaArgs⟩

private structure CompMeta where
  numVerts : ℕ
  numEdges : ℕ
  edgeBase : ℕ
  liftBase : ℕ
  deriving DecidableEq

private word_enc_structure encCompMeta : CompMeta where
  numVerts : wordWords,
  numEdges : wordWords,
  edgeBase : wordWords,
  liftBase : wordWords

private instance : WordEncoding CompMeta := ⟨4, encCompMeta⟩

private structure EvalAndLiftArgs where
  tableBase : ℕ
  numVerts : ℕ
  numEdges : ℕ
  edgeBase : ℕ
  liftBase : ℕ
  fcBase : ℕ
  fcLen : ℕ
  deriving DecidableEq

private word_enc_structure encEvalAndLiftArgs : EvalAndLiftArgs where
  tableBase : wordWords,
  numVerts : wordWords,
  numEdges : wordWords,
  edgeBase : wordWords,
  liftBase : wordWords,
  fcBase : wordWords,
  fcLen : wordWords

private instance : WordEncoding EvalAndLiftArgs := ⟨7, encEvalAndLiftArgs⟩

private structure EvalDTLoopState where
  idx : ℕ
  fcLen : ℕ
  deriving DecidableEq

private word_enc_structure encEvalDTLoopState : EvalDTLoopState where
  idx : wordWords,
  fcLen : wordWords

private instance : WordEncoding EvalDTLoopState := ⟨2, encEvalDTLoopState⟩

private theorem sum_verts_sub_one_le {n : ℕ} (rounds : List (PartitionRoundWitness n))
    (lens : List ℕ) (hlen : lens.length = rounds.length)
    (hle : ∀ i : Fin rounds.length,
      lens[i.val]'(by omega) ≤ (rounds[i.val]'i.isLt).verts.card - 1)
    (hinter : ∀ i : Fin rounds.length,
      ((rounds[i.val]'i.isLt).verts ∩ (Finset.univ.filter fun j : Fin rounds.length =>
        j.val < i.val).biUnion (fun j => (rounds[j.val]'j.isLt).verts)).card ≤ 1) :
    lens.sum ≤ n := by
  have haux : ∀ k (_hk : k ≤ rounds.length),
      (lens.take k).sum ≤ ((Finset.univ.filter fun j : Fin rounds.length =>
        j.val < k).biUnion (fun j => (rounds[j.val]'j.isLt).verts)).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < rounds.length := by omega
      have htake : lens.take (k + 1) = lens.take k ++ [lens[k]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
      rw [htake, List.sum_append, List.sum_singleton]
      let U : Finset (Fin n) := (Finset.univ.filter fun j : Fin rounds.length =>
        j.val < k).biUnion (fun j => (rounds[j.val]'j.isLt).verts)
      have hU_succ : (Finset.univ.filter fun j : Fin rounds.length =>
          j.val < k + 1).biUnion (fun j => (rounds[j.val]'j.isLt).verts) =
          U ∪ (rounds[k]'hk_lt).verts := by
        ext x
        simp only [U, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨j, hj, hxj⟩
          by_cases hjk : j.val < k
          · exact Or.inl ⟨j, hjk, hxj⟩
          · rcases j with ⟨jv, hjv⟩
            have hjk_eq : jv = k := by simp only at hj hjk; omega
            subst hjk_eq
            exact Or.inr hxj
        · rintro (⟨j, hj, hxj⟩ | hxk)
          · exact ⟨j, Nat.lt_succ_of_lt hj, hxj⟩
          · exact ⟨⟨k, hk_lt⟩, Nat.lt_succ_self k, hxk⟩
      rw [hU_succ]
      have hcap := Finset.card_union_add_card_inter U (rounds[k]'hk_lt).verts
      have hk_val : (⟨k, hk_lt⟩ : Fin rounds.length).val = k := rfl
      have hi1 : ((rounds[k]'hk_lt).verts ∩ U).card ≤ 1 := by
        simpa only [hk_val] using hinter ⟨k, hk_lt⟩
      have hcard_pos : ((rounds[k]'hk_lt).verts ∩ U).card ≤ (rounds[k]'hk_lt).verts.card :=
        Finset.card_le_card Finset.inter_subset_left
      rw [Finset.inter_comm] at hcap
      have hl : lens[k]'(by omega) ≤ (rounds[k]'hk_lt).verts.card - 1 := by
        simpa only [hk_val] using hle ⟨k, hk_lt⟩
      have ih' := ih (by omega)
      dsimp only [U] at *
      omega
  have h1 := haux rounds.length le_rfl
  rw [List.take_of_length_le (by omega)] at h1
  have hle_n : ((Finset.univ.filter fun j : Fin rounds.length =>
      j.val < rounds.length).biUnion (fun j => (rounds[j.val]'j.isLt).verts)).card ≤ n := by
    calc ((Finset.univ.filter fun j : Fin rounds.length =>
          j.val < rounds.length).biUnion (fun j => (rounds[j.val]'j.isLt).verts)).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  exact h1.trans hle_n

private theorem sum_verts_sub_one_take_le {n : ℕ} (rounds : List (PartitionRoundWitness n))
    (hinter : ∀ i : Fin rounds.length,
      (rounds[i.val].verts ∩ (Finset.univ.filter fun j : Fin rounds.length =>
        j.val < i.val).biUnion (fun j => rounds[j.val].verts)).card ≤ 1)
    (k : ℕ) : ((rounds.take k).map fun r => r.verts.card - 1).sum ≤ n := by
  let lens := (rounds.take k).map fun r => r.verts.card - 1
  refine sum_verts_sub_one_le (rounds.take k) lens (by simp [lens]) (fun i => by
    simp [lens]) fun i => ?_
  have hi_take : i.val < min k rounds.length := by
    have := i.isLt
    simp only [List.length_take] at this
    exact this
  have hi_r : i.val < rounds.length := Nat.lt_of_lt_of_le hi_take (min_le_right _ _)
  have h1 := hinter ⟨i.val, hi_r⟩
  refine le_trans (Finset.card_le_card (Finset.inter_subset_inter ?_ ?_)) h1
  · simp [List.getElem_take]
  · intro x hx
    rw [Finset.mem_biUnion] at hx ⊢
    obtain ⟨j, hj, hxj⟩ := hx
    rw [Finset.mem_filter] at hj
    have hj_r : j.val < rounds.length := Nat.lt_of_lt_of_le j.isLt (by simp)
    refine ⟨⟨j.val, hj_r⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, ?_⟩
    simpa [List.getElem_take] using hxj

/-! ## Private Metadata Read and Decision-Tree Evaluation Helpers -/

private def readCompMeta (a : CompMetaArgs) : Memory.Prog CompMeta := do
  let vi ← Memory.read (a.compMetaBase + 3 * a.idx)
  let mi ← Memory.read (a.compMetaBase + 3 * a.idx + 1)
  let eb ← Memory.read (a.compMetaBase + 3 * a.idx + 2)
  let lb ← Memory.read (a.liftMetaBase + a.idx)
  pure ⟨vi, mi, eb, lb⟩

private def readCompMetaSafe (w : ℕ) (a : CompMetaArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧
  a.compMetaBase + 3 * a.idx + 2 < s.frontier ∧
  a.liftMetaBase + a.idx < s.frontier

private theorem realizes_readCompMeta : Realizes .exact
    readCompMeta WordEncoding.encode WordEncoding.encode
    readCompMetaSafe (fun _ _ => 0) := by
  unfold readCompMeta
  realize
  all_goals
    have h16 := h.1
    have hlt1 := h.2.1
    have hlt2 := h.2.2
    have hfront := hmem.frontier_fits
    fits

private theorem readCompMeta_spec {w : ℕ} (a : CompMetaArgs) {s : Memory.State}
    (h16 : Fits w 16) (hlt1 : a.compMetaBase + 3 * a.idx + 2 < s.frontier)
    (hlt2 : a.liftMetaBase + a.idx < s.frontier) :
    readCompMetaSafe w a s ∧
    Memory.FramedTriple w s (readCompMeta a) 4 ∅ fun res s' =>
      res = ⟨s.mem (a.compMetaBase + 3 * a.idx), s.mem (a.compMetaBase + 3 * a.idx + 1),
        s.mem (a.compMetaBase + 3 * a.idx + 2), s.mem (a.liftMetaBase + a.idx)⟩ ∧
      s' = s := by
  refine ⟨⟨h16, hlt1, hlt2⟩, ?_⟩
  unfold readCompMeta
  framed_triple

private def evalAndLiftNonEmptyRaw (d : EvalAndLiftArgs) : Memory.Prog ℕ := do
  let tmpOut ← Memory.allocDirty (4 * d.numEdges)
  let fLen ← evalDecisionTreeProg ⟨d.tableBase, d.numVerts, d.numEdges, d.edgeBase, tmpOut⟩
  liftEdgesProg ⟨tmpOut, d.liftBase, d.fcBase, d.fcLen, fLen⟩

private def evalAndLiftNonEmptySafe (w : ℕ) (d : EvalAndLiftArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (s.frontier + 4 * d.numEdges) ∧
  let tmpOut := s.frontier
  let s₁ : Memory.State := ⟨s.mem, s.frontier + 4 * d.numEdges⟩
  evalDecisionTreeProgSafe w ⟨d.tableBase, d.numVerts, d.numEdges, d.edgeBase, tmpOut⟩ s₁ ∧
  let fLen := (Memory.spec 0).clientResult s₁
    (evalDecisionTreeProg ⟨d.tableBase, d.numVerts, d.numEdges, d.edgeBase, tmpOut⟩)
  let s₂ := (Memory.spec 0).clientState s₁
    (evalDecisionTreeProg ⟨d.tableBase, d.numVerts, d.numEdges, d.edgeBase, tmpOut⟩)
  liftEdgesProgSafe w ⟨tmpOut, d.liftBase, d.fcBase, d.fcLen, fLen⟩ s₂

private theorem realizes_evalAndLiftNonEmptyRaw : Realizes .exact
    evalAndLiftNonEmptyRaw WordEncoding.encode WordEncoding.encode
    evalAndLiftNonEmptySafe (fun _ _ => 0) := by
  unfold evalAndLiftNonEmptyRaw
  realize [realizes_evalDecisionTreeProg, realizes_liftEdgesProg]
  all_goals first
    | exact h.2.2.1
    | exact h.2.2.2
    | (have h16 := h.1; have hf := h.2.1; have hfront := hmem.frontier_fits; fits)

private def evalAndLiftDTComp (d : EvalAndLiftArgs) : Memory.Prog ℕ :=
  if d.numEdges = 0 then pure d.fcLen else evalAndLiftNonEmptyRaw d

private def evalAndLiftDTCompSafe (w : ℕ) (d : EvalAndLiftArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ (d.numEdges = 0 → Fits w d.fcLen) ∧
  (0 < d.numEdges → evalAndLiftNonEmptySafe w d s)

private theorem realizes_evalAndLiftDTComp : Realizes .exact
    evalAndLiftDTComp WordEncoding.encode WordEncoding.encode
    evalAndLiftDTCompSafe (fun _ _ => 0) := by
  unfold evalAndLiftDTComp
  realize [realizes_evalAndLiftNonEmptyRaw]
  exact h.2.2 (by omega)

private theorem evalAndLiftDTComp_spec {w r0 tableFrontier n : ℕ}
    {r : PartitionRoundWitness n} {tableBase eb lb fcBase fcLen : ℕ} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hr_le : r.numVerts ≤ r0)
    (hlift_inj : Function.Injective r.lift)
    (hverts : ∀ e ∈ r.compGlobal, e.u ∈ r.verts ∧ e.v ∈ r.verts)
    (hnoiso : 1 ≤ r.compLocal.length → r.numVerts ≤ 2 * r.compLocal.length)
    (hsimp : IsSimple (edgeEnds (r.compLocal.map IndexedEdge.toWeighted)))
    (heb : HoldsIndexedEdges eb r.compLocal s.mem)
    (heb_fr : eb + 4 * r.compLocal.length ≤ s.frontier)
    (hlb : ∀ k : Fin r.numVerts, s.mem (lb + k.val) = (r.lift k).val)
    (hlb_fr : lb + r.numVerts ≤ s.frontier)
    (htab : HoldsDTTable r0 tableBase s.mem)
    (htib : DTTableInBounds r0 tableBase tableFrontier s.mem)
    (htf : tableFrontier ≤ s.frontier)
    (hfc_fr : fcBase + 4 * (fcLen + (r.verts.card - 1)) ≤ s.frontier)
    (hlb_fc : lb + r.numVerts ≤ fcBase)
    (_htf_fc : tableFrontier ≤ fcBase)
    (hfit : Fits w (s.frontier + (5 * r.compLocal.length + r.compLocal.length * r0))) :
    let d : EvalAndLiftArgs := ⟨tableBase, r.numVerts, r.compLocal.length, eb, lb, fcBase, fcLen⟩
    let optD := optDepth (edgeEnds (r.compLocal.map IndexedEdge.toWeighted))
    evalAndLiftDTCompSafe w d s ∧
    Memory.FramedTriple w s (evalAndLiftDTComp d) (25 * r.compLocal.length + 15 * optD + 16)
      (Set.Ico (fcBase + 4 * fcLen) (fcBase + 4 * (fcLen + (r.verts.card - 1))))
      fun fcLen' s' =>
        fcLen ≤ fcLen' ∧
        fcLen' ≤ fcLen + (r.verts.card - 1) ∧
        fcLen' ≤ fcLen + r.compLocal.length ∧
        s.frontier ≤ s'.frontier ∧
        s'.frontier ≤ s.frontier + (5 * r.compLocal.length + r.compLocal.length * r0) ∧
        Memory.WellFormed w s' ∧
        (∃ F_i : List (IndexedEdge n),
          F_i.length = fcLen' - fcLen ∧
          F_i.Subperm r.compGlobal ∧
          HoldsIndexedEdges (fcBase + 4 * fcLen) F_i s'.mem ∧
          IsMinSpanningForest (List.map IndexedEdge.toWeighted r.compGlobal)
            (List.map IndexedEdge.toWeighted F_i)) := by
  let d : EvalAndLiftArgs := ⟨tableBase, r.numVerts, r.compLocal.length, eb, lb, fcBase, fcLen⟩
  by_cases hm0 : r.compLocal.length = 0
  · have hloc_nil : r.compLocal = [] := List.eq_nil_of_length_eq_zero hm0
    have hglob_nil : r.compGlobal = [] := by
      simp [PartitionRoundWitness.compGlobal, hloc_nil]
    refine ⟨⟨h16, fun _ => (hfit.of_le (by omega) : Fits w fcLen), fun h => by simp [hm0] at h⟩,
      ?_⟩
    rw [show evalAndLiftDTComp d = pure fcLen by simp [evalAndLiftDTComp, d, hm0]]
    refine Memory.FramedTriple.pure ⟨le_rfl, by omega, by omega, le_rfl, by omega, hwf,
      [], by simp, by simp [hglob_nil], by simp [HoldsIndexedEdges], ?_⟩
    simp only [hglob_nil, List.map_nil]
    exact (isMinSpanningForest_iff_threshold_partition _ _).mpr
      ⟨⟨List.Subperm.refl _, by simp [isAcyclic_nil], rfl⟩, fun _ => rfl⟩
  · have hm_pos : 0 < r.compLocal.length := Nat.pos_of_ne_zero hm0
    have hprog : evalAndLiftDTComp d = evalAndLiftNonEmptyRaw d := by
      simp [evalAndLiftDTComp, d, hm0]
    let tmpOut := s.frontier
    let s₁ : Memory.State := ⟨s.mem, s.frontier + 4 * r.compLocal.length⟩
    have hfit_alloc : Fits w (s.frontier + 4 * r.compLocal.length) := hfit.of_le (by omega)
    have hchoose : r.numVerts.choose 2 ≤ r.compLocal.length * r0 := by
      rw [Nat.choose_two_right]
      exact Nat.div_le_of_le_mul <|
        (Nat.mul_le_mul (hnoiso hm_pos) (by omega)).trans_eq (Nat.mul_assoc 2 _ _)
    let dq : DTQuery := ⟨tableBase, r.numVerts, r.compLocal.length, eb, tmpOut⟩
    have hdt := evalDecisionTreeProg_spec (w := w) (r0 := r0) (tableFrontier := tableFrontier)
      (d := dq) (C := r.compLocal) (s := s₁) h16 ⟨hfit_alloc, hwf.mem_fits⟩ hr_le rfl hsimp heb
      (by dsimp only [s₁, dq]; omega) (by dsimp only [s₁, dq, tmpOut]; omega)
      (Or.inl (by dsimp only [dq, tmpOut]; exact heb_fr)) htab htib
      (htf.trans (by dsimp only [s₁]; omega))
      (fun x hx _ => by dsimp only [dq, tmpOut] at *; omega)
      (hfit.of_le (by dsimp only [s₁, dq]; omega))
    dsimp only at hdt
    obtain ⟨-, -, hmod_dt, hsafe_dt, hwf₂, hs2_fr, -,
      F_loc, hFloc_len, hFloc_sub, hFloc_holds, hFloc_msf⟩ := framedTriple_iff_realization.mp hdt
    set fLen := (Memory.spec 0).clientResult s₁ (evalDecisionTreeProg dq)
    set s₂ := (Memory.spec 0).clientState s₁ (evalDecisionTreeProg dq)
    have hs2_ge : s.frontier + 4 * r.compLocal.length ≤ s₂.frontier := hmod_dt.1
    have hlb2 : ∀ k : Fin r.numVerts, s₂.mem (lb + k.val) = (r.lift k).val := fun k =>
      (hmod_dt.mem_eq_of_not_mem (by dsimp only [s₁]; omega)
        (by simp only [Set.mem_Ico, not_and, not_lt, dq, tmpOut]; omega)).trans (hlb k)
    let F_i := F_loc.map fun e => (⟨r.lift e.u, r.lift e.v, e.weight, e.id⟩ : IndexedEdge n)
    have hFi_sub : F_i.Subperm r.compGlobal := List.subperm_map _ hFloc_sub
    have hFi_msf : IsMinSpanningForest (List.map IndexedEdge.toWeighted r.compGlobal)
        (List.map IndexedEdge.toWeighted F_i) := by
      have hm_eq : List.map IndexedEdge.toWeighted F_i =
          contractEdgeList r.lift (List.map IndexedEdge.toWeighted F_loc) := by
        simp [F_i, contractEdgeList, List.map_map, Function.comp, contractEdge,
          IndexedEdge.toWeighted]
      rw [hm_eq]
      exact compactVertices_isMinSpanningForest hlift_inj rfl hFloc_msf
    have hFi_card : F_i.length ≤ r.verts.card - 1 := by
      have hsub_mem : ∀ e ∈ List.map IndexedEdge.toWeighted F_i, e.u ∈ r.verts ∧ e.v ∈ r.verts := by
        intro e he
        rw [List.mem_map] at he
        obtain ⟨e', he', rfl⟩ := he
        exact hverts e' (hFi_sub.subset he')
      have hacyc : IsAcyclic (List.map IndexedEdge.toWeighted F_i) := hFi_msf.1.2.1
      simpa using isAcyclic_length_le_finset_sub_one r.verts _ hacyc hsub_mem
    have hFloc_card : F_loc.length ≤ r.verts.card - 1 := by simpa [F_i] using hFi_card
    have hF_le : F_loc.length ≤ r.compLocal.length := hFloc_sub.length_le
    have hdisj_lift : tmpOut + 4 * F_loc.length ≤ fcBase + 4 * fcLen ∨
        fcBase + 4 * (fcLen + F_loc.length) ≤ tmpOut :=
      Or.inr (by dsimp only [tmpOut]; omega)
    have hFloc_end : tmpOut + 4 * F_loc.length ≤ s₂.frontier := by dsimp only [tmpOut]; omega
    have hfc_end : fcBase + 4 * (fcLen + F_loc.length) ≤ s₂.frontier := by omega
    have hlift := liftEdgesProg_spec (w := w) (nLoc := r.numVerts) (nGlob := n)
      (srcBase := tmpOut) (liftBase := lb) (dstBase := fcBase) (dstOff := fcLen)
      (C := F_loc) (lift := r.lift) (s := s₂) h16 hwf₂ hFloc_holds hFloc_end
      hlb2 (by omega) hfc_end hdisj_lift (Or.inl (by omega))
    have hsafe_l : liftEdgesProgSafe w ⟨tmpOut, lb, fcBase, fcLen, F_loc.length⟩ s₂ := by
      refine ⟨h16, hFloc_end, hdisj_lift, fun k hk => ?_, hfc_end⟩
      obtain ⟨hu, hv, _, _⟩ := hFloc_holds k hk
      rw [hu, hv]
      have hu_lt := F_loc[k].u.isLt
      have hv_lt := F_loc[k].v.isLt
      dsimp only [dq] at hu_lt hv_lt
      dsimp only
      exact ⟨by omega, by omega⟩
    refine ⟨⟨h16, fun h => by dsimp only [d] at h; omega, fun _ => ?_⟩, ?_⟩
    · refine ⟨h16, hfit_alloc, hsafe_dt, ?_⟩
      change liftEdgesProgSafe w ⟨tmpOut, lb, fcBase, fcLen, fLen⟩ s₂
      rw [← hFloc_len]; exact hsafe_l
    rw [hprog]
    refine Memory.FramedTriple.drop_fresh (Memory.FramedTriple.mono
      (Memory.FramedTriple.allocDirty_bind hfit_alloc
        (Memory.FramedTriple.seq (c₂ := 10 * F_loc.length) hdt (by region_omega) ?_))
      (by omega) fun _ _ => id)
    change Memory.FramedTriple w s₂ (liftEdgesProg ⟨tmpOut, lb, fcBase, fcLen, fLen⟩) _ _ _
    rw [← hFloc_len]
    refine (hlift.frame_mono ?_).mono le_rfl ?_
    · region_omega
    rintro res s' ⟨hres, hfr, hwf', hholds⟩
    dsimp only [s₁, dq] at hs2_fr
    exact ⟨by omega, by omega, by omega, by omega, by omega, hwf', F_i, by simp [F_i]; omega,
      hFi_sub, by simpa [F_i] using hholds, hFi_msf⟩

/-! ## Partition Decision-Tree Evaluation Loop (`pr02EvalDTLoop`) -/

private def pr02EvalDTLoopStep (p : EvalDTLoopArgs × EvalDTLoopState) :
    Memory.Prog EvalDTLoopState := do
  let env := p.1
  let st := p.2
  let cm ← readCompMeta ⟨env.compMetaBase, env.liftMetaBase, st.idx⟩
  let fcLen' ← evalAndLiftDTComp
    ⟨env.tableBase, cm.numVerts, cm.numEdges, cm.edgeBase, cm.liftBase, env.fcBase, st.fcLen⟩
  pure ⟨st.idx + 1, fcLen'⟩

private def pr02EvalDTLoopStepSafe (w : ℕ) (p : EvalDTLoopArgs × EvalDTLoopState)
    (s : Memory.State) : Prop :=
  let env := p.1
  let st := p.2
  Fits w 16 ∧ Fits w (st.idx + 1) ∧
  readCompMetaSafe w ⟨env.compMetaBase, env.liftMetaBase, st.idx⟩ s ∧
  let cm := (Memory.spec 0).clientResult s
    (readCompMeta ⟨env.compMetaBase, env.liftMetaBase, st.idx⟩)
  let s₁ := (Memory.spec 0).clientState s
    (readCompMeta ⟨env.compMetaBase, env.liftMetaBase, st.idx⟩)
  evalAndLiftDTCompSafe w
    ⟨env.tableBase, cm.numVerts, cm.numEdges, cm.edgeBase, cm.liftBase, env.fcBase, st.fcLen⟩ s₁

private theorem realizes_pr02EvalDTLoopStep : Realizes .exact
    pr02EvalDTLoopStep
    (appendWords (WordEncoding.encode (α := EvalDTLoopArgs))
      (WordEncoding.encode (α := EvalDTLoopState)))
    (WordEncoding.encode (α := EvalDTLoopState))
    pr02EvalDTLoopStepSafe (fun _ _ => 0) := by
  unfold pr02EvalDTLoopStep
  realize [realizes_readCompMeta, realizes_evalAndLiftDTComp]
  all_goals first
    | exact h.2.2.1
    | exact h.2.2.2
    | (have h16 := h.1; have hf := h.2.1; have hfront := hmem.frontier_fits; fits)

/-- Evaluate all `env.numRounds` simple partition components via the precomputed decision-tree
table `env.tableBase`, lift each component MSF through its vertex-lift array, and concatenate the
global MSF edges into `env.fcBase`, returning the total edge count. -/
def pr02EvalDTLoop (env : EvalDTLoopArgs) : Memory.Prog ℕ := do
  let res ← iterate pr02EvalDTLoopStep env env.numRounds ⟨0, 0⟩
  pure res.fcLen

/-- Safety domain for `pr02EvalDTLoop`. -/
def pr02EvalDTLoopSafe (w : ℕ) (env : EvalDTLoopArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧
  iterationSafe pr02EvalDTLoopStep pr02EvalDTLoopStepSafe w env env.numRounds ⟨0, 0⟩ s

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `pr02EvalDTLoop`. -/
theorem realizes_pr02EvalDTLoop : Realizes .exact
    pr02EvalDTLoop WordEncoding.encode WordEncoding.encode
    pr02EvalDTLoopSafe (fun _ _ => 0) := by
  unfold pr02EvalDTLoop
  realize [realizes_pr02EvalDTLoopStep]
  exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)

/-- Framed specification for `pr02EvalDTLoop`: evaluates all partition components via
`evalDecisionTreeProg` and lifts their MSFs into `fcBase`, modifying only
`Set.Ico fcBase (fcBase + 4 * n)`, in at most `25 * m' + 15 * optDepthMN m' n + 20 * n` memory
operations. -/
theorem pr02EvalDTLoop_spec {w r0 tableFrontier n m' : ℕ}
    {rounds : List (PartitionRoundWitness n)} {H_rem : List (IndexedEdge n)}
    {es' : List (IndexedEdge n)}
    {tableBase compMetaBase liftMetaBase fcBase : ℕ} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hsimp_es' : IsSimple (edgeEnds (es'.map IndexedEdge.toWeighted)))
    (hperm : ((rounds.flatMap PartitionRoundWitness.compGlobal) ++ H_rem ++
      (rounds.flatMap PartitionRoundWitness.corrEdges)).Perm es')
    (hes'_len : es'.length ≤ m')
    (hrounds_le : rounds.length ≤ n)
    (htab : HoldsDTTable r0 tableBase s.mem)
    (htib : DTTableInBounds r0 tableBase tableFrontier s.mem)
    (htf_fc : tableFrontier ≤ fcBase)
    (hmeta_fc : compMetaBase + 3 * rounds.length ≤ fcBase)
    (hlift_fc : liftMetaBase + rounds.length ≤ fcBase)
    (hfc_s : fcBase + 4 * n ≤ s.frontier)
    (hrounds_meta : PartitionRoundMeta r0 compMetaBase liftMetaBase rounds s.mem)
    (hrounds_fc : ∀ i : Fin rounds.length,
      let r := rounds[i.val]'i.isLt
      s.mem (compMetaBase + 3 * i.val + 2) + 4 * r.compLocal.length ≤ fcBase ∧
      s.mem (liftMetaBase + i.val) + r.numVerts ≤ fcBase)
    (hfit : Fits w (s.frontier + 5 * m' + m' * r0)) :
    let env : EvalDTLoopArgs := ⟨rounds.length, tableBase, compMetaBase, liftMetaBase, fcBase⟩
    pr02EvalDTLoopSafe w env s ∧
    Memory.FramedTriple w s (pr02EvalDTLoop env)
      (25 * m' + 15 * optDepthMN m' n + 20 * n) (Set.Ico fcBase (fcBase + 4 * n))
      fun fcLen s' =>
        fcLen ≤ n ∧
        s.frontier ≤ s'.frontier ∧
        s'.frontier ≤ s.frontier + 5 * m' + m' * r0 ∧
        Memory.WellFormed w s' ∧
        ∃ F_comps : List (List (IndexedEdge n)),
          ∃ (hF_len : F_comps.length = rounds.length),
            F_comps.flatten.length = fcLen ∧
            HoldsIndexedEdges fcBase F_comps.flatten s'.mem ∧
            ∀ i : Fin rounds.length,
              (F_comps[i.val]'(by omega)).Subperm rounds[i.val].compGlobal ∧
              IsMinSpanningForest
                (rounds[i.val].compGlobal.map IndexedEdge.toWeighted)
                ((F_comps[i.val]'(by omega)).map IndexedEdge.toWeighted) := by
  have hinter : ∀ i : Fin rounds.length,
      (rounds[i.val].verts ∩ (Finset.univ.filter fun j : Fin rounds.length =>
        j.val < i.val).biUnion (fun j => rounds[j.val].verts)).card ≤ 1 :=
    hrounds_meta.inter_prev_card_le_one
  have hsum_edges_le : (rounds.map fun r => r.compLocal.length).sum ≤ m' := by
    have hperm_len := hperm.length_eq
    simp only [List.length_append, List.length_flatMap, PartitionRoundWitness.compGlobal,
      List.length_map] at hperm_len
    omega
  have hmul_edges_le : (rounds.map fun r => r.compLocal.length).sum * r0 ≤ m' * r0 :=
    Nat.mul_le_mul_right r0 hsum_edges_le
  have hfit_tot : Fits w (s.frontier + 5 * (rounds.map fun r => r.compLocal.length).sum +
      (rounds.map fun r => r.compLocal.length).sum * r0) :=
    hfit.of_le (by omega)
  have hopt_sum : (rounds.map fun r =>
        optDepth (edgeEnds (r.compLocal.map IndexedEdge.toWeighted))).sum ≤
      optDepthMN m' n := by
    have hsub_es' : (rounds.flatMap PartitionRoundWitness.compGlobal).Subperm es' :=
      (List.sublist_append_left _ _).subperm.trans
        ((List.sublist_append_left _ _).subperm.trans hperm.subperm)
    have hopt1 := partition_optDepth_sum_le hsimp_es' hsub_es' fun i =>
      ⟨hrounds_meta.lift_injective i, hrounds_meta.compGlobal_verts i,
       hrounds_meta.inter_prev_card_le_one i⟩
    exact hopt1.trans (optDepthMN_mono_m hes'_len)
  let env : EvalDTLoopArgs := ⟨rounds.length, tableBase, compMetaBase, liftMetaBase, fcBase⟩
  let S : Set ℕ := Set.Ico fcBase (fcBase + 4 * n)
  let inv (k : ℕ) (st : EvalDTLoopState) (t : Memory.State) : Prop :=
    st.idx = k ∧
    ∃ (hk_le : k ≤ rounds.length),
    st.fcLen ≤ ((rounds.take k).map fun r => r.verts.card - 1).sum ∧
    t.frontier ≤ s.frontier + 5 * ((rounds.take k).map fun r => r.compLocal.length).sum +
      ((rounds.take k).map fun r => r.compLocal.length).sum * r0 ∧
    Memory.WellFormed w t ∧
    ∃ F_comps : List (List (IndexedEdge n)),
      ∃ (hF_len : F_comps.length = k),
        F_comps.flatten.length = st.fcLen ∧
        HoldsIndexedEdges fcBase F_comps.flatten t.mem ∧
        ∀ i (hi : i < k),
          (F_comps[i]'(by omega)).Subperm (rounds[i]'(by omega)).compGlobal ∧
          IsMinSpanningForest
            ((rounds[i]'(by omega)).compGlobal.map IndexedEdge.toWeighted)
            ((F_comps[i]'(by omega)).map IndexedEdge.toWeighted)
  let pot (k : ℕ) : ℕ :=
    25 * ((rounds.drop k).map fun r => r.compLocal.length).sum +
      15 * ((rounds.drop k).map fun r =>
        optDepth (edgeEnds (r.compLocal.map IndexedEdge.toWeighted))).sum
  have hstep : ∀ k < rounds.length, ∀ st t, inv k st t → Memory.Modifies S s t →
      pr02EvalDTLoopStepSafe w (env, st) t ∧ ∃ c, c + pot (k + 1) ≤ pot k + 20 ∧
        Memory.FramedTriple w t (pr02EvalDTLoopStep (env, st)) c S (inv (k + 1)) := by
    intro k hk st t ⟨hidx, _, hfc_le, ht_fr, htwf, F_comps, hF_len, hF_flat, hF_holds, hF_msf⟩
      hmod
    have hs_t : s.frontier ≤ t.frontier := hmod.1
    have hframe : ∀ a < fcBase, t.mem a = s.mem a := fun a ha =>
      hmod.mem_eq_of_not_mem (by omega) (by simp only [S, Set.mem_Ico]; omega)
    rcases st with ⟨idx, fcLen⟩
    dsimp only at hidx hfc_le hF_flat ⊢
    subst idx
    let r := rounds[k]'hk
    let eb := s.mem (compMetaBase + 3 * k + 2)
    let lb := s.mem (liftMetaBase + k)
    obtain ⟨heb_fc, hlb_fc⟩ := hrounds_fc ⟨k, hk⟩
    change eb + 4 * r.compLocal.length ≤ fcBase at heb_fc
    change lb + r.numVerts ≤ fcBase at hlb_fc
    have htab_t : HoldsDTTable r0 tableBase t.mem :=
      htab.congr htib (fun a ha => hframe a (ha.trans_le htf_fc))
    have htib_t : DTTableInBounds r0 tableBase tableFrontier t.mem :=
      htib.mono le_rfl (fun a ha => hframe a (ha.trans_le htf_fc))
    have heb_t : HoldsIndexedEdges eb r.compLocal t.mem :=
      (hrounds_meta.holdsEdges ⟨k, hk⟩).congr fun a _ ha => hframe a (by omega)
    have hlb_t : ∀ j : Fin r.numVerts, t.mem (lb + j.val) = (r.lift j).val := fun j =>
      (hframe (lb + j.val) (by omega)).trans (hrounds_meta.lift_eq ⟨k, hk⟩ j)
    have hsum_succ (f : PartitionRoundWitness n → ℕ) :
        ((rounds.take (k + 1)).map f).sum = ((rounds.take k).map f).sum + f r := by
      rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]; simp [r]
    have hsum_take1 : ((rounds.take (k + 1)).map fun x => x.verts.card - 1).sum ≤ n :=
      sum_verts_sub_one_take_le rounds hinter (k + 1)
    have hsum_take1_eq := hsum_succ fun x => x.verts.card - 1
    have hsum_edges1_eq := hsum_succ fun x => x.compLocal.length
    have hsum_edges1 : ((rounds.take k).map fun x => x.compLocal.length).sum +
        r.compLocal.length ≤ (rounds.map fun x => x.compLocal.length).sum := hsum_edges1_eq ▸
      List.Sublist.sum_le_sum ((List.take_sublist (k + 1) rounds).map _) (fun _ _ => Nat.zero_le _)
    obtain ⟨hsafe_rc, hrc_ft⟩ := readCompMeta_spec (w := w) ⟨compMetaBase, liftMetaBase, k⟩
      (s := t) h16 (by dsimp only; omega) (by dsimp only; omega)
    obtain ⟨-, -, -, hres_rc, hst_rc⟩ := framedTriple_iff_realization.mp hrc_ft
    have hres_rc' : (Memory.spec 0).clientResult t
        (readCompMeta ⟨compMetaBase, liftMetaBase, k⟩) =
        ⟨r.numVerts, r.compLocal.length, eb, lb⟩ := by
      rw [hres_rc, (hframe _ (by omega)).trans (hrounds_meta.numVerts_eq ⟨k, hk⟩),
        (hframe _ (by omega)).trans (hrounds_meta.numEdges_eq ⟨k, hk⟩),
        hframe (compMetaBase + 3 * k + 2) (by omega), hframe (liftMetaBase + k) (by omega)]
    have hfit_eval : Fits w (t.frontier + (5 * r.compLocal.length + r.compLocal.length * r0)) :=
      hfit_tot.of_le (by linarith [Nat.mul_le_mul_right r0 hsum_edges1])
    obtain ⟨hsafe_ev, hev_ft⟩ := evalAndLiftDTComp_spec (w := w) (r0 := r0)
      (tableFrontier := tableFrontier) (n := n) (r := r) (tableBase := tableBase) (eb := eb)
      (lb := lb) (fcBase := fcBase) (fcLen := fcLen) h16 htwf (hrounds_meta.numVerts_le ⟨k, hk⟩)
      (hrounds_meta.lift_injective ⟨k, hk⟩) (hrounds_meta.compGlobal_verts ⟨k, hk⟩)
      (hrounds_meta.numVerts_le_two_mul ⟨k, hk⟩) (hrounds_meta.isSimple ⟨k, hk⟩) heb_t
      (by omega) hlb_t (by omega) htab_t htib_t (by omega) (by omega) (by omega) htf_fc hfit_eval
    have hfit_k1 : Fits w (k + 1) := hfit_tot.of_le (by omega)
    refine ⟨⟨h16, hfit_k1, hsafe_rc, ?_⟩, 4 + ((25 * r.compLocal.length +
      15 * optDepth (edgeEnds (r.compLocal.map IndexedEdge.toWeighted)) + 16) + 0), ?_, ?_⟩
    · dsimp only [env]
      rw [hres_rc', hst_rc]
      exact hsafe_ev
    · dsimp only [pot]
      rw [show rounds.drop k = r :: rounds.drop (k + 1) from List.drop_eq_getElem_cons hk,
        List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      omega
    dsimp only [pr02EvalDTLoopStep, env]
    refine Memory.FramedTriple.seq hrc_ft (Set.empty_subset _) ?_
    rw [hres_rc', hst_rc]
    refine Memory.FramedTriple.call hev_ft ?_ fun fcLen' t' hpost hm => ?_
    · region_omega
    obtain ⟨hfcl_le, hfcl_ub, -, hs'_ge, hs'_fr, hwf', F_k, hFk_len, hFk_sub, hFk_holds,
      hFk_msf⟩ := hpost
    have hF_holds_t' : HoldsIndexedEdges fcBase F_comps.flatten t'.mem :=
      hF_holds.congr fun a ha ha2 => by
        rw [hF_flat] at ha2
        exact hm.mem_eq_of_not_mem (by omega) (by simp only [Set.mem_Ico, not_and, not_lt]; omega)
    have hF_holds' : HoldsIndexedEdges fcBase (F_comps ++ [F_k]).flatten t'.mem := by
      rw [List.flatten_concat]
      rw [← hF_flat] at hFk_holds
      exact holdsIndexedEdges_append hF_holds_t' hFk_holds
    have hF_flat' : (F_comps ++ [F_k]).flatten.length = fcLen' := by
      rw [List.flatten_concat, List.length_append, hF_flat, hFk_len]; omega
    refine Memory.FramedTriple.pure ⟨rfl, by omega,
      by change fcLen' ≤ fcLen + (r.verts.card - 1) at hfcl_ub
         linarith [hfcl_ub, hfc_le, hsum_take1_eq],
      by rw [hsum_edges1_eq]; linarith [hs'_fr, ht_fr], hwf',
      F_comps ++ [F_k], by simp [hF_len], hF_flat', hF_holds', fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
    · rw [List.getElem_append_left (by omega)]
      exact hF_msf i hik
    · rw [List.getElem_append_right (by omega)]
      simpa [hF_len] using ⟨hFk_sub, hFk_msf⟩
  have hinv0 : inv 0 ⟨0, 0⟩ s :=
    ⟨rfl, Nat.zero_le _, by simp, by simp, hwf, [], rfl, rfl,
      by simp [HoldsIndexedEdges], fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨hsafe_it, hit⟩ := Memory.FramedTriple.iterate_potential (Q := inv rounds.length) pot inv
    hinv0 hstep fun _ _ h _ => h
  have hsum_le : (rounds.map fun r => r.verts.card - 1).sum ≤ n := by
    simpa using sum_verts_sub_one_take_le rounds hinter rounds.length
  refine ⟨⟨h16, hsafe_it⟩, Memory.FramedTriple.mono (Memory.FramedTriple.call (c₂ := 0) hit
    subset_rfl fun st t hinv hm => Memory.FramedTriple.pure ?_) ?_ fun _ _ => id⟩
  · obtain ⟨_, _, hfc_le, hs'_fr, hwf', F_comps, hF_len, hF_flat, hF_holds, hF_msf⟩ := hinv
    rw [List.take_length] at hfc_le hs'_fr
    exact ⟨hfc_le.trans hsum_le, hm.1, by linarith [hs'_fr, hsum_edges_le, hmul_edges_le], hwf',
      F_comps, hF_len, hF_flat, hF_holds, fun i => hF_msf i.val i.isLt⟩
  · simp only [pot, List.drop_zero]
    linarith [hopt_sum, hsum_edges_le, hrounds_le]

/-! ## Remainder-Graph Contraction and MSF Solver (`pr02SolveHRemProg`) -/

private def pr02SolveHRemPrep (d : SolveHRemArgs) : Memory.Prog CompactResult := do
  let retagBase ← retagIndexedProg ⟨d.hRemBase, d.hRemLen⟩
  let conglomEdgeBase ← contractEdgesProg ⟨d.hRemLen, retagBase, d.conglomBase⟩
  compactVerticesProg ⟨d.numConglom, d.hRemLen, conglomEdgeBase⟩

private def pr02SolveHRemPrepSafe (w : ℕ) (d : SolveHRemArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧
  retagIndexedProgSafe w ⟨d.hRemBase, d.hRemLen⟩ s ∧
  let rb := (Memory.spec 0).clientResult s (retagIndexedProg ⟨d.hRemBase, d.hRemLen⟩)
  let s₁ := (Memory.spec 0).clientState s (retagIndexedProg ⟨d.hRemBase, d.hRemLen⟩)
  Fits w (s₁.frontier + 4 * d.hRemLen) ∧
  (∀ j < d.hRemLen, rb + 4 * j + 3 < s₁.frontier ∧
    d.conglomBase + s₁.mem (rb + 4 * j) < s₁.frontier ∧
    d.conglomBase + s₁.mem (rb + 4 * j + 1) < s₁.frontier) ∧
  let ceb := (Memory.spec 0).clientResult s₁
    (contractEdgesProg ⟨d.hRemLen, rb, d.conglomBase⟩)
  let s₂ := (Memory.spec 0).clientState s₁
    (contractEdgesProg ⟨d.hRemLen, rb, d.conglomBase⟩)
  ceb + 4 * d.hRemLen ≤ s₂.frontier ∧
  Fits w (s₂.frontier + (d.numConglom + 4 * d.hRemLen + 1)) ∧
  ∀ j < d.hRemLen,
    s₂.mem (ceb + 4 * j) < d.numConglom ∧ s₂.mem (ceb + 4 * j + 1) < d.numConglom

private theorem realizes_pr02SolveHRemPrep : Realizes .exact
    pr02SolveHRemPrep WordEncoding.encode WordEncoding.encode
    pr02SolveHRemPrepSafe (fun _ _ => 0) := by
  unfold pr02SolveHRemPrep
  realize [realizes_retagIndexedProg, realizes_contractEdgesProg, realizes_compactVerticesProg]
  all_goals
    dsimp only [pr02SolveHRemPrepSafe] at h
    rcases h with ⟨h16, hr, hfit1, hb1, hceb, hfit2, hb2⟩
    first
    | exact h16
    | exact hr
    | exact hfit1
    | exact hb1
    | exact hceb
    | exact hfit2
    | exact hb2

private def pr02SolveHRemNonEmpty (d : SolveHRemArgs) : Memory.Prog SolveHRemResult := do
  let compRes ← pr02SolveHRemPrep d
  let denseRes ← denseCaseProg ⟨compRes.numVertices, d.hRemLen, compRes.edgeBase⟩
  let liftBase ← liftHRemProg ⟨d.hRemBase, denseRes.edgeBase, denseRes.numEdges⟩
  pure ⟨liftBase, denseRes.numEdges⟩

private def pr02SolveHRemNonEmptySafe (w : ℕ) (d : SolveHRemArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧
  pr02SolveHRemPrepSafe w d s ∧
  let cr := (Memory.spec 0).clientResult s (pr02SolveHRemPrep d)
  let s₁ := (Memory.spec 0).clientState s (pr02SolveHRemPrep d)
  Fits w 16 ∧ cr.edgeBase + 4 * d.hRemLen ≤ s₁.frontier ∧
  Fits w (s₁.frontier + (21 * d.hRemLen + 8 * cr.numVertices +
    76 * d.hRemLen * Nat.iterClogBeta ((2 * d.hRemLen) / cr.numVertices) cr.numVertices + 3)) ∧
  (∀ j < d.hRemLen,
    s₁.mem (cr.edgeBase + 4 * j) < cr.numVertices ∧
    s₁.mem (cr.edgeBase + 4 * j + 1) < cr.numVertices) ∧
  let dr := (Memory.spec 0).clientResult s₁
    (denseCaseProg ⟨cr.numVertices, d.hRemLen, cr.edgeBase⟩)
  let s₂ := (Memory.spec 0).clientState s₁
    (denseCaseProg ⟨cr.numVertices, d.hRemLen, cr.edgeBase⟩)
  liftHRemProgSafe w ⟨d.hRemBase, dr.edgeBase, dr.numEdges⟩ s₂

private theorem realizes_pr02SolveHRemNonEmpty : Realizes .exact
    pr02SolveHRemNonEmpty WordEncoding.encode WordEncoding.encode
    pr02SolveHRemNonEmptySafe (fun _ _ => 0) := by
  unfold pr02SolveHRemNonEmpty
  realize [realizes_pr02SolveHRemPrep, realizes_denseCaseProg, realizes_liftHRemProg]
  all_goals
    dsimp only [pr02SolveHRemNonEmptySafe] at h
    rcases h with ⟨h16, hprep, h16d, hcr_eb, hfitd, hed_d, hlift⟩
    first
    | exact h16
    | exact hprep
    | exact hcr_eb
    | exact hfitd
    | exact hed_d
    | exact hlift

/-- Contract remaining uncorrupted edges `H_rem` along the conglomerate map `conglomBase`, solve
the resulting dense contracted graph with `denseCaseProg`, and lift the selected original `H_rem`
edges into a freshly allocated stride-4 edge array returned as a `SolveHRemResult`. -/
def pr02SolveHRemProg (a : SolveHRemArgs) : Memory.Prog SolveHRemResult :=
  if a.hRemLen = 0 then pure ⟨a.hRemBase, 0⟩ else pr02SolveHRemNonEmpty a

/-- Safety domain for `pr02SolveHRemProg`. -/
def pr02SolveHRemProgSafe (w : ℕ) (a : SolveHRemArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ (a.hRemLen = 0 → Fits w a.hRemBase) ∧
  (0 < a.hRemLen → pr02SolveHRemNonEmptySafe w a s)

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `pr02SolveHRemProg`. -/
theorem realizes_pr02SolveHRemProg : Realizes .exact
    pr02SolveHRemProg WordEncoding.encode WordEncoding.encode
    pr02SolveHRemProgSafe (fun _ _ => 0) := by
  unfold pr02SolveHRemProg
  realize [realizes_pr02SolveHRemNonEmpty]
  exact h.2.2 (by omega)

/-- Framed specification for `pr02SolveHRemProg`: contracts `H_rem` onto conglomerate vertices,
computes a contracted MSF via `denseCaseProg`, and emits the lifted `H_lift ⊆ H_rem` into a fresh
stride-4 edge array (`SolveHRemResult`) in at most `3659 * H_rem.length + 17801 * n' + 16` memory
operations while preserving all cells below `s.frontier` (`Modifies ∅`). -/
theorem pr02SolveHRemProg_spec {w n' nConglom n₀ r0 hRemBase conglomBase : ℕ}
    {rounds : List (PartitionRoundWitness n')} {H_rem : List (IndexedEdge n')}
    {conglomFn : Fin n' → Fin nConglom} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hn'_le : n' ≤ n₀) (hnConglom_le : nConglom ≤ n')
    (hr0_log : max 1 (Nat.iterLog 3 n₀) ≤ r0)
    (hrem_holds : HoldsIndexedEdges hRemBase H_rem s.mem)
    (hrem_lt : hRemBase + 4 * H_rem.length ≤ s.frontier)
    (hconglom_mem : ∀ u : Fin n', s.mem (conglomBase + u.val) = (conglomFn u).val)
    (hconglom_lt : conglomBase + n' ≤ s.frontier)
    (hcov : ∀ x : Fin n', ∃ r ∈ rounds, x ∈ r.verts)
    (hconglom_rel : ∀ x y : Fin n', conglomFn x = conglomFn y ↔
      (edgePartition (rounds.flatMap fun r => r.tree.treeEdges)).rel x y = true)
    (hstop : ∀ i : Fin rounds.length,
      r0 ≤ (rounds[i.val]'i.isLt).verts.card ∨
      (∃ j : Fin rounds.length, j.val < i.val ∧
        ((rounds[i.val]'i.isLt).verts ∩ (rounds[j.val]'j.isLt).verts).Nonempty) ∨
      ((∀ j : Fin rounds.length, j ≠ i →
        ¬((rounds[i.val]'i.isLt).verts ∩ (rounds[j.val]'j.isLt).verts).Nonempty) ∧
        ∀ e ∈ H_rem, e.u ∉ (rounds[i.val]'i.isLt).verts ∧
          e.v ∉ (rounds[i.val]'i.isLt).verts))
    (hfit : Fits w (s.frontier + 341 * H_rem.length + 1529 * n' + 3)) :
    let d : SolveHRemArgs := ⟨nConglom, hRemBase, H_rem.length, conglomBase⟩
    pr02SolveHRemProgSafe w d s ∧
    Memory.FramedTriple w s (pr02SolveHRemProg d)
      (3659 * H_rem.length + 17801 * n' + 16) ∅ fun res s' =>
        res.edgeBase + 4 * res.numEdges ≤ s'.frontier ∧
        res.numEdges * r0 ≤ n' ∧
        res.numEdges ≤ H_rem.length ∧
        s.frontier ≤ s'.frontier ∧
        s'.frontier ≤ s.frontier + 341 * H_rem.length + 1529 * n' + 3 ∧
        Memory.WellFormed w s' ∧
        ∃ H_lift : List (IndexedEdge n'),
          H_lift.length = res.numEdges ∧
          HoldsIndexedEdges res.edgeBase H_lift s'.mem ∧
          H_lift.Subperm H_rem ∧
          IsMinSpanningForest
            (contractEdgeList conglomFn (H_rem.map IndexedEdge.toWeighted))
            (contractEdgeList conglomFn (H_lift.map IndexedEdge.toWeighted)) := by
  let d : SolveHRemArgs := ⟨nConglom, hRemBase, H_rem.length, conglomBase⟩
  by_cases hm0 : H_rem.length = 0
  · have hnil : H_rem = [] := List.eq_nil_of_length_eq_zero hm0
    subst hnil
    refine ⟨⟨h16, fun _ => (hfit.of_le (by omega) : Fits w hRemBase), fun h => by simp at h⟩, ?_⟩
    rw [show pr02SolveHRemProg d = pure ⟨hRemBase, 0⟩ by simp [pr02SolveHRemProg, d]]
    refine Memory.FramedTriple.pure ⟨by simpa using hrem_lt, by simp, Nat.zero_le _, le_rfl,
      by omega, hwf, [], rfl, fun _ hi => by simp at hi, List.Subperm.refl _, ?_⟩
    simp only [contractEdgeList, List.map_nil]
    exact (isMinSpanningForest_iff_threshold_partition _ _).mpr
      ⟨⟨List.Subperm.refl _, by simp [isAcyclic_nil], rfl⟩, fun _ => rfl⟩
  · have hprog_ne : pr02SolveHRemProg d = pr02SolveHRemNonEmpty d := by
      simp [pr02SolveHRemProg, d, hm0]
    -- Retag `H_rem` with list indices as edge identifiers.
    let H_retag := H_rem.mapIdx fun i e => (⟨e.u, e.v, e.weight, i⟩ : IndexedEdge n')
    have h1 := retagIndexedProg_spec (w := w) (srcBase := hRemBase) (es := H_rem) (s := s)
      h16 hwf hrem_holds hrem_lt (hfit.of_le (by omega))
    obtain ⟨-, -, hmod1, hrb_eq, hs1_fr, hwf1, hholds1⟩ := framedTriple_iff_realization.mp h1
    set rb := (Memory.spec 0).clientResult s (retagIndexedProg ⟨hRemBase, H_rem.length⟩) with hrb
    set s₁ := (Memory.spec 0).clientState s (retagIndexedProg ⟨hRemBase, H_rem.length⟩) with hs₁
    -- Contract endpoints onto conglomerate labels.
    have h2 := contractEdgesProg_spec (w := w) (n' := nConglom) (edgeBase := rb)
      (compBase := conglomBase) (es := H_retag) (compFn := fun u => (conglomFn u).val)
      (s := s₁) h16 hwf1 hholds1 (by simp [H_retag, hrb_eq, hs1_fr])
      (fun u => (hmod1.mem_eq_of_not_mem (by omega) (Set.notMem_empty _)).trans (hconglom_mem u))
      (by omega) (fun e _ => ⟨(conglomFn e.u).isLt, (conglomFn e.v).isLt⟩)
      (hfit.of_le (by simp [H_retag, hs1_fr]; omega))
    simp only [H_retag, List.length_mapIdx] at h2
    obtain ⟨-, -, hmod2, hceb_eq, hs2_fr, hwf2, H_conglom, hHcon_len, hholds2,
      hHcon_entries⟩ := framedTriple_iff_realization.mp h2
    set ceb := (Memory.spec 0).clientResult s₁
      (contractEdgesProg ⟨H_rem.length, rb, conglomBase⟩) with hceb
    set s₂ := (Memory.spec 0).clientState s₁
      (contractEdgesProg ⟨H_rem.length, rb, conglomBase⟩) with hs₂
    -- The contracted list is `H_rem` relabelled by `conglomFn`, with list indices as identifiers.
    have hHc : H_conglom = H_rem.mapIdx fun i e =>
        (⟨conglomFn e.u, conglomFn e.v, e.weight, i⟩ : IndexedEdge nConglom) := by
      refine List.ext_getElem (by simp [hHcon_len]) fun i hi hi' => ?_
      obtain ⟨hu, hv, hw, hid⟩ := hHcon_entries i (by omega) hi
      simp only [List.getElem_mapIdx] at hu hv hw hid ⊢
      cases hce : H_conglom[i]
      simp only [hce] at hu hv hw hid
      simp only [IndexedEdge.mk.injEq]
      exact ⟨Fin.ext hu, Fin.ext hv, hw, hid⟩
    -- Compact the conglomerate labels to the active ones.
    have h3 := compactVerticesProg_spec (w := w) (n := nConglom) (edgeBase := ceb)
      (es := H_conglom) (s := s₂) h16 hwf2 hholds2 (by rw [hceb_eq, hs2_fr, hHcon_len])
      (hfit.of_le (by rw [hs2_fr, hs1_fr, hHcon_len]; omega))
    rw [hHcon_len] at h3
    have h3_fr := framedTriple_iff_realization.mp h3
    set cr := (Memory.spec 0).clientResult s₂ (compactVerticesProg ⟨nConglom, H_rem.length, ceb⟩)
    set s₃ := (Memory.spec 0).clientState s₂ (compactVerticesProg ⟨nConglom, H_rem.length, ceb⟩)
    obtain ⟨-, -, hmod3, _, hcr1_eq, hcr2_le, hs3_fr, hwf3, lift_a, H_a, hlift_a_inj,
      hHa_len, hholds3, _, hHa_cov, hHa_lift⟩ := h3_fr
    -- Each compacted edge records the `H_rem` edge it came from.
    have hsrc : ∀ e ∈ H_a, ∃ hi : e.id < H_rem.length,
        conglomFn H_rem[e.id].u = lift_a e.u ∧ conglomFn H_rem[e.id].v = lift_a e.v ∧
          H_rem[e.id].weight = e.weight := by
      intro e he
      obtain ⟨i, hi, hie⟩ := List.mem_mapIdx.mp (hHc ▸ hHa_lift ▸ List.mem_map_of_mem he)
      simp only [IndexedEdge.mk.injEq] at hie
      obtain ⟨hu, hv, hw, rfl⟩ := hie
      exact ⟨hi, hu, hv, hw⟩
    have hna_mul : cr.numVertices * r0 ≤ n' :=
      partition_conglom_active_verts_le hcov hconglom_rel hstop hlift_a_inj fun y => by
        obtain ⟨e, he, huv⟩ := hHa_cov y
        obtain ⟨hi, hu, hv, -⟩ := hsrc e he
        exact ⟨_, List.getElem_mem hi, huv.imp (by rintro rfl; exact hu) (by rintro rfl; exact hv)⟩
    have hiter_a : H_rem.length * Nat.iterClogBeta ((2 * H_rem.length) / cr.numVertices)
        cr.numVertices ≤ 4 * H_rem.length + 20 * n' := by
      have h1 := Nat.mul_iterClogBeta_div_le_iterLog (by decide : 1 ≤ 3) H_rem.length
        cr.numVertices
      have h3 : max 1 (Nat.iterLog 3 cr.numVertices) ≤ r0 := (max_le_max le_rfl
        (Nat.iterLog_mono 3 (hcr2_le.trans (hnConglom_le.trans hn'_le)))).trans hr0_log
      linarith [Nat.mul_le_mul_left cr.numVertices h3]
    have hfit4 : Fits w (s₃.frontier + (21 * H_rem.length + 8 * cr.numVertices +
        76 * H_rem.length * Nat.iterClogBeta ((2 * H_rem.length) / cr.numVertices)
          cr.numVertices + 3)) :=
      hfit.of_le (by rw [hs3_fr, hs2_fr, hs1_fr]; linarith [hcr2_le, hnConglom_le])
    -- Solve the dense contracted graph.
    have h4 := denseCaseProg_spec (w := w) (n := cr.numVertices) (edgeBase := cr.edgeBase)
      (es := H_a) (s := s₃) h16 hwf3 hholds3 (by rw [hcr1_eq, hs3_fr, hHa_len])
      (by rw [hHa_len]; exact hfit4)
    rw [hHa_len] at h4
    obtain ⟨-, -, hmod4, _, -, hdr_fr_ed, hs4_fr, hwf4, msf_a, hmsfa_len, hmsfa_holds, hmsfa_sub,
      hmsfa_msf⟩ := framedTriple_iff_realization.mp h4
    set dr := (Memory.spec 0).clientResult s₃
      (denseCaseProg ⟨cr.numVertices, H_rem.length, cr.edgeBase⟩) with hdr
    set s₄ := (Memory.spec 0).clientState s₃
      (denseCaseProg ⟨cr.numVertices, H_rem.length, cr.edgeBase⟩) with hs₄
    have hmsfa_src : ∀ e ∈ msf_a, e.id < H_rem.length := fun e he =>
      (hsrc e (hmsfa_sub.subset he)).1
    have hdr_le : dr.numEdges ≤ H_rem.length := by
      have := hmsfa_sub.length_le; omega
    have hs3_le_s4 : s₃.frontier ≤ s₄.frontier := hmod4.1
    rw [hs3_fr, hs2_fr, hs1_fr] at hs3_le_s4 hs4_fr
    have hs4_le : s₄.frontier ≤ s.frontier + 337 * H_rem.length + 1529 * n' + 3 := by
      linarith [hcr2_le, hnConglom_le]
    -- Lift the selected edges back to `H_rem`.
    have h5 := liftHRemProg_spec (w := w) (hRemBase := hRemBase) (msfBase := dr.edgeBase)
      (H_rem := H_rem) (H_msf := msf_a) (s := s₄) h16 hwf4
      (hrem_holds.congr fun a _ ha => (((hmod1.trans hmod2).trans hmod3).trans hmod4)
        |>.mem_eq_of_not_mem (ha.trans_le hrem_lt) (Set.notMem_empty _))
      (by omega) hmsfa_holds (by rw [hmsfa_len]; exact hdr_fr_ed) hmsfa_src
      (hfit.of_le (by rw [hmsfa_len]; omega))
    rw [hmsfa_len] at h5
    let H_lift := msf_a.pmap (fun e he => H_rem[e.id]'(hmsfa_src e he)) fun _ he => he
    have hHlift_sub : H_lift.Subperm H_rem := by
      let byId : IndexedEdge cr.numVertices → IndexedEdge n' := fun e =>
        H_rem.getD e.id (H_rem[0]'(by omega))
      have hlift_map : H_lift = msf_a.map byId := by
        rw [← List.pmap_eq_map (p := (· ∈ msf_a)) (f := byId) (l := msf_a) fun _ h => h]
        exact List.pmap_congr_left _ fun e he _ _ => by
          simp [byId, List.getD_eq_getElem?_getD, hmsfa_src e he]
      have hrem_map : H_a.map byId = H_rem := by
        refine List.ext_getElem (by simp [hHa_len]) fun i hi hi' => ?_
        have h := List.getElem_of_eq (hHa_lift.trans hHc) (i := i) (by simpa using hi)
        simp only [List.getElem_map, List.getElem_mapIdx, IndexedEdge.mk.injEq] at h
        simp [byId, List.getD_eq_getElem?_getD, h.2.2.2, hi']
      rw [hlift_map, ← hrem_map]
      exact List.subperm_map byId hmsfa_sub
    have hHlift_msf : IsMinSpanningForest
        (contractEdgeList conglomFn (H_rem.map IndexedEdge.toWeighted))
        (contractEdgeList conglomFn (H_lift.map IndexedEdge.toWeighted)) := by
      have hcon_es_eq : contractEdgeList conglomFn (H_rem.map IndexedEdge.toWeighted) =
          H_conglom.map IndexedEdge.toWeighted := by
        rw [hHc]
        refine List.ext_getElem (by simp [contractEdgeList]) fun i _ _ => ?_
        simp [contractEdgeList, contractEdge, IndexedEdge.toWeighted]
      have hcon_lift_eq : contractEdgeList conglomFn (H_lift.map IndexedEdge.toWeighted) =
          contractEdgeList lift_a (msf_a.map IndexedEdge.toWeighted) := by
        simp only [contractEdgeList, List.map_map, H_lift, List.map_pmap]
        rw [← List.pmap_eq_map (p := (· ∈ msf_a)) (l := msf_a) fun _ h => h]
        refine List.pmap_congr_left _ fun e he _ _ => ?_
        obtain ⟨_, hu, hv, hw⟩ := hsrc e (hmsfa_sub.subset he)
        simp [contractEdge, IndexedEdge.toWeighted, hu, hv, hw]
      rw [hcon_es_eq, hcon_lift_eq]
      exact compactVertices_isMinSpanningForest hlift_a_inj hHa_lift hmsfa_msf
    have hmul_dr : dr.numEdges * r0 ≤ n' := by
      rw [← hmsfa_len]
      exact (Nat.mul_le_mul_right r0 (by simpa using hmsfa_msf.1.2.1.length_le)).trans hna_mul
    -- Program glue: the three-stage preparation fixes `cr` and `s₃`.
    have hprep : Memory.FramedTriple w s (pr02SolveHRemPrep d) (32 * H_rem.length + 3 * n' + 4) ∅
        fun r' t' => r' = cr ∧ t' = s₃ :=
      Memory.FramedTriple.mono (Memory.FramedTriple.seq h1 subset_rfl
        (Memory.FramedTriple.seq h2 subset_rfl (Memory.FramedTriple.mono
          (framedTriple_with_realization h3) le_rfl fun _ _ h => ⟨h.1, h.2.1⟩)))
        (by omega) fun _ _ => id
    obtain ⟨-, -, -, hres_prep, hst_prep⟩ := framedTriple_iff_realization.mp hprep
    have hsafe_prep : pr02SolveHRemPrepSafe w d s := by
      unfold pr02SolveHRemPrepSafe retagIndexedProgSafe
      simp only [d, ← hrb, ← hs₁, ← hceb, ← hs₂]
      refine ⟨h16, ⟨h16, hrem_lt, hfit.of_le (by omega)⟩,
        hfit.of_le (by rw [hs1_fr]; omega), fun j hj => ?_, by rw [hceb_eq, hs2_fr],
        hfit.of_le (by rw [hs2_fr, hs1_fr]; omega), fun j hj => ?_⟩
      · obtain ⟨hu, hv, _, _⟩ := hholds1 j (by simpa using hj)
        have := (H_rem[j]'(by simpa using hj)).u.isLt
        have := (H_rem[j]'(by simpa using hj)).v.isLt
        rw [hu, hv]
        simp only [List.getElem_mapIdx, hrb_eq, hs1_fr]
        omega
      · obtain ⟨hu, hv, -⟩ := hholds2 j (by omega)
        exact ⟨hu ▸ Fin.isLt _, hv ▸ Fin.isLt _⟩
    have hsafe_ne : pr02SolveHRemNonEmptySafe w d s := by
      unfold pr02SolveHRemNonEmptySafe liftHRemProgSafe
      simp only [hres_prep, hst_prep, d, ← hdr, ← hs₄]
      refine ⟨h16, hsafe_prep, h16, by rw [hcr1_eq, hs3_fr], ?_, fun j hj => ?_,
        h16, hdr_fr_ed, fun k hk => ?_, hfit.of_le (by omega)⟩
      · exact hfit4
      · obtain ⟨hu, hv, -⟩ := hholds3 j (by omega)
        exact ⟨hu ▸ Fin.isLt _, hv ▸ Fin.isLt _⟩
      · have hk' : k < msf_a.length := by rw [hmsfa_len]; exact hk
        rw [(hmsfa_holds k hk').2.2.2]
        have := hmsfa_src _ (List.getElem_mem hk')
        omega
    refine ⟨⟨h16, fun h => absurd h (by dsimp only [d]; omega), fun _ => hsafe_ne⟩, ?_⟩
    rw [hprog_ne]
    refine Memory.FramedTriple.mono (Memory.FramedTriple.call_eq hprep subset_rfl
      (Memory.FramedTriple.seq (c₂ := 9 * dr.numEdges + 1 + 0) h4 subset_rfl ?_))
      (by linarith [hcr2_le, hnConglom_le]) fun _ _ => id
    rw [← hdr, ← hs₄]
    refine Memory.FramedTriple.call h5 subset_rfl fun lb s₅ hpost _ => Memory.FramedTriple.pure ?_
    obtain ⟨hlb_eq, hs5_fr, hwf5, hlift_holds⟩ := hpost
    exact ⟨by dsimp only; omega, hmul_dr, hdr_le, by omega, by omega, hwf5, H_lift,
      by simp [H_lift, hmsfa_len], hlift_holds, hHlift_sub, hHlift_msf⟩

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
