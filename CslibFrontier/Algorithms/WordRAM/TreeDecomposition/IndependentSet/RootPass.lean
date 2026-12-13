/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.IndependentSet.InstDP
public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.Scan
import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.IndependentSet.IndepScan
import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.IndependentSet.WeightScan
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize

/-!
# Root-bag maximization pass (`rootPassProg`)

This module certifies `rootPassProg`, which scans all `2 ^ |L₀|` subsets of the root bag `L₀`,
filters for pairwise independent subsets (`indepBagProg`), adds the root subset weight
(`forgetWeightProg` against an empty parent bag) to `tbl₀[curC]`, and returns the maximum value
(`rootPassInst`).

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.RootPassArgs`: register arguments for `rootPassProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.rootPassProg`: Word-RAM root-table maximization loop.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.rootPassProg_spec`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.rootPassProg_realizes`: read-only state preservation,
  functional equality with `rootPassInst`, cost bound, and exact-basis realization certificate.
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open Cslib.Algorithms.Lean.TreeDecomposition
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- Register arguments for `rootPassProg`. -/
structure RootPassArgs where
  /-- Number of graph vertices `m`. -/
  numVerts : ℕ
  /-- Base memory address of the `m × m` adjacency matrix. -/
  adjPtr : ℕ
  /-- Base memory address of the `m`-word weight array. -/
  wtPtr : ℕ
  /-- Base memory address of root bag `L₀`. -/
  bag0Ptr : ℕ
  /-- Length of root bag `L₀`. -/
  bag0Len : ℕ
  /-- Base memory address of root DP table `tbl₀`. -/
  tbl0Ptr : ℕ
  /-- Length `2 ^ |L₀|` of root DP table `tbl₀`. -/
  tbl0Len : ℕ

/-- Faithful seven-word encoding of `RootPassArgs`. -/
word_enc_structure encRootPassArgs : RootPassArgs where
  numVerts : wordWords, adjPtr : wordWords, wtPtr : wordWords, bag0Ptr : wordWords,
  bag0Len : wordWords, tbl0Ptr : wordWords, tbl0Len : wordWords

instance : WordEncoding RootPassArgs := ⟨7, encRootPassArgs⟩

private def rootPassBody (p : (RootPassArgs × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((a, curC), best) := p
  let fc ← Memory.read (a.tbl0Ptr + curC)
  let ind ← indepBagProg ⟨a.numVerts, a.adjPtr, a.bag0Ptr, a.bag0Len, curC⟩
  let fw ← forgetWeightProg ⟨a.wtPtr, a.bag0Ptr, 0, a.bag0Ptr, a.bag0Len, curC⟩
  let cand := fw + fc
  let upd := if best < cand then cand else best
  pure (if ind = 1 then upd else best)

/-- Maximize `forgetWeight wt [] L₀ c + tbl₀[c]` over independent root masks `c < tbl0Len`. -/
def rootPassProg (args : RootPassArgs) : Memory.Prog ℕ :=
  forRangeFoldProg rootPassBody args args.tbl0Len 0

private theorem rootPassBody_eval (a : RootPassArgs) (curC best : ℕ) (t : Memory.State) :
    let fc := t.mem (a.tbl0Ptr + curC)
    let ind := (Memory.spec 0).clientResult t
      (indepBagProg ⟨a.numVerts, a.adjPtr, a.bag0Ptr, a.bag0Len, curC⟩)
    let fw := (Memory.spec 0).clientResult t
      (forgetWeightProg ⟨a.wtPtr, a.bag0Ptr, 0, a.bag0Ptr, a.bag0Len, curC⟩)
    let cand := fw + fc
    (Memory.spec 0).clientState t (rootPassBody ((a, curC), best)) = t ∧
    (Memory.spec 0).clientResult t (rootPassBody ((a, curC), best)) =
      if ind = 1 then (if best < cand then cand else best) else best := by
  unfold rootPassBody
  rw [clientState_bind_read, clientResult_bind_read, StateTransitionSpec.clientState_bind,
    StateTransitionSpec.clientResult_bind, indepBagProg_state, StateTransitionSpec.clientState_bind,
    StateTransitionSpec.clientResult_bind, forgetWeightProg_state]
  exact ⟨rfl, rfl⟩

/-- `rootPassProg` is read-only and leaves memory unchanged. -/
theorem rootPassProg_state (args : RootPassArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (rootPassProg args) = s :=
  forRangeFoldProg_state
    (fun curC best t => (rootPassBody_eval args curC best t).1) args.tbl0Len 0 s

/-- Correctness against `rootPassInst` and memory-cost bound for `rootPassProg`. -/
theorem rootPassProg_spec {w : ℕ} (args : RootPassArgs) {inst : MWISInstance}
    {L0 tbl0 : List ℕ} {arr0 : Array ℕ} {s : Memory.State}
    (hadj : HoldsIn args.adjPtr inst.adjMatrix s)
    (hwt : HoldsIn args.wtPtr inst.weights s)
    (hnv : args.numVerts = inst.numVerts)
    (hL0 : HoldsIn args.bag0Ptr L0 s) (hlen0 : L0.length = args.bag0Len)
    (hL0_lt : ∀ u ∈ L0, u < inst.numVerts)
    (htbl0 : HoldsIn args.tbl0Ptr tbl0 s) (htbl0_len : tbl0.length = args.tbl0Len)
    (harr0 : ∀ c < args.tbl0Len, tbl0.getD c 0 = arr0.getD c 0) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (rootPassProg args)) ∧
    (Memory.spec 0).clientState s (rootPassProg args) = s ∧
    (Memory.spec 0).clientResult s (rootPassProg args) =
      rootPassInst inst.adj inst.wt L0 arr0 args.tbl0Len ∧
    memoryCost (rootPassProg args) s ≤
      args.tbl0Len * (args.bag0Len * (2 * args.bag0Len + 1) + args.bag0Len * 2 + 1) := by
  have hnil : HoldsIn args.bag0Ptr [] s := HoldsIn.nil (by have := hL0.1; omega)
  have hL0_lt_wt : ∀ u ∈ L0, u < inst.weights.length := inst.weights_len.symm ▸ hL0_lt
  have htf := htbl0.1
  have hft := (forRangeFoldProg_framed_triple (w := w) (s := s) (body := rootPassBody)
    (c := args.bag0Len * (2 * args.bag0Len + 1) + args.bag0Len * 2 + 1) (S := ∅)
    (env := args) (n := args.tbl0Len) (init := 0)
    (fun k best t => t = s ∧ best = rootPassInst inst.adj inst.wt L0 arr0 k) ⟨rfl, rfl⟩
    (fun k hk best t ⟨ht, hbest⟩ _ => by
      subst t hbest
      obtain ⟨hv_ind, hst_ind, hr_ind, hc_ind⟩ :=
        indepBagProg_spec (w := w) ⟨args.numVerts, args.adjPtr, args.bag0Ptr, args.bag0Len, k⟩
          hadj inst.adjMatrix_len hnv hL0 hlen0 hL0_lt
      have hind := Memory.FramedTriple.of_readOnly hv_ind hst_ind hr_ind hc_ind
      obtain ⟨hv_fw, hst_fw, hr_fw, hc_fw⟩ := forgetWeightProg_spec (w := w)
        ⟨args.wtPtr, args.bag0Ptr, 0, args.bag0Ptr, args.bag0Len, k⟩ hwt hnil rfl hL0 hlen0
        hL0_lt_wt
      have hfw := Memory.FramedTriple.of_readOnly hv_fw hst_fw hr_fw hc_fw
      unfold rootPassBody
      framed_triple
      have hfc_eq : s.mem (args.tbl0Ptr + k) = arr0.getD k 0 := by
        rw [htbl0.get k (by omega), ← harr0 k hk, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      refine ⟨rfl, ?_⟩
      dsimp only [rootPassInst]
      unfold MWISInstance.adj MWISInstance.wt
      rw [hfc_eq]
      cases indepInst _ L0 k <;> simp [Nat.max_def]
      split_ifs <;> omega)
    fun _ _ h _ => h.2).mono (Nat.mul_comm _ _).le fun _ _ => id
  obtain ⟨hv, hc, -, hres⟩ := framedTriple_iff_realization.mp hft
  exact ⟨hv, rootPassProg_state args s, hres, hc⟩

/-- Exact-basis Word-RAM realization certificate for `rootPassProg`. -/
theorem rootPassProg_realizes :
    Realizes .exact rootPassProg WordEncoding.encode WordEncoding.encode
      (fun w args s =>
        Fits w 2 ∧
        ∃ m adjL wtL L0 tbl0 cap,
          adjL.length = m * m ∧ wtL.length = m ∧ args.numVerts = m ∧
          HoldsIn args.adjPtr adjL s ∧ HoldsIn args.wtPtr wtL s ∧
          HoldsIn args.bag0Ptr L0 s ∧ L0.length = args.bag0Len ∧ (∀ u ∈ L0, u < m) ∧
          HoldsIn args.tbl0Ptr tbl0 s ∧ tbl0.length = args.tbl0Len ∧
          args.bag0Len * wtL.foldl max 0 + tbl0.foldl max 0 ≤ cap ∧
          Fits w (args.adjPtr + m * m) ∧ Fits w (args.wtPtr + m) ∧
          Fits w (args.bag0Ptr + args.bag0Len) ∧ Fits w (args.tbl0Ptr + args.tbl0Len) ∧
          Fits w cap)
      (fun _ _ => 0) := by
  have hbody : Realizes .exact rootPassBody WordEncoding.encode WordEncoding.encode
      (fun w ((a, curC), _) t =>
        Fits w (a.tbl0Ptr + curC) ∧
        (Fits w 2 ∧ ∃ m adjL L0, adjL.length = m * m ∧ a.numVerts = m ∧
          HoldsIn a.adjPtr adjL t ∧ HoldsIn a.bag0Ptr L0 t ∧ L0.length = a.bag0Len ∧
          (∀ u ∈ L0, u < m) ∧ Fits w (a.adjPtr + m * m) ∧ Fits w (a.bag0Ptr + a.bag0Len)) ∧
        (Fits w 2 ∧ ∃ wtL L0, HoldsIn a.wtPtr wtL t ∧ HoldsIn a.bag0Ptr L0 t ∧
          L0.length = a.bag0Len ∧ (∀ u ∈ L0, u < wtL.length) ∧ Fits w (a.wtPtr + wtL.length) ∧
          Fits w a.bag0Ptr ∧ Fits w (a.bag0Ptr + a.bag0Len) ∧
          Fits w (a.bag0Len * wtL.foldl max 0)) ∧
        Fits w ((Memory.spec 0).clientResult t
          (forgetWeightProg ⟨a.wtPtr, a.bag0Ptr, 0, a.bag0Ptr, a.bag0Len, curC⟩) +
          t.mem (a.tbl0Ptr + curC)))
      (fun _ _ => 0) := by
    unfold rootPassBody
    realize [indepBagProg_realizes, forgetWeightProg_realizes]
    all_goals
      obtain ⟨hft, hind, hfw, hcand⟩ := h
      try rw [indepBagProg_state]
      first
      | exact hft
      | exact hind.1
      | exact hind.2
      | exact hfw.2
      | exact hcand
      | exact Nat.lt_trans (by decide : 1 < 2) hind.1
  have hloop := realizes_forRangeFoldProg hbody fun ⟨⟨_, _⟩, _⟩ _ => by
    rw [rootPassBody, memoryCost_bind']
    exact Nat.le_add_right 1 _
  unfold rootPassProg
  realize [hloop]
  obtain ⟨h2, m, adjL, wtL, L0, tbl0, cap,
    hadjL_len, hwtL_len, hnv, hadj_h, hwt_h,
    hL0_h, hL0_len, hL0_lt, htbl0_h, htbl0_len, hcap_bound,
    hfit_adj, hfit_wt, hfit_bag0, hfit_tbl0, hfit_cap⟩ := h
  refine forRangeFoldSafe_of_inv (fun _ _ t => t = s) rfl fun k hk best t ht => ?_
  subst t
  have hL0_lt_wt : ∀ u ∈ L0, u < wtL.length := hwtL_len ▸ hL0_lt
  have hnil : HoldsIn d.bag0Ptr [] s := HoldsIn.nil (Nat.le_of_add_right_le hL0_h.1)
  have hfw_le := forgetWeightProg_result_le
    ⟨d.wtPtr, d.bag0Ptr, 0, d.bag0Ptr, d.bag0Len, k⟩ hwt_h hnil rfl hL0_h hL0_len hL0_lt_wt
  have hfc_le : s.mem (d.tbl0Ptr + k) ≤ tbl0.foldl max 0 :=
    htbl0_h.get k (by omega) ▸ List.mem_le_foldl_max (List.getElem_mem (by omega))
  dsimp only at hfw_le ⊢
  exact ⟨⟨by fits,
    ⟨h2, m, adjL, L0, hadjL_len, hnv, hadj_h, hL0_h, hL0_len, hL0_lt, hfit_adj, hfit_bag0⟩,
    ⟨h2, wtL, L0, hwt_h, hL0_h, hL0_len, hL0_lt_wt, hwtL_len ▸ hfit_wt, by fits, hfit_bag0,
      by fits⟩,
    by fits⟩, (rootPassBody_eval d k best s).1⟩

end Cslib.Algorithms.WordRAM.TreeDecomposition
