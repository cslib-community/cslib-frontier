/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Auction.Instance
public import CslibFrontier.Algorithms.WordRAM.Auction.Workspace
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Matrix.PairChunks
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import Mathlib.Algebra.BigOperators.Fin

/-!
# Accumulating and signed-encoding the optimal assignment cost

Reads the scattered optimal permutation from `ws.outBase` and the `(n + 1)`-scaled shifted costs
from `ws.bC`, sums the unscaled shifted costs `cScaled / ws.scale`, subtracts the shift total
`n * M`, and emits `Signed.encode inst.minCost` in `≤ 2 * n` memory steps.

## Main definitions

* `Cslib.Algorithms.WordRAM.Auction.sumScaledCostProg`,
  `Cslib.Algorithms.WordRAM.Auction.SumScaledCostSafe`: cost-summing and signed-encoding program
  and its safety predicate.

## Main results

* `Cslib.Algorithms.WordRAM.Auction.sumScaledCostProg_realizes`,
  `Cslib.Algorithms.WordRAM.Auction.sumScaledCostProg_spec`: Word-RAM realization and specification
  of `sumScaledCostProg`.
-/

namespace Cslib.Algorithms.WordRAM.Auction

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.Assignment

private def sumScaledBody (x : (AuctionWS × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((ws, idx), acc) := x
  let j ← Memory.read (ws.outBase + 1 + idx)
  let cScaled ← Memory.read (ws.bC + (idx * ws.n + j))
  let cUnscaled := cScaled / ws.scale
  pure (acc + cUnscaled)

private abbrev SumScaledBodySafe (w : ℕ) (x : (AuctionWS × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((ws, idx), acc) := x
  let j := s.mem (ws.outBase + 1 + idx)
  let cScaled := s.mem (ws.bC + (idx * ws.n + j))
  ws.scale ≠ 0 ∧ Fits w (ws.outBase + 1 + idx) ∧ Fits w (idx * ws.n) ∧
    Fits w (ws.bC + (idx * ws.n + j)) ∧ Fits w (acc + cScaled / ws.scale)

private theorem sumScaledBody_realizes :
    Realizes .exact sumScaledBody WordEncoding.encode WordEncoding.encode
      SumScaledBodySafe (fun _ _ => 0) := by
  unfold sumScaledBody
  realize
  all_goals tauto

private theorem four_n_maxMag_add_one_le_wordBound (inst : Instance) :
    4 * (inst.n * inst.maxMag) + 1 ≤ inst.wordBound := by
  unfold Instance.wordBound
  have h : 4 * (inst.n * inst.maxMag) ≤ 4 * (inst.n + 1) * inst.maxMag := by
    rw [← mul_assoc]; gcongr; omega
  omega

public section

/-- Sum the unscaled shifted costs along the assignment written at `ws.outBase` and emit
`Signed.encode inst.minCost`. -/
def sumScaledCostProg (ws : AuctionWS) : Memory.Prog ℕ := do
  let res ← forRangeFoldProg sumScaledBody ws ws.n 0
  let shiftTotal := ws.n * ws.M
  if res < shiftTotal then
    pure (2 * (shiftTotal - res) + 1)
  else
    pure (2 * (res - shiftTotal))

/-- Word-width safety predicate for `sumScaledCostProg`. -/
def SumScaledCostSafe (w : ℕ) (ws : AuctionWS) (s : Memory.State) : Prop :=
  let res := (Memory.spec 0).clientResult s (forRangeFoldProg sumScaledBody ws ws.n 0)
  let shiftTotal := ws.n * ws.M
  forRangeFoldSafe sumScaledBody SumScaledBodySafe w ws ws.n 0 s ∧
    Fits w 1 ∧ Fits w 2 ∧ Fits w shiftTotal ∧
    (res < shiftTotal →
      res ≤ shiftTotal ∧ Fits w (2 * (shiftTotal - res)) ∧
        Fits w (2 * (shiftTotal - res) + 1)) ∧
    (¬(res < shiftTotal) →
      shiftTotal ≤ res ∧ Fits w (2 * (res - shiftTotal)))

/-- `realize` certificate for `sumScaledCostProg`. -/
theorem sumScaledCostProg_realizes :
    Realizes .exact sumScaledCostProg encAuctionWS wordWords
      SumScaledCostSafe (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg sumScaledBody_realizes fun ⟨⟨_, _⟩, _⟩ _ => by
    rw [sumScaledBody, memoryCost_bind']
    exact Nat.le_add_right 1 _
  unfold sumScaledCostProg
  realize [hloop]
  all_goals
    unfold SumScaledCostSafe at h
    tauto

/-- Specification of `sumScaledCostProg`: computes `inst.encodedMinCost` in at most `2 * inst.n`
memory steps. -/
theorem sumScaledCostProg_spec {w : ℕ} (inst : Instance) (ws : AuctionWS)
    (s₀ : Memory.State) (hws : ValidWS ws s₀)
    (hn : ws.n = inst.n) (hscale : ws.scale = inst.n + 1)
    (hM_le : ws.M ≤ inst.maxMag)
    (hM_ge : ∀ i j : Fin inst.n, (inst.cost (i, j)).natAbs ≤ ws.M)
    (hC_mem : ∀ i j : Fin inst.n,
      s₀.mem (ws.bC + (i.val * inst.n + j.val)) =
        (inst.n + 1) * (inst.cost (i, j) + (ws.M : ℤ)).toNat)
    (hout : outputList s₀.mem ws.outBase = inst.assignment)
    (hw : Fits w inst.wordBound)
    (hfit_ws : Fits w (ws.outBase + ws.n + 1)) :
    SumScaledCostSafe w ws s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (sumScaledCostProg ws)) ∧
      memoryCost (sumScaledCostProg ws) s₀ ≤ 2 * inst.n ∧
      (Memory.spec 0).clientResult s₀ (sumScaledCostProg ws) = inst.encodedMinCost := by
  obtain ⟨hbO, hbP, hbS, houtB, hfr⟩ := hws
  have hwb := four_n_maxMag_add_one_le_wordBound inst
  let C_unsc (p : Fin inst.n × Fin inst.n) : ℕ := (inst.cost p + (ws.M : ℤ)).toNat
  have hC_unsc_le : ∀ p : Fin inst.n × Fin inst.n, C_unsc p ≤ 2 * ws.M := by
    rintro ⟨i, j⟩; have := hM_ge i j; dsimp only [C_unsc]; omega
  let π := scaledAuctionPerm inst.cost
  have hmem_out : ∀ i : Fin inst.n, s₀.mem (ws.outBase + 1 + i.val) = (π i).val := fun i => by
    have hi : i.val < (outputList s₀.mem ws.outBase).length := by
      rw [hout, inst.length_assignment]; exact i.isLt
    calc s₀.mem (ws.outBase + 1 + i.val)
        = (outputList s₀.mem ws.outBase)[i.val]'hi := (getElem_outputList _ _ _ hi).symm
      _ = inst.assignment[i.val]'(by simp) := by simp [hout]
      _ = (π i).val := by simp [Instance.assignment, π]
  obtain ⟨hsafe_it, hloop⟩ := forRangeFoldProg_framed (w := w) (s := s₀) (S := ∅)
    (body := sumScaledBody) (bodySafe := SumScaledBodySafe) (env := ws) (n := ws.n) (init := 0)
    (c := 2)
    (fun k acc t => t = s₀ ∧
      acc = (((List.finRange inst.n).take k).map fun i => C_unsc (i, π i)).sum ∧
      acc ≤ k * (2 * ws.M))
    ⟨rfl, by simp, by simp⟩
    (fun k hk acc t ⟨ht, hacc_sum, hacc_le⟩ _ => by
      subst t
      have hk' : k < inst.n := hn ▸ hk
      let i₀ : Fin inst.n := ⟨k, hk'⟩
      let j₀ : Fin inst.n := π i₀
      have hj_mem : s₀.mem (ws.outBase + 1 + k) = j₀.val := hmem_out i₀
      have hmul_ij : k * ws.n + j₀.val < ws.n * ws.n := by
        rw [hn]
        exact Cslib.Matrix.pairIndex_lt (⟨k, hk'⟩, j₀)
      have hc_mem :
          s₀.mem (ws.bC + (k * ws.n + s₀.mem (ws.outBase + 1 + k))) =
            (inst.n + 1) * C_unsc (i₀, j₀) := by
        rw [hj_mem, hn]; exact hC_mem i₀ j₀
      have hdiv : ((inst.n + 1) * C_unsc (i₀, j₀)) / ws.scale = C_unsc (i₀, j₀) :=
        hscale.symm ▸ Nat.mul_div_right _ (Nat.succ_pos inst.n)
      have hacc_next_le : acc + C_unsc (i₀, j₀) ≤ (k + 1) * (2 * ws.M) := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add hacc_le (hC_unsc_le (i₀, j₀))
      refine ⟨⟨by region_omega, by region_omega, by region_omega, by rw [hj_mem]; region_omega, by
          rw [hc_mem, hdiv]
          fits [Nat.mul_le_mul hk' (Nat.mul_le_mul_left 2 hM_le)]⟩, ?_⟩
      unfold sumScaledBody
      framed_walk
      rw [hc_mem, hdiv]
      refine ⟨rfl, ?_, hacc_next_le⟩
      rw [hacc_sum, List.take_succ_finRange hk', List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton])
    fun _ _ h _ => h
  obtain ⟨hv_it, hmc_it, -, hs_it, hacc_full, hacc_le_n⟩ := framedTriple_iff_realization.mp hloop
  set res := (Memory.spec 0).clientResult s₀ (forRangeFoldProg sumScaledBody ws ws.n 0) with hres
  rw [Nat.mul_left_comm] at hacc_le_n
  have hsum_z : (res : ℤ) = inst.minCost + ((inst.n * ws.M : ℕ) : ℤ) := by
    rw [hn, List.take_of_length_le (by simp), ← Fin.sum_univ_def] at hacc_full
    rw [hacc_full, Nat.cast_sum]
    have hcu_z : ∀ i : Fin inst.n, (C_unsc (i, π i) : ℤ) =
        inst.cost (i, π i) + (ws.M : ℤ) := fun i => by
      have := hM_ge i (π i); dsimp only [C_unsc]; omega
    simp only [hcu_z, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    dsimp only [Instance.minCost, π]
    push_cast
    ring
  have hnM : ws.n * ws.M ≤ inst.n * inst.maxMag := hn ▸ Nat.mul_le_mul_left _ hM_le
  have hsafe_prog : SumScaledCostSafe w ws s₀ := by
    rw [SumScaledCostSafe, ← hres]
    unfold Instance.wordBound at hw
    exact ⟨hsafe_it, by fits, by fits, by fits,
      fun hlt => ⟨hlt.le, by fits, by fits⟩, fun hlt => ⟨le_of_not_gt hlt, by fits⟩⟩
  have hft : Memory.FramedTriple w s₀ (sumScaledCostProg ws) (2 * inst.n) ∅
      fun r _ => r = inst.encodedMinCost := by
    unfold sumScaledCostProg
    framed_triple <;> rename_i h <;> rw [← hres, hn] at h ⊢ <;>
      unfold Instance.encodedMinCost Signed.encode <;> split_ifs <;> omega
  obtain ⟨hv, hc, -, hr⟩ := framedTriple_iff_realization.mp hft
  exact ⟨hsafe_prog, hv, hc, hr⟩

end

end Cslib.Algorithms.WordRAM.Auction
