/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.CompressProg
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Instruction-level `memoryCost` bounds for `octProg` subroutines

This module proves explicit polynomial / FPT `memoryCost` upper bounds for `readSplitCap`,
`readResCap`, `bfsProg`, `minSepProg`, `leafProg`, and `compressProg`. It builds in parallel with
`Validity`, `MinSep`, and `LeafSubroutines`.

## Main results

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.memoryCost_compressProg_le`: `O(3 ^ L · n ^ 4)`
  memory-cost bound for `compressProg`.
-/

public section

namespace Cslib.Algorithms.WordRAM.OddCycleTransversal

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

private theorem memoryCost_readSplitCap_le (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (readSplitCap d) s ≤ 2 := by
  unfold readSplitCap
  prog_cost

private theorem memoryCost_readResCap_le (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (readResCap d) s ≤ 4 := by
  unfold readResCap
  have := memoryCost_readSplitCap_le d s
  prog_cost

private theorem memoryCost_bfsProg_le (n m : ℕ) (s : Memory.State) :
    memoryCost (bfsProg (n, m)) s ≤ 80 * (n + 1) ^ 3 := by
  have hM : splitCount n = 2 * (n + 1) := by dsimp only [splitCount]; omega
  have hinn : ∀ (l u v : ℕ) (t : Memory.State),
      memoryCost (bfsInnerStep ((((n, m), l), u), v)) t ≤ 7 := fun l u v t => by
    unfold bfsInnerStep ResidualBfs.visitNeighbor
    prog_cost
    · grw [memoryCost_readResCap_le]
    · grw [memoryCost_readResCap_le]
      decide
  have hmid : ∀ (l u : ℕ) (t : Memory.State),
      memoryCost (bfsMidStep (((n, m), l), u)) t ≤ 8 * splitCount n := fun l u t => by
    unfold bfsMidStep ResidualBfs.visitVertex
    prog_cost
    grw [memoryCost_iterate_le_of bfsInnerStep 7 _ (hinn l u)]
    omega
  have hlayer : ∀ (l : ℕ) (t : Memory.State),
      memoryCost (bfsLayerStep ((n, m), l)) t ≤ 9 * splitCount n * splitCount n := fun l t => by
    unfold bfsLayerStep ResidualBfs.visitLayer
    prog_cost
    grw [memoryCost_iterate_le_of bfsMidStep (8 * splitCount n) _ (hmid l)]
    nlinarith [hM]
  unfold bfsProg ResidualBfs.search
  prog_cost
  grw [memoryCost_fillConstProg_le,
    memoryCost_iterate_le_of bfsLayerStep (9 * splitCount n * splitCount n) _ hlayer]
  have hp1 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have hmul : 9 * splitCount n * splitCount n * (splitCount n - 1) ≤ 72 * (n + 1) ^ 3 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le (splitCount n) 1)).trans_eq (by rw [hM]; ring)
  omega

private theorem memoryCost_minSepProg_le (n m : ℕ) (s : Memory.State) :
    memoryCost (minSepProg (n, m)) s ≤ 180 * (n + 1) ^ 4 := by
  have hM : splitCount n = 2 * (n + 1) := by dsimp only [splitCount]; omega
  have hp1 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by decide) _
  have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hp3 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hn3 : n * ((n + 1) ^ 3) ≤ (n + 1) ^ 4 :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right n 1)).trans_eq (by ring)
  have hpush : ∀ cur t3, memoryCost (pushUnitStep (n, cur)) t3 ≤ 5 := fun cur t3 => by
    unfold pushUnitStep
    prog_cost
  have haug : ∀ r t, memoryCost (augRoundStep ((n, m), r)) t ≤ 91 * (n + 1) ^ 3 := fun r t => by
    unfold augRoundStep
    dsimp only [GraphStepArgs.n, GraphStepArgs.m]
    have hpow : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) _
    prog_cost
    · rename_i hd1
      grw [memoryCost_bfsProg_le, memoryCost_iterate_le_of pushUnitStep 5 n hpush]
      have := Nat.mul_le_mul_left 5 hd1.le
      omega
    · grw [memoryCost_bfsProg_le]
      omega
  have hext : ∀ vc t4, memoryCost (extractSepStep (n, vc)) t4 ≤ 4 := fun vc t4 => by
    unfold extractSepStep
    prog_cost
  unfold minSepProg
  prog_cost
  grw [memoryCost_fillConstProg_le,
    memoryCost_iterate_le_of augRoundStep (91 * (n + 1) ^ 3) (n, m) haug,
    memoryCost_bfsProg_le, memoryCost_iterate_le_of extractSepStep 4 n hext]
  have hMM : splitCount n * splitCount n = 4 * (n + 1) ^ 2 := by rw [hM]; ring
  have h91 : 91 * (n + 1) ^ 3 * n = 91 * (n * (n + 1) ^ 3) := by ring
  omega

private theorem memoryCost_leafProg_le {n k m L : ℕ} (hL : L ≤ n) (s : Memory.State) :
    memoryCost (leafProg (((n, k), m), L)) s ≤ 210 * (n + 1) ^ 4 := by
  have hp1 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by decide) _
  have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hunp (t : Memory.State) : memoryCost (unpackGuessProg (n, L)) t ≤ 4 * (n + 1) := by
    unfold unpackGuessProg
    prog_cost
    grw [memoryCost_fillConstProg_le,
      memoryCost_iterate_le_of unpackStep 3 n (fun _ _ => by
        unfold unpackStep
        prog_cost)]
    omega
  have hchk (t : Memory.State) : memoryCost (checkProperProg ((n, m), L)) t ≤ 6 * (n + 1) ^ 2 := by
    have hinn : ∀ (u du : ℕ) jok t5,
        memoryCost (properInnerStep ((((n, m), u), du), jok)) t5 ≤ 3 := fun u du jok t5 => by
      unfold properInnerStep
      prog_cost
    have hout : ∀ iok t3, memoryCost (properOuterStep (((n, m), L), iok)) t3 ≤ 3 * L + 2 :=
      fun iok t3 => by
        unfold properOuterStep
        dsimp only [ProperOuterArgs.n, ProperOuterArgs.m, ProperOuterArgs.L,
          ProperOuterArgs.i, ProperOuterArgs.ok]
        prog_cost
        grw [memoryCost_iterate_le_of properInnerStep 3 _ (hinn _ _)]
        omega
    unfold checkProperProg
    prog_cost
    grw [memoryCost_iterate_le_of properOuterStep (3 * L + 2) _ hout]
    nlinarith [hL]
  have hterm (t : Memory.State) :
      memoryCost (buildTerminalsProg ((n, m), L)) t ≤ 8 * (n + 1) ^ 2 := by
    have hinn : ∀ (v cv : ℕ) j t7,
        memoryCost (termInnerStep (((n, m), (v, cv)), j)) t7 ≤ 4 := fun v cv j t7 => by
      unfold termInnerStep
      prog_cost
    have hout : ∀ v t5, memoryCost (termOuterStep (((n, m), L), v)) t5 ≤ 4 * L + 2 :=
      fun v t5 => by
        unfold termOuterStep
        dsimp only [TermOuterArgs.n, TermOuterArgs.m, TermOuterArgs.L]
        prog_cost
        grw [memoryCost_iterate_le_of termInnerStep 4 _ (hinn v _)]
        omega
    unfold buildTerminalsProg
    dsimp only [GraphStepArgs.n]
    prog_cost
    grw [memoryCost_fillConstProg_le, memoryCost_fillConstProg_le,
      memoryCost_iterate_le_of termOuterStep (4 * L + 2) _ hout]
    nlinarith [hL]
  have hcdel (t : Memory.State) : memoryCost (countDelProg (n, L)) t ≤ 2 * (n + 1) := by
    unfold countDelProg
    prog_cost
    grw [memoryCost_iterate_le_of countDelStep 1 n (fun _ _ => by
      unfold countDelStep
      prog_cost)]
    omega
  have hcom (t : Memory.State) : memoryCost (commitLeafProg n) t ≤ 8 * (n + 1) := by
    unfold commitLeafProg
    prog_cost
    grw [memoryCost_iterate_le_of commitStep 7 n (fun _ _ => by
      unfold commitStep
      prog_cost)]
    omega
  unfold leafProg
  dsimp only [CompressCfg.n, CompressCfg.k, CompressCfg.m]
  prog_cost
  · grw [hunp, hchk, hterm, memoryCost_minSepProg_le, hcdel, hcom]
    omega
  · grw [hunp, hchk, hterm, memoryCost_minSepProg_le, hcdel]
    omega
  · grw [hunp, hchk]
    omega

/-- Upper bound on the instruction-level memory cost of `compressProg`. -/
theorem memoryCost_compressProg_le {d : ((ℕ × ℕ) × ℕ) × ℕ}
    (hL : d.2 ≤ CompressCfg.n d)
    (s : Memory.State) :
    memoryCost (compressProg d) s ≤ 215 * 3 ^ d.2 * (CompressCfg.n d + 1) ^ 4 := by
  rcases d with ⟨⟨⟨n, k⟩, m⟩, L⟩
  dsimp only [CompressCfg.n] at hL ⊢
  have hp1 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by decide) _
  have hpow : 1 ≤ 3 ^ L := Nat.one_le_pow L 3 (by decide)
  have hodom (t' : Memory.State) : memoryCost (incOdomProg (n, L)) t' ≤ 3 * (n + 1) := by
    unfold incOdomProg
    prog_cost
    grw [memoryCost_iterate_le_of incOdomStep 2 n (fun _ _ => by
      unfold incOdomStep
      prog_cost)]
    omega
  have hguess : ∀ st t, st.1 = 0 →
      memoryCost (guessStep ((((n, k), m), L), st)) t ≤ 214 * (n + 1) ^ 4 := fun st t _ => by
    unfold guessStep
    dsimp only [GuessStepArgs.n, GuessStepArgs.L, GuessStepArgs.found]
    prog_cost
    · grw [memoryCost_leafProg_le hL, hodom]
      omega
    · grw [hodom]
      omega
  unfold compressProg
  dsimp only [CompressCfg.n]
  prog_cost
  grw [memoryCost_fillConstProg_le,
    memoryCost_boundedWhile_le_of (fun _ (st : ℕ × ℕ) => st.1 = 0) guessStep
      (214 * (n + 1) ^ 4) (((n, k), m), L) hguess]
  nlinarith [hL]

end Cslib.Algorithms.WordRAM.OddCycleTransversal
