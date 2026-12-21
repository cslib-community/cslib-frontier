/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelResources
public import CslibFrontier.Algorithms.PRAM.Unification.MinCRCW
import Mathlib.Tactic.Ring

/-!
# Parallel STLC with certified component labeling

Initial requests and subsequent Huet rounds share both their columns and
their Liu–Tarjan S program. Concurrent minimum writes implement both kinds of
publication directly.

## Main results

* `inferenceLimits_time` bounds the complete run in terms of the time spent
  sorting descriptors and scattering proposals.
* `minCrcwSolver` supplies `ClosedSolver.spec` and `ClosedSolver.of_principalDepth`
  with a min-CRCW program on `16 * (n + 1)` processors. At principal depth *D*,
  its time is at most `3240 * (D + 1) * clog₂(n + 2)²`, hence `O(D log² n)`.
* `crcwWorkspaceWords_le` and `crcwWidth` give linear capacity and logarithmic
  word width. With `85 * (n + 1)` shared words, the
  peak bound is `145 * (n + 1)` live words including registers.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph

open PRAM TermRewriting.RankedTermGraph.Parallel
open PRAM.ComponentLabeling.LiuTarjan

variable {n M w : ℕ}

/-- Shared words for the fixed inference data and one labeling workspace. -/
@[expose] def crcwWorkspaceWords (n : ℕ) : ℕ :=
  tableBase n + workspaceSize (3 * n) (2 * n)

theorem crcwWorkspace_fixedFits (fit : crcwWorkspaceWords n ≤ M) : workspaceWords n ≤ M := by
  unfold workspaceWords
  unfold crcwWorkspaceWords workspaceSize at fit
  omega

theorem crcwWorkspaceWords_le (n : ℕ) : crcwWorkspaceWords n ≤ 85 * (n + 1) := by
  have fixed := (workspace_linear n).1
  unfold workspaceWords at fixed
  unfold crcwWorkspaceWords workspaceSize
  omega

/-- The same labeling program initializes and extends the partition.
Direct publication needs only the ordinary solver lanes. -/
def crcwKernels (fit : crcwWorkspaceWords n ≤ M) :
    (workspace n M (crcwWorkspace_fixedFits fit)).finish.round.Kernels .minCrcw
      (16 * (n + 1)) w :=
  (workspace n M (crcwWorkspace_fixedFits fit)).finish.round.crcwKernels (tableBase n)
    (by simp only [workspace, tableBase]; omega) fit (by omega)

/-- Concrete bounds for minimum-combining publication and labeling. -/
private theorem crcwKernels_limits (fit : crcwWorkspaceWords n ≤ M) :
    let kernels := crcwKernels (w := w) fit
    kernels.publisher.limit ≤ publicationLimit (3 * n) M ⟨0, 0, M⟩ ∧
      kernels.labeling.limit = crcwLimit (3 * n) (2 * n) M := by
  dsimp only [crcwKernels, RoundLayout.crcwKernels]
  rw [Publisher.minCrcw_limit, Workspace.crcwBackend_limit]
  refine ⟨?_, rfl⟩
  simp only [publicationLimit, Usage.le_iff]
  omega

/-- An array with at most eight slots per row has a logarithmic height bound. -/
theorem input_log_bound {slots n : ℕ} (h : slots ≤ 8 * n) :
    Nat.clog 2 slots ≤ 4 * Nat.clog 2 (n + 2) := by
  have pos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (b := 2) (by decide) (by omega)
  refine le_trans (b := Nat.clog 2 (n + 2) + 3) (Nat.clog_le_of_le_pow ?_) (by omega)
  have high := Nat.le_pow_clog (b := 2) (by decide) (n + 2)
  rw [Nat.pow_add]
  change slots ≤ 2 ^ Nat.clog 2 (n + 2) * 8
  omega

/-- Logarithmic descriptor and scatter costs give quadratic logarithmic span
per unit of depth. One scatter precedes the shortcuts of each labeling
round. Descriptor sorting runs once per publication. -/
theorem inferenceLimits_time (n M depth : ℕ) (sort scatter : Usage) {b s : ℕ}
    (descTime : sort.time ≤ b * Nat.clog 2 (n + 2))
    (scatterTime : scatter.time ≤ s * Nat.clog 2 (n + 2)) :
    (inferenceLimits n M depth sort (labelingLimit (3 * n) (2 * n) M scatter)).time ≤
      (depth + 1) * ((3032 + 2 * b + 16 * s) * (Nat.clog 2 (n + 2)) ^ 2) := by
  let L := Nat.clog 2 (n + 2)
  let ℓ := Nat.clog 2 (3 * n)
  let t := (3 * n + 2 * n).log2
  have pos : 1 ≤ L := Nat.clog_pos (b := 2) (by decide) (by omega)
  have square : L ≤ L ^ 2 := by simpa [sq] using Nat.mul_le_mul_left L pos
  change scatter.time ≤ s * L at scatterTime
  have small : ℓ ≤ 4 * L := input_log_bound (by omega)
  have test : t ≤ 4 * L := by
    rw [show t = Nat.log 2 (3 * n + 2 * n) from Nat.log2_eq_log_two]
    exact (Nat.log_le_clog _ _).trans (input_log_bound (by omega))
  have body : 85 + scatter.time + ℓ * 8 + 8 * t ≤ (149 + s) * L := by
    rw [Nat.add_mul]
    omega
  have component : (labelingLimit (3 * n) (2 * n) M scatter).time ≤
      (1272 + 8 * s) * L ^ 2 := by
    rw [labelingLimit, labelingLimitWithin_time]
    calc
      _ ≤ 80 * L ^ 2 + 8 * L * ((149 + s) * L) :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) body)
      _ = _ := by ring
  apply Nat.mul_le_mul_left
  calc
    _ ≤ 488 * L ^ 2 + 2 * (b * L ^ 2) + 2 * ((1272 + 8 * s) * L ^ 2) :=
      Nat.add_le_add (Nat.add_le_add (by omega)
        (Nat.mul_le_mul_left _ (descTime.trans (Nat.mul_le_mul_left _ square))))
        (Nat.mul_le_mul_left _ component)
    _ = _ := by ring

/-- Logarithmic word width suffices to address the linear workspace. -/
theorem crcwWidth (n : ℕ) : 85 * (n + 1) ≤ 2 ^ (7 + Nat.clog 2 (n + 1)) := by
  rw [pow_add]
  have := Nat.le_pow_clog (b := 2) (by decide) (n + 1)
  omega

/-- Verified closed inference on a min-CRCW PRAM. The two kernels share
the same proposal workspace. No sorting or key packing is required. -/
@[expose] def minCrcwSolver (fit : crcwWorkspaceWords n ≤ M) (width : M ≤ 2 ^ w) :
    ClosedSolver .minCrcw n M (16 * (n + 1)) w where
  fit := crcwWorkspace_fixedFits fit
  width := width
  capacity := le_rfl
  kernels := crcwKernels fit
  spanFactor := 3240
  spaceFactor := 60
  bounds d := by
    obtain ⟨pub, label⟩ := crcwKernels_limits (w := w) fit
    have used := (workspace _ _ (crcwWorkspace_fixedFits fit)).limit_estimate (crcwKernels fit)
      pub label.le (workspace_exponent _) d
    have pos : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (b := 2) (by decide) (by omega)
    have time := inferenceLimits_time n M d ⟨0, 0, M⟩
      (ComponentLabeling.MinimumScatter.limit (3 * n + (3 * n + 2 * n)) M)
      (b := 0) (s := 13) (Nat.zero_le _) (Nat.le_mul_of_pos_right _ pos)
    have lab : (crcwLimit (3 * n) (2 * n) M).liveWords ≤ M + (32 * n + 1) := by
      rw [crcwLimit, labelingLimit, labelingLimitWithin_space]
      dsimp only [ComponentLabeling.MinimumScatter.limit]
      omega
    exact ⟨used.1.trans time, used.2.2.trans
      (max_le le_rfl (max_le (lab.trans (by omega)) (Nat.le_add_right _ _)))⟩

end Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph
