/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.PostQuantum.RankSyndromeDecoding
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# MinRank search and decision games over finite fields

This module defines the canonical homogeneous and inhomogeneous MinRank problems and security games
over an arbitrary finite field `F` using Mathlib's `Matrix.rank` directly and reusing
`RankSyndromeDecoding.rankSphere` and `RankSyndromeDecoding.diagRankMatrix`.

A MinRank instance `inst : MinRankInstance F r m k` consists of a tuple of `r` basis matrices
`matrices : Fin r → Matrix (Fin m) (Fin k) F`, an offset matrix `target : Matrix (Fin m) (Fin k) F`
(`0` for homogeneous MinRank, built by `MinRankInstance.homogeneous`), and a rank bound `t`.
Evaluating at a coefficient vector `x : Fin r → F` yields
`inst.eval x := inst.target + ∑ i, x i • inst.matrices i`; a valid witness `x` satisfies
`x ≠ 0 ∧ Matrix.rank (inst.eval x) ≤ inst.rankBound`.

## Main definitions

* `Cslib.Crypto.PostQuantum.MinRank.MinRankParams`: MinRank parameter record
  `(numMatrices, rows, cols, rankBound)` with `0 < numMatrices` and `rankBound ≤ min rows cols`.
* `Cslib.Crypto.PostQuantum.MinRank.MinRankInstance`,
  `Cslib.Crypto.PostQuantum.MinRank.MinRankInstance.homogeneous`,
  `Cslib.Crypto.PostQuantum.MinRank.linearComb`,
  `Cslib.Crypto.PostQuantum.MinRank.MinRankInstance.eval`,
  `Cslib.Crypto.PostQuantum.MinRank.MinRankInstance.IsSolution`: MinRank instances, linear
  combinations, evaluation, and solution predicates.
* `Cslib.Crypto.PostQuantum.MinRank.nonzeroVecs`: nonzero coefficient vectors `{x ≠ 0}`.
* `Cslib.Crypto.PostQuantum.MinRank.minRankSearchExperiment`,
  `Cslib.Crypto.PostQuantum.MinRank.minRankSearchGame`,
  `Cslib.Crypto.PostQuantum.MinRank.minRankRealExperiment`,
  `Cslib.Crypto.PostQuantum.MinRank.minRankRealGame`,
  `Cslib.Crypto.PostQuantum.MinRank.minRankUniformExperiment`,
  `Cslib.Crypto.PostQuantum.MinRank.minRankUniformGame`: planted search and real-vs-uniform
  decision games.
* `Cslib.Crypto.PostQuantum.MinRank.MinRankSearchHard`,
  `Cslib.Crypto.PostQuantum.MinRank.MinRankDecisionHard`,
  `Cslib.Crypto.PostQuantum.MinRank.MinRankSearchWithin`,
  `Cslib.Crypto.PostQuantum.MinRank.MinRankDecisionWithin`: asymptotic and concrete MinRank
  hardness predicates (novel to this library).
* `Cslib.Crypto.PostQuantum.MinRank.minRankZeroRankSolver`,
  `Cslib.Crypto.PostQuantum.MinRank.minRankSpanDistinguisher`,
  `Cslib.Crypto.PostQuantum.MinRank.minRankFirstUnitSolver`,
  `Cslib.Crypto.PostQuantum.MinRank.minRankZeroDummySolver`,
  `Cslib.Crypto.PostQuantum.MinRank.minRankDummyDistinguisher`: explicit attack and non-vacuity
  adversaries.

## Main results

* `succProbability_minRankSearchGame_zeroRankSolver`: exact `t = 0` search attack
  (`succProbability = 1`).
* `half_le_advantage_minRankSpanDistinguisher_rank_zero`: `t = 0` decision attack achieving
  `Game.advantage ≥ 1 / 2` whenever `r < m * k` and `2 ≤ |F|`.
* `succProbability_minRankSearchGame_firstUnitSolver_of_min_le`: rank-degenerate `min m k ≤ t`
  attack achieving `succProbability = 1`.
* `succProbability_minRankSearchGame_zeroDummySolver`,
  `succProbability_minRankSearchGame_firstUnitSolver_lt_one`,
  `advantage_minRankDummyDistinguisher`: non-vacuity witnesses (`= 0`, `< 1`, and `= 0`).
* `not_minRankSearchHard_rank_zero`, `not_minRankDecisionHard_rank_zero`,
  `not_minRankSearchHard_rank_degenerate`: asymptotic refutations on broken schedules.

## References

* J. F. Buss, G. S. Frandsen, and J. O. Shallit, *The Computational Complexity of Some Problems of
  Linear Algebra*, J. Comput. Syst. Sci. 58(3), 1999 ([BussFrandsenShallit1999]).
-/

public section

namespace Cslib.Crypto.PostQuantum.MinRank

open Matrix Cslib.Probability Cslib.Crypto.PostQuantum.RankSyndromeDecoding
open scoped NNReal

/-! ### 1. Parameters, instances, linear combinations, and 4-tier `simp` / `grind` API -/

/-- Fixed-parameter specification for MinRank over a finite field `F`: `numMatrices` basis
matrices of dimensions `rows × cols` and target rank bound `rankBound ≤ min rows cols`. -/
structure MinRankParams where
  /-- Number of basis matrices `r`. -/
  numMatrices : ℕ
  /-- Matrix row dimension `m`. -/
  rows : ℕ
  /-- Matrix column dimension `k`. -/
  cols : ℕ
  /-- Target matrix rank bound `t`. -/
  rankBound : ℕ
  /-- At least one basis matrix (`0 < r`). -/
  numMatrices_pos : 0 < numMatrices
  /-- The rank bound fits within `min rows cols`. -/
  rankBound_le_min : rankBound ≤ min rows cols

scoped grind_pattern MinRankParams.numMatrices_pos => self.numMatrices
scoped grind_pattern MinRankParams.rankBound_le_min => self.rankBound

/-- A concrete MinRank instance `(M, M₀, t)` over a ring `F`: a tuple of `r` basis matrices
`M : Fin r → Matrix (Fin m) (Fin k) F`, an inhomogeneous offset matrix `target` (`0` for
homogeneous MinRank), and rank bound `t`. -/
structure MinRankInstance (F : Type*) (r m k : ℕ) where
  /-- Basis matrix tuple `M : Fin r → Matrix (Fin m) (Fin k) F`. -/
  matrices : Fin r → Matrix (Fin m) (Fin k) F
  /-- Inhomogeneous offset matrix `M₀` (`0` for homogeneous MinRank). -/
  target : Matrix (Fin m) (Fin k) F
  /-- Target matrix rank bound `t`. -/
  rankBound : ℕ

/-- Construct a homogeneous MinRank instance (`target = 0`) from basis matrices `M` and rank
bound `t`. -/
@[expose] def MinRankInstance.homogeneous {F : Type*} [Zero F] {r m k : ℕ}
    (M : Fin r → Matrix (Fin m) (Fin k) F) (t : ℕ) : MinRankInstance F r m k :=
  ⟨M, 0, t⟩

/-- Linear combination `∑ i, x i • M i` of a basis matrix tuple `M`. -/
@[expose] def linearComb {F : Type*} [Semiring F] {r m k : ℕ}
    (M : Fin r → Matrix (Fin m) (Fin k) F) (x : Fin r → F) : Matrix (Fin m) (Fin k) F :=
  ∑ i : Fin r, x i • M i

/-- The zero coefficient vector produces the zero matrix. -/
@[simp, scoped grind =]
theorem linearComb_zero {F : Type*} [Semiring F] {r m k : ℕ}
    (M : Fin r → Matrix (Fin m) (Fin k) F) :
    linearComb M 0 = 0 := by
  simp [linearComb]

/-- A single-coordinate vector `Pi.single i c` scales matrix `M i` by `c`. -/
@[simp, scoped grind =]
theorem linearComb_single {F : Type*} [Semiring F] {r m k : ℕ}
    (M : Fin r → Matrix (Fin m) (Fin k) F) (i : Fin r) (c : F) :
    linearComb M (Pi.single i c) = c • M i := by
  simp only [linearComb]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `linearComb` is additive in the coefficient vector `x`. -/
@[simp, scoped grind =]
theorem linearComb_add {F : Type*} [Semiring F] {r m k : ℕ}
    (M : Fin r → Matrix (Fin m) (Fin k) F) (x y : Fin r → F) :
    linearComb M (x + y) = linearComb M x + linearComb M y := by
  simp [linearComb, add_smul, Finset.sum_add_distrib]

/-- `linearComb` commutes with subtraction in the coefficient vector. -/
theorem linearComb_sub {F : Type*} [Ring F] {r m k : ℕ}
    (M : Fin r → Matrix (Fin m) (Fin k) F) (x y : Fin r → F) :
    linearComb M (x - y) = linearComb M x - linearComb M y := by
  simp [linearComb, sub_smul, Finset.sum_sub_distrib]

/-- Evaluate a MinRank instance at coefficient vector `x`: `inst.target + ∑ i, x i • M i`. -/
@[expose] def MinRankInstance.eval {F : Type*} [Semiring F] {r m k : ℕ}
    (inst : MinRankInstance F r m k) (x : Fin r → F) : Matrix (Fin m) (Fin k) F :=
  inst.target + linearComb inst.matrices x

/-- Evaluating a homogeneous MinRank instance gives `linearComb M x`. -/
@[simp, scoped grind =]
theorem MinRankInstance.eval_homogeneous {F : Type*} [Semiring F] {r m k : ℕ}
    (M : Fin r → Matrix (Fin m) (Fin k) F) (t : ℕ) (x : Fin r → F) :
    (MinRankInstance.homogeneous M t).eval x = linearComb M x := by
  simp [MinRankInstance.eval, MinRankInstance.homogeneous]

/-- Evaluating a MinRank instance at `0` returns `inst.target`. -/
@[simp, scoped grind =]
theorem MinRankInstance.eval_zero {F : Type*} [Semiring F] {r m k : ℕ}
    (inst : MinRankInstance F r m k) :
    inst.eval 0 = inst.target := by
  simp [MinRankInstance.eval]

/-- Solution predicate for a MinRank instance: a nonzero coefficient vector `x ≠ 0` such that
`Matrix.rank (inst.eval x) ≤ inst.rankBound`. -/
@[expose] def MinRankInstance.IsSolution {F : Type*} [Field F] {r m k : ℕ}
    (inst : MinRankInstance F r m k) (x : Fin r → F) : Prop :=
  x ≠ 0 ∧ Matrix.rank (inst.eval x) ≤ inst.rankBound

/-- Homogeneous MinRank solution characterization. -/
@[simp, scoped grind =]
theorem MinRankInstance.isSolution_homogeneous_iff {F : Type*} [Field F] {r m k : ℕ}
    (M : Fin r → Matrix (Fin m) (Fin k) F) (t : ℕ) (x : Fin r → F) :
    (MinRankInstance.homogeneous M t).IsSolution x ↔
      x ≠ 0 ∧ Matrix.rank (linearComb M x) ≤ t := by
  simp [MinRankInstance.IsSolution, MinRankInstance.eval, MinRankInstance.homogeneous]

/-- At rank bound `0`, `x` solves `inst` iff `x ≠ 0` and `inst.eval x = 0`. -/
@[simp, scoped grind =]
theorem MinRankInstance.isSolution_rank_zero_iff {F : Type*} [Field F] {r m k : ℕ}
    {inst : MinRankInstance F r m k} (ht : inst.rankBound = 0) (x : Fin r → F) :
    inst.IsSolution x ↔ x ≠ 0 ∧ inst.eval x = 0 := by
  simp only [MinRankInstance.IsSolution, ht, Nat.le_zero]
  exact and_congr_right fun _ => rankWeight_eq_zero

/-- If basis matrix `M i₀ = 0`, then `Pi.single i₀ 1` solves `MinRankInstance.homogeneous M 0`. -/
theorem MinRankInstance.isSolution_homogeneous_of_zero_matrix {F : Type*} [Field F] {r m k : ℕ}
    (M : Fin r → Matrix (Fin m) (Fin k) F) {i₀ : Fin r} (h0 : M i₀ = 0) (t : ℕ) :
    (MinRankInstance.homogeneous M t).IsSolution (Pi.single i₀ 1) := by
  refine ⟨fun h => one_ne_zero (α := F) (by simpa using congrFun h i₀), ?_⟩
  simp [h0]

/-! ### 2. Nonzero coefficient vectors and canonical MinRank games -/

/-- The finite set of nonzero vectors in `Fin r → F`. -/
@[expose] def nonzeroVecs (F : Type*) [Zero F] [Fintype F] [DecidableEq F] (r : ℕ) :
    Finset (Fin r → F) :=
  Finset.univ.filter fun x => x ≠ 0

/-- Membership in `nonzeroVecs F r` is `x ≠ 0`. -/
@[simp, scoped grind =]
theorem mem_nonzeroVecs {F : Type*} [Zero F] [Fintype F] [DecidableEq F] {r : ℕ}
    {x : Fin r → F} :
    x ∈ nonzeroVecs F r ↔ x ≠ 0 := by
  simp [nonzeroVecs]

/-- `nonzeroVecs F r` is nonempty whenever `0 < r` and `Nontrivial F`. -/
theorem nonzeroVecs_nonempty {F : Type*} [Semiring F] [Nontrivial F] [Fintype F] [DecidableEq F]
    {r : ℕ} (hr : 0 < r) : (nonzeroVecs F r).Nonempty :=
  ⟨Pi.single ⟨0, hr⟩ 1, mem_nonzeroVecs.mpr fun h =>
    one_ne_zero (α := F) (by simpa using congrFun h ⟨0, hr⟩)⟩

instance instNonemptyNonzeroVecs {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : MinRankParams) : Nonempty ↥(nonzeroVecs F p.numMatrices) :=
  (nonzeroVecs_nonempty p.numMatrices_pos).coe_sort

instance instNonemptyMinRankSphere {F : Type*} [Field F] [Fintype F]
    (p : MinRankParams) : Nonempty ↥(rankSphere F p.rows p.cols p.rankBound) :=
  (rankSphere_nonempty p.rankBound_le_min).coe_sort

/-- A probabilistic MinRank search solver. -/
abbrev MinRankSolver (F : Type) (r m k : ℕ) : Type :=
  MinRankInstance F r m k → ProbComp (Fin r → F)

/-- A probabilistic MinRank distinguisher. -/
abbrev MinRankDistinguisher (F : Type) (r m k : ℕ) : Type :=
  MinRankInstance F r m k → ProbComp Bool

open Classical in
/-- Planted MinRank search experiment: sample uniform basis matrices `M`, uniform nonzero `x`,
and uniform rank-`t` matrix `E`; set `target := E - linearComb M x` so `inst.eval x = E` has
exact rank `t`; run `A inst` and accept iff the returned `x'` satisfies `inst.IsSolution x'`. -/
@[expose] noncomputable def minRankSearchExperiment (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : MinRankParams)
    (A : MinRankSolver F p.numMatrices p.rows p.cols) : Experiment := do
  let M ← $ᵗ (Fin p.numMatrices → Matrix (Fin p.rows) (Fin p.cols) F)
  let x ← $ᵗ ↥(nonzeroVecs F p.numMatrices)
  let E ← $ᵗ ↥(rankSphere F p.rows p.cols p.rankBound)
  let inst : MinRankInstance F p.numMatrices p.rows p.cols :=
    ⟨M, E.val - linearComb M x.val, p.rankBound⟩
  let x' ← A inst
  return decide (inst.IsSolution x')

/-- The planted MinRank search game (`Game := PMF Bool`). -/
@[expose] noncomputable def minRankSearchGame (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : MinRankParams) (A : MinRankSolver F p.numMatrices p.rows p.cols) : Game :=
  ProbComp.eval (minRankSearchExperiment F p A)

/-- The real (planted rank-`t`) MinRank decision experiment. -/
@[expose] noncomputable def minRankRealExperiment (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : MinRankParams) (D : MinRankDistinguisher F p.numMatrices p.rows p.cols) : Experiment := do
  let M ← $ᵗ (Fin p.numMatrices → Matrix (Fin p.rows) (Fin p.cols) F)
  let x ← $ᵗ ↥(nonzeroVecs F p.numMatrices)
  let E ← $ᵗ ↥(rankSphere F p.rows p.cols p.rankBound)
  D ⟨M, E.val - linearComb M x.val, p.rankBound⟩

/-- The real MinRank decision game (`Game := PMF Bool`). -/
@[expose] noncomputable def minRankRealGame (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : MinRankParams) (D : MinRankDistinguisher F p.numMatrices p.rows p.cols) : Game :=
  ProbComp.eval (minRankRealExperiment F p D)

/-- The uniform MinRank decision experiment: sample `M` and `target` independently and uniformly. -/
@[expose] noncomputable def minRankUniformExperiment (F : Type) [Field F] [Fintype F]
    (p : MinRankParams) (D : MinRankDistinguisher F p.numMatrices p.rows p.cols) : Experiment := do
  let M ← $ᵗ (Fin p.numMatrices → Matrix (Fin p.rows) (Fin p.cols) F)
  let target ← $ᵗ Matrix (Fin p.rows) (Fin p.cols) F
  D ⟨M, target, p.rankBound⟩

/-- The uniform MinRank decision game (`Game := PMF Bool`). -/
@[expose] noncomputable def minRankUniformGame (F : Type) [Field F] [Fintype F]
    (p : MinRankParams) (D : MinRankDistinguisher F p.numMatrices p.rows p.cols) : Game :=
  ProbComp.eval (minRankUniformExperiment F p D)

/-! ### 3. Concrete and asymptotic MinRank hardness predicates -/

/-- Concrete bounded-error Search MinRank hardness against adversary class `Admissible`:
novel to this library. -/
def MinRankSearchWithin (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → MinRankParams)
    (Admissible : (∀ κ, MinRankSolver (F κ) (P κ).numMatrices (P κ).rows (P κ).cols) → Prop)
    (ε : ℕ → ℝ≥0) : Prop :=
  Game.IndistinguishableWithError (fun A κ => minRankSearchGame (F κ) (P κ) (A κ))
    (fun _ _ => PMF.pure false) Admissible ε

/-- Asymptotic Search MinRank hardness against adversary class `Admissible`:
novel to this library. Parameterized by an arbitrary finite-field schedule `F`, parameter schedule
`P`, and caller-supplied adversary class `Admissible`, asserting negligible `Game.succProbability`
in `minRankSearchGame`. Related to Buss–Frandsen–Shallit MinRank ([BussFrandsenShallit1999]); fails
on degenerate schedules such as `rankBound = 0` or `rankBound ≥ min rows cols`. -/
def MinRankSearchHard (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → MinRankParams)
    (Admissible : (∀ κ, MinRankSolver (F κ) (P κ).numMatrices (P κ).rows (P κ).cols) → Prop) :
    Prop :=
  Game.Indistinguishable (fun A κ => minRankSearchGame (F κ) (P κ) (A κ))
    (fun _ _ => PMF.pure false) Admissible

/-- Concrete bounded-error Decision MinRank hardness against distinguisher class `Admissible`:
novel to this library. -/
def MinRankDecisionWithin (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → MinRankParams)
    (Admissible : (∀ κ, MinRankDistinguisher (F κ) (P κ).numMatrices (P κ).rows (P κ).cols) → Prop)
    (ε : ℕ → ℝ≥0) : Prop :=
  Game.IndistinguishableWithError (fun D κ => minRankRealGame (F κ) (P κ) (D κ))
    (fun D κ => minRankUniformGame (F κ) (P κ) (D κ)) Admissible ε

/-- Asymptotic Decision MinRank hardness against distinguisher class `Admissible`:
novel to this library. Parameterized by an arbitrary finite-field schedule `F`, parameter schedule
`P`, and caller-supplied distinguisher class `Admissible`, asserting negligible `Game.advantage`
between `minRankRealGame` and `minRankUniformGame`. Fails on degenerate schedules such as
`rankBound = 0` with `numMatrices < rows * cols`. -/
def MinRankDecisionHard (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → MinRankParams)
    (Admissible : (∀ κ, MinRankDistinguisher (F κ)
      (P κ).numMatrices (P κ).rows (P κ).cols) → Prop) : Prop :=
  Game.Indistinguishable (fun D κ => minRankRealGame (F κ) (P κ) (D κ))
    (fun D κ => minRankUniformGame (F κ) (P κ) (D κ)) Admissible

/-! ### 4. Negative attack witnesses (`t = 0` and rank-degenerate `min m k ≤ t`) -/

open Classical in
/-- Linear-system solver for rank-`0` MinRank: returns a nonzero `x` satisfying `inst.eval x = 0`
when one exists, and `0` otherwise. -/
@[expose] noncomputable def minRankZeroRankSolver {F : Type} [Field F] {r m k : ℕ} :
    MinRankSolver F r m k :=
  fun inst => pure <|
    if h : ∃ x : Fin r → F, x ≠ 0 ∧ inst.eval x = 0 then Classical.choose h else 0

open Classical in
/-- Linear-span membership distinguisher for rank-`0` MinRank: returns `true` iff there exists a
nonzero `x : Fin r → F` with `inst.eval x = 0`. -/
@[expose] noncomputable def minRankSpanDistinguisher {F : Type} [Field F] {r m k : ℕ} :
    MinRankDistinguisher F r m k :=
  fun inst => pure (decide (∃ x : Fin r → F, x ≠ 0 ∧ inst.eval x = 0))

/-- Constant first-unit solver returning `Pi.single ⟨0, hr⟩ 1`. -/
@[expose] def minRankFirstUnitSolver {F : Type} [Zero F] [One F] {r m k : ℕ} (hr : 0 < r) :
    MinRankSolver F r m k :=
  fun _ => pure (Pi.single ⟨0, hr⟩ 1)

/-- **Negative search attack (`t = 0`):** on any rank-`0` MinRank parameter set,
`minRankZeroRankSolver` succeeds with probability `1`. -/
theorem succProbability_minRankSearchGame_zeroRankSolver (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : MinRankParams) (ht : p.rankBound = 0) :
    Game.succProbability (minRankSearchGame F p minRankZeroRankSolver) = 1 := by
  have heval : minRankSearchGame F p minRankZeroRankSolver = PMF.pure true := by
    simp only [minRankSearchGame, minRankSearchExperiment, minRankZeroRankSolver, pmf_norm]
    refine Eq.trans (congrArg (PMF.bind _) (funext fun M =>
      Eq.trans (congrArg (PMF.bind _) (funext fun x =>
        Eq.trans (congrArg (PMF.bind _) (funext fun E => ?_)) (PMF.bind_const _ _)))
        (PMF.bind_const _ _))) (PMF.bind_const _ _)
    have hE0 : E.val = 0 := rankWeight_eq_zero.mp (ht ▸ mem_rankSphere.mp E.property)
    have hex : ∃ y : Fin p.numMatrices → F, y ≠ 0 ∧
        (⟨M, E.val - linearComb M x.val, p.rankBound⟩ :
          MinRankInstance F p.numMatrices p.rows p.cols).eval y = 0 :=
      ⟨x.val, mem_nonzeroVecs.mp x.property, by simp [MinRankInstance.eval, hE0]⟩
    rw [dite_eq_left hex]
    obtain ⟨hneq, hzero⟩ := Classical.choose_spec hex
    exact congrArg PMF.pure
      (@decide_eq_true _ (Classical.propDecidable _)
        ⟨hneq, by rw [hzero, Matrix.rank_zero]; exact Nat.zero_le _⟩)
  simp [heval, Game.succProbability]

/-- Real-valued `Pr[...]` form of `succProbability_minRankSearchGame_zeroRankSolver`. -/
theorem pr_minRankSearchExperiment_zeroRankSolver (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : MinRankParams) (ht : p.rankBound = 0) :
    Pr[minRankSearchExperiment F p minRankZeroRankSolver] = 1 := by
  have h := succProbability_minRankSearchGame_zeroRankSolver F p ht
  simpa [minRankSearchGame, Game.coe_succProbability] using congrArg NNReal.toReal h

/-- Acceptance probability of `minRankSpanDistinguisher` in `minRankUniformGame` is at most
`|F|^r / |F|^{m * k}`. -/
theorem succProbability_minRankUniformGame_spanDistinguisher_le (F : Type) [Field F] [Fintype F]
    (p : MinRankParams) :
    Game.succProbability (minRankUniformGame F p minRankSpanDistinguisher) ≤
      (Fintype.card F : ℝ≥0) ^ p.numMatrices / (Fintype.card F : ℝ≥0) ^ (p.rows * p.cols) := by
  classical
  have hinner : ∀ M : Fin p.numMatrices → Matrix (Fin p.rows) (Fin p.cols) F,
      ((PMF.uniformOfFintype (Matrix (Fin p.rows) (Fin p.cols) F)).bind fun target =>
        PMF.pure (decide (∃ x : Fin p.numMatrices → F, x ≠ 0 ∧
          target + linearComb M x = 0))) true ≤
      (Fintype.card F : ENNReal) ^ p.numMatrices *
        ((Fintype.card F : ENNReal) ^ (p.rows * p.cols))⁻¹ := by
    intro M
    rw [PMF.bind_apply, tsum_fintype]
    set S : Finset (Matrix (Fin p.rows) (Fin p.cols) F) :=
      Finset.univ.image fun x : Fin p.numMatrices → F => -linearComb M x
    have hsum_le : ∑ target : Matrix (Fin p.rows) (Fin p.cols) F,
        PMF.uniformOfFintype (Matrix (Fin p.rows) (Fin p.cols) F) target *
          (PMF.pure (decide (∃ x : Fin p.numMatrices → F, x ≠ 0 ∧
            target + linearComb M x = 0))) true ≤
        ∑ target : Matrix (Fin p.rows) (Fin p.cols) F,
          if target ∈ S then ((Fintype.card F : ENNReal) ^ (p.rows * p.cols))⁻¹ else 0 := by
      refine Finset.sum_le_sum fun target _ => ?_
      by_cases h : ∃ x : Fin p.numMatrices → F, x ≠ 0 ∧ target + linearComb M x = 0
      · obtain ⟨x, _, hx⟩ := h
        have hmem : target ∈ S := Finset.mem_image.mpr
          ⟨x, Finset.mem_univ x, (eq_neg_of_add_eq_zero_left hx).symm⟩
        simp only [hmem, ↓reduceIte, PMF.uniformOfFintype_apply]
        have hcard : Fintype.card (Matrix (Fin p.rows) (Fin p.cols) F) =
            Fintype.card F ^ (p.rows * p.cols) := by
          rw [Fintype.card_congr
            (Matrix.of.symm.trans (Equiv.curry (Fin p.rows) (Fin p.cols) F).symm),
            Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        rw [hcard, Nat.cast_pow]
        exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
      · simp [h]
    refine hsum_le.trans ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (S.card : ENNReal) ≤ (Fintype.card F : ENNReal) ^ p.numMatrices := by
      have h1 : S.card ≤ (Finset.univ : Finset (Fin p.numMatrices → F)).card :=
        Finset.card_image_le
      simpa [Fintype.card_fun, Fintype.card_fin] using (Nat.cast_le (α := ENNReal).mpr h1)
    exact mul_le_mul_of_nonneg_right hcard_le zero_le
  have hbound : (minRankUniformGame F p minRankSpanDistinguisher) true ≤
      (Fintype.card F : ENNReal) ^ p.numMatrices *
        ((Fintype.card F : ENNReal) ^ (p.rows * p.cols))⁻¹ := by
    have hlaw : minRankUniformGame F p minRankSpanDistinguisher =
        (PMF.uniformOfFintype (Fin p.numMatrices → Matrix (Fin p.rows) (Fin p.cols) F)).bind
          fun M =>
            (PMF.uniformOfFintype (Matrix (Fin p.rows) (Fin p.cols) F)).bind fun target =>
              PMF.pure (decide (∃ x : Fin p.numMatrices → F, x ≠ 0 ∧
                target + linearComb M x = 0)) := by
      simp only [minRankUniformGame, minRankUniformExperiment, minRankSpanDistinguisher,
        MinRankInstance.eval, pmf_norm, ProbComp.eval_uniform]
      refine congrArg (PMF.bind _) (funext fun M => congrArg (PMF.bind _) (funext fun target =>
        congrArg PMF.pure ?_))
      by_cases h : ∃ x : Fin p.numMatrices → F, x ≠ 0 ∧ target + linearComb M x = 0 <;> simp [h]
    rw [hlaw, PMF.bind_apply]
    calc ∑' M, PMF.uniformOfFintype _ M * _
        ≤ ∑' M, PMF.uniformOfFintype _ M *
            ((Fintype.card F : ENNReal) ^ p.numMatrices *
              ((Fintype.card F : ENNReal) ^ (p.rows * p.cols))⁻¹) :=
          tsum_le_tsum fun M => mul_le_mul_of_nonneg_left (hinner M) zero_le
      _ = (Fintype.card F : ENNReal) ^ p.numMatrices *
            ((Fintype.card F : ENNReal) ^ (p.rows * p.cols))⁻¹ := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hne : (Fintype.card F : ENNReal) ^ p.numMatrices *
      ((Fintype.card F : ENNReal) ^ (p.rows * p.cols))⁻¹ ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) ?_
    exact ENNReal.inv_ne_top.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  have hnn := ENNReal.toNNReal_mono hne hbound
  rw [Game.succProbability]
  refine hnn.trans_eq ?_
  rw [div_eq_mul_inv]
  ennreal_to_nnreal

/-- **Negative decision attack (`t = 0`):** on any rank-`0` MinRank parameter set with
`numMatrices < rows * cols` and `2 ≤ |F|`, `minRankSpanDistinguisher` achieves
`Game.advantage ≥ 1 / 2`. -/
theorem half_le_advantage_minRankSpanDistinguisher_rank_zero (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : MinRankParams) (ht : p.rankBound = 0)
    (hdim : p.numMatrices < p.rows * p.cols) (hF : 2 ≤ Fintype.card F) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage (minRankRealGame F p minRankSpanDistinguisher)
        (minRankUniformGame F p minRankSpanDistinguisher) := by
  classical
  have hreal : minRankRealGame F p minRankSpanDistinguisher = PMF.pure true := by
    simp only [minRankRealGame, minRankRealExperiment, minRankSpanDistinguisher, pmf_norm]
    refine Eq.trans (congrArg (PMF.bind _) (funext fun M =>
      Eq.trans (congrArg (PMF.bind _) (funext fun x =>
        Eq.trans (congrArg (PMF.bind _) (funext fun E => ?_)) (PMF.bind_const _ _)))
        (PMF.bind_const _ _))) (PMF.bind_const _ _)
    have hE0 : E.val = 0 := rankWeight_eq_zero.mp (ht ▸ mem_rankSphere.mp E.property)
    exact congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _)
      ⟨x.val, mem_nonzeroVecs.mp x.property, by simp [MinRankInstance.eval, hE0]⟩)
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  have hunif_le : Game.succProbability (minRankUniformGame F p minRankSpanDistinguisher) ≤
      1 / 2 := by
    refine (succProbability_minRankUniformGame_spanDistinguisher_le F p).trans ?_
    have hq_pos : (0 : ℝ≥0) < (Fintype.card F : ℝ≥0) := Nat.cast_pos.mpr Fintype.card_pos
    have h2q : (2 : ℝ≥0) ≤ (Fintype.card F : ℝ≥0) := by exact_mod_cast hF
    have hpow_le : (2 : ℝ≥0) * (Fintype.card F : ℝ≥0) ^ p.numMatrices ≤
        (Fintype.card F : ℝ≥0) ^ (p.rows * p.cols) := by
      calc (2 : ℝ≥0) * (Fintype.card F : ℝ≥0) ^ p.numMatrices
          ≤ (Fintype.card F : ℝ≥0) * (Fintype.card F : ℝ≥0) ^ p.numMatrices :=
            mul_le_mul_of_nonneg_right h2q zero_le
        _ = (Fintype.card F : ℝ≥0) ^ (p.numMatrices + 1) := (pow_succ' _ _).symm
        _ ≤ (Fintype.card F : ℝ≥0) ^ (p.rows * p.cols) :=
            pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ Fintype.card F by omega)) hdim
    rw [div_le_iff₀ (pow_pos hq_pos _)]
    calc (Fintype.card F : ℝ≥0) ^ p.numMatrices
        = (1 / 2 : ℝ≥0) * (2 * (Fintype.card F : ℝ≥0) ^ p.numMatrices) := by ring
      _ ≤ (1 / 2 : ℝ≥0) * (Fintype.card F : ℝ≥0) ^ (p.rows * p.cols) :=
          mul_le_mul_of_nonneg_left hpow_le zero_le
  have hle1 : Game.succProbability (minRankUniformGame F p minRankSpanDistinguisher) ≤ 1 :=
    Game.succProbability_le_one _
  rw [← NNReal.coe_le_coe, NNReal.coe_sub hle1, NNReal.coe_one]
  have hunifR : (Game.succProbability (minRankUniformGame F p minRankSpanDistinguisher) : ℝ) ≤
      1 / 2 := by exact_mod_cast hunif_le
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hhalf]
  linarith

/-- **Negative search attack (rank-degenerate `min m k ≤ t`):** when the rank bound reaches
`min rows cols`, every matrix has rank `≤ t`, so `minRankFirstUnitSolver` succeeds with
probability `1`. -/
theorem succProbability_minRankSearchGame_firstUnitSolver_of_min_le (F : Type) [Field F]
    [Fintype F] [DecidableEq F] (p : MinRankParams) (hdeg : min p.rows p.cols ≤ p.rankBound) :
    Game.succProbability
      (minRankSearchGame F p (minRankFirstUnitSolver p.numMatrices_pos)) = 1 := by
  have heval :
      minRankSearchGame F p (minRankFirstUnitSolver p.numMatrices_pos) = PMF.pure true := by
    simp only [minRankSearchGame, minRankSearchExperiment, minRankFirstUnitSolver, pmf_norm]
    refine Eq.trans (congrArg (PMF.bind _) (funext fun M =>
      Eq.trans (congrArg (PMF.bind _) (funext fun x =>
        Eq.trans (congrArg (PMF.bind _) (funext fun E => ?_)) (PMF.bind_const _ _)))
        (PMF.bind_const _ _))) (PMF.bind_const _ _)
    exact congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _)
      ⟨fun h => one_ne_zero (α := F) (by simpa using congrFun h ⟨0, p.numMatrices_pos⟩),
        (rankWeight_le_min _).trans hdeg⟩)
  simp [heval, Game.succProbability]

/-! ### 5. Non-vacuity witnesses (`succProbability = 0`, `< 1`, and `advantage = 0`) -/

/-- The constant-zero dummy solver for MinRank. -/
@[expose] def minRankZeroDummySolver {F : Type} [Zero F] {r m k : ℕ} : MinRankSolver F r m k :=
  fun _ => pure 0

/-- **Non-vacuity (`= 0 < 1`):** `minRankZeroDummySolver` never satisfies `x ≠ 0`, so it has
`Game.succProbability = 0`. -/
theorem succProbability_minRankSearchGame_zeroDummySolver (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : MinRankParams) :
    Game.succProbability (minRankSearchGame F p minRankZeroDummySolver) = 0 := by
  have heval : minRankSearchGame F p minRankZeroDummySolver = PMF.pure false := by
    simp only [minRankSearchGame, minRankSearchExperiment, minRankZeroDummySolver, pmf_norm]
    refine Eq.trans (congrArg (PMF.bind _) (funext fun M =>
      Eq.trans (congrArg (PMF.bind _) (funext fun x =>
        Eq.trans (congrArg (PMF.bind _) (funext fun E => ?_)) (PMF.bind_const _ _)))
        (PMF.bind_const _ _))) (PMF.bind_const _ _)
    exact congrArg PMF.pure (@decide_eq_false _ (Classical.propDecidable _) fun h => h.1 rfl)
  simp [heval, Game.succProbability]

/-- **Non-trivial non-vacuity (`< 1`):** for `2 ≤ p.numMatrices` and `p.rankBound < min p.rows
p.cols`, even the nonzero constant solver `minRankFirstUnitSolver` has
`Game.succProbability < 1`. -/
theorem succProbability_minRankSearchGame_firstUnitSolver_lt_one (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (p : MinRankParams) (hr2 : 2 ≤ p.numMatrices)
    (hlt : p.rankBound < min p.rows p.cols) :
    Game.succProbability
      (minRankSearchGame F p (minRankFirstUnitSolver p.numMatrices_pos)) < 1 := by
  classical
  have hfail_pos : 0 < Game.failProbability
      (minRankSearchGame F p (minRankFirstUnitSolver p.numMatrices_pos)) := by
    rw [Game.failProbability]
    refine ENNReal.toNNReal_pos ?_ (PMF.apply_ne_top _ _)
    rw [← PMF.mem_support_iff]
    let e₀ : Fin p.numMatrices → F := Pi.single ⟨0, p.numMatrices_pos⟩ 1
    let x₁ : Fin p.numMatrices → F := Pi.single ⟨1, by omega⟩ 1
    have hx₁_ne : x₁ ≠ 0 :=
      fun h => one_ne_zero (α := F) (by simpa [x₁] using congrFun h ⟨1, by omega⟩)
    let E₀ : Matrix (Fin p.rows) (Fin p.cols) F := diagRankMatrix F p.rows p.cols p.rankBound
    have hE₀_mem : E₀ ∈ rankSphere F p.rows p.cols p.rankBound :=
      mem_rankSphere.mpr (rankWeight_diagRankMatrix F p.rankBound_le_min)
    let D : Matrix (Fin p.rows) (Fin p.cols) F := diagRankMatrix F p.rows p.cols (min p.rows p.cols)
    let M₀ : Fin p.numMatrices → Matrix (Fin p.rows) (Fin p.cols) F :=
      fun i => if i = ⟨0, p.numMatrices_pos⟩ then D - E₀ else 0
    have heval_e0 : (⟨M₀, E₀ - linearComb M₀ x₁, p.rankBound⟩ :
        MinRankInstance F p.numMatrices p.rows p.cols).eval e₀ = D := by
      have hx1_comb : linearComb M₀ x₁ = 0 := by
        simp only [x₁, linearComb_single, M₀]
        have hne : (⟨1, by omega⟩ : Fin p.numMatrices) ≠ ⟨0, p.numMatrices_pos⟩ :=
          Fin.ne_of_val_ne (by simp)
        simp [hne]
      have he0_comb : linearComb M₀ e₀ = D - E₀ := by
        simp [e₀, linearComb_single, M₀]
      simp [MinRankInstance.eval, hx1_comb, he0_comb]
    have hnot_sol : ¬ (⟨M₀, E₀ - linearComb M₀ x₁, p.rankBound⟩ :
        MinRankInstance F p.numMatrices p.rows p.cols).IsSolution e₀ := by
      intro hsol
      have hrank : Matrix.rank D = min p.rows p.cols := rankWeight_diagRankMatrix F le_rfl
      rw [MinRankInstance.IsSolution, heval_e0, hrank] at hsol
      dsimp only at hsol
      omega
    have hsupp : ∀ {α : Type} [Fintype α] [Nonempty α] (a : α),
        a ∈ (PMF.uniformOfFintype α).support := fun a => by
      simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
    simp only [minRankSearchGame, minRankSearchExperiment, minRankFirstUnitSolver, pmf_norm,
      ProbComp.eval_uniform, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨M₀, hsupp M₀, ⟨x₁, mem_nonzeroVecs.mpr hx₁_ne⟩, hsupp _, ⟨E₀, hE₀_mem⟩, hsupp _,
      (@decide_eq_false _ (Classical.propDecidable _) hnot_sol).symm⟩
  have hsum := Game.succProbability_add_failProbability
    (minRankSearchGame F p (minRankFirstUnitSolver p.numMatrices_pos))
  have hlt_add : Game.succProbability
      (minRankSearchGame F p (minRankFirstUnitSolver p.numMatrices_pos)) <
      Game.succProbability (minRankSearchGame F p (minRankFirstUnitSolver p.numMatrices_pos)) +
      Game.failProbability (minRankSearchGame F p (minRankFirstUnitSolver p.numMatrices_pos)) :=
    lt_add_of_pos_right _ hfail_pos
  rwa [hsum] at hlt_add

/-- Constant-`false` dummy distinguisher for MinRank. -/
@[expose] def minRankDummyDistinguisher {F : Type} {r m k : ℕ} : MinRankDistinguisher F r m k :=
  fun _ => pure false

/-- **Decision non-vacuity (`= 0 < 1`):** `minRankDummyDistinguisher` achieves advantage `0`. -/
theorem advantage_minRankDummyDistinguisher (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : MinRankParams) :
    Game.advantage (minRankRealGame F p minRankDummyDistinguisher)
      (minRankUniformGame F p minRankDummyDistinguisher) = 0 := by
  have h1 : minRankRealGame F p minRankDummyDistinguisher = PMF.pure false := by
    simp only [minRankRealGame, minRankRealExperiment, minRankDummyDistinguisher, pmf_norm,
      ProbComp.eval_uniform]
    rw [PMF.bind_const, PMF.bind_const, PMF.bind_const]
  have h2 : minRankUniformGame F p minRankDummyDistinguisher = PMF.pure false := by
    simp only [minRankUniformGame, minRankUniformExperiment, minRankDummyDistinguisher, pmf_norm,
      ProbComp.eval_uniform]
    rw [PMF.bind_const, PMF.bind_const]
  rw [h1, h2, Game.advantage_self]

/-! ### 6. Asymptotic refutations on broken parameter schedules -/

/-- `MinRankSearchHard` fails on any parameter schedule with `rankBound = 0` whenever
`minRankZeroRankSolver` is admissible. -/
theorem not_minRankSearchHard_rank_zero (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → MinRankParams) (ht : ∀ κ, (P κ).rankBound = 0)
    (Admissible : (∀ κ, MinRankSolver (F κ) (P κ).numMatrices (P κ).rows (P κ).cols) → Prop)
    (hadm : Admissible (fun _ => minRankZeroRankSolver)) :
    ¬ MinRankSearchHard F P Admissible := by
  intro hhard
  have hneg := (Game.indistinguishable_pure_false_iff _ _).mp hhard
    (fun _ => minRankZeroRankSolver) hadm
  refine not_negligible_of_half_le (fun κ => ?_) hneg
  rw [succProbability_minRankSearchGame_zeroRankSolver (F κ) (P κ) (ht κ)]
  norm_num

/-- `MinRankDecisionHard` fails on any parameter schedule with `rankBound = 0`,
`numMatrices < rows * cols`, and `2 ≤ |F κ|` whenever `minRankSpanDistinguisher` is admissible. -/
theorem not_minRankDecisionHard_rank_zero (F : ℕ → Type) [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)] (P : ℕ → MinRankParams) (ht : ∀ κ, (P κ).rankBound = 0)
    (hdim : ∀ κ, (P κ).numMatrices < (P κ).rows * (P κ).cols)
    (hF : ∀ κ, 2 ≤ Fintype.card (F κ))
    (Admissible : (∀ κ, MinRankDistinguisher (F κ) (P κ).numMatrices (P κ).rows (P κ).cols) → Prop)
    (hadm : Admissible (fun _ => minRankSpanDistinguisher)) :
    ¬ MinRankDecisionHard F P Admissible := by
  intro hhard
  have hneg := hhard (fun _ => minRankSpanDistinguisher) hadm
  exact not_negligible_of_half_le
    (fun κ => half_le_advantage_minRankSpanDistinguisher_rank_zero (F κ) (P κ)
      (ht κ) (hdim κ) (hF κ)) hneg

/-- `MinRankSearchHard` fails on any rank-degenerate parameter schedule (`min rows cols ≤
rankBound`) whenever `minRankFirstUnitSolver` is admissible. -/
theorem not_minRankSearchHard_rank_degenerate (F : ℕ → Type) [∀ κ, Field (F κ)]
    [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)] (P : ℕ → MinRankParams)
    (hdeg : ∀ κ, min (P κ).rows (P κ).cols ≤ (P κ).rankBound)
    (Admissible : (∀ κ, MinRankSolver (F κ) (P κ).numMatrices (P κ).rows (P κ).cols) → Prop)
    (hadm : Admissible (fun κ => minRankFirstUnitSolver (P κ).numMatrices_pos)) :
    ¬ MinRankSearchHard F P Admissible := by
  intro hhard
  have hneg := (Game.indistinguishable_pure_false_iff _ _).mp hhard
    (fun κ => minRankFirstUnitSolver (P κ).numMatrices_pos) hadm
  refine not_negligible_of_half_le (fun κ => ?_) hneg
  rw [succProbability_minRankSearchGame_firstUnitSolver_of_min_le (F κ) (P κ) (hdeg κ)]
  norm_num

/-- Concrete binary (`ZMod 2`) MinRank attack and non-vacuity witnesses on `2 × 2` matrices. -/
private example :
    let pZero : MinRankParams := ⟨2, 2, 2, 0, by omega, by omega⟩
    let pMid : MinRankParams := ⟨2, 2, 2, 1, by omega, by omega⟩
    Game.succProbability (minRankSearchGame (ZMod 2) pZero minRankZeroRankSolver) = 1 ∧
      (1 / 2 : ℝ≥0) ≤ Game.advantage (minRankRealGame (ZMod 2) pZero minRankSpanDistinguisher)
        (minRankUniformGame (ZMod 2) pZero minRankSpanDistinguisher) ∧
      Game.succProbability
        (minRankSearchGame (ZMod 2) pMid (minRankFirstUnitSolver pMid.numMatrices_pos)) < 1 ∧
      Game.advantage (minRankRealGame (ZMod 2) pMid minRankDummyDistinguisher)
        (minRankUniformGame (ZMod 2) pMid minRankDummyDistinguisher) < 1 := by
  dsimp only
  refine ⟨succProbability_minRankSearchGame_zeroRankSolver (ZMod 2) _ rfl,
    half_le_advantage_minRankSpanDistinguisher_rank_zero (ZMod 2) _ rfl (by decide) (by simp),
    succProbability_minRankSearchGame_firstUnitSolver_lt_one (ZMod 2) _ (by decide) (by decide),
    ?_⟩
  rw [advantage_minRankDummyDistinguisher]
  norm_num

end Cslib.Crypto.PostQuantum.MinRank
