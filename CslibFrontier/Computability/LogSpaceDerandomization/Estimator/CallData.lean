/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorTerms
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankEnvironmentData

/-!
# The calls of the estimator as data

The digits of the estimates are specified by recursion over *calls*: a row call asks for a port of
a row task at a budget and an environment, a vector call for a vector task at a budget and an
environment. The calls are data that do not depend on the prime of the input: suffixes and
environments are stored by the natural representatives of their field elements
(`HierarchyRankEnvironmentData`). Each call made by a descriptor or a vector line is reconstructed
from its caller without the cursor, and agrees with the mathematical task of the estimator
(`RowTaskData.ofTask`, `VecTaskData.ofTask`).

## Main definitions

* `RowFrameData`, `RowTaskData`, `VecTaskData`: frames, row tasks and vector tasks as data.
* `RowCallData`, `VecCallData`: the calls of rows and vectors.
* `Desc.visitContext`, `Desc.visitPrelude`: the budget, word and moved environment of a
  descriptor, and the source test.
* `Desc.firstRowCall`, `Desc.secondRowCall`, `Desc.singlePortCall`: the row calls of a descriptor.
* `RowCallData.sourceDetectorCall`, `VecCallData.scoreCall`, `VecCallData.correctionCall`,
  `VecCallData.parentRewardCall`, `VecCallData.midpointRewardCall`, `VecCallData.walkCall`: the
  calls of the copy lines, of the detector and reward lines, and of the walks of a vector.

## Main results

* `Desc.admissibleData_ofTask`, `Desc.visitContext_ofTask`, `Desc.visitPrelude_ofTask`: the tests
  on data agree with the descriptor's admissibility, walk and source test.
* `Desc.firstRowCall_of_admissible`, `DescKind.firstRowTask_ofTask`: the first call of an
  admissible descriptor reads the task of its line.
* `Desc.firstRowCall_budget_add_slack_le`, `Desc.secondRowCall_budget_add_slack_le`: the calls of a
  descriptor pay its slack.
* `RowCallData.acceptsMidpoint_of_left`, `RowCallData.sourceDetectorCall_ofTask`,
  `VecCallData.walkCall_ofTask`, `VecCallData.scoreCall_ofTask`,
  `VecCallData.correctionCall_ofTask`, `VecCallData.parentRewardCall_ofTask`,
  `VecCallData.midpointRewardCall_ofTask`: agreement with the lines of the estimator.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib Cslib.Probability Cslib.LogSpaceEstimation NormalizedMoments

/-! ### Frames and row tasks -/

/-- The data of a row frame. Its suffixes list representatives in the order they are appended. -/
structure RowFrameData where
  /-- The source role. -/
  source : Fin 3
  /-- The terminal role. -/
  terminal : Fin 3
  /-- The source exponent. -/
  u : ℕ
  /-- The terminal exponent. -/
  a : ℕ
  /-- The usage exponent. -/
  t : ℕ
  /-- The source suffix. -/
  ss : List ℕ
  /-- The terminal suffix. -/
  st : List ℕ

namespace RowFrameData

/-- Store a frame, taking the natural representative of every suffix symbol. -/
@[expose] def ofFrame {P : ℕ} (F : RowFrame P 3) : RowFrameData :=
  ⟨F.source, F.terminal, F.u, F.a, F.t, F.ss.map ZMod.val, F.st.map ZMod.val⟩

/-- Interpret the stored frame with distinct roles and a usage exponent covering its terminal. -/
@[expose] def toFrame (P : ℕ) (F : RowFrameData)
    (hne : F.source ≠ F.terminal) (ht : F.a ≤ F.t) : RowFrame P 3 :=
  ⟨F.source, F.terminal, hne, F.u, F.a, F.t, ht, F.ss.map Nat.cast, F.st.map Nat.cast⟩

@[simp] theorem toFrame_ofFrame {P : ℕ} [NeZero P] (F : RowFrame P 3) :
    (ofFrame F).toFrame P F.ne F.usage_le = F := by
  cases F
  simp [toFrame, ofFrame, List.map_map, Function.comp_def]

/-- Change the terminal exponent and extend the usage exponent as for a same-endpoint child. -/
@[expose] def childFrame (F : RowFrameData) (k : ℕ) : RowFrameData :=
  { F with a := k, t := max F.a k }

end RowFrameData

/-- The stored frame, stage, kind and preparation bit of a row task. -/
structure RowTaskData (m : ℕ) where
  /-- The frame shared with the geometry and environment operations. -/
  frame : RowFrameData
  /-- The hierarchy stage. -/
  stage : ℕ
  /-- The kind of the task. -/
  kind : RowKind (Fin (m + 1))
  /-- Whether this task asks for the preparation. -/
  prep : Bool

namespace RowTaskData

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ}

/-- Store the task with its frame's suffixes represented by natural numbers. -/
@[expose] def ofTask (τ : RowTask P HP) : RowTaskData HP.m :=
  ⟨.ofFrame τ.frame, τ.stage, τ.kind, τ.prep⟩

/-- Interpret a stored task over the input field. -/
@[expose] def toTask (τ : RowTaskData HP.m)
    (hne : τ.frame.source ≠ τ.frame.terminal) (ht : τ.frame.a ≤ τ.frame.t) : RowTask P HP :=
  ⟨τ.frame.toFrame P hne ht, τ.stage, τ.kind, τ.prep⟩

@[simp] theorem toTask_ofTask [NeZero P] (τ : RowTask P HP) :
    (ofTask τ).toTask τ.frame.ne τ.frame.usage_le = τ := by
  cases τ
  simp [ofTask, toTask]

variable {m : ℕ}

/-- Request preparation at the same frame and stage. -/
@[expose] def preparation (τ : RowTaskData m) : RowTaskData m :=
  { τ with prep := true }

/-- Request the negative correction of a residual for the given number of correction rounds. -/
@[expose] def negative (τ : RowTaskData m) (rounds : ℕ) : RowTaskData m :=
  ⟨τ.frame.childFrame τ.stage, τ.stage, .corr (rounds - 1), false⟩

/-- The bin at the given exponent with the same endpoints. -/
@[expose] def direct (τ : RowTaskData m) (k : ℕ) : RowTaskData m :=
  ⟨τ.frame.childFrame k, τ.stage, .bin, false⟩

/-- Build the left factor's task. Its terminal is the midpoint with an empty suffix. -/
@[expose] def left (τ : RowTaskData m) (κ : RowKind (Fin (m + 1))) : RowTaskData m :=
  let f := τ.frame
  ⟨{ f with terminal := Fin.third f.source f.terminal, a := τ.stage, t := τ.stage, st := [] },
    τ.stage, κ, false⟩

/-- Resolve and construct the left product task when the parent kind has one. -/
@[expose] def resolveLeft (τ : RowTaskData m) (rounds : ℕ) : Option (RowTaskData m) :=
  (τ.kind.leftFactor rounds).map τ.left

/-- Build the right factor's bin task. Its source is the midpoint with an empty suffix. -/
@[expose] def right (τ : RowTaskData m) (k : ℕ) : RowTaskData m :=
  let f := τ.frame.childFrame k
  ⟨{ f with source := Fin.third f.source f.terminal, u := τ.stage, ss := [] },
    τ.stage, .bin, false⟩

/-- The bin of the copies of the previous stage. Push each symbol onto the corresponding suffix
using its representative modulo the input prime. -/
@[expose] def copy (τ : RowTaskData m) (P k : ℕ) (i j : Fin (m + 1)) : RowTaskData m :=
  let f := τ.frame.childFrame k
  ⟨{ f with ss := i.val % P :: f.ss, st := j.val % P :: f.st },
    τ.stage - 1, .copyBin j, false⟩

theorem ofTask_preparation (τ : RowTask P HP) :
    ofTask τ.preparation = (ofTask τ).preparation := rfl

theorem ofTask_negative (τ : RowTask P HP) :
    ofTask τ.negative = (ofTask τ).negative HP.k := rfl

theorem ofTask_direct (τ : RowTask P HP) (k : ℕ) :
    ofTask (τ.direct k) = (ofTask τ).direct k := rfl

theorem ofTask_left (τ : RowTask P HP) (κ : RowKind (Fin (HP.m + 1))) :
    ofTask (τ.left κ) = (ofTask τ).left κ := rfl

theorem ofTask_resolveLeft (τ : RowTask P HP) :
    (τ.leftKind.map τ.left).map ofTask = (ofTask τ).resolveLeft HP.k := by
  rw [Option.map_map, RowTask.leftKind_eq_leftFactor]
  rfl

theorem ofTask_right (τ : RowTask P HP) (k : ℕ) :
    ofTask (τ.right k) = (ofTask τ).right k := rfl

theorem ofTask_copy (τ : RowTask P HP) (k : ℕ) (i j : Fin (HP.m + 1)) :
    ofTask (τ.copy k i j) = (ofTask τ).copy P k i j := by
  simp [ofTask, RowTask.copy, RowTask.copyFrame, RowTask.childFrame, RowFrameData.childFrame,
    RowFrameData.ofFrame, copy, ZMod.val_natCast]

end RowTaskData

/-! ### Tests and moves of stored environments -/

namespace RowFrameData

/-- Test an endpoint `v` at the exponent `k`, its role and its suffix: its mask and the fit of its
padded identifier along the word. -/
@[expose] def endpointFits (P m k : ℕ) (role : Fin 3) (suffix : List ℕ)
    (w : List (Letter 3)) (σ : EnvData 3) (v : ℕ) : Bool :=
  let L := sideData P k
  let id := identifierData P (modData P (m + 1)) suffix v
  retainsData P L id (σ role) && fitsData P L role id (w.map Letter.wrapped) (σ role)

/-- Test the source and spectators of a word in the stored environment. -/
@[expose] def sourceFits (F : RowFrameData) (P m : ℕ) (w : List (Letter 3)) (σ : EnvData 3)
    (x : ℕ) : Bool :=
  endpointFits P m F.u F.source F.ss w σ x &&
    restFitsData P F.source F.terminal (w.map Letter.wrapped) σ

/-- Test the visited endpoint in the stored environment. -/
@[expose] def terminalFits (F : RowFrameData) (P m b : ℕ) (w : List (Letter 3)) (σ : EnvData 3)
    (y : ℕ) : Bool :=
  endpointFits P m b F.terminal F.st w σ y

/-- Test the target of an exact line, at the larger of the row and line exponents. -/
@[expose] def exactTarget (F : RowFrameData) (P m k : ℕ) (σ : EnvData 3) (y : ℕ) : Bool :=
  F.terminalFits P m (max F.a k) [] σ y

/-- Move a stored environment by the word at the given terminal exponent. -/
@[expose] def move (F : RowFrameData) (P b : ℕ) (w : List (Letter 3)) (σ : EnvData 3) :
    EnvData 3 :=
  pairMoveData P F.source F.terminal (sideData P F.u) (sideData P b) (w.map Letter.wrapped) σ

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]

/-- Moving stored data from a field environment preserves its canonical representation. -/
theorem move_ofEnv (F : RowFrameData) (b : ℕ) (w : List (Letter 3)) (σ : Environment P 3) :
    F.move P b w (ofEnv σ) = ofEnv
      (pairMove F.source F.terminal (side P F.u) (side P b) (w.map Letter.wrapped) σ) := by
  rw [move, sideData_eq_side, sideData_eq_side, pairMoveData_ofEnv]

theorem endpointFits_ofEnv (k : ℕ) (role : Fin 3) (ss : List (ZMod P))
    (w : List (Letter 3)) (σ : Environment P 3) (v : ZMod P) :
    endpointFits P HP.m k role (ss.map ZMod.val) w (ofEnv σ) v.val = true ↔
      retainedMask role (side P k) (copyBase P HP) ss σ v ∧
        ChannelFits (side P k) role (CopyPadding.identifier (copyBase P HP) ss v)
          (w.map Letter.wrapped) (σ role) := by
  rw [endpointFits, Bool.and_eq_true, ← val_copyBase (P := P) (HP := HP),
    retainsData_identifierData, sideData_eq_side, identifierData_val]
  exact and_congr_right fun _ => fitsData_ofChannel ..

/-- The stored source test agrees with the source and spectator conditions of a descriptor. -/
theorem sourceFits_ofFrame (F : RowFrame P 3) (w : List (Letter 3)) (σ : Environment P 3)
    (x : ZMod P) :
    (ofFrame F).sourceFits P HP.m w (ofEnv σ) x.val = true ↔
      F.SourceFits (copyBase P HP) (w.map Letter.wrapped) σ x := by
  simp only [sourceFits, Bool.and_eq_true, ofFrame]
  rw [endpointFits_ofEnv (HP := HP), restFitsData, decide_eq_true_eq, RowFrame.SourceFits,
    RowFrame.X, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  simpa only [ofEnv, ZMod.val_zero] using
    (fitsData_ofChannel P j (0 : ZMod P) (w.map Letter.wrapped) (σ j))

/-- The stored terminal test agrees with the terminal condition of a descriptor. -/
theorem terminalFits_ofFrame (F : RowFrame P 3) (b : ℕ) (w : List (Letter 3))
    (σ : Environment P 3) (y : ZMod P) :
    (ofFrame F).terminalFits P HP.m b w (ofEnv σ) y.val = true ↔
      F.TerminalFits (copyBase P HP) b (w.map Letter.wrapped) σ y :=
  endpointFits_ofEnv (HP := HP) b F.terminal F.st w σ y

/-- The target test of an exact line uses the mask of the line. -/
theorem exactTarget_ofFrame (F : RowFrame P 3) (k : ℕ) (σ : Environment P 3) (y : ZMod P) :
    (ofFrame F).exactTarget P HP.m k (ofEnv σ) y.val = true ↔
      F.Y (copyBase P HP) (max F.a k) σ y := by
  rw [exactTarget, terminalFits_ofFrame (HP := HP)]
  simp [ofFrame, RowFrame.TerminalFits, ChannelFits]

/-- Moving a stored environment agrees with the descriptor's environment move. -/
theorem move_ofFrame (F : RowFrame P 3) (b : ℕ) (w : List (Letter 3)) (σ : Environment P 3) :
    (ofFrame F).move P b w (ofEnv σ) = ofEnv (F.move b (w.map Letter.wrapped) σ) := by
  rw [move_ofEnv]
  rfl

end RowFrameData

/-! ### Admissibility and visits of stored descriptors -/

variable {m : ℕ}

/-- Whether a task is a bin, is a copy bin, and admits product lines. -/
@[expose] def RowKind.lineFlags {S : Type} : RowKind S → Bool × Bool × Bool
  | .bin => (true, false, false)
  | .copyBin _ => (false, true, true)
  | .pilotCorr i | .corr i | .score i => (false, false, decide (0 < i))

/-- Whether a descriptor kind has a line, from the flags of the task kind, whether the stage is
zero, whether the exponent is in range, and whether it is the task's terminal exponent or its
stage. -/
@[expose] def DescKind.selectLine {S : Type} :
    DescKind S × (Bool × Bool × Bool) × Bool × Bool × Bool × Bool → Bool
  | (κ, (bin, copyBin, left), zero, inRange, atTask, atStage) =>
    match κ with
    | .prep => atTask
    | .direct => !bin && inRange
    | .product => left && inRange
    | .neg => copyBin && atStage
    | .exact => bin && zero && inRange
    | .copy _ _ => bin && !zero && inRange

/-- Whether a descriptor kind has a line in a stored task at the exponent `k`. -/
@[expose] def DescKind.fitsData (κ : DescKind (Fin (m + 1))) (p : EstimatorParams)
    (τ : RowTaskData m) (k : ℕ) : Bool :=
  DescKind.selectLine (κ, τ.kind.lineFlags, decide (τ.stage = 0),
    decide (k ≤ p.roof) && decide (τ.stage ≤ k + p.pad), decide (k = τ.frame.a),
    decide (k = τ.stage))

theorem DescKind.fitsData_ofTask {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} (p : EstimatorParams) (τ : RowTask P HP) (k : ℕ)
    (κ : DescKind (Fin (HP.m + 1))) :
    κ.fitsData p (.ofTask τ) k = true ↔ κ.Fits p τ k := by
  rcases τ with ⟨F, l, kind, prep⟩
  cases kind
  case' bin => cases l
  case' pilotCorr i => cases i
  case' corr i => cases i
  case' score i => cases i
  all_goals
    cases κ <;>
      simp [DescKind.fitsData, RowTaskData.ofTask, RowFrameData.ofFrame, DescKind.selectLine,
        RowKind.lineFlags, DescKind.Fits, DescKind.line, lineSet, binRange, lineExponent,
        RowTask.leftKind, and_comm, decide_eq_true_eq] <;> grind

/-- The number of steps of the walk of a descriptor, capped at `4 l d` so that the word of a
descriptor outside its group has a bounded length. -/
@[expose] def Desc.cappedSteps (D : Desc m) (l a M d : ℕ) : ℕ :=
  min (D.steps l a M d) (4 * l * d)

/-- Test admissibility using stored task data. The word test caps its exponent. -/
@[expose] def Desc.admissibleData (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (M d : ℕ) : Bool :=
  let a := τ.frame.a
  let k := D.exponent a d
  (decide (d ≤ a + D.offset) && D.kind.fitsData p τ k) &&
    (decide (D.diff < slackCount M (lineOffset a) d k) &&
      decide (D.word < letterCount 3 ^ D.cappedSteps p.walk a M d))

/-- The stored test agrees with descriptor admissibility for any modulus. -/
theorem Desc.admissibleData_ofTask {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP) (M d : ℕ) :
    D.admissibleData p (.ofTask τ) M d = true ↔ D.Admissible p τ M d := by
  simp only [admissibleData, Bool.and_eq_true, decide_eq_true_eq, DescKind.fitsData_ofTask,
    admissible_iff]
  dsimp only [RowTaskData.ofTask, RowFrameData.ofFrame]
  refine and_congr_right fun _ => and_congr_right fun hdiff => ?_
  have hsteps : D.steps p.walk τ.frame.a M d ≤ 4 * p.walk * d := slackSteps_le hdiff
  rw [cappedSteps, min_eq_left hsteps]

/-- The data of a descriptor visit that do not depend on the cursor. -/
structure DescVisitData where
  /-- The terminal exponent at which to check the visited endpoint. -/
  terminalExponent : ℕ
  /-- The budget of the table to visit. -/
  tableBudget : ℕ
  /-- The letters used for the terminal check. -/
  word : List (Letter 3)
  /-- The environment for the table to visit. -/
  environment : EnvData 3

/-- The table budget, word and moved environment of an admissible descriptor. -/
@[expose] noncomputable def Desc.visitContext (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (M d P : ℕ) (σ : EnvData 3) : Option DescVisitData :=
  let word := wordOfNat 3 (D.cappedSteps p.walk τ.frame.a M d) D.word
  let b := DescKind.maskExponent τ.frame.a τ.frame.t D.kind
  if D.admissibleData p τ M d then
    some ⟨b, D.budget τ.frame.a M d, word, τ.frame.move P b word σ⟩
  else none

/-- The visit context of a descriptor whose source passes the test at the cursor `x`. -/
@[expose] noncomputable def Desc.visitPrelude (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (M d P : ℕ) (σ : EnvData 3) (x : ℕ) : Option DescVisitData :=
  (D.visitContext p τ M d P σ).filter fun visit => τ.frame.sourceFits P m visit.word σ x

theorem Desc.visitContext_eq_some_of_visitPrelude {D : Desc m} {p : EstimatorParams}
    {τ : RowTaskData m} {M d P x : ℕ} {σ : EnvData 3} {v : DescVisitData}
    (h : D.visitPrelude p τ M d P σ x = some v) : D.visitContext p τ M d P σ = some v :=
  (Option.filter_eq_some_iff.mp h).1

open Classical in
/-- The stored context agrees with the walk of the descriptor. -/
theorem Desc.visitContext_ofTask {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP) (M d : ℕ)
    (σ : Environment P 3) :
    D.visitContext p (.ofTask τ) M d P (ofEnv σ) =
      if D.Admissible p τ M d then
        some ⟨D.kind.mask τ.frame, D.budget τ.frame.a M d,
          wordOfNat 3 (D.steps p.walk τ.frame.a M d) D.word, ofEnv (D.move τ p.walk M d σ)⟩
      else none := by
  by_cases hadm : D.Admissible p τ M d
  · have ht := (D.admissibleData_ofTask p τ M d).2 hadm
    rw [visitContext, ht, ite_eq_left hadm]
    have hsteps : D.cappedSteps p.walk τ.frame.a M d = D.steps p.walk τ.frame.a M d :=
      min_eq_left hadm.steps_le
    change some (⟨D.kind.mask τ.frame, D.budget τ.frame.a M d,
      wordOfNat 3 (D.cappedSteps p.walk τ.frame.a M d) D.word,
      (RowFrameData.ofFrame τ.frame).move P (D.kind.mask τ.frame)
        (wordOfNat 3 (D.cappedSteps p.walk τ.frame.a M d) D.word)
        (ofEnv σ)⟩ : DescVisitData) = _
    rw [hsteps, RowFrameData.move_ofFrame]
    rfl
  · have ht : D.admissibleData p (.ofTask τ) M d = false :=
      Bool.eq_false_iff.mpr fun h => hadm ((D.admissibleData_ofTask p τ M d).1 h)
    simp [visitContext, ht, hadm]

open Classical in
/-- The prelude succeeds exactly when the descriptor and its source pass the tests of the
estimator. It then gives the descriptor's terminal exponent, budget, word and environment. -/
theorem Desc.visitPrelude_ofTask {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP) (M d : ℕ)
    (σ : Environment P 3) (x : ZMod P) :
    D.visitPrelude p (.ofTask τ) M d P (ofEnv σ) x.val =
      if D.Admissible p τ M d ∧
          τ.frame.SourceFits (copyBase P HP) (D.letters p.walk τ.frame.a M d) σ x then
        some ⟨D.kind.mask τ.frame, D.budget τ.frame.a M d,
          wordOfNat 3 (D.steps p.walk τ.frame.a M d) D.word, ofEnv (D.move τ p.walk M d σ)⟩
      else none := by
  rw [visitPrelude, visitContext_ofTask]
  by_cases hadm : D.Admissible p τ M d
  · simp only [hadm, true_and, ↓reduceIte, Option.filter_some, Desc.letters, numberedWord,
      RowTaskData.ofTask]
    rw [← RowFrameData.sourceFits_ofFrame (HP := HP) τ.frame]
    split_ifs <;> rfl
  · simp [hadm]

/-! ### The row calls of a descriptor -/

/-- Whether a stored task reads a preparation. -/
@[expose] def RowTaskData.hasPrep (τ : RowTaskData m) : Bool :=
  match τ.kind with
  | .score _ => false
  | _ => !τ.prep

/-- The first row task read by the line of a descriptor kind. An exact line reads a base edge
instead. -/
@[expose] def DescKind.firstRowTask (κ : DescKind (Fin (m + 1))) (τ : RowTaskData m)
    (rounds P k : ℕ) : Option (RowTaskData m) :=
  match κ with
  | .prep => if τ.hasPrep then some τ.preparation else none
  | .direct => some (τ.direct k)
  | .product => τ.resolveLeft rounds
  | .neg => some (τ.negative rounds)
  | .exact => none
  | .copy i j => some (τ.copy P k i j)

/-- The first call selects the task read by the preparation or the line of the estimator. -/
theorem DescKind.firstRowTask_ofTask {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} (κ : DescKind (Fin (HP.m + 1))) (τ : RowTask P HP) (k : ℕ) :
    κ.firstRowTask (.ofTask τ) HP.k P k =
      (match κ with
      | .prep => if τ.masked then some τ.preparation else none
      | .direct => some (τ.direct k)
      | .product => τ.leftKind.map τ.left
      | .neg => some τ.negative
      | .exact => none
      | .copy i j => some (τ.copy k i j)).map RowTaskData.ofTask := by
  cases κ with
  | prep =>
    have h : (RowTaskData.ofTask τ).hasPrep = τ.masked := by
      rcases τ with ⟨_, _, kind, _⟩
      cases kind <;> rfl
    simp only [firstRowTask, h]
    split_ifs <;> rfl
  | direct => rfl
  | product => exact (RowTaskData.ofTask_resolveLeft τ).symm
  | neg => rfl
  | exact => rfl
  | copy i j => exact congrArg some (RowTaskData.ofTask_copy τ k i j).symm

/-- A row call: a port of a row task at a budget and an environment. -/
structure RowCallData (m : ℕ) where
  /-- The task. -/
  task : RowTaskData m
  /-- The budget of the table. -/
  clock : ℕ
  /-- The environment. -/
  environment : EnvData 3
  /-- The outgoing port. -/
  port : ℕ

/-- The first row call of a descriptor, reconstructed from its caller without a cursor. The tests
of the source and the terminal at the cursor are separate. -/
@[expose] noncomputable def Desc.firstRowCall (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) : Option (RowCallData m) := do
  let visit ← D.visitContext p τ M d P σ
  (D.kind.firstRowTask τ rounds P (D.exponent τ.frame.a d)).map fun child =>
    ⟨child, visit.tableBudget, visit.environment, D.left % N⟩

/-- On an admissible descriptor the first call reads the task of its line, at the moved
environment and the descriptor's budget. -/
theorem Desc.firstRowCall_of_admissible {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P N M d : ℕ} [Fact P.Prime] (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP)
    (σ : Environment P 3) (h : D.Admissible p τ M d) :
    D.firstRowCall p (.ofTask τ) HP.k N M d P (ofEnv σ) =
      (D.kind.firstRowTask (.ofTask τ) HP.k P (D.exponent τ.frame.a d)).map fun child =>
        ⟨child, D.budget τ.frame.a M d, ofEnv (D.move τ p.walk M d σ), D.left % N⟩ := by
  rw [firstRowCall, visitContext_ofTask, ite_eq_left h]
  rfl

/-- The first call of a product or of a negative residual reads a row of correction kind: the left
factor of the product, or the negative correction. -/
theorem Desc.firstRowCall_isCorrection (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {r : RowCallData m}
    (hk : D.kind = .product ∨ D.kind = .neg) (h : D.firstRowCall p τ rounds N M d P σ = some r) :
    r.task.kind.isCorrection = true := by
  obtain ⟨visit, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨child, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  rcases hk with hk | hk <;> simp only [hk, DescKind.firstRowTask] at hc
  · obtain ⟨κ, hκ, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact RowKind.isCorrection_of_leftFactor hκ
  · cases hc
    rfl

/-- The first call pays the slack of the descriptor. -/
theorem Desc.firstRowCall_budget_add_slack_le (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) {r : RowCallData m}
    (h : D.firstRowCall p τ rounds N M d P σ = some r) :
    r.clock + d ≤ M := by
  simp only [firstRowCall, visitContext] at h
  split at h
  · rename_i hvalid
    simp only [bind, Option.bind_some] at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [admissibleData, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    exact D.budget_add_slack_le hvalid.2.1
  · simp at h

/-- The kinds that read a single port of a lower row at the current cursor. -/
@[expose] def DescKind.readsSinglePort {S : Type} : DescKind S → Bool
  | .prep | .direct | .neg => true
  | _ => false

@[simp] theorem DescKind.readsSinglePort_iff {S : Type} (kind : DescKind S) :
    kind.readsSinglePort ↔ kind = .prep ∨ kind = .direct ∨ kind = .neg := by
  cases kind <;> simp [DescKind.readsSinglePort]

/-- The call of a descriptor that reads a single port at the same cursor. -/
@[expose] noncomputable def Desc.singlePortCall (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) : Option (RowCallData m) :=
  if D.kind.readsSinglePort && D.right % N == 0 then D.firstRowCall p τ rounds N M d P σ else none

/-- The right call of a product, at the budget and environment of its left call. -/
@[expose] noncomputable def Desc.secondRowCall (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) : Option (RowCallData m) :=
  if D.kind = .product then
    (D.firstRowCall p τ rounds N M d P σ).map fun first =>
      ⟨τ.right (D.exponent τ.frame.a d), first.clock, first.environment, D.right % N⟩
  else none

theorem Desc.secondRowCall_of_product (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (h : D.kind = .product) :
    D.secondRowCall p τ rounds N M d P σ =
      (D.firstRowCall p τ rounds N M d P σ).map fun first =>
        ⟨τ.right (D.exponent τ.frame.a d), first.clock, first.environment, D.right % N⟩ :=
  ite_eq_left h

/-- The right call of a product pays the slack of the descriptor. -/
theorem Desc.secondRowCall_budget_add_slack_le (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) {r : RowCallData m}
    (h : D.secondRowCall p τ rounds N M d P σ = some r) :
    r.clock + d ≤ M := by
  by_cases hk : D.kind = .product
  · rw [D.secondRowCall_of_product p τ rounds N M d P σ hk] at h
    obtain ⟨first, hfirst, rfl⟩ := Option.map_eq_some_iff.mp h
    exact D.firstRowCall_budget_add_slack_le p τ rounds N M d P σ (r := first) hfirst
  · simp [secondRowCall, hk] at h

/-- The environment of a first call is the data of a field environment. -/
theorem Desc.firstRowCall_environment (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d : ℕ) {P : ℕ} [Fact P.Prime] (σ : Environment P 3)
    {r : RowCallData m} (h : D.firstRowCall p τ rounds N M d P (ofEnv σ) = some r) :
    ∃ σ' : Environment P 3, r.environment = ofEnv σ' := by
  obtain ⟨visit, hv, hr⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hr
  unfold visitContext at hv
  split at hv
  · cases hv
    rw [RowFrameData.move_ofEnv]
    exact ⟨_, rfl⟩
  · cases hv

/-- The right call of a product has the environment of its left call. -/
theorem Desc.secondRowCall_environment (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d : ℕ) {P : ℕ} [Fact P.Prime] (σ : Environment P 3)
    {r : RowCallData m} (h : D.secondRowCall p τ rounds N M d P (ofEnv σ) = some r) :
    ∃ σ' : Environment P 3, r.environment = ofEnv σ' := by
  unfold secondRowCall at h
  split at h
  · obtain ⟨first, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact D.firstRowCall_environment p τ rounds N M d σ (r := first) hr
  · cases h

/-- Test the midpoint of a product at the left call's frame and environment. -/
@[expose] def RowCallData.acceptsMidpoint (r : RowCallData m) (P z : ℕ) : Bool :=
  r.task.frame.terminalFits P m r.task.stage [] r.environment z

/-- The midpoint test is the terminal mask of the task at its stage. -/
theorem RowCallData.acceptsMidpoint_ofTask {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] (τ : RowTask P HP) (σ : Environment P 3) (z : ZMod P)
    (clock port : ℕ) :
    (⟨.ofTask τ, clock, ofEnv σ, port⟩ : RowCallData HP.m).acceptsMidpoint P z.val = true ↔
      τ.frame.Y (copyBase P HP) τ.stage σ z := by
  change (RowFrameData.ofFrame τ.frame).terminalFits P HP.m τ.stage [] (ofEnv σ) z.val = true ↔ _
  rw [RowFrameData.terminalFits_ofFrame (HP := HP)]
  simp [RowFrame.TerminalFits, ChannelFits]

/-- The midpoint test of a left call is the filter of the product line. -/
theorem RowCallData.acceptsMidpoint_of_left {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] (τ : RowTask P HP) (κ : RowKind (Fin (HP.m + 1)))
    (σ : Environment P 3) (z : ZMod P) (clock port : ℕ) :
    (⟨.ofTask (τ.left κ), clock, ofEnv σ, port⟩ : RowCallData HP.m).acceptsMidpoint P z.val =
        true ↔ τ.leftFrame.Y (copyBase P HP) τ.stage σ z :=
  RowCallData.acceptsMidpoint_ofTask _ σ z clock port

/-! ### Vector calls -/

/-- The fields of a vector task, with natural representatives for the suffix. -/
structure VecTaskData where
  /-- The role of the vertex. -/
  role : Fin 3
  /-- The exponent of the mask of the vertex. -/
  u : ℕ
  /-- The suffix of the vertex. -/
  ss : List ℕ
  /-- The hierarchy stage. -/
  stage : ℕ
  /-- The detector index or reward tag. -/
  kind : VecKind

/-- Store a vector task using the natural representatives of its suffix symbols. -/
@[expose] def VecTaskData.ofTask {P : ℕ} (v : VecTask P) : VecTaskData :=
  ⟨v.role, v.u, v.ss.map ZMod.val, v.stage, v.kind⟩

/-- A vector call: a vector task at a budget and an environment. -/
structure VecCallData where
  /-- The vector task. -/
  task : VecTaskData
  /-- The budget of the vector. -/
  clock : ℕ
  /-- The environment. -/
  environment : EnvData 3

/-- The source detector of a row call, at the row's stage, budget and environment. -/
@[expose] def RowCallData.sourceDetectorCall (r : RowCallData m) (i : ℕ) : VecCallData where
  task := ⟨r.task.frame.source, r.task.stage, r.task.frame.ss, r.task.stage, .detector i⟩
  clock := r.clock
  environment := r.environment

theorem RowCallData.sourceDetectorCall_ofTask
    {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ}
    (τ : RowTask P HP) (clock port i : ℕ) (σ : Environment P 3) :
    (⟨.ofTask τ, clock, ofEnv σ, port⟩ : RowCallData HP.m).sourceDetectorCall i =
      ⟨.ofTask (sourceDetector τ.frame τ.stage i), clock, ofEnv σ⟩ := by
  simp only [sourceDetectorCall, VecTaskData.ofTask, sourceDetector, RowTaskData.ofTask,
    RowFrameData.ofFrame]

namespace VecCallData

/-- The score read by a detector line at a predecessor cursor, with the vertex of the vector at
the terminal of the score frame. -/
@[expose] def scoreCall (r : VecCallData) (i port : ℕ) : RowCallData m :=
  let v := r.task
  ⟨⟨⟨v.role + 1, v.role, v.stage, v.stage, v.stage, [], v.ss⟩,
    v.stage, .score i, false⟩, r.clock, r.environment, port⟩

/-- The correction read by a reward line, from the parent cursor to a midpoint of the preceding
stage. -/
@[expose] def correctionCall (r : VecCallData) (P rounds : ℕ) (i : Fin (m + 1))
    (port : ℕ) : RowCallData m :=
  let v := r.task
  let stage := v.stage - 1
  ⟨⟨⟨v.role, v.role + 1, v.u, stage, stage, i.val % P :: v.ss, []⟩,
    stage, .corr (rounds - 1), false⟩, r.clock, r.environment, port⟩

/-- The preceding reward at the parent cursor, with the copy symbol on its suffix. -/
@[expose] def parentRewardCall (r : VecCallData) (P : ℕ) (i : Fin (m + 1)) : VecCallData :=
  let v := r.task
  ⟨⟨v.role, v.u, i.val % P :: v.ss, v.stage - 1, .reward⟩, r.clock, r.environment⟩

/-- The preceding reward at the midpoint, with the midpoint's role and an empty suffix. -/
@[expose] def midpointRewardCall (r : VecCallData) : VecCallData :=
  let v := r.task
  let stage := v.stage - 1
  ⟨⟨v.role + 1, stage, [], stage, .reward⟩, r.clock, r.environment⟩

variable {HP : Cslib.LogSpaceDerandomization.FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ}

theorem scoreCall_ofTask (v : VecTask P) (M i port : ℕ) (σ : Environment P 3) :
    (⟨.ofTask v, M, ofEnv σ⟩ : VecCallData).scoreCall i port =
      (⟨.ofTask (v.score (HP := HP) i), M, ofEnv σ, port⟩ : RowCallData HP.m) := by
  simp only [scoreCall, VecTaskData.ofTask, RowTaskData.ofTask, RowFrameData.ofFrame,
    VecTask.score, VecTask.scoreFrame, List.map_nil]

theorem correctionCall_ofTask [Fact P.Prime] (v : VecTask P) (M port : ℕ) (i : Fin (HP.m + 1))
    (σ : Environment P 3) :
    (⟨.ofTask v, M, ofEnv σ⟩ : VecCallData).correctionCall P HP.k i port =
      ⟨.ofTask (v.corr i), M, ofEnv σ, port⟩ := by
  simp [correctionCall, VecTaskData.ofTask, RowTaskData.ofTask, RowFrameData.ofFrame,
    VecTask.corr, VecTask.corrFrame, ZMod.val_natCast]

theorem parentRewardCall_ofTask [Fact P.Prime] (v : VecTask P) (M : ℕ) (i : Fin (HP.m + 1))
    (σ : Environment P 3) :
    (⟨.ofTask v, M, ofEnv σ⟩ : VecCallData).parentRewardCall P i =
      ⟨.ofTask (v.same i), M, ofEnv σ⟩ := by
  simp [parentRewardCall, VecTaskData.ofTask, VecTask.same, ZMod.val_natCast]

theorem midpointRewardCall_ofTask (v : VecTask P) (M : ℕ) (σ : Environment P 3) :
    (⟨.ofTask v, M, ofEnv σ⟩ : VecCallData).midpointRewardCall =
      ⟨.ofTask v.next, M, ofEnv σ⟩ := by
  simp only [midpointRewardCall, VecTaskData.ofTask, VecTask.next, List.map_nil]

end VecCallData

/-- The frame of a stored vector task, with the empty terminal suffix and exponent zero. -/
@[expose] def VecTaskData.frame (v : VecTaskData) : RowFrameData :=
  ⟨v.role, v.role + 1, v.u, 0, 0, v.ss, []⟩

theorem VecTaskData.frame_ofTask {P : ℕ} (v : VecTask P) :
    (ofTask v).frame = RowFrameData.ofFrame v.frame := by
  simp only [frame, ofTask, RowFrameData.ofFrame, VecTask.frame, List.map_nil]

/-- Test a walk of a vector at the cursor `x` and the fixed terminal zero. -/
@[expose] def VecCallData.walkFits (a : VecCallData) (P m : ℕ) (w : List (Letter 3)) (x : ℕ) :
    Bool :=
  let F := a.task.frame
  let σ := a.environment
  F.sourceFits P m w σ x && F.terminalFits P m 0 w σ 0

/-- The vector task at an earlier budget and the environment moved by the word. -/
@[expose] def VecCallData.walkTarget (a : VecCallData) (P clock : ℕ) (w : List (Letter 3)) :
    VecCallData :=
  ⟨a.task, clock, a.task.frame.move P 0 w a.environment⟩

/-- The call of a walk of a vector, if the walk fits at the cursor `x`. -/
@[expose] def VecCallData.walkCall (a : VecCallData) (P m clock : ℕ) (w : List (Letter 3))
    (x : ℕ) : Option VecCallData :=
  if a.walkFits P m w x then some (a.walkTarget P clock w) else none

open Classical in
/-- The call of a walk agrees with the tests and the environment move of the word. -/
theorem VecCallData.walkCall_ofTask {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8} (v : VecTask P)
    (M clock : ℕ) (w : List (Letter 3)) (σ : Environment P 3) (x : ZMod P) :
    (⟨.ofTask v, M, ofEnv σ⟩ : VecCallData).walkCall P HP.m clock w x.val =
      if v.frame.SourceFits (copyBase P HP) (w.map Letter.wrapped) σ x ∧
          v.frame.TerminalFits (copyBase P HP) 0 (w.map Letter.wrapped) σ 0 then
        some ⟨.ofTask v, clock, ofEnv (v.frame.move 0 (w.map Letter.wrapped) σ)⟩
      else none := by
  unfold walkCall walkFits walkTarget
  simp only [VecTaskData.frame_ofTask, RowFrameData.move_ofFrame, Bool.and_eq_true]
  have h0 := RowFrameData.terminalFits_ofFrame (HP := HP) v.frame 0 w σ (0 : ZMod P)
  rw [ZMod.val_zero] at h0
  simp only [RowFrameData.sourceFits_ofFrame (HP := HP), h0]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
