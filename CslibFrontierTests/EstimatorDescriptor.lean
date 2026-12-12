/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ColumnGateDigits
import CslibFrontier.Computability.StreamArithmetic.ScoreBucketProc
import CslibFrontier.Computability.StreamArithmetic.ScoreWordTour
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ColumnMultiplierDigits
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CandidateScan
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CopyParentRead
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CopyPortDigit
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DetectorPrefixStack
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorDigits
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorIncrementProc
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorTerminalProc
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorTermProc
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ExactPortDigit
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.GuardedSourceMotion
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.MidpointRewardDigits
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ParentRewardDigits
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ProductPortDigit
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RecursiveVisit
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetainedScoreProc
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowEstimateDigits
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ScoredTallyStack
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SinglePortDigit
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorLineDigits
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowInputSchedule
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorPrefixSchedule
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorWalkSpace

/-! # Boundaries of a numbered descriptor at the first matrix -/

open Cslib.StreamArithmetic

open Matrix Matrix.HierarchyParams Matrix.HierarchyParams.H4RankEnvironment
open Cslib.LogSpaceEstimation

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def binTask (HP : FourthRootHierarchyParams 16 1 16 32 8) : RowTask 3 HP :=
  ⟨⟨0, 1, by decide, 0, 0, 0, le_rfl, [], []⟩, 0, .bin, false⟩

private def params : EstimatorParams := ⟨1, 1, 0, 0, 0, 0⟩

private def descriptor (m diff word : ℕ) : Desc m :=
  ⟨true, .exact, 2, diff, 0, 0, word⟩

variable (HP : FourthRootHierarchyParams 16 1 16 32 8)

-- This group has one difference, with four walk steps.
example :
    (descriptor HP.m 0 (614656 ^ 4 - 1)).Admissible params (binTask HP) 3 2 ∧
    ¬ (descriptor HP.m 1 0).Admissible params (binTask HP) 3 2 ∧
    ¬ (descriptor HP.m 0 (614656 ^ 4)).Admissible params (binTask HP) 3 2 := by
  norm_num [Desc.admissible_iff, descriptor, params, binTask, Desc.exponent, DescKind.Fits,
    DescKind.line, lineSet, binRange, lineExponent, Desc.steps, slackCount, slackSteps, slackBudget,
    lastBudget, scaleCutoff, lineOffset]

private def storedBin : RowTaskData 3 := ⟨⟨0, 1, 0, 0, 0, [], []⟩, 0, .bin, false⟩

private def env : EnvData 3 := fun _ => (fun _ => 0, fun _ => 0)

-- The word bound is exclusive and malformed offsets, differences, and kinds are rejected.
example :
    (descriptor 3 0 (614656 ^ 4 - 1)).admissibleData params storedBin 3 2 = true ∧
    (descriptor 3 0 (614656 ^ 4)).admissibleData params storedBin 3 2 = false ∧
    (descriptor 3 100 0).admissibleData params storedBin 20 2 = false ∧
    ({ descriptor 3 0 0 with offset := 1 }).admissibleData params storedBin 3 2 = false ∧
    ({ descriptor 3 0 0 with kind := .direct }).admissibleData params storedBin 3 2 = false := by
  decide

-- An exact descriptor for exponent one is admitted precisely when the roof reaches one.
example :
    let τ := { storedBin with frame := { storedBin.frame with a := 1, t := 1 } }
    (descriptor 3 0 0).admissibleData params τ 3 2 = false ∧
      (descriptor 3 0 0).admissibleData { params with roof := 1 } τ 3 2 = true := by
  decide

-- The same stored task and empty word give a visit at either modulus.
example :
    ((descriptor 3 0 0).visitPrelude { params with walk := 0 } storedBin 3 2 3 env 0).isSome ∧
    ((descriptor 3 0 0).visitPrelude { params with walk := 0 } storedBin 3 2 5 env 0).isSome ∧
    ((descriptor 3 100 0).visitPrelude params storedBin 20 2 5 env 0).isNone := by
  decide

open Cslib.RowCompression Turing.MultiTapeTM in
-- The scan skips earlier holes. Only the selected move advances the cursor.
example :
    let oracle : (Option ℕ ⊕ (ℕ ⊕ ℕ)) → ℕ → Bool × ℕ
      | .inl q, s => (decide (q = some 2), s)
      | .inr (.inl k), s => (true, s + 2 * k)
      | .inr (.inr k), s => (true, s + k + 1)
    let scan := descriptorKeptMotionProc 0 0 1 1
    scan.raw.RunsTo ⟨1, 0, 0⟩ oracle (scan.start ⟨1, 0, 0⟩, none) 17 (true, 20) ∧
      scan.raw.RunsTo ⟨1, 0, 1⟩ oracle (scan.start ⟨1, 0, 1⟩, none) 17 (false, 17) := by
  intro oracle scan
  have hr (o : ℕ) := run_descriptorKeptMotionProc 0 0 1 1 ⟨1, 0, o⟩ oracle 17
    (fun c => decide (c = 2)) rfl (fun c _ => by simp [oracle])
  have hcount : descriptorCandidateCount 0 0 1 1 (groups 1) 0 = 24 := by decide
  constructor
  · simpa [scan, hr 0, hcount, nthCand, List.range_succ, oracle, descriptorCandidateRoute,
      CandidateRow.oldLen] using
      Proc.runsTo_raw scan ⟨1, 0, 0⟩ oracle 17
  · simpa [scan, hr 1, hcount, nthCand, List.range_succ] using
      Proc.runsTo_raw scan ⟨1, 0, 1⟩ oracle 17

-- The first index outside the preceding list is the first immediate descriptor.
example :
    let old := NormalizedMoments.compatibleCapacity 1 2 0
    descriptorCandidateRoute 1 2 1 (old - 1) = .inl (old - 1) ∧
      descriptorCandidateRoute 1 2 1 old = .inr 0 := by
  decide

open Cslib.RowCompression Turing.MultiTapeTM in
-- Selecting the first old candidate invokes the preceding list's motion with ordinal zero.
example :
    let oracle : (Option ℕ ⊕ (ℕ ⊕ ℕ)) → ℕ → Bool × ℕ
      | .inl q, s => (decide (q = some 0), s)
      | .inr (.inl k), s => (true, s + k + 1)
      | .inr (.inr k), s => (true, s + k + 2)
    let scan := descriptorKeptMotionProc 0 0 1 1
    let q : KeptVisitInput := ⟨2, 1, 0⟩
    scan.raw.RunsTo q oracle (scan.start q, none) 17 (true, 18) := by
  intro oracle scan q
  let bound := descriptorCandidateCount 0 0 1 1 (groups 2) 1
  have hpos : 0 < bound := by decide
  have hselected : nthCand bound (fun i => decide (i = 0) = true) 0 = some 0 := by
    cases hb : bound with
    | zero => omega
    | succ k =>
      rw [nthCand, List.range_eq_range', List.range'_succ]
      simp
  have hroute : descriptorCandidateRoute 1 (groups 2) 1 0 = .inl 0 := by decide
  have hr := run_descriptorKeptMotionProc 0 0 1 1 q oracle 17
    (fun c => decide (c = 0)) rfl (fun c _ => by simp [oracle])
  have hrun : (scan.script q).run oracle 17 = (true, 18) := by
    change (descriptorKeptMotionProc 0 0 1 1 |>.script q).run oracle 17 = _
    rw [hr]
    change (nthCand bound (fun i => decide (i = 0) = true) 0).elim
      (false, 17) (fun i => oracle (.inr (descriptorCandidateRoute 1 (groups 2) 1 i)) 17) = _
    rw [hselected]
    change oracle (.inr (descriptorCandidateRoute 1 (groups 2) 1 0)) 17 = _
    rw [hroute]
  exact hrun ▸ Proc.runsTo_raw scan q oracle 17

-- The table context exists even when the cursor fails the source mask.
example :
    let τ : RowTaskData 3 := { storedBin with frame := { storedBin.frame with u := 2 } }
    let p : EstimatorParams := { params with walk := 0 }
    let σ : EnvData 3 := fun _ => (fun _ => 2, fun _ => 0)
    ((descriptor 3 0 0).visitContext p τ 3 2 3 σ).isSome ∧
      ((descriptor 3 0 0).visitPrelude p τ 3 2 3 σ 0).isNone := by decide

-- A score has no preparation, and an exact line has no recursive row call.
example :
    let score : RowTaskData 3 := { storedBin with kind := .score 2 }
    ((DescKind.prep : DescKind (Fin 4)).firstRowTask score 3 5 0).isNone ∧
      ((DescKind.exact : DescKind (Fin 4)).firstRowTask storedBin 3 5 0).isNone ∧
      ((DescKind.product : DescKind (Fin 4)).firstRowTask score 3 5 0).isSome := by decide

-- The left factor receives the descriptor's child clock and its first port.
example :
    let τ : RowTaskData 3 := { storedBin with kind := .score 2 }
    let D : Desc 3 := { descriptor 3 0 0 with kind := .product, left := 1 }
    (D.firstRowCall { params with walk := 0 } τ 3 2 3 2 5 env).map
      (fun call => (call.clock, call.port)) = some (1, 1) := by decide

-- Both product lookups share a clock and take their own port.
example :
    let τ : RowTaskData 3 := { storedBin with kind := .score 2 }
    let D : Desc 3 := { descriptor 3 0 0 with kind := .product, right := 1 }
    (D.firstRowCall { params with walk := 0 } τ 3 2 3 2 5 env).map
      (fun call => (call.clock, call.port)) = some (1, 0) ∧
    (D.secondRowCall { params with walk := 0 } τ 3 2 3 2 5 env).map
      (fun call => (call.clock, call.port)) = some (1, 1) := by decide

-- An inverse token addresses the same lower row as the forward midpoint move.
-- It does not replace the first port, and a non-product descriptor cannot enter this row.
example :
    let τ : RowTaskData 3 := { storedBin with kind := .score 2 }
    let p : EstimatorParams := { params with walk := 0 }
    let D : Desc 3 := { descriptor 3 0 0 with kind := .product, left := 1 }
    let context (D : Desc 3) : ForwardTerminal.Context 3 :=
      ⟨5, p.roof, some ⟨τ, env, ⟨3, 0, D.toNat 2 2⟩⟩⟩
    let pair (q : ProductVisit.Request 3) : ForwardTerminal.Request 3 := .descriptor (.product q)
    let fields (c : ForwardTerminal.Context 3) :=
      c.query.map fun q => (q.budget, q.producingGroup, q.ordinal)
    let query (q : ProductVisit.Request 3) := fields ((context D).step p 3 2 (pair q))
    query .left = some (1, 0, 1) ∧ query (.undo 2) = query .left ∧
      query .right = some (1, 0, 0) ∧
      (((context { D with kind := .direct }).step p 3 2 (pair .left)).row).isNone ∧
      fields ((context D).step p 3 2 (.row (.visit (.product .left)) :
        ForwardTerminal.Request 3)) = fields (context D) := by
  decide

-- The left lookup checks role 2 at the stage exponent before entering the right factor.
example :
    let τ : RowTaskData 3 := { storedBin with stage := 2 }
    let left : RowCallData 3 := ⟨τ.left (.pilotCorr 1), 1, env, 0⟩
    let blocked : EnvData 3 := fun j => (fun _ => if j = 2 then 2 else 0, fun _ => 0)
    left.acceptsMidpoint 3 0 = true ∧
      ({ left with environment := blocked } : RowCallData 3).acceptsMidpoint 3 0 = false := by
  decide

-- A product runs the right port at the midpoint. A preparation only uses the left port.
example :
    let p : EstimatorParams := { params with walk := 0 }
    let τ : RowTaskData 3 := { storedBin with kind := .score 2 }
    let D : Desc 3 := { descriptor 3 0 0 with kind := .product, right := 1 }
    let prep : Desc 3 := { D with kind := .prep }
    let lookup (r : RowCallData 3) (z : ℕ) := if r.port = z then some (z + 1) else none
    D.recursiveVisit p τ 3 2 3 2 11 env lookup 0 = some 2 ∧
      ({ D with right := 0 }).recursiveVisit p τ 3 2 3 2 11 env lookup 0 = none ∧
      ({ prep with right := 0 }).recursiveVisit p storedBin 3 2 3 2 11 env lookup 0 = some 1 ∧
      prep.recursiveVisit p storedBin 3 2 3 2 11 env lookup 0 = none := by
  decide

-- A copy strips the source symbol, then checks the target against the partial block.
example :
    let p : EstimatorParams := { params with walk := 0, pad := 1 }
    let τ : RowTaskData 3 := { storedBin with stage := 1 }
    let D : Desc 3 := { descriptor 3 0 0 with kind := .copy 1 3 }
    D.recursiveVisit p τ 3 2 3 2 11 env (fun _ z => some z) 5 = some 7 ∧
      D.recursiveVisit p τ 3 2 3 2 11 env (fun _ z => some (z + 1)) 5 = none ∧
      D.recursiveVisit p τ 3 2 3 2 11 env (fun _ z => some z) 4 = none := by
  decide

private def copyActionOracle (offset : ℕ) : DescriptorVisitOracle 3 1 (ℕ × ℕ) Bool where
  cursor := Prod.fst
  move y s := (y, s.2)
  left _ s := some (0, (s.1 + offset, s.2))
  read _ resolve s := (resolve.resolve (s.1 + offset)).elim (false, s)
    (fun y => (true, (s.1, s.2 + y)))
  undo _ _ s := (s.1 - offset, s.2)

private theorem copyActionOracle_agrees (offset : ℕ) : (copyActionOracle offset).Agrees
    (fun _ z => some (z + offset)) Prod.snd false (fun y memory => (true, memory + y)) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro r s token z h
    rw [(Prod.mk.inj (Option.some.inj h)).2.symm]
  · intro r resolve s
    simp only [copyActionOracle, Option.bind_some]
    cases resolve.resolve (s.1 + offset) <;> rfl
  · intro r resolve s
    simp only [copyActionOracle]
    cases resolve.resolve (s.1 + offset) <;> rfl
  · intro r s token z h t ht
    have hz := (Prod.mk.inj (Option.some.inj h)).2
    subst z
    change t.1 = s.1 + offset at ht
    change (t.1 - offset, t.2) = (s.1, t.2)
    rw [ht, Nat.add_sub_cancel]

private def copyActionDescriptor : Desc 3 := { descriptor 3 0 0 with kind := .copy 1 3 }
private def copyActionParams : EstimatorParams := { params with walk := 0, pad := 1 }
private def copyActionTask : RowTaskData 3 := { storedBin with stage := 1 }

private theorem copyActionVisit (offset : ℕ) (endpoint : Option ℕ)
    (he : copyActionDescriptor.recursiveVisit copyActionParams copyActionTask 3 2 3 2 11 env
      (fun _ z => some (z + offset)) 5 = endpoint) :
    let result := copyActionDescriptor.restoringVisit false copyActionParams copyActionTask
      3 2 3 2 11 env (copyActionOracle offset) (5, 10)
    (result.1, result.2.2) = endpoint.elim (false, 10) (fun y => (true, 10 + y)) ∧
      result.2.1 = 5 := by
  have h := copyActionDescriptor.restoringVisit_spec false copyActionParams copyActionTask
    3 2 3 2 11 env (copyActionOracle offset) (fun _ z => some (z + offset)) Prod.snd
    (fun y memory => (true, memory + y)) (copyActionOracle_agrees offset) (5, 10)
    (show (5 : ℕ) < 11 by decide) (by decide)
  rw [show (copyActionOracle offset).cursor (5, 10) = 5 from rfl, he] at h
  exact h

-- The action uses the completed child vertex. In the partial block it leaves memory unchanged.
example :
    let visit (offset : ℕ) := copyActionDescriptor.restoringVisit false copyActionParams
      copyActionTask 3 2 3 2 11 env (copyActionOracle offset) (5, 10)
    (((visit 0).1, (visit 0).2.2) = (true, 17) ∧ (visit 0).2.1 = 5) ∧
      (((visit 1).1, (visit 1).2.2) = (false, 10) ∧ (visit 1).2.1 = 5) :=
  ⟨copyActionVisit 0 (some 7) (by decide), copyActionVisit 1 none (by decide)⟩

-- A successful restoring controller returns the action result and restores the copy source.
example :
    let k := DescriptorTerminal.visitProc 1 false (fun _ => true) .copy
    let read := DescriptorTerminal.visitOracle false copyActionDescriptor copyActionParams
      copyActionTask 3 2 3 2 11 env (copyActionOracle 0)
    k.raw.RunsTo () read (k.start (), none) (5, 10) (.inr (.inr true), (5, 17)) := by
  intro k read
  have hr := DescriptorTerminal.restoring_runsTo false copyActionDescriptor copyActionParams
    copyActionTask 3 2 3 2 11 env (copyActionOracle 0) (5, 10) (κ := .copy) rfl
  have h := copyActionVisit 0 (some 7) (by decide)
  obtain ⟨hb, hm⟩ := Prod.mk.inj h.1
  have he : copyActionDescriptor.restoringVisit false copyActionParams copyActionTask
      3 2 3 2 11 env (copyActionOracle 0) (5, 10) = (true, (5, 17)) :=
    Prod.ext hb (Prod.ext h.2 hm)
  simpa only [he] using hr

-- A failed midpoint skips the right action, and either path reverses the left move.
example :
    let left (s : ℕ × Bool) : Option (Fin 1 × (ℕ × Bool)) := some (0, (s.1 + 1, s.2))
    let right (s : ℕ × Bool) := (true, (s.1, !s.2))
    let undo (_ : Fin 1) (s : ℕ × Bool) := (s.1 - 1, s.2)
    let script := (ProductVisit.proc 1 false).script ()
    script.run (ProductVisit.oracle (fun _ => true) left (fun _ => false) right undo) (4, false) =
        (false, (4, false)) ∧
      script.run (ProductVisit.oracle (fun _ => true) left (fun _ => true) right undo) (4, false) =
        (true, (4, true)) := by
  dsimp only
  rw [ProductVisit.run_proc, ProductVisit.run_proc]
  exact ⟨rfl, rfl⟩

-- A successful terminal visit keeps its destination. Either rejection uses the returned token.
example :
    let left (x : ℕ) : Option (Fin 3 × ℕ) := some (2, x + 2)
    let right (accept : Bool) (x : ℕ) := (accept, if accept then x + 3 else x)
    let undo (token : Fin 3) (x : ℕ) := x - token.val
    let go (mid accept : Bool) := ((ProductVisit.proc 3 false (!·)).script ()).run
      (ProductVisit.oracle (fun _ => true) left (fun _ => mid) (right accept) undo) 4
    go true true = (true, 9) ∧ go true false = (false, 4) ∧ go false true = (false, 4) := by
  dsimp only
  simp only [ProductVisit.run_proc_if]
  exact ⟨rfl, rfl, rfl⟩

-- A saved digit request cannot read the first descriptor beyond the end of a group.
example {z : (descriptorIncrementProc 3 1 2).Z}
    (h : (descriptorIncrementProc 3 1 2).Saves ⟨1, 0⟩ z
      (IndexedDigitOffset.ofRequest 0 (some (descCount 3 1 2 1, 0)))) :
    False := by
  obtain ⟨_, hs⟩ := descriptorIncrementProc_saves 3 1 2
  rcases (hs h).2 with hnone | ⟨_, hi, _, heq, -, -⟩
  · cases hnone
  · rw [IndexedDigitOffset.decodeRequest_ofRequest] at heq
    cases heq
    exact (lt_irrefl _) hi

-- A previous-group request recomputes both the absolute place and the preceding group.
example :
    RowInputContext.step ⟨7, 2, 100, .input, 0⟩
      ⟨.previousEntry, IndexedDigitOffset.ofRequest 100 (some (0, 104))⟩ =
      ⟨7, 1, 104, .previousEntry, 0⟩ := by
  simp [RowInputContext.step, IndexedDigitOffset.decodeRequest_ofRequest]

-- At modulus three the sides at exponents zero and one are three and two. The first
-- nonzero coefficient digit is at place nine. Preparation with dyadic exponent two
-- also starts at place nine, regardless of the sides.
example :
    (descriptorScaleDigit 2 0 ⟨3, 0, 1, 1, 0, false, 8⟩).val = 0 ∧
      (descriptorScaleDigit 2 0 ⟨3, 0, 1, 1, 0, false, 9⟩).val = 1 ∧
      (descriptorScaleDigit 2 0 ⟨3, 0, 1, 1, 0, true, 8⟩).val = 0 ∧
      (descriptorScaleDigit 2 0 ⟨3, 0, 1, 1, 0, true, 9⟩).val = 1 := by
  decide

-- A descriptor that misses the position or signal needs no digit answers, even from
-- an oracle that would change the caller's state.
example :
    (descriptorTermProc.script ⟨false, true, 0⟩).run
      (fun _ (s : Bool) => (Cslib.StreamArithmetic.toDig 1, !s)) false =
        (Cslib.StreamArithmetic.zeroDig, false) := by
  rw [run_descriptorTermProc _ (fun _ => Cslib.StreamArithmetic.zeroDig)
    (fun _ => Cslib.StreamArithmetic.zeroDig) _ _ (by simp) (by simp) (by simp)]
  rfl

-- A direct descriptor inherits the first port and its earlier clock. A nonzero second
-- port cannot be used for this request, and the product takes the two-port path.
example :
    let τ : RowTaskData 3 := { storedBin with kind := .score 2 }
    let p : EstimatorParams := { params with walk := 0 }
    let D : Desc 3 := { descriptor 3 0 0 with kind := .direct, left := 1 }
    ((D.singlePortCall p τ 3 2 3 2 5 env).map (fun r => (r.clock, r.port)) = some (1, 1)) ∧
      ({ D with right := 1 }.singlePortCall p τ 3 2 3 2 5 env).isNone ∧
      ({ D with kind := .product }.singlePortCall p τ 3 2 3 2 5 env).isNone := by
  decide

open ForwardTerminal ForwardTerminal.ContributionStack in
-- A direct value operand requests port one of the earlier row at place 40. The child
-- inherits the scratch bound even though the place exceeds the last group's local limit.
-- A malformed right port and a coefficient request cannot enter the numeric evaluator.
example :
    let τ : RowTaskData 3 := { storedBin with kind := .score 2 }
    let p : EstimatorParams := { params with walk := 0 }
    let root : Context 3 := ⟨5, p.roof, some ⟨τ, env, ⟨3, 0, 0⟩⟩⟩
    let D : Desc 3 := { descriptor 3 0 0 with kind := .direct, left := 1 }
    let input (D : Desc 3) (isValue : Bool) : Parameters 3 3 :=
      ⟨⟨root, .row .enter, none, .test, [], 3⟩, operandRoute 42 isValue 40,
        some ⟨0, D.toNat 2 2, 42⟩, none⟩
    let read (D : Desc 3) (isValue : Bool) := (input D isValue).singlePortOperand p 3 0 2 32
    let picked : SinglePortOperand := ⟨D.toNat 2 2, 1, 40⟩
    let expr : NumExpr RowOutputInput := .leaf .first
    let k := RowOutputStack.singlePortOutputProc expr 3
    let digits (r : RowOutputStack.Request expr 3) (s : ℕ) :=
      match r with
      | .inr (.inl ⟨none, q⟩) => if q.ordinal = 1 ∧ q.place = 40 then (toDig 1, s)
        else (zeroDig, s + 1)
      | _ => (zeroDig, s + 1)
    let target := (picked.scope 3).foldr (fun q c => c.step p 3 2 q) root
    read D true = some picked ∧ read { D with right := 1 } true = none ∧
      read D false = none ∧
      (target.query = some ⟨1, 0, 1⟩ ∧ ∀ tier : Fin 2048,
        8 + (40 + 20 * target.rankAt tier) ≤ 42 + 20 * (input D true).rank) ∧
      k.raw.RunsTo (read D true) digits (k.start (read D true), none) 5 (toDig 1, 5) ∧
      k.raw.RunsTo (read D false) digits (k.start (read D false), none) 5 (zeroDig, 5) := by
  intro τ p root D input read picked expr k digits target
  have good : read D true = some picked := by decide
  have bad : read D false = none := by decide
  refine ⟨good, by decide, bad, ?_, ?_, ?_⟩
  · have resolved : (input D true).singlePortOperand p 3 0 2 32 = some picked := good
    have valid : (input D true).forward.base.ValidGroup := by
      intro r hr
      have eq : r = ⟨τ, env, ⟨3, 0, 0⟩⟩ := Option.some.inj hr.symm
      subst r
      decide
    obtain ⟨r, child, origin, row, owner, call, ordinal, _, scope, _, precision⟩ :=
      Parameters.singlePortOperand_spec p 3 0 2 32 resolved valid
    have targetEq : target = ⟨5, p.roof, some (Row.ofCall child)⟩ := scope
    rw [targetEq]
    refine ⟨?_, ?_⟩
    · have rowEq : r = ⟨τ, env, ⟨3, 0, 0⟩⟩ := Option.some.inj row.symm
      subst r
      have clock : ((Desc.ofNat 3 2 2 picked.descriptor).singlePortCall p τ 3 2 3 2 5 env).map
          (fun c => c.clock) = some 1 := by decide
      change (Desc.ofNat 3 2 2 picked.descriptor).singlePortCall p τ 3 2 3 2 5 env =
        some child at call
      rw [call, Option.map_some] at clock
      have port : child.port = 1 := by
        exact ordinal.symm
      change some (⟨child.clock, groups child.clock - 1, child.port⟩ : KeptVisitInput) =
        some ⟨1, 0, 1⟩
      have group : groups 1 - 1 = 0 := by decide
      rw [Option.some.inj clock, port, group]
    · intro tier
      have eq : origin = ⟨0, D.toNat 2 2, 42⟩ := Option.some.inj owner.symm
      subst origin
      have rowEq : r = ⟨τ, env, ⟨3, 0, 0⟩⟩ := Option.some.inj row.symm
      subst r
      exact (precision tier).2 20 8 (by decide)
  · rw [good]
    exact RowOutputStack.singlePortOutputProc_runsTo expr 3 (some picked) digits 5
      (fun _ => toDig 1) (fun q eq => by cases eq; rfl)
  · rw [bad]
    exact RowOutputStack.singlePortOutputProc_runsTo expr 3 none digits 5
      (fun _ => toDig 1) (by simp)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  ForwardTerminal ForwardTerminal.ContributionStack in
private def operandTestBase (e : NumExpr RowOutputInput) (i : Parameters 3 3) :
    ProcSystem encUnit (encParameters 3 3) (RowOutputStack.encRequest e 3)
      (OrdinalStack.encReply 3) encNat where
  κ := Empty
  finite := inferInstance
  kind _ := none
  proc k := k.elim
  par _ := i
  leaf x := (.inr (.inr (.inr zeroDig)), x.1.2 + 1)
  kind_space := ComputableInSpace.budget_const none
  par_space := ComputableInSpace.budget_const i
  leaf_space :=
    budget_prod (budget_const _) (budget_natAdd
      (budget_registers (.refl _ : CoversContext _ _ _)).snd' (budget_const 1))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  ForwardTerminal ForwardTerminal.ContributionStack in
-- The live evaluator enters the scope of a direct value. A malformed single-port
-- operand returns without a child. Other descriptors ask the original state reader.
example :
    let τ : RowTaskData 3 := { storedBin with kind := .score 2 }
    let p : EstimatorParams := { params with walk := 0 }
    let root : Context 3 := ⟨5, p.roof, some ⟨τ, env, ⟨3, 0, 0⟩⟩⟩
    let D : Desc 3 := { descriptor 3 0 0 with kind := .direct, left := 1 }
    let expr : NumExpr RowOutputInput := .leaf .first
    let q := RowOutputStack.ValueOperand.operandCall expr 3 9 7
    let base (D : Desc 3) := operandTestBase expr ⟨⟨root, .row .enter, none, .test, [], 3⟩,
      operandRoute 9 true 7, some ⟨0, D.toNat 2 2, 9⟩, none⟩
    let row := RowOutputStack.ValueOperand.rowLayout expr 3
    let arithmetic : ComputableInSpace id (encParameters 3 3) (encParameters 3 3)
        (fun i => (encParameters 3 3 i).length) := budget_id (.refl _)
    let sys (D : Desc 3) := RowOutputStack.ValueOperand.dispatchSystem
      (base D) row p 3 0 2 32 id arithmetic
    let caller (D : Desc 3) : (sys D).Frame :=
      let call : Route 3 := .inr (.inl ⟨0, D.toNat 2 2, 9⟩)
      (.inl (.inl (.inr (.inr call))), none)
    let runs (D : Desc 3) := (sys D).body (((((q, none), none), [caller D]), 5), ())
    let outgoing (D : Desc 3) : Option (Unit ⊕ ℕ × ℕ) :=
      (runs D).1.elim (fun x => match x.2.1 with
        | .inr (.inl (.inl false)) => some (.inl ())
        | .inr (.inl (.inl true))
        | .inr (.inl (.inr _)) => none
        | .inr (.inr address) => some (.inr (address.descriptor, address.ordinal))
        | .inl _ => none) (fun _ => none)
    let product := { D with kind := .product }
    let fallback := (sys product).body
      (((((.inr (.inl (.inl false)), none), none), [(q, none), caller product]), 5), ())
    let coefficient : RowOutputStack.ValueOperand.Call (RowOutputStack.Request expr 3) :=
      .inl (.inl (.inr (.inr (operandRoute 9 false 7))))
    let ordinary := (sys D).body (((((coefficient, none), none), []), 5), ())
    let child : RowOutputStack.ValueOperand.Call (RowOutputStack.Request expr 3) :=
      .inr (.inr ⟨D.toNat 2 2, 1, none, none⟩)
    let unowned := (sys D).body (((((child, none), none), [(q, none)]), 5), ())
    let replay (waiting : List (sys D).Frame) :=
      RowOutputStack.ValueOperand.waitingPlace (base D) row p 3 0 2 32 id arithmetic
        false none waiting
    let projected :=
      RowOutputStack.ValueOperand.ordinaryWaiting (base D) row p 3 0 2 32 id arithmetic
        [(child, none), (q, none), caller D]
    outgoing D = some (.inr (D.toNat 2 2, 1)) ∧ outgoing { D with right := 1 } = none ∧
      (runs { D with right := 1 }).2 = 5 ∧
      outgoing { D with kind := .product } = some (.inl ()) ∧
      fallback.2 = 6 ∧ ordinary.2 = 6 ∧ unowned.2 = 5 ∧
      replay [(q, none), caller D] = some 7 ∧ replay [(q, none)] = none ∧
      projected.head?.map Prod.fst = some (.inr (.inl ⟨none, ⟨1, 7⟩⟩)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> decide

open ForwardTerminal ForwardTerminal.ContributionStack in
-- A scored value operand projects to the same entry and descriptor scope as a
-- plain row operand. A score-tour request cannot enter the value dispatcher.
example :
    let expr : NumExpr RowOutputInput := .leaf .first
    let row := RowOutputStack.ValueOperand.rowLayout expr 3
    let layout := SourceTour.GuardedMotion.Stack.ActiveTrail.scoredOperandLayout expr
      (K := 2) (capacity := 3)
    let operand : SinglePortOperand := ⟨5, 1, 7⟩
    layout.intercept (.inl (.inl (.inr (.inr (.inl
      (.inr (.inr (operandRoute 9 true 7)))))))) = true ∧
    layout.intercept (.inl (.inl (.inl (.inl none)))) = false ∧
    layout.entry operand = .inl (.inl (.inr (.inr (row.entry operand)))) ∧
    (operand.scope 3).map layout.scope =
      (operand.scope 3).map (fun r => .inl (.inl (.inr (.inr (row.scope r))))) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- The guarded direct visit keeps the successful child destination, even when it differs
-- from the source cursor. An invalid right port must skip that child altogether.
example :
    let τ : RowTaskData 3 := { storedBin with kind := .score 2 }
    let p : EstimatorParams := { params with walk := 0 }
    let D : Desc 3 := { descriptor 3 0 0 with kind := .direct, left := 1 }
    let child (_ : RowCallData 3) (_ : DescEndpointMap 3) (x : ℕ) := (true, x + 1)
    D.singleTerminal false p τ 3 2 3 2 5 env id child 0 = (true, 1) ∧
      { D with right := 1 }.singleTerminal false p τ 3 2 3 2 5 env id child 0 =
        (false, 0) := by
  decide

-- The common controller returns the child's terminal bit and final cursor through its
-- shared reply encoding.
example :
    let τ : RowTaskData 3 := { storedBin with kind := .score 2 }
    let p : EstimatorParams := { params with walk := 0 }
    let D : Desc 3 := { descriptor 3 0 0 with kind := .direct, left := 1 }
    let child (_ : RowCallData 3) (_ : DescEndpointMap 3) (x : ℕ) := (true, x + 1)
    let go := DescriptorTerminal.oracle D p τ 3 2 3 2 5 env (fun _ _ => none)
      child (fun _ (_ : Fin 1) x => x)
    let k := DescriptorTerminal.proc 1 .single
    k.raw.RunsTo () go (k.start (), none) 0 (.inr (.inr true), 1) := by
  dsimp only
  convert DescriptorTerminal.runsTo _ _ _ _ _ _ _ _ _ (fun _ _ => none)
    (fun _ _ x => (true, x + 1)) (fun _ (_ : Fin 1) x => x) .single 0 using 2 <;>
    decide

-- A local entry operation or a mismatched request cannot produce a terminal child.
example :
    let call (q : DescriptorTerminal.Request 1) := q.terminalChild copyActionDescriptor
      copyActionParams copyActionTask 3 2 3 2 11 env
    (call (.copy .read)).isSome ∧ (call (.copy .enter)).isNone ∧
      (call (.single .read)).isNone ∧
      DescriptorTerminal.kindAt 3 (copyActionDescriptor.toNat 2 2) = some .copy ∧
      DescriptorTerminal.kindAt 3 ((descriptor 3 0 0).toNat 2 2) = none := by
  decide

-- A matching copy symbol enters the parent and can be restored. A mismatched source stays put.
example :
    let go := DescriptorTerminal.localResult copyActionDescriptor copyActionParams
      copyActionTask 3 2 3 2 11 env
    go .copyEnter 5 = (true, 1) ∧ go .copyEnter 4 = (false, 4) ∧
      go .copyRestore 1 = (true, 5) := by
  decide

-- A copy extends both suffixes when it enters the lower-clock row. A paired left move
-- stays a leaf, and an earlier-list request at group zero is rejected.
example :
    let c : ForwardTerminal.Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, copyActionDescriptor.toNat 2 2⟩⟩⟩
    let q : ForwardTerminal.Request 1 := .descriptor (.copy .read)
    let left : ForwardTerminal.Request 1 := .descriptor (.product .left)
    let underflow : ForwardTerminal.Request 1 := .kept (.inr (.inl 0))
    let child := c.step copyActionParams 3 2 q
    ForwardTerminal.kind 3 q = some .enterRow ∧ q.keepsScope ∧
      ForwardTerminal.kind 3 left = none ∧ left.keepsScope = false ∧
      child.modulus = 11 ∧
      (child.query.map fun x => (x.budget, x.producingGroup)) = some (1, 0) ∧
      (child.row.map fun r => (r.task.frame.ss, r.task.frame.st)) = some ([1], [3]) ∧
      (c.step copyActionParams 3 2 underflow).row.isNone := by
  decide

-- A routed recursive copy restores vertex five, retains the write at the mapped endpoint
-- seven, and returns both the presence bit and the catalytic bit.
private def routedCopyOracle : DescriptorVisitOracle 3 1 (ℕ × ℕ) (Bool × ZMod 2) :=
  let copy := copyActionOracle 0
  ⟨copy.cursor, copy.move, copy.left,
    fun r endpoint s => (copy.read r endpoint s).map (fun b => (b, if b then 1 else 0)) id,
    copy.undo⟩

-- A fabricated single-child read of a copy returns absence without writing at the endpoint.
example :
    DescriptorTerminal.visitOracle (false, 0) copyActionDescriptor copyActionParams
      copyActionTask 3 2 3 2 11 env routedCopyOracle (.single .read) (5, 10) =
        (.inr (.inr (false, 0)), (5, 10)) := by
  rw [DescriptorTerminal.visitOracle_terminal _ _ _ _ _ _ _ _ _ _ _ rfl]
  have h : (DescriptorTerminal.Request.single (K := 1) .read).terminalChild
      copyActionDescriptor copyActionParams copyActionTask 3 2 3 2 11 env = none := by decide
  rw [h]
  rfl

private def routedCopyContext : ForwardTerminal.Context 3 := ⟨11, copyActionParams.roof,
  some ⟨copyActionTask, env, ⟨3, 0, copyActionDescriptor.toNat 2 2⟩⟩⟩

open Turing.MultiTapeTM in
-- Replay bounds the numeric exponent of the child reached by a successful copy.
example :
    let c := ProcSystem.reconstruct (fun (_ : Unit) => routedCopyContext)
      (fun c q => c.step copyActionParams 3 2 q)
      (((.descriptor (.copy .read) : ForwardTerminal.Request 1), ([] : List (_ × Unit))), ())
    c.row.isSome ∧ ∀ r ∈ c.row, r.task.frame.a ≤ routedCopyContext.exponentAllowance := by
  refine ⟨by decide, fun r hr => ?_⟩
  exact ForwardTerminal.Context.exponent_le_reconstruct copyActionParams 3 2
    (fun (_ : Unit) => routedCopyContext) () (.descriptor (.copy .read) : ForwardTerminal.Request 1)
    ([] : List (_ × Unit)) (Option.mem_def.mp hr)

-- A coefficient request beyond the multiplier's lookahead returns zero even with a row present.
example : routedCopyContext.coefficientRead 2 0 0 0 0 0 21 = zeroDig := by
  simp [ForwardTerminal.Context.coefficientRead, routedCopyContext]

private noncomputable def routedCopyRead : ForwardTerminal.Request 1 → (ℕ × ℕ) →
    ForwardTerminal.Reply 1 × (ℕ × ℕ) :=
  let c := routedCopyContext
  let read q s := DescriptorTerminal.visitOracle (false, 0) copyActionDescriptor
    copyActionParams copyActionTask 3 2 3 2 11 env routedCopyOracle q s
  fun q s => match q with
    | .row (.visit (.copy .read)) =>
      let child := c.step copyActionParams 3 2 q
      let next := child.query.bind fun p =>
        if p.budget = 0 then none
        else c.terminalRead copyActionParams 3 2 (.copy .read : DescriptorTerminal.Request 1)
      let result := next.elim ((false, 0), s) fun call =>
        routedCopyOracle.read call.row call.endpoint s
      (ForwardTerminal.comparisonReply result.1, result.2)
    | .descriptor op | .row (.visit op) =>
      let a := read op s
      (ForwardTerminal.descriptorVisitReply a.1, a.2)
    | _ => (ForwardTerminal.comparisonReply (false, 0), s)

example :
    let i := copyActionDescriptor.toNat 2 2
    let route : ForwardTerminal.Request 1 := .visit (.inr i)
    let c := routedCopyContext
    let k := ForwardTerminal.controller 3 0 1 2 0 0 (.visitDescriptor .copy)
    ForwardTerminal.kind 3 route = some (.visitDescriptor .copy) ∧
      ForwardTerminal.kind 3 (.kept (.inr (.inr i)) : ForwardTerminal.Request 1) =
        some (.descriptor .copy) ∧
      k.RunsTo c routedCopyRead (k.start c, none) (5, 10)
        (ForwardTerminal.comparisonReply (true, 1), (5, 17)) := by
  dsimp only
  refine ⟨rfl, rfl, ?_⟩
  have hr := ForwardTerminal.descriptorVisit_runs (l := 0) (N := 2) (b := 0) (ηBits := 0)
    (rounds := 3) copyActionParams (c := routedCopyContext) rfl (κ := .copy) rfl
    routedCopyOracle routedCopyRead (fun q s => by
      rcases q with q | q | q <;> cases q <;> rfl) (5, 10)
  exact hr

-- The restoring request replays the same lower row and endpoint map as the moving request.
-- The retained-list visit passes the map through, including rejection at the field boundary.
-- A comparison under that same pending read starts a new scope.
example :
    let i := copyActionDescriptor.toNat 2 2
    let c : ForwardTerminal.Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, i⟩⟩⟩
    let q : ForwardTerminal.Request 1 := ForwardTerminal.descriptorVisitAsk (.copy .read)
    let step := ForwardTerminal.Context.step copyActionParams 3 2
    let route : ForwardTerminal.Request 1 := .visit (.inr i)
    let visit : ForwardTerminal.Request 1 := .candidate (some (.inl 0))
    let exactRoute : ForwardTerminal.Request 1 := .visit (.inr 0)
    let stack : ForwardTerminal.Stack 3 0 1 2 0 0 :=
      (exactRoute, [(visit, none), (q, none), (route, none)])
    let compare : ForwardTerminal.Request 1 := .compare (.visit (0, 0))
    let comparisonStack : ForwardTerminal.Stack 3 0 1 2 0 0 :=
      (exactRoute, [(compare, none), (q, none), (route, none)])
    let invoke (s : ForwardTerminal.Stack 3 0 1 2 0 0) :=
      ForwardTerminal.Invocation.reconstruct copyActionParams 3 (fun (_ : Unit) => c) (s, ())
    let i := invoke stack
    let j := invoke comparisonStack
    ForwardTerminal.kind 3 q = some .enterVisit ∧
      (step c q).query.map KeptVisitInput.budget = some 1 ∧
      i.context.rowBudget = 1 ∧ i.precisionCeiling 10 = 40 ∧
      i.resolveEndpoint c copyActionParams 3 2 1 = some 7 ∧
      i.resolveEndpoint c copyActionParams 3 2 2 = none ∧
      j.resolveEndpoint c copyActionParams 3 2 1 = some 1 ∧
      j.resolveEndpoint c copyActionParams 3 2 2 = some 2 ∧
      j.resolveEndpoint c copyActionParams 3 2 11 = none := by
  decide

open ForwardTerminal ForwardTerminal.ContributionStack in
-- A value lookup inside the copy starts at the selected lower port. Endpoint
-- resolution keeps vertex 1 there, while terminal traversal maps it to 7.
example :
    let descriptor := copyActionDescriptor.toNat 2 2
    let root : Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, 0⟩⟩⟩
    let scope := copyValueScope (K := 1) descriptor 0
    let ordinary : ForwardTerminal.Stack 3 0 1 2 0 0 :=
      (.row .select, scope.map fun r => (r, none))
    let terminal : ForwardTerminal.Stack 3 0 1 2 0 0 :=
      (.row .select, scope.tail.map fun r => (r, none))
    let run (s : ForwardTerminal.Stack 3 0 1 2 0 0) :=
      Invocation.reconstruct copyActionParams 3 (fun (_ : Unit) => root) (s, ())
    (run ordinary).context.query.map KeptVisitInput.budget = some 1 ∧
      (run ordinary).resolveEndpoint root copyActionParams 3 2 1 = some 1 ∧
      (run terminal).resolveEndpoint root copyActionParams 3 2 1 = some 7 := by
  decide +kernel

-- The record addresses the preceding producing group. The inverse strips its target symbol,
-- rejects another symbol, and rejects the same symbol in a partial block beyond the field.
example :
    let i := copyActionDescriptor.toNat 2 2
    let c : ForwardTerminal.Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 1, 0⟩⟩⟩
    let f : ForwardTerminal.TerminalFrame := ⟨1, i⟩
    let pop := ForwardTerminal.TerminalFrame.popStack copyActionParams 3 2 c
    let unpop := ForwardTerminal.TerminalFrame.unpopStack copyActionParams 3 2 c []
    (((ForwardTerminal.TerminalFrame.replay copyActionParams 3 2 c [f]).bind
        ForwardTerminal.Context.query).map KeptVisitInput.budget = some 1) ∧
      (pop [f] 1).map (fun r => (r.1, r.2.length)) = some (7, 0) ∧
      (unpop f 7).map (fun r => (r.1, r.2.map fun t => (t.groupLag, t.descriptor))) =
        some (1, [(1, i)]) ∧
      (unpop f 6).isNone ∧ (unpop f 11).isNone ∧ (unpop { f with groupLag := 2 } 7).isNone := by
  decide

-- At a group boundary, the next record uses the next group's descriptor count.
-- Going backwards from that record recovers the last descriptor of the preceding group.
open ForwardTerminal in
example :
    let q : KeptVisitInput := ⟨3, 1, 0⟩
    let small : TerminalFrame := ⟨0, descCount 3 0 2 1 - 1⟩
    let large : TerminalFrame := ⟨1, descCount 3 0 2 2 - 1⟩
    TerminalFrame.firstCandidate 3 0 2 q true = .ask ⟨0, 0⟩ ∧
      TerminalFrame.firstCandidate 3 0 2 q false = .ask large ∧
      TerminalFrame.nextCandidate 3 0 2 q true small = .ask ⟨1, 0⟩ ∧
      TerminalFrame.nextCandidate 3 0 2 q false ⟨1, 0⟩ = .ask small ∧
      TerminalFrame.nextCandidate 3 0 2 q true large = .exit ∧
      TerminalFrame.nextCandidate 3 0 2 q false ⟨0, 0⟩ = .exit := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- The completion oracle consumes the same record as the traversal's upward query.
-- The inverse reconstructs the source, and a wrong target leaves the cursor alone.
open ForwardTerminal in
example :
    let i := copyActionDescriptor.toNat 2 2
    let c : Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 1, 0⟩⟩⟩
    let f : TerminalFrame := ⟨1, i⟩
    let t := TerminalFrame.completionTour copyActionParams 3 2 c
    let reply := TerminalFrame.completionOracle copyActionParams 3 2 c
    reply (t.askUp [f]) 1 = (some (.inr []), 7) ∧
      reply (t.ask [] f) 7 = (some (.inr [f]), 1) ∧
      reply (t.ask [] f) 6 = (none, 6) ∧
      TerminalFrame.searchStack copyActionParams 3 2 c [f] true none = .ask ⟨0, 0⟩ ∧
      TerminalFrame.searchStack copyActionParams 3 2 c [] true (some ⟨2, 0⟩) = .exit := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- An exact read inside the copy child can enter the completion chain at vertex 1.
-- Its base port reverses the exact step. The copy record reverses the edge from 1 to 7.
open ForwardTerminal Cslib.Complexity in
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
    (x q : ℕ) :
    let i := copyActionDescriptor.toNat 2 2
    let c : Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 1, 0⟩⟩⟩
    let f : TerminalFrame := ⟨1, i⟩
    let o : ExactOrigin := ⟨[f], ⟨0, 0⟩⟩
    let t := TerminalTour.graph F a copyActionParams 3 2 c (fun _ => true)
    o.move F a copyActionParams 3 2 c none x = (some q, 1) →
      t.pre (7, .complete []) (.completion f) = some (1, .complete [f]) ∧
      t.pre (1, .complete [f]) (.arrival o.leaf q) = some (1, .arrived o q) ∧
      t.pre (1, .arrived o q) .source = some (x, .source o) ∧
      t.pre (1, .arrived o F.dIn) .source = none := by
  intro i c f o t h
  have hpop : TerminalFrame.popStack copyActionParams 3 2 c [f] 1 = some (7, []) := by decide
  have hfinish := TerminalTour.completion_edges F a copyActionParams 3 2 c (fun _ => true) hpop
  have hedge := TerminalTour.exact_edges F a copyActionParams 3 2 c (fun _ => true) o h
  exact ⟨hfinish.2, hedge.2.2.1, hedge.2.2.2,
    TerminalTour.arrival_pre_of_port_ge F a copyActionParams 3 2 c (fun _ => true) o 1 F.dIn le_rfl⟩

-- Every record is followed by its incoming ports. Crossing a producing-group boundary
-- in either direction uses the corresponding group's descriptor count.
open ForwardTerminal in
example :
    let c : Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 1, 0⟩⟩⟩
    let search (ports : ℕ) (b : Bool) (i : Option TerminalTour.Candidate) :=
      TerminalTour.search copyActionParams 3 2 ports c b (.complete []) i
    let first : TerminalFrame := ⟨0, 0⟩
    let last : TerminalFrame := ⟨0, descCount 3 0 2 1 - 1⟩
    let earlier : TerminalFrame := ⟨1, 0⟩
    search 2 true none = .ask (.completion first) ∧
      search 2 true (some (.completion first)) = .ask (.arrival first 0) ∧
      search 2 true (some (.arrival first 0)) = .ask (.arrival first 1) ∧
      search 2 true (some (.arrival last 1)) = .ask (.completion earlier) ∧
      search 2 false (some (.completion earlier)) = .ask (.arrival last 1) ∧
      search 2 false (some (.arrival first 0)) = .ask (.completion first) ∧
      search 2 true (some (.arrival first 2)) = .exit ∧
      search 2 false (some (.completion ⟨2, 0⟩)) = .exit ∧
      search 0 true (some (.completion last)) = .ask (.completion earlier) ∧
      search 0 false (some (.completion earlier)) = .ask (.completion last) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Both directions use the same copy record in the query oracle. A wrong target symbol
-- or a predecessor tag that belongs to a different phase leaves the cursor unchanged.
open ForwardTerminal Cslib.Complexity in
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α) :
    let i := copyActionDescriptor.toNat 2 2
    let c : Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 1, 0⟩⟩⟩
    let f : TerminalFrame := ⟨1, i⟩
    let oracle := TerminalTour.oracle F a copyActionParams 3 2 c
    oracle (some ⟨.complete [f], none⟩) 1 = (some (.inr (.complete [])), 7) ∧
      oracle (some ⟨.complete [], some (.completion f)⟩) 7 = (some (.inr (.complete [f])), 1) ∧
      oracle (some ⟨.complete [], some (.completion f)⟩) 6 = (none, 6) ∧
      oracle (some ⟨.complete [], some .source⟩) 7 = (none, 7) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

section TerminalTally

open ForwardTerminal Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

private def emptyTerminalTally : TerminalTour.Program 3 0 20 encUnit where
  initial := fun _ => ⟨11, 0, none⟩
  cap := fun _ => 3
  start := fun _ => ⟨.tally, 4, 0, .complete [], .enter⟩
  marked := fun _ => true
  initial_space := budget_const _
  cap_space := budget_const _
  start_space := budget_const _
  marked_space := budget_const _
  environment := fun _ => ⟨by decide, by simp⟩
  group := fun _ => by simp [Context.ValidGroup]
  kind := fun _ => by simp

-- The shared evaluator returns zero at an isolated terminal and preserves its field cursor.
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc)
    (hF : ∀ a, F.dim a ≤ 11) :
    ComputableInSpace (fun _ => (some (.inl 0), 2)) enc
      (encPair TerminalTour.encAnswer encNat) fun a => Nat.log2 (enc a).length := by
  have h := TerminalTour.tally_inSpace emptyTerminalTally copyActionParams
    (F := F) (N := 2) (hN := by decide) (hdepth := by decide) (S := fun _ => 0)
    (init := fun _ => ((), 2)) (budget_const ((), 2)) hF (fun _ => by decide) (fun _ => rfl)
  have he (a : α) : emptyTerminalTally.tally copyActionParams (N := 2) F a () 2 = 0 := rfl
  simpa only [he, Nat.zero_add] using h

end TerminalTally

-- A reconstructible copy child at clock zero must reject before any list visits.
example :
    let D := { copyActionDescriptor with sign := false }
    let c : ForwardTerminal.Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, D.toNat 2 2⟩⟩⟩
    let q : ForwardTerminal.Request 1 := ForwardTerminal.descriptorVisitAsk (.copy .read)
    let child := c.step copyActionParams 3 2 q
    let k := ForwardTerminal.controller 3 0 1 2 0 0 .enterVisit
    let read (_ : ForwardTerminal.Request 1) (s : Bool) :=
      (ForwardTerminal.comparisonReply (true, 1), !s)
    child.query.map KeptVisitInput.budget = some 0 ∧
      k.RunsTo child read (k.start child, none) false
        (ForwardTerminal.comparisonReply (false, 0), false) := by
  dsimp only
  exact ⟨by decide, ForwardTerminal.enterVisit_runs_zero (by decide) _ _⟩

-- The retained-list scan selects the retention controller for candidate two of this group.
-- Rejection by the representative check avoids digit readers that would change the state.
example :
    let c : ForwardTerminal.Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, 0⟩⟩⟩
    let q : ForwardTerminal.Request 1 := .kept (.inl (some 2))
    let callee := c.step copyActionParams 3 2 q
    let k := ForwardTerminal.controller 3 0 1 2 0 0 .retain
    let read : ForwardTerminal.Request 1 → Bool → ForwardTerminal.Reply 1 × Bool
      | .retention (.inr (some _)), flag => (.inr (Cslib.StreamArithmetic.toDig 1), !flag)
      | _, flag => (.inl (.inr (.inr false)), flag)
    ForwardTerminal.kind 3 q = some .retain ∧
      k.RunsTo callee read (k.start callee, none) true (.inl (.inr (.inr false)), true) := by
  intro c q callee k read
  refine ⟨rfl, ?_⟩
  have hp : callee.query = some ⟨3, 0, 2⟩ := rfl
  simpa only [retentionDecision, Bool.false_and] using
    (ForwardTerminal.retention_runs (l := 0) (N := 2) (b := 0) (ηBits := 0) hp (by decide)
      read true false (fun _ => Cslib.StreamArithmetic.zeroDig)
      (fun _ => Cslib.StreamArithmetic.zeroDig) rfl (by simp) (by simp) rfl)

-- A candidate equal to the count is out of range. Even the representative
-- reader would alter the state, so it must never be reached.
example :
    let count := descriptorCandidateCount 3 0 1 2 (groups 3) 0
    let c : ForwardTerminal.Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, count⟩⟩⟩
    let k := ForwardTerminal.controller 3 0 1 2 0 0 .retain
    let read : ForwardTerminal.Request 1 → Bool → ForwardTerminal.Reply 1 × Bool :=
      fun _ flag => (.inl (.inr (.inr true)), !flag)
    k.RunsTo c read (k.start c, none) true (.inl (.inr (.inr false)), true) := by
  intro count c k read
  refine ForwardTerminal.retention_rejects ?_ read true
  simp [ForwardTerminal.Context.query, KeptVisitInput.validCandidate, c, count]

open Cslib.RowCompression in
-- Two valid candidates reach the same endpoint. Only the earlier one represents it.
example :
    let ctx (i : ℕ) : ForwardTerminal.Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, i⟩⟩⟩
    let k := ForwardTerminal.controller 3 0 1 2 0 0 .representative
    let read : ForwardTerminal.Request 1 → Bool → ForwardTerminal.Reply 1 × Bool
      | .candidate none, s => (.inl (.inr (.inr false)), s)
      | .candidate (some (.inl _)), s => (ForwardTerminal.comparisonReply (true, 0), s)
      | .candidate (some _), s => (.inl (.inr (.inr true)), s)
      | _, s => (.inl (.inr (.inr false)), !s)
    ForwardTerminal.kind 3 (.retention (.inl ()) : ForwardTerminal.Request 1) =
      some .representative ∧
      k.RunsTo (ctx 0) read (k.start (ctx 0), none) true (.inl (.inr (.inr true)), true) ∧
      k.RunsTo (ctx 1) read (k.start (ctx 1), none) true (.inl (.inr (.inr false)), true) := by
  intro ctx k read
  classical
  let positions (_ : ℕ) : Option ℕ := some 7
  have hp0 : (ctx 0).query = some ⟨3, 0, 0⟩ := rfl
  have hp1 : (ctx 1).query = some ⟨3, 0, 1⟩ := rfl
  refine ⟨rfl, ?_, ?_⟩
  · have h : IsRep positions 0 := by simp [IsRep, positions]
    simpa only [h, decide_true] using
      (ForwardTerminal.representative_runs (l := 0) (N := 2) (b := 0) (ηBits := 0)
        hp0 (by decide) read true positions rfl rfl (by simp))
  · have h : ¬ IsRep positions 1 := fun h => h.2 0 (by decide) rfl
    simpa only [h, decide_false] using
      (ForwardTerminal.representative_runs (l := 0) (N := 2) (b := 0) (ηBits := 0)
        hp1 (by decide) read true positions rfl rfl (by simp [read, positions]))

open Cslib.Catalytic in
-- Comparing two present candidates runs the catalytic phases and restores arbitrary memory.
example (same : Bool) (cat : VertexCatState 1 1) :
    let c : ForwardTerminal.Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, 1⟩⟩⟩
    let endpoint := fun side : Bool => some (if side && !same then 1 else 0)
    let visit (action : CandidateEndpointAction) (side : Bool)
        (s : ℕ × VertexCatState 1 1) :=
      let r := action.run ((endpoint side).getD 0) s.2
      (r.1, s.1, r.2)
    let oracle := candidateEqOracle visit
    let read : ForwardTerminal.Request 1 → (ℕ × VertexCatState 1 1) →
        ForwardTerminal.Reply 1 × ℕ × VertexCatState 1 1
      | .compare .noop, s => (.inl (.inr (.inr false)), s)
      | .compare q, s => (ForwardTerminal.comparisonReply (oracle q s).1, (oracle q s).2)
      | _, s => (.inl (.inr (.inr false)), s)
    let k := ForwardTerminal.controller 3 0 1 2 0 0 .compare
    ForwardTerminal.kind 3 (.candidate (some (.inr (1, 0))) : ForwardTerminal.Request 1) =
      some .compare ∧
      k.RunsTo c read (k.start c, none) (4, cat) (.inl (.inr (.inr same)), 4, cat) := by
  intro c endpoint visit oracle read k
  have hp : c.query = some ⟨3, 0, 1⟩ := rfl
  have hr := run_candidateEqOracle endpoint (represent := id) visit 4 cat
    (by intro side y hy; cases side <;> cases same <;> cases hy <;> decide)
    (by intro action side memory; exact ⟨rfl, rfl⟩)
  have hb : decide (endpoint false ≠ none ∧ endpoint false = endpoint true) = same := by
    cases same <;> decide
  rw [hb] at hr
  refine ⟨rfl, ForwardTerminal.comparison_runs hp (by decide) read oracle ?_
    (4, cat) (4, cat) same hr⟩
  intro q s
  cases q with
  | noop => rfl
  | valid _ | visit _ =>
    exact Prod.ext (ForwardTerminal.comparisonAnswer_reply (K := 1) _) rfl

open Cslib.Catalytic in
-- A comparison phase selects a candidate from the immediate caller. Its action reaches
-- an exact endpoint through a restoring visit, but does not enter a paired midpoint move.
example :
    let c : ForwardTerminal.Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, 0⟩⟩⟩
    let main : ForwardTerminal.Request 1 := .candidate (some (.inr (2, 1)))
    let left : ForwardTerminal.Request 1 := .compare (.visit (0, 0))
    let right : ForwardTerminal.Request 1 := .compare (.visit (1, 0))
    let exactRoute : ForwardTerminal.Request 1 := .visit (.inr 8)
    let mid : ForwardTerminal.Request 1 := .row (.visit (.product .left))
    let stack (q : ForwardTerminal.Request 1) : ForwardTerminal.Stack 3 0 1 2 0 0 :=
      (q, [(main, none)])
    let invoke (stack : ForwardTerminal.Stack 3 0 1 2 0 0) :=
      ForwardTerminal.Invocation.reconstruct copyActionParams 3 (fun _ : Unit => c) (stack, ())
    ForwardTerminal.kind 3 left = some .visitCandidate ∧
      (invoke (stack left)).context.query = some ⟨3, 0, 1⟩ ∧
      (invoke (stack right)).context.query = some ⟨3, 0, 2⟩ ∧
      (invoke (exactRoute, [(right, none), (main, none)])).action = .phase (1, 0) ∧
      (invoke (exactRoute, [(mid, none), (right, none), (main, none)])).action = .test ∧
      (invoke (exactRoute, [(right, none), (main, none)])).waiting = [right, main] ∧
      (invoke (left, [])).context.query = none ∧
      (invoke (left, [])).precisionCeiling 10 = 40 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- A presence request uses the named candidate rather than the caller's current ordinal.
-- The first group routes directly to its local descriptor and passes back the full reply.
example :
    let c : ForwardTerminal.Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, 1⟩⟩⟩
    let q : ForwardTerminal.Request 1 := .candidate (some (.inl 2))
    let child := c.step copyActionParams 3 2 q
    let k := ForwardTerminal.controller 3 0 1 2 0 0 .visitCandidate
    let oracle : (ℕ ⊕ ℕ) → Bool → (Bool × ZMod 2) × Bool
      | .inr 2, flag => ((true, 1), flag)
      | _, flag => ((false, 0), !flag)
    let read : ForwardTerminal.Request 1 → Bool → ForwardTerminal.Reply 1 × Bool
      | .visit route, flag =>
        (ForwardTerminal.comparisonReply (oracle route flag).1, (oracle route flag).2)
      | _, flag => (ForwardTerminal.comparisonReply (false, 0), !flag)
    ForwardTerminal.kind 3 q = some .visitCandidate ∧
      k.RunsTo child read (k.start child, none) true
        (ForwardTerminal.comparisonReply (true, 1), true) := by
  intro c q child k oracle read
  have hp : child.query = some ⟨3, 0, 2⟩ := rfl
  refine ⟨rfl, ForwardTerminal.candidateVisit_runs hp read oracle ?_ true⟩
  intro route s
  exact Prod.ext (ForwardTerminal.comparisonAnswer_reply (K := 1) _) rfl

open Cslib.RowCompression in
-- A preceding-list request reads that group's retention bits before visiting its selected
-- candidate. The selected reply changes the catalytic observation without moving the cursor.
example :
    let c : ForwardTerminal.Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 1, 2⟩⟩⟩
    let q : ForwardTerminal.Request 1 := .visit (.inl 0)
    let child := c.step copyActionParams 3 2 q
    let k := ForwardTerminal.controller 3 0 1 2 0 0 .visitList
    let oracle : ℕ → ℕ × Bool → (Bool × ZMod 2) × ℕ × Bool
      | 0, (x, flag) => ((true, 1), x, !flag)
      | _, s => ((false, 0), s)
    let read : ForwardTerminal.Request 1 → ℕ × Bool → ForwardTerminal.Reply 1 × ℕ × Bool
      | .kept (.inl _), s => (.inl (.inr (.inr true)), s)
      | .candidate (some (.inl i)), s =>
        (ForwardTerminal.comparisonReply (oracle i s).1, (oracle i s).2)
      | _, s => (ForwardTerminal.comparisonReply (false, 0), s)
    ForwardTerminal.kind 3 q = some .visitList ∧
      k.RunsTo child read (k.start child, none) (5, true)
        (ForwardTerminal.comparisonReply (true, 1), 5, false) := by
  intro c q child k oracle read
  have hp : child.query = some ⟨3, 0, 0⟩ := rfl
  have hr := ForwardTerminal.listVisit_runs (l := 0) (N := 2) (b := 0) (ηBits := 0)
    hp read (5, true) (fun _ => true) rfl (fun _ _ => rfl) oracle (fun _ _ => rfl)
  have hbound : 0 < descriptorCandidateCount 3 0 1 2 (groups 3) 0 := by decide
  have hselect : nthCand (descriptorCandidateCount 3 0 1 2 (groups 3) 0)
      (fun _ => true = true) 0 = some 0 := by
    simp [nthCand, hbound]
  change k.RunsTo child read (k.start child, none) (5, true)
    (let r := (nthCand (descriptorCandidateCount 3 0 1 2 (groups 3) 0)
      (fun _ => true = true) 0).elim ((false, 0), (5, true)) (oracle · (5, true))
     (ForwardTerminal.comparisonReply r.1, r.2)) at hr
  rw [hselect] at hr
  exact ⟨rfl, hr⟩

-- A missing call returns zero and cannot run a state-changing oracle.
example :
    (singlePortDigitProc.script false).run
      (fun _ (s : Bool) => (Cslib.StreamArithmetic.toDig 1, !s)) true =
        (Cslib.StreamArithmetic.zeroDig, true) := by
  exact run_singlePortDigitProc false _ _ Cslib.StreamArithmetic.zeroDig (by simp)

-- A right read returns the value at the midpoint and the cursor returns to the source.
example :
    let left (s : ℕ) : Option (Fin 1 × ℕ) := some (0, s + 3)
    let right (s : ℕ) : Fin 3 × ℕ := (if s = 7 then 2 else 1, s)
    let undo (_ : Fin 1) (s : ℕ) := s - 3
    ((ProductVisit.proc 1 (0 : Fin 3)).script ()).run
      (ProductVisit.oracle (fun _ => true) left (fun _ => true) right undo) 4 = (2, 4) := by
  dsimp only
  rw [ProductVisit.run_proc]
  rfl

-- The rounded side is two at modulus three and exponent one, giving midpoint factor 81/256.
example : (midScaleDigit 3 1 1).val = 0 ∧ (midScaleDigit 3 1 2).val = 1 := by
  decide

-- At source five, symbol one reads parent one and returns to five. A wrong symbol
-- leaves source six unchanged even if the read callback would change the cursor.
example :
    let read (z : ℕ) := (Cslib.StreamArithmetic.toDig z, z)
    let enter := copyEnter 3 (1 : Fin 4)
    let restore z := (copyComplete 3 7 (1 : Fin 4) z).2
    ((CopyParentRead.proc Cslib.StreamArithmetic.zeroDig).script ()).run
        (CopyParentRead.oracle enter read restore) 5 =
        (Cslib.StreamArithmetic.toDig 1, 5) ∧
      ((CopyParentRead.proc Cslib.StreamArithmetic.zeroDig).script ()).run
        (CopyParentRead.oracle enter (fun z => (Cslib.StreamArithmetic.toDig z, 0)) restore) 6 =
          (Cslib.StreamArithmetic.zeroDig, 6) := by
  dsimp only
  rw [CopyParentRead.run_proc, CopyParentRead.run_proc]
  exact ⟨rfl, rfl⟩

-- A successful terminal move keeps the completed target. A rejection at the parent
-- appends the source symbol again.
example :
    let enter := copyEnter 3 (1 : Fin 4)
    let restore z := (copyComplete 3 12 (1 : Fin 4) z).2
    let k := CopyParentRead.proc false (!·)
    (k.script ()).run (CopyParentRead.oracle enter (fun _ => (true, 10)) restore) 5 =
      (true, 10) ∧
    (k.script ()).run (CopyParentRead.oracle enter (fun z => (false, z)) restore) 5 =
      (false, 5) := by
  dsimp only
  rw [CopyParentRead.run_proc_if, CopyParentRead.run_proc_if]
  exact ⟨rfl, rfl⟩

-- A detector inherits the copy row's source suffix, stage and earlier clock.
example :
    let row : RowCallData 3 := ⟨{ storedBin with
      frame := { storedBin.frame with ss := [1, 2] }, stage := 2 }, 9, env, 1⟩
    let detector := row.sourceDetectorCall 3
    detector.task.ss = [1, 2] ∧ detector.task.u = 2 ∧ detector.task.stage = 2 ∧
      detector.clock = 9 := by
  decide

-- At scale sixteen a full entry has digit one at place four, and a half entry in bin one
-- has digit one at place one. Neither entry contributes to a different bin.
example :
    (exactBinDigit 4 0 2 4).val = 1 ∧ (exactBinDigit 4 1 1 1).val = 1 ∧
    (exactBinDigit 4 0 1 4).val = 0 ∧ (exactBinDigit 4 2 1 1).val = 0 := by
  decide


-- The terminal call keeps the terminal suffix and stage and drops the table budget by one.
example :
    let row : RowCallData 3 := ⟨{ storedBin with
      frame := { storedBin.frame with st := [2, 1] }, stage := 2, kind := .pilotCorr 1 },
      9, env, 1⟩
    let detector := row.terminalDetectorCall 1
    detector.task.ss = [2, 1] ∧ detector.task.u = 2 ∧ detector.task.stage = 2 ∧
      detector.clock = 8 ∧ row.task.multiplierCount 3 = some 2 ∧
      ({ row.task with prep := true }).multiplierCount 3 = none := by
  decide

open Cslib.StreamArithmetic Turing.MultiTapeTM in
-- A column operand reads using the predecessor cursor before restoring the target cursor.
example :
    letI : Fintype Dig := Fintype.ofFinite Dig
    let down (s : ℕ) : Option (Fin 1 × ℕ) := some (0, s - 2)
    let up (_ : Fin 1) (s : ℕ) := s + 2
    let read (x _ : ℕ) := toDig x
    ((ProductVisit.proc 1 zeroDig).script ()).run
      (ProductVisit.oracle (fun _ => true) down (fun _ => true) (fun x => (read x 0, x)) up) 5 =
        (toDig 3, 5) := by
  intro down up read
  have h := run_columnScoreDigits (fun _ => some 3) read id (fun _ => down)
    (fun t x => (read x t, x)) up 0 0 5 rfl (fun _ => rfl) (by
      intro token z hz
      have h := (Prod.mk.inj (Option.some.inj hz)).2
      dsimp only [down, up] at h ⊢
      omega)
  simpa [columnScoreDigits, read] using h

-- Two copy completions must run from the innermost frame outward. The outer completion
-- rejects at the modulus boundary even though the inner one succeeds.
example :
    let check (P : ℕ) (q : Unit × ℕ) : Option (DescEndpointMap 3) :=
      some ⟨P, storedBin.frame, 0, [], env, some (if q.2 = 0 then 1 else 2)⟩
    DescEndpointMap.scan (check 7) () 7 2 0 = some 6 ∧
      DescEndpointMap.scan (check 6) () 6 1 0 = some 1 ∧
      DescEndpointMap.scan (check 6) () 6 2 0 = none := by
  decide

-- Each map uses the original parameters of its own caller. A request owned by the
-- enclosing operation stops the scan, even with another map waiting above it.
example :
    let stack : ℕ × List (ℕ × Unit) := (3, [(2, ()), (1, ()), (8, ())])
    let check (q : ℕ × ℕ) : Option (DescEndpointMap 3) :=
      let symbol : Fin 4 := if q = (11, 3) then 1 else if q = (9, 2) then 2 else 3
      some ⟨20, storedBin.frame, 0, [], env, some symbol⟩
    DescEndpointMap.scanStack Nat.add (· == 1) check (stack, 0) 20 0 = some 6 ∧
      DescEndpointMap.scanStack Nat.add (· == 3) check (stack, 0) 20 0 = some 0 ∧
      DescEndpointMap.scanStack Nat.add (fun _ => false) check (stack, 0) 20 0 = none := by
  decide

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace in
-- A one-bit request can copy a whole root register into a shorter field. Replay uses
-- the root width as an invariant across all such requests.
example :
    let e := encPair (ProcSystem.encRequestStack encBool encUnit) encNat
    let init (n : ℕ) := (n, 0)
    let step (p : ℕ × ℕ) (b : Bool) := (p.1, if b then p.1 else 0)
    ComputableInSpace (ProcSystem.reconstruct (Z := Unit) init step) e (encPair encNat encNat)
      fun s => (e s).length := by
  let e := encPair (ProcSystem.encRequestStack encBool encUnit) encNat
  let ePar := encPair encNat encNat
  let init (n : ℕ) := (n, 0)
  let step (p : ℕ × ℕ) (b : Bool) := (p.1, if b then p.1 else 0)
  change ComputableInSpace (ProcSystem.reconstruct (Z := Unit) init step) e ePar
    (fun s => (e s).length)
  have hi : ComputableInSpace init encNat ePar (fun n => (encNat n).length) :=
    budget_prod (budget_id (.refl _)) (budget_const 0)
  have hp := fst ePar encBool
  have hroot := hp.fst'
  have hs : ComputableInSpace (fun x => step x.1 x.2)
      (encPair ePar encBool) ePar (fun p => (encPair ePar encBool p).length) :=
    budget_prod hroot (budget_ite (snd ePar encBool) hroot (budget_const 0))
  refine ProcSystem.reconstruct_invariant (encZ := encUnit)
    (Inv := fun s p => p.1 = s.2 ∧ p.2 ≤ s.2)
    (W := fun s => 3 * (encNat s.2).length + 1) hi hs ?_ ?_ ?_ ?_ ?_ ?_
  · refine .of_le fun s => ?_
    have h := Nat.log2_le_self (encNat s.2).length
    have he := length_encPair (enc₁ := ProcSystem.encRequestStack encBool encUnit)
      (enc₂ := encNat) s
    change (e s).length = _ at he
    change (ProcSystem.encRequestStack encBool encUnit s.1).length +
      Nat.log2 (encNat s.2).length ≤ (e s).length
    omega
  · refine .of_le fun s => ?_
    rw [length_encPair]
    omega
  · exact fun _ => ⟨rfl, Nat.zero_le _⟩
  · intro _ _ n b p _ h
    cases b.1 <;> simp_all [step]
  · rintro ⟨_, n⟩ p ⟨h, hd⟩
    have hd' := Turing.MultiTapeTM.length_encNat_mono hd
    rw [length_encPair, h]
    omega
  · refine .of_le_linear 3 1 fun s => ?_
    rw [length_encPair]
    omega

open NormalizedMoments Cslib.RowCompression Turing.MultiTapeTM in
-- Descriptor zero follows the last old-list position. A nonmatch leaves both registers
-- intact, even though a misaddressed comparison or a digit request would alter them.
example :
    let old := CandidateRow.oldLen (compatibleCapacity 1 (groups 2)) 1
    let input : ForwardTerminal.ContributionInput :=
      ⟨⟨2, 1, old - 1⟩, 0, ⟨true, false, 4⟩⟩
    let read : ForwardTerminal.Request 1 ⊕ Option (Bool × ℕ) →
        (ℕ × Bool) → ForwardTerminal.Reply 1 × (ℕ × Bool)
      | .inl (.candidate (some (.inr (left, right)))), s =>
        (.inl (.inr (.inr false)),
          if left = old - 1 ∧ right = old then s else (s.1 + 1, !s.2))
      | _, s => (.inr (toDig 1), s.1 + 1, !s.2)
    ((ForwardTerminal.contributionProc 1).script input).run read (5, true) =
      (zeroDig, 5, true) := by
  dsimp only
  refine (Proc.runsTo_raw (ForwardTerminal.contributionProc 1) _ _ _).unique ?_
  refine ForwardTerminal.contribution_runs _ false (fun _ => zeroDig) (fun _ => zeroDig)
    _ _ ?_ (by simp) (by simp) (by simp)
  intro _
  simp [ForwardTerminal.ContributionInput.compare,
      ForwardTerminal.ContributionInput.summandCandidate]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace in
-- A descriptor request cannot move to the preceding group. On rejection the operand
-- reader makes no changes to either shared register.
example :
    let row (_ : Unit) : ForwardTerminal.Row 3 := ⟨storedBin, env, ⟨2, 1, 0⟩⟩
    let position (_ : Unit) : RowInputContext := ⟨2, 0, 4, .descriptor, 0⟩
    let signal (_ : Unit) : Fin 2 := 0
    let k := ForwardTerminal.scheduledContributionProc (encPar := encUnit) 0 1 2
      (fun _ => 8) (budget_const _) row position signal
      (budget_const _) (budget_const _) (budget_const _)
    (k.script ()).run (fun _ (s : ℕ × Bool) => (.inr (toDig 1), s.1 + 1, !s.2)) (5, true) =
      (zeroDig, 5, true) := by
  dsimp only
  apply ForwardTerminal.scheduledContribution_rejects
  decide

-- The budget bound is strict. An open bin takes the plain row branch.
example :
    storedBin.estimateRequest 3 3 1 80 env 0 4 = none ∧
    storedBin.estimateRequest 3 3 1 81 env 0 4 = some (false, 4) := by
  decide

-- A closed usage mask rejects the correction. Its preparation still takes the narrow
-- branch despite having no terminal multiplier requests.
example :
    let τ : RowTaskData 3 := { storedBin with
      frame := { storedBin.frame with t := 2 }, kind := .pilotCorr 0 }
    let blocked : EnvData 3 := fun _ => (fun _ => 2, fun _ => 0)
    τ.estimateRequest 3 3 1 300 blocked 0 4 = none ∧
      ({ τ with prep := true }).estimateRequest 3 3 1 300 blocked 0 4 = some (true, 4) ∧
      ({ τ with prep := true }).multiplierCount 3 = none := by
  decide

open Cslib.StreamArithmetic Turing.MultiTapeTM in
-- A disabled row leaves the cursor in place even with an oracle that would move it.
example :
    (estimateBranchProc.script none).run (fun _ (s : ℕ) => (toDig 1, s + 1)) 3 =
      (zeroDig, 3) := by
  rw [run_estimateBranchProc]
  rfl

-- The score role wraps cyclically and retains the vector's suffix only at the terminal.
example :
    let r : VecCallData := ⟨⟨2, 1, [2], 2, .detector 1⟩, 9, env⟩
    let score : RowCallData 3 := r.scoreCall 1 4
    score.task.frame.source = 0 ∧ score.task.frame.terminal = 2 ∧
      score.task.frame.ss = [] ∧ score.task.frame.st = [2] ∧
      score.task.frame.u = 2 ∧ score.clock = 9 ∧ score.port = 4 := by
  decide

-- The two parent-side calls share a reduced copy symbol and the preceding stage.
-- The midpoint instead has an empty suffix and the next role.
example :
    let r : VecCallData := ⟨⟨2, 2, [2], 1, .reward⟩, 9, env⟩
    let symbol : Fin 5 := 4
    let corr := r.correctionCall 3 3 symbol 4
    let parent := r.parentRewardCall 3 symbol
    let mid := r.midpointRewardCall
    corr.task.frame.ss = [1, 2] ∧ parent.task.ss = [1, 2] ∧
      corr.task.stage = 0 ∧ parent.task.stage = 0 ∧ mid.task.stage = 0 ∧
      mid.task.role = 0 ∧ mid.task.ss = [] ∧
      corr.clock = 9 ∧ parent.clock = 9 ∧ mid.clock = 9 := by
  decide

open Cslib.SignedDigitStream Cslib.StreamArithmetic Turing.MultiTapeTM in
-- A mismatched reward symbol needs no read and preserves the cursor.
example (h : 0 < HP.m) :
    let r : VecCallData := ⟨⟨0, 0, [], 1, .reward⟩, 7, env⟩
    let i : Fin (HP.m + 1) := 0
    ((CopyParentRead.proc zeroDig).script ()).run
      (CopyParentRead.oracle (copyEnter HP.m i) (fun z => (toDig 1, z + 1))
        (fun z => (copyComplete HP.m 3 i z).2)) 1 =
      (r.parentRewardDigit 3 1 i (fun _ _ => unitBitDigit 0) 1 0, 1) := by
  intro r i
  have he : copyEnter HP.m i 1 = (false, 1) := by
    simp [copyEnter, i, Nat.mod_eq_of_lt (by omega : 1 < HP.m + 1)]
  simp [CopyParentRead.run_proc, CopyParentRead.digit, VecCallData.parentRewardDigit, he]

open Matrix.FourthRootHierarchyParams in
open Cslib.Probability Cslib.SignedDigitStream Cslib.StreamArithmetic in
-- A primary copy takes weight one even when the unused detector stream is nonzero.
example (σ : Environment 3 3) :
    (streamVal fun t =>
      (copyWeightedDigits true concreteParams.k (unitBitDigit 2) (fun _ => unitBitDigit 0) t).val) =
        (1 / 4 : ℝ) := by
  have h := copyWeightedDigits_value 0 σ 0 (fun _ _ _ => 1) (unitBitDigit 2)
    (fun _ => unitBitDigit 0) (U := 1) (v := 1 / 4)
    (by rw [one_mul, streamVal_unitBitDigit]; norm_num)
    (by rw [streamVal_unitBitDigit]; norm_num) (by simp)
  simpa [copyWeightFn] using h

open Cslib.SignedDigitStream Cslib.StreamArithmetic in
-- A missing correction port makes no contribution, even between nonzero operand streams.
example :
    (streamVal fun t =>
      (midpointRewardSumDigits 3 1 1 0 (fun _ => none)
        (fun _ => unitBitDigit 0) (fun _ => unitBitDigit 0) t).val) = 0 := by
  unfold midpointRewardSumDigits
  rw [streamVal_sumDigits _ (by decide)]
  · simp [streamVal, zeroDig]
  · simp [streamVal, zeroDig]

open Cslib.StreamArithmetic in
-- Four sources tie at the top word. Saturation preserves the second rank, and the sixth rank
-- is zero because the column contains only five sources.
example :
    let read (x : Fin 5) := if x = 0 then unitBitDigit 1 else unitBitDigit 0
    let count q := ((Finset.univ : Finset (Fin 5)).filter fun x => scoreWord (read x) 1 = q).card
    scoreBucketScan (fun q => min 2 (count q)) 2 2 = 2 ∧
      scoreBucketScan (fun q => min 6 (count q)) 2 6 = 0 := by decide

open Cslib.StreamArithmetic Turing.MultiTapeTM in
-- The scan crosses an empty bucket, consumes the word, and preserves the other register.
example :
    let b (q : ℕ) : Fin 3 := if q = 4 then 1 else if q = 2 then 2 else 0
    let count (state : ℕ × Bool) := (b state.1, state)
    (ScoreBucketProc.proc 2).RunsTo () (ScoreBucketProc.oracle 2 count)
      ((ScoreBucketProc.proc 2).start (), none) (99, true) (2, 0, true) := by
  intro b count
  exact ScoreBucketProc.runsTo 2 count b 99 true (fun _ _ _ => rfl)

open Cslib.StreamArithmetic Turing.MultiTapeTM in
-- The first two signed digits represent one half. At output place one the rounded word is one.
example :
    let read (j : ℕ) := if j = 0 then toDig 1 else if j = 1 then toDig (-1) else zeroDig
    let oracle (q : Option ℕ) (s : Bool) := (q.elim zeroDig (fun i => read (5 - i)), s)
    (scoreWordProc.script 1).run oracle true = (1, true) := by
  intro read oracle
  rw [run_scoreWordProc read 1 oracle true (fun _ _ => rfl) rfl]
  decide +revert

open ForwardTerminal.ContributionStack in
-- The second pass scans precision zero. A tied positive bucket fills rank two,
-- while rank three exhausts both scans and returns zero.
example :
    let bucket (k t q : ℕ) : Fin (k + 1) :=
      ⟨min k (if t = 1 ∧ q = 1 then 2 else 0), (min_le_left ..).trans_lt (Nat.lt_succ_self k)⟩
    let count (k : ℕ) (previous : Bool) (state : ℕ × Bool) :=
      (bucket k (if previous then 0 else 1) state.1, state)
    let expr : NumExpr RowOutputInput := .leaf .first
    let scored := ScoreStack.BucketRank.controller expr 2 3 2
    let tally (previous : Bool) (_ : ScoreStack.StackRequest expr 2 3) (live : ℕ × Bool) :
        ScoreStack.BucketRank.ScoredReply 2 3 × ℕ × Bool :=
      (count 2 previous live).map (fun n => .inl (.inl (some (.inl n.val)))) id
    scored.RunsTo false (ScoreStack.BucketRank.oracle 1 tally)
      (scored.start false, none) (99, true) (.inl (toDig 1), 0, true) ∧
    (ScoreBucketProc.rankProc 3).RunsTo false (ScoreBucketProc.rankOracle 1 (count 3))
      ((ScoreBucketProc.rankProc 3).start false, none) (99, true) (zeroDig, 0, true) := by
  intro bucket count expr scored tally
  have two : scoreBucketRankDigit (fun t q => (bucket 2 t q).val) 2 1 = toDig 1 := by
    decide +revert
  have three : scoreBucketRankDigit (fun t q => (bucket 3 t q).val) 3 1 = zeroDig := by
    decide +revert
  constructor
  · rw [← two]
    exact ScoreStack.BucketRank.controller_runsTo expr 2 3 2 1 (bucket 2) (count 2) 99 true
      (fun _ _ _ _ => rfl)
  · rw [← three]
    exact ScoreBucketProc.rankProc_runsTo (bucket 3) 1 (count 3) 99 true (fun _ _ _ _ => rfl)

open Cslib.StreamArithmetic.ScoreWordTour in
-- The same pending node reverses at the cursor that supplied its digit. A cursor with a
-- different digit rejects the edge and remains in place.
example :
    let read (cursor : Bool) (_ : ℕ) := toDig (if cursor then 1 else 0)
    reply 0 read (.pre (.pending 0 0 (toDig 1)) .read) (0, true) =
      (some (.inr (.suffix 0 0)), (0, true)) ∧
    reply 0 read (.pre (.pending 0 0 (toDig 1)) .read) (0, false) = (none, (0, false)) := by
  intro read
  have h : Legal 0 (.pending 0 0 (toDig 1)) := by norm_num [Legal, sumCount]
  rw [reply_reverse_read _ _ true h, reply_reverse_read _ _ false h]
  decide +revert

open Cslib.StreamArithmetic.ScoreWordTour in
-- Both clipping endpoints admit multiple distinct sums. Accepted candidates clear the
-- rounded word, and a rejected candidate retains it.
example :
    let read (_ : Bool) (_ : ℕ) := zeroDig
    reply 0 read (.pre .done (.sum 0)) (0, true) = (some (.inr (.suffix 5 0)), (0, true)) ∧
    reply 0 read (.pre .done (.sum 180)) (0, true) = (some (.inr (.suffix 5 180)), (0, true)) ∧
    reply 0 read (.pre .done (.sum 202)) (1, true) = (some (.inr (.suffix 5 202)), (0, true)) ∧
    reply 0 read (.pre .done (.sum 250)) (1, true) = (some (.inr (.suffix 5 250)), (0, true)) ∧
    reply 0 read (.pre .done (.sum 180)) (1, true) = (none, (1, true)) := by
  intro read
  norm_num [reply_reverse_finish, sumCount, ScoreSuffix.finish]

open Cslib.StreamArithmetic.ScoreWordTour in
-- A halt is reached from the empty suffix of its actual cursor at the rounded word only.
example :
    let read (cursor : Bool) (_ : ℕ) := toDig (if cursor then 1 else 0)
    ((0, true), Node.suffix 0 0) ∈ (tour 0 read).marks false 12 ((1, true), .done) ∧
    ((0, true), Node.suffix 0 0) ∉ (tour 0 read).marks false 12 ((0, true), .done) ∧
    ((0, false), Node.suffix 0 0) ∉ (tour 0 read).marks false 12 ((1, true), .done) := by
  intro read
  rw [mem_marks_done 0 read 1 true false, mem_marks_done 0 read 0 true false,
    mem_marks_done 0 read 1 true false]
  decide +revert

open Cslib.StreamArithmetic.ScoreWordTour in
-- The native tally returns the mark at its rounded halt, zero at an isolated halt,
-- and leaves both shared registers in place in both cases.
example :
    let read (cursor : Bool) (_ : ℕ) := toDig (if cursor then 1 else 0)
    let p := ControlParams.ofPlace 0 1
    rawProc.RunsTo p (reply 0 read) (rawProc.start p, none) (1, true)
      (some (.inl 1), (1, true)) ∧
    rawProc.RunsTo p (reply 0 read) (rawProc.start p, none) (0, true)
      (some (.inl 0), (0, true)) := by
  intro read p
  have hw : scoreWord (read true) 0 = 1 := by decide +revert
  exact ⟨by simpa [hw] using rawProc_runsTo_tally 0 1 read 1 true,
    by simpa [hw] using rawProc_runsTo_tally 0 1 read 0 true⟩

open Cslib.StreamArithmetic Turing.MultiTapeTM in
-- A correction port can reach a midpoint that rejects the reward read. The return
-- port still restores the original cursor, even when the unused read would move it.
example :
    let a : VecCallData := ⟨⟨1, 0, [], 3, .reward⟩, 7,
      fun j => (fun _ => if j = 2 then 2 else 0, fun _ => 0)⟩
    let child := a.correctionCall 3 3 (0 : Fin 4) 0
    let forward (s : ℕ) : Option (Fin 1 × ℕ) := some (0, s - 1)
    let backward (_ : Fin 1) (s : ℕ) := s + 1
    ((ProductVisit.proc 1 zeroDig).script ()).run
      (ProductVisit.oracle (fun _ => true) forward (child.acceptsMidpoint 3)
        (fun s => (toDig 1, s + 4)) backward) 1 = (zeroDig, 1) := by
  intro a child forward backward
  have hn : child.acceptsMidpoint 3 0 = false := by decide
  rw [ProductVisit.run_proc]
  simp [forward, hn, backward]

-- At the zero-length word the two signs read adjacent budgets. The word range
-- and the difference range are both exclusive.
example :
    let a : VecCallData := ⟨⟨0, 0, [], 1, .reward⟩, 8, env⟩
    let q : VecWalkTerm := ⟨0, 0, true⟩
    ((q.visit a 3 3 0 2 0).map VecCallData.clock = some 6) ∧
      ((({ q with positive := false }).visit a 3 3 0 2 0).map VecCallData.clock = some 5) ∧
      (({ q with word := 1 }).visit a 3 3 0 2 0).isNone ∧
      (({ q with difference := 2 }).visit a 3 3 0 2 0).isNone := by decide


open Cslib.StreamArithmetic in
-- Four walk steps delay the first possible read by 32 places. A negative term
-- on the zero-step walk negates the earlier digit.
example :
    let a : VecCallData := ⟨⟨0, 0, [], 1, .reward⟩, 8, env⟩
    let q : VecWalkTerm := ⟨0, 0, false⟩
    (q.digitRequest a 3 3 1 2 0 31).isNone ∧
      (q.digitPlan a.clock 1 2 31).isNone ∧
      (q.digitPlan a.clock 1 2 32).map
        (fun p => (p.walk.clock, p.walk.word.length, p.place)) = some (5, 4, 0) ∧
      (q.digit a 3 3 0 2 0 (fun _ => unitBitDigit 0) 0).val = -1 := by
  decide

-- The ordinal after the last positive term of one line starts the next line.
example :
    (VecPrefixSlot.decode 2 3 11).line = 0 ∧
    (VecPrefixSlot.decode 2 3 11).term.difference = 1 ∧
    (VecPrefixSlot.decode 2 3 11).term.word = 2 ∧
    (VecPrefixSlot.decode 2 3 11).term.positive = true ∧
    (VecPrefixSlot.decode 2 3 12).line = 1 ∧
    (VecPrefixSlot.decode 2 3 12).term.difference = 0 ∧
    (VecPrefixSlot.decode 2 3 12).term.word = 0 ∧
    (VecPrefixSlot.decode 2 3 12).term.positive = false := by
  decide


-- The zero-stage reward returns zero at budget zero and reads the base otherwise.
example :
    (⟨0, 0, [], 0, .reward⟩ : VecTaskData).estimateRequest 4 100 0 7 = none ∧
    (⟨0, 0, [], 0, .reward⟩ : VecTaskData).estimateRequest 4 100 1 7 = some (false, 7) ∧
    (⟨0, 0, [], 0, .detector 0⟩ : VecTaskData).estimateRequest 4 100 1 7 = none := by
  decide


-- The first midpoint line follows the last parent line with no gap.
example :
    VecKind.reward.lineAt 2 2 = (false, 2) ∧
    VecKind.reward.lineAt 2 3 = (true, 0) := by
  decide


-- At the delay boundary the aligned stream starts with digit zero of the group.
example :
    vecPrefixGroupPlace 1 2 1 1 = none ∧
    vecPrefixGroupPlace 1 2 1 2 = some 0 := by
  decide

open Cslib.SignedDigitStream Cslib.StreamArithmetic in
-- Both saturated branches are visible at the leading digit.
example :
    (vectorClampDigit (fun t => if t = 0 then toDig (-1) else zeroDig) 2 0).val = 0 ∧
    (vectorClampDigit (fun t => if t = 0 then toDig 1 else zeroDig) 2 0).val = 1 := by
  decide


-- Relative operand zero reaches the aligned group, and one reaches the preceding sum.
example :
    (vecPrefixTarget 1 2 0 (some (0, 2))).isNone = true ∧
    (vecPrefixTarget 1 2 2 (some (0, 1))).isNone = true ∧
    (vecPrefixTarget 1 2 2 (some (0, 2))).map
      (Sum.elim (fun q => (q.slack, q.place)) (fun _ => (0, 0))) = some (1, 0) ∧
    (vecPrefixTarget 1 2 2 (some (1, 7))).map
      (Sum.elim (fun _ => (0, 0)) (fun q => (q.count, q.place))) = some (1, 7) := by
  decide

-- Both directions reconstruct the place from the waiting procedure's digit.
example :
    IndexedDigitOffset.decodeRequest 100 (some ⟨37, true, 5⟩) = some (37, 105) ∧
    IndexedDigitOffset.decodeRequest 100 (some ⟨37, false, 4⟩) = some (37, 96) := by
  decide

open Cslib.SignedDigitStream Cslib.StreamArithmetic Turing.MultiTapeTM in
-- A rejected cursor test skips the digit callback, which would change the state.
example (accept : Bool) :
    let oracle : VectorOperandRequest → ℕ → Dig × ℕ
      | .check, s => ((if accept then toDig 1 else zeroDig), s)
      | .digit, s => (toDig 1, s + 1)
      | .resume, s => (zeroDig, s)
    ((vectorOperandProc.script false).run oracle 7).2 = if accept then 8 else 7 := by
  intro oracle
  rw [run_vectorOperandProc false accept oracle 7 rfl rfl]
  cases accept <;> rfl

-- One relative place is before the first digit of the walk, and the next is admitted.
example :
    (vectorOperandPlan 8 1 2 32 (some ⟨0, false, 1⟩)).isNone ∧
      (vectorOperandPlan 8 1 2 32 (some ⟨0, true, 0⟩)).map
        (fun p => (p.line, p.positive, p.digit.place)) = some (0, false, 0) := by
  decide

open Turing.MultiTapeTM in
-- A waiting prefix request changes the count and place before the group applies its delay.
example :
    let init (_ : Unit) : VectorPrefixContext := ⟨2, 2, 5, true, ⟨.prefixSum, none⟩, none⟩
    let previous : VectorPrefixRequest := ⟨.prefixSum, some ⟨1, false, 2⟩⟩
    let group : VectorPrefixRequest := ⟨.group, some ⟨0, true, 0⟩⟩
    let ctx := ProcSystem.reconstruct init (VectorPrefixContext.step 1)
      ((group, [(previous, ())]), ())
    ctx.count = 1 ∧ ctx.place = 2 ∧ ctx.aligned = true := by
  decide

-- A group at a place before its delay remains disabled.
example :
    let p : VectorPrefixContext := ⟨2, 2, 1, true, ⟨.prefixSum, none⟩, none⟩
    let q : VectorPrefixRequest := ⟨.group, some ⟨0, true, 0⟩⟩
    (p.step 1 q).aligned = false := by
  decide

open Cslib.SignedDigitStream Cslib.StreamArithmetic in
-- A digit leaf uses the inherited operand, and an absent plan does not invoke the reader.
example :
    let v : VecCallData := ⟨⟨0, 0, [], 1, .reward⟩, 8, env⟩
    let group : VectorPrefixContext := ⟨8, 3, 32, true, ⟨.group, none⟩, none⟩
    let readDigit := fun (_ : VecGroupDigitCall) (s : ℕ) => (toDig 1, s + 1)
    let child (forward : Bool) (distance : ℕ) :=
      (group.step 1 ⟨.operand, some ⟨0, forward, distance⟩⟩).step 1 ⟨.digit, none⟩
    (child true 0).readLeaf v 3 3 1 0 readDigit 7 = (toDig 1, 8) ∧
      (child false 1).readLeaf v 3 3 1 0 readDigit 7 = (zeroDig, 7) := by
  decide

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  Cslib.SignedDigitStream Cslib.StreamArithmetic in
-- A detector line enters an earlier score row after the walk and line delays.
-- One digit before the line begins, the reader is skipped and the cursor stays put.
example :
    let vector : VecCallData := ⟨⟨1, 0, [], 1, .detector 2⟩, 8, env⟩
    let ctx (place : ℕ) : VectorPrefixContext :=
      ⟨8, 3, place, true, ⟨.digit, none⟩, some ⟨0, true, 0⟩⟩
    let read (place state : ℕ) := (toDig 1, state + place + 1)
    let route := DetectorRankCall.place (m := 3)
    let routeSpace := encDetectorRankCall_place_budget (budget_id
      (enc := encDetectorRankCall (m := 3)) (.refl _))
    let proc := VectorPrefixContext.detectorRankProc (eb := encDig) 1 2 route 0 zeroDig routeSpace
    let selected := (ctx 35).detectorRankAddress (m := 3) 1 2 vector 11
    selected.any (fun q => q.score.clock < 8 && (match q.score.task.kind with
      | .score i => i == 2
      | _ => false) && q.score.port == 0 && q.place == 1) = true ∧
      (proc.script (ctx 35, vector, 11)).run read 7 = (toDig 1, 9) ∧
      (proc.script (ctx 33, vector, 11)).run read 7 = (zeroDig, 7) := by
  intro vector ctx read route routeSpace proc selected
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · have eq := (proc.runsTo_raw (ctx 35, vector, 11) read 7).unique
      (VectorPrefixContext.detectorRankProc_runsTo 1 2 route 0 zeroDig routeSpace
        (ctx 35) vector 11 read 7)
    have hp : selected.map DetectorRankCall.place = some 1 := by decide +kernel
    obtain ⟨addr, found, place⟩ := Option.map_eq_some_iff.mp hp
    rw [eq, show (ctx 35).detectorRankAddress 1 2 vector 11 = some addr from found]
    simpa [route, place] using (show read 1 7 = (toDig 1, 9) from rfl)
  · have eq := (proc.runsTo_raw (ctx 33, vector, 11) read 7).unique
      (VectorPrefixContext.detectorRankProc_runsTo 1 2 route 0 zeroDig routeSpace
        (ctx 33) vector 11 read 7)
    have hn : ((ctx 33).detectorRankAddress (m := 3) 1 2 vector 11).isNone := by decide +kernel
    rw [eq, Option.isNone_iff_eq_none.mp hn]
    rfl

open ForwardTerminal SourceTour.GuardedMotion Stack.ActiveTrail Cslib.Probability in
-- A suspended detector frame gives ordinary row reads the rank's owner at either endpoint.
-- Removing the frame restores the caller's row.
example :
    let frame : Frame 11 4 1 := Classical.choice (Frame.nonempty (by decide))
    let σ : Environment 11 3 := fun _ => (0, frame)
    let owner : RowCallData 3 := ⟨⟨⟨0, 1, 1, 1, 1, [1], [2, 3]⟩,
      1, .score 0, false⟩, 9, ofEnv σ, 0⟩
    let row := Row.ofCall owner
    let parent : Context 3 := ⟨11, 27, some row⟩
    let ctx : VectorPrefixContext := ⟨8, 3, 35, true, ⟨.digit, none⟩, some ⟨0, true, 0⟩⟩
    let expr : NumExpr RowOutputInput := .leaf .first
    let invoke (stack : ForwardTerminal.Stack 3 0 1 2 0 0) :=
      ForwardTerminal.Invocation.reconstruct params 3 (fun (_ : Unit) => parent) (stack, ())
    ∀ terminal : Bool,
      let site : DetectorSite := ⟨terminal, 2⟩
      ∃ address,
        ctx.detectorRankAddress 1 2 (site.vector row.portCall) parent.modulus = some address ∧
        ∃ plan, ctx.operandPlan 1 = some plan ∧
          let saved := DetectorScope.ofWalk parent.rowBudget site plan.digit.walk
          detectorRankEntry expr 1 1 params.A 1 2 3 3 parent site ctx = none ∧
          (invoke (.row .enter, [(.detectorScope saved, none)])).context =
            {parent with row := some (Row.ofCall address.score)} ∧
          (Row.ofCall address.score).task.kind = .score 2 ∧
          (invoke (.row .enter, [])).context = parent := by
  intro frame σ owner row parent ctx expr invoke terminal site
  have present :
      (ctx.detectorRankAddress (m := 3) 1 2 (site.vector row.portCall) parent.modulus).isSome := by
    cases terminal <;> decide +kernel
  obtain ⟨address, found⟩ := Option.isSome_iff_exists.mp present
  have hi : site.index ≤ 3 := show 2 ≤ 3 by decide
  have waiting : ctx.clock ≤ (site.vector row.portCall).clock := by
    cases terminal <;> decide +kernel
  have slack : row.slack ≤ ctx.slack := by
    have finalGroup : row.slack = 1 := by
      change Cslib.RowCompression.dyadicSlack (groups 9) (groups 9 - 1) = 1
      decide +kernel
    rw [finalGroup]
    exact ctx.slack_pos
  have rank := RankTallyParams.replayDetector_of_walk 1 2 3 3 site
    (parent := parent) (r := row) rfl (by norm_num) hi ⟨σ, rfl⟩ waiting slack found
  obtain ⟨plan, hp, scope, _, _, _, _⟩ :=
    RankTallyParams.replayDetector_scope params 1 2 3 2 1 3 rank
  let opens (addr : DetectorRankCall 3) :=
    RankTallyParams.detectorOpen 3 params.A
      ⟨3, addr.place, {parent with row := some (Row.ofCall addr.score)}⟩
  have closed : ((ctx.detectorRankAddress 1 2 (site.vector row.portCall) parent.modulus).any
      opens) = false := by
    cases terminal <;> decide +kernel
  rw [found, Option.any_some] at closed
  change RankTallyParams.detectorOpen 3 params.A
    ⟨3, address.place, {parent with row := some (Row.ofCall address.score)}⟩ = false at closed
  have entry : detectorRankEntry expr 1 1 params.A 1 2 3 3 parent site ctx = none := by
    simp [detectorRankEntry, rank, closed]
  obtain ⟨score, scoreAt, scoreKind⟩ :=
    RankTallyParams.replayDetector_score_row 1 2 3 3 rank
  change some (Row.ofCall address.score) = some score at scoreAt
  obtain rfl := Option.some.inj scoreAt
  exact ⟨address, found, plan, hp, entry, scope, scoreKind, rfl⟩

open ForwardTerminal SourceTour.GuardedMotion Stack.ActiveTrail in
-- A closed score at the exact precision boundary opens with one more clock tick.
example :
    let task : RowTaskData 3 := ⟨⟨0, 1, 1, 1, 1, [], []⟩, 0, .score 2, false⟩
    let selected (clock : ℕ) : RankTallyParams 3 :=
      ⟨3, 1, ⟨11, 27, some (Row.ofCall ⟨task, clock, env, 0⟩)⟩⟩
    RankTallyParams.detectorOpen 3 1 (selected 448) = false ∧
      RankTallyParams.detectorOpen 3 1 (selected 449) = true := by
  decide +kernel

open ForwardTerminal SourceTour.GuardedMotion Stack.ActiveTrail in
-- A rank can only be replayed from the digit phase and its own vector clock.
example :
    let owner : RowCallData 3 := ⟨⟨⟨0, 1, 1, 1, 1, [], []⟩,
      1, .score 0, false⟩, 9, env, 0⟩
    let parent : Context 3 := ⟨11, 27, some (Row.ofCall owner)⟩
    let ctx : VectorPrefixContext := ⟨8, 3, 35, true, ⟨.digit, none⟩, some ⟨0, true, 0⟩⟩
    (RankTallyParams.replayDetector 1 2 3 3 parent ⟨true, 2⟩ {ctx with clock := 9}).isNone ∧
      (RankTallyParams.replayDetector 1 2 3 3 parent ⟨false, 2⟩
        {ctx with request := ⟨.check, none⟩}).isNone := by
  decide +kernel

open ForwardTerminal in
-- Replay rejects both an undersized drop and a drop beyond the parent clock.
example :
    let root : Context 3 := ⟨11, 27,
      some ⟨⟨⟨0, 1, 1, 1, 1, [], []⟩, 1, .score 0, false⟩, env, ⟨9, 0, 0⟩⟩⟩
    let scope : DetectorScope := ⟨⟨false, 2⟩, 5, []⟩
    let run (scope : DetectorScope) := root.step params 3 2 (.detectorScope scope : Request 1)
    (run scope).row.isNone ∧ (run {scope with clockDrop := 9}).row.isSome ∧
      (run {scope with clockDrop := 10}).row.isNone := by
  decide +kernel

open Cslib.SignedDigitStream Cslib.StreamArithmetic in
-- A rejected row makes no read, and a wide output reads only the row at the requested place.
example :
    let read : NarrowOutputInput → ℕ → ℕ → Dig × ℕ
      | .row, t, s => (toDig 1, s + t)
      | _, _, s => (zeroDig, s + 1)
    runRowEstimate none read 7 = (zeroDig, 7) ∧
      runRowEstimate (some (false, 3)) read 7 = (toDig 1, 10) := by
  simp [runRowEstimate, run_estimateBranchProc]

open Cslib.StreamArithmetic in
-- The second operand of a reciprocal uses the previous outer place, truncated at zero.
example :
    let expr : NumExpr Unit := .recip (.leaf ())
    let child : expr.ScheduledNode := ⟨.half (.leaf ()), by simp [expr, NumExpr.nodes]⟩
    let call (slot : Bool) : expr.OperandCall := ⟨child, slot, 2⟩
    let caller (t : ℕ) : NumCtx Unit := ⟨.main expr, t, 0⟩
    ((call false).context (caller 4)).outer = 4 ∧
      ((call true).context (caller 4)).outer = 3 ∧
      ((call true).context (caller 0)).outer = 0 := by
  exact ⟨rfl, rfl, rfl⟩

open Cslib.Catalytic in
-- An absent candidate rejects even if a catalytic visit would move the cursor.
example (cat : VertexCatState 1 1) :
    let oracle : CandidateEqRequest → ℕ × VertexCatState 1 1 →
        (Bool × ZMod 2) × ℕ × VertexCatState 1 1
      | .valid right, s => ((right, 0), s)
      | .visit _, (x, memory) => ((false, 0), (x + 1, memory))
      | .noop, s => ((false, 0), s)
    (candidateEqProc.script ()).run oracle (4, cat) = (false, (4, cat)) := by
  intro oracle
  exact run_candidateEqProc none (some 0) (represent := id) oracle 4 cat
    (by intro b; cases b <;> exact ⟨rfl, rfl⟩) (fun _ => rfl)
    (fun _ h => nomatch h) (by intro v h; cases h; decide) (fun _ _ h => nomatch h)

open ForwardTerminal Turing.MultiTapeTM in
-- A raw index counts only earlier retained entries. An invalid group never invokes the oracle.
example :
    let keep (i : ℕ) := i == 0 || i == 2
    let oracle : Option ℕ → ℕ → Bool × ℕ
      | some i, state => (keep i, state)
      | none, state => (false, state)
    let proc := descriptorKeptOrdinalProc 0 0 0 1
    (proc.script ⟨2, 0, 2⟩).run oracle 7 = (some 1, 7) ∧
      (proc.script ⟨2, 0, 1⟩).run oracle 7 = (none, 7) ∧
      (proc.script ⟨2, 2, 0⟩).run (fun _ state => (true, state + 1)) 7 = (none, 7) := by
  intro keep oracle proc
  have runs (i : ℕ) : (proc.script ⟨2, 0, i⟩).run oracle 7 =
      (if (⟨2, 0, i⟩ : KeptVisitInput).validCandidate 0 0 0 1
        then Proc.trueOrdinal keep i else none, 7) :=
    run_descriptorKeptOrdinalProc 0 0 0 1 _ oracle 7 keep rfl (fun _ _ => rfl)
  rw [runs 2, runs 1]
  constructor
  · decide
  · refine ⟨by decide, ?_⟩
    change ((descriptorKeptOrdinalProc 0 0 0 1).script ⟨2, 2, 0⟩).run _ 7 = _
    rw [descriptorKeptOrdinalProc, Proc.run_guard]
    rfl

open ForwardTerminal in
-- Group 1 retains the first group's selected endpoint through an old-list slot.
example :
    let keep (j c : ℕ) := if j = 0 then c == 2 else c == 0
    TerminalFrame.resolveKept 0 0 0 1 2 keep 1 0 = some ⟨1, 2⟩ ∧
      TerminalFrame.keptOrdinal 0 0 0 1 2 (fun j c => j == 0 && c == 2) 1 ⟨1, 2⟩ = none ∧
      TerminalFrame.keptOrdinal 0 0 0 1 2 keep 1 ⟨2, 2⟩ = none := by
  intro keep
  rw [TerminalFrame.resolveKept_eq_some_iff]
  decide

open ForwardTerminal Turing.MultiTapeTM in
-- The first inverse returns ordinal 1 for descriptor 2. The next group queries that ordinal
-- as a raw index and can reject it without moving the cursor.
example (retainAlias : Bool) :
    let query : KeptVisitInput := ⟨2, 1, 0⟩
    let keep (j c : ℕ) := c == 0 || (if j == 0 then c == 2 else retainAlias && c == 1)
    let oracle : Option TerminalFrame.OrdinalRequest → ℕ → Option ℕ × ℕ
      | none, state => (none, state)
      | some r, state => ((descriptorKeptOrdinalProc 0 0 0 1).script (r.replay query)).run
        (fun i s => (i.elim false (keep (query.producingGroup - r.lag)), s)) state
    ((TerminalFrame.ordinalProc 0 0 0 1).script (query, ⟨1, 2⟩)).run oracle 11 =
      (if retainAlias then some 1 else none, 11) := by
  intro query keep oracle
  rw [TerminalFrame.run_ordinalProc 0 0 0 1 query ⟨1, 2⟩ oracle 11 keep rfl]
  · cases retainAlias <;> decide
  · intro lag _ c
    let q := (⟨lag, c⟩ : TerminalFrame.OrdinalRequest).replay query
    let test (i : Option ℕ) (s : ℕ) := (i.elim false (keep q.producingGroup), s)
    change ((descriptorKeptOrdinalProc 0 0 0 1).script q).run test 11 = _
    rw [run_descriptorKeptOrdinalProc 0 0 0 1 q test 11 (keep q.producingGroup) rfl]
    · have hgroup : query.producingGroup - lag < groups query.budget :=
        (Nat.sub_le _ _).trans_lt (by decide : query.producingGroup < groups query.budget)
      simp [KeptVisitInput.validCandidate, hgroup, q, TerminalFrame.OrdinalRequest.replay]
    · exact fun _ _ => rfl

open ForwardTerminal in
-- A copy strips the source symbol before the terminal child and restores that same symbol.
-- A fabricated midpoint index and a source outside the partial block both reject.
example :
    let root : Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, 0⟩⟩⟩
    let record : SourceRecord 1 := ⟨⟨0, copyActionDescriptor.toNat 2 2⟩, none⟩
    let enter := enterSourceStack copyActionParams 3 2 root (fun _ _ => none)
    let back := recoverSourceStack copyActionParams 3 2 root (fun _ _ _ => none)
    enter [record] 5 = some 1 ∧ back [record] 1 = some 5 ∧
      back [{ record with incoming := some 0 }] 1 = none ∧
      record.terminal.directSourceMotion copyActionParams 3 2 root false 3 = (false, 3) := by
  decide

open ForwardTerminal Cslib.Complexity in
-- A native copy move enters and recovers the source through the same address.
-- Out-of-block cursors, fabricated product ports and malformed rows preserve the cursor.
private theorem copyAction_checkedLocalMotion {α : Type} {enc : α ↪ List Bool}
    (F : PairedTimeLayerFamily enc) (a : α) :
    let canonical : EnvData 3 := fun _ => (fun _ => 0, fun i => if i = 0 then 1 else 0)
    let root : Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, canonical, ⟨3, 0, 0⟩⟩⟩
    let o : ExactOrigin := ⟨[⟨0, copyActionDescriptor.toNat 2 2⟩], ⟨0, 0⟩⟩
    let outer := SourceTour.atSource (K := 3) o [none]
    let inner := SourceTour.atSource (K := 3) o []
    let move := SourceTour.checkedLocalMotion F a copyActionParams 3 2 44
    move root (.step outer) 5 = (some (.inr inner), 1) ∧
      move root (.pre inner (.entry none)) 1 = (some (.inr outer), 5) ∧
      move root (.pre inner (.entry none)) 3 = (none, 3) ∧
      move root (.pre inner (.entry (some 0))) 1 = (none, 1) ∧
      move { root with row := some ⟨copyActionTask, env, ⟨3, 0, 0⟩⟩ } (.step outer) 5 =
        (none, 5) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open ForwardTerminal in
-- A product records the lower move's incoming index, even when it differs from its
-- outgoing port. Recovery rejects a fabricated index and keeps the original descriptor.
example :
    let p : EstimatorParams := { params with walk := 0 }
    let τ : RowTaskData 3 := { storedBin with kind := .score 2 }
    let D : Desc 3 := { descriptor 3 0 0 with kind := .product, right := 1 }
    let root : Context 3 := ⟨11, p.roof, some ⟨τ, env, ⟨3, 0, 0⟩⟩⟩
    let record : SourceRecord 3 := ⟨⟨0, D.toNat 2 2⟩, some 2⟩
    let o : ExactOrigin := ⟨[record.terminal], ⟨0, 0⟩⟩
    let inner := SourceTour.atSource (K := 3) o []
    let outer := SourceTour.atSource o [some 2]
    let prepare := SourceTour.pairedRequest p 3 2 root
    let inspect (u : SourceTour.PairedAddress 3 × SourceTour.PairedReplay 3) :=
      (u.1.offset, u.1.forward, u.1.incoming.val, u.2.row.clock, u.2.row.port)
    let D' := { D with left := 1 }
    let o' : ExactOrigin := ⟨[⟨0, D'.toNat 2 2⟩], o.leaf⟩
    let left (r : RowCallData 3) (x : ℕ) :=
      if r.port = 0 ∧ x = 0 then some ((2 : Fin 3), 1) else none
    let right (r : RowCallData 3) (i : Fin 3) (y : ℕ) :=
      if r.port = 0 ∧ i = 2 ∧ y = 1 then some 0 else none
    enterSourceStack p 3 2 root left [record] 0 = some 1 ∧
      recoverSourceStack p 3 2 root right [record] 1 = some 0 ∧
      recoverSourceStack p 3 2 root right [{ record with incoming := some 0 }] 1 = none ∧
      (SourceTour.replayPaired p 3 2 root o 0).map (fun u => (u.row.clock, u.row.port)) =
        some (1, 0) ∧ (SourceTour.replayPaired p 3 2 root o 1).isNone = true ∧
      (prepare (.step outer)).map inspect = some (0, true, 2, 1, 0) ∧
      (prepare (.pre inner (.entry (some 2)))).map inspect = some (0, false, 2, 1, 0) ∧
      (prepare (.pre inner (.entry none))).isNone = true ∧
      (prepare (.pre outer (.entry (some 2)))).isNone = true ∧
      (SourceTour.replayPaired p 3 2 root o' 0).map (fun u => u.row.port) = some 1 ∧
      (SourceTour.pairedRequest (K := 1) p 3 2 root
        (.pre (SourceTour.atSource o' []) (.entry (some 0)))).isNone = true ∧
      record.terminal.pairedSourceCheck p 3 2 root 0 1 = true := by
  decide

open ForwardTerminal Cslib.Complexity in
-- A product source is marked at the original cursor, with the returned lower port
-- as the predecessor index. An unrelated port cannot create a second marked source.
-- Rollback of the paired entry also works when the exact-leaf field is out of range.
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α) :
    let p : EstimatorParams := { params with walk := 0 }
    let τ : RowTaskData 3 := { storedBin with kind := .score 2 }
    let D : Desc 3 := { descriptor 3 0 0 with kind := .product, right := 1 }
    let root : Context 3 := ⟨11, p.roof, some ⟨τ, env, ⟨3, 0, 0⟩⟩⟩
    let o : ExactOrigin := ⟨[⟨0, D.toNat 2 2⟩], ⟨7, 0⟩⟩
    let left (r : RowCallData 3) (x : ℕ) :=
      if r.port = 0 ∧ x = 0 then some ((2 : Fin 3), 1) else none
    let back (r : RowCallData 3) (i : Fin 3) (y : ℕ) :=
      if r.port = 0 ∧ i = 2 ∧ y = 1 then some 0 else none
    let t := SourceTour.graph p 3 2 root left back F a
    let inner := SourceTour.atSource (K := 3) o []
    let outer := SourceTour.atSource o [some 2]
    let reply := SourceTour.oracle p 3 2 root left back F a
    t.pre (1, inner) (.entry (some 2)) = some (0, outer) ∧
      t.pre (1, inner) (.entry (some 0)) = none ∧
      t.step (0, outer) = some (1, inner) ∧
      t.idx outer = .entry (some 2) ∧ t.mark outer = true ∧ t.mark inner = false ∧
      reply (.pre inner (.entry (some 2))) 1 = (some (.inr outer), 0) ∧
      reply (.pre inner (.entry (some 0))) 1 = (none, 1) ∧
      ¬ SourceTour.Legal p 3 2 F.dIn root inner := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
    change ¬ TerminalTour.Legal _ 3 2 F.dIn _ (.source _)
    rw [TerminalTour.legal_source_iff_validCompletion]
    decide⟩

open ForwardTerminal Turing.MultiTapeTM in
-- The wrong incoming port lands at source 2 with outgoing port 1. Undoing with that
-- port restores vertex 1, whereas the requested port 0 would land at vertex 2.
example :
    let p : EstimatorParams := { params with walk := 0 }
    let τ : RowTaskData 3 := { storedBin with kind := .score 2 }
    let D : Desc 3 := { descriptor 3 0 0 with kind := .product, right := 1 }
    let root : Context 3 := ⟨11, p.roof, some ⟨τ, env, ⟨3, 0, 0⟩⟩⟩
    let o : ExactOrigin := ⟨[⟨0, D.toNat 2 2⟩], ⟨0, 0⟩⟩
    let move (forward : Bool) (i : Fin 3) (x : ℕ) : Option (Fin 3 × ℕ) :=
      if forward then
        if i = 0 ∧ x = 0 then some (2, 1)
        else if i = 1 ∧ x = 2 then some (1, 1)
        else if i = 0 ∧ x = 2 then some (0, 2) else none
      else
        if i = 2 ∧ x = 1 then some (0, 0)
        else if i = 1 ∧ x = 1 then some (1, 2)
        else if i = 0 ∧ x = 2 then some (0, 2) else none
    ∃ M : PairedRowMotion 3 3, (∀ row, M.move row = move) ∧
      let k := ProductVisit.optionalMatchingProc 3
      let ready q := SourceTour.pairedRequest p 3 2 root q
      let program q := SourceTour.pairedParameters (ready q)
      let execute q x := ((k.script ((program q).map SourceTour.PairedParameters.expected)).run
        (SourceTour.pairedReply p 3 2 M (ready q)) x)
      let backward (i : Fin 3) : SourceTour.Query 3 :=
        .pre (SourceTour.atSource o []) (.entry (some i))
      let outward : SourceTour.Query 3 := .step (SourceTour.atSource o [some 2])
      let inspect (child : SourceTour.PairedChild 3 3) :=
        (child.context.query.map (fun q => (q.budget, q.producingGroup, q.ordinal)),
          child.context.modulus, child.context.roof, child.forward, child.port.val)
      execute outward 0 = (true, 1) ∧ execute (backward 2) 1 = (true, 0) ∧
        execute (backward 1) 1 = (false, 1) ∧ execute .nop 1 = (false, 1) ∧
        (k.script none).run (fun _ x => (.inr (.inl true), x + 1)) 1 = (false, 1) ∧
        (SourceTour.pairedChild (program (backward 1)) .left).map inspect =
          some (some (1, 0, 0), 11, root.roof, false, 1) ∧
        (SourceTour.pairedChild (program (backward 1)) (.undo 1)).map inspect =
          some (some (1, 0, 0), 11, root.roof, true, 1) ∧
        let row : RowCallData 3 := ⟨τ, 1, env, 0⟩
        M.productReply row none 0 = (.inl 2, 1) ∧
          M.productReply row (some 2) 1 = (.inr (.inl false), 0) ∧
          M.productReply row (some 1) 1 = (.inr (.inl false), 1) := by
  intro p τ D root o move
  let M : PairedRowMotion 3 3 := ⟨fun _ => move, by
    intro _ b i j x y
    cases b <;> fin_cases i <;> fin_cases j <;> simp [move, Fin.isValue]
    all_goals grind⟩
  exact ⟨M, fun _ => rfl, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

open ForwardTerminal Cslib.Probability in
-- Two product descents reduce the clock from seven to three and then to one.
-- Replaying an entered outer record follows its right child, where the second product rejects.
-- The retained ordinal uses the replayed owner and the live cursor.
example :
    let p : EstimatorParams := { params with walk := 0 }
    let hdim : 1 ≤ 4 := by decide
    let frame : Frame 11 4 1 :=
      ⟨Pi.basisFun (ZMod 11) (Fin 4) ∘ Fin.castLE hdim,
        (Pi.basisFun (ZMod 11) (Fin 4)).linearIndependent.comp _ (Fin.castLE_injective hdim)⟩
    let σ : Environment 11 3 := fun _ => (0, frame)
    let task : RowTaskData 3 := { storedBin with kind := .score 2 }
    let r : Row 3 := ⟨task, ofEnv σ, ⟨7, 0, 0⟩⟩
    let root : Context 3 := ⟨11, p.roof, some r⟩
    let hen : root.ValidEnvironment := ⟨by decide, by
      intro row hr
      obtain rfl := Option.some.inj (Option.mem_def.mp hr)
      exact ⟨σ, rfl⟩⟩
    let hg : root.ValidGroup := by
      intro row hr
      obtain rfl := Option.some.inj (Option.mem_def.mp hr)
      decide
    let hk : ∀ row ∈ root.row, row.task.kind.depth 3 ≤ 44 := by
      intro row hr
      obtain rfl := Option.some.inj (Option.mem_def.mp hr)
      decide
    let D : Desc 3 := { descriptor 3 0 0 with kind := .product, right := 1 }
    let outer : ExactOrigin := ⟨[⟨0, ({ D with offset := 4 }).toNat 2 4⟩], ⟨0, 0⟩⟩
    let inner : ExactOrigin := ⟨[⟨1, D.toNat 2 2⟩], ⟨0, 0⟩⟩
    let q : SourceTour.Query 3 := .step (SourceTour.atSource outer [some 2])
    let q' : SourceTour.Query 3 := .step (SourceTour.atSource inner [some 2])
    let replay := SourceTour.PairedStack.replayContext p 3 2 44 (by decide) (by decide)
      root hen hg hk
    let clock trace := ((replay trace).bind (·.1.query)).map KeptVisitInput.budget
    let one : List (SourceTour.PairedStack.Request 3) := [.inr .left, .inl q]
    let two : List (SourceTour.PairedStack.Request 3) := [.inr .left, .inl q']
    let innerEntry : SourceTour.Query 3 := SourceTour.scopedEntryQuery
      ⟨1, D.toNat 2 2⟩ outer.stack (some 2)
    let owner := TerminalFrame.replay p 3 2 root outer.stack
    let right := owner.bind Context.row
    let keep (c : Context 3) (x _group i : ℕ) :=
      (c.query.any fun q => q.budget == 3) && x == 5 && i == 0
    let ordinal := SourceTour.scopedKeptOrdinal p.walk 3 2 keep
    let earlier : TerminalFrame := ⟨groups 3 - 1, 0⟩
    let rightBin := right.any fun r => match r.task.kind with
      | .bin => r.query.budget == 3
      | _ => false
    rightBin = true ∧
      clock one = some 3 ∧ clock two = none ∧ clock (two ++ one) = some 1 ∧
      clock [.inr .left, .inl innerEntry] = none ∧
      (replay [.inr .source, .inl q]).isNone = true ∧
      (replay [.inl q, .inl q]).isNone = true ∧
      ordinal root ⟨0, 0⟩ 5 = none ∧
      owner.bind (fun c => ordinal c earlier 5) = some 0 ∧
      owner.bind (fun c => ordinal c earlier 4) = none ∧
      owner.bind (fun c => ordinal c ⟨7, 0⟩ 5) = none := by
  decide +kernel

open ForwardTerminal Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInSpace in
-- A backward lookup at an isolated terminal rejects even the first port and keeps the cursor.
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α) :
    let root : Context 3 := ⟨11, 0, none⟩
    let moves : PairedRowMotion 3 1 := ⟨fun _ _ _ _ => none, by intros; simp⟩
    ∃ k : RawProc encUnit (SourceTour.encQuery 1) (SourceTour.encAnswer 1) (SourceTour.encAnswer 1),
      k.RunsTo () (SourceTour.oracle copyActionParams 0 2 root moves.left moves.back F a)
        (k.start (), none) 2 (none, 2) := by
  intro root moves
  let init : Unit → Context 3 := fun _ => root
  let start : Unit → Tour.Frame (SourceTour.Node 1) (SourceTour.Candidate 1) :=
    fun _ => ⟨.chk true, 1, 0, .motion (.complete []), .enter⟩
  have h := SourceTour.raw_backward (encPar := encUnit) copyActionParams 0 2 1 20
    init (fun _ => 0) start (budget_const root) (budget_const 0) (budget_const (start ()))
    (by decide) (by decide) (fun _ => ⟨by decide, by simp [init, root]⟩)
    (fun _ => by simp [Context.ValidGroup, init, root]) (fun _ => by simp [init, root])
    F a (fun _ => moves) () 2 0 (by decide) rfl
  exact ⟨_, h⟩

open ForwardTerminal Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInSpace in
-- A scored tally at an isolated terminal returns zero without clearing the queried word.
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α) :
    let root : Context 3 := ⟨11, 0, none⟩
    let moves : PairedRowMotion 3 1 := ⟨fun _ _ _ _ => none, by intros; simp⟩
    let motion := SourceTour.graph copyActionParams 0 2 root moves.left moves.back F a
    let oracle := SourceTour.oracle copyActionParams 0 2 root moves.left moves.back F a
    ∃ k : RawProc encUnit (SourceTour.encScoredQuery 1) (SourceTour.encScoredAnswer 1)
        (SourceTour.encScoredAnswer 1),
      k.RunsTo () (ScoreTerminalTour.reply motion 0 (fun _ _ _ => zeroDig) oracle)
        (k.start (), none) (1, 2) (some (.inl 0), (1, 2)) := by
  intro root moves motion oracle
  let init : Unit → Context 3 := fun _ => root
  have h := SourceTour.scoredTally_runsTo (encPar := encUnit) F a copyActionParams 0 2 1 20
    init (fun _ => moves) (fun _ _ _ _ => zeroDig) (fun _ => 0) (fun _ => 3)
    (budget_const root) (budget_const 0) (.const 0 _) (budget_const 3)
    (by decide) (by decide) (fun _ => ⟨by decide, by simp [init, root]⟩)
    (fun _ => by simp [Context.ValidGroup, init, root]) (fun _ => by simp [init, root]) () 1 2
  exact ⟨_, h⟩

open ForwardTerminal Turing.MultiTapeTM in
-- On the same recovered token path, the retained outer descriptor has ordinal zero and
-- the competing descriptor has no ordinal. An incomplete path has no ordinal either.
example :
    let kept : ExactOrigin := ⟨[⟨0, 9⟩, ⟨1, 0⟩], ⟨0, 4⟩⟩
    let competing : ExactOrigin := ⟨[⟨0, 9⟩, ⟨1, 1⟩], ⟨0, 4⟩⟩
    let full : List (Option (Fin 3)) := [some 1, some 2]
    let q : KeptVisitInput := ⟨7, 1, 0⟩
    let proc := SourceTour.retainedSourceProc 3 2 3 2 3
    let test (i : Option ℕ) (s : ℕ) := (i.elim false (· == 0), s)
    let oracle (r : Option TerminalFrame.OrdinalRequest) (s : ℕ) :=
      r.elim (none, s) fun r =>
        ((descriptorKeptOrdinalProc 3 2 3 2).script (r.replay q)).run test s
    (proc.script (q, SourceTour.atSource kept full)).run oracle 11 = (some 0, 11) ∧
      (proc.script (q, SourceTour.atSource competing full)).run oracle 11 = (none, 11) ∧
      (proc.script (q, SourceTour.atSource kept [some 1])).run oracle 11 = (none, 11) := by
  intro kept competing full q proc test oracle
  have runs (k : SourceTour.Node 3) : (proc.script (q, k)).run oracle 11 =
      (SourceTour.retainedOrdinal 3 2 3 2 q k (fun _ i => i == 0), 11) :=
    SourceTour.run_retainedSourceProc 3 2 3 2 q k 11 (fun _ i => i == 0)
      (fun _ => test) (fun _ => rfl) (fun _ _ _ => rfl)
  rw [runs, runs, runs]
  decide

open ForwardTerminal Turing.MultiTapeTM Cslib.SignedDigitStream in
-- A recovered retained ordinal reads the supplied score at a positive exposure margin.
-- The same ordinal returns zero when the exposure fails, despite the nonzero score callback.
example :
    let origin : ExactOrigin := ⟨[⟨0, 9⟩, ⟨1, 0⟩], ⟨0, 4⟩⟩
    let k := SourceTour.atSource (K := 3) origin [some 1, some 2]
    let q : KeptVisitInput := ⟨7, 1, 0⟩
    let proc := SourceTour.retainedScoreProc 3 2 3 2 3 .auxiliary 1 0 0
    let retention (_ : TerminalFrame.OrdinalRequest) (i : Option ℕ) (s : ℕ) :=
      (i.elim false (· == 0), s)
    let operand (admit : Bool) (_ : ℕ) (r : Option (Bool × ℕ)) (s : ℕ) :=
      (r.elim zeroDig (fun (isRank, _) => if admit && !isRank then toDig 1 else zeroDig), s)
    let score (_ s : ℕ) := (toDig 2, s)
    let run (admit : Bool) := (proc.script (q, k)).run
      (SourceTour.retainedScoreOracle 3 2 3 2 q retention (operand admit) score) 11
    run true = (toDig 2, 11) ∧ run false = (zeroDig, 11) := by
  intro origin k q proc retention operand score run
  have hord : SourceTour.retainedOrdinal 3 2 3 2 q k (fun _ i => i == 0) = some 0 := by
    decide
  have hv : (toDig 1).val = 1 := by decide
  have hz : zeroDig.val = 0 := by decide
  have hcap : 0 < NormalizedMoments.compatibleCapacity 3 1 0 := by
    unfold NormalizedMoments.compatibleCapacity
    positivity
  have runs (admit : Bool) := SourceTour.run_retainedScoreProc 3 2 3 2 q k
    RowAccessClass.auxiliary (θ := 1) (by norm_num) 0 0 11 (fun _ i => i == 0)
    retention (operand admit) score (fun _ isRank _ =>
      if admit && !isRank then toDig 1 else zeroDig) (fun _ => toDig 2)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl)
  constructor
  · rw [show run true = _ from runs true]
    norm_num [hord, streamPrefix_zero, RowAccessClass.Admits, RowAccessClass.entryThreshold,
      RowAccessClass.rankThreshold, hcap, hv, hz]
  · rw [show run false = _ from runs false]
    norm_num [hord, streamPrefix_zero, RowAccessClass.Admits, RowAccessClass.entryThreshold,
      RowAccessClass.rankThreshold, hcap, hz]

open ForwardTerminal Turing.MultiTapeTM Cslib.SignedDigitStream in
-- The path has four ports and the row capacity is three. A recovered entry with
-- zero first coordinate is rejected by both routes even when a score digit is supplied.
example :
    let origin : ExactOrigin := ⟨[⟨0, 9⟩, ⟨1, 0⟩], ⟨0, 4⟩⟩
    let k := SourceTour.atSource (K := 4) origin [some 1, some 2]
    let q : KeptVisitInput := ⟨7, 1, 0⟩
    let x : RetentionInputDigits Unit := ⟨fun _ _ _ => zeroDig, fun _ => zeroDig⟩
    let pos : ℕ → Option Unit := fun i => if i = 0 then some () else none
    let retention (_ : TerminalFrame.OrdinalRequest) (i : Option ℕ) (s : ℕ) :=
      (i.elim false (· == 0), s)
    let rowOracle :
        ContributionStack.OrdinalStack.Request 3 → ℕ →
          ContributionStack.OrdinalStack.Reply 3 × ℕ
      | .inr (.inl r), s =>
        (TerminalFrame.ordinalRetentionReply 3 2 3 2 q retention r s).map
          (fun answer => .inr (.inl answer)) id
      | .inr (.inr (.inr (.inr (.inl (.finalRank false), call)))), s =>
        let digit := x.finalRankDigits pos 3 (NormalizedMoments.compatibleCapacity 3 1 0) call.place
        (.inr (.inr (.inr digit)), s)
      | _, s => (.inr (.inr (.inr zeroDig)), s)
    let oracle :
        SourceTour.RoutedScoreRequest 3 → ℕ → ContributionStack.OrdinalStack.Reply 3 × ℕ
      | .inl r, s => rowOracle r s
      | .inr _, s => (.inr (.inr (.inr (toDig 2))), s)
    let proc := SourceTour.routedRetainedScoreProc 3 2 3 2 4 .auxiliary 1 0 0
    let exposure := SourceTour.GuardedMotion.outerExposureProc 3 2 3 2 4 .auxiliary 1 0 0
    let root : Context 3 := ⟨11, 0, some ⟨storedBin, env, q⟩⟩
    let input := (root, SourceTour.Query.step k)
    proc.raw.RunsTo (q, k) oracle (proc.start (q, k), none) 11 (zeroDig, 11) ∧
      exposure.raw.RunsTo input rowOracle (exposure.start input, none) 11 (false, 11) := by
  intro origin k q x pos retention rowOracle oracle proc exposure root input
  have hord : SourceTour.retainedOrdinal 3 2 3 2 q k (fun _ i => i == 0) = some 0 := by
    decide
  have hcap : 0 < NormalizedMoments.compatibleCapacity 3 1 0 := by
    unfold NormalizedMoments.compatibleCapacity
    positivity
  have h := SourceTour.routedRetainedScoreProc_runsTo 3 2 3 2 q k .auxiliary (θ := 1)
    (by norm_num) 0 0 11 (fun _ i => i == 0) x pos (fun _ => toDig 2) oracle
    (fun _ => rfl) rfl (fun i _ _ _ => by
      by_cases hi : i = 0 <;> simp [oracle, rowOracle, ContributionStack.clampedReadRoute,
        RetentionInputDigits.firstRankOperand, pos, x, hi]) (fun _ _ => rfl) (fun _ _ => rfl)
  have hz : zeroDig.val = 0 := by decide
  norm_num [hord, hcap, RetentionInputDigits.firstRankOperand, pos, x, streamPrefix_zero,
    RowAccessClass.Admits, RowAccessClass.entryThreshold, hz] at h
  have hb := SourceTour.routedRetainedExposureProc_runsTo 3 2 3 2 q k .auxiliary (θ := 1)
    (by norm_num) 0 0 11 (fun _ i => i == 0) x pos rowOracle
    (fun _ => rfl) rfl (fun i _ _ _ => by
      by_cases hi : i = 0 <;> simp [rowOracle, ContributionStack.clampedReadRoute,
        RetentionInputDigits.firstRankOperand, pos, x, hi]) (fun _ _ => rfl)
  norm_num [SourceTour.retainedExposure, hord, hcap, RetentionInputDigits.firstRankOperand, pos, x,
    streamPrefix_zero, RowAccessClass.Admits, RowAccessClass.entryThreshold, hz] at hb
  exact ⟨h, SourceTour.GuardedMotion.outerExposureProc_runsTo 2 3 2 .auxiliary 1 0 0
    root (.step k) q k rfl rfl rowOracle 11 false hb⟩

open ForwardTerminal Turing.MultiTapeTM in
-- The reverse guard sees source 4, while a direct check at target 7 would fail.
-- Rejection undoes the tentative predecessor and keeps the catalytic bit.
example :
    let source : SourceTour.Node 3 := .motion (.source ⟨[], ⟨0, 0⟩⟩)
    let oracle (admit : Bool) : SourceTour.GuardedMotion.Request → ℕ × Bool →
        (Bool ⊕ SourceTour.Answer 3) × (ℕ × Bool)
      | .guard, s => (.inl (admit && s.1 == 4), s)
      | .move, s => (.inr (some (.inr source)), (4, s.2))
      | .undo, s => (.inr none, (7, s.2))
    let proc := SourceTour.GuardedMotion.controller 3
    let plan := (false, some source)
    proc.RunsTo plan (oracle true) (proc.start plan, none) (7, true)
        (some (.inr source), (4, true)) ∧
      proc.RunsTo plan (oracle false) (proc.start plan, none) (7, true) (none, (7, true)) := by
  intro source oracle proc plan
  exact ⟨SourceTour.GuardedMotion.runsTo_predecessor (oracle true) source (7, true) (4, true)
      true rfl rfl rfl,
    SourceTour.GuardedMotion.runsTo_predecessor (oracle false) source (7, true) (4, true)
      false rfl rfl rfl⟩

open ForwardTerminal SourceTour.GuardedMotion in
-- A reverse arrival query uses the outer exposure tag at its reconstructed source.
-- An incomplete history uses the child guard, and a forward query has no undo route.
example :
    let origin : ExactOrigin := ⟨[], ⟨0, 0⟩⟩
    let source := SourceTour.atSource (K := 3) origin []
    let inner := SourceTour.atSource (K := 3) { origin with stack := [⟨0, 0⟩] } []
    let reverse : SourceTour.Query 3 := .pre (.motion (.arrived origin 0)) (.motion .source)
    Stack.routeCallback reverse .guard = .exposure ∧
      Stack.routeCallback (.step inner) .guard = .guard ∧
      Stack.callbackQuery reverse .localUndo = some (.step source) ∧
      Stack.callbackQuery (.step source) .localUndo = none :=
  ⟨rfl, rfl, rfl, rfl⟩

open ForwardTerminal in
-- A raw history through the requested child keeps its inner representative. The same
-- frame at another cursor, or one resolving to another ordinal, fails the check.
example :
    let p : EstimatorParams := { params with walk := 0 }
    let τ : RowTaskData 3 := { storedBin with kind := .score 2 }
    let root : Context 3 := ⟨11, p.roof, some ⟨τ, env, ⟨7, 0, 0⟩⟩⟩
    let D : Desc 3 := { descriptor 3 0 0 with kind := .product }
    let outer : TerminalFrame := ⟨0, ({ D with offset := 4, right := 1 }).toNat 2 4⟩
    let inner : TerminalFrame := ⟨1, D.toNat 2 2⟩
    let o : ExactOrigin := ⟨[inner, outer], ⟨0, 0⟩⟩
    let recovered := SourceTour.atSource (K := 3) o [some 2]
    let read (retained : ℕ) (c : Context 3) (f : TerminalFrame) (x : ℕ) :=
      if c.query.map KeptVisitInput.budget = some 3 ∧ f = inner ∧ x = 0
      then some retained else none
    let check retained := SourceTour.matchesChild p 3 2 root (read retained)
    let address (k : SourceTour.Node 3) :=
      (SourceTour.childOrdinalCheck p 3 2 root k).elim (fun _ => none)
        fun (f, c) => c.query.map fun q => (f, q.budget, q.ordinal)
    let scope := SourceTour.childOrdinalScope recovered
    let waiting := (TerminalFrame.scopeRequests 3 3 scope).map fun q => (q, ())
    let active : Request 3 := .ordinalGroup ⟨0, 2⟩
    let routed := Turing.MultiTapeTM.ProcSystem.reconstruct (fun (_ : Unit) => root)
      (Context.step p 3 2) ((active, waiting), ())
    check 1 (0, recovered) = true ∧ check 0 (0, recovered) = false ∧
      check 1 (1, recovered) = false ∧ check 1 (0, .source o []) = false ∧
      address recovered = some (inner, 3, 1) ∧
      address (SourceTour.atSource { o with stack := [outer] } []) = some (o.leaf, 3, 1) ∧
      address (SourceTour.atSource o []) = none ∧
      routed.query.map (fun q => (q.budget, q.ordinal)) = some (3, 2) := by
  decide

open ForwardTerminal Turing.MultiTapeTM in
-- The descriptor was kept as ordinal one in the preceding group and remains ordinal one.
-- The child check compares the final ordinal, even when both scans preserve the cursor.
example (requestOne : Bool) :
    let q : KeptVisitInput := ⟨2, 1, requestOne.toNat⟩
    let owner : Context 3 := ⟨11, 0, some ⟨storedBin, env, q⟩⟩
    let f : TerminalFrame := ⟨1, 2⟩
    let keep (j c : ℕ) := if j = 0 then c == 0 || c == 2 else decide (c < 2)
    let read (r : TerminalFrame.OrdinalRequest) (i : Option ℕ) (s : ℕ) :=
      (i.elim false (keep (q.producingGroup - r.lag)), s)
    let proc := SourceTour.childOrdinalProc 3 0 3 1
    (proc.script (.inr (f, owner))).run
        (TerminalFrame.ordinalRetentionReply 3 0 3 1 q read) 17 = (requestOne, 17) ∧
      (proc.script (.inl true)).run (fun _ s => (none, s + 1)) 17 = (true, 17) := by
  intro q owner f keep read proc
  refine ⟨?_, SourceTour.run_childOrdinalProc_decision 3 0 3 1 true _ _⟩
  rw [SourceTour.run_childOrdinalProc 3 0 3 1 owner q f rfl 17 keep read
    (fun _ => rfl) (fun _ _ _ => rfl)]
  cases requestOne <;> decide

open ForwardTerminal Turing.MultiTapeTM in
-- The ordinal request selects an earlier group. The scan accepts the ordinary retention
-- replies and leaves both shared registers alone, including between its candidate queries.
example :
    let q : KeptVisitInput := ⟨7, 1, 0⟩
    let owner : Context 3 := ⟨11, 0, some ⟨storedBin, env, q⟩⟩
    let request : TerminalFrame.OrdinalRequest := ⟨1, 2⟩
    let keep (i : ℕ) := i == 0 || i == 2
    let read : ContributionStack.Route 3 → ℕ × Bool → Reply 3 × ℕ × Bool
      | .inl (.inl (.kept (.inl r))), s => (.inl (.inr (.inr (r.elim false keep))), s)
      | _, (x, b) => (.inl (.inr (.inr false)), x + 1, !b)
    let proc := ContributionStack.ordinalRetentionProc 3 0 3 1
    (request.groupContext owner).query = some ⟨7, 0, 2⟩ ∧
      ((⟨2, 2⟩ : TerminalFrame.OrdinalRequest).groupContext owner).query = none ∧
      (proc.script (request.replay q)).run read (17, true) = (some 1, 17, true) := by
  intro q owner request keep read proc
  refine ⟨rfl, rfl, ?_⟩
  rw [ContributionStack.run_ordinalRetentionProc 3 0 3 1 (request.replay q) read (17, true)
    keep rfl (fun _ _ => rfl)]
  decide

open ForwardTerminal Turing.MultiTapeTM in
-- The waiting group request skips two groups. The active retention request changes
-- only the candidate. A lag past group zero clears the active row.
example :
    let owner : Context 3 := ⟨11, 0, some ⟨storedBin, env, ⟨7, 2, 1⟩⟩⟩
    let replay (lag : ℕ) := ProcSystem.reconstruct (fun (_ : Unit) => owner)
      (fun c q => c.step params 0 1 q)
      (((.kept (.inl (some 6)) : Request 3), [(.ordinalGroup ⟨lag, 4⟩, ())]), ())
    (replay 2).row = some ⟨storedBin, env, ⟨7, 0, 6⟩⟩ ∧ (replay 3).row = none := by
  exact ⟨rfl, rfl⟩

open ForwardTerminal Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  Cslib.Catalytic in
-- A retention leaf reads the group's restored scope and the live cursor. The idle
-- group request preserves the cursor even with this deliberately mutating test reader.
example (memory : VertexMemory) :
    let request : TerminalFrame.OrdinalRequest := ⟨1, 2⟩
    ∃ sys : ProcSystem encUnit (ContributionStack.OrdinalStack.encParameters 3)
        (ContributionStack.OrdinalStack.encRequest 3) (ContributionStack.OrdinalStack.encReply 3)
        ContributionStack.encState,
      let group : ContributionStack.OrdinalStack.Request 3 := .inr (.inl (some request))
      let route : ContributionStack.OrdinalStack.Request 3 :=
        .inr (.inr (ContributionStack.keepProbe (some 2)))
      ((sys.par ((group, []), ())).2 = some ⟨7, 0, 2⟩) ∧
        sys.leaf (((route, [(group, none)]), (5, memory)), ()) =
          (.inr (.inr (.inl (.inr (.inr true)))), (6, memory)) ∧
        sys.leaf (((.inr (.inl none), [(group, none)]), (5, memory)), ()) =
          (.inr (.inl none), (5, memory)) := by
  intro request
  let owner : Context 3 := ⟨11, 0, some ⟨storedBin, env, ⟨7, 1, 0⟩⟩⟩
  let site : Bool ⊕ TerminalFrame × Context 3 := .inr (⟨1, 2⟩, owner)
  let init : Unit → Bool ⊕ TerminalFrame × Context 3 := fun _ => site
  let er := ContributionStack.OrdinalStack.encReadInput 3 3
  let read (x : (Context 3 × (ContributionStack.Route 3 × (ℕ × VertexMemory))) × Unit) :
      Reply 3 × ℕ × VertexMemory :=
    let ((_, _, cursor, mem), _) := x
    (.inl (.inr (.inr true)), cursor + 1, mem)
  have readSpace : ComputableInSpace read (encPair er encUnit)
      (encPair (encReply 3) ContributionStack.encState)
          fun x => (er x.1).length + Nat.log2 (encUnit x.2).length := by
    have regs := budget_registers
      (show CoversContext er encUnit (fun x => (er x.1).length + Nat.log2 (encUnit x.2).length)
        from .refl _)
    have state := regs.snd'.snd'
    exact budget_prod (budget_const (encB := encReply 3) (.inl (.inr (.inr true))))
      (budget_prod (budget_natAdd state.fst' (budget_const 1)) state.snd')
  let sys := ContributionStack.OrdinalStack.system 3 0 3 1 init (budget_const site) read readSpace
  refine ⟨sys, ?_, ?_, ?_⟩
  · exact ContributionStack.OrdinalStack.system_group_query 3 0 3 1 init (budget_const site)
      read readSpace () [] request rfl rfl (by decide)
  · exact ContributionStack.OrdinalStack.system_retention_leaf 3 0 3 1 init (budget_const site)
      read readSpace () _ (5, memory) _ [] request rfl rfl rfl (by decide)
  · exact ContributionStack.OrdinalStack.system_idle_leaf 3 0 3 1 init (budget_const site)
      read readSpace () _ (5, memory)

open ForwardTerminal Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  ContributionStack in
-- The ordinal scan must use the replayed row. This fixture gives it a different clock,
-- group and ordinal from the fixed initial check's row.
example :
    let req : TerminalFrame.OrdinalRequest := ⟨1, 2⟩
    let ep := OrdinalStack.encSharedParameters 3 (encPar := encContext (m := 3))
    ∃ sys : ProcSystem encUnit ep (OrdinalStack.encRequest 3) (OrdinalStack.encReply 3) encState,
      (sys.par ((.inr (.inl (some req)), []), ())).1.2 = some ⟨3, 0, 2⟩ ∧
        (sys.par ((.inr (.inl none), []), ())).1.2 = none := by
  intro req ep
  let root : Context 3 := ⟨11, 0, some ⟨storedBin, env, ⟨7, 2, 0⟩⟩⟩
  let selected : Context 3 := ⟨11, 0, some ⟨storedBin, env, ⟨3, 0, 2⟩⟩⟩
  let p : ProcSystem encUnit (encContext (m := 3)) (encRoute 3)
      (ForwardTerminal.encReply 3) encState :=
    { κ := Empty
      finite := inferInstance
      kind := fun _ => none
      proc := fun k => nomatch k
      par := fun _ => selected
      leaf := fun x => (.inl (.inr (.inr false)), x.1.2)
      kind_space := budget_const none
      par_space := budget_const selected
      leaf_space := budget_prod
        (budget_const (encB := ForwardTerminal.encReply 3) (.inl (.inr (.inr false))))
        (budget_registers (show CoversContext _ encUnit _ from .refl _)).snd' }
  let init : Unit → Bool ⊕ TerminalFrame × Context 3 := fun _ => .inr (⟨1, 2⟩, root)
  let sys := OrdinalStack.sharedSystem (m := 3) (walk := 0) (K := 3) (N := 1)
    init (budget_const _) p id (budget_id (.refl _))
  exact ⟨sys, rfl, rfl⟩

open ForwardTerminal Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity SourceTour.GuardedMotion ContributionStack in
-- A waiting child guard inserts the inner row scope into base replay. Exposure
-- and a guard separated from the source by another frame leave ordinary replay alone.
-- The local undo reads the forward edge from the same waiting query and restores the cursor
-- without changing the score word or the catalytic register.
example (F : PairedTimeLayerFamily encUnit) :
    let eq := OrdinalStack.encRequest 3
    let eb := OrdinalStack.encReply 3
    let state := encPair encNat (encPair encNat encBool)
    ∃ sys : ProcSystem encUnit (Stack.encParameters eq 3 3) (Stack.encCall eq 3)
        (Stack.encStackReply eb 3) state,
      let D : Desc 3 := { descriptor 3 0 0 with kind := .product }
      let outer : TerminalFrame := ⟨0, D.toNat 2 4⟩
      let origin : ExactOrigin := ⟨[⟨1, 0⟩, outer], ⟨0, 0⟩⟩
      let source : sys.Frame := (.inr (.inl (.step (SourceTour.atSource origin [some 2]))), none)
      let guard : sys.Frame := (.inr (.inr .guard), none)
      let exposure : sys.Frame := (.inr (.inr .exposure), none)
      let old : OrdinalStack.Request 3 := .inl ()
      let oldFrame : sys.Frame := (.inl old, none)
      let active : OrdinalStack.Request 3 := .inr (.inl (some ⟨0, 2⟩))
      let seen waiting := (sys.par ((.inl active, waiting), ())).1
      seen [guard, source, oldFrame] = .inr (.inr (.inl (.inl (.descriptor (.product .right))))) ∧
      seen [exposure, source, oldFrame] = old ∧
      seen [guard, oldFrame, source] = old ∧
      (sys.kind (.inr (.inr (Stack.routeCallback
        (.step (SourceTour.atSource (K := 3) origin [some 2])) .move)))).isSome = true ∧
      let copy : ExactOrigin := ⟨[⟨0, copyActionDescriptor.toNat 2 2⟩], ⟨0, 0⟩⟩
      let inner := SourceTour.atSource (K := 3) copy []
      let outer := SourceTour.atSource (K := 3) copy [none]
      let q : SourceTour.Query 3 := .pre inner (.entry none)
      let entry : sys.Frame := (.inr (.inl q), none)
      let moveTag := Stack.routeCallback q .move
      let undoTag := Stack.routeCallback q .undo
      sys.kind (.inr (.inr moveTag)) = none ∧ sys.kind (.inr (.inr undoTag)) = none ∧
        sys.leaf (((.inr (.inr moveTag), [entry]), (99, 1, true)), ()) =
          (Stack.motionReply (some (.inr outer)), 99, 5, true) ∧
        sys.leaf (((.inr (.inr undoTag), [entry]), (99, 5, true)), ()) =
          (Stack.motionReply (some (.inr inner)), 99, 1, true) ∧
        sys.leaf (((.inr (.inr moveTag), []), (99, 1, true)), ()) =
          (Stack.motionReply none, 99, 1, true) := by
  intro eq eb state
  let idle : OrdinalStack.Request 3 := .inr (.inl none)
  let reply : OrdinalStack.Reply 3 := .inr (.inl none)
  let unused (k : Empty) : RawProc eq eq eb eb := nomatch k
  let ez := encOption (Cslib.Encoding.encSigma (encFinite Empty) fun k => (unused k).enc)
  let estack := ProcSystem.encRequestStack eq ez
  let base : ProcSystem encUnit eq eq eb state :=
    { κ := Empty
      finite := inferInstance
      kind := fun _ => none
      proc := unused
      par := fun ((_, waiting), _) => (waiting.headD (idle, none)).1
      leaf := fun x => (reply, x.1.2)
      kind_space := budget_const none
      par_space := by
        have regs := budget_registers (encR := estack) (encA := encUnit) (.refl _)
        exact (budget_headD (idle, none) regs.snd').fst'
      leaf_space := by
        have regs := budget_registers
          (show CoversContext (encPair estack state) encUnit _ from .refl _)
        exact budget_prod (budget_const reply) regs.snd' }
  let ep := encOption (SourceTour.encMotionSite 3 3)
  let reject {P R : Type} (input : P ↪ List Bool) (out : R ↪ List Bool) (value : R) :
      RawProc input (Stack.encCall eq 3) (Stack.encStackReply eb 3) out :=
    { Z := Unit, enc := encUnit, start := fun _ => (), view := fun _ => .inr value
      Saves := fun _ _ _ => False
      start_space := budget_const ()
      view_space := budget_const (encB := encProcViewOutput encUnit (Stack.encCall eq 3) out)
        (.inr value) }
  let canonical : EnvData 3 := fun _ => (fun _ => 0, fun i => if i = 0 then 1 else 0)
  let root : Context 3 := ⟨11, copyActionParams.roof,
    some ⟨copyActionTask, canonical, ⟨3, 0, 0⟩⟩⟩
  let lower : Stack.ProductRowProc eq eb 3 3 :=
    reject (encOption SourceTour.encNativePairedChild) (encFinite (ProductVisit.Answer 3 Bool))
      (.inr (.inl false))
  let backend := Stack.nativeBackend encBool (reject ep (SourceTour.encAnswer 3) none) lower F
    copyActionParams 3 2 44 (by decide) (by decide)
  let sys := Stack.system base idle (fun _ => root) (budget_const root)
    id (budget_id (.refl _)) some (budget_optionSome (budget_id (.refl _)))
    backend (reject ep encBool false) 0 2 .auxiliary 0 0 0
  let copy : ExactOrigin := ⟨[⟨0, copyActionDescriptor.toNat 2 2⟩], ⟨0, 0⟩⟩
  let inner := SourceTour.atSource (K := 3) copy []
  let outer := SourceTour.atSource (K := 3) copy [none]
  let q : SourceTour.Query 3 := .pre inner (.entry none)
  refine ⟨sys, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try rfl
  · have hm : SourceTour.checkedLocalMotion F () copyActionParams 3 2 44 root q 1 =
        (some (.inr outer), 5) := (copyAction_checkedLocalMotion F ()).2.1
    change (SourceTour.checkedLocalMotion F () copyActionParams 3 2 44 root q 1).map
      Stack.motionReply (99, ·, true) = _
    rw [hm]
    rfl
  · have hm : SourceTour.checkedLocalMotion F () copyActionParams 3 2 44 root (.step outer) 5 =
        (some (.inr inner), 1) := (copyAction_checkedLocalMotion F ()).1
    change (SourceTour.checkedLocalMotion F () copyActionParams 3 2 44 root (.step outer) 5).map
      Stack.motionReply (99, ·, true) = _
    rw [hm]
    rfl

open ForwardTerminal Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  SourceTour.GuardedMotion ContributionStack in
-- A native check reads the child ordinal through the ordinary group route. A
-- different ordinal rejects. A nonprime root rejects before calling the reader.
example :
    let p : EstimatorParams := { params with walk := 0 }
    let canonical : EnvData 3 := fun _ => (fun _ => 0, fun i => if i = 0 then 1 else 0)
    let τ : RowTaskData 3 := { storedBin with kind := .score 2 }
    let root : Context 3 := ⟨11, p.roof, some ⟨τ, canonical, ⟨7, 0, 0⟩⟩⟩
    let D : Desc 3 := { descriptor 3 0 0 with kind := .product }
    let outer : TerminalFrame := ⟨0, ({ D with offset := 4, right := 1 }).toNat 2 4⟩
    let inner : TerminalFrame := ⟨1, D.toNat 2 2⟩
    let origin : ExactOrigin := ⟨[inner, outer], ⟨0, 0⟩⟩
    let q : SourceTour.Query 3 := .step (SourceTour.atSource origin [some 2])
    let eq := OrdinalStack.encRequest 3
    let eb := OrdinalStack.encReply 3
    let proc := Stack.nativeChildGuard (eq := eq) (eb := eb) (m := 3) (K := 3)
      id (budget_id (.refl _)) some (budget_optionSome (budget_id (.refl _)))
      p 3 2 44 (by decide) (by decide)
    let oracle (ordinal : ℕ) : Stack.Call (OrdinalStack.Request 3) 3 → ℕ × Bool →
        Stack.StackReply (OrdinalStack.Reply 3) 3 × ℕ × Bool
      | .inl (.inr (.inl r)), s => (.inl (.inr (.inl (r.map (fun _ => ordinal)))), s)
      | _, (x, b) => (.inr (.inl false), (x + 1, !b))
    (proc.script (some (root, q))).run (oracle 1) (17, true) = (true, (17, true)) ∧
      (proc.script (some (root, q))).run (oracle 0) (17, true) = (false, (17, true)) ∧
      (proc.script (some ({ root with modulus := 9 }, q))).run
        (fun _ (x, b) => (.inr (.inl true), (x + 1, !b))) (17, true) = (false, (17, true)) := by
  decide

open ForwardTerminal Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity SourceTour.GuardedMotion ContributionStack in
-- A scored predecessor at the sink enters guarded motion with the live word intact.
-- The result resumes the tally as a scored motion node. Marked attachments are
-- still interpreted by the score assembly. The product callback enters a lower
-- row only when the two waiting frames are adjacent and in order.
-- A recursive source address installs the same row scope on entry and while suspended.
example {P : Type} {ep : P ↪ List Bool} (F : PairedTimeLayerFamily encUnit)
    (e : NumExpr RowOutputInput)
    (base : ProcSystem encUnit ep (ScoreStack.encRequest e 3 3)
      (ScoreStack.encReply 3 3) (Stack.encMotionState encBool)) :
    let p : EstimatorParams := { params with walk := 0 }
    let τ : RowTaskData 3 := { storedBin with kind := .score 2 }
    let canonical : EnvData 3 := fun _ => (fun _ => 0, fun i => if i = 0 then 1 else 0)
    let root : Context 3 := ⟨11, p.roof, some ⟨τ, canonical, ⟨3, 0, 0⟩⟩⟩
    let lower : Stack.ProductRowProc (ScoreStack.encRequest e 3 3) (ScoreStack.encReply 3 3) 3 3 :=
      { Z := Unit, enc := encUnit, start := fun _ => (), view := fun _ => .inr (.inl 1)
        Saves := fun _ _ _ => False
        start_space := budget_const ()
        view_space := budget_const (encB := encProcViewOutput encUnit
          (Stack.encCall (ScoreStack.encRequest e 3 3) 3)
          (encFinite (ProductVisit.Answer 3 Bool))) (.inr (.inl 1)) }
    let sys := Stack.withScoredEvaluator encBool e F base (fun _ => root) (budget_const root)
      lower p 3 2 44 (by decide) (by decide) .auxiliary 0 0 0
    let sink : SourceTour.Node 3 := .motion (.complete [])
    let i : SourceTour.Candidate 3 := .motion (.completion ⟨0, 0⟩)
    let scored := ScoreTerminalTour.Request.pre (.motion sink) (.motion i)
    let baseRequest : ScoreStack.StackRequest e 3 3 := .inl (.inr (.inl scored))
    let entry : Stack.Call (ScoreStack.StackRequest e 3 3) 3 := .inl baseRequest
    let target : SourceTour.Node 3 := SourceTour.atSource ⟨[], ⟨0, 0⟩⟩ []
    let desc : Desc 3 := { descriptor 3 0 0 with kind := .product, right := 1 }
    let origin : ExactOrigin := ⟨[⟨0, desc.toNat 2 2⟩], ⟨0, 0⟩⟩
    let paired : SourceTour.Query 3 := .step (SourceTour.atSource origin [some 2])
    let outer : sys.Frame := (.inr (.inl paired), none)
    let inner : sys.Frame := (.inr (.inr .move), none)
    let child : Stack.Call (ScoreStack.StackRequest e 3 3) 3 := Stack.productCall .left
    let live := (99, 5, true)
    let scope : List base.Frame := (SourceTour.productScopeRequests 3 3 paired).map fun r =>
      (.inr (.inr (.inl (.inr (.inr (.inl (.inl r)))))), none)
    (sys.par ((entry, [(child, none), inner, outer]), ())).1 =
        base.par ((baseRequest, scope), ()) ∧
      (sys.par ((entry, [(child, none), outer, inner]), ())).1 =
        base.par ((baseRequest, []), ()) ∧
    (sys.par ((child, [inner, outer]), ())).2.2 = some (root, paired) ∧
      (sys.par ((child, [outer, inner]), ())).2.2 = none ∧
      sys.kind child = some (.inr (Stack.Kind.productMove none)) ∧
      sys.body (((((child, none), none), [outer, inner]), live), ()) =
        (.inr (Stack.productReply (.inr (.inl false))), live) ∧
    let rowCall : OrdinalStack.Request 3 → ScoreStack.StackRequest e 3 3 :=
      fun q => .inr (.inr (.inl q))
    let descended := Stack.withSourceRowDescent (fun _ => root) (budget_const root)
      rowCall (budget_sumInr (budget_sumInr (budget_sumInl (budget_id (.refl _)))))
      (Sum.elim (fun _ => none) some)
      (sumElim (budget_const none) (budget_optionSome (budget_id (.refl _))))
      p.walk 2 sys (by decide)
    let f : TerminalFrame := ⟨0, desc.toNat 2 2⟩
    let childFrames : List sys.Frame := (TerminalFrame.scopeRequests 3 3 [f]).map fun r =>
      (.inl (rowCall (.inr (.inr (.inl (.inl r))))), none)
    (descended.par ((.inr (some f), []), ())).1 =
        sys.par ((.inr (.inl .nop), childFrames), ()) ∧
      (descended.par ((.inl entry, [(.inr (some f), none)]), ())).1 =
        sys.par ((entry, childFrames), ()) ∧
      (descended.par ((.inr (some ⟨0, 8⟩), []), ())).2 = none ∧
      descended.body (((((.inr (some ⟨0, 8⟩), none), none), []), live), ()) =
        (.inr (.inr ⟨[], none⟩), live) ∧
    let reverse : SourceTour.Query 3 := .pre (SourceTour.atSource origin []) (.entry (some 2))
    let phase : descended.Frame := (.inl (.inr (.inr .move)), none)
    let parent (q : SourceTour.Query 3) : descended.Frame := (.inl (.inr (.inl q)), none)
    let rootPorts (tag : ProductVisit.Request 3) (older : List descended.Frame) :=
      ((descended.par ((.inr none, (.inl (Stack.productCall tag), none) :: older), ())).2).map
        (fun child => (child.row.port, child.port.val))
    rootPorts .left [phase, parent paired] = some (0, 0) ∧
      rootPorts (.undo 1) [phase, parent reverse] = some (0, 1) ∧
      rootPorts .left [phase, parent reverse] = none ∧
      rootPorts (.undo 1) [parent reverse, phase] = none ∧
    let shared := Stack.ActiveTrail.withScoredTerminalEvaluator encBool e F base
      (fun _ => root) (budget_const root) lower p 3 2 44 (by decide) (by decide) .auxiliary 0 0 0
    let pairStack (q : SourceTour.Query 3) (rollback : Bool) : List shared.Frame :=
      [(.inl (.inr (.inr (if rollback then .undo else .move))), none), (.inl (.inr (.inl q)), none)]
    let productBody (tag : ProductVisit.Request 3) (waiting : List shared.Frame) :=
      shared.withRequestTrace.body
        (((((.inl (Stack.productCall tag), none), none), waiting), live), ())
    let requested (tag : ProductVisit.Request 3) (q : SourceTour.Query 3) (rollback : Bool) :=
      (productBody tag (pairStack q rollback)).1.map (fun (_, request) => request.1) id
    requested .left paired false = .inl (.inr (.inr (.forward 0))) ∧
      requested .left reverse false = .inl (.inr (.inr (.backward 2))) ∧
      requested (.undo 1) reverse false = .inl (.inr (.inr (.forward 1))) ∧
      requested .left reverse true = .inl (.inr (.inr (.forward 0))) ∧
      productBody .left (pairStack paired false).reverse =
        (.inr (.inl (Stack.productReply (.inr (.inl false)))), live) ∧
    let scoreEntry : Stack.ActiveTrail.TerminalCall (ScoreStack.StackRequest e 3 3) 3 :=
      .inl (.inl baseRequest)
    let guardEntry : Stack.ActiveTrail.TerminalCall (ScoreStack.StackRequest e 3 3) 3 :=
      .inl (.inr (.inl (.pre sink i)))
    (∃ saved : shared.Frame,
      shared.withRequestTrace.body (((((scoreEntry, none), none), []), live), ()) =
        (.inl (saved, (guardEntry, none)), live)) ∧
    let marked := ScoreTerminalTour.Request.pre (.motion target) (.motion i)
    SourceTour.scoredMotionQuery marked = none ∧
      SourceTour.scoredMotionQuery (.pre (.motion target) (.attach)) = none ∧
      ∃ saved : sys.Frame,
        sys.body (((((entry, none), none), []), live), ()) =
          (.inl (saved, (.inr (.inl (.pre sink i)), none)), live) ∧
        sys.body ((((saved, some (Stack.motionReply (some (.inr target)))), []), live), ()) =
          (.inr (.inl (.inl (.inl (some (.inr (.motion target)))))), live) := by
  intro p τ canonical root lower sys sink i scored baseRequest entry target desc origin paired
    outer inner child live scope
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro rowCall descended f childFrames
  refine ⟨?_, ?_, by rfl, by rfl, ?_⟩
  · simp only [descended, Stack.withSourceRowDescent, Stack.descent_child_parameters]
    change sys.par ((.inr (.inl .nop), childFrames ++ []), ()) = _
    rw [List.append_nil]
  · simp only [descended, Stack.withSourceRowDescent, Stack.descent_ordinary_parameters,
      Stack.sourceDescentWaiting_child]
    change sys.par ((entry, childFrames ++ []), ()) = _
    rw [List.append_nil]
  intro reverse phase parent rootPorts
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro shared pairStack productBody requested
  let site (q : SourceTour.Query 3) (rollback : Bool) :=
    (motionQuery q (if rollback then .undo else .move)).map (root, ·)
  have route (undo : Option (Fin 3)) (q : SourceTour.Query 3) (rollback : Bool)
      (cmd : Stack.ActiveTrail.ContourCommand 3)
      (h : (Stack.productRowInput p 3 2 44 (undo.elim .left .undo) (site q rollback)).map
        Stack.ActiveTrail.childContourCommand = some cmd) :
      requested (undo.elim .left .undo) q rollback = .inl (.inr (.inr cmd)) := by
    have d := Stack.ActiveTrail.scoredTerminal_product_dispatch encBool e F base
      (fun _ => root) (budget_const root) lower p 3 2 44 (by decide) (by decide)
      .auxiliary 0 0 0 undo (pairStack q rollback) () live
    change requested (undo.elim .left .undo) q rollback = _ at d
    rw [d]
    let entry : Stack.ActiveTrail.TerminalCall (ScoreStack.StackRequest e 3 3) 3 :=
      .inl (Stack.productCall (undo.elim .left .undo))
    have atSite : (shared.par ((entry, pairStack q rollback), ())).motionSite =
        site q rollback := by
      cases rollback <;> rfl
    change (Stack.productRowInput p 3 2 44 (undo.elim .left .undo)
      (shared.par ((entry, pairStack q rollback), ())).motionSite).elim _ _ = _
    rw [atSite]
    generalize
      Stack.productRowInput p 3 2 44 (undo.elim .left .undo) (site q rollback) = selected at h ⊢
    cases selected with
    | none => cases h
    | some row =>
      have he := Option.some.inj h
      rw [← he]
      rfl
  refine ⟨route none paired false (.forward 0) (by decide),
    route none reverse false (.backward 2) (by decide),
    route (some 1) reverse false (.forward 1) (by decide),
    route none reverse true (.forward 0) (by decide), ?_, ?_⟩
  · exact (congrFun shared.withRequestTrace_body _).trans rfl
  intro scoreEntry guardEntry
  constructor
  · let bridge := Stack.ActiveTrail.scoredTerminalMotionFrame encBool e F base
      (fun _ => root) (budget_const root) lower p 3 2 44 (by decide) (by decide)
      .auxiliary 0 0 0 baseRequest [] ()
    exact ⟨bridge, (congrFun shared.withRequestTrace_body _).trans rfl⟩
  · intro marked
    let tag : sys.κ := .inr Stack.Kind.baseMotion
    let z : (sys.proc tag).Z := ()
    let suspended : sys.Frame := (entry, some ⟨tag, z⟩)
    refine ⟨rfl, rfl, suspended, rfl, ?_⟩
    have hk : sys.kind entry = some tag := rfl
    change sys.body (((((entry, some ⟨tag, z⟩), some (Stack.motionReply (some (.inr target)))),
      []), live), ()) = _
    rw [sys.body_proc_of_kind hk]
    simp only [RawProc.again_eq, Option.bind_some, untag_mk, Option.elim_some]
    rfl

open ForwardTerminal SourceTour.GuardedMotion Stack.ActiveTrail in
-- A backward traversal reports the source's forward port. A count at the
-- overflow sentinel cannot be used as a returned port.
example :
    productContourReply (B := Unit) (K := 3) none
      (.inr (some (.inr (.select (.start 2))))) =
        .inl (Stack.productReply (.inl 2)) ∧
    productContourReply (B := Unit) (K := 3) none (.inr (some (.inl 3))) =
        .inl (Stack.productReply (.inr (.inl false))) := by
  exact ⟨rfl, rfl⟩

open ForwardTerminal Turing.MultiTapeTM SourceTour.GuardedMotion in
-- A guarded product returns the next source node on success. A wrong port
-- invokes undo with the returned port, and invalid replay issues no callbacks.
-- Both directions replay the same lower row at its own outgoing ordinal.
example :
    let p : EstimatorParams := { params with walk := 0 }
    let τ : RowTaskData 3 := { storedBin with kind := .score 2 }
    let canonical : EnvData 3 := fun _ => (fun _ => 0, fun i => if i = 0 then 1 else 0)
    let root : Context 3 := ⟨11, p.roof, some ⟨τ, canonical, ⟨3, 0, 0⟩⟩⟩
    let D : Desc 3 := { descriptor 3 0 0 with kind := .product, right := 1 }
    let o : ExactOrigin := ⟨[⟨0, D.toNat 2 2⟩], ⟨0, 0⟩⟩
    let q : SourceTour.Query 3 := .step (SourceTour.atSource o [some 2])
    let k := SourceTour.PairedStack.motionProc p 3 3 3 2 44 (by decide) (by decide)
    let callback (token : Fin 3) : ProductVisit.Request 3 → ℕ × Option (Fin 3) →
        ProductVisit.Answer 3 Bool × (ℕ × Option (Fin 3))
      | .left, (x, recorded) => (.inl token, x + 1, recorded)
      | .undo i, (x, _) => (.inr (.inl true), x - 1, some i)
      | .right, state => (.inr (.inr true), state)
      | _, state => (.inr (.inl true), state)
    let inspect (out : SourceTour.Answer 3 × ℕ × Option (Fin 3)) :=
      (((Tour.answerNode (some out.1)).bind SourceTour.sourcePart).map Prod.snd, out.2)
    let observe (c : SourceTour.PairedChild 3 3) := (c.row.clock, c.forward, c.port)
    let reverse : SourceTour.Query 3 := .pre (SourceTour.atSource o []) (.entry (some 2))
    let prepare (tag : ProductVisit.Request 3) := Stack.forwardProductDescentOnStack
      (eq := encUnit) (eb := encUnit) p 3 2 44 tag (by decide) (by decide)
    let prepared : SourcePreparation 3 := ⟨[], some ⟨0, 9⟩⟩
    let reply : Stack.DescentCall Unit 3 → ℕ → Stack.DescentReply Unit 3 × ℕ :=
      fun _ x => (.inr prepared, x + 1)
    let scope := SourceTour.productScopeRequests 3 3 reverse
    let context := scope.foldr (fun r c => Context.step p 3 2 c r) root
    let terminal := (TerminalFrame.scopeRequests 3 3 o.stack).foldr
      (fun r c => Context.step p 3 2 c r) root
    (SourceTour.GuardedMotion.Stack.forwardChildAt (K := 3) terminal).map observe =
        some (1, true, 1) ∧
      (SourceTour.GuardedMotion.Stack.forwardChildAt (K := 1) terminal).isNone = true ∧
    scope = SourceTour.productScopeRequests 3 3 q ∧
      context.query.map (fun r => (r.budget, r.producingGroup, r.ordinal)) = some (1, 0, 0) ∧
    (SourceTour.GuardedMotion.Stack.productRowInput p 3 2 44 .left (some (root, reverse))).map
        observe = some (1, false, 2) ∧
      (SourceTour.GuardedMotion.Stack.productRowInput p 3 2 44 (.undo 1)
        (some (root, reverse))).map observe = some (1, true, 1) ∧
    (prepare (.undo 1)).RunsTo (some (root, reverse)) reply
        ((prepare (.undo 1)).start (some (root, reverse)), none) 5 (some prepared, 6) ∧
      (prepare .left).RunsTo (some (root, reverse)) reply
        ((prepare .left).start (some (root, reverse)), none) 5 (none, 5) ∧
    inspect ((k.script (some (root, q))).run (callback 2) (0, none)) = (some [], 1, none) ∧
      inspect ((k.script (some (root, q))).run (callback 1) (0, none)) = (none, 0, some 1) ∧
      inspect ((k.script (some ({ root with modulus := 9 }, q))).run
        (fun _ (x, _) => (.inr (.inl true), x + 1, some 0)) (0, none)) = (none, 0, none) := by
  intro p τ canonical root D o q k callback inspect observe reverse prepare prepared reply
    scope context terminal
  refine ⟨by decide, by decide, rfl, by decide, by decide, by decide, ?_, ?_, by decide,
    by decide, by decide⟩
  · have guard : (Stack.productRowInput p 3 2 44 (.undo 1) (some (root, reverse))).any
        SourceTour.PairedChild.forward = true := by decide
    simpa only [prepare, reply, guard, ↓reduceIte, Prod.map, Sum.elim_inr, id] using
      Stack.forwardProductDescentOnStack_runsTo (eq := encUnit) (eb := encUnit)
        p 3 2 44 (.undo 1) (by decide) (by decide) (some (root, reverse)) reply 5
  · have guard : (Stack.productRowInput p 3 2 44 .left (some (root, reverse))).any
        SourceTour.PairedChild.forward = false := by decide
    simpa only [prepare, guard, Bool.false_eq_true, ↓reduceIte] using
      Stack.forwardProductDescentOnStack_runsTo (eq := encUnit) (eb := encUnit)
        p 3 2 44 .left (by decide) (by decide) (some (root, reverse)) reply 5

open ForwardTerminal Turing.MultiTapeTM Cslib.Probability Cslib.Complexity
  SourceTour.GuardedMotion in
-- A column whose predecessor guards all reject returns no record and restores
-- the target, score word, and catalytic memory.
example (F : PairedTimeLayerFamily encUnit) (moves : PairedRowMotion 3 3) :
    let hdim : 1 ≤ 4 := by decide
    let frame : Frame 11 4 1 :=
      ⟨Pi.basisFun (ZMod 11) (Fin 4) ∘ Fin.castLE hdim,
        (Pi.basisFun (ZMod 11) (Fin 4)).linearIndependent.comp _ (Fin.castLE_injective hdim)⟩
    let σ : Environment 11 3 := fun _ => (0, frame)
    let child : SourceTour.PairedChild 3 3 :=
      ⟨⟨{ storedBin with kind := .score 2 }, 1, ofEnv σ, 0⟩, false, 2, 11, params.roof⟩
    let g := SourceTour.graph params 3 2 child.context moves.left moves.back F ()
    let reply := SourceTour.transitionReply (g.guardSteps (fun _ => false))
    let k := Stack.backwardOnStack (eq := encUnit) (eb := encUnit)
      params 3 3 3 2 F.dIn 44 (by decide) (by decide)
    k.RunsTo child (Stack.sourceStackOracle reply) (k.start child, none)
      (99, 5, true) (none, 99, 5, true) := by
  intro hdim frame σ child g reply k
  have he : child.context.ValidEnvironment := ⟨by decide, by
    intro row hr
    obtain rfl := Option.some.inj (Option.mem_def.mp hr)
    exact ⟨σ, rfl⟩⟩
  have hg : child.context.ValidGroup := by
    intro row hr
    obtain rfl := Option.some.inj (Option.mem_def.mp hr)
    decide
  have hk : ∀ row ∈ child.context.row, row.task.kind.depth 3 ≤ 44 := by
    intro row hr
    obtain rfl := Option.some.inj (Option.mem_def.mp hr)
    decide
  have empty : (g.guardSteps (fun _ => false)).marks true 5 (5, .motion (.complete [])) = [] := by
    have hm : g.mark (.motion (.complete [])) = false := rfl
    simp [Tour.marks, Tour.guardSteps, hm]
  apply Stack.backwardOnStack_runsTo params 3 3 3 2 F.dIn 44 (by decide) (by decide)
    child reply 99 5 5 true (none : SourceTour.Answer 3)
  have run := SourceTour.backwardSourceProc_runsTo params 3 2 44 (by decide) (by decide) F () moves
    child (fun _ => false) he hg hk 5
  dsimp only at run
  have height : 2 * child.row.clock + 3 = 5 := rfl
  have empty' : ((SourceTour.graph params 3 2 child.context moves.left moves.back F ()
    ).guardSteps (fun _ => false)).marks true 5 (5, .motion (.complete [])) = [] := empty
  rw [height, empty'] at run
  exact run

open ForwardTerminal Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity SourceTour.GuardedMotion ContributionStack in
-- After the traversal returns the record at lag one, resume at lag zero with
-- the ordinal returned by the first group. The resulting port differs from the
-- incoming port. The counter distinguishes both ordinal requests from no-ops.
example :
    let source : TerminalFrame := ⟨1, 0⟩
    let eq := OrdinalStack.encRequest 3
    let eb := OrdinalStack.encReply 3
    let tour : RawProc (SourceTour.encNativePairedChild (m := 3) (K := 3))
        (Stack.encCall eq 3) (Stack.encStackReply eb 3) (encOption encTerminalFrame) :=
      { Z := Unit, enc := encUnit, start := fun _ => (), view := fun _ => .inr (some source)
        Saves := fun _ _ _ => False, start_space := budget_const ()
        view_space := budget_const
          (encB := encProcViewOutput encUnit (Stack.encCall eq 3) (encOption encTerminalFrame))
          (.inr (some source)) }
    let child : SourceTour.PairedChild 3 3 :=
      ⟨⟨storedBin, 7, fun _ => (fun _ => 0, fun _ => 0), 0⟩, false, 1, 11, 0⟩
    let reply : Stack.Call (OrdinalStack.Request 3) 3 → ℕ →
        Stack.StackReply (OrdinalStack.Reply 3) 3 × ℕ
      | .inl (.inr (.inl (some r))), s =>
        if r.lag = 1 then (.inl (.inr (.inl (some 0))), s + 1)
        else if r.lag = 0 ∧ r.candidate = 0 then (.inl (.inr (.inl (some 2))), s + 10)
        else (.inl (.inr (.inl none)), s)
      | _, s => (.inl (.inr (.inl none)), s)
    let k := Stack.backwardPortProc id (budget_id (.refl _)) some
      (budget_optionSome (budget_id (.refl _))) 0 2 tour
    k.RunsTo child reply (k.start child, none) 0 (.inl 2, 11) := by
  intro source eq eb tour child reply k
  have begins : tour.RunsTo child reply (tour.start child, none) 0 (some source, 0) := .ret rfl
  refine Stack.backwardPortProc_runsTo id (budget_id (.refl _)) some
    (budget_optionSome (budget_id (.refl _))) 0 2 tour child reply 0 0 11 (some source) (some 2)
    begins ?_
  let scan := TerminalFrame.ordinalProc 3 0 3 2
  let query := child.context.query.getD ⟨0, 0, 0⟩
  let oracle := fun r live =>
    (reply (.inl (.inr (.inl r))) live).map (Stack.childGuardReply some) id
  have hr := scan.runsTo_raw (query, source) oracle 0
  have result : (scan.script (query, source)).run oracle 0 = (some 2, 11) := by decide
  rwa [result] at hr


open ForwardTerminal Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity SourceTour.GuardedMotion in
-- The evaluator dispatches according to the replayed direction, independently
-- of the port, which is the same in these two calls.
example :
    let ep := SourceTour.encNativePairedChild (m := 3) (K := 3)
    let eq := Stack.encCall encUnit 3
    let eb := Stack.encStackReply encUnit 3
    let ea := encFinite (ProductVisit.Answer 3 Bool)
    let fixed {X : Type} (e : X ↪ List Bool) (out : ProductVisit.Answer 3 Bool) :
        RawProc e eq eb ea :=
      { Z := Unit, enc := encUnit, start := fun _ => (), view := fun _ => .inr out
        Saves := fun _ _ _ => False, start_space := budget_const ()
        view_space := budget_const (encB := encProcViewOutput encUnit eq ea) (.inr out) }
    let k := Stack.productDirectionProc (fixed (encOption ep) (.inl 0)) (fixed ep (.inl 2))
    let child : SourceTour.PairedChild 3 3 :=
      ⟨⟨storedBin, 7, fun _ => (fun _ => 0, fun _ => 0), 0⟩, false, 1, 11, 0⟩
    k.view (some child, k.start (some child), none) = .inr (.inl 2) ∧
      let goingForward := some { child with forward := true }
      k.view (goingForward, k.start goingForward, none) = .inr (.inl 0) := by
  exact ⟨rfl, rfl⟩

open ForwardTerminal Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity SourceTour.GuardedMotion ContributionStack in
-- Motion port zero starts the lookup even though the row request held port
-- one. The two old-list entries resolve to descriptor four in the first group.
example :
    let child : SourceTour.PairedChild 3 3 :=
      ⟨⟨storedBin, 7, fun _ => (fun _ => 0, fun _ => 0), 1⟩, true, 0, 11, 0⟩
    let keep (group i : ℕ) : Bool :=
      match group with
      | 2 => i == 1
      | 1 => i == 0 || i == 2
      | _ => i == 0 || i == 1 || i == 4
    let reply : Stack.Call (OrdinalStack.Request 3) 3 → ℕ × ℕ × Bool →
        Stack.StackReply (OrdinalStack.Reply 3) 3 × ℕ × ℕ × Bool
      | .inl (.inr (.inl (some r))), s =>
        (.inl (.inr (.inl (if keep (2 - r.lag) r.candidate then some 0 else none))), s)
      | _, s => (.inl (.inr (.inl none)), s)
    let k := Stack.forwardAddressOnStack id (budget_id (.refl _)) some
      (budget_optionSome (budget_id (.refl _))) 0 2
    k.RunsTo child reply (k.start child, none) (7, 11, true) (some ⟨2, 4⟩, 7, 11, true) := by
  intro child keep reply k
  apply Stack.forwardAddressOnStack_runsTo id (budget_id (.refl _)) some
    (budget_optionSome (budget_id (.refl _))) 0 2 child reply
  let query : KeptVisitInput := ⟨7, 2, 0⟩
  have finalGroup : groups 7 - 1 = 2 := by decide +kernel
  have shape : (⟨child.row.clock, groups child.row.clock - 1, child.port.val⟩ : KeptVisitInput) =
      query := by
    change (⟨7, groups 7 - 1, 0⟩ : KeptVisitInput) = query
    rw [finalGroup]
  rw [shape, TerminalFrame.run_resolveKeptProc 3 0 3 2 query keep _ _ rfl]
  · have address : TerminalFrame.resolveKept 3 0 3 2 7 keep 2 0 = some ⟨2, 4⟩ :=
      (TerminalFrame.resolveKept_eq_some_iff 3 0 3 2 7 keep).mpr (by decide +kernel)
    simp only [query]
    rw [address]
  · intro lag _ i _
    refine ⟨?_, rfl⟩
    change (Stack.childGuardReply (K := 3) (some : OrdinalStack.Reply 3 → Option _)
      (.inl (.inr (.inl (if keep (2 - lag) i then some 0 else none))))).isSome =
        keep (2 - lag) i
    have decode (o : Option ℕ) :
        Stack.childGuardReply (K := 3) (some : OrdinalStack.Reply 3 → Option _)
          (.inl (.inr (.inl o))) = o := by cases o <;> rfl
    rw [decode]
    cases keep (2 - lag) i <;> rfl

open ForwardTerminal Turing.MultiTapeTM in
-- An absent kept ordinal leaves the original state unchanged.
example :
    let scan := TerminalFrame.resolveKeptProc 0 0 1 1
    ((scan.script ⟨1, 0, 0⟩).run (fun _ s => (none, s)) (7, 11, true)) =
      (none, 7, 11, true) := by decide +kernel

open ForwardTerminal Turing.MultiTapeTM Cslib.Complexity
  SourceTour.GuardedMotion in
-- Two mismatching product ports fail before the retained port succeeds.
-- The cursor advances once. The word and catalytic memory survive the scan.
example :
    let f : TerminalFrame := ⟨1, 4⟩
    let oracle : SourceTour.Query 3 → ℕ → SourceTour.Answer 3 × ℕ
      | .step (.source o [some i]), x =>
        if i = 2 then (some (.inr (.motion (.source o))), x + 7) else (none, x)
      | _, x => (none, x)
    let k := Stack.selectedEntryOnStack (eq := encUnit) (eb := encUnit) 3
    k.RunsTo f (Stack.sourceStackOracle oracle) (k.start f, none)
      (9, 4, true) (some (some 2), 9, 11, true) := by
  intro f oracle k
  apply Stack.selectedEntryOnStack_runsTo (eq := encUnit) (eb := encUnit)
  decide +kernel

open ForwardTerminal Turing.MultiTapeTM in
-- A direct descriptor's successful entry returns a port choice of `some none`.
-- A count reply cannot impersonate an entry.
example :
    let f : TerminalFrame := ⟨0, 3⟩
    let oracle : SourceTour.Query 1 → ℕ → SourceTour.Answer 1 × ℕ
      | .step (.source o [none]), x => (some (.inr (.motion (.source o))), x + 1)
      | .step _, x => (some (.inl 12), x)
      | _, x => (none, x)
    ((SourceTour.selectedEntryProc 1).script f).run oracle 3 = (some none, 4) := by
  decide +kernel

open ForwardTerminal Turing.MultiTapeTM in
-- A selected inner entry must name both records. Each rejected guess preserves the cursor.
example :
    let inner : TerminalFrame := ⟨1, 13⟩
    let outer : TerminalFrame := ⟨0, 4⟩
    let oracle : SourceTour.Query 3 → ℕ → SourceTour.Answer 3 × ℕ
      | .step (.source o [some port]), x =>
        if o.stack = [inner, outer] ∧ port = 2 then
          (some (.inr (.motion (.source o))), x + 1)
        else (none, x)
      | _, x => (none, x)
    ((SourceTour.scopedSelectedEntryProc 3).script (inner, [outer])).run oracle 5 =
        (some (some 2), 6) ∧
      ((SourceTour.scopedSelectedEntryProc 3).script (inner, [])).run oracle 5 = (none, 5) := by
  decide +kernel

open ForwardTerminal Turing.MultiTapeTM Cslib.Complexity SourceTour.GuardedMotion in
-- A recursive selection pushes the port returned for the replayed owner.
-- The exact branch bypasses even the administrative requests of the scan.
example :
    let inner : TerminalFrame := ⟨1, 4⟩
    let outer : SourceRecord 3 := ⟨⟨0, 4⟩, some 1⟩
    let leaf : TerminalFrame := ⟨0, 8⟩
    let oracle : SourceTour.Query 3 → ℕ → SourceTour.Answer 3 × ℕ
      | .step (.source o [some port]), x =>
        if o.stack = [inner, outer.terminal] ∧ port = 2 then
          (some (.inr (.motion (.source o))), x + 7)
        else (none, x)
      | .step (.source _ [none]), x => (none, x)
      | .nop, x => (none, x)
      | _, x => (none, x + 100)
    let k := Stack.prepareActiveSourceOnStack (eq := encUnit) (eb := encUnit) 3 3
    k.RunsTo (some inner, [outer]) (Stack.sourceStackOracle oracle)
        (k.start (some inner, [outer]), none) (9, 4, true)
        (some (.inr ⟨inner, some 2⟩), 9, 11, true) ∧
      k.RunsTo (some leaf, [outer]) (Stack.sourceStackOracle (fun _ x => (none, x + 100)))
        (k.start (some leaf, [outer]), none) (9, 4, true) (some (.inl leaf), 9, 4, true) := by
  intro inner outer leaf oracle k
  constructor
  · have kind : (DescriptorTerminal.kindAt 3 inner.descriptor).isSome = true := by decide
    have move : ((SourceTour.scopedSelectedEntryProc 3).script (inner, [outer.terminal])).run
        oracle 4 = (some (some 2), 11) := by decide +kernel
    simpa only [Prod.fst, Prod.snd, Option.elim_some, List.map_cons, List.map_nil, kind,
      ↓reduceIte, move, Option.map_some] using
      Stack.prepareActiveSourceOnStack_runsTo (eq := encUnit) (eb := encUnit)
        3 (some inner, [outer]) oracle 9 4 true
  · have kind : (DescriptorTerminal.kindAt 3 leaf.descriptor).isSome = false := by decide
    simpa only [Prod.fst, Prod.snd, Option.elim_some, kind, Bool.false_eq_true, ↓reduceIte] using
      Stack.prepareActiveSourceOnStack_runsTo (eq := encUnit) (eb := encUnit)
        3 (some leaf, [outer]) (fun _ x => (none, x + 100)) 9 4 true

open ForwardTerminal SourceTour.GuardedMotion Stack.ActiveTrail in
-- A copy strips the cursor's source symbol. The inverse restores that symbol
-- and verifies the retained root port at the recovered cursor.
example :
    let root : Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, 0⟩⟩⟩
    let record : SourceRecord 3 := ⟨⟨0, copyActionDescriptor.toNat 2 2⟩, none⟩
    let resolve (c : Context 3) (x : ℕ) :=
      if x = 5 ∧ c.query.any (fun q => q.ordinal == 1) then some record.terminal else none
    let motion : PairedRowMotion 3 3 := ⟨fun _ _ _ _ => none, by intros; simp⟩
    let t := graph copyActionParams 3 2 root resolve (fun _ => true) motion
    let entered := State.entered record []
    t.step (5, .start 1) = some (1, entered) ∧
      t.pre (1, entered) (some 1) = some (5, .start 1) ∧
      t.pre (1, entered) (some 0) = none ∧
      t.pre (1, entered) none = none ∧
      t.pre (3, entered) (some 1) = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open ForwardTerminal Cslib.Complexity SourceTour.GuardedMotion Stack.ActiveTrail in
-- A selected copy and its exact child lead from root port 1 to endpoint 7.
-- The predecessor of that endpoint restores the same completion record.
example {α : Type} {e : α ↪ List Bool} (F : PairedTimeLayerFamily e) (input : α) (q : ℕ) :
    let root : Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, 0⟩⟩⟩
    let record : SourceRecord 3 := ⟨⟨0, copyActionDescriptor.toNat 2 2⟩, none⟩
    let leaf : TerminalFrame := ⟨0, 8⟩
    let resolve (c : Context 3) (x : ℕ) :=
      if x = 5 ∧ c.query.any (fun r => r.ordinal == 1) then some record.terminal
      else if x = 1 then some leaf else none
    let motion : PairedRowMotion 3 3 := ⟨fun _ _ _ _ => none, by intros; simp⟩
    let t := terminalGraph copyActionParams 3 2 root resolve (fun _ => true) motion F input
    let o : ExactOrigin := ⟨[record.terminal], leaf⟩
    o.move F input copyActionParams 3 2 root none 1 = (some q, 1) →
      t.Reach (5, .select (.start 1)) (7, .complete []) ∧ t.final (.complete []) = true ∧
        t.idx (.complete [record]) ∈ t.cands (.complete []) ∧
        t.pre (7, .complete []) (t.idx (.complete [record])) = some (1, .complete [record]) ∧
        let decorated := TerminalState.complete [{record with incoming := some 2}]
        t.pre (7, .complete []) (t.idx decorated) = some (1, decorated) := by
  intro root record leaf resolve motion t o hexact
  have chosen : resolve (root.withOrdinal 1) 5 = some record.terminal := by
    decide +kernel
  have sourceMove : record.terminal.sourceEntry copyActionParams 3 2 root motion.left 5 =
      some (record.incoming, 1) := by decide
  have copy := graph_enter copyActionParams 3 2 root resolve (fun _ => true) motion
    (k := .start 1) (r := record) (owner := root) rfl chosen sourceMove rfl
  have enter := (terminalGraph_recursive copyActionParams 3 2 root resolve (fun _ => true)
    motion F input copy).1
  have ready : (TerminalFrame.replay copyActionParams 3 2 root [record.terminal]).isSome =
      true := by decide
  obtain ⟨owner, scopedOwner⟩ := Option.isSome_iff_exists.mp ready
  have select := (terminalGraph_select_exact copyActionParams 3 2 root resolve (fun _ => true)
    motion F input (x := 1) (k := .entered record []) (leaf := leaf)
    scopedOwner (by simp [resolve]) (by decide) (by decide)).1
  have move := terminalGraph_exact_edges copyActionParams 3 2 root resolve (fun _ => true)
    motion F input [record] leaf hexact
  have hpop : TerminalFrame.popStack copyActionParams 3 2 root [record.terminal] 1 =
      some (7, []) := by decide
  have finish := terminalGraph_completion_edges copyActionParams 3 2 root resolve (fun _ => true)
    motion F input record [] hpop
  have sound := terminalGraph_sound copyActionParams 3 2 root resolve (fun _ => true) motion F input
  have legal : TerminalLegal copyActionParams 3 2 root F.dIn (.complete [record]) := by
    exact terminalLegal_complete copyActionParams 3 2 root F.dIn ⟨owner, scopedOwner⟩
  have candidate := (sound.pre_eq
    (x := (1, .complete [record])) (y := (7, .complete [])) legal trivial finish.1).1
  have decorated := terminalGraph_completion_edges copyActionParams 3 2 root resolve
    (fun _ => true) motion F input {record with incoming := some 2} [] hpop
  have path : t.Reach (5, .select (.start 1)) (1, .select (.entered record [])) :=
    Relation.ReflTransGen.single enter
  exact ⟨(((path.tail select).tail move.1).tail move.2.1).tail finish.1, rfl, candidate,
    finish.2, decorated.2⟩

open ForwardTerminal Cslib.Complexity SourceTour.GuardedMotion Stack.ActiveTrail in
-- The executable leaf pops a copy record and restores its erased token on the inverse.
example {α : Type} {e : α ↪ List Bool} (F : PairedTimeLayerFamily e) (input : α) :
    let root : Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, 0⟩⟩⟩
    let record : SourceRecord 3 := ⟨⟨0, copyActionDescriptor.toNat 2 2⟩, some 2⟩
    let k := TerminalState.complete [record]
    let sink : TerminalState 3 := .complete []
    let resolve : Context 3 → ℕ → Option TerminalFrame := fun _ _ => none
    let motion : PairedRowMotion 3 3 := ⟨fun _ _ _ _ => none, by intros; simp⟩
    let t := terminalGraph copyActionParams 3 2 root resolve (fun _ => true) motion F input
    let reply := terminalLocalReply copyActionParams 3 2 root F input
    reply (.step k) 1 = (some (.inr sink), 7) ∧
      reply (.back sink (t.idx k)) 7 =
        (some (.inr k), 1) ∧ reply .idle 7 = (none, 7) := by
  intro root record k sink resolve motion t reply
  have hpop : TerminalFrame.popStack copyActionParams 3 2 root [record.terminal] 1 =
      some (7, []) := by decide
  have hmove := terminalGraph_completion_edges copyActionParams 3 2 root resolve
    (fun _ => true) motion F input record [] hpop
  have hreply req x (h : needsSelection req = false) :=
    terminalLocalReply_eq copyActionParams 3 2 root resolve (fun _ => true) motion F input req x h
  refine ⟨?_, ?_, hreply .idle 7 rfl⟩
  · rw [show reply (.step k) 1 = _ from hreply (.step k) 1 rfl]
    change terminalResult 1 (t.step (1, k)) = _
    rw [hmove.1]
    rfl
  · have hlocal : needsSelection (.back sink (t.idx k)) = false := by rfl
    rw [show reply (.back sink (t.idx k)) 7 = _ from hreply _ _ hlocal]
    change terminalResult 7 (t.pre (7, sink) (t.idx k)) = _
    rw [hmove.2]
    rfl

open ForwardTerminal Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity SourceTour.GuardedMotion Stack.ActiveTrail ContributionStack in
-- A marked root at port zero selects the exact descriptor even when the
-- replayed row stored ordinal one. The ordinal and entry phases preserve the
-- cursor, score word, and catalytic memory.
example {α : Type} {e : α ↪ List Bool} (F : PairedTimeLayerFamily e) (input : α) :
    let root : Context 3 :=
      ⟨11, copyActionParams.roof, some ⟨storedBin, env, ⟨1, 0, 1⟩⟩⟩
    let leaf : TerminalFrame := ⟨0, 8⟩
    let k : State 3 := .start 0
    let motion : PairedRowMotion 3 3 := ⟨fun _ _ _ _ => none, by intros; simp⟩
    let accept : ℕ × SourceTour.Node 3 → Bool := fun _ => true
    let oracle := SourceTour.transitionReply
      ((SourceTour.graph copyActionParams 3 1 root
        motion.left motion.back F input).guardSteps accept)
    let reply : Stack.Call (OrdinalStack.Request 3) 3 → ℕ × ℕ × Bool →
        Stack.StackReply (OrdinalStack.Reply 3) 3 × ℕ × ℕ × Bool
      | .inl (.inr (.inl (some r))), s =>
        (.inl (.inr (.inl (if r.candidate = leaf.descriptor then some 0 else none))), s)
      | .inl _, s => (.inl (.inr (.inl none)), s)
      | .inr q, s => Stack.sourceStackOracle (Q := OrdinalStack.Request 3) oracle (.inr q) s
    let body := forwardSelectionOnStack (m := 3) (K := 3) copyActionParams 1
      id (budget_id (.refl _)) some (budget_optionSome (budget_id (.refl _)))
    let query := k.selectionQuery copyActionParams 3 1 root
    let par := (k, query)
    query = some ⟨1, 0, 0⟩ ∧ body.RunsTo par reply (body.start par, none)
      (7, 4, true) (some (.inr (.exact [] leaf)), 7, 4, true) := by
  intro root leaf k motion accept oracle reply body query par
  have hp : query = some ⟨1, 0, 0⟩ := rfl
  refine ⟨hp, ?_⟩
  let resolve : Context 3 → ℕ → Option TerminalFrame := fun _ _ => some leaf
  have replay : TerminalFrame.replay copyActionParams 3 1 root
      (k.records.map SourceRecord.terminal) = some root := rfl
  have lookup : ∀ owner, TerminalFrame.replay copyActionParams 3 1 root
      (k.records.map SourceRecord.terminal) = some owner →
      ((k.selectionContext owner).query.elim (none, 7, 4, true) fun q =>
        ((TerminalFrame.resolveKeptProc 3 copyActionParams.walk 3 1).script q).run
          (fun r s => (reply (.inl (.inr (.inl r))) s).map (Stack.childGuardReply some) id)
          (7, 4, true)) = (resolve (k.selectionContext owner) 4, 7, 4, true) := by
    intro owner ho
    have same := Option.some.inj (replay.symm.trans ho)
    subst owner
    have hq : (k.selectionContext root).query = some ⟨1, 0, 0⟩ := rfl
    let expected (r : Option TerminalFrame.OrdinalRequest) (s : ℕ × ℕ × Bool) :=
      (r.bind fun r => if r.candidate = leaf.descriptor then some 0 else none, s)
    have decode :
        (fun r s => (reply (.inl (.inr (.inl r))) s).map (Stack.childGuardReply some) id) =
          expected := by
      funext r s
      cases r <;> rfl
    rw [hq, Option.elim_some, decode]
    change _ = (some leaf, 7, 4, true)
    decide +kernel
  have run := forwardSelectionOnStack_runsTo copyActionParams 3 1 root resolve accept motion
    F input id (budget_id (.refl _)) some (budget_optionSome (budget_id (.refl _)))
    k reply 7 4 true lookup (by intros; rfl)
  have he := (terminalGraph_select_exact copyActionParams 3 1 root resolve accept motion
    F input (x := 4) replay rfl (by decide +kernel) (by decide +kernel)).1
  dsimp only at run
  rw [he] at run
  exact run

open ForwardTerminal Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity SourceTour.GuardedMotion Stack.ActiveTrail ContributionStack in
-- The copy inverse reaches cursor 5 from cursor 1. Its ordinal recheck
-- finds no representative, so the stack replays the copy to cursor 1.
example {α : Type} {e : α ↪ List Bool} (F : PairedTimeLayerFamily e) (input : α) :
    let root : Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, 0⟩⟩⟩
    let r : SourceRecord 3 := ⟨⟨0, copyActionDescriptor.toNat 2 2⟩, none⟩
    let motion : PairedRowMotion 3 3 := ⟨fun _ _ _ _ => none, by intros; simp⟩
    let accept : ℕ × SourceTour.Node 3 → Bool := fun _ => true
    let oracle := SourceTour.transitionReply
      ((SourceTour.graph copyActionParams 3 2 root
        motion.left motion.back F input).guardSteps accept)
    let reply : Stack.Call (OrdinalStack.Request 3) 3 → ℕ × ℕ × Bool →
        Stack.StackReply (OrdinalStack.Reply 3) 3 × ℕ × ℕ × Bool
      | .inl _, s => (.inl (.inr (.inl none)), s)
      | .inr q, s => Stack.sourceStackOracle (Q := OrdinalStack.Request 3) oracle (.inr q) s
    let body := backwardSelectionOnStack (m := 3) (K := 3) copyActionParams 2
      id (budget_id (.refl _)) some (budget_optionSome (budget_id (.refl _)))
    let par := inverseSelectionAt copyActionParams 3 2 root
      (.back (.select (.entered r [])) (.select (some 1)))
    r.terminal.sourceReturn copyActionParams 3 2 root motion.back r.incoming 1 = some 5 ∧
      body.RunsTo par reply (body.start par, none) (7, 1, true) (none, 7, 1, true) := by
  intro root r motion accept oracle reply body par
  have move : r.terminal.sourceEntry copyActionParams 3 2 root motion.left 5 =
      some (r.incoming, 1) := by decide +kernel
  have returned := (r.terminal.sourceEntry_eq_some_iff copyActionParams 3 2 root
    motion.left motion.back motion.left_eq_some_iff).mp move
  refine ⟨returned, ?_⟩
  let keep : ℕ → ℕ → Bool := fun _ _ => false
  let resolve (c : Context 3) (_ : ℕ) := c.query.bind fun q =>
    TerminalFrame.resolveKept 3 copyActionParams.walk 3 2 q.budget keep q.producingGroup q.ordinal
  have lookup : ∀ (k : State 3) owner x,
      TerminalFrame.replay copyActionParams 3 2 root (k.records.map SourceRecord.terminal) =
        some owner →
      ((k.selectionContext owner).query.elim (none, 7, x, true) fun q =>
        ((TerminalFrame.resolveKeptProc 3 copyActionParams.walk 3 2).script q).run
          (fun r s => (reply (.inl (.inr (.inl r))) s).map (Stack.childGuardReply some) id)
          (7, x, true)) = (resolve (k.selectionContext owner) x, 7, x, true) := by
    intro k owner x _
    cases hq : (k.selectionContext owner).query with
    | none => simp [resolve, hq]
    | some q =>
      simp only [resolve, hq, Option.elim_some, Option.bind_some]
      exact TerminalFrame.run_resolveKeptProc 3 copyActionParams.walk 3 2 q
        keep _ _ rfl (fun _ _ _ _ => ⟨rfl, rfl⟩)
  let k : State 3 := .start 1
  have site : par = some ⟨k, k.selectionQuery copyActionParams 3 2 root, .inr r⟩ := rfl
  have replay : TerminalFrame.replay copyActionParams 3 2 root
      (k.records.map SourceRecord.terminal) = some root := rfl
  have miss : resolve (k.selectionContext root) 5 = none := by decide +kernel
  have rejected : (terminalGraph copyActionParams 3 2 root resolve accept motion F input).pre
      (1, .select (.entered r [])) (.select (some 1)) = none := by
    rw [terminalGraph_pre_entered copyActionParams 3 2 root resolve accept motion F input
      k r [] (some 1) 1 site]
    simp [recoverEntry, replay, returned, accept, miss]
  have run := backwardSelectionOnStack_entry_runsTo copyActionParams 3 2 root resolve accept
    motion F input id (budget_id (.refl _)) some (budget_optionSome (budget_id (.refl _)))
    reply 7 true (by intros; rfl) r [] (some 1) 1 (fun k _ x owner h => lookup k owner x h)
  dsimp only at run
  rw [rejected] at run
  exact run


open ForwardTerminal Turing.MultiTapeTM SourceTour.GuardedMotion Stack.ActiveTrail
  ContributionStack in
-- An inverse ordinal probe reads the enclosing copy's row. The inverse motion
-- still starts at the outer row and recovers its own trail from the query.
-- The waiting traversal records only its command and adds no row scope.
example {α Par : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool}
    (ordinary : ProcSystem ea ep (Stack.encCall (OrdinalStack.encRequest 3) 3)
      (Stack.encStackReply encUnit 3) encUnit) :
    let older : SourceRecord 3 := ⟨⟨0, copyActionDescriptor.toNat 2 2⟩, none⟩
    let current : SourceRecord 3 := ⟨⟨1, copyActionDescriptor.toNat 2 2⟩, some 1⟩
    let owner : TerminalCall (OrdinalStack.Request 3) 3 :=
      .inr (.inl (.back (.select (.entered current [older])) (.select none)))
    let contour : TerminalCall (OrdinalStack.Request 3) 3 := .inr (.inr .tally)
    let ordinal : OrdinalStack.Request 3 := .inr (.inl none)
    let groupLag : Stack.Call (OrdinalStack.Request 3) 3 → Option ℕ
      | .inl (.inr (.inr (.inl (.inl (.ordinalGroup address))))) => some address.lag
      | _ => none
    let project := terminalProjection (m := 3) ordinary id
    ((project (.inl (.inl ordinal)) [owner, contour]).2.map (groupLag ∘ Prod.fst)) =
      [none, some 0] ∧
      (project (.inl (.inr (.inl .nop))) [owner, contour]).2 = [] := by
  intro older current owner contour ordinal groupLag project
  constructor
  · have projected := terminalProjection_inverse (m := 3) ordinary id
      current [older] none ordinal [contour] rfl
    change ((terminalProjection (m := 3) ordinary id (.inl (.inl ordinal)) [owner, contour]).2.map
      (groupLag ∘ Prod.fst)) = _
    have noWaiting :
        (terminalProjection (m := 3) ordinary id (.inr (.inl .idle)) [contour]).2 = [] := by
      rfl
    rw [projected]
    dsimp only
    rw [noWaiting, List.append_nil, List.map_map]
    change (TerminalFrame.scopeRequests 3 3 [⟨0, copyActionDescriptor.toNat 2 2⟩]).map
      (fun r => groupLag (.inl (.inr (.inr (.inl (.inl r)))))) = _
    dsimp only [groupLag]
    decide +kernel
  · exact congrArg Prod.snd
      (terminalProjection_motion (m := 3) ordinary id (.back (.select (.entered current [older]))
        (.select none)) (.inl .nop) [contour])

open ForwardTerminal Turing.MultiTapeTM SourceTour.GuardedMotion Stack.ActiveTrail in
-- Finite completion tokens precede the arrivals for that descriptor.
-- A malformed group lag and a token on an arrival both stop the scan.
example :
    let root : Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, 0⟩⟩⟩
    let scan (forward : Bool) :=
      terminalSearch copyActionParams 3 2 root 2 forward (.complete [] : TerminalState 3)
    let f : TerminalFrame := ⟨0, 0⟩
    let first := TerminalIndex.terminal (K := 3) (.completion f) none
    let last := TerminalIndex.terminal (K := 3) (.completion f) (some 2)
    let arrival := TerminalIndex.terminal (K := 3) (.arrival f 0) none
    let frame : Tour.Frame (TerminalState 3) (TerminalIndex 3) :=
      ⟨.tallyBack, 3, 0, .complete [], .enter⟩
    terminalAct copyActionParams 3 2 root 2 3 frame none =
        .inl ({frame with sub := .ask first}, .idle) ∧
      scan true none = .ask first ∧
      scan true (some first) = .ask (.terminal (.completion f) (some 0)) ∧
      scan true (some last) = .ask arrival ∧
      scan false (some arrival) = .ask last ∧
      scan false (some (.terminal (.completion f) (some 0))) = .ask first ∧
      scan true (some (.terminal (.completion ⟨1, 0⟩) none)) = .exit ∧
      scan true (some (.terminal (.arrival f 0) (some 0))) = .exit := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open ForwardTerminal Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity SourceTour.GuardedMotion ContributionStack in
-- Exercise the combined lookup and entry through the common reply type.
-- Only a selected recursive descriptor at the matching port can advance the cursor.
-- A root rejection sends both inverses and returns at the original cursor.
example {P : Type} {ep : P ↪ List Bool}
    (ordinary : ProcSystem encUnit ep (Stack.encCall (OrdinalStack.encRequest 3) 3)
      (Stack.encStackReply (OrdinalStack.encReply 3) 3) encNat) :
    let child : SourceTour.PairedChild 3 3 :=
      ⟨⟨storedBin, 1, fun _ => (fun _ => 0, fun _ => 0), 0⟩, true, 0, 11, 0⟩
    let inner : SourceRecord 3 := ⟨⟨1, 13⟩, none⟩
    let outer : SourceRecord 3 := ⟨⟨0, 4⟩, some 2⟩
    let reply (keep : Option ℕ) :
        Stack.Call (OrdinalStack.Request 3) 3 → ℕ → Stack.StackReply (OrdinalStack.Reply 3) 3 × ℕ
      | .inl (.inr (.inl (some r))), x =>
        (.inl (.inr (.inl (if keep = some r.candidate then some 0 else none))), x)
      | .inr (.inl (.step (.source o [some i]))), x =>
        if i = 2 then (Stack.motionReply (some (.inr (.motion (.source o)))), x + 7)
        else (Stack.motionReply none, x)
      | .inr (.inl (.pre (.motion (.source o)) (.entry none))), x =>
        if o.stack = [inner.terminal, outer.terminal] then
          (Stack.motionReply (some (.inr (.source o [none]))), x - 5)
        else (Stack.motionReply none, x)
      | .inr (.inl (.pre (.motion (.source o)) (.entry (some i)))), x =>
        if i = 2 ∧ o.stack = [outer.terminal] then
          (Stack.motionReply (some (.inr (.source o [some i]))), x - 7)
        else (Stack.motionReply none, x)
      | _, x => (Stack.motionReply none, x)
    let descend :
        Stack.DescentCall (OrdinalStack.Request 3) 3 → ℕ →
          Stack.DescentReply (OrdinalStack.Reply 3) 3 × ℕ
      | .inl q, x => (reply (some 4) q x).map Sum.inl id
      | .inr (some f), x =>
        if f = outer.terminal then (.inr ⟨[inner], none⟩, x + 5)
        else (.inr ⟨[], none⟩, x)
      | .inr none, x => (.inr ⟨[], none⟩, x)
    let body := Stack.sourceDescentOnStack id (budget_id (.refl _)) some
      (budget_optionSome (budget_id (.refl _))) 0 1
    let undo := Stack.unwindSourceOnStack
      (eq := OrdinalStack.encRequest 3) (eb := OrdinalStack.encReply 3) (K := 3)
    let k := Stack.prepareSourceOnStack id (budget_id (.refl _)) some
      (budget_optionSome (budget_id (.refl _))) 0 1
    k.RunsTo child (reply (some 4)) (k.start child, none) 4 (some (.inr ⟨⟨0, 4⟩, some 2⟩), 11) ∧
      k.RunsTo child (reply (some 8)) (k.start child, none) 4 (some (.inl ⟨0, 8⟩), 4) ∧
      k.RunsTo child (reply none) (k.start child, none) 4 (none, 4) ∧
      body.RunsTo child descend (body.start child, none) 4 (⟨[inner, outer], none⟩, 16) ∧
      undo.RunsTo [outer] (reply (some 4)) (undo.start [outer], none) 11 (true, 4) ∧
    let sys := Stack.withSourceDescent (fun _ => child.context) (budget_const child.context)
      id (budget_id (.refl _)) some (budget_optionSome (budget_id (.refl _))) 0 1
      ordinary (fun _ => []) (budget_const []) (by decide)
    let kind := Stack.sourceDescentKind (fun _ => child.context) (budget_const child.context)
      id (budget_id (.refl _)) some (budget_optionSome (budget_id (.refl _))) 0 1
      ordinary (fun _ => []) (budget_const []) (by decide) true
    let params := sys.par ((.inr none, []), ())
    let root := sys.proc kind
    params.2 = some child ∧
      root.RunsTo params descend (root.start params, none) 4 (.inr ⟨[], none⟩, 4) := by
  intro child inner outer reply descend body undo k
  have productRun : k.RunsTo child (reply (some 4)) (k.start child, none) 4
      (some (.inr outer), 11) := by
    have run := Stack.prepareSourceOnStack_runsTo id (budget_id (.refl _)) some
      (budget_optionSome (budget_id (.refl _))) 0 1 child (reply (some 4)) 4 (some ⟨0, 4⟩)
      rfl (by decide +kernel)
    have kind : (DescriptorTerminal.kindAt 3 4).isSome = true := by decide +kernel
    have entry : ((SourceTour.selectedEntryProc 3).script ⟨0, 4⟩).run
        (fun q live => (reply (some 4) (.inr (.inl q)) live).map Stack.decodeMotion id)
        4 = (some (some 2), 11) := by decide +kernel
    simp only [Stack.selectedEntryResult, kind, ↓reduceIte, entry, Option.map_some] at run
    exact run
  have ordinaryReply : (fun q x => (descend (.inl q) x).map Stack.motionDuringDescent id) =
      reply (some 4) := by
    funext q x
    change ((reply (some 4) q x).map Sum.inl id).map Stack.motionDuringDescent id = _
    cases reply (some 4) q x
    rfl
  have down : body.RunsTo child descend (body.start child, none) 4
      (⟨[inner, outer], none⟩, 16) := by
    have run := Stack.sourceDescentOnStack_runsTo id (budget_id (.refl _)) some
      (budget_optionSome (budget_id (.refl _))) 0 1 child descend 4 11 (some (.inr outer))
    have entered := run (by rw [ordinaryReply]; exact productRun) rfl
    have hchild : descend (.inr (some outer.terminal)) 11 = (.inr ⟨[inner], none⟩, 16) := by
      change (if outer.terminal = outer.terminal then (Sum.inr ⟨[inner], none⟩, 11 + 5)
        else (Sum.inr ⟨[], none⟩, 11) : Stack.DescentReply (OrdinalStack.Reply 3) 3 × ℕ) = _
      rw [ite_eq_left rfl]
    have result : Stack.sourceDescentResult (some (.inr outer)) descend 11 =
        (⟨[inner, outer], none⟩, 16) := by
      rw [Stack.sourceDescentResult, hchild]
      rfl
    rwa [result] at entered
  refine ⟨productRun, ?_, ?_, down, ?_, ?_⟩
  · have run := Stack.prepareSourceOnStack_runsTo id (budget_id (.refl _)) some
      (budget_optionSome (budget_id (.refl _))) 0 1 child (reply (some 8)) 4 (some ⟨0, 8⟩)
      rfl (by decide +kernel)
    have kind : (DescriptorTerminal.kindAt 3 8).isSome = false := by decide +kernel
    simp only [Stack.selectedEntryResult, kind, Bool.false_eq_true, ↓reduceIte] at run
    exact run
  · exact Stack.prepareSourceOnStack_runsTo id (budget_id (.refl _)) some
      (budget_optionSome (budget_id (.refl _))) 0 1 child (reply none) 4 none
      rfl (by decide +kernel)
  · have run := Stack.unwindSourceOnStack_runsTo (eq := OrdinalStack.encRequest 3)
      (eb := OrdinalStack.encReply 3) [outer] (reply (some 4)) 11
    have result : Stack.sourceUnwindResult (reply (some 4)) [outer] 11 = (true, 4) := by
      decide +kernel
    rwa [result] at run
  · intro sys kind params root
    have replay : params.2 = some child := by rfl
    refine ⟨replay, ?_⟩
    apply Stack.rootSourceDescent_recovers (child := child) (records := [inner, outer])
      (middle := 16) (waiting := []) (a := ())
    · exact replay
    · exact down
    · rw [ordinaryReply]
      have run := Stack.unwindSourceOnStack_runsTo (eq := OrdinalStack.encRequest 3)
        (eb := OrdinalStack.encReply 3) [inner, outer] (reply (some 4)) 16
      have restored : Stack.sourceUnwindResult (reply (some 4)) [inner, outer] 16 = (true, 4) := by
        decide +kernel
      rwa [restored] at run

open ForwardTerminal Turing.MultiTapeTM Cslib.Complexity SourceTour.GuardedMotion in
-- The first inverse needs both addresses to reconstruct its owner.
-- The second inverse receives only the outer record and its own saved port.
-- Both sibling counts run at their own cursor. Their sum saturates before the last inverse.
example :
    let inner : SourceRecord 3 := ⟨⟨1, 13⟩, none⟩
    let outer : SourceRecord 3 := ⟨⟨0, 4⟩, some 2⟩
    let reply (reject : Bool) : Stack.Call Unit 3 → ℕ × ℕ × Bool →
        Stack.StackReply Unit 3 × ℕ × ℕ × Bool
      | .inr (.inl (.pre (.motion (.source o)) (.entry none))), (w, x, c) =>
        if !reject && decide (o.stack = [inner.terminal, outer.terminal]) then
          (Stack.motionReply (some (.inr (.source o [none]))), w, x - 5, c)
        else (Stack.motionReply none, w, x, c)
      | .inr (.inl (.pre (.motion (.source o)) (.entry (some i)))), (w, x, c) =>
        if i = 2 ∧ o.stack = [outer.terminal] then
          (Stack.motionReply (some (.inr (.source o [some i]))), w, x - 7, c)
        else (Stack.motionReply none, w, x, c)
      | _, s => (Stack.motionReply none, s)
    let k := Stack.unwindSourceOnStack (K := 3) (eq := encUnit) (eb := encUnit)
    let records := [inner, outer]
    let live := (99, 16, true)
    let tally := Stack.tallyUnwindOnStack (K := 3) (eq := encUnit) (eb := encUnit)
    let tallyReply : Stack.SourceTallyCall Unit 3 → ℕ × ℕ × Bool →
        Stack.StackReply Unit 3 × ℕ × ℕ × Bool
      | .inl q, s => reply false q s
      | .inr pending, (w, x, c) =>
        if pending.length = 2 ∧ x = 16 then (Stack.motionReply (some (.inl 3)), w, x, c)
        else if pending.length = 1 ∧ x = 11 then (Stack.motionReply (some (.inl 2)), w, x, c)
        else (Stack.motionReply none, w, x, c)
    k.RunsTo records (reply false) (k.start records, none) live (true, 99, 4, true) ∧
      k.RunsTo records (reply true) (k.start records, none) live (false, live) ∧
      tally.RunsTo records tallyReply (tally.start records, none) live (some 4, 99, 4, true) := by
  intro inner outer reply k records live tally tallyReply
  have success := Stack.unwindSourceOnStack_runsTo (eq := encUnit) (eb := encUnit)
    records (reply false) live
  have reject := Stack.unwindSourceOnStack_runsTo (eq := encUnit) (eb := encUnit)
    records (reply true) live
  have hsuccess : Stack.sourceUnwindResult (reply false) records live = (true, 99, 4, true) := by
    decide +kernel
  have hreject : Stack.sourceUnwindResult (reply true) records live = (false, live) := by
    decide +kernel
  rw [hsuccess] at success
  rw [hreject] at reject
  refine ⟨success, reject, ?_⟩
  let state (pending : List (SourceRecord 3)) : ℕ × ℕ × Bool :=
    (99, if pending.length = 2 then 16 else if pending.length = 1 then 11 else 4, true)
  let count (_ : SourceRecord 3) (older : List (SourceRecord 3)) := older.length + 2
  have suffixes (r : SourceRecord 3) (older : List (SourceRecord 3))
      (hs : r :: older <:+ records) :
      (r = inner ∧ older = [outer]) ∨ (r = outer ∧ older = []) := by
    change r :: older <:+ [inner, outer] at hs
    rcases List.suffix_cons_iff.mp hs with eq | hs
    · exact .inl (List.cons.inj eq)
    · rcases List.suffix_cons_iff.mp hs with eq | hs
      · exact .inr (List.cons.inj eq)
      · cases List.suffix_nil.mp hs
  have run := Stack.tallyUnwindOnStack_runsTo (eq := encUnit) (eb := encUnit)
    records tallyReply state count
  apply run
  · intro r older hs
    rcases suffixes r older hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro r older hs
    rcases suffixes r older hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨.source ⟨[inner.terminal, outer.terminal], ⟨0, 0⟩⟩ [none], ?_⟩
      rfl
    · refine ⟨.source ⟨[outer.terminal], ⟨0, 0⟩⟩ [some 2], ?_⟩
      rfl

open ForwardTerminal Turing.MultiTapeTM SourceTour.GuardedMotion in
-- A source descent that enters no records needs no sibling or inverse request.
-- Any request would change the cursor in this oracle.
example (child : SourceTour.PairedChild 3 3) :
    let k := Stack.nativeTallyUnwindOnStack (eq := encUnit) (eb := encUnit)
      params 3 2 4 44 (by decide) (by decide)
    let reply (_ : Stack.Call Unit 3) (x : ℕ) := (Stack.motionReply (B := Unit) none, x + 1)
    k.RunsTo (child, []) reply (k.start (child, []), none) 5 (some 0, 5) := by
  intro k reply
  apply Stack.nativeTallyUnwindOnStack_runsTo (state := fun _ => 5) (count := fun _ _ => 0)
  all_goals
    intro r older h
    cases List.suffix_nil.mp h

open ForwardTerminal SourceTour in
-- Motion inside a retained trail replays only the focused suffix.
-- An inverse issued after dropping the inner record names that same suffix at offset zero.
example :
    let inner : TerminalFrame := ⟨1, 13⟩
    let outer : SourceRecord 3 := ⟨⟨0, 4⟩, some 2⟩
    let o : ExactOrigin := ⟨[inner, outer.terminal], ⟨0, 0⟩⟩
    let probe : Query 3 := .pre (atSource o [none]) (.entry (some 2))
    let pieces (q : Query 3) := (pairedAddress q).map fun a =>
      (a.origin.stack.take a.offset, a.origin.stack.drop a.offset)
    pieces probe = some ([inner], [outer.terminal]) ∧
      pieces (returnStackQuery outer []) = some ([], [outer.terminal]) := by
  intro inner outer o probe pieces
  refine ⟨?_, ?_⟩
  · decide +kernel
  · change (pairedAddress (returnStackQuery outer [])).map _ = _
    simp [returnStackQuery_pairedAddress, outer]

open ForwardTerminal Turing.MultiTapeTM in
-- A shortened root has no exact move. The suffix skips the chosen port and
-- earlier ports at the root, but does not skip candidates inside a sibling.
example :
    let o : ExactOrigin := ⟨[⟨1, 13⟩, ⟨0, 4⟩], ⟨0, 0⟩⟩
    let root : SourceTour.Node 3 := SourceTour.atSource o []
    let child : SourceTour.Node 3 := SourceTour.atSource o [some 2]
    let allowed := SourceTour.siblingQueryAllowed (some 1 : Option (Fin 3))
    allowed (.step root) = false ∧
      allowed (.pre root (.entry none)) = false ∧
      allowed (.pre root (.entry (some 1))) = false ∧
      allowed (.pre root (.entry (some 2))) = true ∧
      allowed (.pre child (.entry none)) = true ∧
      allowed (.step child) = true := by
  decide +kernel

open ForwardTerminal ForwardTerminal.ContributionStack Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity SourceTour.GuardedMotion in
-- Both scoped passes use the input precision roof and retain the same detector request.
-- The predecessor pass at zero stays at zero.
example (F : PairedTimeLayerFamily encUnit) (e : NumExpr RowOutputInput)
    (row : ProcSystem encUnit encUnit (RowOutputStack.encRequest e 3) (OrdinalStack.encReply 3)
      (encPair encNat encBool))
    (forward : Stack.ProductRowProc (ScoreStack.encRequest e 3 3) (ScoreStack.encReply 3 3) 3 3) :
    let scope : DetectorScope := ⟨⟨true, 1⟩, 2, []⟩
    let rank (t : ℕ) : ScoreStack.BucketRank.RankEntry
        (Stack.ActiveTrail.TerminalCall (ScoreStack.StackRequest e 3 3) 3) :=
      ⟨t, some (Stack.ActiveTrail.detectorScopeCall e 3 3 scope)⟩
    let mode : Option e.ScheduledNode := some ⟨.main e, e.main_mem_nodes⟩
    let read (t : ℕ) (previous : Bool) :=
      (Stack.ActiveTrail.nativeScoredRankPassParams encBool e F row
        (fun _ => (default : Context 3)) (budget_const default) forward params
        0 1 20 (by decide) (by decide) .auxiliary 1 0 0 2
        (fun _ : Unit => 3) (budget_const 3) mode (rank t) previous () []).place
    let callers := Stack.ActiveTrail.nativeScoredRankRowWaiting encBool e F row
      (fun _ => (default : Context 3)) (budget_const default) forward params
      0 1 20 (by decide) (by decide) .auxiliary 1 0 0 2
      (fun _ : Unit => 3) (budget_const 3) mode [(.inr (.inl (rank 9)), none)]
    read 9 false = 3 ∧ read 9 true = 2 ∧ read 0 true = 0 ∧
      callers.map Prod.fst = [.inl (.inr (.inr (.inl (.inl (.detectorScope scope)))))] := by
  intro scope rank mode read callers
  have selected (t : ℕ) (previous : Bool) :
      read t previous = (if previous then min t 3 - 1 else min t 3) :=
    (Stack.ActiveTrail.nativeScoredRankPassParams_replay encBool e F row
      (fun _ => (default : Context 3)) (budget_const default) forward params
      0 1 20 (by decide) (by decide) .auxiliary 1 0 0 2
      (fun _ : Unit => 3) (budget_const 3) mode (rank t) previous () []).1
  have scopedRows := Stack.ActiveTrail.nativeScoredRankRowWaiting_detector encBool e F row
    (fun _ => (default : Context 3)) (budget_const default) forward params
    0 1 20 (by decide) (by decide) .auxiliary 1 0 0 2
    (fun _ : Unit => 3) (budget_const 3) mode 9 scope []
  exact ⟨selected 9 false, selected 9 true, selected 0 true,
      congrArg (List.map Prod.fst) scopedRows⟩

open Cslib.SignedDigitStream NumExpr Turing.MultiTapeTM Matrix.FourthRootHierarchyParams in
-- A rejected copy answers zero even if a numeric callback would change the shared state.
example :
    let e := copyWeightedExpr false concreteParams.k
    let ctx := ScheduleContext.root e 2 1
    let k := copyWeightedRootProc false concreteParams.k
    let read : Option e.RelativeOperandCall → ℕ → Dig × ℕ := fun _ s => (toDig 1, s + 1)
    k.raw.RunsTo (false, ctx) read (k.start (false, ctx), none) 5 (zeroDig, 5) := by
  dsimp only
  exact copyWeightedRootProc_runsTo false false concreteParams.k 2 1 (by decide)
    (fun _ => toDig 1) (fun _ _ => toDig 1) 5 _ (by simp)

open Cslib.SignedDigitStream Turing.MultiTapeTM in
-- A copy reads at the source parent and restores both registers. A wrong source
-- symbol or a missing selected row returns zero before moving.
example :
    let row : RowCallData 3 := ⟨copyActionTask, 1, env, 0⟩
    let read (_ : RowCallData 3) (s : ℕ × ℕ) :=
      if s.1 = 1 then (toDig 1, s) else (toDig 1, s.1, s.2 + 1)
    let proc := CopyParentRead.proc zeroDig
    let run (selected : Option (RowCallData 3)) (x : ℕ) :=
      (proc.script ()).run (copyPortParentOracle 11 (1 : Fin 4) selected read) (x, 7)
    run (some row) 5 = (toDig 1, 5, 7) ∧ run (some row) 6 = (zeroDig, 6, 7) ∧
      run none 5 = (zeroDig, 5, 7) := by
  dsimp only [copyPortParentOracle]
  simp only [CopyParentRead.run_proc]
  decide

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace in
-- An ordinary host controller can call a copy entry. The entry suspends
-- on its host action without changing the live cursor. The charged run
-- then executes all three actions, each advancing the test state once.
example :
    let request := encSum encBool (encFinite CopyParentRead.Request)
    let reply := encFinite (CopyParentRead.Answer Bool)
    let startKind : (Bool ⊕ CopyParentRead.Request) → Option Unit :=
      Sum.elim (fun b => if b then none else some ()) (fun _ => none)
    let leafReply : (Bool ⊕ CopyParentRead.Request) → CopyParentRead.Answer Bool
      | .inr .read => .inr true
      | _ => .inl true
    let host : ProcSystem encUnit encUnit request reply encNat :=
      { κ := Unit
        finite := inferInstance
        kind := startKind
        proc _ := (Proc.ask (fun _ => .inl true) Prod.snd
          (budget_const _) (snd encUnit reply)).raw
        par _ := ()
        leaf x := (leafReply x.1.1.1, min (x.1.2 + 1) 8)
        kind_space := budget_finite startKind (budget_id (.refl _))
        par_space := budget_const ()
        leaf_space := budget_prod (budget_comp_linear
          (budget_finite leafReply (budget_id (.refl _)))
          (budget_registers (.refl _ : CoversContext _ _ _)).fst'.fst')
          (budget_natMin (budget_natAdd
            (budget_registers (.refl _ : CoversContext _ _ _)).snd' (budget_const 1))
            (budget_const 8)) }
    let isEntry : (Bool ⊕ CopyParentRead.Request) → Bool := Sum.elim id fun _ => false
    let sys := CopyParentRead.withHostStack host isEntry
      (budget_finite isEntry (budget_id (.refl _))) false Sum.inr id
      (budget_id (.refl _)) Sum.inr
      (budget_finite Sum.inr (budget_id (.refl _)))
    let hostStep := sys.body (((((.inl false, none), none), []), 5), ())
    let copyStep := sys.body (((((.inl true, none), none), [(.inl false, none)]), 5), ())
    let moved := sys.body (((((.inr .enter, none), none), [(.inl true, none)]), 5), ())
    hostStep.1.elim (fun next => some next.2.1) (fun _ => none) = some (.inl true) ∧
      copyStep.1.elim (fun next => some next.2.1) (fun _ => none) = some (.inr .enter) ∧
      copyStep.2 = 5 ∧ moved.2 = 6 ∧
      ∃ W budget, Calls sys.body sys.encFrame encNat () W [] (((.inl true, none), none), 5)
        budget (.inr true, 8) (fun _ => True) := by
  intro request reply startKind leafReply host isEntry sys hostStep copyStep moved
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  let cert := CopyParentRead.withHostStack_entryRun host isEntry
    (budget_finite isEntry (budget_id (.refl _))) false Sum.inr id
    (budget_id (.refl _)) Sum.inr (budget_finite Sum.inr (budget_id (.refl _))) (.inl true) rfl
  let entrySize (q : Bool ⊕ CopyParentRead.Request) := (sys.encFrame (q, none)).length
  let charge := 2 * (request (.inl true)).length + cert.overhead
  let W := charge + entrySize (.inl true) + entrySize (.inr .enter) +
    entrySize (.inr .read) + entrySize (.inr .restore) + (encNat 8).length
  let wide (q : Bool ⊕ CopyParentRead.Request) (s : ℕ) :
      CopyParentRead.Answer Bool × ℕ := (leafReply q, min (s + 1) 8)
  refine ⟨W, charge, ?_⟩
  apply cert.calls () [] 5 (true, 8) wide (· ≤ 8) (fun _ => True) W charge (fun _ => 0)
  · exact (CopyParentRead.proc false).runsTo_raw () (fun action s => wide (.inr action) s) 5
  · change entrySize (.inl true) ≤ W
    dsimp only [W]
    omega
  · dsimp only [W]; omega
  · intro state hstate
    have bound := Turing.MultiTapeTM.length_encNat_mono hstate
    dsimp only [W]
    omega
  · decide
  · trivial
  · intro _
    exact Nat.le_refl _
  · intro action saved state _ _ hstate
    refine ⟨Nat.min_le_right .., .ret ?_ ?_ ?_ trivial⟩
    · cases action <;> rfl
    · change entrySize (.inr action) ≤ W
      cases action <;> dsimp only [W] <;> omega
    · have bounded := Turing.MultiTapeTM.length_encNat_mono hstate
      change (encNat state).length ≤ W
      dsimp only [W]
      omega

open ForwardTerminal ForwardTerminal.ContributionStack in
-- A numbered copy read recovers its symbol and digit through the waiting contribution.
-- The restored cursor uses the same symbol. Missing owners and out-of-range moves reject.
example :
    let number := copyActionDescriptor.toNat 2 2
    let context : Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, number⟩⟩⟩
    let pos : Invocation 3 3 := ⟨context, .row .enter, none, .test, [], 3⟩
    let request (value : Bool) (owner : Option Call) : Parameters 3 3 :=
      ⟨pos, operandRoute 9 value 7, owner, none⟩
    let pick (i : Parameters 3 3) := i.copyValueRead copyActionParams 3 0 2 32
    let owner : Option Call := some ⟨0, number, 9⟩
    let move (i : Parameters 3 3) := i.copyValueMove copyActionParams 3 0 2 32
    (pick (request true owner)).map (fun q => (q.symbol.val, q.place)) = some (1, 7) ∧
      (pick (request false owner)).isNone ∧ (pick (request true none)).isNone ∧
      move (request true owner) false 5 = (true, 1) ∧
      move (request true owner) true 1 = (true, 5) ∧
      move (request true owner) false 6 = (false, 6) ∧
      move (request true owner) false 13 = (false, 13) ∧
      move (request true owner) true 3 = (false, 3) ∧
      move (request true none) true 1 = (false, 1) := by
  decide +kernel

open ForwardTerminal ForwardTerminal.ContributionStack RowOutputStack.ValueOperand in
-- A detector leaf keeps the moved copy's source suffix and reduced clock.
-- Its address still recovers the requested place from the waiting copy.
-- The reduced rank pays for 66 units per digit place and a positive frame charge.
example :
    let number := copyActionDescriptor.toNat 2 2
    let ctx : Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, number⟩⟩⟩
    let invocation : Invocation 3 3 := ⟨ctx, .row .enter, none, .test, [], 3⟩
    let request : Parameters 3 3 :=
      ⟨invocation, operandRoute 9 true 7, some ⟨0, number, 9⟩, none⟩
    ((request.copyValueRead copyActionParams 3 0 2 32).map fun read =>
      let address := ScopedPort.copy number read.child.port read.place 9
      let replayed := (copyValueScope (K := 3) address.descriptor address.ordinal).foldr
        (fun q c => c.step copyActionParams 3 2 q) ctx
      let call := (CopyWeightedInput.detector 2).lowerCall read.child
      (address.placeAt read.place, replayed.query.map (·.budget),
        replayed.row.map (·.task.frame.ss),
        call.elim (fun _ => []) (·.task.ss))) =
      some (some 9, some 1, some [1], [1]) ∧
    ∃ read, request.copyValueRead copyActionParams 3 0 2 32 = some read ∧
      let target : Context 3 := ⟨11, copyActionParams.roof, some (Row.ofCall read.child)⟩
      ∀ tier : Fin 2048,
        21 + (66 * read.place + 800 * target.rankAt tier) ≤ 66 * 9 + 800 * request.rank := by
  intro number ctx invocation request
  refine ⟨by decide +kernel, ?_⟩
  have picked : (request.copyValueRead copyActionParams 3 0 2 32).isSome := by decide +kernel
  obtain ⟨read, selected⟩ := Option.isSome_iff_exists.mp picked
  have valid : request.forward.base.ValidGroup := by
    intro r hr
    have answer : r = ⟨copyActionTask, env, ⟨3, 0, number⟩⟩ := Option.some.inj hr.symm
    subst r
    decide
  refine ⟨read, selected, fun tier => ?_⟩
  obtain ⟨r, origin, _, row, own, _, _, _, _, charge⟩ :=
    Parameters.copyValueRead_rank copyActionParams 3 0 2 32 selected valid
  have rowEq : r = ⟨copyActionTask, env, ⟨3, 0, number⟩⟩ := Option.some.inj row.symm
  have originEq : origin = ⟨0, number, 9⟩ := Option.some.inj own.symm
  subst r origin
  exact (charge tier).2 66 800 21 (by decide)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  ForwardTerminal ForwardTerminal.ContributionStack in
-- A selected numbered copy uses the same dispatcher as ordinary value operands.
-- The reserved entry starts the parent controller on that stack.
example :
    let number := copyActionDescriptor.toNat 2 2
    let context : Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, number⟩⟩⟩
    let pos : Invocation 3 3 := ⟨context, .row .enter, none, .test, [], 3⟩
    let value : Parameters 3 3 := ⟨pos, operandRoute 9 true 7, some ⟨0, number, 9⟩, none⟩
    let expr : NumExpr RowOutputInput := .leaf .first
    let layout := RowOutputStack.ValueOperand.rowLayout expr 3
    let base := operandTestBase expr value
    let motion : RowOutputStack.ValueOperand.CopyMotion encNat (OrdinalStack.encReply 3) :=
      { cursor := id
        reply := fun (_, moved) => (.inl moved.1, moved.2)
        cursor_space := budget_id (.refl _)
        reply_space :=
          let moved := snd encNat encCopyMove
          budget_prod (budget_sumInl moved.fst') moved.snd' }
    let host := RowOutputStack.ValueOperand.dispatchSystem base layout copyActionParams 3 0 2 32
      id (budget_id (.refl _)) true (some motion)
    let entry : RowOutputStack.ValueOperand.Call (RowOutputStack.Request expr 3) :=
      .inr (.inl (.inl true))
    let ordinary : RowOutputStack.ValueOperand.Call (RowOutputStack.Request expr 3) :=
      .inl (.inl (.inr (.inr (operandRoute 9 true 7))))
    let action := RowOutputStack.ValueOperand.copyAction (Q := RowOutputStack.Request expr 3)
    let decode : OrdinalStack.Reply 3 → CopyParentRead.Answer Dig :=
      Sum.elim Sum.inl (fun _ => .inr zeroDig)
    let result (d : Dig) : OrdinalStack.Reply 3 := .inr (.inr (.inr d))
    let sys := CopyParentRead.withHostStack host RowOutputStack.ValueOperand.isCopyEntry
      (RowOutputStack.ValueOperand.isCopyEntry_space (RowOutputStack.encRequest expr 3))
      zeroDig action decode
      (sumElim (budget_finite (fun b : Bool => (Sum.inl b : CopyParentRead.Answer Dig))
        (budget_id (.refl _))) (budget_const (.inr zeroDig : CopyParentRead.Answer Dig))) result
      (budget_finite result (budget_id (.refl _)))
    let picked := sys.body (((((ordinary, none), none), []), 5), ())
    let opened := sys.body (((((entry, none), none), [(ordinary, none)]), 5), ())
    let owner := RowOutputStack.ValueOperand.copyOwner base layout copyActionParams 3 0 2 32
      id (budget_id (.refl _))
    let forward := sys.body (((((action .enter, none), none),
      [(entry, none), (ordinary, none)]), 5), ())
    let back := sys.body (((((action .restore, none), none),
      [(entry, none), (ordinary, none)]), 1), ())
    let weighted := sys.body (((((action .read, none), none),
      [(entry, none), (ordinary, none)]), 1), ())
    let rejected := sys.body (((((action .read, none), none), [(ordinary, none)]), 1), ())
    let malformed := sys.body (((((action .enter, none), none), [(ordinary, none)]), 5), ())
    let readOwner := RowOutputStack.ValueOperand.copyReadOwner base layout copyActionParams
      3 0 2 32 id (budget_id (.refl _))
    let numericOwner := RowOutputStack.ValueOperand.copyNumericOwner base layout copyActionParams
      3 0 2 32 id (budget_id (.refl _)) (copyEnabled := true) (motion := some motion)
    picked.1.elim (fun next => some next.2.1) (fun _ => none) = some entry ∧
      opened.1.elim (fun next => some next.2.1) (fun _ => none) = some (action .enter) ∧
      owner [(entry, none), (ordinary, none)] = some (.inl (.inr (.inr
        (operandRoute 9 true 7))), []) ∧ owner [(ordinary, none)] = none ∧
      forward.2 = 1 ∧ back.2 = 5 ∧ malformed.2 = 5 ∧
      weighted.1.elim (fun next => some next.2.1) (fun _ => none) =
        some (RowOutputStack.ValueOperand.copyNumericRoot false) ∧ weighted.2 = 1 ∧
      rejected.1.elim (fun next => some next.2.1) (fun _ => none) = none ∧
      (readOwner [(entry, none), (ordinary, none)] ()).map (fun q => (q.symbol.val, q.place)) =
        some (1, 7) ∧
      (numericOwner [(action .read, none), (entry, none), (ordinary, none)] ()).map
        (fun q => (q.symbol.val, q.place)) = some (1, 7) ∧
      numericOwner [(entry, none), (ordinary, none)] () = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  ForwardTerminal ForwardTerminal.ContributionStack in
-- A relative copy read reuses the ordinary root and exposes its scope to
-- descendants. An offset below digit zero rejects before entering the host.
example :
    let descriptor := copyActionDescriptor.toNat 2 2
    let ctx : Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, 0⟩⟩⟩
    let invocation : Invocation 3 3 := ⟨ctx, .row .enter, none, .test, [], 3⟩
    let i : Parameters 3 3 :=
      ⟨invocation, operandRoute 9 true 7, some ⟨0, descriptor, 9⟩, none⟩
    let expr : NumExpr RowOutputInput := .leaf .first
    let rowLayout := RowOutputStack.ValueOperand.rowLayout expr 3
    let layout := { rowLayout with
      detectorEntry := fun (i, t) => rowLayout.entry ⟨0, i, t⟩
      detectorEntry_space := budget_comp_linear (g := rowLayout.entry) rowLayout.entry_space
        (encSinglePortOperand_mk_budget (budget_const 0) (fst encNat encNat) (snd encNat encNat)) }
    let base := operandTestBase expr i
    let sys := RowOutputStack.ValueOperand.dispatchSystem base layout copyActionParams 3 0 2 32
      id (budget_id (.refl _)) true none
    let origin : ContributionStack.Call := ⟨0, descriptor, 9⟩
    let waiting : List sys.Frame :=
      [(RowOutputStack.ValueOperand.copyNumericRoot false, none),
       (RowOutputStack.ValueOperand.copyAction .read, none),
       (.inr (.inl (.inl true)), none),
       (.inl (.inl (.inr (.inr (operandRoute 9 true 7)))), none),
       (.inl (.inl (.inr (.inr (.inr (.inl origin))))), none)]
    let copyPort := RowOutputStack.ValueOperand.ScopedPort.copy descriptor 0 7 11
    let child : RowOutputStack.ValueOperand.Call (RowOutputStack.Request expr 3) :=
      .inr (.inr copyPort)
    let detector : RowOutputStack.ValueOperand.Call (RowOutputStack.Request expr 3) :=
      .inr (.inr (copyPort.withDetector 2))
    let underflow : RowOutputStack.ValueOperand.Call (RowOutputStack.Request expr 3) :=
      .inr (.inr ⟨descriptor, 0, none, some ⟨1, false, 8⟩⟩)
    let older := RowOutputStack.ValueOperand.ordinaryWaiting base layout copyActionParams
      3 0 2 32 id (budget_id (.refl _))
    let frames := (copyValueScope (K := 3) descriptor 0).map fun r =>
      (layout.scope r, none)
    copyPort.placeAt 7 = some 11 ∧
      older ((child, none) :: waiting) = (layout.entry ⟨descriptor, 0, 11⟩, none) ::
        (frames ++ older waiting) ∧
      older ((detector, none) :: waiting) = (layout.detectorEntry (2, 11), none) ::
        (frames ++ older waiting) ∧
      older ((underflow, none) :: waiting) = older waiting ∧
      (sys.par ((underflow, waiting), ())).2 = some none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  ForwardTerminal ForwardTerminal.ContributionStack in
-- The combined scheduler installs both roots and the restoring parent controller.
-- An older primary arithmetic frame does not hide the weighted copy's owner.
-- The local movements see the operand under the suspended parent frame.
example :
    let descriptor := copyActionDescriptor.toNat 2 2
    let ctx : Context 3 := ⟨11, copyActionParams.roof,
      some ⟨copyActionTask, env, ⟨3, 0, descriptor⟩⟩⟩
    let invocation : Invocation 3 3 := ⟨ctx, .row .enter, none, .test, [], 3⟩
    let i : Parameters 3 3 :=
      ⟨invocation, operandRoute 9 true 7, some ⟨0, descriptor, 9⟩, none⟩
    let expr : NumExpr RowOutputInput := .leaf .first
    let layout := RowOutputStack.ValueOperand.rowLayout expr 3
    let base := operandTestBase expr i
    let motion : RowOutputStack.ValueOperand.CopyMotion encNat (OrdinalStack.encReply 3) :=
      { cursor := id
        reply := fun (_, moved) => (.inl moved.1, moved.2)
        cursor_space := budget_id (.refl _)
        reply_space :=
          let moved := snd encNat encCopyMove
          budget_prod (budget_sumInl moved.fst') moved.snd' }
    let encode (d : Dig) : OrdinalStack.Reply 3 := .inr (.inr (.inr d))
    let encodeSpace : ComputableInSpace encode encDig (OrdinalStack.encReply 3)
        (fun x => (encDig x).length) :=
      budget_sumInr (budget_sumInr (budget_sumInr (budget_id (.refl _))))
    let decode : OrdinalStack.Reply 3 → CopyParentRead.Answer Dig :=
      Sum.elim Sum.inl (Sum.elim (fun _ => .inl false) (Sum.elim (fun _ => .inl false) Sum.inr))
    let decodeSpace : ComputableInSpace decode (OrdinalStack.encReply 3)
        (encFinite (CopyParentRead.Answer Dig)) (fun x => (OrdinalStack.encReply 3 x).length) :=
      let reject : CopyParentRead.Answer Dig := .inl false
      sumElim (of_finite Sum.inl)
        (sumElim (budget_const reject) (sumElim (budget_const reject) (of_finite Sum.inr)))
    let weightedExpr := copyWeightedExpr false 3
    let cap := 7 + weightedExpr.height * NumExpr.gapBound weightedExpr
    let installed := RowOutputStack.ValueOperand.withCopySchedules
      base layout copyActionParams 3 0 2 32 id (budget_id (.refl _)) (fun _ => cap)
      (budget_const cap) (fun _ => none) (budget_const none) encode encodeSpace decode decodeSpace
      (fun _ => .inr (.inl (.inl false))) (budget_const _) motion
    let sys := installed.1
    let request := RowOutputStack.ValueOperand.Call (RowOutputStack.Request expr 3)
    let lift (q : request) : (request ⊕ Option (copyWeightedExpr true 3).RelativeOperandCall) ⊕
        Option (copyWeightedExpr false 3).RelativeOperandCall := .inl (.inl q)
    let copyEntry := lift (.inr (.inl (.inl true)))
    let primary := lift (RowOutputStack.ValueOperand.copyNumericRoot true)
    let weighted := lift (RowOutputStack.ValueOperand.copyNumericRoot false)
    let action a := lift (RowOutputStack.ValueOperand.copyAction a)
    let operand := lift (.inl (.inl (.inr (.inr (operandRoute 9 true 7)))))
    let openParent := sys.body (((((copyEntry, none), none), [(operand, none)]), 5), ())
    let parentSaved := openParent.1.elim Prod.fst (fun _ => (copyEntry, none))
    let enter := sys.body (((((action .enter, none), none),
      [parentSaved, (operand, none)]), 5), ())
    let read := sys.body (((((action .read, none), none),
      [parentSaved, (operand, none)]), 1), ())
    let restore := sys.body (((((action .restore, none), none),
      [parentSaved, (operand, none)]), 1), ())
    let waiting : List sys.Frame :=
      [(action .read, none), (copyEntry, none), (.inl (.inr none), none), (operand, none)]
    (sys.kind primary).isSome = true ∧ (sys.kind weighted).isSome = true ∧
      openParent.1.elim (fun next => some next.2.1) (fun _ => none) = some (action .enter) ∧
      enter.2 = 1 ∧ restore.2 = 5 ∧
      read.1.elim (fun next => some next.2.1) (fun _ => none) = some weighted ∧
      (sys.par ((weighted, waiting), ())).2.isSome = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  let e := copyWeightedExpr false 3
  have room (q : CopyValueRead 3) (symbol : q.symbol = 1) (place : q.place = 7) :
      (RowOutputStack.ValueOperand.copyReadReplay false 3 (7 + e.height * NumExpr.gapBound e)
        (some q) []).isSome = true := by
    have allowed : decide (q.symbol = 0) = false ∧
        q.place + e.height * NumExpr.gapBound e ≤ 7 + e.height * NumExpr.gapBound e :=
      ⟨by rw [symbol]; rfl, by rw [place]⟩
    simp only [RowOutputStack.ValueOperand.copyReadReplay, Option.bind_some, e, ite_eq_left allowed,
      Option.isSome_some]
  exact room _ rfl rfl

open NumExpr ForwardTerminal.ContributionStack in
-- A weighted copy replays a forward displacement into the copied row leaf.
-- A tag for the root in the same operand slot is rejected.
example :
    let e := copyWeightedExpr true 3
    let row : RowCallData 3 := ⟨copyActionTask, 1, env, 2⟩
    let owner : CopyValueRead 3 := ⟨0, row, 7⟩
    let cap := 20 + e.height * gapBound e
    let node : e.ScheduledNode := ⟨.main (.leaf .value), by
      exact .inr (.inl (NumExpr.main_mem_nodes (.leaf CopyWeightedInput.value)))⟩
    let ask : Option e.RelativeOperandCall := some ⟨node, ⟨0, true, 2⟩⟩
    let bad : Option e.RelativeOperandCall := some ⟨⟨.main e, e.main_mem_nodes⟩, ⟨0, true, 2⟩⟩
    let read q := RowOutputStack.ValueOperand.copyReadLeaf true 3
      (RowOutputStack.ValueOperand.copyReadReplay true 3 cap (some owner) [q])
    read ask = some (.inl row, 9) ∧ read bad = none := by
  intro e row owner cap node ask bad read
  let root := ScheduleContext.root e cap 7
  have room : 7 + e.height * gapBound e ≤ cap := by dsimp [cap]; omega
  have fits : 9 ≤ cap := by dsimp [cap]; omega
  have askResolves : root.resolveTagged ask = some ⟨node, false, 9⟩ := by
    change (some (⟨node, false, 9⟩ : e.OperandCall)).filter
      (fun child => decide (child.node = node)) = _
    simp
  have badRejects : root.resolveTagged bad = none := by
    change (some (⟨node, false, 9⟩ : e.OperandCall)).filter
      (fun child => decide (child.node = ⟨.main e, e.main_mem_nodes⟩)) = _
    have different : node ≠ ⟨.main e, e.main_mem_nodes⟩ := by
      intro eq
      have impossible := congrArg Subtype.val eq
      injection impossible with expr
      change NumExpr.leaf CopyWeightedInput.value = copyWeightedExpr true 3 at expr
      cases expr
    simp [different]
  have next : root.step (some ⟨node, false, 9⟩) = ⟨cap, some node, 9, 0⟩ := rfl
  have legal : (root.step (root.resolveTagged ask)).Legal cap (gapBound e) := by
    rw [askResolves, next]
    refine ⟨rfl, fits, Nat.zero_le _, ?_⟩
    intro n hn
    obtain rfl := Option.some.inj hn
    change 9 + 0 * gapBound e ≤ cap
    omega
  have decoded := ScheduleContext.stepTagged_of_legal legal
  rw [askResolves, next] at decoded
  have rejected : root.stepTagged bad = ⟨cap, none, 0, 0⟩ := by
    have idle : root.step none = ⟨cap, none, 0, 0⟩ := rfl
    simp [ScheduleContext.stepTagged, badRejects, idle]
  have run (q : Option e.RelativeOperandCall) :
      RowOutputStack.ValueOperand.copyReadReplay true 3 cap (some owner) [q] =
        some (row, root.stepTagged q) := by
    simp [RowOutputStack.ValueOperand.copyReadReplay, owner, e, room, root,
      ScheduleContext.replayTagged]
  change RowOutputStack.ValueOperand.copyReadLeaf true 3
      (RowOutputStack.ValueOperand.copyReadReplay true 3 cap (some owner) [ask]) = _ ∧
    RowOutputStack.ValueOperand.copyReadLeaf true 3
      (RowOutputStack.ValueOperand.copyReadReplay true 3 cap (some owner) [bad]) = _
  rw [run ask, run bad, decoded, rejected]
  exact ⟨rfl, rfl⟩
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  NumExpr ForwardTerminal.ContributionStack in
-- A numeric copy root selects its controller on the shared stack.
-- An earlier numeric trail is ignored below the current root.
-- The same relative request without its numeric root makes no child call.
example :
    let e := copyWeightedExpr true 3
    let row : RowCallData 3 := ⟨copyActionTask, 1, env, 2⟩
    let host : ProcSystem encUnit encBool encBool encDig encNat :=
      { κ := Empty
        finite := inferInstance
        kind _ := none
        proc k := k.elim
        par x := x.1.1
        leaf x := (toDig 1, x.1.2)
        kind_space := budget_const none
        par_space := (budget_registers (.refl _)).fst'
        leaf_space := budget_prod (budget_const _) (snd _ encNat |> fun h =>
          budget_comp_linear h (budget_registers (.refl _))) }
    let entry : Bool → Bool := id
    let encAddress := RowOutputStack.ValueOperand.encCopyReadAddress 3
    let lower (x : Bool × ((RowCallData 3 ⊕ ℕ) × ℕ)) := x.2.2 != 9
    let lowerSpace : ComputableInSpace lower (encPair encBool encAddress) encBool
        (fun x => (encPair encBool encAddress x).length) :=
      budget_boolNot (budget_natEq (snd encBool encAddress).snd' (budget_const 9))
    let ec := encScheduleContext e
    let init := ScheduleContext.root e 20 7
    let configEnc := encPair (encPair (encList host.encFrame)
      (encList (encRelativeScheduledRequest e))) encUnit
    let config (x : (List host.Frame × List (Option e.RelativeOperandCall)) × Unit) :=
      some (row, init.replayTagged x.1.2)
    let configSpace : ComputableInSpace config configEnc
        (encOption (RowOutputStack.ValueOperand.encCopyReadRegisters 3 true 3))
        (fun x => ((encPair (encList host.encFrame) (encList (encRelativeScheduledRequest e)))
          x.1).length + (encUnit x.2).length.log2) :=
      let cover : CoversContext _ encUnit _ := .refl _
      let trail := (budget_registers cover).snd'
      let replay := ScheduleContext.budget_replayTagged e (budget_const (encB := ec) init)
        trail (fun _ => by decide) (fun _ => by decide)
      budget_optionSome (budget_prod (budget_const (encB := encRowCallData) row) replay)
    let sys := RowOutputStack.ValueOperand.CopySchedule.withSchedule true 3 entry
      (budget_id (.refl _)) host true some (budget_optionSome (budget_id (.refl _)))
      id (budget_id (.refl _)) lower lowerSpace config configSpace
    let node : e.ScheduledNode := ⟨.main (.leaf .value), by
      apply Set.mem_insert_of_mem
      exact Or.inl (NumExpr.main_mem_nodes (.leaf CopyWeightedInput.value))⟩
    let request : Bool ⊕ Option e.RelativeOperandCall :=
      .inr (some ⟨node, ⟨0, true, 2⟩⟩)
    let nested := sys.par ((request,
      [(.inl true, none), (.inl false, none), (request, none), (.inl true, none)]), ())
    let orphan := sys.body (((((request, none), none), []), 5), ())
    sys.kind (.inl true) = some (.inr ⟨.main e, e.main_mem_nodes⟩) ∧
      sys.kind request = some (.inr node) ∧
      nested.1 = false ∧
      nested.2 = (sys.par ((request, [(.inl true, none), (.inl false, none)]), ())).2 ∧
      orphan.1.elim (fun _ => false) (fun _ => true) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open ForwardTerminal Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
  SourceTour.GuardedMotion Stack.ActiveTrail ContributionStack ScoreStack.BucketRank in
-- A prefix seed replays with the detector clock and a relative backward offset.
-- A digit checks the occupied word and an ordinary request keeps the ordinary reply.
example :
    let e : NumExpr RowOutputInput := .leaf .first
    let row : RowCallData 3 := ⟨storedBin, 9, env, 2⟩
    let owner : Context 3 := ⟨11, 27, some (Row.ofCall row)⟩
    let eq := encRoutedRequest (encTerminalCall (ScoreStack.encRequest e 1 1) 1)
    let eb := encRoutedReply (encTerminalReply (ScoreStack.encReply 1 1) 1) 2
    let host : ProcSystem encUnit (encContext (m := 3)) eq eb
        (SourceTour.GuardedMotion.Stack.encMotionState encUnit) :=
      { κ := Empty
        finite := inferInstance
        kind _ := none
        proc k := k.elim
        par _ := owner
        leaf x := (.inl (toDig 1), x.1.2)
        kind_space := budget_const none
        par_space := budget_const owner
        leaf_space := budget_prod (budget_const (encB := eb) (.inl (toDig 1)))
          (budget_registers (show CoversContext _ encUnit _ from .refl _)).snd' }
    let idle : RoutedRequest (TerminalCall (ScoreStack.StackRequest e 1 1) 1) :=
      .inl (.inr (.inr .tally))
    let sys := DetectorPrefix.system (A := copyActionParams.A) (walk := 1) (scale := 2)
      (rounds := 3) encUnit e host idle id (budget_id (.refl _)) (fun _ => 40) (budget_const 40)
    let invocation : Invocation 3 1 := ⟨owner, .row .enter, none, .test, [], 9⟩
    let arithmetic : Parameters 3 1 := ⟨invocation, operandRoute 9 true 7, none, none⟩
    let installed := DetectorPrefix.withCopiedDetectors (A := copyActionParams.A) (walk := 1)
      (scale := 2) (rounds := 3) encUnit e host idle id (budget_id (.refl _))
      (fun _ => 40) (budget_const 40)
      copyActionParams 0 2 32 (fun _ => arithmetic) (budget_const arithmetic)
    let copies := installed.1
    let seed : DetectorPrefix.Entry := ⟨⟨true, 2⟩, 35⟩
    let stack : List sys.Frame := [(.inr (.inl seed), none)]
    let check := .inr (.inr (⟨.check, none⟩ : VectorPrefixRequest))
    let digit := .inr (.inr (⟨.digit, none⟩ : VectorPrefixRequest))
    let earlier : VectorPrefixRequest := ⟨.prefixSum, some ⟨1, false, 4⟩⟩
    let advanced := (fun (_, _, _, _, context) => context)
      (sys.par ((.inr (.inr earlier), stack), ()))
    let state := (512, 7, ())
    let started := sys.body (((((digit, none), none), stack), state), ())
    let copyPort := (RowOutputStack.ValueOperand.ScopedPort.copy 4 0 7 11).withDetector 2
    let certified := installed.2
    let lift := certified.native
    let rankFrame : sys.Frame := (.inl idle, none)
    let childFrame := certified.outer.frame (.inr (.inr copyPort), none)
    certified.outer.admits (.inr (.inr copyPort)) ∧
      lift.waiting [(.inr none, none), lift.frame rankFrame] = [rankFrame] ∧
      (copies.kind childFrame.1).isSome = true ∧
      (advanced.clock, advanced.count, advanced.place) = (8, 3, 31) ∧
      sys.body (((((check, none), none), stack), state), ()) = (.inr (.inl zeroDig), state) ∧
      sys.body (((((.inl idle, none), none), stack), state), ()) =
        (.inr (.inl (toDig 1)), state) ∧
      started.1.elim (fun frames => match frames.2.1 with
        | .inr (.inr ⟨.check, none⟩) => true
        | _ => false) (fun _ => false) = true := by
  intro e row owner eq eb host idle sys invocation arithmetic installed copies seed stack
    check digit earlier advanced state started copyPort certified lift rankFrame childFrame
  exact ⟨certified.outerScoped copyPort, rfl, rfl, by decide +kernel, rfl, rfl, rfl⟩
