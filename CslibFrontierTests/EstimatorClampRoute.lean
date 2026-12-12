/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowOutputProc
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ScoreStack
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ScoredTallyStack
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowOutputDigits
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.TaskOutputDigits
import all CslibFrontier.Computability.StreamArithmetic.NumProc
import all CslibFrontier.Computability.StreamArithmetic.ScoreTerminalTour
import all CslibFrontier.Computability.StreamArithmetic.ScoreWordTour
import CslibFrontier.Foundations.Data.Finset.KthLargest.Stability

/-! # Clamped row replay at the first producing group -/

open Matrix.HierarchyParams.H4RankEnvironment
open ForwardTerminal ForwardTerminal.ContributionStack Cslib.LogSpaceEstimation

-- At group zero the current entry replaces the ordinal and the current default keeps
-- the row. The preceding-group route has no row at that boundary.
example :
    let task : RowTaskData 3 := ⟨⟨0, 1, 0, 0, 0, [], []⟩, 0, .bin, false⟩
    let env : EnvData 3 := fun _ => (fun _ => 0, fun _ => 0)
    let row : Row 3 := ⟨task, env, ⟨7, 0, 2⟩⟩
    let owner : Context 3 := ⟨11, 0, some row⟩
    let params : EstimatorParams := ⟨1, 1, 0, 0, 0, 0⟩
    let read (ordinal : Option ℕ) (currentGroup : Bool) :=
      let route : Route 3 := clampedReadRoute ordinal ⟨0, 4⟩ currentGroup
      (owner.step params 0 1 (route.replay.getD (.row .enter))).row
    read (some 6) true = some {row with query := {row.query with ordinal := 6}} ∧
      read none true = some row ∧ read (some 6) false = none := by
  exact ⟨rfl, rfl, rfl⟩

open Cslib.StreamArithmetic Turing.MultiTapeTM in
-- The root's operands are the row default and the retained statistic. Only the
-- statistic interprets the index as a retained ordinal, at the same digit place.
example :
    let ask (statistic : Bool) (index place : ℕ) : Route 3 :=
      finalRankAsk statistic 9 (IndexedDigitOffset.ofRequest 9 (some (index, place)))
    ask false 0 10 = relativeClampedReadRoute none 9 10 ∧
      ask false 1 10 = relativeStatisticRoute 9 10 ∧
        ask true 1 10 = relativeClampedReadRoute (some 1) 9 10 := by
  simp [finalRankAsk, IndexedDigitOffset.decodeRequest_ofRequest]

open Cslib.StreamArithmetic Cslib.StreamArithmetic.NumExpr in
-- A late score place is preserved. The coordinate leaves keep the ordinal and the
-- second signal, and the rank leaf enters the common padded rank.
example :
    let leaf (i : RowOutputInput) : Option (Route 3) :=
      let e : NumExpr RowOutputInput := .leaf i
      let child : e.OperandCall := ⟨⟨.main e, e.main_mem_nodes⟩, false, 95⟩
      match rowOutputAsk 17 (some child) with
      | .inl _ => none
      | .inr route => some route
    let expr := unitRowExpr 8 .auxiliary
    let root := rowOutputRoot expr 17 95
    leaf .first = some (clampedReadRoute (some 17) ⟨0, 95⟩ true) ∧
      leaf .second = some (clampedReadRoute (some 17) ⟨1, 95⟩ true) ∧
        leaf .rank = some (finalRankRoute false 95) ∧ root.numeric.place = 95 ∧
          root.numeric.Legal root.numeric.cap (gapBound expr) := by
  exact ⟨rfl, rfl, rfl, rfl, rowOutputRoot_legal _ _ _⟩

open Cslib.StreamArithmetic Cslib.StreamArithmetic.NumExpr in
-- A score callback enters the numeric schedule with the retained ordinal and requested
-- place. A subsequent shared row request leaves those numeric registers available.
example :
    let expr := unitRowExpr 8 .auxiliary
    let cap := 95 + expr.height * gapBound expr
    let initial : RowOutputRegisters expr := ⟨⟨cap, none, 0, 0⟩, 0⟩
    let entry : RowOutputStack.Request expr 3 := RowOutputStack.scoreRequest 95 (.inr 17)
    let entered := RowOutputStack.step initial entry
    let row : RowOutputStack.Request expr 3 :=
      .inl (.inr (.inr (clampedReadRoute (some 17) ⟨0, 99⟩ true)))
    entered = ⟨ScheduleContext.root expr cap 95, 17⟩ ∧
      RowOutputStack.step entered row = entered := by
  exact ⟨RowOutputStack.step_entry _ _ (by rfl), rfl⟩

open Cslib.StreamArithmetic Cslib.StreamArithmetic.NumExpr in
-- A detector can enter the unit-score factor directly. An ordinary value read of
-- the same ordinal still enters the scaled expression.
example :
    let task : RowTaskData 3 := ⟨⟨0, 1, 0, 0, 0, [], []⟩, 0, .score 2, false⟩
    let expr := task.outputExpr 8 4 2 3
    let score : expr.ScheduledNode := task.unitScoreNode 8 4 2 3 2 rfl
    let cap := 95 + expr.height * gapBound expr
    let initial : RowOutputRegisters expr := ⟨⟨cap, none, 0, 0⟩, 0⟩
    let selected : RowOutputStack.Request expr 3 :=
      RowOutputStack.scoreRequest 95 (.inr 17) (some score)
    let ordinary : RowOutputStack.Request expr 3 := RowOutputStack.scoreRequest 95 (.inr 17)
    RowOutputStack.step initial selected = ⟨⟨cap, some score, 95, 0⟩, 17⟩ ∧
      RowOutputStack.step initial ordinary = ⟨ScheduleContext.root expr cap 95, 17⟩ ∧
      score.val.clock 95 0 + score.val.depth * gapBound expr ≤ cap ∧
      score.val.leaf? = none := by
  intro task expr score cap initial selected ordinary
  have selectedNode : score.val = .main (unitRowExpr 8 .score) :=
    task.unitScoreNode_val 8 4 2 3 2 rfl
  refine ⟨RowOutputStack.step_entry _ _ (by rfl),
    RowOutputStack.step_entry _ _ (by rfl), ?_, ?_⟩
  · rw [selectedNode]
    change 95 + (unitRowExpr 8 .score).height * gapBound expr ≤ 95 + expr.height * gapBound expr
    have depth : (unitRowExpr 8 .score).height ≤ expr.height := by
      change (unitRowExpr 8 .score).height ≤ (task.outputExpr 8 4 2 3).height
      rw [RowTaskData.outputExpr]
      change _ ≤ max 0 (unitRowExpr 8 .score).height + 1
      exact (Nat.le_max_right _ _).trans (Nat.le_succ _)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ depth) _
  · rw [selectedNode, unitRowExpr]
    rfl

open Cslib.StreamArithmetic Turing.MultiTapeTM RowOutputStack in
-- A pending inverse read at relative offset four selects digit 95. Direct entry with
-- a nonzero word rejects even when a score call could mutate both live registers.
example :
    let task : RowTaskData 3 := ⟨⟨0, 1, 0, 0, 0, [], []⟩, 0, .bin, false⟩
    let env : EnvData 3 := fun _ => (fun _ => 0, fun _ => 0)
    let row : Row 3 := ⟨task, env, ⟨7, 0, 2⟩⟩
    let owner : Context 3 := ⟨11, 0, some row⟩
    let origin : SourceTour.Node 3 := .motion (.complete [])
    let pending : ScoreTerminalTour.Request (SourceTour.Node 3) (SourceTour.Candidate 3) :=
      .pre (.score origin (.pending 4 0 zeroDig)) (.score .read)
    let input := replayedScoreInput owner 95 pending
    let expr := unitRowExpr 8 .auxiliary
    let prog := inverseScoreProc expr 3 0 3 1 3 .auxiliary 1 8 10
    let oracle : Unit ⊕ RowOutputStack.Request expr 3 → ℕ × Bool →
        (Bool ⊕ OrdinalStack.Reply 3) × (ℕ × Bool)
      | .inl _, s => (.inl (decide (s.1 = 0)), s)
      | .inr _, s => (.inr (.inl false), (0, !s.2))
    input = some ((row.query, origin), 95) ∧
      prog.raw.RunsTo input oracle (prog.start input, none) (1, false)
        (.inl false, (1, false)) := by
  intro task env row owner origin pending input expr prog oracle
  constructor
  · have hoff : ScoreTerminalTour.inverseProbeOffset 95 pending 0 = some (origin, 4) := by
      change ScoreTerminalTour.inverseProbeOffset (ι := SourceTour.Candidate 3) 95
        (.pre (.score origin (.pending 4 0 zeroDig)) (.score .read)) 0 = _
      rw [ScoreTerminalTour.inverseProbeOffset_pending, ite_eq_left (by decide)]
    exact replayedScoreInput_of_offset (Context.query_of_row (by rfl))
      (ScoreTerminalTour.digitOffset_of_inverseProbeOffset 95 hoff)
  · simpa only [Nat.one_ne_zero, ↓reduceIte] using inverseScoreProc_runsTo expr
      3 0 3 1 3 .auxiliary 1 8 10 input (1, false) oracle (fun _ => rfl)
      (fun _ => zeroDig) none (fun _ _ h => (Nat.one_ne_zero h).elim)

open Cslib.Probability in
-- A detector's scope replays the lower row at its last group. A frame cannot
-- replace its owner with a row at the same clock or start the tally at a nonzero port.
example (σ : Environment 11 3) :
    let task : RowTaskData 3 := ⟨⟨1, 0, 1, 1, 1, [], []⟩, 1, .score 2, false⟩
    let call : RowCallData 3 := ⟨task, 3, ofEnv σ, 0⟩
    let owner : Context 3 := ⟨11, 27, some (Row.ofCall {call with clock := 7})⟩
    let next : Context 3 := {owner with row := some (Row.ofCall call)}
    let oversized : RowCallData 3 := {call with task := {task with stage := 9}}
    SourceTour.enterScopedRow 3 owner call = some next ∧
      SourceTour.enterScopedRow 3 owner {call with clock := 7} = none ∧
      SourceTour.enterScopedRow 3 owner {call with port := 1} = none ∧
      SourceTour.enterScopedRow 3 owner oversized = none := by
  intro task call owner next oversized
  have henv : next.ValidEnvironment := ⟨by change Nat.Prime 11; decide, fun row hr => by
    have eq : Row.ofCall call = row := Option.mem_some_iff.mp hr
    subst row
    exact ⟨σ, rfl⟩⟩
  have hgroup : next.ValidGroup :=
    (Context.validGroup_iff_of_row (c := next) (r := Row.ofCall call) rfl).mpr (by
      change 1 < 2
      decide)
  have hkind : next.KindBound 3 44 := by
    intro row hr
    have eq : Row.ofCall call = row := Option.mem_some_iff.mp hr
    subst row
    change 22 ≤ 44
    decide
  have hexp : next.exponentAllowance ≤ owner.exponentAllowance := by
    change 4 ≤ 8
    decide
  have hframe : next.frameAllowance ≤ owner.frameAllowance := by
    change task.frameCost + RowTaskData.frameRate 3 * 3 ≤
      task.frameCost + RowTaskData.frameRate 3 * 7
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by decide)) _
  refine ⟨(SourceTour.enterScopedRow_eq_some_iff 3).mpr
    ⟨rfl, by change 3 < 7; decide, rfl, henv, hgroup, hkind, hexp, hframe⟩, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · cases h : SourceTour.enterScopedRow 3 owner oversized with
    | none => rfl
    | some row =>
      obtain ⟨rfl, _, _, _, _, _, he, _⟩ := (SourceTour.enterScopedRow_eq_some_iff 3).mp h
      change 12 ≤ 8 at he
      omega

section ScoreStackChecks

open Cslib.StreamArithmetic Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

-- The native digit entry gets the source from its immediate tour caller. The guard checks
-- the live word, and a row leaf can change its own register while preserving that word.
example :
    let fixture {Par Q R S : Type} (encPar : Par ↪ List Bool) (encQ : Q ↪ List Bool)
        (encR : R ↪ List Bool) (encS : S ↪ List Bool) (par : Par) (answer : R)
        (update : S → S)
        (hupdate : ComputableInSpace update encS encS fun s => (encS s).length) :
        ProcSystem encUnit encPar encQ encR encS := {
      κ := Unit
      finite := inferInstance
      kind _ := none
      proc _ := {
        Z := Unit
        enc := encUnit
        start _ := ()
        view _ := .inr answer
        Saves _ _ _ := False
        start_space := budget_const ()
        view_space := budget_const (Sum.inr answer : (Unit × Q) ⊕ R)
      }
      par _ := par
      leaf x := (answer, update x.1.2)
      kind_space := budget_const none
      par_space := budget_const par
      leaf_space := by
        let ef := encPair encQ (encOption (Cslib.Encoding.encSigma (encFinite Unit) fun _ =>
          encUnit))
        let er := encPair (encPair encQ (encList ef)) encS
        have h : CoversContext er encUnit _ := .refl _
        exact budget_prod (budget_const answer)
          (budget_comp_linear hupdate (budget_registers h).snd')
    }
    let scoreScope : Context 3 :=
      let task : RowTaskData 3 := ⟨⟨0, 1, 0, 0, 0, [], []⟩, 0, .score 2, false⟩
      let env : EnvData 3 := fun _ => (fun _ => 0, fun _ => 0)
      ⟨11, 0, some ⟨task, env, ⟨7, 0, 2⟩⟩⟩
    let scoreTask : RowTaskData 3 := ⟨⟨0, 1, 0, 0, 0, [], []⟩, 0, .score 2, false⟩
    let scoreExpr := scoreTask.outputExpr 8 4 2 3
    let scoreNode : scoreExpr.ScheduledNode := scoreTask.unitScoreNode 8 4 2 3 2 rfl
    let tallyFixture := fixture encNat (ScoreStack.encTourCall 3) (ScoreStack.encTourReply 3)
      (encPair encNat encBool) 95 (.inl none) id (budget_id (.refl _))
    let rowFixture := fixture (encContext (m := 3)) (RowOutputStack.encRequest scoreExpr 3)
      (OrdinalStack.encReply 3) encBool scoreScope (.inl false) not (of_finite not)
    let scoreFixture := ScoreStack.system tallyFixture rowFixture 0 1 .auxiliary 1 8 10 id id
      (budget_id (.refl _)) (budget_id (.refl _))
    let retarget : ScoreStack.TourScope encNat 3 :=
      ⟨fun x => x.2.modulus, encContext_modulus_budget (snd encNat encContext)⟩
    let scopedFixture := ScoreStack.system (scope := retarget) tallyFixture rowFixture
      0 1 .auxiliary 1 8 10 id id (budget_id (.refl _)) (budget_id (.refl _))
    let testProc := Proc.ask (fun _ : ℕ => ScoreTerminalTour.Request.nop) Prod.snd
      (budget_const (encIn := encNat) (encB := SourceTour.encScoredQuery 3) .nop)
      (snd encNat (SourceTour.encScoredAnswer 3))
    let raw := testProc.raw
    let other : ℕ × ScoreTerminalTour.Request (SourceTour.Node 3) (SourceTour.Candidate 3) ×
        (ℕ × Bool) → ScoreTerminalTour.Answer (SourceTour.Node 3) × (ℕ × Bool) :=
      fun (_, q, s) => SourceTour.scoredLocalReply 95 zeroDig q s
    let otherSpace := by
      let fields := snd encNat (encPair (SourceTour.encScoredQuery 3) (encPair encNat encBool))
      exact SourceTour.scoredLocalReply_inSpace (budget_const 95) (budget_const zeroDig)
        fields.fst' fields.snd' ⟨95, fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩
    let native := ScoreStack.scoredSystem id (budget_id (.refl _)) other otherSpace
      (fun _ : Unit => 95) (budget_const 95) raw rowFixture 0 1 .auxiliary 1 8 10 id
      (budget_id (.refl _))
    let source : SourceTour.Node 3 := .motion (.complete [])
    let q : ScoreTerminalTour.Request (SourceTour.Node 3) (SourceTour.Candidate 3) :=
      .pre (.score source (.pending 4 0 zeroDig)) (.score .read)
    let parent : scoreFixture.Frame := (.inl (.inr (.inl q)), none)
    let input := (fun (_, _, input) => input)
      (scoreFixture.par ((.inl ScoreStack.digitCall, [parent]), ()))
    let row : RowOutputStack.Request scoreExpr 3 := .inl (.inr (.inl none))
    let nativeParent : native.Frame := (.inl (.inr (.inl q)), none)
    let guard : ScoreStack.StackRequest scoreExpr 3 3 := .inl (.inr (.inr .guard))
    let rowPar := (fun (_, r, _) => r) (native.par ((.inl ScoreStack.digitCall, []), ()))
    let selected := (fun (_, _, i) => i)
      (native.par ((.inl ScoreStack.digitCall, [nativeParent]), ()))
    let step : ScoreTerminalTour.Request (SourceTour.Node 3) (SourceTour.Candidate 3) :=
      .step (.score source (.suffix 4 0))
    let stepParent : scoreFixture.Frame := (.inl (.inr (.inl step)), none)
    let forwardInput := (fun (_, _, i) => i)
      (scoreFixture.par ((.inl ScoreStack.digitCall, [stepParent]), ()))
    let reader : scoreFixture.κ → Bool := fun | .inr (.inl _) => true | _ => false
    let request : ScoreStack.StackRequest scoreExpr 3 3 :=
      .inr (.inr (.inr (.inl ⟨none, ⟨2, 95⟩⟩)))
    let expected : ScoreStack.StackRequest scoreExpr 3 3 :=
      .inr (.inr (.inr (.inl ⟨some scoreNode, ⟨2, 95⟩⟩)))
    let digitParams (frame : scoreFixture.Frame) :=
      scoreFixture.par ((.inl ScoreStack.digitCall, [frame]), ())
    let route (frame : scoreFixture.Frame) :=
      ScoreStack.unitScoreAsk scoreFixture reader scoreNode id (.inr (.inl ()))
        (digitParams frame, request)
    let gateParams := let (tally, owner, input) := digitParams parent
      (tally, {owner with row := owner.row.map fun row =>
        {row with task := {row.task with kind := .bin}}}, input)
    let selectedReader := ScoreStack.isDigitKind (tourScope := ScoreStack.TourScope.keep _ _)
      tallyFixture rowFixture 0 1 .auxiliary 1 8 10 id id
      (budget_id (.refl _)) (budget_id (.refl _))
    let selectedFixture := ScoreStack.withUnitScore scoreFixture selectedReader scoreNode id
      (budget_id (.refl _))
    route parent = expected ∧ route stepParent = expected ∧
      ScoreStack.unitScoreAsk scoreFixture reader scoreNode id (.inr (.inl ()))
        (gateParams, request) = request ∧
      ScoreStack.unitScoreAsk scoreFixture reader scoreNode id (.inr (.inr ()))
        (digitParams parent, request) = request ∧
      (scopedFixture.par ((.inl (.inl none), []), ())).1 = 11 ∧
      input = some ((⟨7, 0, 2⟩, source), 95) ∧
      selected = RowOutputStack.replayedScoreInput rowPar 95 q ∧
      forwardInput = some ((⟨7, 0, 2⟩, source), 95) ∧
      scoreFixture.leaf ((((.inr (.inl ()), [parent]), (1, false)), ())) =
        (.inl (.inr (.inl false)), (1, false)) ∧
      scoreFixture.leaf ((((.inr (.inr row), [parent]), (1, false)), ())) =
        (.inr (.inl false), (1, true)) ∧
      (∃ W,
        Calls scoreFixture.body scoreFixture.encFrame (encPair encNat encBool) () W
          [parent] (((.inr (.inr row), none), none), (1, false)) 0
          (.inr (.inl false), (1, true)) ∧
        Calls selectedFixture.body selectedFixture.encFrame (encPair encNat encBool) () W
          [parent] (((.inr (.inr row), none), none), (1, false)) 0
          (.inr (.inl false), (1, true))) ∧
      native.leaf (((guard, [nativeParent]), (0, false)), ()) =
        (.inl (.inr (.inl true)), (0, false)) ∧
      native.leaf (((guard, [nativeParent]), (1, false)), ()) =
        (.inl (.inr (.inl false)), (1, false)) ∧
      (∃ n W, Calls native.body native.encFrame (encPair encNat encBool) () W []
        (((.inl (.inr (.inl q)), none), none), (1, false)) n (.inl (.inl none), (1, false))) ∧
      ∃ n W, Calls native.body native.encFrame (encPair encNat encBool) () W []
        (((.inl (.inl none), none), none), (0, false)) n (.inl (.inl none), (0, false)) := by
  intro fixture scoreScope scoreTask scoreExpr scoreNode tallyFixture rowFixture scoreFixture
    retarget scopedFixture testProc raw other
    otherSpace native source q parent input row nativeParent guard rowPar selected
    step stepParent forwardInput reader request expected digitParams route gateParams
    selectedReader selectedFixture
  have selectedNode (frame : scoreFixture.Frame) : route frame = expected := by
    exact ScoreStack.unitScoreAsk_of_score scoreFixture reader scoreNode id rfl rfl rfl _
  have ordinary : ScoreStack.unitScoreAsk scoreFixture reader scoreNode id (.inr (.inr ()))
      (digitParams parent, request) = request :=
    ScoreStack.unitScoreAsk_of_otherKind scoreFixture reader scoreNode id rfl _ _
  refine ⟨selectedNode parent, selectedNode stepParent, rfl, ordinary, rfl, ?_⟩
  change RowOutputStack.replayedScoreInput scoreScope 95 q = some ((⟨7, 0, 2⟩, source), 95) ∧ _
  have hoff : ScoreTerminalTour.inverseProbeOffset 95 q 0 = some (source, 4) := by
    change ScoreTerminalTour.inverseProbeOffset (ι := SourceTour.Candidate 3) 95
      (.pre (.score source (.pending 4 0 zeroDig)) (.score .read)) 0 = _
    rw [ScoreTerminalTour.inverseProbeOffset_pending, ite_eq_left (by decide)]
  have hguard (word : ℕ) := (ScoreStack.scoredSystem_guard_leaf id (budget_id (.refl _))
    other otherSpace (fun _ : Unit => 95) (budget_const 95) raw rowFixture 0 1 .auxiliary
    1 8 10 id (budget_id (.refl _)) Prod.fst (fst encNat (encOption encNat))
    q [] none () (word, false) rfl).2
  have hrejected := ScoreTerminalTour.inverseProbeOffset_ne_zero 95 q Nat.one_ne_zero
  have inputOf (request : ScoreTerminalTour.Request (SourceTour.Node 3) (SourceTour.Candidate 3)) :
      (fun (_, _, i) => i) (native.par ((.inl ScoreStack.digitCall,
        [(.inl (.inr (.inl request)), none)]), ())) =
        RowOutputStack.replayedScoreInput rowPar 95 request := by
    simpa only [ScoreStack.replayedParams_fixed, id_eq] using
      ScoreStack.scoredSystem_digit_input id (budget_id (.refl _)) other otherSpace
        (fun _ : Unit => 95) (budget_const 95) raw rowFixture 0 1 .auxiliary 1 8 10 id
        (budget_id (.refl _)) Prod.fst (fst encNat (encOption encNat)) [] () request none
  have forwardOffset : ScoreTerminalTour.digitOffset 95 step 0 = some (source, 4) := by
    change ScoreTerminalTour.digitOffset (ι := SourceTour.Candidate 3) 95
      (.step (.score source (.suffix 4 0))) 0 = _
    rw [ScoreTerminalTour.digitOffset_step_suffix, ite_eq_left (by decide)]
  have forwardRead : forwardInput = some ((⟨7, 0, 2⟩, source), 95) := by
    change RowOutputStack.replayedScoreInput scoreScope 95 step = _
    exact RowOutputStack.replayedScoreInput_of_offset rfl forwardOffset
  have hrow : ∃ W,
      Calls scoreFixture.body scoreFixture.encFrame (encPair encNat encBool) () W
        [parent] (((.inr (.inr row), none), none), (1, false)) 0 (.inr (.inl false), (1, true)) ∧
      Calls selectedFixture.body selectedFixture.encFrame (encPair encNat encBool) () W
        [parent] (((.inr (.inr row), none), none), (1, false)) 0
        (.inr (.inl false), (1, true)) := by
    let B := (rowFixture.encFrame (row, none)).length + (encBool false).length
    let W := (2 * Nat.card scoreFixture.κ + 5) * (B + 1) + 2 * (encNat 1).length + 1
    have hr : Calls rowFixture.body rowFixture.encFrame encBool () B []
        (((row, none), none), false) 0 (.inl false, true) := by
      exact rowFixture.calls_leaf rfl (Nat.le_add_right ..) (Nat.le_add_left ..)
    let translate (node : Option scoreExpr.ScheduledNode) :=
      ScoreStack.system_row_calls (tourScope := ScoreStack.TourScope.keep _ _)
        tallyFixture rowFixture 0 1 .auxiliary 1 8 10 id id
        (budget_id (.refl _)) (budget_id (.refl _)) () (fun _ _ => rfl) (fun _ _ _ => rfl)
        row [parent] rfl 1 (W' := W) le_rfl hr node
    exact ⟨W, translate none, translate (some scoreNode)⟩
  refine ⟨RowOutputStack.replayedScoreInput_of_offset rfl
      (ScoreTerminalTour.digitOffset_of_inverseProbeOffset 95 hoff), inputOf q, forwardRead,
    rfl, rfl, hrow,
    by simpa only [ScoreStack.replayedParams_fixed, id_eq, hoff, Option.isSome_some] using hguard 0,
    by simpa only [ScoreStack.replayedParams_fixed, id_eq, hrejected, Option.isSome_none]
      using hguard 1, ?_⟩
  let motion : Tour Bool (SourceTour.Node 3) (SourceTour.Candidate 3) Unit Unit := {
    cands _ := []
    idx _ := .entry none
    mark := SourceTour.mark
    final _ := true
    out _ := ()
    nop := ()
    ask _ _ := ()
    got _ _ _ := none
    askUp _ := ()
    gotUp _ _ := none
    step _ := none
    pre _ _ := none
  }
  let motionReply : Unit → Bool → Unit × Bool := fun _ s => ((), s)
  let read : SourceTour.Node 3 → Bool → ℕ → Dig := fun _ _ _ => zeroDig
  have hreject : ∃ n W, Calls native.body native.encFrame (encPair encNat encBool) () W []
      (((.inl (.inr (.inl q)), none), none), (1, false)) n (.inl (.inl none), (1, false)) := by
    let n := ScoreStack.probeAllowance id (budget_id (.refl _)) other otherSpace
      (fun _ : Unit => 95) (budget_const 95) raw rowFixture 0 1 .auxiliary 1 8 10 id
      (budget_id (.refl _)) q
    let entry := (native.encFrame (nativeParent.1, none)).length
    let guardEntry := (native.encFrame (guard, none)).length
    let state := (encPair encNat encBool (1, false)).length
    let W := n + entry + guardEntry + state
    refine ⟨n, W, ?_⟩
    exact ScoreStack.scoredSystem_probe_calls id (budget_id (.refl _)) other otherSpace
      (fun _ : Unit => 95) (budget_const 95) raw rowFixture 0 1 .auxiliary 1 8 10 id
      (budget_id (.refl _)) Prod.fst (fst encNat (encOption encNat)) motion motionReply read
      source 4 0 zeroDig () (1, false) [] 0 W
      (show state ≤ W by dsimp only [W]; omega)
      (show guardEntry ≤ W by dsimp only [W]; omega)
      (show entry ≤ W by dsimp only [W]; omega)
      (show n ≤ W by dsimp only [W]; omega)
      (fun h => by
        change (ScoreTerminalTour.inverseProbeOffset 95 q 1).isSome at h
        rw [hrejected] at h
        cases h)
  refine ⟨hreject, ?_⟩
  let suspended := ScoreStack.replayedTallyFrame id (budget_id (.refl _)) other otherSpace
    (fun _ : Unit => 95) (budget_const 95) raw rowFixture 0 1 .auxiliary 1 8 10 id
    (budget_id (.refl _)) Prod.fst (fst encNat (encOption encNat)) ()
  let live : ℕ × Bool := (0, false)
  let n := (native.encFrame suspended).length + 1
  let entry := (native.encFrame (.inl (.inl none), none)).length
  let guardEntry := (native.encFrame (guard, none)).length
  let childEntry := (native.encFrame (.inl (.inr (.inl .nop)), none)).length
  let state := (encPair encNat encBool live).length
  let W := n + entry + guardEntry + childEntry + state
  refine ⟨n, W, ?_⟩
  apply ScoreStack.scoredSystem_tally_calls id (budget_id (.refl _)) other otherSpace
    (fun _ : Unit => 95) (budget_const 95) raw rowFixture 0 1 .auxiliary 1 8 10 id
    (budget_id (.refl _)) Prod.fst (fst encNat (encOption encNat))
    motion motionReply read () live (none, live) []
    n W (· = live) (fun _ _ => 0) rfl (by dsimp only [W]; omega)
    (fun _ h => h ▸ (show state ≤ W by dsimp only [W]; omega))
    (show entry ≤ W by dsimp only [W]; omega) (show guardEntry ≤ W by dsimp only [W]; omega)
  · rw [ScoreStack.replayedParams_fixed]
    exact testProc.runsTo_raw 95 (ScoreTerminalTour.reply motion 95 read motionReply) live
  · intro _ r s hr hs
    change r = .nop at hr
    subst r
    exact hs
  · intro _ r s hr _ _
    change r = .nop at hr
    subst r
    rw [ScoreStack.replayedParams_fixed]
    exact SourceTour.scoredLocalReply_eq motion rfl 95 read motionReply zeroDig .nop s
      (SourceTour.scoredMotionQuery_nop 3) (fun _ _ _ => rfl)
  · intro _ r hr
    change r = .nop at hr
    subst r
    change childEntry ≤ W
    dsimp only [W]
    omega
  · intro frame r s hr _
    change Unit at frame
    cases frame
    change r = .nop at hr
    subst r
    have hn : ¬ ScoreTerminalTour.usesProbe (ScoreTerminalTour.Request.nop :
        ScoreTerminalTour.Request (SourceTour.Node 3) (SourceTour.Candidate 3)) := by
      decide
    simp only [hn, Nat.add_zero]
    rfl
  · intro _ r _ hr _ hi
    change r = .nop at hr
    subst r
    obtain ⟨_, _, _, _, he⟩ := ScoreTerminalTour.isInverseRead_iff.mp hi
    cases he
  · intro _ r _ hr _ hf
    change r = .nop at hr
    subst r
    obtain ⟨_, _, _, he⟩ := ScoreTerminalTour.isForwardRead_iff.mp hf
    cases he

-- A previous-pass marker survives both the tally frame and the immediate inverse request.
-- It shadows an older rank scope.
example (previous : Bool) :
    ScoreTerminalTour.RoutedTally.replayPrecision
      ([ (.inr (.inl .nop), ()), (.inl none, ()),
        (.inl (some (if previous then 32 else 33)), ()), (.inl (some 91), ())] :
        List (ScoreTerminalTour.RoutedTally.Call Unit Unit × Unit)) =
      some (if previous then 32 else 33) := by
  rw [ScoreTerminalTour.RoutedTally.replayPrecision_cons_query,
    ScoreTerminalTour.RoutedTally.replayPrecision_cons_tally,
    ScoreTerminalTour.RoutedTally.replayPrecision_cons_marker]

-- Both rank passes enter the scored tally. The previous pass starts with one fewer word bit.
example :
    let expr : NumExpr RowOutputInput := .leaf .first
    let row : ProcSystem encUnit (encContext (m := 3)) (RowOutputStack.encRequest expr 3)
        (OrdinalStack.encReply 3) encBool := {
      κ := Empty
      finite := inferInstance
      kind _ := none
      proc k := k.elim
      par _ := ⟨11, 0, none⟩
      leaf x := (.inl false, x.1.2)
      kind_space := budget_const none
      par_space := budget_const (⟨11, 0, none⟩ : Context 3)
      leaf_space := budget_prod (budget_const _) (budget_registers (.refl _)).snd'
    }
    let raw := (Proc.ask (fun _ : ℕ => ScoreTerminalTour.Request.nop) Prod.snd
      (budget_const (encIn := encNat) (encB := SourceTour.encScoredQuery 3) .nop)
      (snd encNat (SourceTour.encScoredAnswer 3))).raw
    let other : ℕ × ScoreTerminalTour.Request (SourceTour.Node 3) (SourceTour.Candidate 3) ×
        (ℕ × Bool) → ScoreTerminalTour.Answer (SourceTour.Node 3) × (ℕ × Bool) :=
      fun (_, _, state) => (none, state)
    let otherSpace := budget_prod (budget_const none)
      (snd encNat (encPair (SourceTour.encScoredQuery 3) (encPair encNat encBool))).snd'
    let select (x : ℕ × Option ℕ) := x.2.getD x.1
    let selectSpace : ComputableInSpace select (encPair encNat (encOption encNat)) encNat
        fun x => (encPair encNat (encOption encNat) x).length :=
      (optionElimSnd (budget_id (enc := encNat) (.refl _)) (snd encNat encNat)).of_enc_eq
        (by rintro ⟨_, _ | _⟩ <;> rfl)
    let base := ScoreStack.scoredSystemWithReplay id (budget_id (.refl _)) other otherSpace
      (fun _ : Unit => 95) (budget_const 95) raw row 0 1 .auxiliary 1 8 10 id
      (budget_id (.refl _)) select selectSpace
    let rank := ScoreStack.BucketRank.system base 2 (fun _ => 7) (budget_const 7)
    let owner : rank.Frame := (.inr (.inl ⟨5, none⟩), none)
    let pushed : ScoreStack.StackRequest expr 3 3 := .inl (.inr (.inl .nop))
    let scopedOwner : rank.Frame := (.inr (.inl ⟨5, some pushed⟩), none)
    let callers : List rank.Frame :=
      [(.inl (.inl (.inl (some 17))), none), (.inl (.inl (.inr (.inl .nop))), none)]
    ∀ previous : Bool,
      let seed : ScoreStack.BucketRank.StackCall expr 3 3 := .inr (.inr (previous, .inl .seed))
      let tally : ScoreStack.BucketRank.StackCall expr 3 3 := .inl (.inl (.inl none))
      let pass := ScoreStack.BucketRank.passFrame base 2 (fun _ => 7) (budget_const 7) previous
      let q : ScoreTerminalTour.Request (SourceTour.Node 3) (SourceTour.Candidate 3) :=
        .pre (.score (.motion (.complete [])) (.pending 9 0 zeroDig)) (.score .read)
      let scope : base.Frame := (ScoreStack.BucketRank.passScope expr 3 3 5 previous, none)
      let parent : base.Frame := (.inl (.inr (.inl q)), none)
      let suspended : base.Frame := (.inl (.inl none), none)
      rank.body (((((pass.1, none), none), owner :: callers), 99, true), ()) =
        (.inl (pass, (tally, none)), 99, true) ∧
      rank.leaf ((((seed, owner :: callers), 99, true), ())) =
        (.inr (.inl (.positive true)), if previous then 16 else 32, true) ∧
      (fun (((place, _), _, _), _) => place) (rank.par ((tally, pass :: owner :: callers), ())) =
        (if previous then 4 else 5) ∧
      base.leaf ((((.inl (.inr (.inr .guard)), [parent, suspended, scope]), 0, true), ())) =
        (.inl (.inr (.inl (!previous))), 0, true) ∧
      let protocol := ScoreStack.BucketRank.scoredProtocol expr 3 3
      let extra : List base.Frame := if protocol.keep pushed then [(pushed, none)] else []
      let newMarker : base.Frame := (protocol.marker (5, previous), none)
      (rank.par ((.inl protocol.tally, pass :: scopedOwner :: callers), ())).1 =
        base.par (((protocol.tally, extra ++
          ScoreStack.BucketRank.scoredWaiting base 2 (fun _ => 7) (budget_const 7) callers ++
            [newMarker]), ())) := by
  intro expr row raw other otherSpace select selectSpace base rank owner pushed scopedOwner callers
    previous seed tally pass q scope parent suspended
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ScoreStack.BucketRank.system_pass_request base 2 (fun _ => 7) (budget_const 7)
      () previous (owner :: callers) (99, true)
  · have read := ScoreStack.BucketRank.system_word_leaf base 2 (fun _ => 7) (budget_const 7)
      5 previous .seed () 99 true callers none
    rw [read]
    cases previous <;> rfl
  · have params := ScoreStack.BucketRank.replay_pass_tally_parameters id (budget_id (.refl _))
      other otherSpace (fun _ : Unit => 95) (budget_const 95) raw row 0 1 .auxiliary
      1 8 10 id (budget_id (.refl _)) select selectSpace 2 5 (fun _ => 7) (budget_const 7)
      previous () callers none
    have selected : select (95, some (if previous then 5 - 1 else 5)) =
        (if previous then 4 else 5) := by
      cases previous <;> rfl
    exact (congrArg Prod.fst params).trans selected
  · have guard := ScoreStack.BucketRank.passScope_guard_leaf id (budget_id (.refl _))
      other otherSpace (fun _ : Unit => 95) (budget_const 95) raw row 0 1 .auxiliary
      1 8 10 id (budget_id (.refl _)) select selectSpace 5 previous () q [] (0, true)
      none none (by intro _ _; rfl) rfl
    rw [guard]
    have offset := ScoreTerminalTour.inverseProbeOffset_pending
      (κ := SourceTour.Node 3) (ι := SourceTour.Candidate 3) (t := if previous then 4 else 5)
      (SourceTour.Node.motion (.complete [])) 9 0 zeroDig 0
    change ScoreTerminalTour.inverseProbeOffset (if previous then 4 else 5) q 0 = _ at offset
    rw [offset]
    cases previous <;> rfl
  · intro protocol extra newMarker
    have projected := ScoreStack.BucketRank.routed_tally_parameters
      protocol base 2 (fun _ => 7) (budget_const 7) ⟨5, some pushed⟩ previous () callers none
    by_cases keep : protocol.keep pushed <;>
      simpa [extra, newMarker, Option.filter, keep] using projected

end ScoreStackChecks

open Cslib.StreamArithmetic Turing.MultiTapeTM Cslib.SignedDigitStream in
-- A retained source whose first digit is below the exposure threshold returns
-- zero and restores the shared state, even when its later row digit is nonzero.
example :
    let origin : ExactOrigin := ⟨[⟨0, 9⟩, ⟨1, 0⟩], ⟨0, 4⟩⟩
    let node := SourceTour.atSource (K := 4) origin [some 1, some 2]
    let q : KeptVisitInput := ⟨7, 1, 0⟩
    let x : RetentionInputDigits Unit :=
      ⟨fun _ _ t => if t = 4 then toDig 1 else zeroDig, fun _ => zeroDig⟩
    let pos : ℕ → Option Unit := fun i => if i = 0 then some () else none
    let count := NormalizedMoments.compatibleCapacity 3 1 0
    let expr : NumExpr RowOutputInput := .leaf .first
    let oracle := RowOutputStack.scoreRowReply (S := ℕ) expr 3 2 3 2 q
      (fun _ i => i == 0) x pos
    let score := RowOutputStack.scoreProc expr 3 2 3 2 4 .auxiliary 1 0 0
    x.rowOutputDigits expr pos 3 count (some ()) 4 = toDig 1 ∧
      score.raw.RunsTo ((q, node), 4) oracle (score.start ((q, node), 4), none) 11
        (zeroDig, 11) := by
  intro origin node q x pos count expr oracle score
  have ordinal : SourceTour.retainedOrdinal 3 2 3 2 q node (fun _ i => i == 0) = some 0 := by
    decide
  have positive : 0 < count := by
    dsimp only [count, NormalizedMoments.compatibleCapacity]
    positivity
  have run := RowOutputStack.scoreProc_runsTo_of_row expr 3 2 3 2 4 .auxiliary (θ := 1)
    (by norm_num) 0 0 q node 4 oracle 11 (fun _ i => i == 0) x pos none
    (fun _ => rfl) rfl (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have exposed : SourceTour.retainedExposure 3 2 3 2 q node .auxiliary 1 0 0
      (fun _ i => i == 0) x pos = false := by
    rw [SourceTour.retainedExposure, ordinal]
    norm_num [count, positive, streamPrefix_zero, RowAccessClass.Admits,
      RowAccessClass.entryThreshold, RetentionInputDigits.firstRankOperand, pos, x, zeroDig]
  refine ⟨?_, ?_⟩
  · rw [RetentionInputDigits.rowOutputDigits, NumCtx.dig_leaf]
    rfl
  · simpa only [RowOutputStack.scoreRowDigit, exposed, Bool.false_eq_true, ↓reduceIte] using run

open Cslib.StreamArithmetic Turing.MultiTapeTM Cslib.SignedDigitStream in
-- The sole ordinal is a hole. Its coordinates are zero while the expression
-- still sees the positive default through the padded rank.
example :
    let x : RetentionInputDigits Unit := ⟨fun _ _ _ => toDig 1, unitBitDigit 0⟩
    let pos : ℕ → Option Unit := fun _ => none
    x.rowOutputDigits (.leaf .first) pos 2 1 none 0 = zeroDig ∧
      (streamVal fun t => (x.rowOutputDigits (.leaf .rank) pos 2 1 none t).val) = 1 := by
  intro x pos
  constructor
  · rw [RetentionInputDigits.rowOutputDigits, NumCtx.dig_leaf]
    rfl
  · simp only [RetentionInputDigits.rowOutputDigits, NumCtx.dig_leaf,
      RetentionInputDigits.rowOutputOperand]
    unfold RetentionInputDigits.finalRankDigits
    let operand : Bool → ℕ → Dig := fun useRank =>
      if useRank then rankDigits 2 1 (x.firstRankOperand pos) else x.oldDefault
    have hzero : (streamVal fun t => (rankDigits 2 1 (x.firstRankOperand pos) t).val) = 0 := by
      rw [streamVal_rankDigits _ _ _ (by
        intro i _
        simp [RetentionInputDigits.firstRankOperand, pos, zeroDig, streamVal])]
      exact Finset.kthLargest_eq_zero_of_card_lt (by simp only [Finset.card_range]; decide) _
    have hone : (streamVal fun t => (x.oldDefault t).val) = 1 := by
      simpa only [x, pow_zero, inv_one] using streamVal_unitBitDigit 0
    change (streamVal fun t => (NumCtx.dig operand ⟨.main finalRankExpr, t, 0⟩).val) = 1
    have hv : finalRankExpr.Valid (fun i => streamVal fun t => (operand i t).val) := by
      change |streamVal fun t => (x.oldDefault t).val| ≤ 1 ∧
        |streamVal fun t => (rankDigits 2 1 (x.firstRankOperand pos) t).val| ≤ 1
      rw [hzero, hone]
      norm_num
    rw [NumExpr.streamVal_dig _ hv]
    change max (streamVal fun t => (x.oldDefault t).val)
      (streamVal fun t => (rankDigits 2 1 (x.firstRankOperand pos) t).val) = 1
    rw [hzero, hone, max_eq_left (by norm_num)]

section ScoreExposureChecks

open Cslib.StreamArithmetic Turing.MultiTapeTM Cslib.SignedDigitStream

private theorem scoreSingletonRank_zero (x : RetentionInputDigits Unit) (count : ℕ)
    (pos : ℕ → Option Unit) (holes : ∀ i ≠ 0, pos i = none) (t : ℕ) :
    rankDigits 3 count (x.firstRankOperand pos) t = zeroDig := by
  have approx (place : ℕ) : zeroPaddedRankApprox 3 (Finset.range count)
      (fun i j => (x.firstRankOperand pos i j).val) place = 0 := by
    let f i := intPrefix (fun j => (x.firstRankOperand pos i j).val) (place + 4)
    have hp : ¬ 0 < (Finset.range count).kthLargest 3 f := by
      intro h
      have hc := (Finset.lt_kthLargest_iff (by decide) (le_refl (0 : ℤ))).mp h
      have hsub : (Finset.range count).filter (fun i => 0 < f i) ⊆ {0} := by
        intro i hi
        have hv := (Finset.mem_filter.mp hi).2
        by_contra hn
        have hne : i ≠ 0 := by simpa using hn
        simp [f, RetentionInputDigits.firstRankOperand, holes i hne, zeroDig, intPrefix] at hv
      have card := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at card
      omega
    have hz : (Finset.range count).kthLargest 3 f = 0 :=
      le_antisymm (not_lt.mp hp) Finset.kthLargest_nonneg
    change (Finset.range count).kthLargest 3 f / 16 = _
    rw [hz, Int.zero_ediv]
  unfold rankDigits
  cases t <;> simp only [diffDigit, approx, mul_zero, sub_zero] <;> rfl

private theorem scoreFinalRank_zero (x : RetentionInputDigits Unit) (count : ℕ)
    (pos : ℕ → Option Unit) (holes : ∀ i ≠ 0, pos i = none)
    (defaultZero : x.oldDefault = fun _ => zeroDig) :
    x.finalRankDigits pos 3 count 0 = zeroDig := by
  have hz (t : ℕ) := scoreSingletonRank_zero x count pos holes t
  let digits : Bool → ℕ → Dig := fun useRank =>
    if useRank then rankDigits 3 count (x.firstRankOperand pos) else x.oldDefault
  have allZero : digits = fun _ _ => zeroDig := by
    funext k t
    cases k <;> simp [digits, hz, defaultZero]
  change NumCtx.dig digits ⟨.main finalRankExpr, 0, 0⟩ = _
  rw [allZero]
  have select := strm_sel ((fun (_ : Bool) (_ : ℕ) => zeroDig))
    (n := NumNode.main finalRankExpr) (a := .leaf false) (b := .leaf true)
    (A := maxAut) rfl rfl rfl rfl (fun _ _ _ => rfl) 0 0
  change NumCtx.dig _ ⟨.main finalRankExpr, 0, 0⟩ = _ at select
  rw [select]
  have hz' (i : Bool) : strm (fun _ _ => zeroDig) (.main (.leaf i)) 0 = fun _ => zeroDig := by
    funext j
    exact NumCtx.dig_leaf (fun _ _ => zeroDig) i j 0
  rw [hz' false, hz' true]
  decide

-- A successful exposure reads the second coordinate at the requested place.
-- A selected child bypasses the outer scaling. The same row gives digit zero one place
-- earlier and restores the cursor in both runs.
example :
    let origin : ExactOrigin := ⟨[⟨0, 9⟩, ⟨1, 0⟩], ⟨0, 4⟩⟩
    let node := SourceTour.atSource (K := 4) origin [some 1, some 2]
    let q : KeptVisitInput := ⟨7, 1, 0⟩
    let x : RetentionInputDigits Unit := ⟨fun _ i => unitBitDigit (if i = 0 then 0 else 4),
      fun _ => zeroDig⟩
    let pos : ℕ → Option Unit := fun i => if i = 0 then some () else none
    let expr : NumExpr RowOutputInput := .mul (.const 1 4) (.leaf .second)
    let selected : expr.ScheduledNode := ⟨.main (.leaf .second), by
      exact NumExpr.child_mem_nodes expr.main_mem_nodes (b := true) rfl⟩
    let oracle := RowOutputStack.scoreRowReply (S := ℕ) expr 3 2 3 2 q
      (fun _ i => i == 0) x pos
    let score := RowOutputStack.scoreProc expr 3 2 3 2 4 .auxiliary 1 0 0 (some selected)
    score.raw.RunsTo ((q, node), 4) oracle (score.start ((q, node), 4), none) 11
      (toDig 1, 11) ∧
    score.raw.RunsTo ((q, node), 3) oracle (score.start ((q, node), 3), none) 11
      (zeroDig, 11) := by
  intro origin node q x pos expr selected oracle score
  let count := NormalizedMoments.compatibleCapacity 3 1 0
  have ordinal : SourceTour.retainedOrdinal 3 2 3 2 q node (fun _ i => i == 0) = some 0 := by
    decide
  have positive : 0 < count := by
    dsimp only [count, NormalizedMoments.compatibleCapacity]
    positivity
  have rank := scoreFinalRank_zero x count pos (by intro i hi; simp [pos, hi]) rfl
  have exposed : SourceTour.retainedExposure 3 2 3 2 q node .auxiliary 1 0 0
      (fun _ i => i == 0) x pos = true := by
    rw [SourceTour.retainedExposure, ordinal]
    simp only [Option.getD_some, show 0 < NormalizedMoments.compatibleCapacity 3 1 0 from positive,
      ite_true, Option.any_some, decide_eq_true_eq, RowAccessClass.Admits, streamPrefix_zero,
      show x.finalRankDigits pos 3 (NormalizedMoments.compatibleCapacity 3 1 0) 0 = zeroDig
        from rank]
    norm_num [RowAccessClass.entryThreshold, RowAccessClass.rankThreshold,
      RetentionInputDigits.firstRankOperand, pos, x, zeroDig, unitBitDigit, toDig]
  have run (j : ℕ) := RowOutputStack.scoreProc_runsTo_of_row expr 3 2 3 2 4 .auxiliary (θ := 1)
    (by norm_num) 0 0 q node j oracle 11 (fun _ i => i == 0) x pos (some selected)
    (fun _ => rfl) rfl (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [RowOutputStack.scoreRowDigit, exposed, ordinal, Option.elim_some, ↓reduceIte] at run
  have digit (j : ℕ) :
      x.rowOutputDigits (.leaf .second) pos 3 count (some ()) j = unitBitDigit 4 j := by
    rw [RetentionInputDigits.rowOutputDigits, NumCtx.dig_leaf]
    rfl
  have applyRun (j : ℕ) := run j
  change ∀ j, score.raw.RunsTo ((q, node), j) oracle (score.start ((q, node), j), none) 11
    (x.rowOutputDigits (.leaf .second) pos 3 count (some ()) j, 11) at applyRun
  simp only [digit] at applyRun
  exact ⟨applyRun 4, applyRun 3⟩

end ScoreExposureChecks
