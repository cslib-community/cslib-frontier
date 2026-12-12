/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CopyPortDigit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetainedScoreProc
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowOutputProc
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SinglePortDigit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.TaskOutputDigits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FoldRight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer

/-!
# Score arithmetic on the ordinal evaluator stack

The score read starts the numeric schedule at a retained ordinal and a binary digit place.
Arithmetic calls preserve the ordinal and the unary cap. The underlying evaluator receives
ordinary row and ordinal requests with numeric frames omitted and saved procedure states erased.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack.RowOutputStack

open Cslib.StreamArithmetic Cslib.StreamArithmetic.NumExpr
open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

variable {e : NumExpr RowOutputInput} {K : ℕ}

/-- The selected retained ordinal and the requested output digit place. -/
structure Entry where
  /-- Index in the current group's retained list. -/
  ordinal : ℕ
  /-- The output's digit place. -/
  place : ℕ

/-- Frame the binary ordinal before the binary digit place. -/
enc_structure encEntry : Entry where
  ordinal : encNat, place : encNat

/-- A numeric entry with a possible override of the main expression. -/
structure NumericEntry (e : NumExpr RowOutputInput) where
  /-- The node to start at, or none to start the main expression. -/
  node : Option e.ScheduledNode
  /-- The retained ordinal and requested digit place. -/
  position : Entry

/-- Frame the optional finite node before the retained ordinal and digit place. -/
enc_structure encNumericEntry (e : NumExpr RowOutputInput) : NumericEntry e where
  node : (encOption (encFinite e.ScheduledNode)), position : encEntry

/-- Run a shared estimator call, start a numeric node, or resume a numeric operand. -/
abbrev Request (e : NumExpr RowOutputInput) (K : ℕ) :=
  OrdinalStack.Request K ⊕ (NumericEntry e ⊕ Option e.OperandCall)

/-- Tag the shared request separately from the root and numeric requests. -/
abbrev encRequest (e : NumExpr RowOutputInput) (K : ℕ) : Request e K ↪ List Bool :=
  encSum (OrdinalStack.encRequest K) (encSum (encNumericEntry e) (encScheduledRequest e))

/-- The selected numeric node, defaulting to the main expression. -/
@[expose] def entryNode (entry : NumericEntry e) : e.ScheduledNode :=
  entry.node.getD ⟨.main e, e.main_mem_nodes⟩

private theorem entryNode_space (e : NumExpr RowOutputInput) :
    ComputableInSpace (entryNode (e := e)) (encNumericEntry e) (encFinite e.ScheduledNode)
      fun x => (encNumericEntry e x).length :=
  budget_optionGetD (⟨.main e, e.main_mem_nodes⟩ : e.ScheduledNode)
    (encNumericEntry_node_budget e (budget_id (.refl _)))

/-- Start the row-output expression at the selected child port and the requested
place. The surrounding evaluator replays `SinglePortOperand.scope` for this call. -/
noncomputable def singlePortOutputProc (e : NumExpr RowOutputInput) (K : ℕ) :
    Proc (encOption encSinglePortOperand) (encRequest e K) encDig encDig :=
  let enc := encOption encSinglePortOperand
  let selected := budget_id (enc := enc) (.refl _)
  let child := budget_optionGetD (⟨0, 0, 0⟩ : SinglePortOperand) selected
  let entry := encEntry_mk_budget (encSinglePortOperand_ordinal_budget child)
    (encSinglePortOperand_place_budget child)
  (singlePortDigitProc.comap Option.isSome (budget_optionIsSome selected)).mapAsk (fun x =>
    let q := x.1.getD ⟨0, 0, 0⟩
    .inr (.inl ⟨none, ⟨q.ordinal, q.place⟩⟩))
    (budget_sumInr (budget_sumInl (encNumericEntry_mk_budget e (budget_const none)
      (budget_comp_linear entry (fst enc encUnit)))))

/-- The selected numeric request returns the caller's digit and restores its registers
when the child output has that restoring behavior. An absent route returns zero. -/
theorem singlePortOutputProc_runsTo {S : Type} (e : NumExpr RowOutputInput) (K : ℕ)
    (selected : Option SinglePortOperand) (oracle : Request e K → S → Dig × S)
    (s : S) (digits : SinglePortOperand → Dig)
    (read : ∀ q, selected = some q →
      oracle (.inr (.inl ⟨none, ⟨q.ordinal, q.place⟩⟩)) s = (digits q, s)) :
    let k := singlePortOutputProc e K
    k.raw.RunsTo selected oracle (k.start selected, none) s
      (selected.elim zeroDig digits, s) := by
  intro k
  let q := selected.getD ⟨0, 0, 0⟩
  have run := k.runsTo_raw selected oracle s
  suffices value : (k.script selected).run oracle s = (selected.elim zeroDig digits, s) by
    rwa [value] at run
  change ((singlePortDigitProc.script selected.isSome).mapAsk
    (fun _ => (.inr (.inl ⟨none, ⟨q.ordinal, q.place⟩⟩) : Request e K))).run oracle s = _
  rw [Proc.run_mapAsk _ _
    (oracle := fun _ => oracle (.inr (.inl ⟨none, ⟨q.ordinal, q.place⟩⟩)))
    (fun _ _ => rfl)]
  cases selected with
  | none => exact run_singlePortDigitProc false _ s zeroDig (by simp)
  | some r => exact run_singlePortDigitProc true _ s (digits r) (fun _ => read r rfl)

/-- Only a selected port can suspend. The saved frame carries no reconstructed
registers, and the numeric request contains only the ordinal and digit place. -/
theorem singlePortOutputProc_saves (e : NumExpr RowOutputInput) (K : ℕ)
    {selected : Option SinglePortOperand} {z : (singlePortOutputProc e K).Z}
    {req : Request e K} (h : (singlePortOutputProc e K).Saves selected z req) :
    ∃ q, selected = some q ∧ req = .inr (.inl ⟨none, ⟨q.ordinal, q.place⟩⟩) ∧
      ((singlePortOutputProc e K).enc z).length = 0 := by
  let q := selected.getD ⟨0, 0, 0⟩
  change ∃ r : Unit, singlePortDigitProc.Saves selected.isSome z r ∧
    req = .inr (.inl ⟨none, ⟨q.ordinal, q.place⟩⟩) at h
  obtain ⟨r, hs, rfl⟩ := h
  obtain ⟨present, empty⟩ := singlePortDigitProc_saves hs
  obtain ⟨q', hq⟩ := Option.isSome_iff_exists.mp present
  subst selected
  exact ⟨q', rfl, rfl, empty⟩

/-- Route the selected ordinal and score place to the chosen numeric entry. -/
@[expose] def scoreRequest (place : ℕ) (q : SourceTour.RoutedScoreRequest K)
    (node : Option e.ScheduledNode := none) : Request e K :=
  match q with
  | .inl q => .inl q
  | .inr ordinal => .inr (.inl ⟨node, ⟨ordinal, place⟩⟩)

private theorem scoreRequest_space (e : NumExpr RowOutputInput) (K : ℕ)
    (node : Option e.ScheduledNode) :
    ComputableInSpace (fun x : ℕ × SourceTour.RoutedScoreRequest K => scoreRequest x.1 x.2 node)
      (encPair encNat (SourceTour.encRoutedScoreRequest K)) (encRequest e K)
      fun x => (encPair encNat (SourceTour.encRoutedScoreRequest K) x).length := by
  have shared := budget_sumInl (encC := encSum (encNumericEntry e) (encScheduledRequest e))
    (snd encNat (OrdinalStack.encRequest K))
  have entry := budget_sumInr (encB := OrdinalStack.encRequest K)
    (budget_sumInl (encC := encScheduledRequest e)
      (encNumericEntry_mk_budget e (budget_const node)
        (encEntry_mk_budget (snd encNat encNat) (fst encNat encNat))))
  exact (sumElimSnd shared entry).of_enc_eq fun ⟨_, q⟩ => by cases q <;> rfl

/-- The retained-score procedure uses the combined evaluator's numeric root request
when the exposure comparison succeeds. The parent supplies the output place. -/
def scoreProc (e : NumExpr RowOutputInput) (m walk capacity N K : ℕ) (c : RowAccessClass)
    (θ : ℝ) (b precision : ℕ) (node : Option e.ScheduledNode := none) :
    Proc (encPair (SourceTour.encRetainedSourceInput K) encNat) (encRequest e capacity)
      (OrdinalStack.encReply capacity) encDig :=
  let input := SourceTour.encRetainedSourceInput K
  let par := encPair input encNat
  let req := SourceTour.encRoutedScoreRequest capacity
  let scan := (SourceTour.routedRetainedScoreProc m walk capacity N K c θ b precision).comap
    Prod.fst (fst input encNat)
  let h := budget_prod ((fst par req).snd') (snd par req)
  scan.mapAsk (fun ⟨(_, place), q⟩ => scoreRequest place q node)
    (budget_comp_linear (scoreRequest_space e capacity node) h)

/-- Two numeric-node choices run the same retained scan when their routed requests
receive the same replies. The numeric evaluation itself is supplied by the oracle. -/
theorem scoreProc_runsTo_of_route {S : Type} (e : NumExpr RowOutputInput)
    (m walk capacity N K : ℕ) (c : RowAccessClass) (θ : ℝ) (b precision : ℕ)
    (sourceNode targetNode : Option e.ScheduledNode)
    (input : (KeptVisitInput × SourceTour.Node K) × ℕ)
    (sourceOracle targetOracle : Request e capacity → S → OrdinalStack.Reply capacity × S)
    (s : S) (out : Dig × S)
    (route : ∀ q live,
      sourceOracle (scoreRequest input.2 q sourceNode) live =
        targetOracle (scoreRequest input.2 q targetNode) live) :
    let source := scoreProc e m walk capacity N K c θ b precision sourceNode
    let target := scoreProc e m walk capacity N K c θ b precision targetNode
    source.raw.RunsTo input sourceOracle (source.start input, none) s out →
      target.raw.RunsTo input targetOracle (target.start input, none) s out := by
  intro source target h
  let scan := (SourceTour.routedRetainedScoreProc m walk capacity N K c θ b precision).script
    input.1
  have eq : (source.script input).run sourceOracle s =
      (target.script input).run targetOracle s := by
    change (scan.mapAsk (scoreRequest input.2 · sourceNode)).run sourceOracle s =
      (scan.mapAsk (scoreRequest input.2 · targetNode)).run targetOracle s
    rw [Proc.run_mapAsk _ _ (fun _ _ => rfl),
      Proc.run_mapAsk _ _ (fun q live => (route q live).symm)]
  have run := target.runsTo_raw input targetOracle s
  rw [← eq, (source.runsTo_raw input sourceOracle s).unique h] at run
  exact run

private def baseRequest : Request e K → Option (OrdinalStack.Request K)
  | .inl q => some q
  | .inr _ => none

private theorem baseRequest_space (e : NumExpr RowOutputInput) (K : ℕ) :
    ComputableInSpace (baseRequest (e := e) (K := K)) (encRequest e K)
      (encOption (OrdinalStack.encRequest K)) fun r => (encRequest e K r).length :=
  (sumElim (budget_optionSome (budget_id (enc := OrdinalStack.encRequest K) (.refl _)))
    (budget_const (encIn := encSum (encNumericEntry e) (encScheduledRequest e)) none)).of_enc_eq
    fun q => by cases q <;> rfl

/-- Keep numeric operands on the new schedule and forward shared row requests. -/
@[expose] def outputRequest : RowOutputRequest e K → Request e K
  | .inl r => .inr (.inr r)
  | .inr r => .inl (.inr (.inr r))

private theorem outputRequest_space (e : NumExpr RowOutputInput) (K : ℕ) :
    ComputableInSpace (outputRequest (e := e) (K := K)) (encRowOutputRequest e K)
      (encRequest e K) fun r => (encRowOutputRequest e K r).length :=
  (sumElim (budget_sumInr (encB := OrdinalStack.encRequest K)
    (budget_sumInr (encB := encNumericEntry e)
      (budget_id (enc := encScheduledRequest e) (.refl _))))
    (budget_sumInl (encC := encSum (encNumericEntry e) (encScheduledRequest e))
      (budget_sumInr (encB := encUnit)
        (budget_sumInr (encB := encOption TerminalFrame.encOrdinalRequest)
          (budget_id (enc := encRoute K) (.refl _)))))).of_enc_eq
    fun q => by cases q <;> rfl

/-- Start or advance the numeric schedule. A root keeps the unary cap and reserves
its fixed lookahead before admitting the requested place. Ordinary calls preserve
both the retained ordinal and the waiting arithmetic context. -/
@[expose] def step (p : RowOutputRegisters e) : Request e K → RowOutputRegisters e
  | .inl _ => p
  | .inr (.inl ⟨node, start⟩) =>
    ⟨⟨p.numeric.cap, some (entryNode ⟨node, start⟩),
      min start.place (p.numeric.cap - e.height * gapBound e), 0⟩, start.ordinal⟩
  | .inr (.inr q) => {p with numeric := p.numeric.step q}

private theorem step_space (e : NumExpr RowOutputInput) (K : ℕ) :
    let input := encPair (encRowOutputRegisters e) (encRequest e K)
    ComputableInSpace (fun x => step x.1 x.2) input (encRowOutputRegisters e)
      fun x => (input x).length := by
  let ep := encRowOutputRegisters e
  let ee := encNumericEntry e
  let entry := snd ep ee
  let position := encNumericEntry_position_budget e entry
  have hc := encScheduleContext_cap_budget e
    (encRowOutputRegisters_numeric_budget e (fst ep ee))
  have ht := budget_natMin (encEntry_place_budget position)
    (budget_natSub (budget_unaryToNat hc) (budget_const (e.height * gapBound e)))
  have hn := budget_optionSome (budget_comp_linear (entryNode_space e) entry)
  have hcxt := encScheduleContext_mk_budget e hc hn ht (budget_const 0)
  have hroot := encRowOutputRegisters_mk_budget e hcxt (encEntry_ordinal_budget position)
  let eq := encScheduledRequest e
  have hn := encRowOutputRegisters_numeric_budget e (fst ep eq)
  have hop := encRowOutputRegisters_mk_budget e
    (budget_comp_linear (ScheduleContext.step_space e) (budget_prod hn (snd ep eq)))
    (encRowOutputRegisters_ordinal_budget e (fst ep eq))
  exact (sumElimSnd (fst ep (OrdinalStack.encRequest K)) (sumElimSnd hroot hop)).of_enc_eq
    fun ⟨_, q⟩ => by rcases q with _ | _ | _ <;> rfl

private theorem step_grow (e : NumExpr RowOutputInput) (K : ℕ) :
    ∃ C : ℕ, ∀ (p : RowOutputRegisters e) (q : Request e K),
      (encRowOutputRegisters e (step p q)).length ≤
        (encRowOutputRegisters e p).length + C * ((encRequest e K q).length + 1) := by
  refine ⟨4 * Nat.card e.ScheduledNode + 20, fun p q => ?_⟩
  rcases q with q | start | q
  · exact Nat.le_add_right ..
  · obtain ⟨node, start⟩ := start
    have ht := Turing.MultiTapeTM.length_encNat_mono
      (Nat.min_le_left start.place (p.numeric.cap - e.height * gapBound e))
    have hnode := (length_encFinite_lt (entryNode ⟨node, start⟩ : e.ScheduledNode)).le
    simp only [step, encRowOutputRegisters_apply, encScheduleContext_apply,
      encRequest, encNumericEntry_apply, encEntry_apply, encSum_inr, encSum_inl, List.length_cons,
      length_encPair, encOption_some, Nat.add_mul, Nat.mul_assoc]
    have hpaid : Nat.card e.ScheduledNode ≤
        Nat.card e.ScheduledNode * ((encRequest e K (.inr (.inl ⟨node, start⟩))).length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    simp only [encRequest, encNumericEntry_apply, encEntry_apply, encSum_inr, encSum_inl,
      List.length_cons, length_encPair] at hpaid
    have hb : (encNat (0 : ℕ)).length = 0 := rfl
    omega
  · have h := ScheduleContext.length_step_le p.numeric q
    simp only [step, encRowOutputRegisters_apply, encRequest, encSum_inr, List.length_cons,
      length_encPair, Nat.add_mul, Nat.mul_assoc]
    omega

/-- The arithmetic root has the original unary cap and exact entry when its place
leaves space for the expression's lookahead. -/
theorem step_entry (p : RowOutputRegisters e) (entry : NumericEntry e)
    (hplace : entry.position.place + e.height * gapBound e ≤ p.numeric.cap) :
    step p (.inr (.inl entry) : Request e K) =
      ⟨⟨p.numeric.cap, some (entryNode entry), entry.position.place, 0⟩,
        entry.position.ordinal⟩ := by
  obtain ⟨node, start⟩ := entry
  change start.place + e.height * gapBound e ≤ p.numeric.cap at hplace
  have ht : start.place ≤ p.numeric.cap - e.height * gapBound e := by omega
  simp only [step, Nat.min_eq_left ht]

private theorem step_cap (p : RowOutputRegisters e) (q : Request e K) :
    (step p q).numeric.cap = p.numeric.cap := by
  rcases q with _ | _ | r
  · rfl
  · rfl
  · exact ScheduleContext.step_cap p.numeric r

/-- The score controller's script is its retained-source run with the exposed digit
callback addressed to the numeric entry. -/
theorem scoreProc_runsTo {S : Type} (e : NumExpr RowOutputInput) (m walk capacity N K : ℕ)
    (c : RowAccessClass) (θ : ℝ) (b precision : ℕ) (q : KeptVisitInput) (k : SourceTour.Node K)
    (place : ℕ) (oracle : Request e capacity → S → OrdinalStack.Reply capacity × S)
    (s : S) (result : Dig × S) (node : Option e.ScheduledNode := none) :
    let source := SourceTour.routedRetainedScoreProc m walk capacity N K c θ b precision
    let p := scoreProc e m walk capacity N K c θ b precision node
    source.raw.RunsTo (q, k) (fun r => oracle (scoreRequest place r node))
      (source.start (q, k), none) s result →
    p.raw.RunsTo ((q, k), place) oracle (p.start ((q, k), place), none) s result := by
  intro source p h
  let input := SourceTour.encRetainedSourceInput K
  let req := SourceTour.encRoutedScoreRequest capacity
  let par := encPair input encNat
  have args := budget_prod ((fst par req).snd') (snd par req)
  have h' := RawProc.RunsTo.comap (x' := ((q, k), place)) (fst input encNat) h
  exact RawProc.RunsTo.mapAsk (oracle' := oracle)
    (budget_comp_linear (scoreRequest_space e capacity node) args) h'

private theorem gatedOrdinalOutput {R : Type} (resolved : Option ℕ) (count : ℕ)
    (admit : ℕ → Prop) [DecidablePred admit] (output : ℕ → R) (zero : R) :
    let selected := if resolved.getD count < count then resolved else none
    (if selected.any (fun i => decide (admit i)) then resolved.elim zero output else zero) =
      selected.elim zero (fun i => if admit i then output i else zero) := by
  dsimp only
  cases resolved with
  | none => simp only [Option.getD_none, lt_self_iff_false, ite_false, Option.any_none,
      Bool.false_eq_true, Option.elim_none]
  | some i =>
    simp only [Option.getD_some]
    by_cases hi : i < count
    · simp only [hi, ite_true, Option.any_some, decide_eq_true_eq, Option.elim_some]
    · simp only [hi, ite_false, Option.any_none, Bool.false_eq_true, Option.elim_none]

/-- The signed digit of the addressed row output and scheduled arithmetic node. -/
@[expose] noncomputable def numericEntryDigit {ι : Type} (x : RetentionInputDigits ι)
    (pos : ℕ → Option ι) (K count : ℕ) (entry : NumericEntry e) : Dig :=
  NumCtx.dig (x.rowOutputOperand pos K count (pos entry.position.ordinal))
    ⟨(entryNode entry).val, entry.position.place, 0⟩

open Cslib.LogSpaceEstimation NormalizedMoments in
/-- The score of a recovered source is zero off the exposure test, and is the
selected entry's digit in the same clamped row when the test succeeds. -/
@[expose] noncomputable def scoreRowDigit {ι : Type} (e : NumExpr RowOutputInput)
    (m walk capacity N K : ℕ) (c : RowAccessClass) (θ : ℝ) (b precision : ℕ)
    (q : KeptVisitInput) (node : SourceTour.Node K) (place : ℕ) (keep : ℕ → ℕ → Bool)
    (x : RetentionInputDigits ι) (pos : ℕ → Option ι)
    (numericNode : Option e.ScheduledNode := none) : Dig :=
  let count := compatibleCapacity capacity 1 0
  let resolved := SourceTour.retainedOrdinal m walk capacity N q node keep
  if SourceTour.retainedExposure m walk capacity N q node c θ b precision keep x pos then
    resolved.elim zeroDig fun i =>
      (pos i).elim zeroDig fun _ => numericEntryDigit x pos capacity count
        ⟨numericNode, ⟨i, place⟩⟩
  else zeroDig

open Cslib.LogSpaceEstimation NormalizedMoments in
/-- A passing score reader returns the scheduled digit at its resolved endpoint. -/
theorem scoreRowDigit_of_exposure {ι : Type} (e : NumExpr RowOutputInput)
    (m walk capacity N K : ℕ) (c : RowAccessClass) (θ : ℝ) (b precision : ℕ)
    (q : KeptVisitInput) (node : SourceTour.Node K) (place : ℕ) (keep : ℕ → ℕ → Bool)
    (x : RetentionInputDigits ι) (pos : ℕ → Option ι) {i : ℕ} {y : ι}
    (pass : SourceTour.retainedExposure m walk capacity N q node c θ b precision keep x pos =
      true)
    (ordinal : SourceTour.retainedOrdinal m walk capacity N q node keep = some i)
    (endpoint : pos i = some y) (numericNode : Option e.ScheduledNode := none) :
    scoreRowDigit e m walk capacity N K c θ b precision q node place keep x pos numericNode =
      numericEntryDigit x pos capacity (compatibleCapacity capacity 1 0)
        ⟨numericNode, ⟨i, place⟩⟩ := by
  simp only [scoreRowDigit, pass, ite_true, ordinal, endpoint, Option.elim_some]

open Cslib.LogSpaceEstimation NormalizedMoments Matrix.FourthRootHierarchyParams in
/-- Each digit read at an exposed detector endpoint is the canonical unit-score
digit of that endpoint. The result depends on the selected endpoint and the
clamped row, so different ordinal names for the same endpoint give identical
digits. -/
theorem scoreRowDigit_eq_unitScoreDigit {ι : Type} {m K : ℕ}
    (τ : RowTaskData m) {detector : ℕ} (hscore : τ.kind = .score detector)
    (walk capacity N b c ζBits rounds precision : ℕ) (q : KeptVisitInput)
    (source : SourceTour.Node K) (keep : ℕ → ℕ → Bool) (x : RetentionInputDigits ι)
    {pos : ℕ → Option ι} {ordinal : ℕ} {y : ι}
    (pass : SourceTour.retainedExposure m walk capacity N q source .score
      concreteParams.θ b precision keep x pos = true)
    (hordinal : SourceTour.retainedOrdinal m walk capacity N q source keep = some ordinal)
    (endpoint : pos ordinal = some y) (place : ℕ) :
    let expr := τ.outputExpr (b + 3) c ζBits rounds
    let node := τ.unitScoreNode (b + 3) c ζBits rounds detector hscore
    scoreRowDigit expr m walk capacity N K .score concreteParams.θ
        b precision q source place keep x pos (some node) =
      x.rowOutputDigits (unitRowExpr (b + 3) .score) pos capacity
        (compatibleCapacity capacity 1 0) (some y) place := by
  intro expr node
  rw [scoreRowDigit_of_exposure expr m walk capacity N K .score concreteParams.θ
    b precision q source place keep x pos pass hordinal endpoint (some node)]
  simp only [numericEntryDigit, entryNode, Option.getD_some, node, RowTaskData.unitScoreNode_val,
    endpoint, RetentionInputDigits.rowOutputDigits]

open Cslib.LogSpaceEstimation Cslib.RowCompression Cslib.SignedDigitStream
  Matrix.FourthRootHierarchyParams in
/-- At an admitted detector endpoint the selected arithmetic node reads the
unit-interval score of the clamped row, including its default-padded rank. -/
theorem scoreRowDigit_unitScore_value {ι : Type} {m K : ℕ}
    (τ : RowTaskData m) {detector : ℕ} (hscore : τ.kind = .score detector)
    (walk capacity N b c ζBits rounds precision : ℕ) (q : KeptVisitInput)
    (source : SourceTour.Node K) (keep : ℕ → ℕ → Bool) (x : RetentionInputDigits ι)
    {pos : ℕ → Option ι} {mask : Finset ι} {z : ℝ} {w : ι → Fin 2 → ℝ}
    (hlist : PosList mask z w (NormalizedMoments.compatibleCapacity capacity 1 0) pos)
    (hK : 0 < capacity) (hz0 : 0 ≤ z)
    (hnorm : ∀ y i, |streamVal (fun t => (x.entry y i t).val)| ≤ 1)
    (hw : ∀ y i, (2 : ℝ) ^ (b + 3) * streamVal (fun t => (x.entry y i t).val) = w y i)
    (hzNorm : |streamVal (fun t => (x.oldDefault t).val)| ≤ 1)
    (hz : (2 : ℝ) ^ (b + 3) * streamVal (fun t => (x.oldDefault t).val) = z)
    {ordinal : ℕ} {y : ι}
    (pass : SourceTour.retainedExposure m walk capacity N q source .score
      concreteParams.θ b precision keep x pos = true)
    (hordinal : SourceTour.retainedOrdinal m walk capacity N q source keep = some ordinal)
    (endpoint : pos ordinal = some y) :
    let expr := τ.outputExpr (b + 3) c ζBits rounds
    let node := τ.unitScoreNode (b + 3) c ζBits rounds detector hscore
    streamVal (fun t => (scoreRowDigit expr m walk capacity N K .score concreteParams.θ
        b precision q source t keep x pos (some node)).val) =
      concreteParams.ϕ (w y 0) * concreteParams.ρ (firstRank mask capacity z w) := by
  intro expr node
  calc
    _ = streamVal (fun t => (x.rowOutputDigits (unitRowExpr (b + 3) .score) pos capacity
        (NormalizedMoments.compatibleCapacity capacity 1 0) (some y) t).val) :=
      congrArg streamVal (funext fun t => congrArg (fun d : Dig => d.val)
        (scoreRowDigit_eq_unitScoreDigit τ hscore walk capacity N b c ζBits rounds precision
          q source keep x pass hordinal endpoint t))
    _ = _ := x.unitRowDigits_value b .score hlist hK hz0 hnorm hw hzNorm hz y

open Classical Cslib.LogSpaceEstimation TerminalFrame NormalizedMoments in
/-- A retained score uses the row output at its selected ordinal and digit place.
The ordinal and access checks use the same clamped row and padded rank as the
retained exposure procedure. Every request in the run restores the shared state. -/
theorem scoreProc_runsTo_of_row {S ι : Type} (e : NumExpr RowOutputInput)
    (m walk capacity N K : ℕ) (c : RowAccessClass) {θ : ℝ} (hθ : 0 ≤ θ)
    (b precision : ℕ) (q : KeptVisitInput) (node : SourceTour.Node K) (place : ℕ)
    (oracle : Request e capacity → S → OrdinalStack.Reply capacity × S)
    (s : S) (keep : ℕ → ℕ → Bool) (x : RetentionInputDigits ι) (pos : ℕ → Option ι)
    (numericNode : Option e.ScheduledNode) :
    let count := compatibleCapacity capacity 1 0
    let output (i : ℕ) := numericEntryDigit x pos capacity count ⟨numericNode, ⟨i, place⟩⟩
    (∀ r, oracle (.inl (.inr (.inl r))) s =
      (ordinalRetentionReply m walk capacity N q
        (fun req i live => (i.elim false (keep (q.producingGroup - req.lag)), live)) r s).map
          (fun answer => .inr (.inl answer)) id) →
    oracle (.inl (.inr (.inr (.inl (.inr none))))) s = (.inr (.inr (.inr zeroDig)), s) →
    (∀ i < count, ∀ j ≤ precision,
      oracle (.inl (.inr (.inr (clampedReadRoute (some i) ⟨0, j⟩ true)))) s =
        (.inr (.inr (.inr (x.firstRankOperand pos i j))), s)) →
    (∀ j ≤ precision, oracle (.inl (.inr (.inr (finalRankRoute false j)))) s =
      (.inr (.inr (.inr (x.finalRankDigits pos capacity count j))), s)) →
    (∀ i < count,
      oracle (.inr (.inl ⟨numericNode, ⟨i, place⟩⟩)) s =
        (.inr (.inr (.inr (output i))), s)) →
    let score := scoreProc e m walk capacity N K c θ b precision numericNode
    let digit := scoreRowDigit e m walk capacity N K c θ b precision q node place
      keep x pos numericNode
    score.raw.RunsTo ((q, node), place) oracle (score.start ((q, node), place), none) s
      (digit, s) := by
  intro count output hgroup hidle hentry hrank houtput score digit
  let resolved := SourceTour.retainedOrdinal m walk capacity N q node keep
  apply scoreProc_runsTo (node := numericNode)
  have run := SourceTour.routedRetainedScoreProc_runsTo m walk capacity N q node c hθ
    b precision s keep x pos output (fun r => oracle (scoreRequest place r numericNode))
    hgroup hidle hentry hrank houtput
  convert run using 2
  have equal : digit = (if SourceTour.retainedExposure m walk capacity N q node c θ b precision
        keep x pos then resolved.elim zeroDig output else zeroDig) := by
    by_cases h : SourceTour.retainedExposure m walk capacity N q node
        c θ b precision keep x pos = true
    · obtain ⟨i, y, hi, hy⟩ := SourceTour.retainedExposure_endpoint m walk capacity N q node
        c hθ b precision keep x pos h
      have hr : resolved = some i := hi
      simp only [h, ite_true, hr, Option.elim_some, output, count]
      exact scoreRowDigit_of_exposure e m walk capacity N K c θ b precision q node place
        keep x pos h hi hy numericNode
    · simp only [digit, scoreRowDigit, h, Bool.false_eq_true, ite_false]
  rw [equal]
  dsimp only [resolved]
  unfold SourceTour.retainedExposure
  exact gatedOrdinalOutput _ _ _ output zeroDig

/-- The score reader retains its local frame under request translation. Only the
numeric entry adds a digit place and reframes the ordinal. -/
theorem scoreProc_saves (e : NumExpr RowOutputInput) (m walk capacity N K : ℕ)
    (c : RowAccessClass) (θ : ℝ) (b precision : ℕ) (node : Option e.ScheduledNode := none) :
    let source := SourceTour.routedRetainedScoreProc m walk capacity N K c θ b precision
    let p := scoreProc e m walk capacity N K c θ b precision node
    ∀ {q : KeptVisitInput} {k : SourceTour.Node K} {place : ℕ} {z : p.Z}
      {req : Request e capacity},
      p.Saves ((q, k), place) z req →
      ∃ (r : SourceTour.RoutedScoreRequest capacity) (saved : source.Z),
        source.Saves (q, k) saved r ∧ req = scoreRequest place r node ∧
        (p.enc z).length + 2 * (encRequest e capacity req).length + 1 =
          (source.enc saved).length + 2 * (SourceTour.encRoutedScoreRequest capacity r).length + 1 +
            (match r with
            | .inl _ => 0
            | .inr i => 2 * ((encNat i).length + (encNat place).length + 3 +
              2 * (encOption (encFinite e.ScheduledNode) node).length)) := by
  intro source p q k place z req hs
  let saved : source.Z := by exact z
  change ∃ r, source.Saves (q, k) saved r ∧ req = scoreRequest place r node at hs
  obtain ⟨r, hr, rfl⟩ := hs
  refine ⟨r, saved, hr, rfl, ?_⟩
  change (source.enc saved).length +
    2 * (encRequest e capacity (scoreRequest place r node)).length + 1 = _
  rcases r with r | i
  · rfl
  · simp only [scoreRequest, encRequest, SourceTour.encRoutedScoreRequest, encSum_inr,
      encSum_inl, List.length_cons, encNumericEntry_apply,
      encEntry_apply, length_encPair]
    omega

/-- Changing only the score expression selected by a request preserves the saved scan frame. -/
theorem scoreProc_saves_of_route (e : NumExpr RowOutputInput) (m walk capacity N K : ℕ)
    (c : RowAccessClass) (θ : ℝ) (b precision : ℕ)
    (sourceNode targetNode : Option e.ScheduledNode) :
    let source := scoreProc e m walk capacity N K c θ b precision sourceNode
    let target := scoreProc e m walk capacity N K c θ b precision targetNode
    ∀ {q : KeptVisitInput} {k : SourceTour.Node K} {place : ℕ} {z : source.Z}
      {r : Request e capacity}, source.Saves ((q, k), place) z r →
      ∃ ask frame, r = scoreRequest place ask sourceNode ∧
        target.Saves ((q, k), place) frame (scoreRequest place ask targetNode) ∧
        (target.enc frame).length = (source.enc z).length := by
  intro source target q k place z r hs
  let scan := SourceTour.routedRetainedScoreProc m walk capacity N K c θ b precision
  let frame : scan.Z := by exact z
  let targetFrame : target.Z := by exact z
  change ∃ request, scan.Saves (q, k) frame request ∧
    r = scoreRequest place request sourceNode at hs
  obtain ⟨ask, hsave, eq⟩ := hs
  refine ⟨ask, targetFrame, eq, ?_, rfl⟩
  change ∃ request, scan.Saves (q, k) frame request ∧
    scoreRequest place ask targetNode = scoreRequest place request targetNode
  exact ⟨ask, hsave, rfl⟩

open Cslib.LogSpaceEstimation Cslib.RowCompression TerminalFrame NormalizedMoments in
/-- A translated read adds the encoded digit place only to the numeric entry.
Earlier-group retention requests keep the slack bound of their replayed group. -/
theorem scoreProc_saves_bound (e : NumExpr RowOutputInput) (m walk capacity N K : ℕ)
    (c : RowAccessClass) (θ : ℝ) (b precision : ℕ) (node : Option e.ScheduledNode := none) :
    let p := scoreProc e m walk capacity N K c θ b precision node
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {k : SourceTour.Node K} {j : ℕ} {z : p.Z}
      {r : Request e capacity}, p.Saves ((q, k), j) z r →
      ∃ source : SourceTour.RetainedScoreRequest, r = scoreRequest j
        (SourceTour.retainedScoreRoute source) node ∧
        let charge := (p.enc z).length + 2 * (encRequest e capacity r).length + 4
        match source with
        | .retention req =>
          ∃ f, SourceTour.retainedAddress k = some f ∧ f.groupLag ≤ q.producingGroup ∧
            ∃ lag ≤ f.groupLag,
            (req = none ∨ ∃ i, req = some ⟨lag, i⟩ ∧
              ((⟨lag, i⟩ : OrdinalRequest).replay q).validCandidate
                m walk capacity N = true) ∧
            charge ≤ C * dyadicSlack (groups q.budget) (q.producingGroup - lag)
        | .idle => charge ≤ C
        | .exposure i req =>
          i < compatibleCapacity capacity 1 0 ∧
            (req = none ∨ ∃ k j, j ≤ precision ∧ req = some (k, j)) ∧ charge ≤ C
        | .digit i =>
          i < compatibleCapacity capacity 1 0 ∧ charge ≤ C + 2 * (encNat j).length := by
  intro p
  obtain ⟨B, hB⟩ :=
    SourceTour.routedRetainedScoreProc_saves m walk capacity N K c θ b precision
  let cap := compatibleCapacity capacity 1 0
  let extra := 2 * (encNat cap).length + 9 +
    4 * (encOption (encFinite e.ScheduledNode) node).length
  let C := B + extra
  refine ⟨C, fun {q k j z r} hs => ?_⟩
  obtain ⟨request, saved, hsave, rfl, he⟩ :=
    scoreProc_saves e m walk capacity N K c θ b precision node hs
  obtain ⟨source, rfl, hsrc⟩ := hB hsave
  refine ⟨source, rfl, ?_⟩
  cases source with
  | retention req =>
    obtain ⟨f, hf, horizon, lag, hlag, hv, hl⟩ := hsrc
    refine ⟨f, hf, horizon, lag, hlag, hv, ?_⟩
    have hpos := dyadicSlack_pos (groups q.budget) (q.producingGroup - lag)
    have hstep := Nat.le_mul_of_pos_right extra hpos
    simp only [p, C, extra, SourceTour.retainedScoreRoute, Nat.add_zero, Nat.add_mul] at he hl ⊢
    rw [Nat.add_mul] at hstep
    omega
  | idle =>
    simp only [p, C, extra, SourceTour.retainedScoreRoute, Nat.add_zero] at he hsrc ⊢
    omega
  | exposure i req =>
    obtain ⟨hi, hreq, hl⟩ := hsrc
    refine ⟨hi, hreq, ?_⟩
    simp only [p, C, extra, SourceTour.retainedScoreRoute, Nat.add_zero] at he hl ⊢
    omega
  | digit i =>
    obtain ⟨hi, hl⟩ := hsrc
    refine ⟨hi, ?_⟩
    have hlen : (encNat i).length ≤ (encNat cap).length :=
      Turing.MultiTapeTM.length_encNat_mono hi.le
    simp only [p, C, extra, SourceTour.retainedScoreRoute] at he hl ⊢
    omega

open Cslib.LogSpaceEstimation TerminalFrame NormalizedMoments in
/-- The expected reply to a row request of the retained score reader. Retention
reads the addressed group. Current coordinates, padded rank and numeric output
read the clamped row, and administrative requests return signed zero. -/
@[expose] noncomputable def scoreRowReply {S ι : Type} (e : NumExpr RowOutputInput)
    (m walk capacity N : ℕ) (q : KeptVisitInput) (keep : ℕ → ℕ → Bool)
    (x : RetentionInputDigits ι) (pos : ℕ → Option ι) (r : Request e capacity) (s : S) :
    OrdinalStack.Reply capacity × S :=
  let count := compatibleCapacity capacity 1 0
  let digit : Dig → OrdinalStack.Reply capacity × S := fun d => (.inr (.inr (.inr d)), s)
  match r with
  | .inl (.inr (.inl r)) =>
    (ordinalRetentionReply m walk capacity N q
      (fun req i live => (i.elim false (keep (q.producingGroup - req.lag)), live)) r s).map
      (fun answer => .inr (.inl answer)) id
  | .inl (.inr (.inr (.inr (.inr (.inl (.finalRank false), call))))) =>
    digit (x.finalRankDigits pos capacity count call.place)
  | .inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨.currentClamp, ordinal⟩), call))))) =>
    digit ((pos ordinal).elim zeroDig fun y => x.entry y call.signal call.place)
  | .inr (.inl entry) => digit (numericEntryDigit x pos capacity count entry)
  | _ => digit zeroDig

open Cslib.LogSpaceEstimation TerminalFrame NormalizedMoments in
/-- Native call certificates for the requests of a retained score read. Retention
may replay an older producing group. The exposure and numeric calls read the
current clamped row, and the idle request supplies signed zero. -/
structure ScoreRowCalls (m walk capacity N : ℕ) (q : KeptVisitInput)
    (place precision : ℕ)
    (native : Request e capacity → Prop)
    (numericNode : Option e.ScheduledNode := none) : Prop where
  /-- Read the retained ordinal in an addressed group of the recovered source. -/
  retention : ∀ address : Option OrdinalRequest,
    (∀ a, address = some a → a.lag ≤ q.producingGroup ∧
      (a.replay q).validCandidate m walk capacity N = true) →
    native (.inl (.inr (.inl address)))
  /-- Return signed zero without a row read. -/
  idle : native (.inl (.inr (.inr (.inl (.inr none)))))
  /-- Read the clamped first coordinate at a place used by the exposure test. -/
  coordinate : ∀ i < compatibleCapacity capacity 1 0, ∀ j ≤ precision,
    native (.inl (.inr (.inr (clampedReadRoute (some i) ⟨0, j⟩ true))))
  /-- Read the padded rank at a place used by the exposure test. -/
  rank : ∀ j ≤ precision, native (.inl (.inr (.inr (finalRankRoute false j))))
  /-- Evaluate the score expression at the selected ordinal and digit place. -/
  numeric : ∀ i < compatibleCapacity capacity 1 0,
    native (.inr (.inl ⟨numericNode, ⟨i, place⟩⟩))

open Cslib.LogSpaceEstimation TerminalFrame in
/-- The canonical row replies preserve the cursor and callback state. -/
theorem scoreRowReply_state {S ι : Type} (e : NumExpr RowOutputInput)
    (m walk capacity N : ℕ) (q : KeptVisitInput) (keep : ℕ → ℕ → Bool)
    (x : RetentionInputDigits ι) (pos : ℕ → Option ι) (r : Request e capacity) (s : S) :
    (scoreRowReply e m walk capacity N q keep x pos r s).2 = s := by
  unfold scoreRowReply
  split
  · rename_i address
    cases address with
    | none => rfl
    | some a =>
      rw [TerminalFrame.run_ordinalRetentionReply_some m walk capacity N q a s keep _ rfl
        (fun _ _ => rfl)]
      rfl
  all_goals rfl

open Cslib.LogSpaceEstimation TerminalFrame in
/-- Changing the certificate for each row request preserves the route coverage. -/
theorem ScoreRowCalls.imp {m walk capacity N : ℕ} {q : KeptVisitInput}
    {place precision : ℕ} {native other : Request e capacity → Prop}
    {numericNode : Option e.ScheduledNode}
    (calls : ScoreRowCalls m walk capacity N q place precision native numericNode)
    (h : ∀ r, native r → other r) :
    ScoreRowCalls m walk capacity N q place precision other numericNode where
  retention address haddr := h _ (calls.retention address haddr)
  idle := h _ calls.idle
  coordinate i hi j hj := h _ (calls.coordinate i hi j hj)
  rank j hj := h _ (calls.rank j hj)
  numeric i hi := h _ (calls.numeric i hi)

open Cslib.LogSpaceEstimation TerminalFrame in
/-- A legal suspended score frame has the certificate for its requested row call. -/
theorem ScoreRowCalls.saved {m walk capacity N K : ℕ} {q : KeptVisitInput}
    {node : SourceTour.Node K} {place precision : ℕ} {native : Request e capacity → Prop}
    {numericNode : Option e.ScheduledNode}
    (calls : ScoreRowCalls m walk capacity N q place precision native numericNode)
    (c : RowAccessClass) (θ : ℝ) (b : ℕ) :
    let score := scoreProc e m walk capacity N K c θ b precision numericNode
    ∀ {z r}, score.Saves ((q, node), place) z r → native r := by
  intro score z r saved
  obtain ⟨_, bound⟩ := scoreProc_saves_bound e m walk capacity N K c θ b precision numericNode
  obtain ⟨source, rfl, next⟩ := bound saved
  cases source with
  | retention address =>
    obtain ⟨_, _, horizon, lag, hlag, valid, _⟩ := next
    apply calls.retention address
    intro a ha
    rcases valid with rfl | ⟨i, he, hv⟩
    · cases ha
    · have ea : a = ⟨lag, i⟩ := (Option.some.inj (ha.symm.trans he))
      subst a
      exact ⟨hlag.trans horizon, hv⟩
  | idle => exact calls.idle
  | exposure i read =>
    obtain ⟨hi, hread, _⟩ := next
    rcases hread with rfl | ⟨which, j, hj, rfl⟩
    · exact calls.idle
    · cases which
      · exact calls.coordinate i hi j hj
      · exact calls.rank j hj
  | digit i => exact calls.numeric i next.1

open Cslib.LogSpaceEstimation TerminalFrame NormalizedMoments in
/-- Score-reader calls agree with the canonical row replies. Only the requests
actually saved by the procedure require a native call certificate. The run carries
an untouched word register alongside the row state. -/
theorem scoreProc_row_calls {α Par S ι : Type} {capacity : ℕ}
    {e : NumExpr RowOutputInput} {encA : α ↪ List Bool} {encPar : Par ↪ List Bool}
    {encS : S ↪ List Bool}
    (P : ProcSystem encA encPar (encRequest e capacity) (OrdinalStack.encReply capacity) encS)
    (a : α) (waiting : List P.Frame) (W : ℕ)
    (m walk N K : ℕ) (c : RowAccessClass) {θ : ℝ} (hθ : 0 ≤ θ)
    (b precision : ℕ) (q : KeptVisitInput) (node : SourceTour.Node K) (place : ℕ)
    (s : S) (keep : ℕ → ℕ → Bool) (x : RetentionInputDigits ι) (pos : ℕ → Option ι)
    (need : Request e capacity → ℕ) {AnswerOk : OrdinalStack.Reply capacity → Prop}
    (numericNode : Option e.ScheduledNode) :
    let score := scoreProc e m walk capacity N K c θ b precision numericNode
    let reply := scoreRowReply e m walk capacity N q keep x pos
    let digit := scoreRowDigit e m walk capacity N K c θ b precision q node place
      keep x pos numericNode
    let native (r : Request e capacity) := Calls P.body P.encFrame encS a W waiting
      (((r, none), none), s) (need r) (reply r s) AnswerOk
    ScoreRowCalls m walk capacity N q place precision native numericNode →
    let input := ((q, node), place)
    let readRow := fun r (state : ℕ × S) => (reply r state.2).map id (state.1, ·)
    (∀ word d, d = digit →
      score.raw.RunsTo input readRow (score.start input, none) (word, s) (d, word, s)) ∧
      ∀ z r, score.Saves input z r → (reply r s).2 = s ∧ native r := by
  intro score reply digit native calls input readRow
  refine ⟨?_, ?_⟩
  · intro word d hd
    subst d
    refine scoreProc_runsTo_of_row e m walk capacity N K c hθ b precision q node place readRow
      (word, s) keep x pos numericNode ?_ rfl (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    intro address
    cases address with
    | none => rfl
    | some a =>
      change ((ordinalRetentionReply m walk capacity N q
        (fun req i live => (i.elim false (keep (q.producingGroup - req.lag)), live)) (some a) s).map
        (fun answer => (.inr (.inl answer) : OrdinalStack.Reply capacity)) id).map id
        (word, ·) = (ordinalRetentionReply m walk capacity N q
          (fun req i live => (i.elim false (keep (q.producingGroup - req.lag)), live))
          (some a) (word, s)).map (fun answer => .inr (.inl answer)) id
      rw [run_ordinalRetentionReply_some m walk capacity N q a s keep _ rfl (fun _ _ => rfl),
        run_ordinalRetentionReply_some m walk capacity N q a (word, s) keep _ rfl (fun _ _ => rfl)]
      rfl
  · intro z r saved
    exact ⟨scoreRowReply_state e m walk capacity N q keep x pos r s, calls.saved c θ b saved⟩

open Cslib.LogSpaceEstimation Cslib.RowCompression TerminalFrame in
/-- The immediate frames of a retained score read are bounded by the owning row's
budget and the binary length of the requested place. The budget of a lower row
call is separate and can be added after lifting its frame encoding. -/
theorem scoreProc_saved_stack_charge (e : NumExpr RowOutputInput) (m walk capacity N K : ℕ)
    (c : RowAccessClass) (θ : ℝ) (b precision : ℕ) (node : Option e.ScheduledNode := none) :
    let score := scoreProc e m walk capacity N K c θ b precision node
    ∃ C : ℕ, ∀ {q : KeptVisitInput} {node : SourceTour.Node K} {j : ℕ} {z : score.Z}
      {r : Request e capacity}, score.Saves ((q, node), j) z r →
      (score.enc z).length + 2 * (encRequest e capacity r).length + 4 ≤
        C * (q.budget + 1) + 2 * (encNat j).length := by
  intro score
  obtain ⟨C, bound⟩ := scoreProc_saves_bound e m walk capacity N K c θ b precision node
  refine ⟨C, ?_⟩
  intro q node j z r saved
  obtain ⟨source, _, charge⟩ := bound saved
  have full : C ≤ C * (q.budget + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  cases source with
  | retention req =>
    obtain ⟨_, _, _, lag, _, _, paid⟩ := charge
    exact paid.trans ((Nat.mul_le_mul_left C (dyadicSlack_groups_le _ _)).trans
      (Nat.le_add_right ..))
  | idle => exact charge.trans (full.trans (Nat.le_add_right ..))
  | exposure i req => exact charge.2.2.trans (full.trans (Nat.le_add_right ..))
  | digit i => exact charge.2.trans (Nat.add_le_add_right full _)

private def arithmeticKind (q : NumericEntry e ⊕ Option e.OperandCall) : Option e.ScheduledNode :=
  match q with
  | .inl entry => some (entryNode entry)
  | .inr r => r.map OperandCall.node

private theorem arithmeticKind_space (e : NumExpr RowOutputInput) :
    let enc := encSum (encNumericEntry e) (encScheduledRequest e)
    ComputableInSpace (arithmeticKind (e := e)) enc
      (encOption (encFinite e.ScheduledNode)) fun r => (enc r).length := by
  let en := encFinite e.ScheduledNode
  have hroot := budget_optionSome (entryNode_space e)
  have hopen := optionElim (encE := encOption en) none
    (budget_optionSome (encOperandCall_node_budget e (budget_id (.refl _))))
  exact (sumElim hroot hopen).of_enc_eq fun q => by rcases q with _ | _ | _ <;> rfl

private def decodeAnswer : OrdinalStack.Reply K → Option (Reply K)
  | .inr (.inr r) => some r
  | _ => none

private theorem decodeAnswer_space (K : ℕ) :
    ComputableInSpace (decodeAnswer (K := K)) (OrdinalStack.encReply K)
      (encOption (encReply K)) fun r => (OrdinalStack.encReply K r).length :=
  (sumElim (budget_const (encIn := encBool) none)
    (sumElim (budget_const (encIn := encOption encNat) none)
      (budget_optionSome (budget_id (.refl _))))).of_enc_eq
    fun r => by rcases r with _ | _ | _ <;> rfl

section System

variable {α Par σ : Type} {encA : α ↪ List Bool} {encPar : Par ↪ List Bool}
  {encS : σ ↪ List Bool}
  (P : ProcSystem encA encPar (OrdinalStack.encRequest K) (OrdinalStack.encReply K) encS)

/-- Frame the numeric context before the underlying evaluator's parameters. -/
abbrev encParameters (e : NumExpr RowOutputInput) (encPar : Par ↪ List Bool) :=
  encPair (encRowOutputRegisters e) encPar

private def kind : Request e K → Option (P.κ ⊕ e.ScheduledNode)
  | .inl q => (P.kind q).map .inl
  | .inr q => (arithmeticKind q).map .inr

private theorem kind_space :
    let _ := P.finite
    ComputableInSpace (kind (e := e) P) (encRequest e K)
      (encOption (encFinite (P.κ ⊕ e.ScheduledNode))) fun q => (encRequest e K q).length := by
  let _ := P.finite
  let out := encOption (encFinite (P.κ ⊕ e.ScheduledNode))
  have hbase := optionElim (encA := encFinite P.κ) (encE := out) none
    (of_finite (some ∘ Sum.inl))
  have hnum := optionElim (encA := encFinite e.ScheduledNode) (encE := out) none
    (of_finite (some ∘ Sum.inr))
  refine (sumElim (budget_comp_linear hbase P.kind_space)
    (budget_comp_linear hnum (arithmeticKind_space e))).of_enc_eq ?_
  intro q
  rcases q with q | q
  · cases h : P.kind q <;> simp [kind, h, out]
  · cases h : arithmeticKind q <;> simp [kind, h, out]

private def controller :
    P.κ ⊕ e.ScheduledNode → RawProc (encParameters e encPar) (encRequest e K)
      (OrdinalStack.encReply K) (OrdinalStack.encReply K)
  | .inl k =>
    let p := (P.proc k).comap Prod.snd (snd (encRowOutputRegisters e) encPar)
    p.mapAsk (Sum.inl ∘ Prod.snd) (budget_sumInl (snd _ _))
  | .inr n =>
    let p := (rowOutputProc K n).raw.comap Prod.fst (fst (encRowOutputRegisters e) encPar)
    let p := p.mapAnswers decodeAnswer (fun r => .inr (.inr r)) (decodeAnswer_space K)
      (budget_sumInr (budget_sumInr (budget_id (.refl _))))
    let asks := budget_comp_linear (outputRequest_space e K)
      (snd (encParameters e encPar) (encRowOutputRequest e K))
    p.mapAsk (fun x => outputRequest x.2) asks

private abbrev Saved := Option (Σ k, (controller (e := e) P k).Z)

private abbrev encSaved : Saved (e := e) P ↪ List Bool :=
  let _ := P.finite
  encOption (encSigma (encFinite (P.κ ⊕ e.ScheduledNode)) fun k => (controller (e := e) P k).enc)

private abbrev encTrace := ProcSystem.encRequestStack (encRequest e K) (encSaved (e := e) P)

private def project (x : Request e K × List (Request e K × Saved (e := e) P)) :
    OrdinalStack.Request K × List P.Frame :=
  ((baseRequest x.1).getD (.inr (.inl none)),
    x.2.filterMap fun f => (baseRequest f.1).map (fun q => (q, none)))

private theorem project_space :
    ComputableInSpace (project (e := e) P) (encTrace (e := e) P)
      (ProcSystem.encRequestStack (OrdinalStack.encRequest K) (encOption P.encZ))
      fun x => (encTrace (e := e) P x).length :=
  ProcSystem.projectRequests_space (baseRequest (e := e) (K := K)) (.inr (.inl none)) none
    (baseRequest_space e K)

private def initial (e : NumExpr RowOutputInput) (cap : ℕ) : RowOutputRegisters e :=
  ⟨⟨cap, none, 0, 0⟩, 0⟩

private theorem initial_space (cap : α → ℕ)
    (hcap : ComputableInSpace cap encA encUnary fun a => (encA a).length.log2) :
    ComputableInSpace (fun a => initial e (cap a)) encA (encRowOutputRegisters e)
      fun a => (encA a).length.log2 :=
  encRowOutputRegisters_mk_budget e
    (encScheduleContext_mk_budget e hcap (budget_const none) (budget_const 0) (budget_const 0))
    (budget_const 0)

/-- Interpret the fixed row expression alongside the ordinary ordinal evaluator. The
cap is derived once from the input. Numeric requests are routed on the same stack
and preserve the underlying row replay context. -/
def system (cap : α → ℕ)
    (hcap : ComputableInSpace cap encA encUnary fun a => (encA a).length.log2) :
    ProcSystem encA (encParameters e encPar) (encRequest e K) (OrdinalStack.encReply K) encS where
  κ := P.κ ⊕ e.ScheduledNode
  finite := let _ := P.finite; inferInstance
  kind := kind P
  proc := controller P
  par := fun (trace, a) =>
    (ProcSystem.reconstruct (fun a => initial e (cap a)) step (trace, a),
      P.par (project P trace, a))
  leaf := fun ((trace, s), a) =>
    (baseRequest trace.1).elim (.inr (.inr (.inr zeroDig)), s) fun _ =>
      P.leaf ((project P trace, s), a)
  kind_space := kind_space P
  par_space := by
    obtain ⟨C, hC⟩ := step_grow e K
    let et := encTrace (e := e) P
    have hcover : CoversContext et encA _ := .refl _
    have hinput : (fun x : _ × α => (encA x.2).length.log2) ≼
        (fun x => (et x.1).length + (encA x.2).length.log2) := .of_le fun _ => Nat.le_add_left _ _
    have hnum := ProcSystem.reconstruct_space (encZ := encSaved (e := e) P)
      (initial_space (e := e) cap hcap) (step_space e K) hC
    have hbase := budget_comp_linear (project_space (e := e) P) (budget_registers hcover)
    exact budget_prod hnum (budget_let (S := fun a => (encA a).length.log2)
      hbase P.par_space hcover hinput)
  leaf_space := by
    let er := encPair (encTrace (e := e) P) encS
    have hcover : CoversContext er encA _ := .refl _
    have hinput : (fun x : _ × α => (encA x.2).length.log2) ≼
        (fun x => (er x.1).length + (encA x.2).length.log2) := .of_le fun _ => Nat.le_add_left _ _
    have regs := budget_registers hcover
    have hbase := budget_comp_linear (project_space (e := e) P) regs.fst'
    have hleaf := budget_let (S := fun a => (encA a).length.log2)
      (budget_prod hbase regs.snd') P.leaf_space hcover hinput
    have hq := budget_comp_linear (baseRequest_space e K) regs.fst'.fst'
    have hidle := budget_prod (budget_const (encB := OrdinalStack.encReply K)
      (.inr (.inr (.inr zeroDig)))) regs.snd'
    refine (budget_ite (budget_optionIsSome hq) hleaf hidle).of_enc_eq ?_
    rintro ⟨⟨⟨q, waiting⟩, s⟩, a⟩
    cases h : baseRequest q <;> simp [h]

variable (cap : α → ℕ)
  (hcap : ComputableInSpace cap encA encUnary fun a => (encA a).length.log2)

local notation "sys" => system (e := e) P cap hcap

/-- A numeric controller keeps its node tag when installed on the combined stack. -/
def numericKind (node : e.ScheduledNode) : (sys).κ := Sum.inr node

/-- The arithmetic dispatcher uses the same node that the entry installs. -/
theorem system_entry_kind (entry : NumericEntry e) :
    (sys).kind (.inr (.inl entry)) = some (numericKind P cap hcap (entryNode entry)) := by
  unfold system kind numericKind arithmeticKind
  rfl

/-- The underlying evaluator replays only shared ordinal and row requests. -/
def baseWaiting (waiting : List (sys).Frame) : List P.Frame :=
  waiting.filterMap fun f => (baseRequest f.1).map (fun q => (q, none))

/-- The arithmetic wrapper preserves the idle row's scope replay. Its numeric
expression frames are absent from the ordinal request projection. -/
theorem system_scopeReplay {m : ℕ} (p : EstimatorParams) (rounds N : ℕ)
    (rowContext : Par → Context m)
    (replay : Context.ScopeReplay p rounds N
      (fun waiting a => rowContext (P.par ((.inr (.inl none), waiting), a)))
      (fun r => (.inr (.inr (.inl (.inl r))), none))) :
    Context.ScopeReplay p rounds N
      (fun waiting a => rowContext ((sys).par ((.inl (.inr (.inl none)), waiting), a)).2)
      (fun r => (.inl (.inr (.inr (.inl (.inl r)))), none)) :=
  replay.transport (baseWaiting P cap hcap) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Projecting the operand's scope onto the row-output stack installs the descriptor's
actual lower row. The child retains the root's scratch bound, including any
reserved arithmetic lookahead, at every tier of that row. -/
theorem system_singlePort_context {m : ℕ} (p : EstimatorParams) (rounds l N rate : ℕ)
    (rowContext : Par → Context m)
    (replay : Context.ScopeReplay p rounds N
      (fun waiting a => rowContext (P.par ((.inr (.inl none), waiting), a)))
      (fun r => (.inr (.inr (.inl (.inl r))), none)))
    (a : α) (waiting : List (sys).Frame) (i : Parameters m K) (q : SinglePortOperand)
    (owned : rowContext ((sys).par ((.inl (.inr (.inl none)), waiting), a)).2 = i.context)
    (selected : i.singlePortOperand p rounds l N rate = some q)
    (valid : i.forward.base.ValidGroup) :
    let frames : List (sys).Frame := (q.scope K).map fun r =>
      (.inl (.inr (.inr (.inl (.inl r)))), none)
    let entry : Request e K := .inr (.inl ⟨none, ⟨q.ordinal, q.place⟩⟩)
    let ctx := rowContext ((sys).par ((entry, frames ++ waiting), a)).2
    ∃ (r : Row m) (child : RowCallData m) (origin : Call),
      i.context.row = some r ∧ i.call = some origin ∧
      (Desc.ofNat m N r.slack q.descriptor).singlePortCall
        {p with roof := i.context.roof} r.task rounds N r.query.budget r.slack
        i.context.modulus r.environment = some child ∧
      q.ordinal = child.port ∧
      ctx = ⟨i.context.modulus, i.context.roof, some (Row.ofCall child)⟩ ∧
      (∃ offset, i.current.digitReplay = some (.inr offset) ∧
        replayValuePlace origin.place offset = some q.place) ∧
      ∀ (tier : Fin 2048) (coefficient reserve : ℕ), 20 ≤ coefficient →
        origin.place + coefficient * i.rank + reserve ≤ cap a →
        q.place + coefficient * ctx.rankAt tier + reserve ≤ cap a := by
  intro frames entry ctx
  obtain ⟨r, child, origin, hrow, howner, hcall, ordinal, _, installed, read, hprecision⟩ :=
    Parameters.singlePortOperand_spec p rounds l N rate selected valid
  have hctx : ctx = ⟨i.context.modulus, i.context.roof, some (Row.ofCall child)⟩ := by
    change rowContext ((sys).par ((.inl (.inr (.inl none)), frames ++ waiting), a)).2 = _
    rw [(system_scopeReplay P cap hcap p rounds N rowContext replay).prepend a (q.scope K) waiting,
      owned]
    exact installed
  refine ⟨r, child, origin, hrow, howner, hcall, ordinal, hctx, read, ?_⟩
  intro tier coefficient reserve hc hroom
  rw [hctx]
  have room : 0 + 20 ≤ coefficient * r.slack := by
    change 20 ≤ coefficient * r.query.slack
    exact hc.trans (Nat.le_mul_of_pos_right _ r.query.slack_pos)
  simpa only [Nat.zero_add] using
    (Nat.add_le_add_right ((hprecision tier).2 coefficient 0 room) reserve).trans hroom

/-- Enter the ordinary row-output controller at the port selected by a copy
value read. Its parameters come from the copy's child scope, including the
reduced clock and moved environment. The caller has already entered the parent
cursor and supplies the digit place for this scheduled leaf. -/
theorem system_copyValue_context {m : ℕ} (p : EstimatorParams) (rounds l N rate : ℕ)
    (rowContext : Par → Context m)
    (replay : Context.ScopeReplay p rounds N
      (fun waiting a => rowContext (P.par ((.inr (.inl none), waiting), a)))
      (fun r => (.inr (.inr (.inl (.inl r))), none)))
    (a : α) (waiting : List (sys).Frame) (i : Parameters m K) (origin : Call)
    (owned : rowContext ((sys).par ((.inl (.inr (.inl none)), waiting), a)).2 = i.context)
    (howner : i.call = some origin) {read : CopyValueRead m}
    (selected : i.copyValueRead p rounds l N rate = some read) (place : ℕ) :
    let scope := copyValueScope (K := K) origin.descriptor read.child.port
    let frames : List (sys).Frame := scope.map fun r => (.inl (.inr (.inr (.inl (.inl r)))), none)
    let entry : Request e K := .inr (.inl ⟨none, ⟨read.child.port, place⟩⟩)
    rowContext ((sys).par ((entry, frames ++ waiting), a)).2 =
      ⟨i.context.modulus, i.context.roof, some (Row.ofCall read.child)⟩ := by
  intro scope frames entry
  change rowContext ((sys).par ((.inl (.inr (.inl none)), frames ++ waiting), a)).2 = _
  rw [(system_scopeReplay P cap hcap p rounds N rowContext replay).prepend a scope waiting, owned]
  exact Parameters.copyValueRead_scope p rounds l N rate howner selected

/-- At a shared callback, the existing evaluator's parameters come from the projected
waiting requests. Numeric root and operand frames introduce no row-context step. -/
theorem system_base_context (q : OrdinalStack.Request K) (waiting : List (sys).Frame) (a : α) :
    ((sys).par ((.inl q, waiting), a)).2 = P.par ((q, baseWaiting P cap hcap waiting), a) := by
  unfold system project baseWaiting baseRequest
  rfl

private theorem project_erase (q : Request e K) (waiting : List (sys).Frame) :
    project P (q, waiting.map fun f => (f.1, none)) = project P (q, waiting) := by
  simp only [project, List.filterMap_map, Function.comp_def]
  rfl

/-- The arithmetic and ordinary parameters depend only on the waiting requests. -/
theorem system_par_erase (q : Request e K) (waiting : List (sys).Frame) (a : α) :
    (sys).par ((q, waiting.map fun f => (f.1, none)), a) = (sys).par ((q, waiting), a) := by
  let init := fun a => initial e (cap a)
  change (ProcSystem.reconstruct init step ((q, waiting.map fun f => (f.1, none)), a),
      P.par (project P (q, waiting.map fun f => (f.1, none)), a)) =
    (ProcSystem.reconstruct init step ((q, waiting), a), P.par (project P (q, waiting), a))
  rw [ProcSystem.reconstruct_map_frames (fun _ => none), project_erase P cap hcap]

/-- The ordinary leaf sees the same requests when saved numeric states are erased. -/
theorem system_leaf_erase (q : Request e K) (waiting : List (sys).Frame) (a : α) (s : σ) :
    (sys).leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      (sys).leaf (((q, waiting), s), a) := by
  change (baseRequest q).elim _ (fun _ =>
    P.leaf ((project P (q, waiting.map fun f => (f.1, none)), s), a)) =
      (baseRequest q).elim _ (fun _ => P.leaf ((project P (q, waiting), s), a))
  rw [project_erase P cap hcap]

private def baseKind : P.κ ↪ (sys).κ where
  toFun := Sum.inl
  inj' := fun _ _ h => Sum.inl.inj h

/-- A request for the underlying row evaluator keeps its local controller frame. -/
def baseFrame (frame : P.Frame) : (sys).Frame :=
  (.inl frame.1, frame.2.map fun ⟨k, z⟩ => ⟨baseKind (e := e) P cap hcap k, z⟩)

private theorem baseWaiting_cons (frame : P.Frame) (waiting : List (sys).Frame) :
    baseWaiting P cap hcap (baseFrame P cap hcap frame :: waiting) =
      (frame.1, none) :: baseWaiting P cap hcap waiting := by
  unfold baseWaiting baseFrame
  rfl

/-- All projected ordinal frames already have empty controller states. -/
theorem baseWaiting_erase (waiting : List (sys).Frame) :
    (baseWaiting P cap hcap waiting).map (fun f => (f.1, none)) =
      baseWaiting P cap hcap waiting := by
  induction waiting with
  | nil => rfl
  | cons frame waiting ih =>
    unfold baseWaiting at ih ⊢
    rw [List.filterMap_cons]
    cases baseRequest frame.1 <;> simp only [Option.map_none, Option.map_some, List.map_cons, ih]

local notation "baseFactor" => 2 * Nat.card (ProcSystem.κ (sys)) + 3

private theorem baseFrame_cost (frame : P.Frame) :
    ((sys).encFrame (baseFrame P cap hcap frame)).length + 1 ≤
      baseFactor * ((P.encFrame frame).length + 1) := by
  let _ := P.finite
  let _ := (sys).finite
  let extra := 2 * Nat.card (sys).κ + 2
  have hb : ((sys).encFrame (baseFrame P cap hcap frame)).length ≤
      (P.encFrame frame).length + extra := by
    rcases frame with ⟨q, _ | ⟨k, z⟩⟩
    · simp only [baseFrame, Option.map_none, ProcSystem.encFrame, length_encPair,
        encOption_none, List.length_nil, encRequest, encSum_inl, List.length_cons, extra]
      omega
    · let tag := baseKind (e := e) P cap hcap k
      have ht := (length_encFinite_lt tag).le
      change ((sys).encFrame (.inl q, some ⟨tag, z⟩)).length ≤ _
      rw [(sys).length_encFrame_some (.inl q) tag z, P.length_encFrame_some]
      change 2 * (encRequest e K (.inl q)).length + 2 * (encFinite (sys).κ tag).length +
        ((P.proc k).enc z).length + 3 ≤ _
      simp only [encRequest, encSum_inl, List.length_cons, extra]
      omega
  have hscale : extra ≤ extra * ((P.encFrame frame).length + 1) :=
    Nat.le_mul_of_pos_right extra (Nat.succ_pos _)
  change _ ≤ (extra + 1) * _
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem baseBody_map (a : α)
    (hpar : ∀ q waiting, P.par ((q, waiting.map fun f => (f.1, none)), a) =
      P.par ((q, waiting), a))
    (hleaf : ∀ q waiting s, P.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      P.leaf (((q, waiting), s), a))
    {l : List P.Frame} {waiting : List (sys).Frame}
    (hwaiting : baseWaiting P cap hcap waiting = l.map fun f => (f.1, none))
    (control : P.Frame × Option (OrdinalStack.Reply K)) (s : σ) :
    (sys).body ((((baseFrame P cap hcap control.1, control.2), waiting), s), a) =
      (P.body (((control, l), s), a)).map
        (Sum.map (Prod.map (baseFrame P cap hcap) (baseFrame P cap hcap)) id) id := by
  rcases control with ⟨⟨q, stored⟩, answer⟩
  let tag := baseKind (e := e) P cap hcap
  have hkind : (sys).kind (.inl q) = (P.kind q).map tag := rfl
  change (sys).body (((((.inl q, stored.map (fun ⟨k, z⟩ => ⟨tag k, z⟩)), answer),
    waiting), s), a) = _
  cases hk : P.kind q with
  | none =>
    rw [hk, Option.map_none] at hkind
    rw [(sys).body_leaf_of_kind hkind, P.body_leaf_of_kind hk]
    change (P.leaf (((q, baseWaiting P cap hcap waiting), s), a)).map Sum.inr id = _
    rw [hwaiting, hleaf]
    rcases P.leaf (((q, l), s), a) with ⟨reply, live⟩
    rfl
  | some k =>
    rw [hk, Option.map_some] at hkind
    rw [(sys).body_proc_of_kind hkind, P.body_proc_of_kind hk]
    have hp : ((sys).par ((.inl q, waiting), a)).2 = P.par ((q, l), a) := by
      rw [system_base_context, hwaiting, hpar]
    have htag : (stored.map (fun ⟨key, z⟩ => ⟨tag key, z⟩)).bind
        (untag (Z := fun t => ((sys).proc t).Z) (tag k)) = stored.bind (untag k) := by
      have h := untag_map (Z' := fun t => ((sys).proc t).Z) tag (fun _ z => z) k stored
      rw [Option.map_id_fun'] at h
      exact h
    rw [RawProc.again_eq, RawProc.again_eq, htag]
    let p : Par := P.par ((q, l), a)
    let input := (stored.bind (untag k)).elim ((P.proc k).start p, none) fun z => (z, answer)
    have hstart : ((sys).proc (tag k)).start ((sys).par ((.inl q, waiting), a)) =
        (P.proc k).start p := by
      change (P.proc k).start ((sys).par ((.inl q, waiting), a)).2 = (P.proc k).start p
      rw [hp]
    have hview : ((sys).proc (tag k)).view
        ((sys).par ((.inl q, waiting), a),
          (stored.bind (untag k)).elim
            (((sys).proc (tag k)).start ((sys).par ((.inl q, waiting), a)), none)
            fun z => (z, answer)) =
        ((P.proc k).view (p, input)).map (Prod.map id Sum.inl) id := by
      change (controller (e := e) P (.inl k)).view _ = _
      simp only [controller, RawProc.mapAsk, RawProc.comap]
      rw [hp]
      erw [hstart]
      rfl
    erw [hview]
    cases (P.proc k).view (p, input) <;> rfl

/-- Run a certified ordinal or row call on the row-output stack. Numeric
waiting frames have no effect on the underlying evaluator's replay. -/
theorem system_base_calls (a : α)
    (hpar : ∀ q waiting, P.par ((q, waiting.map fun f => (f.1, none)), a) =
      P.par ((q, waiting), a))
    (hleaf : ∀ q waiting s, P.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      P.leaf (((q, waiting), s), a))
    (q : OrdinalStack.Request K) {l : List P.Frame} (waiting : List (sys).Frame)
    (hwaiting : baseWaiting P cap hcap waiting = l.map fun f => (f.1, none))
    {s : σ} {out : OrdinalStack.Reply K × σ} {W W' n : ℕ}
    {AnswerOk : OrdinalStack.Reply K → Prop}
    (hsize : baseFactor * (W + 1) ≤ W')
    (hrun : Calls P.body P.encFrame encS a W l (((q, none), none), s) n out AnswerOk) :
    Calls (sys).body (sys).encFrame encS a W' waiting (((.inl q, none), none), s)
      (baseFactor * n) out AnswerOk := by
  have hscaled : W ≤ W' := by
    have hpos : 0 < baseFactor := by omega
    have hW := Nat.le_mul_of_pos_left (W + 1) hpos
    omega
  rcases out with ⟨reply, live⟩
  exact hrun.map (baseFrame P cap hcap) id id
    (fun l waiting => baseWaiting P cap hcap waiting = l.map fun f => (f.1, none))
    (fun {_ _} h frame => by rw [baseWaiting_cons, h, List.map_cons])
    (fun {_ _} h control s => by
      simpa only [Option.map_id, id_eq] using baseBody_map P cap hcap a hpar hleaf h control s)
    (baseFrame_cost P cap hcap) hsize (fun _ h => h.trans hscaled)
    (fun _ h => h) hwaiting

/-- The cap is replayed from the read-only input rather than stored in a waiting frame. -/
theorem system_cap (q : Request e K) (waiting : List (sys).Frame) (a : α) :
    ((sys).par ((q, waiting), a)).1.numeric.cap = cap a := by
  change (ProcSystem.reconstruct (fun a => initial e (cap a)) step
    ((q, waiting), a)).numeric.cap = _
  simp only [ProcSystem.reconstruct, step_cap]
  induction waiting with
  | nil => rfl
  | cons f tail ih => simpa only [List.foldr_cons, step_cap] using ih

/-- The numeric entry installs the selected ordinal and the requested place when the
input cap covers the output place and the expression's lookahead. -/
theorem system_entry_context (entry : NumericEntry e) (waiting : List (sys).Frame) (a : α)
    (hplace : entry.position.place + e.height * gapBound e ≤ cap a) :
    ((sys).par ((.inr (.inl entry), waiting), a)).1 =
      ⟨⟨cap a, some (entryNode entry), entry.position.place, 0⟩,
        entry.position.ordinal⟩ := by
  let init := fun a => initial e (cap a)
  let p := waiting.foldr (fun frame ctx => step ctx frame.1) (init a)
  have h := system_cap P cap hcap (.inr (.inl entry)) waiting a
  change (step p (.inr (.inl entry) : Request e K)).numeric.cap = cap a at h
  rw [step_cap] at h
  change step p (.inr (.inl entry) : Request e K) = _
  rw [step_entry p entry (h.symm ▸ hplace), h]

/-- A present arithmetic operand uses the waiting numeric context. Its root's
retained ordinal and cap survive the numeric call. -/
theorem system_output_context (q : Option e.OperandCall) (saved : (sys).Frame)
    (waiting : List (sys).Frame) (a : α) :
    let parent := ((sys).par ((saved.1, waiting), a)).1
    ((sys).par ((.inr (.inr q), saved :: waiting), a)).1 =
      {parent with numeric := parent.numeric.step q} := by
  exact ProcSystem.reconstruct_cons (fun a => initial e (cap a)) step a
    (.inr (.inr q)) saved waiting

/-- The shared evaluator executes the routed numeric node's raw run. Its replies
carry the same signed digit and shared state as the node procedure. -/
theorem system_output_runsTo (q : Request e K) (n : e.ScheduledNode)
    (waiting : List (sys).Frame) (a : α) (s : σ) (out : Reply K × σ)
    (leaf : RowOutputRequest e K → σ → Reply K × σ)
    (oracle : Request e K → σ → OrdinalStack.Reply K × σ)
    (hread : ∀ r live,
      oracle (outputRequest r) live = (leaf r live).map (fun v => .inr (.inr v)) id) :
    let i := (sys).par ((q, waiting), a)
    let p := (sys).proc (numericKind P cap hcap n)
    let numeric := (rowOutputProc K n).raw
    numeric.RunsTo i.1 leaf (numeric.start i.1, none) s out →
    p.RunsTo i oracle (p.start i, none) s (out.map (fun v => .inr (.inr v)) id) := by
  intro i p numeric h
  have h' := h.comap (fst (encRowOutputRegisters e) encPar)
  change (controller (e := e) P (.inr n)).RunsTo i oracle _ s _
  unfold controller
  refine RawProc.RunsTo.mapAsk _ ?_
  apply RawProc.RunsTo.mapAnswers h'
  intro r live
  rw [hread]
  exact ⟨rfl, rfl⟩

/-- A score entry returns the row expression's prescribed signed digit. The shared
oracle supplies the restoring clamped and numeric operand replies for this entry. -/
theorem system_entry_runsTo {ι : Type} (entry : NumericEntry e) (waiting : List (sys).Frame)
    (a : α) (s : σ) (x : RetentionInputDigits ι) (pos : ℕ → Option ι)
    (count : ℕ) (endpoint : Option ι)
    (hplace : entry.position.place + e.height * gapBound e ≤ cap a)
    (hleaf : (entryNode entry).val.leaf? = none)
    (read : RowOutputRequest e K → σ → Reply K × σ)
    (oracle : Request e K → σ → OrdinalStack.Reply K × σ)
    (hroute : ∀ r live,
      oracle (outputRequest r) live = (read r live).map (fun v => .inr (.inr v)) id) :
    let root : e.ScheduledNode := entryNode entry
    let digit := x.rowOutputOperand pos K count endpoint
    let i := (sys).par ((.inr (.inl entry), waiting), a)
    let p := (sys).proc (numericKind P cap hcap root)
    (∀ q live, read (rowOutputAsk entry.position.ordinal q) live =
      (ScheduledNode.answer root entry.position.place 0 (fun i j u => (digit i j, u)) q live).map
        Sum.inr id) →
    p.RunsTo i oracle (p.start i, none) s
      (.inr (.inr (.inr (NumCtx.dig digit ⟨root.val, entry.position.place, 0⟩))), s) := by
  intro root digit i p hread
  let result := ((.inr (NumCtx.dig digit ⟨root.val, entry.position.place, 0⟩) : Reply K), s)
  change p.RunsTo i oracle (p.start i, none) s (result.map (fun v => .inr (.inr v)) id)
  apply system_output_runsTo P cap hcap (.inr (.inl entry)) root waiting a s result
    read oracle hroute
  have hctx := system_entry_context P cap hcap entry waiting a hplace
  have hle : entry.position.place ≤ cap a := (Nat.le_add_right ..).trans hplace
  have hr := run_rowOutputProc root
    (⟨⟨cap a, some root, entry.position.place, 0⟩,
      entry.position.ordinal⟩ : RowOutputRegisters e)
    hleaf hle (Nat.zero_le _) (fun i j u => (digit i j, u)) read s hread
  have he : ((rowOutputProc K root).script i.1).run read s = result := by
    change ((rowOutputProc K root).script ((sys).par ((.inr (.inl entry), waiting), a)).1).run
      read s = _
    rw [hctx, hr]
    change (NumCtx.run (fun i j u => (digit i j, u)) ⟨root.val, entry.position.place, 0⟩ s).map
      Sum.inr id = _
    rw [NumCtx.run_eq_dig digit (fun _ _ => rfl)]
    rfl
  rw [← he]
  exact (rowOutputProc K root).runsTo_raw i.1 read s

/-- A numeric controller pays for its full shared-stack frame and routed child request
from the numeric cap and the retained ordinal's encoded length. The internal operand
also keeps the scheduler's strict depth decrease. -/
theorem system_output_charge :
    ∃ C : ℕ, ∀ {q : Request e K} {n : e.ScheduledNode} {waiting : List (sys).Frame} {a : α}
      {limit : ℕ} {z : ((sys).proc (numericKind P cap hcap n)).Z} {req : Request e K},
      let i := (sys).par ((q, waiting), a)
      let saved : (sys).Frame := (q, some ⟨numericKind P cap hcap n, z⟩)
      let bounded := {i.1.numeric with cap := limit }
      bounded.Legal limit (gapBound e) → limit ≤ i.1.numeric.cap →
      i.1.numeric.node = some n →
      ((sys).proc (numericKind P cap hcap n)).Saves i z req →
      ∃ source : Option e.OperandCall, req = outputRequest (rowOutputAsk i.1.ordinal source) ∧
        (bounded.step source).Legal limit (gapBound e) ∧
        (i.1.numeric.step source).rank < i.1.numeric.rank ∧
        ((sys).encFrame saved).length + 1 + 2 * (encRequest e K req).length ≤
          2 * (encRequest e K q).length +
            C * (limit + (encNat i.1.ordinal).length + 1) := by
  obtain ⟨D, hD⟩ := rowOutputProc_saves e K
  let evaluator := (sys)
  let _ := evaluator.finite
  let tags := 2 * Nat.card evaluator.κ + 8
  refine ⟨D + tags, fun {q n waiting a limit z req} hp hlimit hn hs => ?_⟩
  let i := evaluator.par ((q, waiting), a)
  let tag := numericKind P cap hcap n
  let saved : evaluator.Frame := (q, some ⟨tag, z⟩)
  change ∃ r, (rowOutputProc K n).Saves i.1 z r ∧ req = outputRequest r at hs
  obtain ⟨r, hr, rfl⟩ := hs
  have hr' := (rowOutputProc_saves_setCap (hp.2.1.trans hlimit) (hp.2.2.1.trans hlimit)
    hp.2.1 hp.2.2.1).2 hr
  obtain ⟨child, he, hlegal, hdepth, _, hcost⟩ :=
    hD (p := {i.1 with numeric := {i.1.numeric with cap := limit }}) hp hn hr'
  simp only [ScheduleContext.step_setCap, ScheduleContext.rank_setCap] at hdepth
  let budget := limit + (encNat i.1.ordinal).length + 1
  have htag : (encFinite evaluator.κ tag).length ≤ Nat.card evaluator.κ :=
    (length_encFinite_lt tag).le
  have htags : 2 * Nat.card evaluator.κ + 8 ≤ tags * budget :=
    Nat.le_mul_of_pos_right tags (Nat.succ_pos _)
  have hreq : (encRequest e K (outputRequest r)).length ≤
      (encRowOutputRequest e K r).length + 2 := by
    cases r <;> simp only [outputRequest, encRequest, encRowOutputRequest, OrdinalStack.encRequest,
      encSum_inl, encSum_inr, List.length_cons] <;> omega
  have hf := evaluator.length_encFrame_some q tag z
  refine ⟨child, congrArg outputRequest he, hlegal, hdepth, ?_⟩
  change (evaluator.encFrame saved).length + 1 + 2 * (encRequest e K (outputRequest r)).length ≤ _
  rw [hf]
  change 2 * (encRequest e K q).length + 2 * (encFinite evaluator.κ tag).length +
    ((rowOutputProc K n).enc z).length + 3 + 1 + 2 * (encRequest e K (outputRequest r)).length ≤
      2 * (encRequest e K q).length + (D + tags) * budget
  change ((rowOutputProc K n).enc z).length + 2 * (encRowOutputRequest e K r).length + 1 ≤
    D * budget at hcost
  rw [Nat.add_mul]
  omega

open Classical in
/-- The arithmetic schedule executes all internal operands on the native row
evaluator. Only reads of the row's first coordinate, second coordinate, or rank
need external certificates. The fixed numeric depth pays for the waiting frames,
and the projected row context is preserved through the arithmetic recursion. -/
private theorem system_numeric_calls :
    ∃ C : ℕ, ∀ (a : α) (ordinal : ℕ) (scope : List P.Frame)
      (digits : RowOutputInput → ℕ → Dig) (readLeaf : Route K → Dig)
      (s : σ) (W limit leafFuel : ℕ) {AnswerOk : OrdinalStack.Reply K → Prop},
      (∀ d : Dig, AnswerOk (.inr (.inr (.inr d)))) →
      (∀ i j, readLeaf (rowOutputLeafRoute ordinal i j) = digits i j) →
      (encS s).length ≤ W → limit ≤ cap a →
      (∀ input j (waiting : List (sys).Frame), j ≤ limit →
        baseWaiting P cap hcap waiting = scope →
        let req := outputRequest (e := e) (.inr (rowOutputLeafRoute ordinal input j))
        Calls (sys).body (sys).encFrame encS a W waiting (((req, none), none), s)
          (2 * (encRequest e K req).length + leafFuel)
          (.inr (.inr (.inr (digits input j))), s) AnswerOk) →
      ∀ (active : NumericEntry e ⊕ Option e.OperandCall) (waiting : List (sys).Frame)
      (n : e.ScheduledNode),
      let q : Request e K := .inr active
      let p := ((sys).par ((q, waiting), a)).1
      let fuel := 2 * (encRequest e K q).length +
        C * (limit + (encNat ordinal).length + 1) * p.numeric.rank + leafFuel
      baseWaiting P cap hcap waiting = scope →
      p.ordinal = ordinal → ({p.numeric with cap := limit } : e.ScheduleContext).Legal
        limit (gapBound e) →
      p.numeric.node = some n → n.val.leaf? = none →
      (sys).kind q = some (numericKind P cap hcap n) → fuel ≤ W →
      Calls (sys).body (sys).encFrame encS a W waiting (((q, none), none), s) fuel
        (.inr (.inr (.inr (NumCtx.dig digits
          ⟨n.val, p.numeric.place, p.numeric.outer⟩))), s) AnswerOk := by
  obtain ⟨D, hD⟩ := system_output_charge P cap hcap
  refine ⟨D + 1, ?_⟩
  intro a ordinal scope digits readLeaf s W limit leafFuel AnswerOk digitOk hreadLeaf hs hlimit
    hleafCalls
  let B := limit + (encNat ordinal).length + 1
  let C := (D + 1) * B
  have hd : D * B < C := by
    change D * B < (D + 1) * B
    rw [Nat.add_mul, Nat.one_mul]
    omega
  let evaluator := (sys)
  let entryCost (q : Request e K) := 2 * (encRequest e K q).length
  have entryFit (q : Request e K) (h : entryCost q + 1 ≤ W) :
      (evaluator.encFrame (q, none)).length ≤ W := by
    change (encPair (encRequest e K) (encOption evaluator.encZ) (q, none)).length ≤ W
    simpa only [length_encPair, encOption_none, List.length_nil, Nat.add_zero] using h
  intro active waiting n
  let measure (q : NumericEntry e ⊕ Option e.OperandCall) (l : List evaluator.Frame) :=
    ((evaluator.par ((.inr q, l), a)).1).numeric.rank
  generalize he : measure active waiting = depth
  induction depth using Nat.strong_induction_on generalizing active waiting n with
  | ind depth ih =>
    intro q p fuel hscope hord hlegal hnode hleaf hkind hW
    let ctx : NumCtx RowOutputInput := ⟨n.val, p.numeric.place, p.numeric.outer⟩
    let digit := fun i j (live : σ) => (digits i j, live)
    let read : RowOutputRequest e K → σ → Reply K × σ :=
      fun r live => match r with
        | .inl token =>
          (ScheduledNode.answer n p.numeric.place p.numeric.outer digit token live).map Sum.inr id
        | .inr r => (.inr (readLeaf r), live)
    let answer := fun v : Reply K => (.inr (.inr v) : OrdinalStack.Reply K)
    let oracle : Request e K → σ → OrdinalStack.Reply K × σ :=
      fun r live => match r with
        | .inr (.inr token) => (read (.inl token) live).map answer id
        | .inl (.inr (.inr route)) => (read (.inr route) live).map answer id
        | _ => (answer (.inr zeroDig), live)
    have hroute (r : RowOutputRequest e K) (live : σ) :
        oracle (outputRequest r) live = (read r live).map answer id := by cases r <;> rfl
    have read_eq (r : Option e.OperandCall) (live : σ) :
        read (rowOutputAsk p.ordinal r) live =
          (ScheduledNode.answer n p.numeric.place p.numeric.outer digit r live).map Sum.inr id := by
      cases r with
      | none => rfl
      | some r =>
        cases hr : r.node.val.leaf? with
        | none =>
          simp only [rowOutputAsk, hr, Option.elim_some, Option.elim_none]
          rfl
        | some input =>
          simp only [rowOutputAsk, hr, Option.elim_some, ScheduledNode.answer]
          rw [NumCtx.run_leaf digit hr]
          change (Sum.inr (readLeaf (rowOutputLeafRoute p.ordinal input r.place)), live) = _
          rw [hord, hreadLeaf]
          rfl
    have hcap' : p.numeric.cap = cap a := system_cap P cap hcap q waiting a
    have hlimit' : limit ≤ p.numeric.cap := hcap'.symm ▸ hlimit
    have localRun := run_rowOutputProc n p hleaf (hlegal.2.1.trans hlimit')
      (hlegal.2.2.1.trans hlimit') digit read s read_eq
    rw [NumCtx.run_eq_dig digits (fun _ _ => rfl)] at localRun
    have raw := (rowOutputProc K n).runsTo_raw p read s
    rw [localRun] at raw
    have run := system_output_runsTo P cap hcap q n waiting a s
      (.inr (NumCtx.dig digits ctx), s) read oracle hroute raw
    let tag := numericKind P cap hcap n
    let par := evaluator.par ((q, waiting), a)
    let savedFrame (z : (evaluator.proc tag).Z) : evaluator.Frame := (q, some ⟨tag, z⟩)
    let bounded := {p.numeric with cap := limit }
    have hcharge {z : (evaluator.proc tag).Z} {req : Request e K}
        (h : (evaluator.proc tag).Saves par z req) :
        ∃ token : Option e.OperandCall, req = outputRequest (rowOutputAsk ordinal token) ∧
          (bounded.step token).Legal limit (gapBound e) ∧
          (p.numeric.step token).rank < depth ∧
          (evaluator.encFrame (savedFrame z)).length + 1 + entryCost req ≤
            entryCost q + D * B := by
      obtain ⟨token, heq, hchild, hlt, hcost⟩ := hD (q := q) (waiting := waiting) (a := a)
        hlegal hlimit' hnode h
      rw [hord] at heq
      refine ⟨token, heq, hchild, ?_, ?_⟩
      · change p.numeric.rank = depth at he
        exact hlt.trans_eq he
      · change _ + 1 + entryCost req ≤ entryCost q + D *
          (limit + (encNat p.ordinal).length + 1) at hcost
        rwa [hord] at hcost
    have fuelEq : fuel = entryCost q + C * depth + leafFuel := by
      change p.numeric.rank = depth at he
      change entryCost q + C * p.numeric.rank + leafFuel = _
      rw [he]
    have hdepth : 0 < depth := by
      change p.numeric.rank = depth at he
      rw [← he, ScheduleContext.rank_of_node hnode]
      exact Nat.succ_pos _
    have hbase : entryCost q + C + leafFuel ≤ fuel := by
      rw [fuelEq]
      have h := Nat.le_mul_of_pos_right C hdepth
      omega
    apply evaluator.calls_raw (Inv := (· = s)) (oracle := oracle) (AnswerOk := AnswerOk)
      hkind rfl run (entryFit q (by omega)) ?_ (fun _ he => he ▸ hs) ?_ rfl (digitOk _)
    · intro z child hz
      obtain ⟨_, _, _, _, hcost⟩ := hcharge hz
      change (evaluator.encFrame (savedFrame z)).length ≤ W
      omega
    · intro z child live hz hstate
      subst live
      obtain ⟨token, rfl, hlegalChild, hlt, hcost⟩ := hcharge hz
      let callStack := savedFrame z :: waiting
      have newScope : baseWaiting P cap hcap callStack = scope := hscope
      cases token with
      | none =>
        let req : Request e K := .inr (.inr none)
        have hreq : entryCost req + 1 ≤ W := by
          change _ + 1 + entryCost req ≤ _ at hcost
          omega
        refine ⟨rfl, 0, ?_, ?_⟩
        · change (evaluator.encFrame (savedFrame z)).length + 1 + 0 ≤ fuel
          omega
        · exact evaluator.calls_leaf (q := req) rfl (entryFit req hreq) hs AnswerOk
            (digitOk zeroDig)
      | some r =>
        cases hr : r.node.val.leaf? with
        | some input =>
          let req : Request e K := outputRequest (.inr (rowOutputLeafRoute ordinal input r.place))
          have hplace : r.place ≤ limit := by
            have hh := hlegalChild.2.1
            rwa [ScheduleContext.step_place] at hh
          have hc := hleafCalls input r.place callStack hplace newScope
          have hrequest : outputRequest (e := e) (rowOutputAsk ordinal (some r)) = req := by
            simp only [rowOutputAsk, hr, Option.elim_some, req]
          rw [hrequest] at hcost ⊢
          refine ⟨rfl, entryCost req + leafFuel, ?_, ?_⟩
          · change (evaluator.encFrame (savedFrame z)).length + 1 + (entryCost req + leafFuel) ≤
                fuel
            omega
          · change Calls evaluator.body evaluator.encFrame encS a W callStack
                (((req, none), none), s) (entryCost req + leafFuel) (oracle req s) AnswerOk
            have ho : oracle req s = (.inr (.inr (.inr (digits input r.place))), s) := by
              change (answer (.inr (readLeaf (rowOutputLeafRoute ordinal input r.place))), s) = _
              rw [hreadLeaf]
            rw [ho]
            exact hc
        | none =>
          let req : Request e K := .inr (.inr (some r))
          have hrequest : outputRequest (e := e) (rowOutputAsk ordinal (some r)) = req := by
            simp only [rowOutputAsk, hr, Option.elim_some, Option.elim_none, req]
            rfl
          rw [hrequest] at hcost ⊢
          let p' := (evaluator.par ((req, callStack), a)).1
          have hi : p' = {p with numeric := p.numeric.step (some r)} :=
            system_output_context P cap hcap (some r) (savedFrame z) waiting a
          have hlt' : measure (.inr (some r)) callStack < depth := by
            change p'.numeric.rank < depth
            rwa [hi]
          let nextFuel := entryCost req + C * p'.numeric.rank + leafFuel
          have hnext : (evaluator.encFrame (savedFrame z)).length + 1 + nextFuel ≤ fuel := by
            have hh : p'.numeric.rank + 1 ≤ depth := hlt'
            have hm := Nat.mul_le_mul_left C hh
            rw [Nat.mul_add, Nat.mul_one] at hm
            dsimp only [nextFuel]
            omega
          have hnode' : p'.numeric.node = some r.node := by rw [hi, ScheduleContext.step_node]; rfl
          have hncap : ({p'.numeric with cap := limit } : e.ScheduleContext).Legal
              limit (gapBound e) := by
            rw [hi]
            exact (ScheduleContext.step_setCap p.numeric limit (some r)) ▸ hlegalChild
          have hnewOrdinal : p'.ordinal = ordinal := hi ▸ hord
          have hnewKind : evaluator.kind req = some (numericKind P cap hcap r.node) := rfl
          have hnW : nextFuel ≤ W := by omega
          have subcall := ih _ hlt' (.inr (some r)) callStack r.node rfl
            newScope hnewOrdinal hncap hnode' hr hnewKind hnW
          have hcontext :
              (⟨r.node.val, p'.numeric.place, p'.numeric.outer⟩ : NumCtx RowOutputInput) =
                r.context ctx := by
            rw [hi]
            simp only [ScheduleContext.step_place, ScheduleContext.step_outer hnode, ctx,
              OperandCall.context]
            rfl
          refine ⟨?_, nextFuel, hnext, ?_⟩
          · change (NumCtx.run digit (r.context ctx) s).2 = s
            rw [NumCtx.run_eq_dig digits (fun _ _ => rfl)]
          · change Calls evaluator.body evaluator.encFrame encS a W callStack
                (((req, none), none), s) nextFuel
                ((NumCtx.run digit (r.context ctx) s).map
                  (fun dig => .inr (.inr (.inr dig))) id) AnswerOk
            rw [NumCtx.run_eq_dig digits (fun _ _ => rfl), ← hcontext]
            exact subcall

/-- Calling the row-output entry realizes its prescribed signed digit. The
uniform frame coefficient covers every internal numeric level. Row operand
certificates are used at their routed places in the original row context. -/
theorem system_entry_calls {ι : Type} :
    ∃ C : ℕ, ∀ (a : α) (entry : NumericEntry e) (waiting : List (sys).Frame)
      (x : RetentionInputDigits ι) (pos : ℕ → Option ι) (count : ℕ) (endpoint : Option ι)
      (readLeaf : Route K → Dig) (s : σ) (W leafFuel : ℕ)
      {AnswerOk : OrdinalStack.Reply K → Prop},
      let digits := x.rowOutputOperand pos K count endpoint
      let root := entryNode entry
      let req : Request e K := .inr (.inl entry)
      let limit := entry.position.place + e.height * gapBound e
      let fuel := 2 * (encRequest e K req).length +
        C * (limit + (encNat entry.position.ordinal).length + 1) * (root.val.depth + 1) + leafFuel
      (∀ d : Dig, AnswerOk (.inr (.inr (.inr d)))) →
      entry.position.place + e.height * gapBound e ≤ cap a →
      root.val.clock entry.position.place 0 + root.val.depth * gapBound e ≤ limit →
      root.val.leaf? = none →
      (encS s).length ≤ W → fuel ≤ W →
      (∀ i j, readLeaf (rowOutputLeafRoute entry.position.ordinal i j) = digits i j) →
      (∀ input j (l : List (sys).Frame), j ≤ limit →
        baseWaiting P cap hcap l = baseWaiting P cap hcap waiting →
        let child :=
          outputRequest (e := e) (.inr (rowOutputLeafRoute entry.position.ordinal input j))
        Calls (sys).body (sys).encFrame encS a W l (((child, none), none), s)
          (2 * (encRequest e K child).length + leafFuel)
          (.inr (.inr (.inr (digits input j))), s) AnswerOk) →
      Calls (sys).body (sys).encFrame encS a W waiting (((req, none), none), s) fuel
        (.inr (.inr (.inr (NumCtx.dig digits ⟨root.val, entry.position.place, 0⟩))), s)
        AnswerOk := by
  obtain ⟨C, hC⟩ := system_numeric_calls P cap hcap
  refine ⟨C, ?_⟩
  intro a entry waiting x pos count endpoint readLeaf s W leafFuel AnswerOk digits root req limit
    fuel digitOk hplace hclock hleaf hs hW
    hreadLeaf hleafCalls
  let p := ((sys).par ((req, waiting), a)).1
  have hp : p = ⟨⟨cap a, some root, entry.position.place, 0⟩, entry.position.ordinal⟩ :=
    system_entry_context P cap hcap entry waiting a hplace
  have hrank : p.numeric.rank = root.val.depth + 1 := by
    rw [hp]
    exact ScheduleContext.rank_of_node (n := root) rfl
  have hordinal : p.ordinal = entry.position.ordinal := by rw [hp]
  have hlegal : ({p.numeric with cap := limit } : e.ScheduleContext).Legal
      limit (gapBound e) := by
    rw [hp]
    refine ⟨rfl, Nat.le_add_right .., Nat.zero_le _, fun n hn => ?_⟩
    obtain rfl : root = n := Option.some.inj hn
    exact hclock
  have hnode : p.numeric.node = some root := by rw [hp]
  have hroom : 2 * (encRequest e K req).length +
      C * (limit + (encNat entry.position.ordinal).length + 1) * p.numeric.rank + leafFuel ≤
        W := by
    rw [hrank]
    exact hW
  have run := hC a entry.position.ordinal (baseWaiting P cap hcap waiting) digits readLeaf
    s W limit leafFuel digitOk hreadLeaf hs hplace hleafCalls (.inl entry) waiting root
    rfl hordinal hlegal hnode hleaf
    (system_entry_kind P cap hcap entry) hroom
  change Calls (sys).body (sys).encFrame encS a W waiting (((req, none), none), s)
    (2 * (encRequest e K req).length +
      C * (limit + (encNat entry.position.ordinal).length + 1) * p.numeric.rank + leafFuel)
    (.inr (.inr (.inr (NumCtx.dig digits
      ⟨root.val, p.numeric.place, p.numeric.outer⟩))), s) AnswerOk at run
  rw [hrank, hp] at run
  exact run

private theorem rowOutputLeafRoute_injective (ordinal : ℕ) :
    Function.Injective (fun (request : RowOutputInput × ℕ) =>
      rowOutputLeafRoute (K := K) ordinal request.1 request.2) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  cases i <;> cases i' <;>
    simp only [rowOutputLeafRoute, clampedReadRoute, finalRankRoute, Option.elim_some,
      Sum.inr.injEq, Sum.inr_ne_inl, Sum.inl_ne_inr,
      Prod.mk.injEq, RowSignalRead.mk.injEq, true_and, zero_ne_one, one_ne_zero,
      false_and] at h ⊢
  all_goals exact h

open Classical in
/-- Original row-evaluator certificates for the selected coordinates and rank
suffice to execute a row-output entry. Each certificate uses the projected
row context and its budget is lifted into the numeric stack once per call. -/
theorem system_entry_calls_of_base {ι : Type} (node : Option e.ScheduledNode := none) :
    ∃ C : ℕ, ∀ (a : α) (entry : Entry) (waiting : List (sys).Frame)
      (x : RetentionInputDigits ι) (pos : ℕ → Option ι) (count : ℕ) (endpoint : Option ι)
      (s : σ) (W baseBound baseFuel : ℕ) {AnswerOk : OrdinalStack.Reply K → Prop},
      let digits := x.rowOutputOperand pos K count endpoint
      let root := entryNode ⟨node, entry⟩
      let req : Request e K := .inr (.inl ⟨node, entry⟩)
      let limit := entry.place + e.height * gapBound e
      let fuel := 2 * (encRequest e K req).length +
        C * (limit + (encNat entry.ordinal).length + 1) * (root.val.depth + 1) +
        baseFactor * baseFuel
      (∀ d : Dig, AnswerOk (.inr (.inr (.inr d)))) →
      limit ≤ cap a → root.val.clock entry.place 0 + root.val.depth * gapBound e ≤ limit →
      root.val.leaf? = none →
      (encS s).length ≤ W → fuel ≤ W → baseFactor * (baseBound + 1) ≤ W →
      (∀ r l, P.par ((r, l.map fun f => (f.1, none)), a) = P.par ((r, l), a)) →
      (∀ r l live, P.leaf (((r, l.map fun f => (f.1, none)), live), a) =
        P.leaf (((r, l), live), a)) →
      (∀ input j, j ≤ limit →
        let child : OrdinalStack.Request K := .inr (.inr (rowOutputLeafRoute entry.ordinal input j))
        Calls P.body P.encFrame encS a baseBound (baseWaiting P cap hcap waiting)
          (((child, none), none), s) baseFuel (.inr (.inr (.inr (digits input j))), s) AnswerOk) →
      Calls (sys).body (sys).encFrame encS a W waiting (((req, none), none), s) fuel
        (.inr (.inr (.inr (NumCtx.dig digits ⟨root.val, entry.place, 0⟩))), s)
        AnswerOk := by
  obtain ⟨C, hC⟩ := system_entry_calls (e := e) P cap hcap (ι := ι)
  refine ⟨C, ?_⟩
  intro a entry waiting x pos count endpoint s W baseBound baseFuel AnswerOk digits root req
    limit fuel digitOk hlimit hclock hleaf hs hfuel hsize hpar hleafBase hread
  let _ : Nonempty (RowOutputInput × ℕ) := ⟨(.first, 0)⟩
  let route := fun (request : RowOutputInput × ℕ) =>
    rowOutputLeafRoute (K := K) entry.ordinal request.1 request.2
  let readLeaf := fun q =>
    let (input, j) := Function.invFun route q
    digits input j
  have hreadLeaf (i : RowOutputInput) (j : ℕ) :
      readLeaf (rowOutputLeafRoute entry.ordinal i j) = digits i j := by
    exact congrArg (fun request : RowOutputInput × ℕ => digits request.1 request.2)
      (Function.leftInverse_invFun (rowOutputLeafRoute_injective (K := K) entry.ordinal) (i, j))
  refine hC a ⟨node, entry⟩ waiting x pos count endpoint readLeaf s W (baseFactor * baseFuel)
    digitOk hlimit hclock hleaf hs hfuel hreadLeaf ?_
  intro input j stack hj hscope child
  let route : OrdinalStack.Request K := .inr (.inr (rowOutputLeafRoute entry.ordinal input j))
  have hreplay : baseWaiting P cap hcap stack =
      (baseWaiting P cap hcap waiting).map fun f => (f.1, none) :=
    hscope.trans (baseWaiting_erase P cap hcap waiting).symm
  have hc := system_base_calls (e := e) P cap hcap a hpar hleafBase route stack hreplay
    hsize (hread input j hj)
  exact hc.weaken_budget (Nat.le_add_left ..)

end System

section OrdinalSystem

open Cslib.Catalytic (VertexMemory)

variable {α Par : Type} {encA : α ↪ List Bool} {encPar : Par ↪ List Bool} {m walk N : ℕ}
  (init : α → Bool ⊕ TerminalFrame × Context m)
  (hinit : ComputableInSpace init encA (SourceTour.encChildOrdinalCheck m)
    fun a => (encA a).length.log2)
  (P : ProcSystem encA encPar (encRoute K) (ForwardTerminal.encReply K) encState)
  (rowContext : Par → Context m)
  (hcontext : ComputableInSpace rowContext encPar encContext fun p => (encPar p).length)
  (cap : α → ℕ)
  (hcap : ComputableInSpace cap encA encUnary fun a => (encA a).length.log2)

local notation "ordSys" =>
  OrdinalStack.sharedSystem (m := m) (walk := walk) (K := K) (N := N)
    init hinit P rowContext hcontext
local notation "rowSys" => system (e := e) (ordSys) cap hcap

/-- The row output and ordinal layers together replay ordinary scope frames
on the arithmetic evaluator, through the same idle entry used by scoring. -/
theorem ordinal_scopeReplay (p : EstimatorParams) (rounds : ℕ)
    (replay : Context.ScopeReplay p rounds N
      (fun waiting a => rowContext (P.par ((.inl (.inl (.row .enter)), waiting), a)))
      (fun r => (.inl (.inl r), none))) :
    Context.ScopeReplay p rounds N
      (fun waiting a =>
        let (_, _, params) := (rowSys).par ((.inl (.inr (.inl none)), waiting), a)
        rowContext params)
      (fun r => (.inl (.inr (.inr (.inl (.inl r)))), none)) :=
  system_scopeReplay (ordSys) cap hcap p rounds N (rowContext ∘ Prod.snd)
    (OrdinalStack.sharedSystem_scopeReplay m walk K N init hinit P rowContext hcontext
      p rounds replay)

/-- Execute a score digit using the native row controller's meaning for its
clamped coordinates and padded rank. Both frame multipliers are uniform across
inputs and the row's meaning receives the projected arithmetic waiting stack. -/
private theorem system_entry_calls_of_meaning {ι : Type} (node : Option e.ScheduledNode) :
    ∃ C D : ℕ, ∀ (a : α) (X : P.Meaning a),
      (∀ p, X.Occurs p → ∀ k, X.kind p = some k → ∀ s, X.Inv s → ∃ t,
        (P.proc k).RunsTo p (fun q => X.value (X.step p q))
          ((P.proc k).start p, none) s t) →
      ∀ {AnswerOk : OrdinalStack.Reply K → Prop},
      (∀ i, X.Occurs i → ∀ s, X.Inv s → AnswerOk (.inr (.inr (X.value i s).1))) →
      (∀ d : Dig, AnswerOk (.inr (.inr (.inr d)))) →
      ∀ (entry : Entry) (waiting : List (rowSys).Frame) (x : RetentionInputDigits ι)
        (pos : ℕ → Option ι) (count : ℕ) (endpoint : Option ι) (s : ℕ × VertexMemory)
        (W leafFuel : ℕ),
      let digits := x.rowOutputOperand pos K count endpoint
      let root := entryNode ⟨node, entry⟩
      let req : Request e K := .inr (.inl ⟨node, entry⟩)
      let limit := entry.place + e.height * gapBound e
      let rowFrames := OrdinalStack.sharedWaiting (m := m) (walk := walk) (K := K) (N := N)
        init hinit P rowContext hcontext (baseWaiting (ordSys) cap hcap waiting)
      let arithmeticFactor := 2 * Nat.card (rowSys).κ + 3
      let fuel := 2 * (encRequest e K req).length +
        C * (limit + (encNat entry.ordinal).length + 1) * (root.val.depth + 1) +
        arithmeticFactor * (D * leafFuel)
      limit ≤ cap a → root.val.clock entry.place 0 + root.val.depth * gapBound e ≤ limit →
      root.val.leaf? = none →
      X.Inv s → (encState s).length ≤ W → fuel ≤ W →
      arithmeticFactor * (D * (X.W + 1) + 1) ≤ W →
      (∀ input j, j ≤ limit →
        let p := P.par ((rowOutputLeafRoute entry.ordinal input j, rowFrames), a)
        X.Legal p ∧ X.need p ≤ leafFuel ∧
          (X.Occurs p → X.value p s = (.inr (digits input j), s))) →
      Calls (rowSys).body (rowSys).encFrame encState a W waiting (((req, none), none), s) fuel
        (.inr (.inr (.inr (NumCtx.dig digits ⟨root.val, entry.place, 0⟩))), s)
        AnswerOk := by
  obtain ⟨C, hC⟩ := system_entry_calls_of_base (e := e) (ordSys) cap hcap (ι := ι) node
  obtain ⟨D, _, hD⟩ :=
    OrdinalStack.sharedSystem_calls_of_base (m := m) (walk := walk) (K := K) (N := N)
      init hinit P rowContext hcontext
  refine ⟨C, D, ?_⟩
  intro a X hX AnswerOk admit digitOk entry waiting x pos count endpoint s W leafFuel digits root
    req limit rowFrames arithmeticFactor fuel hlimit hclock hleaf hstate hs hfuel hsize hread
  refine hC a entry waiting x pos count endpoint s W (D * (X.W + 1)) (D * leafFuel)
    digitOk hlimit hclock hleaf hs hfuel hsize ?_ ?_ ?_
  · intro r stack
    exact OrdinalStack.sharedSystem_par_erase (m := m) (walk := walk) (K := K) (N := N)
      init hinit P rowContext hcontext r stack a
  · intro r stack live
    exact OrdinalStack.sharedSystem_leaf_erase (m := m) (walk := walk) (K := K) (N := N)
      init hinit P rowContext hcontext r stack live a
  · intro input j hj child
    obtain ⟨hlegal, hbudget, hvalue⟩ := hread input j hj
    have hc := hD a X hX admit
      (rowOutputLeafRoute entry.ordinal input j)
      (baseWaiting (ordSys) cap hcap waiting) s hlegal hstate
    rw [hvalue ⟨hlegal, _, _, rfl⟩] at hc
    exact hc.weaken_budget (Nat.mul_le_mul_left D hbudget)

/-- Transfer a native ordinal-stack call to the row-output stack, which erases the
numeric waiting frames before replay. -/
private theorem system_shared_calls (a : α) (q : OrdinalStack.Request K)
    (waiting : List (rowSys).Frame) {s : ℕ × VertexMemory}
    {result : OrdinalStack.Reply K × ℕ × VertexMemory} {inner W budget : ℕ}
    {AnswerOk : OrdinalStack.Reply K → Prop}
    (hW : (2 * Nat.card (rowSys).κ + 3) * (inner + 1) ≤ W)
    (run : Calls (ordSys).body (ordSys).encFrame encState a inner
      (baseWaiting (ordSys) cap hcap waiting) (((q, none), none), s) budget result AnswerOk) :
    Calls (rowSys).body (rowSys).encFrame encState a W waiting (((.inl q, none), none), s)
      ((2 * Nat.card (rowSys).κ + 3) * budget) result AnswerOk := by
  refine system_base_calls (e := e) (ordSys) cap hcap a ?_ ?_ q waiting
    (baseWaiting_erase (e := e) (ordSys) cap hcap waiting).symm hW run
  · intro r stack
    exact OrdinalStack.sharedSystem_par_erase (m := m) (walk := walk) (K := K) (N := N)
      init hinit P rowContext hcontext r stack a
  · intro r stack live
    exact OrdinalStack.sharedSystem_leaf_erase (m := m) (walk := walk) (K := K) (N := N)
      init hinit P rowContext hcontext r stack live a

/-- Lift an ordinary arithmetic call through the ordinal and numeric frame encodings. -/
private theorem system_baseArithmetic_calls :
    ∃ D : ℕ, ∀ (a : α) (X : P.Meaning a),
      (∀ i, X.Occurs i → ∀ k, X.kind i = some k → ∀ s, X.Inv s → ∃ t,
        (P.proc k).RunsTo i (fun q => X.value (X.step i q))
          ((P.proc k).start i, none) s t) →
      ∀ {AnswerOk : OrdinalStack.Reply K → Prop},
      (∀ i, X.Occurs i → ∀ s, X.Inv s → AnswerOk (.inr (.inr (X.value i s).1))) →
      ∀ (route : Route K) (waiting : List (rowSys).Frame) (s : ℕ × VertexMemory) (W : ℕ),
        let history := OrdinalStack.sharedWaiting (m := m) (walk := walk) (K := K) (N := N)
          init hinit P rowContext hcontext (baseWaiting (ordSys) cap hcap waiting)
        let i := P.par ((route, history), a)
        let factor := 2 * Nat.card (rowSys).κ + 3
        X.Legal i → X.Inv s → factor * (D * (X.W + 1) + 1) ≤ W →
        Calls (rowSys).body (rowSys).encFrame encState a W waiting
          (((.inl (.inr (.inr route)), none), none), s) (factor * (D * X.need i))
          ((X.value i s).map (fun b => .inr (.inr b)) id) AnswerOk := by
  obtain ⟨D, _, lift⟩ := OrdinalStack.sharedSystem_calls_of_base (m := m) (walk := walk)
    (K := K) (N := N) init hinit P rowContext hcontext
  refine ⟨D, ?_⟩
  intro a X runs AnswerOk admit route waiting s W history i factor hlegal hinv hspace
  have run := lift a X runs admit route (baseWaiting (ordSys) cap hcap waiting) s hlegal hinv
  exact system_shared_calls init hinit P rowContext hcontext cap hcap a (.inr (.inr route))
    waiting hspace run

/-- Read an ordinal at the score reader's replayed group. An empty request is a
leaf. A present request runs the native retention scan in the arithmetic meaning. -/
theorem system_scoreRetention_calls :
    ∃ G D : ℕ, 0 < D ∧ ∀ (a : α) (X : P.Meaning a),
      (∀ i, X.Occurs i → ∀ k, X.kind i = some k → ∀ s, X.Inv s → ∃ t,
        (P.proc k).RunsTo i (fun q => X.value (X.step i q))
          ((P.proc k).start i, none) s t) →
      ∀ {AnswerOk : OrdinalStack.Reply K → Prop},
      (∀ i, X.Occurs i → ∀ s, X.Inv s → AnswerOk (.inr (.inr (X.value i s).1))) →
      ∀ (q : KeptVisitInput) (address : Option TerminalFrame.OrdinalRequest)
        (keep : ℕ → ℕ → Bool) (waiting : List (rowSys).Frame) (state : ℕ × VertexMemory)
        (W budget : ℕ),
      let request : OrdinalStack.Request K := .inr (.inl address)
      let lower := baseWaiting (ordSys) cap hcap waiting
      let history := OrdinalStack.sharedWaiting m walk K N init hinit P rowContext hcontext lower
      let inner := address.elim (((ordSys).encFrame (request, none)).length +
        (encState state).length) (fun _ => D * (X.W + 1))
      let fuel := address.elim 0 fun addr =>
        2 * (OrdinalStack.encRequest K request).length + G * (addr.replay q).slack + D * budget
      let result : OrdinalStack.Reply K := .inr (.inl
        (TerminalFrame.ordinalRetentionReply m walk K N q
          (fun req i s => (i.elim false (keep (q.producingGroup - req.lag)), s)) address state).1)
      (∀ addr, address = some addr →
        let group := addr.replay q
        let projected := (.inl (.inl (.ordinalGroup addr)), none) :: history
        (let ((_, ambient), _) := (ordSys).par ((request, lower), a); ambient = some group) ∧
          fuel + 1 ≤ D * (X.W + 1) ∧ X.Inv state ∧
          ∀ i : Option ℕ, (i.elim True fun i =>
            i < descriptorCandidateCount m walk K N (groups group.budget) group.producingGroup) →
            let p := P.par ((keepProbe i, projected), a)
            X.Legal p ∧ X.need p ≤ budget ∧
              X.value p state = (.inl (.inr (.inr (i.elim false (keep group.producingGroup)))),
                state)) →
      (2 * Nat.card (rowSys).κ + 3) * (inner + 1) ≤ W → AnswerOk result →
      Calls (rowSys).body (rowSys).encFrame encState a W waiting
        (((.inl request, none), none), state) ((2 * Nat.card (rowSys).κ + 3) * fuel)
        (result, state) AnswerOk := by
  obtain ⟨G, D, positive, scan⟩ :=
    OrdinalStack.sharedSystem_group_calls m walk K N init hinit P rowContext hcontext
  refine ⟨G, D, positive, ?_⟩
  intro a X runs AnswerOk admit q address keep waiting state W budget request lower history
    inner fuel result present room accepted
  apply system_shared_calls init hinit P rowContext hcontext cap hcap a request waiting room
  cases address with
  | none =>
    apply OrdinalStack.sharedSystem_idle_calls m walk K N init hinit P rowContext hcontext
      a lower state inner (AnswerOk := AnswerOk) (Nat.le_add_right ..) (Nat.le_add_left ..) accepted
  | some addr =>
    obtain ⟨scope, bound, inv, values⟩ := present addr rfl
    let group := addr.replay q
    have result_eq : result = .inr (.inl (if group.validCandidate m walk K N then
        Proc.trueOrdinal (keep group.producingGroup) group.ordinal else none)) := by
      dsimp only [result]
      rw [TerminalFrame.run_ordinalRetentionReply_some m walk K N q addr state keep _ rfl
        (fun _ _ => rfl)]
    rw [result_eq] at accepted ⊢
    exact scan a X runs admit addr (addr.replay q) lower (keep (addr.replay q).producingGroup)
      state budget scope bound inv accepted values

end OrdinalSystem

section ClampedRowEntry

open Cslib.Catalytic Cslib.LogSpaceEstimation Cslib.SignedDigitStream

variable {α : Type} {encA : α ↪ List Bool} (F : PairedTimeLayerFamily encA)
  (m l K N b ηBits rounds : ℕ) (p : EstimatorParams) (widths : α → VertexWidths)
  (hw : ComputableInSpace widths encA encVertexWidths fun a => Nat.log2 (encA a).length)
  (hwidth : (fun a => (widths a).size) ≼ fun a => Nat.log2 (encA a).length)
  (init : α → Context m)
  (hinit : ComputableInSpace init encA encContext fun a => Nat.log2 (encA a).length)
  (depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
  (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
  (hkind : ∀ a, ∀ r ∈ (init a).row, r.task.kind.depth rounds ≤ depth)
  (read : (Invocation m K × ℕ × VertexMemory) × α →
    ForwardTerminal.Reply K × ℕ × VertexMemory)
  (hread : ComputableInSpace read (encPair (encReadRegisters m K) encA)
    (encPair (ForwardTerminal.encReply K) encState)
    fun x => (encReadRegisters m K x.1).length + Nat.log2 (encA x.2).length)
  (readOperand : (Parameters m K × ℕ × VertexMemory) × α →
    ForwardTerminal.Reply K × ℕ × VertexMemory)
  (hoperand : ComputableInSpace readOperand (encPair (encOperandRegisters m K) encA)
    (encPair (ForwardTerminal.encReply K) encState)
    fun x => (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length)
  (rate : ℕ)
  (start : α → Bool ⊕ TerminalFrame × Context m)
  (hstart : ComputableInSpace start encA (SourceTour.encChildOrdinalCheck m)
    fun a => (encA a).length.log2)
  (cap : α → ℕ)
  (hcap : ComputableInSpace cap encA encUnary fun a => (encA a).length.log2)

local notation "P" =>
  ForwardTerminal.system m l K N b ηBits rounds p encA F widths hw hwidth init hinit depth
    hN hdepth henv hgroup hkind read hread
local notation "base" => ContributionStack.system (P) l N rate readOperand hoperand

private theorem clampedEntryFuel_le (e : NumExpr RowOutputInput) (K C D factor charge : ℕ)
    (node : Option e.ScheduledNode) :
    let depth := (entryNode ⟨node, ⟨0, 0⟩⟩ : e.ScheduledNode).val.depth + 1
    ∃ B, ∀ (entry : Entry) (rank : ℕ),
      entry.ordinal < NormalizedMoments.compatibleCapacity K 1 0 →
      let limit := entry.place + e.height * e.gapBound
      let req : Request e K := .inr (.inl ⟨node, entry⟩)
      let leafFuel := rowOutputLeafBudget entry.ordinal limit rank charge
      2 * (encRequest e K req).length +
          C * (limit + (encNat entry.ordinal).length + 1) * depth +
          factor * (D * leafFuel) ≤ (factor * D * charge) * rank + B * (entry.place + 1) := by
  let width := (encNat (NormalizedMoments.compatibleCapacity K 1 0)).length
  let gap := e.height * e.gapBound
  let tags := 4 * Nat.card RawRowReadKind + 2 * Nat.card RowReadKind + 16
  let overhead := 2 * (2 * width + gap + tags + 1) + 66 * (gap + 1)
  intro depth
  let nodeWidth := (encOption (encFinite e.ScheduledNode) node).length
  let requestOverhead := 2 * width + 2 * nodeWidth + 4
  refine ⟨2 * requestOverhead + C * (gap + width + 1) * depth + factor * D * overhead, ?_⟩
  intro entry rank hord limit req leafFuel
  have hw : (encNat entry.ordinal).length ≤ width := Turing.MultiTapeTM.length_encNat_mono hord.le
  have hplace (t : ℕ) : (encNat t).length ≤ t :=
    length_encNat_eq_size _ ▸ Nat.size_le.mpr Nat.lt_two_pow_self
  have hreq : (encRequest e K req).length ≤ entry.place + requestOverhead := by
    simp only [req, encRequest, encSum_inr, encSum_inl, List.length_cons, encNumericEntry_apply,
      encEntry_apply, length_encPair]
    dsimp only [requestOverhead, nodeWidth]
    have hp := hplace entry.place
    omega
  have hnum : limit + (encNat entry.ordinal).length + 1 ≤ entry.place + (gap + width + 1) := by
    change entry.place + gap + (encNat entry.ordinal).length + 1 ≤ _
    omega
  have hleaf : leafFuel ≤ 68 * entry.place + (overhead - 68) + charge * rank := by
    have hl := hplace limit
    change (encNat limit).length ≤ entry.place + gap at hl
    dsimp only [leafFuel, rowOutputLeafBudget, overhead, tags]
    have hlimit : limit = entry.place + gap := rfl
    omega
  have hreqMul : entry.place + requestOverhead ≤ requestOverhead * (entry.place + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hpos : 0 < requestOverhead := by dsimp only [requestOverhead]; omega
    have h := Nat.le_mul_of_pos_left entry.place hpos
    omega
  have hnumMul : entry.place + (gap + width + 1) ≤ (gap + width + 1) * (entry.place + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have h := Nat.le_mul_of_pos_left entry.place (show 0 < gap + width + 1 by omega)
    omega
  have hleafMul : 68 * entry.place + (overhead - 68) ≤ overhead * (entry.place + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have ho : 68 ≤ overhead := by dsimp only [overhead]; omega
    have hprod := Nat.mul_le_mul_right entry.place ho
    omega
  have h₁ := Nat.mul_le_mul_left 2 (hreq.trans hreqMul)
  have h₂ := Nat.mul_le_mul_right depth (Nat.mul_le_mul_left C (hnum.trans hnumMul))
  have h₃ := Nat.mul_le_mul_left factor (Nat.mul_le_mul_left D
    (hleaf.trans (Nat.add_le_add_right hleafMul (charge * rank))))
  refine (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃).trans_eq ?_
  ring

/-- Run the selected numeric entry on the native clamped-row stack. The three operand
values come from the row operands on the projected stack. The workspace bounds
cover both expression frames and lower row calls. All numeric operands are admitted from one
bound at the reconstructed row's padded-rank request and digit limit. The outer stack can charge
the entry's frame budget by rank and digit place separately. -/
theorem system_entry_calls_of_rowOperands {ι : Type} (e : NumExpr RowOutputInput)
    (rowContext : Parameters m K → Context m)
    (hcontext : ComputableInSpace rowContext (ContributionStack.encParameters m K) encContext
      fun x => (ContributionStack.encParameters m K x).length)
    (node : Option e.ScheduledNode := none) :
    let ord := OrdinalStack.sharedSystem (m := m) (walk := l) (K := K) (N := N)
      start hstart (base) rowContext hcontext
    let out := RowOutputStack.system (e := e) ord cap hcap
    let count := NormalizedMoments.compatibleCapacity K 1 0
    let meaning := ContributionStack.systemMeaning F m l K N b ηBits rounds p widths hw
      hwidth init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
    ∃ D placeCharge : ℕ, ∀ (a : α) (Inv : ℕ × VertexMemory → Prop) (capacity live : ℕ)
      (hlive : ∀ s, Inv s → (encState s).length ≤ live)
      (hforward : ∀ (i : Invocation m K) s, i.base.ValidGroup → (P).kind i.request = none →
        Inv s → Inv ((P).leaf (((i.request, i.waiting.map fun q => (q, none)), s), a)).2)
      (hoperandInv : ∀ (i : Parameters m K) s, i.forward.base.ValidGroup → Inv s →
        Inv (readOperand ((i, s), a)).2)
      (entry : Entry) (waiting : List out.Frame) (row : Row m) (digits : ClampedRowDigits ι)
      (state : ℕ × VertexMemory) (W : ℕ),
      let X := (meaning.2 a Inv capacity live hlive hforward hoperandInv).val
      let limit := entry.place + e.height * e.gapBound
      let rowFrames := OrdinalStack.sharedWaiting (m := m) (walk := l) (K := K) (N := N)
        start hstart (base) rowContext hcontext (baseWaiting ord cap hcap waiting)
      let root := (base).par ((finalRankRoute false 0, rowFrames), a)
      let leafFuel := rowOutputLeafBudget entry.ordinal limit root.rank meaning.1
      let numeric := entryNode ⟨node, entry⟩
      let req : Request e K := .inr (.inl ⟨node, entry⟩)
      let factor := 2 * Nat.card out.κ + 3
      let fuel := (factor * D * meaning.1) * root.rank + placeCharge * (entry.place + 1)
      ∀ {AnswerOk : OrdinalStack.Reply K → Prop},
      (∀ i, X.Occurs i → ∀ s, X.Inv s → AnswerOk (.inr (.inr (X.value i s).1))) →
      (∀ d : Dig, AnswerOk (.inr (.inr (.inr d)))) →
      entry.ordinal < count →
      limit ≤ cap a →
      numeric.val.clock entry.place 0 + numeric.val.depth * e.gapBound ≤ limit →
      numeric.val.leaf? = none →
      Inv state → (encState state).length ≤ W → fuel ≤ W →
      factor * (D * (max (capacity + 1) live + 1) + 1) ≤ W →
      row.query.producingGroup < groups row.query.budget → leafFuel ≤ capacity →
      root.forward.context.row = some row →
      let stream : RetentionInputDigits ι := ⟨digits.coordinate, digits.defaultDigit⟩
      (∀ input j, j ≤ limit →
        let i := (base).par ((rowOutputLeafRoute entry.ordinal input j, rowFrames), a)
        X.Occurs i →
        let digit := stream.rowOutputOperand digits.position K count
          (digits.position entry.ordinal) input j
        X.value i state = (.inr digit, state)) →
      Calls out.body out.encFrame encState a W waiting (((req, none), none), state) fuel
        (.inr (.inr (.inr (numericEntryDigit stream digits.position K count ⟨node, entry⟩))),
          state) AnswerOk := by
  intro ord out count meaning
  obtain ⟨C, D, call⟩ := system_entry_calls_of_meaning (e := e) (ι := ι) (m := m) (walk := l)
    (K := K) (N := N) start hstart (base) rowContext hcontext cap hcap node
  obtain ⟨placeCharge, hcharge⟩ :=
    clampedEntryFuel_le e K C D (2 * Nat.card out.κ + 3) meaning.1 node
  refine ⟨D, placeCharge, ?_⟩
  intro a Inv capacity live hlive hforward hoperandInv entry waiting row digits state W X
    limit rowFrames root leafFuel numeric req factor fuel AnswerOk admit digitOk hord hlim hclock
    hroot hInv hstate hW hsize hgroupRow hcapacity hrow stream operandValue
  obtain ⟨_, needEq, invEq, workspaceEq, legal⟩ :=
    (meaning.2 a Inv capacity live hlive hforward hoperandInv).property
  have validState : X.Inv state := by rw [invEq]; exact hInv
  have workspace : factor * (D * (X.W + 1) + 1) ≤ W := by rw [workspaceEq]; exact hsize
  have run := ContributionStack.system_controller_runsTo F m l K N b ηBits rounds p widths
    hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread rate a X
  have fuelBound := hcharge entry root.rank hord
  refine (call a X run admit digitOk entry waiting stream digits.position count
    (digits.position entry.ordinal) state W leafFuel hlim hclock hroot validState hstate
    (fuelBound.trans hW) workspace ?_).weaken_budget fuelBound
  intro input j hj i
  obtain ⟨valid, agrees, cost⟩ := ContributionStack.system_rowOutputLeaf_entry F m l K N b
    ηBits rounds p widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
    (hoperand := hoperand) rate a entry.ordinal limit meaning.1 row input j hj rowFrames
    hrow hgroupRow
  refine ⟨(legal i).2 ⟨valid, cost.trans hcapacity, agrees⟩, ?_, ?_⟩
  · rw [needEq]
    exact cost
  exact operandValue input j hj

/-- The clamped coordinates and the padded rank used by the exposure test execute
on the row-output stack, restoring both shared registers. -/
theorem system_exposure_calls_of_rowOperands {ι : Type} (e : NumExpr RowOutputInput)
    (rowContext : Parameters m K → Context m)
    (hcontext : ComputableInSpace rowContext (ContributionStack.encParameters m K) encContext
      fun x => (ContributionStack.encParameters m K x).length) :
    let ord := OrdinalStack.sharedSystem (m := m) (walk := l) (K := K) (N := N)
      start hstart (base) rowContext hcontext
    let out := RowOutputStack.system (e := e) ord cap hcap
    let count := NormalizedMoments.compatibleCapacity K 1 0
    let meaning := ContributionStack.systemMeaning F m l K N b ηBits rounds p widths hw
      hwidth init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
    ∃ D : ℕ, ∀ (a : α) (Inv : ℕ × VertexMemory → Prop) (capacity live : ℕ)
      (hlive : ∀ s, Inv s → (encState s).length ≤ live)
      (hforward : ∀ (i : Invocation m K) s, i.base.ValidGroup → (P).kind i.request = none →
        Inv s → Inv ((P).leaf (((i.request, i.waiting.map fun q => (q, none)), s), a)).2)
      (hoperandInv : ∀ (i : Parameters m K) s, i.forward.base.ValidGroup → Inv s →
        Inv (readOperand ((i, s), a)).2)
      (waiting : List out.Frame) (row : Row m) (digits : ClampedRowDigits ι)
      (state : ℕ × VertexMemory) (limit W : ℕ),
      let X := (meaning.2 a Inv capacity live hlive hforward hoperandInv).val
      let rowFrames := OrdinalStack.sharedWaiting (m := m) (walk := l) (K := K) (N := N)
        start hstart (base) rowContext hcontext (baseWaiting ord cap hcap waiting)
      let root := (base).par ((finalRankRoute false 0, rowFrames), a)
      let factor := 2 * Nat.card out.κ + 3
      ∀ {AnswerOk : OrdinalStack.Reply K → Prop},
      (∀ i, X.Occurs i → ∀ s, X.Inv s → AnswerOk (.inr (.inr (X.value i s).1))) →
      Inv state → factor * (D * (max (capacity + 1) live + 1) + 1) ≤ W →
      row.query.producingGroup < groups row.query.budget →
      root.forward.context.row = some row →
      let stream : RetentionInputDigits ι := ⟨digits.coordinate, digits.defaultDigit⟩
      (∀ ordinal input j, ordinal < count → j ≤ limit →
        let i := (base).par ((rowOutputLeafRoute ordinal input j, rowFrames), a)
        X.Occurs i →
        let digit := stream.rowOutputOperand digits.position K count (digits.position ordinal)
          input j
        X.value i state = (.inr digit, state)) →
      ∀ (ordinal : ℕ) (input : RowOutputInput) (j : ℕ), ordinal < count → j ≤ limit →
        let leafFuel := rowOutputLeafBudget ordinal limit root.rank meaning.1
        leafFuel ≤ capacity →
        let route : Route K := rowOutputLeafRoute ordinal input j
        let reply :=
          stream.rowOutputOperand digits.position K count (digits.position ordinal) input j
        Calls out.body out.encFrame encState a W waiting
          (((.inl (.inr (.inr route)), none), none), state) (factor * (D * leafFuel))
          (.inr (.inr (.inr reply)), state) AnswerOk := by
  intro ord out count meaning
  obtain ⟨D, lift⟩ := system_baseArithmetic_calls (e := e) (m := m) (walk := l)
    (K := K) (N := N) start hstart (base) rowContext hcontext cap hcap
  refine ⟨D, ?_⟩
  intro a Inv capacity live hlive hforward hoperandInv waiting row digits state limit W X
    rowFrames root factor AnswerOk admit hInv hsize hgroupRow hrow stream operandValue
    ordinal input j hord hj leafFuel hcapacity route reply
  obtain ⟨_, needEq, invEq, workspaceEq, legal⟩ :=
    (meaning.2 a Inv capacity live hlive hforward hoperandInv).property
  have validState : X.Inv state := by rw [invEq]; exact hInv
  have workspace : factor * (D * (X.W + 1) + 1) ≤ W := by rw [workspaceEq]; exact hsize
  have run := ContributionStack.system_controller_runsTo F m l K N b ηBits rounds p widths
    hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread rate a X
  let i := (base).par ((route, rowFrames), a)
  obtain ⟨valid, agrees, cost⟩ := ContributionStack.system_rowOutputLeaf_entry F m l K N b
    ηBits rounds p widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
    (hoperand := hoperand) rate a ordinal limit meaning.1 row input j hj rowFrames hrow hgroupRow
  have admitted : X.Legal i := (legal i).2 ⟨valid, cost.trans hcapacity, agrees⟩
  have result : X.value i state = (.inr reply, state) :=
    operandValue ordinal input j hord hj ⟨admitted, route, rowFrames, rfl⟩
  have hc := lift a X run admit route waiting state W admitted validState workspace
  change Calls out.body out.encFrame encState a W waiting
    (((.inl (.inr (.inr route)), none), none), state) (factor * (D * X.need i))
    ((X.value i state).map (fun b => .inr (.inr b)) id) AnswerOk at hc
  rw [result] at hc
  have fit : X.need i ≤ leafFuel := by rw [needEq]; exact cost
  exact hc.weaken_budget (Nat.mul_le_mul_left factor (Nat.mul_le_mul_left D fit))

/-- The score reader's arithmetic no-op returns signed zero and uses no saved frame. -/
theorem system_scoreIdle_calls (e : NumExpr RowOutputInput)
    (rowContext : Parameters m K → Context m)
    (hcontext : ComputableInSpace rowContext (ContributionStack.encParameters m K) encContext
      fun x => (ContributionStack.encParameters m K x).length) (a : α) :
    let ord := OrdinalStack.sharedSystem (m := m) (walk := l) (K := K) (N := N)
      start hstart (base) rowContext hcontext
    let out := RowOutputStack.system (e := e) ord cap hcap
    let q : Request e K := .inl (.inr (.inr (.inl (.inr none))))
    ∀ (waiting : List out.Frame) (s : ℕ × VertexMemory) (W : ℕ)
      {AnswerOk : OrdinalStack.Reply K → Prop},
      (out.encFrame (q, none)).length ≤ W → (encState s).length ≤ W →
      AnswerOk (.inr (.inr (.inr zeroDig))) →
      Calls out.body out.encFrame encState a W waiting (((q, none), none), s)
        0 (.inr (.inr (.inr zeroDig)), s) AnswerOk := by
  intro ord out q waiting s W AnswerOk hentry hstate admitted
  let route : Route K := .inl (.inr none)
  let lower := baseWaiting ord cap hcap waiting
  let history := OrdinalStack.sharedWaiting m l K N start hstart (base) rowContext hcontext lower
  obtain ⟨noKind, noRead⟩ := ContributionStack.system_arithmeticIdle (P)
    (read := readOperand) (hread := hoperand) l N rate a history s
  have hk : out.kind q = none := by
    change (ord.kind (.inr (.inr route))).map Sum.inl = none
    rw [OrdinalStack.sharedSystem_kind_retention m l K N start hstart (base) rowContext hcontext]
    rw [show (base).kind route = none from noKind]
    rfl
  have hr : out.leaf (((q, waiting), s), a) = (.inr (.inr (.inr zeroDig)), s) := by
    change ord.leaf ((((.inr (.inr route), lower), s), a)) = _
    rw [OrdinalStack.sharedSystem_base_leaf m l K N start hstart (base) rowContext hcontext]
    rw [show (base).leaf (((route, history), s), a) = (.inr zeroDig, s) from noRead]
    rfl
  have accepted : AnswerOk (out.leaf (((q, waiting), s), a)).1 := by rw [hr]; exact admitted
  have run := out.calls_leaf (n := 0) hk hentry hstate AnswerOk accepted
  rw [hr] at run
  exact run

open Cslib.LogSpaceEstimation TerminalFrame NormalizedMoments in
/-- The callbacks of a retained score read use one native row meaning
and restore its shared state. The exposure precision is charged independently of
the requested score digit. Retention uses its own budget because it can replay an
earlier producing group. The caller supplies operand values in the final row and
retention-test values in each selected group. -/
theorem system_scoreRow_calls_of_rowOperands {ι : Type} (e : NumExpr RowOutputInput)
    (node : Option e.ScheduledNode := none) :
    let rowContext := Parameters.context (m := m) (K := K)
    let hcontext := Parameters.context_inSpace m K
    let ord := OrdinalStack.sharedSystem (m := m) (walk := l) (K := K) (N := N)
      start hstart (base) rowContext hcontext
    let out := RowOutputStack.system (e := e) ord cap hcap
    let count := compatibleCapacity K 1 0
    let meaning := ContributionStack.systemMeaning F m l K N b ηBits rounds p widths hw
      hwidth init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
    ∃ (exposureFactor entryFactor placeCharge : ℕ)
      (groupCharge ordinalFactor probeFactor ordinalRequestFactor : ℕ),
    ∀ (a : α) (Inv : ℕ × VertexMemory → Prop) (capacity live : ℕ)
      (hlive : ∀ s, Inv s → (encState s).length ≤ live)
      (hforward : ∀ (i : Invocation m K) s, i.base.ValidGroup → (P).kind i.request = none →
        Inv s → Inv ((P).leaf (((i.request, i.waiting.map fun q => (q, none)), s), a)).2)
      (hoperandInv : ∀ (i : Parameters m K) s, i.forward.base.ValidGroup → Inv s →
        Inv (readOperand ((i, s), a)).2)
      (waiting : List out.Frame) (row : Row m) (digits : ClampedRowDigits ι)
      (keep : ℕ → ℕ → Bool) (state : ℕ × VertexMemory)
      (place precision W : ℕ)
      {AnswerOk : OrdinalStack.Reply K → Prop},
      let X := (meaning.2 a Inv capacity live hlive hforward hoperandInv).val
      let rowFrames := OrdinalStack.sharedWaiting m l K N start hstart (base) rowContext hcontext
        (baseWaiting ord cap hcap waiting)
      let root := (base).par ((finalRankRoute false 0, rowFrames), a)
      let limit := place + e.height * e.gapBound
      let exposureFuel := rowOutputLeafBudget count precision root.rank meaning.1
      let entryFuel := rowOutputLeafBudget count limit root.rank meaning.1
      let factor := 2 * Nat.card out.κ + 3
      let arithmeticFuel := max (factor * (exposureFactor * exposureFuel))
        ((factor * entryFactor * meaning.1) * root.rank + placeCharge * (place + 1))
      let retentionBudget := probeFactor * (row.query.budget + 1)
      let ordinalFuel (address : Option OrdinalRequest) :=
        address.elim 0 fun addr =>
          2 * (OrdinalStack.encRequest K (.inr (.inl address))).length +
            groupCharge * (addr.replay row.query).slack + ordinalFactor * retentionBudget
      let need : Request e K → ℕ
        | .inl (.inr (.inl address)) => factor * ordinalFuel address
        | _ => arithmeticFuel
      let stream : RetentionInputDigits ι := ⟨digits.coordinate, digits.defaultDigit⟩
      let native (r : Request e K) :=
        Calls out.body out.encFrame encState a W waiting (((r, none), none), state) (need r)
          (scoreRowReply e m l K N row.query keep stream digits.position r state) AnswerOk
      let numeric := entryNode ⟨node, ⟨0, place⟩⟩
      (∀ i, X.Occurs i → ∀ s, X.Inv s → AnswerOk (.inr (.inr (X.value i s).1))) →
      (∀ d : Dig, AnswerOk (.inr (.inr (.inr d)))) →
      limit ≤ cap a → numeric.val.clock place 0 + numeric.val.depth * e.gapBound ≤ limit →
      numeric.val.leaf? = none → Inv state → (encState state).length ≤ W →
      (out.encFrame (.inl (.inr (.inr (.inl (.inr none)))), none)).length ≤ W →
      arithmeticFuel ≤ W →
      factor * (max (max exposureFactor entryFactor) ordinalFactor *
        (max (capacity + 1) live + 1) + 1) ≤ W →
      factor * ((ord.encFrame (.inr (.inl none), none)).length +
        (encState state).length + 1) ≤ W →
      row.query.producingGroup < groups row.query.budget →
      exposureFuel ≤ capacity → entryFuel ≤ capacity →
      (let (_, _, params) := out.par ((.inl (.inr (.inl none)), waiting), a);
        params.context.row = some row) →
      (ordinalRequestFactor + groupCharge + ordinalFactor * probeFactor + 1) *
        (row.query.budget + 1) ≤ capacity →
      (∀ ordinal input j, ordinal < count → j ≤ max precision limit →
        let i := (base).par ((rowOutputLeafRoute ordinal input j, rowFrames), a)
        X.Occurs i →
        let digit := stream.rowOutputOperand digits.position K count (digits.position ordinal)
          input j
        X.value i state = (.inr digit, state)) →
      (∀ address : Option OrdinalRequest, AnswerOk
        (scoreRowReply e m l K N row.query keep stream digits.position
          (.inl (.inr (.inl address))) state).1) →
      (∀ g < groups row.query.budget,
        ∀ raw < descriptorCandidateCount m l K N (groups row.query.budget) g,
        ∀ stack : List (base).Frame,
          let child := (base).par ((keepProbe (some raw), stack), a)
          X.Occurs child →
          child.context.row = some {row with query := ⟨row.query.budget, g, raw⟩} →
          X.value child state = (.inl (.inr (.inr (keep g raw))), state)) →
      ScoreRowCalls m l K N row.query place precision native node := by
  intro rowContext hcontext ord out count meaning
  obtain ⟨E, exposure⟩ :=
    system_exposure_calls_of_rowOperands (ι := ι) F m l K N b ηBits rounds p widths hw
      hwidth init hinit depth hN hdepth henv hgroup hkind read hread readOperand hoperand rate
      start hstart cap hcap
      e rowContext hcontext
  obtain ⟨D, B, entry⟩ :=
    system_entry_calls_of_rowOperands (ι := ι) F m l K N b ηBits rounds p widths hw
      hwidth init hinit depth hN hdepth henv hgroup hkind read hread readOperand hoperand rate
      start hstart cap hcap
      e rowContext hcontext node
  obtain ⟨G, R, hR, ordinal⟩ :=
    system_scoreRetention_calls (e := e) (m := m) (walk := l) (K := K) (N := N)
      start hstart (base) rowContext hcontext cap hcap
  obtain ⟨P₀, legalProbe⟩ :=
    ContributionStack.system_ordinalKeepProbe_entry F m l K N b ηBits rounds p widths hw
      hwidth init hinit depth hN hdepth henv hgroup hkind read hread
      (hoperand := hoperand) rate meaning.1
  obtain ⟨Q, requestCharge⟩ := OrdinalStack.groupRequest_charge m l K N
  refine ⟨E, D, B, G, R, P₀, Q, ?_⟩
  intro a Inv capacity live hlive hforward hoperandInv waiting row digits keep state
    place precision W AnswerOk X rowFrames root limit exposureFuel entryFuel
    factor arithmeticFuel retentionBudget ordinalFuel need stream native numeric admit digitOk
    hcapLimit clock nonleaf inv stateSize idleSize hW workspace ordinalIdleSpace group
    exposureSpace entrySpace ownerRow probeSpace operand ordinalOk keepValue
  have owner : ((base).par ((.inl (.inl (.row .enter)), rowFrames), a)).context.row =
      some row := by
    change ((out.par ((.inl (.inr (.inl none)), waiting), a)).2.2).context.row =
      some row at ownerRow
    rw [system_base_context, OrdinalStack.sharedSystem_idle_parameters] at ownerRow
    exact ownerRow
  have replay : root.context.row = some row := by
    have rootEq := ContributionStack.system_finalRank_owner F m l K N b ηBits rounds p
      widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
      (hoperand := hoperand) rate a false 0 rowFrames
    change ((base).par ((finalRankRoute false 0, rowFrames), a)).context.row = some row
    rw [rootEq]
    exact owner
  have room (A : ℕ) (hA : A ≤ max (max E D) R) :
      factor * (A * (max (capacity + 1) live + 1) + 1) ≤ W := by
    exact (Nat.mul_le_mul_left factor
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hA) 1)).trans workspace
  have leafFuel (i : ℕ) (hi : i < count) (t : ℕ) :
      rowOutputLeafBudget i t root.rank meaning.1 ≤
        rowOutputLeafBudget count t root.rank meaning.1 := by
    have length_le := Turing.MultiTapeTM.length_encNat_mono hi.le
    simp only [rowOutputLeafBudget]
    omega
  have exposureCall (i : ℕ) (hi : i < count) (input : RowOutputInput) (j : ℕ)
      (hj : j ≤ precision) :=
    exposure a Inv capacity live hlive hforward hoperandInv waiting row digits state precision W
      admit inv (room E ((Nat.le_max_left ..).trans (Nat.le_max_left ..))) group replay
      (fun o r t ho ht => operand o r t ho (ht.trans (Nat.le_max_left ..))) i input j hi hj
      ((leafFuel i hi precision).trans exposureSpace)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro address legal
    obtain ⟨_, needEq, invEq, workspaceEq, legalEq⟩ :=
      (meaning.2 a Inv capacity live hlive hforward hoperandInv).property
    have ran := ContributionStack.system_controller_runsTo F m l K N b ηBits rounds p
      widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread rate a X
    have room' : factor * (R * (X.W + 1) + 1) ≤ W := by
      rw [workspaceEq]
      exact room R (Nat.le_max_right ..)
    have run := ordinal a X ran admit row.query address keep waiting state W
      retentionBudget ?_ ?_ (ordinalOk address)
    · let q : Request e K := .inl (.inr (.inl address))
      let reply := scoreRowReply e m l K N row.query keep stream digits.position q state
      have restored : reply = (reply.1, state) :=
        Prod.ext rfl (scoreRowReply_state e m l K N row.query keep stream digits.position q state)
      change Calls out.body out.encFrame encState a W waiting (((q, none), none), state)
        (factor * ordinalFuel address) reply AnswerOk
      rw [restored]
      cases address <;> exact run
    · intro addr ha
      subst address
      obtain ⟨owned, valid⟩ := legal addr rfl
      have ordinalSpace : capacity ≤ R * (X.W + 1) := by
        rw [workspaceEq]
        exact ((Nat.le_succ _).trans ((Nat.le_max_left ..).trans (Nat.le_succ _))).trans
          (Nat.le_mul_of_pos_left _ hR)
      have requestPaid := requestCharge group owned valid
      have slack : (addr.replay row.query).slack ≤ row.query.budget + 1 := by
        rw [OrdinalRequest.replay_slack]
        exact dyadicSlack_groups_le _ _
      have budgetScale : P₀ * (row.query.budget + 1) ≤ R * retentionBudget :=
        Nat.le_mul_of_pos_left _ hR
      have budgetFits : R * retentionBudget ≤ capacity := by
        have h := (Nat.le_add_left (R * P₀) (Q + G)).trans (Nat.le_succ _)
        change R * (P₀ * (row.query.budget + 1)) ≤ capacity
        rw [← Nat.mul_assoc]
        exact (Nat.mul_le_mul_right _ h).trans probeSpace
      have scanFits : ordinalFuel (some addr) + 1 ≤ R * (X.W + 1) := by
        apply Nat.le_trans ?_ (probeSpace.trans ordinalSpace)
        have headroom : 1 ≤ row.query.budget + 1 := Nat.succ_pos _
        have req := requestPaid.trans (Nat.mul_le_mul_left Q slack)
        have groupCredit := Nat.mul_le_mul_left G slack
        change 2 * (OrdinalStack.encRequest K (.inr (.inl (some addr)))).length +
          G * (addr.replay row.query).slack + R * retentionBudget + 1 ≤ _
        simp only [retentionBudget, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add req groupCredit) le_rfl) headroom
      refine ⟨?_, scanFits, invEq ▸ inv, ?_⟩
      swap
      · intro i hi
        let child := (base).par
          ((keepProbe i, (.inl (.inl (.ordinalGroup addr)), none) :: rowFrames), a)
        obtain ⟨validGroup, agrees, cost⟩ :=
          legalProbe a rowFrames row addr i owner group owned hi
        have fits := cost.trans (budgetScale.trans budgetFits)
        have hlegal := (legalEq child).2 ⟨validGroup, fits, agrees⟩
        refine ⟨hlegal, ?_, ?_⟩
        · rw [needEq]
          exact cost
        · exact ContributionStack.system_ordinalKeepProbe_value F m l K N b ηBits rounds p
            widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
            (hoperand := hoperand) rate row keep state group X (invEq ▸ inv) keepValue
            rowFrames addr i owner owned hi ⟨hlegal, _, _, rfl⟩
      change (ord.par ((.inr (.inl (some addr)), baseWaiting ord cap hcap waiting), a)).1.2 =
        some (addr.replay row.query)
      have query := OrdinalStack.sharedSystem_group_query (m := m) (walk := l) (K := K) (N := N)
        start hstart (base) rowContext hcontext a addr (baseWaiting ord cap hcap waiting)
      change _ = (rowContext ((base).par ((.inl (.inl (.ordinalGroup addr)), rowFrames), a))).query
        at query
      have scope :=
        ContributionStack.system_ordinalGroup_context F m l K N b ηBits rounds p widths
          hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
          (hoperand := hoperand) rate a addr rowFrames
      rw [query]
      change ((base).par ((.inl (.inl (.ordinalGroup addr)), rowFrames), a)).context.query = _
      rw [scope]
      exact Context.query_of_row (OrdinalRequest.groupContext_row owner owned)
    · cases address
      · exact ordinalIdleSpace
      · exact room'
  · have run := system_scoreIdle_calls F m l K N b ηBits rounds p widths hw hwidth init hinit
      depth hN hdepth henv hgroup hkind read hread readOperand hoperand rate
      start hstart cap hcap
      e rowContext hcontext a waiting state W idleSize stateSize (digitOk zeroDig)
    exact run.weaken_budget (Nat.zero_le arithmeticFuel)
  · intro i hi j hj
    exact (exposureCall i hi .first j hj).weaken_budget
      ((Nat.mul_le_mul_left factor (Nat.mul_le_mul_left E (leafFuel i hi precision))).trans
        (Nat.le_max_left ..))
  · intro j hj
    have pos : 0 < count := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
    exact (exposureCall 0 pos .rank j hj).weaken_budget
      ((Nat.mul_le_mul_left factor (Nat.mul_le_mul_left E (leafFuel 0 pos precision))).trans
        (Nat.le_max_left ..))
  · intro i hi
    have run := entry a Inv capacity live hlive hforward hoperandInv ⟨i, place⟩ waiting row
      digits state W admit digitOk hi hcapLimit clock nonleaf inv stateSize
      ((Nat.le_max_right ..).trans hW) (room D ((Nat.le_max_right ..).trans (Nat.le_max_left ..)))
      group ((leafFuel i hi limit).trans entrySpace) replay
      (fun input j hj => operand i input j hi (hj.trans (Nat.le_max_right ..)))
    exact run.weaken_budget (Nat.le_max_right ..)

end ClampedRowEntry

namespace ValueOperand

/-- The selected descriptor and port ordinal stored on the shared stack.
Copy reads additionally carry the displacement from the waiting copy root. -/
structure ScopedPort where
  /-- Index of the descriptor that supplies the row scope. -/
  descriptor : ℕ
  /-- Ordinal of the port in the child row. -/
  ordinal : ℕ
  /-- A source detector in the replayed child, when this is a detector read. -/
  detector : Option ℕ
  /-- The copy digit's displacement. An absent displacement selects a single-port scope. -/
  copyOffset : Option IndexedDigitOffset

/-- Frame the binary descriptor, ordinal and optional detector before the copy displacement. -/
enc_structure encScopedPort : ScopedPort where
  descriptor : encNat, ordinal : encNat, detector : (encOption encNat),
  copyOffset : (encOption encIndexedDigitOffset)

/-- Attach the digit place recovered during replay. -/
def ScopedPort.atPlace (q : ScopedPort) (place : ℕ) : SinglePortOperand :=
  ⟨q.descriptor, q.ordinal, place⟩

/-- Keep the scope and port from an operand whose place will be replayed. -/
def ScopedPort.ofOperand (q : SinglePortOperand) : ScopedPort :=
  ⟨q.descriptor, q.ordinal, none, none⟩

/-- Address a copy's child row at a displacement from the copy read's own digit. -/
def ScopedPort.copy (descriptor ordinal base place : ℕ) : ScopedPort :=
  ⟨descriptor, ordinal, none, IndexedDigitOffset.ofRequest base (some (1, place))⟩

/-- Use a scoped copy address to enter one of the source detectors of its child. -/
def ScopedPort.withDetector (q : ScopedPort) (i : ℕ) : ScopedPort :=
  { q with detector := some i }

/-- Attaching a detector changes only the detector field of the scoped address. -/
theorem ScopedPort.withDetector_eq (q : ScopedPort) (i : ℕ) :
    q.withDetector i = { q with detector := some i } := by
  cases q
  rfl

/-- Attach the source detector index within the existing request budget. -/
theorem ScopedPort.budget_withDetector {γ : Type} {e : γ ↪ List Bool} {V : γ → ℕ}
    {q : γ → ScopedPort} {i : γ → ℕ} (hq : ComputableInSpace q e encScopedPort V)
    (hi : ComputableInSpace i e encNat V) :
    ComputableInSpace (fun x => (q x).withDetector (i x)) e encScopedPort V :=
  encScopedPort_mk_budget (encScopedPort_descriptor_budget hq)
    (encScopedPort_ordinal_budget hq) (budget_optionSome hi) (encScopedPort_copyOffset_budget hq)

private theorem scopedPort_space {γ : Type} {e : γ ↪ List Bool} {V : γ → ℕ}
    {q : γ → SinglePortOperand} (hq : ComputableInSpace q e encSinglePortOperand V) :
    ComputableInSpace (fun x => ScopedPort.ofOperand (q x)) e encScopedPort V :=
  encScopedPort_mk_budget (encSinglePortOperand_descriptor_budget hq)
    (encSinglePortOperand_ordinal_budget hq) (budget_const none) (budget_const none)

/-- The copy's relative request can be constructed within the scheduler's register budget. -/
theorem ScopedPort.budget_copy {γ : Type} {e : γ ↪ List Bool} {V : γ → ℕ}
    {descriptor ordinal base place : γ → ℕ} (hd : ComputableInSpace descriptor e encNat V)
    (hi : ComputableInSpace ordinal e encNat V) (hb : ComputableInSpace base e encNat V)
    (hp : ComputableInSpace place e encNat V) :
    ComputableInSpace (fun x => ScopedPort.copy (descriptor x) (ordinal x) (base x) (place x))
      e encScopedPort V :=
  encScopedPort_mk_budget hd hi (budget_const none)
    (IndexedDigitOffset.budget_ofRequest hb (budget_optionSome (budget_prod (budget_const 1) hp)))

/-- Frame the relative copy scope before the binary source-detector index. -/
abbrev encCopyDetectorAddress := encPair encScopedPort encNat

/-- The copy request pays for its addresses and displacement. The absolute
digit place is reconstructed from the caller's saved request. -/
theorem ScopedPort.length_copy (descriptor ordinal base place gap : ℕ) (detector : Option ℕ)
    (ht : place ≤ base + gap) (hb : base ≤ place + gap) :
    (encScopedPort
      { ScopedPort.copy descriptor ordinal base place with detector := detector }).length ≤
      2 * (encNat descriptor).length + 2 * (encNat ordinal).length +
        2 * (encOption encNat detector).length + gap.size + 11 := by
  have offset := IndexedDigitOffset.length_ofRequest base 1 place gap ht hb
  norm_num at offset
  simp only [ScopedPort.copy, encScopedPort_apply, length_encPair]
  omega

private theorem atPlace_space {γ : Type} {e : γ ↪ List Bool} {V : γ → ℕ}
    {q : γ → ScopedPort} {place : γ → ℕ} (hq : ComputableInSpace q e encScopedPort V)
    (hp : ComputableInSpace place e encNat V) :
    ComputableInSpace (fun x => (q x).atPlace (place x)) e encSinglePortOperand V :=
  encSinglePortOperand_mk_budget (encScopedPort_descriptor_budget hq)
    (encScopedPort_ordinal_budget hq) hp

private abbrev encCopyCall := encSum (encFinite CopyParentRead.Request) encBool
private abbrev encLocalCall := encSum encBool encCopyCall

/-- An ordinary request, a local entry or copy action, or a numeric root under a
selected descriptor scope. -/
abbrev Call (Q : Type) := Q ⊕ ((Bool ⊕ (CopyParentRead.Request ⊕ Bool)) ⊕ ScopedPort)

/-- Frame the ordinary request, local tag or single-port address by branch.
The local tag carries a fallback or entry bit, a finite copy action, or a
bit selecting the numeric copy expression. -/
abbrev encCall {Q : Type} (eq : Q ↪ List Bool) : Call Q ↪ List Bool :=
  encSum eq (encSum (encSum encBool (encSum (encFinite CopyParentRead.Request) encBool))
    encScopedPort)

/-- Send the copy action to the host on the existing evaluator stack. -/
def copyAction {Q : Type} (action : CopyParentRead.Request) : Call Q :=
  .inr (.inl (.inr (.inl action)))

/-- Start the primary or weighted copy expression on its own numeric root. -/
def copyNumericRoot {Q : Type} (primary : Bool) : Call Q :=
  .inr (.inl (.inr (.inr primary)))

private def isCopyRead {Q : Type} : Call Q → Bool
  | .inr (.inl (.inr (.inl .read))) => true
  | _ => false

private theorem isCopyRead_space {Q : Type} (eq : Q ↪ List Bool) :
    ComputableInSpace isCopyRead (encCall eq) encBool fun x => (encCall eq x).length := by
  let read : CopyParentRead.Request → Bool
    | .read => true
    | _ => false
  refine (sumElim (encE := encBool) (budget_const false)
    (sumElim (sumElim (budget_const false)
      (sumElim (of_finite read) (budget_const false))) (budget_const false))).of_enc_eq ?_
  rintro (q | ((b | (action | primary)) | port))
  · rfl
  · rfl
  · cases action <;> rfl
  · rfl
  · rfl

/-- The reserved copy entry sent by the value dispatcher. -/
def isCopyEntry {Q : Type} : Call Q → Bool
  | .inr (.inl (.inl true)) => true
  | _ => false

/-- Recognize the copy entry using only its tag. -/
theorem isCopyEntry_space {Q : Type} (eq : Q ↪ List Bool) :
    ComputableInSpace isCopyEntry (encCall eq) encBool fun x => (encCall eq x).length := by
  refine (sumElim (budget_const false)
    (sumElim (sumElim (budget_id (.refl _)) (budget_const false))
      (budget_const false))).of_enc_eq ?_
  rintro (q | ((b | action) | port))
  · rfl
  · cases b <;> rfl
  · rfl
  · rfl

variable {α Par S Q B : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool}
  {es : S ↪ List Bool} {eq : Q ↪ List Bool} {eb : B ↪ List Bool} {m K : ℕ}

/-- Request and reply projections for entering a single-port operand on a shared evaluator.
The ordinary evaluator replays its context from the request history. -/
structure Layout (eq : Q ↪ List Bool) (eb : B ↪ List Bool) (K : ℕ) where
  /-- Recognize an ordinary value operand. -/
  intercept : Q → Bool
  /-- Recognize a contribution place or a relative operand on the ordinary request. -/
  digitReplay : Q → Option (ℕ ⊕ IndexedDigitOffset)
  /-- Enter the numeric root for a selected port and digit place. -/
  entry : SinglePortOperand → Q
  /-- Enter an indexed source detector at the supplied digit place. -/
  detectorEntry : ℕ × ℕ → Q
  /-- Include one ordinary request of the descriptor row scope. -/
  scope : ForwardTerminal.Request K → Q
  /-- Parameter reconstruction for malformed fallback traces starts here. -/
  idle : Q
  /-- Return signed zero in the enclosing answer format. -/
  zero : B
  /-- The value tag can be inspected with linear workspace. -/
  intercept_space : ComputableInSpace intercept eq encBool fun q => (eq q).length
  /-- The origin and operand displacement can be read with linear workspace. -/
  digitReplay_space : ComputableInSpace digitReplay eq
    (encOption (encSum encNat encIndexedDigitOffset)) fun q => (eq q).length
  /-- The encoded numeric entry can be constructed with linear workspace. -/
  entry_space : ComputableInSpace entry encSinglePortOperand eq
    fun q => (encSinglePortOperand q).length
  /-- The detector entry can be constructed with linear workspace. -/
  detectorEntry_space : ComputableInSpace detectorEntry (encPair encNat encNat) eq
    fun x => (encPair encNat encNat x).length
  /-- Each encoded replay request can be constructed with linear workspace. -/
  scope_space : ComputableInSpace scope (ForwardTerminal.encRequest K) eq
    fun r => (ForwardTerminal.encRequest K r).length

private abbrev encChildEntry := encPair (encOption encNat) encSinglePortOperand

/-- Select the numeric or detector entry at the replayed digit place. -/
def Layout.scopedEntry (layout : Layout eq eb K) (q : Option ℕ × SinglePortOperand) : Q :=
  q.1.elim (layout.entry q.2) fun i => layout.detectorEntry (i, q.2.place)

/-- A scoped address carrying a detector selects its detector entry. -/
theorem Layout.scopedEntry_some (layout : Layout eq eb K) (i : ℕ) (q : SinglePortOperand) :
    layout.scopedEntry (some i, q) = layout.detectorEntry (i, q.place) := by
  cases q
  rfl

private theorem Layout.scopedEntry_space (layout : Layout eq eb K) :
    ComputableInSpace layout.scopedEntry encChildEntry eq fun q => (encChildEntry q).length := by
  let entry := encSinglePortOperand
  let index := encOption encNat
  let place := encSinglePortOperand_place_budget (fst entry encNat)
  let detector := budget_comp_linear layout.detectorEntry_space
    (budget_prod (snd entry encNat) place)
  let swapped := budget_prod (snd index entry) (fst index entry)
  exact (budget_comp_linear (optionElimSnd layout.entry_space detector) swapped).of_enc_eq
    (fun _ => rfl)

/-- Choose fallback, rejection, a copy parent entry, a numeric copy root or an ordinary port. -/
abbrev Decision := Option (Option ((Unit ⊕ Bool) ⊕ SinglePortOperand))

private abbrev encTarget := encSum (encSum encUnit encBool) encSinglePortOperand

/-- Frame the fallback and rejection tags, then a copy tag or the single-port operand. -/
abbrev encDecision : Decision ↪ List Bool :=
  encOption (encOption (encSum (encSum encUnit encBool) encSinglePortOperand))

/-- Frame the host parameters and dispatch decision. The outer option distinguishes
fallback. The inner option distinguishes rejection from a copy or single-port entry. -/
abbrev encParameters (ep : Par ↪ List Bool) :=
  encPair ep encDecision

private def dispatch (p : EstimatorParams) (rounds l N rate : ℕ) (copyEnabled : Bool)
    (arithmetic : Par → Parameters m K) (args : Par) : Decision :=
  let i := arithmetic args
  if i.isSinglePortValue then some ((i.singlePortOperand p rounds l N rate).map Sum.inr)
  else if copyEnabled && (i.copyValueRead p rounds l N rate).isSome then
    some (some (.inl (.inl ())))
  else none

private theorem dispatch_space (p : EstimatorParams) (rounds l N rate : ℕ) (copyEnabled : Bool)
    {arithmetic : Par → Parameters m K}
    (h : ComputableInSpace arithmetic ep (ContributionStack.encParameters m K)
      fun args => (ep args).length) :
    ComputableInSpace (dispatch p rounds l N rate copyEnabled arithmetic) ep
      encDecision fun args => (ep args).length := by
  let single := budget_comp_linear (Parameters.singlePortOperand_inSpace p m K rounds l N rate) h
  let copy := budget_comp_linear (Parameters.copyValueRead_inSpace p m K rounds l N rate) h
  have mapSingle : ComputableInSpace (fun x : Option SinglePortOperand => x.map Sum.inr)
      (encOption encSinglePortOperand) (encOption encTarget)
      fun x => (encOption encSinglePortOperand x).length := by
    have port := budget_sumInr (encB := encSum encUnit encBool)
      (budget_id (enc := encSinglePortOperand) (.refl _))
    refine (optionElim (encE := encOption encTarget) none (budget_optionSome port)).of_enc_eq ?_
    rintro (_ | _) <;> rfl
  exact budget_ite (budget_comp_linear (Parameters.isSinglePortValue_inSpace m K) h)
    (budget_optionSome (budget_comp_linear mapSingle single))
    (budget_ite (budget_boolAnd (budget_const (encB := encBool) copyEnabled)
      (budget_optionIsSome copy)) (budget_const (some (some (.inl (.inl ()))) : Decision))
      (budget_const none))

/-- The outgoing request for an authorized operand decision. A rejected
decision returns zero before using this route. -/
def Decision.route (choice : Decision) : Call Q :=
  (choice.getD none).elim (.inr (.inl (.inl false)))
    (Sum.elim (Sum.elim (fun _ => .inr (.inl (.inl true))) copyNumericRoot)
      (fun q => .inr (.inr (ScopedPort.ofOperand q))))

private def valueProc (zero : B) :
    Proc (encParameters ep) (encCall eq) eb eb :=
  let v := encOption encTarget
  let plan := snd ep encDecision
  let target := encSum encLocalCall encScopedPort
  let pick := optionElim (encA := encTarget) (encE := target) (.inl (.inl false))
    (sumElim (sumElim (budget_const (.inl (.inl true)))
      (budget_sumInl (budget_sumInr (budget_sumInr (budget_id (.refl _))))))
      (budget_sumInr (encB := encLocalCall) (scopedPort_space (budget_id (.refl _)))))
  let ask := budget_sumInr (encB := eq) (budget_comp_linear
    (budget_comp_linear pick (budget_optionGetD (none : Option ((Unit ⊕ Bool) ⊕ SinglePortOperand))
      (budget_id (enc := encDecision) (.refl _)))) plan)
  let ready := budget_comp_linear (optionElim (encA := v) true
    (budget_optionIsSome (budget_id (.refl _)))) plan
  let route := ask.of_enc_eq (g := fun args => args.2.route) fun ⟨_, choice⟩ => by
    rcases choice with _ | _ | ((_ | _) | _) <;> rfl
  (Proc.ask (fun args => args.2.route) Prod.snd route (snd (encParameters ep) eb)).guard
    zero ready

section System

variable (P : ProcSystem ea ep eq eb es) (layout : Layout eq eb K)

private def kind : Call Q → Option (P.κ ⊕ Unit)
  | .inl q =>
    if layout.intercept q && (P.kind q).isNone then some (.inr ()) else (P.kind q).map .inl
  | q@(.inr (.inl _)) => if isCopyRead q then some (.inr ()) else none
  | .inr (.inr q) => (P.kind (layout.scopedEntry (q.detector, q.atPlace 0))).map .inl

private theorem kind_space :
    let _ := P.finite
    ComputableInSpace (kind P layout) (encCall eq)
      (encOption (encFinite (P.κ ⊕ Unit))) fun q => (encCall eq q).length := by
  let _ := P.finite
  let out := encOption (encFinite (P.κ ⊕ Unit))
  let lift := optionElim (encA := encFinite P.κ) (encE := out) none
    (of_finite (some ∘ Sum.inl))
  have base := budget_comp_linear lift P.kind_space
  have leaf := budget_boolNot (budget_optionIsSome P.kind_space)
  have opens := budget_boolAnd layout.intercept_space leaf
  refine (sumElim (budget_ite opens (budget_const (some (.inr ()))) base)
    (sumElim (budget_ite
        (budget_comp_linear (isCopyRead_space eq) (budget_sumInr (encB := eq)
          (budget_sumInl (encC := encScopedPort) (budget_id (enc := encLocalCall) (.refl _)))))
        (budget_const (some (.inr ()) : Option (P.κ ⊕ Unit))) (budget_const none))
      (budget_comp_linear base (budget_comp_linear layout.scopedEntry_space
        (budget_prod (encScopedPort_detector_budget (budget_id (.refl _)))
          (atPlace_space (budget_id (.refl _)) (budget_const 0))))))).of_enc_eq ?_
  rintro (r | u | q)
  · by_cases h : layout.intercept r <;> cases hk : P.kind r <;> simp [kind, h, hk, out]
  · rcases u with _ | (_ | _) <;> rfl
  · cases hk : P.kind (layout.scopedEntry (q.detector, q.atPlace 0)) <;> simp [kind, hk, out]

private def ordinaryController (k : P.κ) :
    RawProc (encParameters ep) (encCall eq) eb eb :=
  ((P.proc k).comap Prod.fst (fst ep _)).mapAsk (Sum.inl ∘ Prod.snd)
    (budget_sumInl (snd _ _))

private def ordinaryReady (arg : Par × Decision) : Bool :=
  !arg.2.isSome

private theorem ordinaryReady_space :
    ComputableInSpace (@ordinaryReady Par) (encParameters ep) encBool
      fun x => (encParameters ep x).length :=
  budget_boolNot (budget_optionIsSome (snd ep _))

private def controller : P.κ ⊕ Unit → RawProc (encParameters ep) (encCall eq) eb eb
  | .inl k =>
    let base := ordinaryController P k
    { base with
      view := fun x => if ordinaryReady x.1 then base.view x else .inr layout.zero
      Saves := fun x z q => ordinaryReady x = true ∧ base.Saves x z q
      view_space := budget_ite (budget_comp_linear ordinaryReady_space
        (fst (encParameters ep) (encPair base.enc (encOption eb))))
        base.view_space (budget_const
          (encB := encProcViewOutput base.enc (encCall eq) eb) (.inr layout.zero)) }
  | .inr _ => (valueProc (ep := ep) (eq := eq) (eb := eb) layout.zero).raw

private theorem ordinary_runs {k : P.κ} {args : Par × Decision}
    {oracle : Call Q → S → B × S} {c : (ordinaryController P k).Z × Option B}
    {s : S} {out : B × S} (ready : ordinaryReady args = true)
    (run : (ordinaryController P k).RunsTo args oracle c s out) :
    (controller P layout (.inl k)).RunsTo args oracle c s out := by
  induction run with
  | ret h => exact .ret (by simpa only [controller, ready, ↓reduceIte] using h)
  | ask h saves _ ih =>
    exact .ask (by simpa only [controller, ready, ↓reduceIte] using h) ⟨ready, saves⟩ ih

private abbrev Saved := Option (Σ k, (controller P layout k).Z)

private abbrev encSaved : Saved P layout ↪ List Bool :=
  let _ := P.finite
  encOption (encSigma (encFinite (P.κ ⊕ Unit)) fun k => (controller P layout k).enc)

private abbrev Frame := Call Q × Saved P layout

private abbrev encTrace := ProcSystem.encRequestStack (encCall eq) (encSaved P layout)

/-- The ordinary waiting frames replay a selected row. A copy starts a fresh
endpoint scope inside its child, as required for reading the value there. -/
def scopeFrames (isCopy : Bool) (q : SinglePortOperand) : List P.Frame :=
  (if isCopy then copyValueScope q.descriptor q.ordinal else q.scope K).map
    fun r => (layout.scope r, none)

private abbrev encPortScope := encPair encBool encSinglePortOperand
private abbrev encScopedEntry := encPair encBool encChildEntry

private theorem scopeFrames_space :
    ComputableInSpace (fun x : Bool × SinglePortOperand => scopeFrames P layout x.1 x.2)
      encPortScope (encList P.encFrame) fun q => (encPortScope q).length := by
  let entry := snd encBool encSinglePortOperand
  have copy := budget_copyValueScope (K := K) (encSinglePortOperand_descriptor_budget entry)
    (encSinglePortOperand_ordinal_budget entry)
  exact budget_listMap (budget_prod layout.scope_space (budget_const none))
    (budget_ite (fst encBool encSinglePortOperand) copy
      (budget_comp_linear (SinglePortOperand.scope_inSpace K) entry))

private abbrev ReplayClock := Option (ℕ ⊕ ℕ)

private abbrev encReplayClock : ReplayClock ↪ List Bool :=
  encOption (encSum encNat encNat)

private abbrev encDigitReplay :=
  encOption (encSum encNat encIndexedDigitOffset)

private def originClock (clock : ReplayClock) : Option ℕ :=
  clock.bind (Sum.elim some (fun _ => none))

private def valueClock (clock : ReplayClock) : Option ℕ :=
  clock.bind (Sum.elim (fun _ => none) some)

private theorem originClock_space :
    ComputableInSpace originClock encReplayClock (encOption encNat)
      fun q => (encReplayClock q).length := by
  refine (optionElim none (sumElim
    (budget_optionSome (budget_id (.refl _))) (budget_const none))).of_enc_eq ?_
  rintro (_ | (_ | _)) <;> rfl

private theorem valueClock_space :
    ComputableInSpace valueClock encReplayClock (encOption encNat)
      fun q => (encReplayClock q).length := by
  refine (optionElim none (sumElim
    (budget_const none) (budget_optionSome (budget_id (.refl _))))).of_enc_eq ?_
  rintro (_ | (_ | _)) <;> rfl

private def advanceClock (clock : ReplayClock) : Option (ℕ ⊕ IndexedDigitOffset) → ReplayClock
  | none => none
  | some (.inl n) => some (.inl n)
  | some (.inr off) => (originClock clock).bind fun origin =>
    (replayValuePlace origin off).map Sum.inr

private theorem advanceClock_space :
    ComputableInSpace (fun x : ReplayClock × Option (ℕ ⊕ IndexedDigitOffset) =>
      advanceClock x.1 x.2) (encPair encReplayClock encDigitReplay) encReplayClock
      fun x => (encPair encReplayClock encDigitReplay x).length := by
  let e := encReplayClock
  let origin := budget_comp_linear originClock_space (fst e encIndexedDigitOffset)
  let place := replayValuePlace_inSpace (budget_optionGetD 0 origin) (snd e encIndexedDigitOffset)
  let value := optionElim (encE := e) none (budget_optionSome (budget_sumInr (encB := encNat)
    (budget_id (.refl _))))
  let fromOrigin := budget_ite (budget_optionIsSome origin)
    (budget_comp_linear value place) (budget_const none)
  let fromCall := budget_optionSome (budget_sumInl (encC := encNat) (snd e encNat))
  refine (optionElimSnd (budget_const none) (sumElimSnd fromCall fromOrigin)).of_enc_eq ?_
  rintro ⟨clock, (_ | (n | off))⟩
  · rfl
  · rfl
  · cases h : originClock clock with
    | none => simp [advanceClock, h]
    | some origin =>
      cases read : replayValuePlace origin off <;> simp [advanceClock, h, read]

private theorem clockAdvance_length (clock : ReplayClock) (part : Option (ℕ ⊕ IndexedDigitOffset)) :
    (encReplayClock (advanceClock clock part)).length ≤
      (encReplayClock clock).length + (encDigitReplay part).length + 2 := by
  rcases part with _ | (origin | off)
  · exact Nat.zero_le _
  · change (encNat origin).length + 2 ≤ (encReplayClock clock).length +
      ((encNat origin).length + 2) + 2
    omega
  · rcases clock with _ | (origin | late)
    · exact Nat.zero_le _
    · cases h : replayValuePlace origin off with
      | none =>
        have empty : advanceClock (some (.inl origin)) (some (.inr off)) = none := by
          simp [advanceClock, originClock, h]
        rw [empty]
        exact Nat.zero_le _
      | some place =>
        have ready : advanceClock (some (.inl origin)) (some (.inr off)) =
            some (.inr place) := by simp [advanceClock, originClock, h]
        rw [ready]
        have size := replayValuePlace_size_le h
        change (encNat place).length + 2 ≤
          ((encNat origin).length + 2) + ((encIndexedDigitOffset off).length + 2) + 2
        simp only [length_encNat_eq_size, encOption_some, List.length_cons] at size ⊢
        omega
    · exact Nat.zero_le _

/-- Resolve the requested digit at the waiting value place. -/
def ScopedPort.placeAt (q : ScopedPort) (base : ℕ) : Option ℕ :=
  q.copyOffset.elim (some base) (replayValuePlace base)

/-- The copy address decodes against its owner's digit place, whether it
selects a row value or a source detector. -/
theorem ScopedPort.copy_placeAt (descriptor ordinal base place : ℕ) (detector : Option ℕ) :
    ({ ScopedPort.copy descriptor ordinal base place with detector := detector } :
      ScopedPort).placeAt base = some place := by
  have replay := replayValuePlace_ofRequest base place
  cases h : IndexedDigitOffset.ofRequest base (some (1, place)) with
  | none => simp [h] at replay
  | some offset =>
    change (IndexedDigitOffset.ofRequest base (some (1, place))).elim
      (some base) (replayValuePlace base) = some place
    rw [h] at replay ⊢
    exact replay

private theorem ScopedPort.placeAt_space :
    ComputableInSpace (fun x : ℕ × ScopedPort => x.2.placeAt x.1)
      (encPair encNat encScopedPort) (encOption encNat)
      fun x => (encPair encNat encScopedPort x).length := by
  let origin := fst encNat encScopedPort
  let off := encScopedPort_copyOffset_budget (snd encNat encScopedPort)
  exact budget_comp_linear (optionElimSnd
    (budget_optionSome (budget_id (.refl _)))
    (replayValuePlace_inSpace (fst encNat encIndexedDigitOffset)
      (snd encNat encIndexedDigitOffset))) (budget_prod origin off)

private def resolvedChild (q : ScopedPort) (clock : ReplayClock) :
    Option (Bool × (Option ℕ × SinglePortOperand)) :=
  ((valueClock clock).bind q.placeAt).map fun place =>
    (q.copyOffset.isSome, q.detector, q.atPlace place)

private theorem resolvedChild_space :
    ComputableInSpace (fun x : ScopedPort × ReplayClock => resolvedChild x.1 x.2)
      (encPair encScopedPort encReplayClock) (encOption encScopedEntry)
      fun x => (encPair encScopedPort encReplayClock x).length := by
  let e := encScopedPort
  let address := fst e encNat
  let place := budget_comp_linear ScopedPort.placeAt_space (budget_prod (snd e encNat) address)
  let pick := optionElimSnd (budget_const none) (budget_optionSome
    (budget_prod (budget_optionIsSome (encScopedPort_copyOffset_budget (fst e encNat)))
      (budget_prod (encScopedPort_detector_budget (fst e encNat))
        (atPlace_space (fst e encNat) (snd e encNat)))))
  have read := budget_comp_linear pick (budget_prod address place)
  refine (budget_comp_linear (optionElimSnd (budget_const none) read)
    (budget_prod (fst e encReplayClock)
      (budget_comp_linear valueClock_space (snd e encReplayClock)))).of_enc_eq ?_
  rintro ⟨q, clock⟩
  cases h : valueClock clock with
  | none => simp [resolvedChild, h]
  | some base => cases hplace : q.placeAt base <;> simp [resolvedChild, h, hplace]

private theorem resolvedChild_length {q : ScopedPort} {clock : ReplayClock}
    {child : Bool × (Option ℕ × SinglePortOperand)} (h : resolvedChild q clock = some child) :
    (encScopedEntry child).length + 1 ≤
      2 * ((encScopedPort q).length + 1) + (encReplayClock clock).length + 6 := by
  rcases clock with _ | (_ | base)
  · cases h
  · cases h
  have decoded : (q.placeAt base).map
      (fun place => (q.copyOffset.isSome, q.detector, q.atPlace place)) = some child := h
  obtain ⟨place, hplace, rfl⟩ := Option.map_eq_some_iff.mp decoded
  have bits : (encNat place).length ≤ (encNat base).length +
      (encOption encIndexedDigitOffset q.copyOffset).length + 1 := by
    cases off : q.copyOffset with
    | none =>
      have eq : base = place := Option.some.inj (by simpa [ScopedPort.placeAt, off] using hplace)
      simp [eq]
    | some offset =>
      have read : replayValuePlace base offset = some place := by
        simpa [ScopedPort.placeAt, off] using hplace
      simpa only [length_encNat_eq_size, off] using replayValuePlace_size_le read
  simp only [encScopedEntry, encChildEntry, ScopedPort.atPlace,
    encSinglePortOperand_apply, encScopedPort_apply,
    length_encPair, encReplayClock, encOption_some, encSum_inr, List.length_cons] at *
  have bit : (encBool q.copyOffset.isSome).length = 1 := rfl
  omega

private abbrev ReplayState := ReplayClock × List P.Frame
private noncomputable abbrev encReplayState := encPair encReplayClock (encList P.encFrame)

private def scopedTrace (child : Bool × (Option ℕ × SinglePortOperand)) (waiting : List P.Frame) :
    Q × List P.Frame :=
  (layout.scopedEntry child.2, scopeFrames P layout child.1 child.2.2 ++ waiting)

private theorem scopedTrace_space :
    ComputableInSpace (fun x : List P.Frame × (Bool × (Option ℕ × SinglePortOperand)) =>
      scopedTrace P layout x.2 x.1) (encPair (encList P.encFrame) encScopedEntry)
      (ProcSystem.encRequestStack eq (encOption P.encZ))
      fun x => (encPair (encList P.encFrame) encScopedEntry x).length := by
  let el := encList P.encFrame
  let args := snd el encScopedEntry
  let scope := budget_comp_linear (scopeFrames_space P layout)
    (budget_prod args.fst' args.snd'.snd')
  exact budget_prod (budget_comp_linear layout.scopedEntry_space args.snd')
    ((scope.append (fst el encScopedEntry) (fun x => encList_append _ _ _)).weaken
      (.add (.refl _) (.refl _)))

private def pushScope (q : Call Q) (waiting : ReplayState P) : ReplayState P :=
  match q with
  | .inl r => (advanceClock waiting.1 (layout.digitReplay r), (r, none) :: waiting.2)
  -- Copy entry, motion and arithmetic control tags keep the waiting value place.
  | .inr (.inl _) => waiting
  | .inr (.inr r) =>
    (none, (resolvedChild r waiting.1).elim waiting.2 fun child =>
      let call := scopedTrace P layout child waiting.2
      (call.1, none) :: call.2)

private theorem pushScope_space :
    ComputableInSpace (fun x : ReplayState P × Call Q => pushScope P layout x.2 x.1)
      (encPair (encReplayState P) (encCall eq)) (encReplayState P)
      fun x => (encPair (encReplayState P) (encCall eq) x).length := by
  let e := encReplayState P
  let el := encList P.encFrame
  let ec := encScopedPort
  let ordinary := budget_prod (budget_comp_linear advanceClock_space (budget_prod
      (fst e eq).fst' (budget_comp_linear layout.digitReplay_space (snd e eq))))
    (budget_cons (budget_prod (snd e eq) (budget_const (encB := encOption P.encZ) none))
      (fst e eq).snd')
  let call := scopedTrace_space P layout
  let frames := budget_cons (budget_prod call.fst' (budget_const (encB := encOption P.encZ) none))
    call.snd'
  let child := budget_comp_linear (optionElimSnd (budget_id (.refl _)) frames)
    (budget_prod (fst e ec).snd'
      (budget_comp_linear resolvedChild_space (budget_prod (snd e ec) (fst e ec).fst')))
  refine (sumElimSnd ordinary (sumElimSnd
    (fst e encLocalCall)
    (budget_prod (budget_const none) child))).of_enc_eq ?_
  rintro ⟨waiting, (r | u | q)⟩
  · rfl
  · rfl
  · cases h : resolvedChild q waiting.1 <;> simp [pushScope, h]

private def replayWaiting (waiting : List (Frame P layout)) : ReplayState P :=
  waiting.foldr (fun frame rest => pushScope P layout frame.1 rest) (none, [])

private def waitingFrames (waiting : List (Frame P layout)) : List P.Frame :=
  (replayWaiting P layout waiting).2

private theorem replayWaiting_space :
    ComputableInSpace (replayWaiting P layout)
      (encList (encPair (encCall eq) (encSaved P layout))) (encReplayState P)
      fun l => (encList (encPair (encCall eq) (encSaved P layout)) l).length := by
  let el := encList P.encFrame
  let ef := encPair (encCall eq) (encSaved P layout)
  obtain ⟨C, hC⟩ := (scopeFrames_space P layout).length_le
  obtain ⟨D, hD⟩ := layout.scopedEntry_space.length_le
  obtain ⟨L, hL⟩ := layout.digitReplay_space.length_le
  let credit := C + 4 * D + 4
  let measure (r : ReplayState P) :=
    (el r.2).length + credit * (encReplayClock r.1).length + 1
  have hc : 2 ≤ credit := by dsimp only [credit]; omega
  have hsize (r : ReplayState P) : (encReplayState P r).length ≤ measure r := by
    have := Nat.mul_le_mul_right (encReplayClock r.1).length hc
    simp only [encReplayState, length_encPair, measure, el]
    omega
  have hstep := budget_comp_linear (pushScope_space P layout)
    (budget_prod (fst (encReplayState P) ef) (snd (encReplayState P) ef).fst')
  have consLength (q : Q) (waiting : List P.Frame) :
      (el ((q, none) :: waiting)).length =
        4 * (eq q).length + 3 + (el waiting).length := by
    change (encList P.encFrame ((q, none) :: waiting)).length =
      4 * (eq q).length + 3 + (encList P.encFrame waiting).length
    simp only [encList_cons, List.length_append, length_frame, ProcSystem.encFrame,
      length_encPair, encOption_none, List.length_nil]
    omega
  have emptyLength : (encReplayClock none).length = 0 := rfl
  let growth := credit * L + 8 * credit + 7
  have hgrow (x : Frame P layout) (rest : ReplayState P) :
      measure (pushScope P layout x.1 rest) ≤ measure rest + growth * ((ef x).length + 1) := by
    obtain ⟨r, z⟩ := x
    have request := length_le_encPair_left (encCall eq) (encSaved P layout) (r, z)
    rcases r with r | u | q
    · change (eq r).length + 1 ≤ (ef (.inl r, z)).length at request
      have clock := clockAdvance_length rest.1 (layout.digitReplay r)
      have read := hL r
      change (encDigitReplay (layout.digitReplay r)).length ≤ L * ((eq r).length + 1) at read
      have saved := Nat.mul_le_mul_left credit (clock.trans
        (Nat.add_le_add_right (Nat.add_le_add_left read (encReplayClock rest.1).length) 2))
      change (el ((r, none) :: rest.2)).length +
          credit * (encReplayClock (advanceClock rest.1 (layout.digitReplay r))).length + 1 ≤ _
      rw [consLength]
      have input := Nat.mul_le_mul_left (credit * L + 4) (show (eq r).length + 1 ≤
        (ef (.inl r, z)).length + 1 by omega)
      have extra := Nat.le_mul_of_pos_right (4 * credit + 3)
        (Nat.succ_pos (ef (.inl r, z)).length)
      simp only [measure, growth, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
        at saved input ⊢
      omega
    · exact Nat.le_add_right _ _
    · change (encScopedPort q).length + 2 ≤ (ef (.inr (.inr q), z)).length at request
      cases h : resolvedChild q rest.1 with
      | none =>
        simp only [pushScope, h, Option.elim_none, measure, emptyLength, Nat.mul_zero]
        omega
      | some child =>
        have shape := resolvedChild_length h
        have portFits : (encPortScope (child.1, child.2.2)).length ≤
            (encScopedEntry child).length := by
          simp only [encPortScope, encScopedEntry, encChildEntry, length_encPair]
          omega
        have size := (hC (child.1, child.2.2)).trans
          (Nat.mul_le_mul_left C (Nat.add_le_add_right portFits 1))
        change (el (scopeFrames P layout child.1 child.2.2)).length ≤ _ at size
        have leEntry : (encChildEntry child.2).length ≤ (encScopedEntry child).length :=
          length_le_encPair_right encBool encChildEntry child
        have root : (eq (layout.scopedEntry child.2)).length ≤
            D * ((encScopedEntry child).length + 1) :=
          (hD child.2).trans (Nat.mul_le_mul_left D (Nat.add_le_add_right leEntry 1))
        have expansion : (el ((layout.scopedEntry child.2, none) ::
            (scopeFrames P layout child.1 child.2.2 ++ rest.2))).length ≤
            (el rest.2).length + credit * ((encScopedEntry child).length + 1) := by
          rw [consLength, show el (scopeFrames P layout child.1 child.2.2 ++ rest.2) =
            el (scopeFrames P layout child.1 child.2.2) ++ el rest.2 from encList_append _ _ _,
            List.length_append]
          have padding := Nat.le_mul_of_pos_right 4
            (Nat.succ_pos (encScopedEntry child).length)
          simp only [credit, Nat.add_mul, Nat.mul_assoc]
          omega
        have rootAllowance : credit * ((encScopedEntry child).length + 1) ≤
            (8 * credit) * ((ef (.inr (.inr q), z)).length + 1) +
              credit * (encReplayClock rest.1).length := by
          have fit : (encScopedEntry child).length + 1 ≤
              8 * ((ef (.inr (.inr q), z)).length + 1) + (encReplayClock rest.1).length := by
            omega
          simpa only [Nat.mul_add credit (8 * ((ef (.inr (.inr q), z)).length + 1)),
            ← Nat.mul_assoc, Nat.mul_comm credit 8] using Nat.mul_le_mul_left credit fit
        have scale : 8 * credit ≤ growth := by dsimp only [growth]; omega
        have input := Nat.mul_le_mul_right ((ef (.inr (.inr q), z)).length + 1) scale
        simp only [pushScope, h, Option.elim_some, scopedTrace, measure, emptyLength, Nat.mul_zero]
        omega
  refine budget_foldr_of_measure hstep measure hsize hgrow (budget_id (.refl _))
    (budget_const (none, [])) ?_
  exact .const _ _

private def fallbackRequest : Call Q → Option (Q)
  | .inl r => if layout.intercept r then some r else none
  | .inr _ => none

private theorem fallbackRequest_space :
    ComputableInSpace (fallbackRequest layout) (encCall eq)
      (encOption eq) fun r => (encCall eq r).length := by
  refine (sumElim (budget_ite layout.intercept_space
    (budget_optionSome (budget_id (.refl _))) (budget_const none))
    (budget_const (encIn := encSum encLocalCall encScopedPort) none)).of_enc_eq ?_
  rintro (r | r) <;> rfl

private def projectChild (q : ScopedPort) (waiting : ReplayState P) :
    Option (Q × List P.Frame) :=
  (resolvedChild q waiting.1).map fun child => scopedTrace P layout child waiting.2

private theorem projectChild_space :
    ComputableInSpace (fun x : ReplayState P × ScopedPort => projectChild P layout x.2 x.1)
      (encPair (encReplayState P) encScopedPort)
      (encOption (ProcSystem.encRequestStack eq (encOption P.encZ)))
      fun x => (encPair (encReplayState P) encScopedPort x).length := by
  let e := encReplayState P
  let el := encList P.encFrame
  let h := scopedTrace_space P layout
  refine (budget_comp_linear (optionElimSnd (budget_const none) (budget_optionSome h))
    (budget_prod (fst e encScopedPort).snd'
      (budget_comp_linear resolvedChild_space
        (budget_prod (snd e encScopedPort) (fst e encScopedPort).fst')))).of_enc_eq ?_
  rintro ⟨waiting, child⟩
  cases h : resolvedChild child waiting.1 <;> simp [projectChild, h]

private def fallbackTrace (waiting : List (Frame P layout)) : Option (Q × List P.Frame) :=
  (fallbackRequest layout (waiting.headD (.inr (.inl (.inl false)), none)).1).map
    (·, waitingFrames P layout waiting.tail)

private theorem fallbackTrace_space :
    let enc := encList (encPair (encCall eq) (encSaved P layout))
    ComputableInSpace (fallbackTrace P layout) enc
      (encOption (ProcSystem.encRequestStack eq (encOption P.encZ)))
      fun x => (enc x).length := by
  let ef := encPair (encCall eq) (encSaved P layout)
  let el := encList ef
  let out := encList P.encFrame
  have waiting := budget_id (enc := el) (.refl _)
  have first := budget_comp_linear (fallbackRequest_space layout)
    (budget_headD (.inr (.inl (.inl false)), none) waiting).fst'
  have tail := budget_comp_linear (replayWaiting_space P layout).snd' (budget_tail waiting)
  refine (budget_comp_linear
    (optionElimSnd (encE := encOption (encPair eq out)) (budget_const none)
      (budget_optionSome (budget_prod (snd out eq) (fst out eq))))
    (budget_prod tail first)).of_enc_eq ?_
  intro waiting
  unfold fallbackTrace
  cases fallbackRequest layout (waiting.headD (.inr (.inl (.inl false)), none)).1 <;> rfl

private def ownedCopy (waiting : List (Frame P layout)) : Option (Q × List P.Frame) :=
  if isCopyEntry (waiting.headD (.inr (.inl (.inl false)), none)).1 then
    fallbackTrace P layout waiting.tail
  else none

private theorem ownedCopy_space :
    let enc := encList (encPair (encCall eq) (encSaved P layout))
    ComputableInSpace (ownedCopy P layout)
      enc (encOption (ProcSystem.encRequestStack eq (encOption P.encZ)))
      fun x => (enc x).length := by
  let enc := encList (encPair (encCall eq) (encSaved P layout))
  have waiting := budget_id (enc := enc) (.refl _)
  have head := budget_headD (.inr (.inl (.inl false)), none) waiting
  have owns := budget_comp_linear (isCopyEntry_space eq) head.fst'
  exact budget_ite owns (budget_comp_linear (fallbackTrace_space P layout) (budget_tail waiting))
    (budget_const none)

private def project : Call Q × List (Frame P layout) → Option (Q × List P.Frame)
  | (.inl q, waiting) => some (q, waitingFrames P layout waiting)
  | (.inr (.inl (.inl false)), waiting) => fallbackTrace P layout waiting
  | (.inr (.inl (.inr (.inl .read))), waiting) => ownedCopy P layout waiting
  | (.inr (.inl _), _) => none
  | (.inr (.inr q), waiting) => projectChild P layout q (replayWaiting P layout waiting)

private theorem project_space :
    ComputableInSpace (project P layout) (encTrace P layout)
      (encOption (ProcSystem.encRequestStack eq (encOption P.encZ)))
      fun x => (encTrace P layout x).length := by
  let el := encList (encPair (encCall eq) (encSaved P layout))
  let ea := encFinite CopyParentRead.Request
  have replay := replayWaiting_space P layout
  have ordinary := budget_optionSome
    (budget_prod (snd el eq) (budget_comp_linear replay.snd' (fst el eq)))
  have backup := budget_comp_linear (fallbackTrace_space P layout) (fst el encBool)
  have selected := budget_comp_linear (projectChild_space P layout)
    (budget_prod (budget_comp_linear replay (fst el encScopedPort)) (snd el encScopedPort))
  let read : CopyParentRead.Request → Bool
    | .read => true
    | _ => false
  have copies := budget_ite (budget_comp_linear (of_finite read) (snd el ea))
    (budget_comp_linear (ownedCopy_space P layout) (fst el ea)) (budget_const none)
  have localEntry := sumElimSnd
    (budget_ite (snd el encBool) (budget_const none) backup)
    (sumElimSnd copies (budget_const none (encIn := encPair el encBool)))
  refine (budget_comp_linear (sumElimSnd ordinary (sumElimSnd localEntry selected))
    (budget_prod (snd (encCall eq) el) (fst (encCall eq) el))).of_enc_eq ?_
  rintro ⟨(r | ((u | (action | primary)) | q)), waiting⟩
  · rfl
  · cases u <;> rfl
  · cases action <;> rfl
  · rfl
  · rfl

private def operandDispatch : Call Q → Bool
  | .inl q => !(P.kind q).isSome
  | .inr _ => false

private theorem operandDispatch_space :
    ComputableInSpace (operandDispatch P) (encCall eq) encBool
      fun q => (encCall eq q).length := by
  refine (sumElim (budget_boolNot (budget_optionIsSome P.kind_space))
    (budget_const false)).of_enc_eq ?_
  rintro (q | other) <;> rfl

variable (p : EstimatorParams) (rounds l N rate : ℕ)
  (arithmetic : Par → Parameters m K)
  (hArithmetic : ComputableInSpace arithmetic ep (ContributionStack.encParameters m K)
    fun args => (ep args).length)

/-- Read the live cursor and write a checked copy move on a shared evaluator.
The reply operation can preserve any auxiliary registers carried by the state. -/
structure CopyMotion (es : S ↪ List Bool) (eb : B ↪ List Bool) where
  /-- Read the current cursor. -/
  cursor : S → ℕ
  /-- Return the move reply and update the live cursor. -/
  reply : S × (Bool × ℕ) → B × S
  /-- The cursor read uses linear workspace. -/
  cursor_space : ComputableInSpace cursor es encNat fun s => (es s).length
  /-- The reply and cursor write use linear workspace. -/
  reply_space : ComputableInSpace reply (encPair es encCopyMove) (encPair eb es)
    fun x => (encPair es encCopyMove x).length

private def copyDirection : Call Q → Option Bool
  | .inr (.inl (.inr (.inl .enter))) => some false
  | .inr (.inl (.inr (.inl .restore))) => some true
  | _ => none

private theorem copyDirection_space :
    ComputableInSpace (copyDirection (Q := Q)) (encCall eq) (encOption encBool)
      fun q => (encCall eq q).length := by
  let direction : CopyParentRead.Request → Option Bool
    | .enter => some false
    | .restore => some true
    | .read => none
  refine (sumElim (encE := encOption encBool) (budget_const none) (sumElim
    (sumElim (budget_const none) (sumElim (of_finite direction) (budget_const none)))
    (budget_const none))).of_enc_eq ?_
  rintro (_ | ((_ | (action | _)) | _))
  · rfl
  · rfl
  · cases action <;> rfl
  · rfl
  · rfl

private def motionLeaf (motion : CopyMotion es eb)
    (x : ((Call Q × List (Frame P layout)) × S) × α) : B × S :=
  let ((trace, s), a) := x
  ((copyDirection trace.1).bind fun restore =>
    (ownedCopy P layout trace.2).map fun owner =>
      motion.reply (s, (arithmetic (P.par (owner, a))).copyValueMove
        p rounds l N rate restore (motion.cursor s))).getD (layout.zero, s)

include hArithmetic in
private theorem motionLeaf_space (motion : CopyMotion es eb) :
    let regs := encPair (encTrace P layout) es
    ComputableInSpace (motionLeaf P layout p rounds l N rate arithmetic motion)
      (encPair regs ea) (encPair eb es)
      fun x => (regs x.1).length + (ea x.2).length.log2 := by
  let regs := encPair (encTrace P layout) es
  let V (x : _ × α) := (regs x.1).length + (ea x.2).length.log2
  have cover : CoversContext regs ea V := .refl _
  have input : (fun x : _ × α => (ea x.2).length.log2) ≼ V :=
    .of_le fun _ => Nat.le_add_left _ _
  have live := budget_registers cover
  have owner := budget_comp_linear (ownedCopy_space P layout) live.fst'.snd'
  have direction := budget_comp_linear copyDirection_space live.fst'.fst'
  have projected := budget_optionGetD ((layout.idle, []) : Q × List P.Frame) owner
  have args := budget_let (S := fun a => (ea a).length.log2) projected P.par_space cover input
  have cursor := budget_comp_linear motion.cursor_space live.snd'
  have move := budget_copyValueMove p rounds l N rate
    (budget_comp_linear hArithmetic args) (budget_optionGetD false direction) cursor
  have reply := budget_comp_linear motion.reply_space (budget_prod live.snd' move)
  have ready := budget_boolAnd (budget_optionIsSome direction) (budget_optionIsSome owner)
  refine (budget_ite ready reply
    (budget_prod (budget_const layout.zero) live.snd')).of_enc_eq ?_
  rintro ⟨⟨trace, s⟩, a⟩
  cases h : copyDirection trace.1 <;> cases o : ownedCopy P layout trace.2 <;>
    simp [motionLeaf, h, o]

private def copyRootDecision (p : EstimatorParams) (rounds l N rate : ℕ)
    (arithmetic : Par → Parameters m K) (args : Par) : Decision :=
  some (((arithmetic args).copyValueRead p rounds l N rate).map fun q =>
    .inl (.inr (decide (q.symbol = 0))))

private theorem copyRootDecision_space (p : EstimatorParams) (rounds l N rate : ℕ)
    {arithmetic : Par → Parameters m K}
    (h : ComputableInSpace arithmetic ep (ContributionStack.encParameters m K)
      fun args => (ep args).length) :
    ComputableInSpace (copyRootDecision p rounds l N rate arithmetic) ep
      encDecision fun args => (ep args).length := by
  let addr := encCopyValueRead m
  let symbol := encCopyValueRead_symbol_budget m (budget_id (enc := addr) (.refl _))
  have primary := budget_finite (encC := encBool) (fun i : Fin (m + 1) => decide (i = 0)) symbol
  have root := budget_optionSome
    (budget_sumInl (encC := encSinglePortOperand) (budget_sumInr (encB := encUnit) primary))
  have selected := budget_comp_linear (Parameters.copyValueRead_inSpace p m K rounds l N rate) h
  refine (budget_optionSome (budget_comp_linear
    (optionElim (encE := encOption encTarget) none root) selected)).of_enc_eq ?_
  intro args
  cases hread : (arithmetic args).copyValueRead p rounds l N rate <;>
    simp [copyRootDecision, hread]

/-- Intercept a live value operand on a request-replaying evaluator. Single-port
children start under the replayed descriptor scope. An enabled copy sends a
tagged parent entry, whose movement leaves use the supplied cursor layout.
The original leaf handles fallback. Enable copy dispatch after installing its
parent controller and weighted read. -/
noncomputable def dispatchSystem (P : ProcSystem ea ep eq eb es) (layout : Layout eq eb K)
    (p : EstimatorParams) (rounds l N rate : ℕ) (arithmetic : Par → Parameters m K)
    (hArithmetic : ComputableInSpace arithmetic ep (ContributionStack.encParameters m K)
      fun args => (ep args).length) (copyEnabled : Bool := false)
    (motion : Option (CopyMotion es eb) := none) :
    ProcSystem ea (encParameters ep) (encCall eq) eb es where
  κ := P.κ ⊕ Unit
  finite := let _ := P.finite; inferInstance
  kind := kind P layout
  proc := controller P layout
  par := fun (trace, a) =>
    let projected := project P layout trace
    let args := P.par (projected.getD (layout.idle, []), a)
    let decision := if projected.isSome then
        if isCopyRead trace.1 then copyRootDecision p rounds l N rate arithmetic args
        else if operandDispatch P trace.1 then
          dispatch p rounds l N rate copyEnabled arithmetic args
        else none
      else some none
    (args, decision)
  leaf := fun x@((trace, s), a) =>
    match trace.1, motion with
    | .inr (.inl (.inr (.inl .enter))), some action
    | .inr (.inl (.inr (.inl .restore))), some action =>
      motionLeaf P layout p rounds l N rate arithmetic action x
    | .inr (.inl (.inr (.inl _))), _ => (layout.zero, s)
    | _, _ =>
      (project P layout trace).elim (layout.zero, s) fun projected => P.leaf ((projected, s), a)
  kind_space := kind_space P layout
  par_space := by
    let enc := encTrace P layout
    let V (x : _ × α) := (enc x.1).length + (ea x.2).length.log2
    have cover : CoversContext enc ea V := .refl _
    have input : (fun x : _ × α => (ea x.2).length.log2) ≼ V :=
      .of_le fun _ => Nat.le_add_left _ _
    have trace := budget_comp_linear (project_space P layout) (budget_registers cover)
    have projected := budget_optionGetD ((layout.idle, []) : Q × List P.Frame) trace
    have args := budget_let (S := fun a => (ea a).length.log2) projected P.par_space cover input
    let run := budget_comp_linear (operandDispatch_space P) (budget_registers cover).fst'
    let decide := budget_comp_linear (dispatch_space p rounds l N rate copyEnabled hArithmetic) args
    let read := budget_comp_linear (isCopyRead_space eq) (budget_registers cover).fst'
    let root := budget_comp_linear (copyRootDecision_space p rounds l N rate hArithmetic) args
    let choice := budget_ite (budget_optionIsSome trace)
      (budget_ite read root (budget_ite run decide (budget_const none)))
      (budget_const (some none))
    refine (budget_prod args choice).of_enc_eq ?_
    rintro ⟨trace, a⟩
    cases h : project P layout trace <;> simp [h]
  leaf_space := by
    let enc := encPair (encTrace P layout) es
    let V (x : _ × α) := (enc x.1).length + (ea x.2).length.log2
    have cover : CoversContext enc ea V := .refl _
    have input : (fun x : _ × α => (ea x.2).length.log2) ≼ V :=
      .of_le fun _ => Nat.le_add_left _ _
    have regs := budget_registers cover
    have trace := budget_comp_linear (project_space P layout) regs.fst'
    have args := budget_prod (budget_optionGetD ((layout.idle, []) : Q × List P.Frame) trace)
      regs.snd'
    have leaf := budget_let (S := fun a => (ea a).length.log2) args P.leaf_space cover input
    let zero := budget_prod (budget_const (encB := eb) layout.zero) regs.snd'
    let ordinary := budget_ite (budget_optionIsSome trace) leaf zero
    let tag := regs.fst'.fst'
    have isAction : ComputableInSpace (fun q : Call Q => match q with
        | .inr (.inl (.inr (.inl _))) => true
        | _ => false) (encCall eq) encBool fun x => (encCall eq x).length := by
      refine (sumElim (encE := encBool) (budget_const false)
        (sumElim (sumElim (budget_const false) (sumElim (budget_const true)
          (budget_const false))) (budget_const false))).of_enc_eq ?_
      rintro (_ | ((_ | (_ | _)) | _)) <;> rfl
    have active := budget_comp_linear isAction tag
    have read := budget_comp_linear (isCopyRead_space eq) tag
    cases motion with
    | none =>
      refine (budget_ite active zero ordinary).of_enc_eq ?_
      rintro ⟨⟨⟨(q | ((entry | (action | primary)) | port)), waiting⟩, s⟩, a⟩
      all_goals cases h : project P layout _ <;> simp [h]
    | some motion =>
      have move := motionLeaf_space P layout p rounds l N rate arithmetic hArithmetic motion
      refine (budget_ite active (budget_ite read zero move) ordinary).of_enc_eq ?_
      rintro ⟨⟨⟨(q | ((entry | (action | primary)) | port)), waiting⟩, s⟩, a⟩
      all_goals first
      | cases action <;> rfl
      | cases h : project P layout _ <;> simp [h]

local notation "sys" => dispatchSystem P layout p rounds l N rate arithmetic hArithmetic

/-- The tag of the value operand dispatcher. -/
def operandKind (copyEnabled : Bool := false) (motion : Option (CopyMotion es eb) := none) :
    (dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).κ := by
  change P.κ ⊕ Unit
  exact Sum.inr ()

local notation "operandTag" => operandKind P layout p rounds l N rate arithmetic hArithmetic

/-- Project the request history, expanding each suspended numeric child scope
and replaying ordinary requests with empty local states. -/
def ordinaryWaiting {copyEnabled : Bool} {motion : Option (CopyMotion es eb)}
    (waiting : List
      (dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).Frame) :
    List P.Frame :=
  waitingFrames P layout waiting

local notation "older" => ordinaryWaiting P layout p rounds l N rate arithmetic hArithmetic

section OrdinaryCalls

variable (copyEnabled : Bool) (motion : Option (CopyMotion es eb))

local notation "target" =>
  dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion

private def hostTag : P.κ ↪ (target).κ :=
  ⟨Sum.inl, Sum.inl_injective⟩

/-- Embed a native controller frame in the value-operand dispatcher. -/
def hostFrame : P.Frame → (target).Frame :=
  P.forwardFrame (target) Sum.inl (hostTag P layout p rounds l N rate arithmetic hArithmetic
    copyEnabled motion) (fun _ z => z)

local notation "liftHost" =>
  hostFrame P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion

local notation "hostCharge" => (2 * Nat.card (ProcSystem.κ target) + 3)

private theorem hostFrame_charge (f : P.Frame) :
    ((target).encFrame (liftHost f)).length + 1 ≤ hostCharge * ((P.encFrame f).length + 1) :=
  P.forwardFrame_charge (target) Sum.inl
    (hostTag P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion)
    (fun _ z => z) 1 (fun _ => le_rfl) (fun _ _ => le_rfl) f

private theorem host_push (f : P.Frame) (waiting : List (target).Frame) :
    waitingFrames P layout (liftHost f :: waiting) =
        (f.1, none) :: waitingFrames P layout waiting :=
  rfl

private theorem host_proc_body (a : α) (source : List P.Frame)
    (waiting : List (target).Frame)
    (hpar : ∀ q, P.par ((q, waitingFrames P layout waiting), a) = P.par ((q, source), a))
    (q : Q) (k : P.κ) (selected : P.kind q = some k)
    (z : Option (Σ k, (P.proc k).Z)) (reply : Option B) (s : S) :
    (target).body ((((liftHost (q, z), reply), waiting), s), a) =
      (P.body (((((q, z), reply), source), s), a)).map
        (Sum.map (Prod.map liftHost liftHost) id) id := by
  apply P.body_forward_proc (target) Sum.inl
    (hostTag P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion)
    (fun _ z => z) a source waiting q k selected
  · change kind P layout (.inl q) = some (Sum.inl k)
    simp [kind, selected]
  · intro saved returned
    have args : (target).par ((.inl q, waiting), a) = (P.par ((q, source), a), none) := by
      change (P.par ((q, waitingFrames P layout waiting), a),
        if isCopyRead (.inl q : Call Q) then
          copyRootDecision p rounds l N rate arithmetic
              (P.par ((q, waitingFrames P layout waiting), a))
        else if operandDispatch P (.inl q) then
          dispatch p rounds l N rate copyEnabled arithmetic
              (P.par ((q, waitingFrames P layout waiting), a))
        else none) = _
      simp [isCopyRead, operandDispatch, selected, hpar]
    rw [args]
    change (controller P layout (.inl k)).again (P.par ((q, source), a), none)
      (saved.map id) returned = _
    cases saved <;> rfl

/-- The dispatcher forwards native procedures and unhandled leaves. The
ordinary projection still expands suspended descriptor scopes for their callers. -/
noncomputable def dispatchForwarding : P.Forwarding (target) where
  request := Sum.inl
  frame := liftHost
  frame_request _ := rfl
  waiting := older
  waiting_erase waiting := by
    change waitingFrames P layout (waiting.map fun f => (f.1, none)) = _
    simp only [waitingFrames, replayWaiting, List.foldr_map]
    rfl
  push := host_push P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion
  admits q := P.kind q ≠ none ∨ layout.intercept q = false
  step a waiting := by
    rintro ⟨⟨q, saved⟩, reply⟩ s allowed
    cases hk : P.kind q with
    | some k =>
      exact host_proc_body P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion
        a (waitingFrames P layout waiting) waiting (fun _ => rfl) q k hk saved reply s
    | none =>
      have gate := allowed.resolve_left (by change ¬ P.kind q ≠ none; simpa only [not_not] using hk)
      have selected : (target).kind (.inl q) = none := by
        change kind P layout (.inl q) = none
        simp [kind, hk, gate]
      change (target).body (((((.inl q, (liftHost (q, saved)).2), reply), waiting), s), a) = _
      rw [(target).body_leaf_of_kind selected, P.body_leaf_of_kind hk]
      rfl
  factor := hostCharge
  charge := hostFrame_charge P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion

end OrdinaryCalls

/-- Recover the original operand and its ordinary history from a copy action. -/
def copyOwner (waiting : List (sys).Frame) : Option (Q × List P.Frame) :=
  ownedCopy P layout waiting

/-- Recover the numbered copy operand below a weighted read or motion action.
Its original copy symbol, lower row and digit place are all recomputed. -/
noncomputable def copyReadOwner (waiting : List (sys).Frame) (a : α) : Option (CopyValueRead m) :=
  (ownedCopy P layout waiting).bind fun owner =>
    (arithmetic (P.par (owner, a))).copyValueRead p rounds l N rate

/-- The scored dispatcher can recover all weighted-read inputs from the
waiting copy frame and read-only input in linear workspace. -/
theorem copyReadOwner_space :
    let _ := (sys).finite
    let enc := encList (sys).encFrame
    ComputableInSpace (fun x : List (sys).Frame × α =>
      copyReadOwner P layout p rounds l N rate arithmetic hArithmetic x.1 x.2)
      (encPair enc ea) (encOption (encCopyValueRead m))
      fun x => (enc x.1).length + (ea x.2).length.log2 := by
  let _ := (sys).finite
  let enc := encList (sys).encFrame
  let V (x : List (sys).Frame × α) := (enc x.1).length + (ea x.2).length.log2
  have cover : CoversContext enc ea V := .refl _
  have input : (fun x : List (sys).Frame × α => (ea x.2).length.log2) ≼ V :=
    .of_le fun _ => Nat.le_add_left _ _
  have owner := budget_comp_linear (ownedCopy_space P layout) (budget_registers cover)
  have projected := budget_optionGetD ((layout.idle, []) : Q × List P.Frame) owner
  have args := budget_let (S := fun a => (ea a).length.log2) projected P.par_space cover input
  have read := budget_comp_linear (Parameters.copyValueRead_inSpace p m K rounds l N rate)
    (budget_comp_linear hArithmetic args)
  refine (budget_ite (budget_optionIsSome owner) read (budget_const none)).of_enc_eq ?_
  rintro ⟨waiting, a⟩
  cases h : ownedCopy P layout waiting <;> simp [copyReadOwner, h]

/-- Recover a numeric root's original copy operand under the waiting read
selector. A root without that selector has no owner. -/
noncomputable def copyNumericOwner {copyEnabled : Bool} {motion : Option (CopyMotion es eb)}
    (waiting : List
      (dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).Frame)
    (a : α) :
    Option (CopyValueRead m) :=
  if isCopyRead (waiting.headD (.inr (.inl (.inl false)), none)).1 then
    copyReadOwner P layout p rounds l N rate arithmetic hArithmetic waiting.tail a
  else none

/-- Root ownership is replayable in linear workspace. The selector and its
caller stay on the shared stack during reconstruction. -/
theorem copyNumericOwner_space :
    let _ := (sys).finite
    let enc := encList (sys).encFrame
    ComputableInSpace (fun x : List (sys).Frame × α =>
      copyNumericOwner P layout p rounds l N rate arithmetic hArithmetic
        (copyEnabled := false) (motion := none) x.1 x.2)
      (encPair enc ea) (encOption (encCopyValueRead m))
      fun x => (enc x.1).length + (ea x.2).length.log2 := by
  let _ := (sys).finite
  let enc := encList (sys).encFrame
  let V (x : List (sys).Frame × α) := (enc x.1).length + (ea x.2).length.log2
  have cover : CoversContext enc ea V := .refl _
  have input : (fun x : List (sys).Frame × α => (ea x.2).length.log2) ≼ V :=
    .of_le fun _ => Nat.le_add_left _ _
  have waiting := budget_registers cover
  have head := budget_headD (.inr (.inl (.inl false)), none) waiting
  have valid := budget_comp_linear (isCopyRead_space eq) head.fst'
  have replay := budget_let (S := fun a => (ea a).length.log2) (budget_tail waiting)
    (copyReadOwner_space P layout p rounds l N rate arithmetic hArithmetic) cover input
  exact budget_ite valid replay (budget_const none)

/-- For one copy weight expression, frame the selected lower row before the
numeric context, including its unary cap and binary digit places. -/
abbrev encCopyReadRegisters (m : ℕ) (primary : Bool) (rounds : ℕ) :=
  encPair (encRowCallData (m := m)) (encScheduleContext (copyWeightedExpr primary rounds))

/-- Replay the weighted read of an owned copy operand. A mismatched source
symbol or insufficient cap rejects the root. Numeric descendants recover their
places from the tagged requests under that root. -/
noncomputable def copyReadReplay (primary : Bool) (rounds cap : ℕ)
    (owner : Option (CopyValueRead m))
    (trail : List (Option (copyWeightedExpr primary rounds).RelativeOperandCall)) :
    Option (RowCallData m × (copyWeightedExpr primary rounds).ScheduleContext) :=
  let e := copyWeightedExpr primary rounds
  owner.bind fun q =>
    if decide (q.symbol = 0) = primary ∧ q.place + e.height * gapBound e ≤ cap then
      some (q.child, (ScheduleContext.root e cap q.place).replayTagged trail)
    else none

/-- A matching copy owner initializes the scheduler with the selected row. -/
theorem copyReadReplay_root (primary : Bool) (rounds cap : ℕ) (owner : CopyValueRead m)
    (role : decide (owner.symbol = 0) = primary)
    (room : owner.place + (copyWeightedExpr primary rounds).height *
      gapBound (copyWeightedExpr primary rounds) ≤ cap) :
    copyReadReplay primary rounds cap (some owner) [] =
      some (owner.child,
        ScheduleContext.root (copyWeightedExpr primary rounds) cap owner.place) := by
  simp [copyReadReplay, role, room, ScheduleContext.replayTagged_nil]

/-- A relative call advances the configured copy context with its row fixed. -/
theorem copyReadReplay_cons (primary : Bool) (rounds cap : ℕ)
    (owner : Option (CopyValueRead m))
    (trail : List (Option (copyWeightedExpr primary rounds).RelativeOperandCall))
    (r : Option (copyWeightedExpr primary rounds).RelativeOperandCall)
    {row : RowCallData m} {ctx : (copyWeightedExpr primary rounds).ScheduleContext}
    (configured : copyReadReplay primary rounds cap owner trail = some (row, ctx)) :
    copyReadReplay primary rounds cap owner (r :: trail) = some (row, ctx.stepTagged r) := by
  cases owner with
  | none => simp [copyReadReplay] at configured
  | some owner =>
    unfold copyReadReplay at configured ⊢
    simp only [Option.bind_some] at configured ⊢
    split at configured <;> rename_i admitted
    · rw [ite_eq_left admitted]
      obtain ⟨rfl, rfl⟩ := Option.some.inj configured
      rw [ScheduleContext.replayTagged_cons]
    · contradiction

/-- The selected copy row and its weighted schedule replay within the caller's
workspace. The cap comes from the input or another already bounded register. -/
theorem budget_copyReadReplay (primary : Bool) (rounds : ℕ)
    {γ : Type} {enc : γ ↪ List Bool} {V : γ → ℕ}
    {owner : γ → Option (CopyValueRead m)} {cap : γ → ℕ}
    {trail : γ → List (Option (copyWeightedExpr primary rounds).RelativeOperandCall)}
    (howner : ComputableInSpace owner enc (encOption (encCopyValueRead m)) V)
    (hcap : ComputableInSpace cap enc encUnary V)
    (htrail : ComputableInSpace trail enc
      (encList (encRelativeScheduledRequest (copyWeightedExpr primary rounds))) V) :
    ComputableInSpace (fun x => copyReadReplay primary rounds (cap x) (owner x) (trail x))
      enc (encOption (encCopyReadRegisters m primary rounds)) V := by
  let e := copyWeightedExpr primary rounds
  let ep := encPair encUnary (encList (encRelativeScheduledRequest e))
  let ea := encCopyValueRead m
  let eb := encOption (encCopyReadRegisters m primary rounds)
  let address := snd ep ea
  let place := encCopyValueRead_place_budget m address
  let symbol := encCopyValueRead_symbol_budget m address
  let bound := (fst ep ea).fst'
  have roles := budget_comp_linear (of_finite (encB := encBool) (fun i : Fin (m + 1) =>
    decide (i = 0) == primary)) symbol
  have room := budget_natLe (budget_natAdd place (budget_const (e.height * gapBound e)))
    (budget_unaryToNat bound)
  have init := ScheduleContext.budget_root e bound (budget_natMin place (budget_unaryToNat bound))
  have replay := ScheduleContext.budget_replayTagged e init (fst ep ea).snd'
    (fun _ => min_le_right _ _) (fun _ => Nat.zero_le _)
  have selected := budget_optionSome
    (budget_prod (encCopyValueRead_child_budget m address) replay)
  have choice := optionElimSnd (budget_const (encIn := ep) (encB := eb) none)
    (budget_ite (budget_boolAnd roles room) selected (budget_const none))
  refine (budget_comp_linear choice (budget_prod (budget_prod hcap htrail) howner)).of_enc_eq ?_
  intro x
  cases h : owner x with
  | none => simp [copyReadReplay, eb]
  | some q =>
    by_cases role : decide (q.symbol = 0) = primary
    · by_cases fits : q.place + e.height * gapBound e ≤ cap x
      · have placeFit : q.place ≤ cap x := (Nat.le_add_right ..).trans fits
        simp [copyReadReplay, role, fits, min_eq_left placeFit, e, eb]
      · simp [copyReadReplay, role, fits, e, eb]
    · simp [copyReadReplay, role, eb]

/-- Recover the lower row or source-detector request and its binary digit
place from a replayed leaf. A malformed trace or internal node has no leaf. -/
noncomputable def copyReadLeaf (primary : Bool) (rounds : ℕ)
    (state : Option (RowCallData m × (copyWeightedExpr primary rounds).ScheduleContext)) :
    Option ((RowCallData m ⊕ ℕ) × ℕ) :=
  state.bind fun (row, ctx) =>
    (ctx.node.bind fun node => node.val.leaf?).map fun input =>
      (input.lowerAddress row, ctx.place)

/-- Frame the lower row or source-detector call before its binary digit place. -/
abbrev encCopyReadAddress (m : ℕ) :=
  encPair (encSum (encRowCallData (m := m)) encNat) encNat

/-- An empty request or the framed lower read address. -/
abbrev encCopyReadLeaf (m : ℕ) := encOption (encCopyReadAddress m)

/-- Select the lower evaluator and its place within the weighted read's
register budget. -/
theorem copyReadLeaf_space (m : ℕ) (primary : Bool) (rounds : ℕ) :
    ComputableInSpace (copyReadLeaf (m := m) primary rounds)
      (encOption (encCopyReadRegisters m primary rounds)) (encCopyReadLeaf m)
      fun x => (encOption (encCopyReadRegisters m primary rounds) x).length := by
  let e := copyWeightedExpr primary rounds
  let er := encRowCallData (m := m)
  let ec := encScheduleContext e
  let eb := encCopyReadLeaf m
  let el := encSum er encNat
  let en := encFinite e.ScheduledNode
  let ep := encPair er encNat
  have context := snd er ec
  have row := fst er ec
  have root := encScheduleContext_node_budget e context
  have place := encScheduleContext_place_budget e context
  have args := budget_prod (budget_prod row place) root
  have rowArg := (fst ep en).fst'
  have placeArg := (fst ep en).snd'
  have call := budget_copyWeightedLeafAddress primary rounds rowArg (snd ep en)
  have attach := optionElimSnd (budget_const (encIn := encNat) (encB := eb) none)
    (budget_optionSome (budget_prod (snd encNat el) (fst encNat el)))
  have leaf := budget_comp_linear attach (budget_prod placeArg call)
  have pick := optionElimSnd (budget_const (encIn := ep) (encB := eb) none) leaf
  have read := budget_comp_linear pick args
  refine (optionElim (encE := eb) none read).of_enc_eq ?_
  rintro (_ | ⟨row, ctx⟩)
  · rfl
  · cases h : ctx.node with
    | none => simp [copyReadLeaf, h, eb]
    | some n => cases hn : n.val.leaf? <;> simp [copyReadLeaf, h, hn, eb]

/-- Recover the active copy variant's numeric registers from the original owner
and the tagged requests since its root. -/
noncomputable def copyReadConfigure (primary : Bool) (cap : α → ℕ)
    (x : (List (sys).Frame ×
      List (Option (copyWeightedExpr primary rounds).RelativeOperandCall)) × α) :
    Option (RowCallData m × (copyWeightedExpr primary rounds).ScheduleContext) :=
  let ((frames, calls), input) := x
  copyReadReplay primary rounds (cap input)
    (copyNumericOwner P layout p rounds l N rate arithmetic hArithmetic
      (copyEnabled := false) (motion := none) frames input) calls

/-- The arithmetic configuration fits the host's register budget. Its cap
comes from the read-only input. -/
theorem copyReadConfigure_space (primary : Bool) (cap : α → ℕ)
    (capSpace : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2) :
    let _ := (sys).finite
    let enc := encPair (encList (sys).encFrame)
      (encList (encRelativeScheduledRequest (copyWeightedExpr primary rounds)))
    ComputableInSpace
      (copyReadConfigure P layout p rounds l N rate arithmetic hArithmetic primary cap)
      (encPair enc ea) (encOption (encCopyReadRegisters m primary rounds))
      fun x => (enc x.1).length + (ea x.2).length.log2 := by
  let _ := (sys).finite
  let enc := encPair (encList (sys).encFrame)
    (encList (encRelativeScheduledRequest (copyWeightedExpr primary rounds)))
  let V (x : _ × α) := (enc x.1).length + (ea x.2).length.log2
  have cover : CoversContext enc ea V := .refl _
  have input : (fun x : _ × α => (ea x.2).length.log2) ≼ V :=
    .of_le fun _ => Nat.le_add_left _ _
  have saved := budget_registers cover
  have owner := budget_let (S := fun a => (ea a).length.log2) saved.fst'
    (copyNumericOwner_space P layout p rounds l N rate arithmetic hArithmetic) cover input
  exact budget_copyReadReplay primary rounds owner (budget_ofInput capSpace cover input) saved.snd'

namespace CopySchedule

/-- Keep host requests on the left and relative numeric requests on the right.
The ordinary host tag starts the root. An absent relative request is idle. -/
abbrev encRequest {Q : Type} (eq : Q ↪ List Bool) (primary : Bool) (rounds : ℕ) :=
  encSum eq (encRelativeScheduledRequest (copyWeightedExpr primary rounds))

variable {α Par Q B S : Type} {ea : α ↪ List Bool} {ep : Par ↪ List Bool}
  {eq : Q ↪ List Bool} {eb : B ↪ List Bool} {es : S ↪ List Bool} {m : ℕ}

variable (primary : Bool) (rounds : ℕ)

local notation "expr" => copyWeightedExpr primary rounds
local notation "Req" => Q ⊕ Option (NumExpr.RelativeOperandCall (copyWeightedExpr primary rounds))
local notation "er" => encRequest eq primary rounds
local notation "registers" => encOption (encCopyReadRegisters m primary rounds)

private def rootNode : (expr).ScheduledNode := ⟨.main expr, (expr).main_mem_nodes⟩

private def hostRequest : Req → Option Q := Sum.elim some (fun _ => none)

private theorem hostRequest_space :
    ComputableInSpace (hostRequest (Q := Q) primary rounds) er (encOption eq)
      fun q => (er q).length :=
  sumElim (budget_optionSome (budget_id (.refl _))) (budget_const none)

variable (entry : Q → Bool)
  (entrySpace : ComputableInSpace entry eq encBool fun q => (eq q).length)

private def prefixStep (q : Req) (trailReg : Bool × List (Option (expr).RelativeOperandCall)) :
    Bool × List (Option (expr).RelativeOperandCall) :=
  match q with
  | .inl q => (entry q, [])
  | .inr q => (trailReg.1, q :: trailReg.2)

private noncomputable abbrev encPrefix :=
  encPair encBool (encList (encRelativeScheduledRequest expr))

include entrySpace in
private theorem prefixStep_space :
    ComputableInSpace (fun x : (Bool × List (Option (expr).RelativeOperandCall)) × Req =>
      prefixStep primary rounds entry x.2 x.1) (encPair (encPrefix primary rounds) er)
      (encPrefix primary rounds) fun x => (encPair (encPrefix primary rounds) er x).length := by
  let ef := encPrefix primary rounds
  let en := encRelativeScheduledRequest expr
  have host := budget_prod (budget_comp_linear entrySpace (snd ef eq))
    (budget_const (encB := encList en) [])
  have num := budget_prod (fst ef en).fst' (budget_cons (snd ef en) (fst ef en).snd')
  refine (sumElimSnd host num).of_enc_eq ?_
  rintro ⟨_, (_ | _)⟩ <;> rfl

private def numericPrefix {Z : Type} (waiting : List (Req × Z)) :=
  waiting.foldr (fun f p => prefixStep primary rounds entry f.1 p) (false, [])

include entrySpace in
private theorem numericPrefix_space {Z : Type} (ez : Z ↪ List Bool) :
    ComputableInSpace (numericPrefix primary rounds entry (Z := Z))
      (encList (encPair er ez)) (encPrefix primary rounds)
      fun x => (encList (encPair er ez) x).length := by
  let ef := encPrefix primary rounds
  let eg := encPair er ez
  have hstep := budget_comp_linear (prefixStep_space primary rounds entry entrySpace)
    (budget_prod (fst ef eg) (snd ef eg).fst')
  refine budget_foldr (C := 2) hstep ?_ (budget_id (.refl _)) (budget_const (false, []))
  intro frame trailReg
  rcases frame with ⟨(q | q), z⟩
  · simp [prefixStep, eg, encPrefix]; omega
  · have size := length_le_encPair_left er ez (.inr q, z)
    simp only [encRequest, encSum_inr, List.length_cons] at size
    simp only [prefixStep, encPrefix, length_encPair, encList_cons, List.length_append,
      length_frame]
    simp only [eg, encRequest]
    omega

variable (P : ProcSystem ea ep eq eb es) (idle : Q)

private def hostTrace {Z : Type} (trace : Req × List (Req × Z)) : Q × List P.Frame :=
  ((hostRequest primary rounds trace.1).getD idle,
    trace.2.filterMap fun f => (hostRequest primary rounds f.1).map (fun q => (q, none)))

private theorem hostTrace_space {Z : Type} (ez : Z ↪ List Bool) :
    let _ := P.finite
    let enc := ProcSystem.encRequestStack er ez
    ComputableInSpace (hostTrace primary rounds P idle) enc
      (ProcSystem.encRequestStack eq (encOption P.encZ)) fun x => (enc x).length := by
  let _ := P.finite
  exact ProcSystem.projectRequests_space (hostRequest primary rounds) idle
    (none : Option (Σ k, (P.proc k).Z)) (hostRequest_space primary rounds)

-- A second schedule projects the first schedule's frames back to their
-- ordinary host requests before recovering its own copy owner.
private def hostWaiting {Z : Type} (waiting : List (Req × Z)) : List P.Frame :=
  (hostTrace primary rounds P idle (.inl idle, waiting)).2

private theorem hostWaiting_space {Z : Type} (ez : Z ↪ List Bool) :
    let _ := P.finite
    let enc := encList (encPair er ez)
    ComputableInSpace (hostWaiting primary rounds P idle) enc (encList P.encFrame)
      fun x => (enc x).length := by
  let _ := P.finite
  let enc := encList (encPair er ez)
  have trace := budget_comp_linear (hostTrace_space primary rounds P idle ez).snd'
    (budget_prod (budget_const (encIn := enc) (Sum.inl idle : Req)) (budget_id (.refl _)))
  exact trace.of_enc_eq fun _ => rfl

-- Boolean flag indicates that the numeric request has a matching root.
private def numericTrace {Z : Type} (trace : Req × List (Req × Z)) :
    Bool × (List P.Frame × List (Option (expr).RelativeOperandCall)) :=
  let host := (hostTrace primary rounds P idle trace).2
  match trace.1 with
  | .inl q => (entry q, host, [])
  | .inr q =>
    let p := numericPrefix primary rounds entry trace.2
    (p.1, host.tail, q :: p.2)

private noncomputable abbrev encNumericTrace :=
  encPair encBool (encPair (encList P.encFrame) (encList (encRelativeScheduledRequest expr)))

include entrySpace in
private theorem numericTrace_space {Z : Type} (ez : Z ↪ List Bool) :
    let _ := P.finite
    let enc := ProcSystem.encRequestStack er ez
    ComputableInSpace (numericTrace primary rounds entry P idle) enc
      (encNumericTrace primary rounds P) fun x => (enc x).length := by
  let _ := P.finite
  let enc := ProcSystem.encRequestStack er ez
  let en := encRelativeScheduledRequest expr
  let ef := encList P.encFrame
  let el := encList (encPair er ez)
  let info := encPair ef (encPrefix primary rounds)
  let trace := budget_id (enc := enc) (.refl _)
  let old := (hostTrace_space primary rounds P idle ez).snd'
  let trailReg := budget_comp_linear (numericPrefix_space primary rounds entry entrySpace ez)
    trace.snd'
  let common := budget_prod old trailReg
  let host := budget_prod (budget_comp_linear entrySpace (snd info eq))
    (budget_prod (fst info eq).fst' (budget_const (encB := encList en) []))
  let num := budget_prod (fst info en).snd'.fst'
    (budget_prod (budget_tail (fst info en).fst')
      (budget_cons (snd info en) (fst info en).snd'.snd'))
  refine (budget_comp_linear (sumElimSnd host num) (budget_prod common trace.fst')).of_enc_eq ?_
  rintro ⟨(_ | _), _⟩ <;> rfl

variable
  (decode : B → Option Dig)
  (decodeSpace : ComputableInSpace decode eb (encOption encDig) fun x => (eb x).length)
  (encode : Dig → B)
  (encodeSpace : ComputableInSpace encode encDig eb fun x => (encDig x).length)
  (lower : Par × ((RowCallData m ⊕ ℕ) × ℕ) → Q)
  (lowerSpace : ComputableInSpace lower
    (encPair ep (encCopyReadAddress m)) eq
    fun x => (encPair ep (encCopyReadAddress m) x).length)

/-- Frame the ordinary host parameters before the optional copy schedule registers. -/
abbrev encArgs (ep : Par ↪ List Bool) (m : ℕ) (primary : Bool) (rounds : ℕ) :=
  encPair ep (encOption (encCopyReadRegisters m primary rounds))

private def nodeArgs (x : Par × Option (RowCallData m × (expr).ScheduleContext)) :
    Bool × (expr).ScheduleContext :=
  (x.2.isSome, x.2.elim ⟨0, none, 0, 0⟩ Prod.snd)

private theorem nodeArgs_space :
    ComputableInSpace (nodeArgs (m := m) (Par := Par) primary rounds)
      (encArgs ep m primary rounds) (encPair encBool (encScheduleContext expr))
      fun x => (encArgs ep m primary rounds x).length := by
  let row := encRowCallData (m := m)
  let ctx := encScheduleContext expr
  let args := snd ep registers
  have context := optionElim (encE := ctx) ⟨0, none, 0, 0⟩ (snd row ctx)
  exact (budget_prod (budget_optionIsSome args) (budget_comp_linear context args)).of_enc_eq
    (by rintro ⟨_, _ | _⟩ <;> rfl)

private noncomputable def leafProc (n : (expr).ScheduledNode) :
    Proc (encArgs ep m primary rounds) er eb eb := by
  classical
  let leaf := copyReadLeaf (m := m) primary rounds
  let candidate := budget_comp_linear (copyReadLeaf_space m primary rounds) (snd ep registers)
  let select := optionElimSnd (encE := er) (budget_const (.inl idle))
    (budget_sumInl lowerSpace)
  have route : ComputableInSpace (fun x : Par × Option (RowCallData m × (expr).ScheduleContext) =>
      (leaf x.2).elim (.inl idle) (fun address => .inl (lower (x.1, address))))
      (encArgs ep m primary rounds) er
      fun x => (encArgs ep m primary rounds x).length :=
    budget_comp_linear select (budget_prod (fst ep registers) candidate)
  have node := encScheduleContext_node_budget expr
    (nodeArgs_space (m := m) (ep := ep) primary rounds).snd'
  have matchNode := budget_decideEq node
    (budget_const (encB := encOption (encFinite (expr).ScheduledNode)) (some n))
  exact (Proc.ask _ Prod.snd route (snd _ eb)).guard (encode zeroDig)
    (budget_boolAnd matchNode (budget_optionIsSome candidate))

private def controller (k : P.κ ⊕ (expr).ScheduledNode) :
    RawProc (encArgs ep m primary rounds) er eb eb :=
  match k with
  | .inl k => ((P.proc k).comap Prod.fst (fst ep registers)).mapAsk (Sum.inl ∘ Prod.snd)
      (budget_sumInl (snd _ _))
  | .inr n =>
    if n.val.leaf?.isSome then
      (leafProc (ep := ep) primary rounds idle encode lower lowerSpace n).raw
    else
      let p := (copyWeightedNodeProc n).raw.comap (nodeArgs primary rounds)
        (nodeArgs_space primary rounds)
      (p.mapAnswers decode encode decodeSpace encodeSpace).mapAsk (Sum.inr ∘ Prod.snd)
        (budget_sumInr (snd _ _))

/-- A replayed numeric leaf forwards the host's lower call and its state.
The match between the request tag and replayed node guards the call. -/
private theorem leaf_runsTo
    (n : (expr).ScheduledNode) (isLeaf : n.val.leaf?.isSome = true)
    (args : Par × Option (RowCallData m × (expr).ScheduleContext))
    (hnode : (nodeArgs primary rounds args).2.node = some n)
    (address : (RowCallData m ⊕ ℕ) × ℕ)
    (selected : copyReadLeaf primary rounds args.2 = some address)
    (oracle : Req → S → B × S) (s : S) :
    let k := controller primary rounds P idle decode decodeSpace encode encodeSpace
      lower lowerSpace (.inr n)
    k.RunsTo args oracle (k.start args, none) s (oracle (.inl (lower (args.1, address))) s) := by
  intro k
  let proc := leafProc (ep := ep) (eb := eb) (eq := eq)
    primary rounds idle encode lower lowerSpace n
  have identified : k = proc.raw := by simp [k, proc, controller, isLeaf]
  have result : (proc.script args).run oracle s = oracle (.inl (lower (args.1, address))) s := by
    dsimp only [proc, leafProc]
    simp [Proc.run_guard, Proc.run_ask, hnode, selected]
  rw [identified]
  have run := proc.runsTo_raw args oracle s
  rwa [result] at run

private def kind : Req → Option (P.κ ⊕ (expr).ScheduledNode)
  | .inl q => if entry q then some (.inr (rootNode primary rounds)) else (P.kind q).map Sum.inl
  | .inr q => (q.map RelativeOperandCall.node).map Sum.inr

include entrySpace in
private theorem kind_space :
    let _ := P.finite
    ComputableInSpace (kind primary rounds entry P) er
      (encOption (encFinite (P.κ ⊕ (expr).ScheduledNode)))
      fun x => (er x).length := by
  let _ := P.finite
  let eb := encOption (encFinite (P.κ ⊕ (expr).ScheduledNode))
  let en := encRelativeOperandCall expr
  let hostLift := of_finite (encIn := encOption (encFinite P.κ)) (encB := eb)
    (fun k : Option P.κ => k.map Sum.inl)
  let numLift := of_finite (encIn := encFinite (expr).ScheduledNode) (encB := eb)
    (fun n : (expr).ScheduledNode => some (Sum.inr n))
  let host := budget_ite entrySpace (budget_const (some (.inr (rootNode primary rounds))))
    (budget_comp_linear hostLift P.kind_space)
  have num := optionElim (encE := eb) none (budget_comp_linear numLift
    (encRelativeOperandCall_node_budget expr (budget_id (enc := en) (.refl _))))
  refine (sumElim host num).of_enc_eq ?_
  rintro (q | (_ | _))
  · rfl
  · rfl
  · rfl

-- The host's read frame and its ordinary caller recover the original value
-- parameters for numeric nodes. A lower route can then encode a relative request.
private def numericOwnerTrace (frames : List P.Frame) : Q × List P.Frame :=
  ((frames.headD (idle, none)).1, frames.tail)

private theorem numericOwnerTrace_space :
    ComputableInSpace (numericOwnerTrace P idle) (encList P.encFrame)
      (ProcSystem.encRequestStack eq (encOption P.encZ))
      fun fs => (encList P.encFrame fs).length := by
  let fs := budget_id (enc := encList P.encFrame) (.refl _)
  exact budget_prod (budget_headD (idle, none) fs).fst' (budget_tail fs)

/-- Run one copy expression on the host's evaluator. Numeric calls carry only
a destination and relative displacement. The configuration replays the
selected root and its arithmetic frames. Numeric leaves ask the host to read the
selected lower row or detector using the same live state. The lower route
receives the host parameters of the suspended read. The host reconstructs
its parameters and leaves from ordinary requests, with saved locals erased. -/
noncomputable def withSchedule
  (configure : (List P.Frame × List (Option (expr).RelativeOperandCall)) × α →
    Option (RowCallData m × (expr).ScheduleContext))
  (configureSpace :
    ComputableInSpace configure
      (encPair (encPair (encList P.encFrame) (encList (encRelativeScheduledRequest expr))) ea)
      registers
      fun x => (encPair (encList P.encFrame) (encList (encRelativeScheduledRequest expr))
        x.1).length + (ea x.2).length.log2) :
    ProcSystem ea (encArgs ep m primary rounds) er eb es := by
  let _ := P.finite
  let proc := controller primary rounds P idle decode decodeSpace encode encodeSpace
    lower lowerSpace
  let saved := encOption
    (encSigma (encFinite (P.κ ⊕ (expr).ScheduledNode)) fun k => (proc k).enc)
  let trace := ProcSystem.encRequestStack er saved
  refine {
    κ := P.κ ⊕ (expr).ScheduledNode
    finite := inferInstance
    kind := kind primary rounds entry P
    proc := proc
    par := fun (t, a) =>
      let scope := numericTrace primary rounds entry P idle t
      let host := if scope.1 then numericOwnerTrace P idle scope.2.1
        else hostTrace primary rounds P idle t
      (P.par (host, a), if scope.1 then configure (scope.2, a) else none)
    leaf := fun ((t, s), a) => match t.1 with
      | .inl _ => P.leaf ((hostTrace primary rounds P idle t, s), a)
      | .inr _ => (encode zeroDig, s)
    kind_space := kind_space primary rounds entry entrySpace P
    leaf_space := ?_
    par_space := ?_ }
  · let regs := encPair trace es
    let V (x : _ × α) := (regs x.1).length + (ea x.2).length.log2
    have cover : CoversContext regs ea V := .refl _
    have input : (fun x : _ × α => (ea x.2).length.log2) ≼ V :=
      .of_le fun _ => Nat.le_add_left _ _
    have live := budget_registers cover
    have old := budget_comp_linear (hostTrace_space primary rounds P idle saved) live.fst'
    have args := budget_prod old live.snd'
    have read := budget_let (S := fun a => (ea a).length.log2) args P.leaf_space cover input
    have q := budget_comp_linear (hostRequest_space primary rounds) live.fst'.fst'
    refine (budget_ite (budget_optionIsSome q) read
      (budget_prod (budget_const (encode zeroDig)) live.snd')).of_enc_eq ?_
    rintro ⟨⟨⟨(_ | _), _⟩, _⟩, _⟩ <;> rfl
  · let V (x : _ × α) := (trace x.1).length + (ea x.2).length.log2
    have cover : CoversContext trace ea V := .refl _
    have input : (fun x : _ × α => (ea x.2).length.log2) ≼ V :=
      .of_le fun _ => Nat.le_add_left _ _
    have regs := budget_registers cover
    have old := budget_comp_linear (hostTrace_space primary rounds P idle saved) regs
    have scope := budget_comp_linear (numericTrace_space primary rounds entry entrySpace P idle
      saved) regs
    let trace := budget_ite scope.fst'
      (budget_comp_linear (numericOwnerTrace_space P idle) scope.snd'.fst') old
    have host := budget_let (S := fun a => (ea a).length.log2) trace P.par_space cover input
    have num := budget_let (S := fun a => (ea a).length.log2) scope.snd' configureSpace cover input
    exact budget_prod host (budget_ite scope.fst' num (budget_const none))

section Forwarding

variable (configure :
    (List P.Frame × List (Option (copyWeightedExpr primary rounds).RelativeOperandCall)) × α →
      Option (RowCallData m × (copyWeightedExpr primary rounds).ScheduleContext))
  (configureSpace :
    ComputableInSpace configure
      (encPair (encPair (encList P.encFrame)
        (encList (encRelativeScheduledRequest (copyWeightedExpr primary rounds)))) ea)
      (encOption (encCopyReadRegisters m primary rounds))
      fun x => (encPair (encList P.encFrame)
        (encList (encRelativeScheduledRequest (copyWeightedExpr primary rounds)))
        x.1).length + (ea x.2).length.log2)

local notation "installed" =>
  withSchedule primary rounds entry entrySpace P idle decode decodeSpace encode encodeSpace
    lower lowerSpace configure configureSpace

/-- An arithmetic child keeps the owner and prepends its request to the
relative trace. The saved local state has no effect on either reconstruction. -/
theorem withSchedule_child_par (a : α) (waiting : List (installed).Frame) (q : Req)
    (z : Option (Σ k, ((installed).proc k).Z)) (r : Option (expr).RelativeOperandCall)
    {row : RowCallData m} {ctx : (expr).ScheduleContext}
    (configured : ((installed).par ((q, waiting), a)).2 = some (row, ctx))
    (descend : ∀ frames trail, configure ((frames, trail), a) = some (row, ctx) →
      configure ((frames, r :: trail), a) = some (row, ctx.stepTagged r)) :
    (installed).par ((.inr r, (q, z) :: waiting), a) =
      (((installed).par ((q, waiting), a)).1, some (row, ctx.stepTagged r)) := by
  let scope := numericTrace primary rounds entry P idle (q, waiting)
  have extend : numericTrace primary rounds entry P idle (.inr r, (q, z) :: waiting) =
      (scope.1, scope.2.1, r :: scope.2.2) := by
    cases q <;> rfl
  change (if scope.1 then configure (scope.2, a) else none) = some (row, ctx) at configured
  cases active : scope.1 with
  | false => simp [active] at configured
  | true =>
    have here : configure (scope.2, a) = some (row, ctx) := by
      simpa only [active, ↓reduceIte] using configured
    let replay (t : Bool × (List P.Frame × List (Option (expr).RelativeOperandCall)))
        (fallback : Q × List P.Frame) :=
      (P.par ((if t.1 then numericOwnerTrace P idle t.2.1 else fallback), a),
        if t.1 then configure (t.2, a) else none)
    change replay (numericTrace primary rounds entry P idle (.inr r, (q, z) :: waiting))
      (hostTrace primary rounds P idle (.inr r, (q, z) :: waiting)) =
      ((replay scope (hostTrace primary rounds P idle (q, waiting))).1,
        some (row, ctx.stepTagged r))
    rw [extend]
    simp only [replay, active, ↓reduceIte, descend scope.2.1 scope.2.2 here]

/-- A schedule forwards the host's ordinary requests and charges only the
request and kind tags it adds to the suspended frame. -/
noncomputable def withSchedule_forwarding : P.Forwarding (installed) := by
  let tag : P.κ ↪ (installed).κ := ⟨Sum.inl, Sum.inl_injective⟩
  let frame := P.forwardFrame (installed) Sum.inl tag (fun _ z => z)
  let projection := hostWaiting primary rounds P idle (Z := Option (Σ k, ((installed).proc k).Z))
  refine {
    request := Sum.inl
    frame := frame
    frame_request := fun _ => rfl
    waiting := projection
    waiting_erase := ?_
    push := fun _ _ => rfl
    admits := fun q => entry q = false
    step := ?_
    factor := 2 * Nat.card (installed).κ + 3
    charge := P.forwardFrame_charge (installed) Sum.inl tag (fun _ z => z) 1
      (fun _ => le_rfl) (fun _ _ => le_rfl) }
  · intro l
    simp only [projection, hostWaiting, hostTrace, List.filterMap_map, Function.comp_def]
  · rintro a waiting ⟨⟨q, saved⟩, reply⟩ s openHost
    have selected : (installed).kind (.inl q) = (P.kind q).map tag := by
      change (if entry q then some (.inr (rootNode primary rounds)) else
        (P.kind q).map Sum.inl) = _
      have closed : entry q ≠ true := by simp [show entry q = false from openHost]
      exact ite_eq_right closed
    cases hk : P.kind q with
    | none =>
      rw [hk, Option.map_none] at selected
      change (installed).body (((((.inl q, (frame (q, saved)).2), reply), waiting), s), a) = _
      rw [(installed).body_leaf_of_kind selected, P.body_leaf_of_kind hk]
      rfl
    | some k =>
      rw [hk, Option.map_some] at selected
      apply P.body_forward_proc (installed) Sum.inl tag (fun _ z => z) a (projection waiting)
        waiting q k hk selected
      intro state answer
      have args : ((installed).par ((.inl q, waiting), a)).1 =
          P.par ((q, projection waiting), a) := by
        change P.par ((if entry q then _ else (q, projection waiting)), a) = _
        have closed : entry q ≠ true := by simp [show entry q = false from openHost]
        exact congrArg (fun trace => P.par (trace, a)) (ite_eq_right closed)
      change (controller primary rounds P idle decode decodeSpace encode encodeSpace
        lower lowerSpace (.inl k)).again ((installed).par ((.inl q, waiting), a))
        (state.map id) answer = _
      cases state <;>
        simp only [RawProc.again_eq, controller, RawProc.mapAsk, RawProc.comap, args,
          Option.map_none, Option.map_some, id_eq, Option.elim_none, Option.elim_some] <;> rfl

/-- The kind of an installed copy arithmetic node. -/
def numericKind (node : (expr).ScheduledNode) : (installed).κ := by
  change P.κ ⊕ (expr).ScheduledNode
  exact .inr node

/-- Run an installed internal copy node with certified child calls. The
budget keeps the relative request and digit place credits and pays the
finite kind and local framing from a decrease in numeric schedule rank.
The forwarding factor scales the local credits, keeping the callback reserve
available on the target stack. -/
theorem withSchedule_node_calls
    {TargetPar TargetReq : Type} {etp : TargetPar ↪ List Bool} {etr : TargetReq ↪ List Bool}
    {target : ProcSystem ea etp etr eb es}
    (lift : (installed).Forwarding target)
    (a : α) (waiting : List target.Frame) (q : Req)
    (n : (expr).ScheduledNode) (row : RowCallData m) (ctx : (expr).ScheduleContext)
    (hnode : ctx.node = some n) (internal : n.val.leaf? = none)
    (legal : ctx.Legal ctx.cap (gapBound expr)) {limit : ℕ} (limitRoom : limit ≤ ctx.cap)
    (bounded : ({ ctx with cap := limit } : (expr).ScheduleContext).Legal limit (gapBound expr))
    (read : CopyWeightedInput → ℕ → Dig) (s : S) (wide : Req → S → B × S)
    (W coefficient reserve : ℕ) (AnswerOk : B → Prop) :
    let T := installed
    let tag := numericKind primary rounds entry entrySpace P idle decode decodeSpace encode
      encodeSpace lower lowerSpace configure configureSpace n
    let args := T.par ((q, lift.waiting waiting), a)
    let proc := copyWeightedNodeProc n
    let digit := NumCtx.dig read ⟨n.val, ctx.place, ctx.outer⟩
    let credit := 2 * (er q).length + 66 * ctx.place + coefficient * ctx.rank
    let budget := lift.factor * credit + reserve
    lift.admits q → T.kind q = some tag → args.2 = some (row, ctx) →
    n.val.slack + 4 * n.val.gap + 4 * Nat.card (expr).ScheduledNode + 16 +
        2 * Nat.card T.κ + 6 ≤ coefficient →
    (target.encFrame (lift.frame (q, none))).length ≤ W →
    (es s).length ≤ W → budget ≤ W →
    AnswerOk (encode digit) →
    (∀ z r, proc.Saves (true, ctx) z r →
      let expected := ScheduledNode.answer n ctx.place ctx.outer
        (fun i j (state : S) => (read i j, state)) (ctx.resolveTagged r) s
      decode (wide (.inr r) s).1 = some expected.1 ∧ (wide (.inr r) s).2 = s) →
    (∀ (z : (T.proc tag).Z) r, (T.proc tag).Saves args z (.inr r) →
      let child := ctx.step (ctx.resolveTagged r)
      let remaining := lift.factor *
        (2 * (er (.inr r)).length + 66 * child.place + coefficient * child.rank) + reserve
      child.Legal ctx.cap (gapBound expr) →
      ({ child with cap := limit } : (expr).ScheduleContext).Legal limit (gapBound expr) →
      child.rank < ctx.rank →
      child.node = r.map RelativeOperandCall.node → remaining ≤ W →
      let saved := lift.frame (q, some ⟨tag, z⟩)
      Calls target.body target.encFrame es a W (saved :: waiting)
        ((lift.frame (.inr r, none), none), s) remaining (wide (.inr r) s) AnswerOk) →
    Calls target.body target.encFrame es a W waiting ((lift.frame (q, none), none), s) budget
      (encode digit, s) AnswerOk := by
  intro T tag args proc digit credit budget admitted selected configured enough room stateRoom
    budgetRoom good
    answers subcalls
  let narrow (r : Option (expr).RelativeOperandCall) (state : S) :=
    ScheduledNode.answer n ctx.place ctx.outer
      (fun i j (live : S) => (read i j, live)) (ctx.resolveTagged r) state
  have narrowState (r : Option (expr).RelativeOperandCall) : (narrow r s).2 = s := by
    change (ScheduledNode.answer n ctx.place ctx.outer
      (fun i j (live : S) => (read i j, live)) (ctx.resolveTagged r) s).2 = s
    cases ctx.resolveTagged r with
    | none => rfl
    | some operand =>
      exact congrArg Prod.snd (NumCtx.run_eq_dig read (fun _ _ => rfl)
        (operand.context ⟨n.val, ctx.place, ctx.outer⟩))
  have raw := copyWeightedNodeProc_runsTo true n ctx hnode internal legal.2.1 legal.2.2.1
    read s narrow (fun _ _ _ _ => rfl)
  have argsEq : nodeArgs primary rounds args = (true, ctx) := by
    simp [nodeArgs, configured]
  rw [← argsEq] at raw
  let nodeProc := proc.raw.comap (nodeArgs (m := m) primary rounds)
    (nodeArgs_space (m := m) (ep := ep) primary rounds)
  have withArgs : nodeProc.RunsTo args narrow (nodeProc.start args, none) s (digit, s) :=
    RawProc.RunsTo.comap (x' := args) (nodeArgs_space (ep := ep) primary rounds) raw
  let restricted (r : Option (expr).RelativeOperandCall) := wide (.inr r)
  have answered := RawProc.RunsTo.mapAnswers_of_saves (p := nodeProc)
    (a := args) (oracle := narrow) (hdecode := decodeSpace) (hencode := encodeSpace)
    (c := (nodeProc.start args, none)) (oracle' := restricted) (Inv := (· = s)) withArgs
    (fun z r state saved live => by
      subst state
      have sav : proc.Saves (nodeArgs primary rounds args) z r := saved
      rw [argsEq] at sav
      have ⟨hdigit, unchanged⟩ := answers z r sav
      exact ⟨hdigit, unchanged.trans (narrowState r).symm, narrowState r⟩) rfl
  let wideProc := (nodeProc.mapAnswers decode encode decodeSpace encodeSpace).mapAsk
    (encQ' := er) (Sum.inr ∘ Prod.snd) (budget_sumInr (snd _ _))
  have routed : wideProc.RunsTo args wide (wideProc.start args, none) s (encode digit, s) :=
    RawProc.RunsTo.mapAsk (budget_sumInr (snd _ _)) answered
  have nonleaf : n.val.leaf?.isSome = false := by simp [internal]
  have procEq : T.proc tag = wideProc := by
    simp only [T, withSchedule, tag, numericKind, id_eq, controller, nonleaf,
      Bool.false_eq_true, ↓reduceIte, wideProc, nodeProc, proc]
  have ran : (T.proc tag).RunsTo args wide ((T.proc tag).start args, none) s (encode digit, s) := by
    rw [procEq]
    exact routed
  have savedStep {z request} (save : (T.proc tag).Saves args z request) :
      ∃ (r : Option (expr).RelativeOperandCall) (localState : proc.Z), request = .inr r ∧
        proc.Saves (true, ctx) localState r ∧
        let child := ctx.step (ctx.resolveTagged r)
        child.Legal ctx.cap (gapBound expr) ∧ child.rank < ctx.rank ∧
        (T.encFrame (q, some ⟨tag, z⟩)).length + 1 +
            (2 * (er (.inr r)).length + 66 * child.place + coefficient * child.rank) ≤
          credit := by
    have extracts : ∀ (z : (T.proc tag).Z) req, (T.proc tag).Saves args z req →
        ∃ (r : Option (expr).RelativeOperandCall) (localState : proc.Z), req = .inr r ∧
          proc.Saves (true, ctx) localState r ∧ ((T.proc tag).enc z).length =
            (proc.enc localState).length := by
      rw [procEq]
      intro z req hsave
      obtain ⟨r, hr, hq⟩ := hsave
      have saved : proc.Saves (nodeArgs primary rounds args) z r := hr
      rw [argsEq] at saved
      exact ⟨r, z, hq, saved, rfl⟩
    obtain ⟨r, localState, rfl, saved, localLength⟩ := extracts z request save
    obtain ⟨_, childLegal, drop, bill⟩ :=
      copyWeightedNodeProc_charge true n ctx hnode legal saved
    refine ⟨r, localState, rfl, saved, childLegal, drop, ?_⟩
    let _ := T.finite
    have kindRoom : (encFinite T.κ tag).length ≤ Nat.card T.κ :=
      (length_encFinite_lt (α := T.κ) tag).le
    have depthRoom := Nat.mul_le_mul_left coefficient (Nat.succ_le_of_lt drop)
    rw [Nat.mul_succ] at depthRoom
    rw [T.length_encFrame_some, localLength]
    change 2 * (er q).length + 2 * (encFinite T.κ tag).length +
      (proc.enc localState).length + 3 + 1 +
      (2 * ((encRelativeScheduledRequest expr r).length + 1) +
        66 * (ctx.step (ctx.resolveTagged r)).place +
        coefficient * (ctx.step (ctx.resolveTagged r)).rank) ≤ credit
    change (proc.enc localState).length + 2 * (encRelativeScheduledRequest expr r).length +
      66 * (ctx.step (ctx.resolveTagged r)).place ≤ _ at bill
    dsimp only [credit]
    omega
  refine lift.calls_raw a waiting (Inv := (· = s)) admitted selected ran room ?_ ?_ rfl good
  · intro _ live
    simpa only [live] using stateRoom
  · intro z request state save live
    subst state
    obtain ⟨r, localState, rfl, saved, childLegal, drop, paid⟩ := savedStep save
    have scaled := Nat.mul_le_mul_left lift.factor paid
    rw [Nat.mul_add] at scaled
    have frameRoom := lift.charge (q, some ⟨tag, z⟩)
    have total := Nat.add_le_add_right ((Nat.add_le_add_right frameRoom _).trans scaled)
      reserve
    rw [Nat.add_assoc] at total
    have within := copyWeightedNodeProc_saved_within n hnode saved limitRoom bounded
    have destination := copyWeightedNodeProc_saved_node n hnode saved
    have same := subcalls z r save childLegal within drop destination
      (by dsimp only [budget] at budgetRoom; omega)
    exact ⟨by dsimp only [budget] at budgetRoom; omega, (answers localState r saved).2,
      _, total, same⟩

/-- A forwarded copy leaf starts the replayed lower call. Its saved local
state is empty, so the callback budget pays only the framed request and kind. -/
theorem withSchedule_leaf_calls
    {TargetPar TargetReq : Type} {etp : TargetPar ↪ List Bool} {etr : TargetReq ↪ List Bool}
    {target : ProcSystem ea etp etr eb es}
    (lift : (installed).Forwarding target) (a : α) (waiting : List target.Frame) (q : Req)
    (n : (expr).ScheduledNode) (isLeaf : n.val.leaf?.isSome = true)
    (address : (RowCallData m ⊕ ℕ) × ℕ)
    (s : S) (reply : B) (W remaining : ℕ) (AnswerOk : B → Prop) :
    let T := installed
    let tag := numericKind primary rounds entry entrySpace P idle decode decodeSpace encode
      encodeSpace lower lowerSpace configure configureSpace n
    let args := T.par ((q, lift.waiting waiting), a)
    let child : Req := .inl (lower (args.1, address))
    let _ := T.finite
    let budget := lift.factor *
      (2 * (er q).length + 2 * (encFinite T.κ tag).length + 4) + remaining
    lift.admits q → T.kind q = some tag →
    args.2.bind (fun x => x.2.node) = some n →
    copyReadLeaf primary rounds args.2 = some address →
    (target.encFrame (lift.frame (q, none))).length ≤ W →
    (es s).length ≤ W → budget ≤ W → AnswerOk reply →
    (∀ z : (T.proc tag).Z,
      let saved := lift.frame (q, some ⟨tag, z⟩)
      Calls target.body target.encFrame es a W (saved :: waiting)
        ((lift.frame (child, none), none), s) remaining (reply, s) AnswerOk) →
    Calls target.body target.encFrame es a W waiting ((lift.frame (q, none), none), s)
      budget (reply, s) AnswerOk := by
  intro T tag args child finite budget admitted kind hnode selected room stateRoom width good read
  let oracle : Req → S → B × S := fun _ state => (reply, state)
  have node : (nodeArgs primary rounds args).2.node = some n := by
    rcases args with ⟨_, _ | ⟨_, _⟩⟩
    · simp at hnode
    · exact hnode
  have run := leaf_runsTo primary rounds P idle decode decodeSpace encode encodeSpace
    lower lowerSpace n isLeaf args node address selected oracle s
  refine lift.calls_raw a waiting (Inv := (· = s)) admitted kind run room ?_ ?_ rfl good
  · intro _ live
    simpa only [live] using stateRoom
  · intro z request state save live
    subst state
    let proc := leafProc (ep := ep) (eb := eb) (eq := eq)
      primary rounds idle encode lower lowerSpace n
    have controllerEq : T.proc tag = proc.raw := by
      simp only [T, tag, numericKind, withSchedule, id_eq, controller, isLeaf, ↓reduceIte, proc]
    have shape (z : (T.proc tag).Z) (h : (T.proc tag).Saves args z request) :
        request = child ∧ ((T.proc tag).enc z).length = 0 := by
      revert z
      rw [controllerEq]
      intro z h
      constructor
      · change (if _ then request = _ else False) at h
        simpa [proc, leafProc, node, selected, child] using h
      · rfl
    obtain ⟨rfl, empty⟩ := shape z save
    have paid := lift.charge (q, some ⟨tag, z⟩)
    rw [T.length_encFrame_some, empty] at paid
    have cost : (target.encFrame (lift.frame (q, some ⟨tag, z⟩))).length + 1 +
        remaining ≤ budget := by
      dsimp only [budget]
      simpa only [Nat.zero_add] using Nat.add_le_add_right paid remaining
    exact ⟨by omega, rfl, remaining, cost, read z⟩

/-- Evaluate an installed copy expression on the forwarded stack. Arithmetic
calls replay their destination and decrease the numeric rank. The caller
certifies only the lower row and detector reads. -/
theorem withSchedule_calls
    {TargetPar TargetReq : Type} {etp : TargetPar ↪ List Bool} {etr : TargetReq ↪ List Bool}
    {target : ProcSystem ea etp etr eb es}
    (lift : (installed).Forwarding target) (a : α) (row : RowCallData m)
    (read : CopyWeightedInput → ℕ → Dig) (hostArgs : Par) (s : S)
    (cap limit W coefficient reserve : ℕ) (AnswerOk : B → Prop)
    (Stable : List target.Frame → Prop) :
    let T := installed
    let tag := numericKind primary rounds entry entrySpace P idle decode decodeSpace encode
      encodeSpace lower lowerSpace configure configureSpace
    let fuel (q : Req) (ctx : (expr).ScheduleContext) :=
      lift.factor * (2 * (er q).length + 66 * ctx.place + coefficient * ctx.rank) + reserve
    (∀ r, lift.admits (.inr r)) →
    (∀ q (z : Option (Σ k, (T.proc k).Z)) waiting, q.elim entry (fun _ => true) = true →
      Stable waiting → Stable (lift.frame (q, z) :: waiting)) →
    (∀ d, decode (encode d) = some d) → (∀ d, AnswerOk (encode d)) →
    (es s).length ≤ W → 2 * lift.factor ≤ reserve → limit ≤ cap →
    (∀ n : (expr).ScheduledNode,
      n.val.slack + 4 * n.val.gap + 4 * Nat.card (expr).ScheduledNode + 16 +
        2 * Nat.card T.κ + 6 ≤ coefficient) →
    (∀ frames trail ctx r, configure ((frames, trail), a) = some (row, ctx) →
      configure ((frames, r :: trail), a) = some (row, ctx.stepTagged r)) →
    (∀ (q : Req) (waiting : List target.Frame) (ctx : (expr).ScheduleContext)
      (n : (expr).ScheduledNode) (i : CopyWeightedInput),
      n.val.leaf? = some i →
      ({ ctx with cap := limit } : (expr).ScheduleContext).Legal limit (gapBound expr) →
      ctx.node = some n →
      T.kind q = some (tag n) →
      T.par ((q, lift.waiting waiting), a) = (hostArgs, some (row, ctx)) →
      fuel q ctx ≤ W → q.elim entry (fun _ => true) = true → Stable waiting →
      ∀ z : (T.proc (tag n)).Z,
        let saved := lift.frame (q, some ⟨tag n, z⟩)
        let child : Req := .inl (lower (hostArgs, (i.lowerAddress row, ctx.place)))
        Calls target.body target.encFrame es a W (saved :: waiting)
          ((lift.frame (child, none), none), s) (lift.factor * (66 * ctx.place) + reserve)
          (encode (read i ctx.place), s) AnswerOk) →
    ∀ q waiting ctx n,
      lift.admits q → q.elim entry (fun _ => true) = true → Stable waiting →
      T.kind q = some (tag n) →
      T.par ((q, lift.waiting waiting), a) = (hostArgs, some (row, ctx)) →
      ctx.node = some n → ctx.Legal cap (gapBound expr) →
      ({ ctx with cap := limit } : (expr).ScheduleContext).Legal limit (gapBound expr) →
      fuel q ctx ≤ W →
      Calls target.body target.encFrame es a W waiting ((lift.frame (q, none), none), s)
        (fuel q ctx) (encode (NumCtx.dig read ⟨n.val, ctx.place, ctx.outer⟩), s) AnswerOk := by
  intro T tag fuel admitOperand keeps codec good stateRoom idleRoom limitRoom allowance descend
    callback
  have entryRoom (q : Req) (ctx : (expr).ScheduleContext) (room : fuel q ctx ≤ W) :
      (target.encFrame (lift.frame (q, none))).length ≤ W := by
    have charged := lift.charge (q, none)
    have size : (T.encFrame (q, none)).length = 2 * (er q).length + 1 := by
      change (encPair er (encOption T.encZ) (q, none)).length = _
      simp only [length_encPair, encOption_none, List.length_nil, Nat.add_zero]
    rw [size, Nat.mul_add, Nat.mul_add, Nat.mul_one] at charged
    have extra := Nat.mul_le_mul_left lift.factor
      (show 2 * (er q).length ≤ 2 * (er q).length + 66 * ctx.place + coefficient * ctx.rank by
        omega)
    dsimp only [fuel] at room
    omega
  intro q waiting ctx n
  generalize measured : ctx.rank = rank
  induction rank using Nat.strong_induction_on generalizing q waiting ctx n with
  | ind rank ih =>
    intro admitted active stable kind argsEq hnode legal bounded room
    have configured := congrArg Prod.snd argsEq
    cases type : n.val.leaf? with
    | some i =>
      have isLeaf : n.val.leaf?.isSome = true := by simp [type]
      have readDigit : NumCtx.dig read ⟨n.val, ctx.place, ctx.outer⟩ = read i ctx.place := by
        let live := fun i j (state : S) => (read i j, state)
        have ran := NumCtx.run_leaf live (c := ⟨n.val, ctx.place, ctx.outer⟩) type s
        rw [NumCtx.run_eq_dig read (fun _ _ => rfl)] at ran
        exact congrArg Prod.fst ran
      let _ := T.finite
      have kindFits : (encFinite T.κ (tag n)).length ≤ Nat.card T.κ :=
        (length_encFinite_lt (α := T.κ) (tag n)).le
      have positive : 0 < ctx.rank := by rw [ScheduleContext.rank_of_node hnode]; omega
      have fee : 2 * (er q).length + 2 * (encFinite T.κ (tag n)).length + 4 ≤
          2 * (er q).length + coefficient * ctx.rank := by
        have rankFee := Nat.le_mul_of_pos_right coefficient positive
        have enough := allowance n
        omega
      let remaining := lift.factor * (66 * ctx.place) + reserve
      have total : lift.factor * (2 * (er q).length + 2 * (encFinite T.κ (tag n)).length + 4) +
          remaining ≤ fuel q ctx := by
        have paid := Nat.add_le_add_right
          (Nat.mul_le_mul_left lift.factor (Nat.add_le_add_right fee (66 * ctx.place))) reserve
        rw [Nat.mul_add] at paid
        dsimp only [remaining, fuel]
        rw [← Nat.add_assoc]
        rwa [Nat.add_right_comm (2 * (er q).length) (coefficient * ctx.rank) (66 * ctx.place)]
          at paid
      have node : (T.par ((q, lift.waiting waiting), a)).2.bind (fun x => x.2.node) = some n := by
        rw [configured]
        exact hnode
      have address : copyReadLeaf primary rounds (T.par ((q, lift.waiting waiting), a)).2 =
          some (i.lowerAddress row, ctx.place) := by
        simp [configured, copyReadLeaf, hnode, type]
      rw [readDigit]
      exact (withSchedule_leaf_calls primary rounds entry entrySpace P idle decode decodeSpace
        encode encodeSpace lower lowerSpace configure configureSpace lift a waiting q n isLeaf
        (i.lowerAddress row, ctx.place) s (encode (read i ctx.place)) W remaining AnswerOk
        admitted kind node address (entryRoom q ctx room) stateRoom (total.trans room)
        (good _) (by
          rw [argsEq]
          exact callback q waiting ctx n i type bounded hnode kind argsEq room active stable)
        ).weaken_budget total
    | none =>
      let logical := fun r => ScheduledNode.answer n ctx.place ctx.outer
        (fun i j (state : S) => (read i j, state)) (ctx.resolveTagged r) s
      let oracle : Req → S → B × S := fun q state =>
        ((q.elim (fun _ => encode zeroDig) (fun r => encode (logical r).1)), state)
      refine withSchedule_node_calls primary rounds entry entrySpace P idle decode decodeSpace
        encode encodeSpace lower lowerSpace configure configureSpace lift a waiting q n row ctx
        hnode type (legal.1.symm ▸ legal) (legal.1.symm ▸ limitRoom) bounded
        read s oracle W coefficient reserve AnswerOk
        admitted kind configured
        (allowance n) (entryRoom q ctx room) stateRoom room (good _) ?_ ?_
      · intro _ _ _
        exact ⟨codec _, rfl⟩
      · intro z r _ child remaining childLegal childBound drop destination fits
        let saved := lift.frame (q, some ⟨tag n, z⟩)
        have childRoom : fuel (.inr r) child ≤ W := fits
        cases resolved : ctx.resolveTagged r with
        | none =>
          have idle : r = none := by
            cases r with
            | none => rfl
            | some _ => simp [child, ScheduleContext.step_node, resolved] at destination
          subst r
          have step := lift.step a (saved :: waiting) ((.inr none, none), none) s
            (admitOperand none)
          rw [T.body_leaf_of_kind (show T.kind (.inr none) = none from rfl)] at step
          have idleRun : target.body ((((lift.frame (.inr none, none), none),
              saved :: waiting), s), a) = (.inr (encode zeroDig), s) := step
          have same : oracle (.inr none) s = (encode zeroDig, s) := by
            simp only [oracle, Sum.elim_inr, logical, resolved, ScheduledNode.answer]
          rw [same]
          exact .ret idleRun (entryRoom (.inr none) child childRoom) stateRoom (good _)
        | some operand =>
          have nodeEq : child.node = some operand.node := by
            simp [child, ScheduleContext.step_node, resolved]
          have chosen : T.kind (.inr r) = some (tag operand.node) := by
            change (r.map RelativeOperandCall.node).map (Sum.inr (α := P.κ)) =
              some (Sum.inr operand.node)
            rw [← destination, nodeEq]
            rfl
          have childConfig : T.par ((.inr r, lift.waiting (saved :: waiting)), a) =
              (hostArgs, some (row, child)) := by
            rw [lift.push]
            have next := withSchedule_child_par primary rounds entry entrySpace P idle
              decode decodeSpace encode encodeSpace lower lowerSpace configure configureSpace
              a (lift.waiting waiting) q none r configured (fun fs ts => descend fs ts ctx r)
            rw [next, ScheduleContext.stepTagged_of_legal childLegal, argsEq]
          have ran := ih child.rank (drop.trans_eq measured) (.inr r) (saved :: waiting)
            child operand.node rfl (admitOperand r) rfl (keeps q _ waiting active stable)
            chosen childConfig nodeEq
            (legal.1 ▸ childLegal) childBound childRoom
          have context : operand.context ⟨n.val, ctx.place, ctx.outer⟩ =
              ⟨operand.node.val, child.place, child.outer⟩ := by
            dsimp only [child]
            rw [resolved, ScheduleContext.step_place, ScheduleContext.step_outer hnode]
            rfl
          have same : oracle (.inr r) s =
              (encode (NumCtx.dig read ⟨operand.node.val, child.place, child.outer⟩), s) := by
            simp only [oracle, Sum.elim_inr, logical, resolved, ScheduledNode.answer, context]
            rw [NumCtx.run_eq_dig read (fun _ _ => rfl)]
          rw [same]
          exact ran

/-- A request recognized by the scheduler starts at the configured root.
Only the lower host callbacks remain once the root has replayed. -/
theorem withSchedule_root_calls
    {TargetPar TargetReq : Type} {etp : TargetPar ↪ List Bool} {etr : TargetReq ↪ List Bool}
    {target : ProcSystem ea etp etr eb es}
    (lift : (installed).Forwarding target) (q : Q) (hentry : entry q = true) :
    ∃ C : ℕ, ∀ (a : α) (waiting : List target.Frame) (row : RowCallData m)
      (cap place : ℕ) (value : ℕ → Dig) (detector : ℕ → ℕ → Dig) (s : S)
      (W reserve : ℕ) (AnswerOk : B → Prop) (Stable : List target.Frame → Prop),
      let F := withSchedule_forwarding primary rounds entry entrySpace P idle decode decodeSpace
        encode encodeSpace lower lowerSpace configure configureSpace
      let owners := F.waiting (lift.waiting waiting)
      let hostArgs := P.par (((owners.headD (idle, none)).1, owners.tail), a)
      let ctx := ScheduleContext.root expr cap place
      let budget := lift.factor * (2 * (er (.inl q)).length + 66 * place + C) + reserve
      let frame := lift.frame (.inl q, none)
      lift.admits (.inl q) → (∀ r, lift.admits (.inr r)) → Stable waiting →
      (∀ r (z : Option (Σ k, ((installed).proc k).Z)) stack,
        r.elim entry (fun _ => true) = true →
        Stable stack → Stable (lift.frame (r, z) :: stack)) →
      (∀ d, decode (encode d) = some d) → (∀ d, AnswerOk (encode d)) →
      configure ((owners, []), a) = some (row, ctx) →
      place + (expr).height * gapBound expr ≤ cap →
      (es s).length ≤ W → 2 * lift.factor ≤ reserve → budget ≤ W →
      (∀ frames trail c r, configure ((frames, trail), a) = some (row, c) →
        configure ((frames, r :: trail), a) = some (row, c.stepTagged r)) →
      (∀ (i : CopyWeightedInput) (j : ℕ) (calls : List target.Frame),
        (∃ n : (expr).ScheduledNode, n.val.leaf? = some i) →
        j ≤ place + (expr).height * gapBound expr → Stable calls →
        let child : Req := .inl (lower (hostArgs, (i.lowerAddress row, j)))
        Calls target.body target.encFrame es a W calls
          ((lift.frame (child, none), none), s) (lift.factor * (66 * j) + reserve)
          (encode (CopyWeightedInput.readDigit value detector i j), s) AnswerOk) →
      Calls target.body target.encFrame es a W waiting ((frame, none), s) budget
        (encode (copyWeightedDigits primary rounds value detector place), s) AnswerOk := by
  classical
  let T := installed
  let _ := Fintype.ofFinite (expr).ScheduledNode
  let fee (n : (expr).ScheduledNode) :=
    n.val.slack + 4 * n.val.gap + 4 * Nat.card (expr).ScheduledNode + 16 + 2 * Nat.card T.κ + 6
  let D := (Finset.univ : Finset (expr).ScheduledNode).sup fee
  have enough (n : (expr).ScheduledNode) : fee n ≤ D :=
    Finset.le_sup (f := fee) (Finset.mem_univ n)
  let root := rootNode primary rounds
  refine ⟨D * (root.val.depth + 1), ?_⟩
  intro a waiting row cap place value detector s W reserve AnswerOk Stable F owners hostArgs ctx
    budget frame admitted operands stable keeps codec good configured fits stateRoom idleRoom room
    descend callback
  let tag := numericKind primary rounds entry entrySpace P idle decode decodeSpace encode
    encodeSpace lower lowerSpace configure configureSpace root
  have kind : T.kind (.inl q) = some tag := by
    change (if entry q then some (.inr root) else (P.kind q).map Sum.inl) = some (.inr root)
    rw [hentry]
    rfl
  have args : T.par ((.inl q, lift.waiting waiting), a) = (hostArgs, some (row, ctx)) := by
    change (P.par ((if entry q then numericOwnerTrace P idle owners else (q, owners)), a),
      if entry q then configure ((owners, []), a) else none) = _
    rw [hentry]
    exact congrArg (hostArgs, ·) configured
  have hnode : ctx.node = some root := rfl
  have rank : ctx.rank = root.val.depth + 1 := ScheduleContext.rank_of_node hnode
  have width :
      lift.factor * (2 * (er (.inl q)).length + 66 * ctx.place + D * ctx.rank) + reserve ≤ W := by
    rw [rank]
    exact room
  let limit := place + (expr).height * gapBound expr
  have bounded : ({ ctx with cap := limit } : (expr).ScheduleContext).Legal limit
      (gapBound expr) := ScheduleContext.root_legal expr le_rfl
  have run := withSchedule_calls primary rounds entry entrySpace P idle decode decodeSpace
    encode encodeSpace lower lowerSpace configure configureSpace lift a row
    (CopyWeightedInput.readDigit value detector) hostArgs s cap limit W D reserve AnswerOk Stable
    operands keeps codec good stateRoom idleRoom fits enough descend
    (fun q' stack curr node i leaf legal _ _ _ _ active ready z =>
      callback i curr.place (lift.frame (q', some ⟨_, z⟩) :: stack) ⟨node, leaf⟩ legal.2.1
        (keeps q' _ stack active ready))
    (.inl q) waiting ctx root admitted hentry stable kind args hnode
    (ScheduleContext.root_legal expr fits) bounded width
  dsimp only [] at run
  rw [rank] at run
  rw [copyWeightedDigits_eq]
  exact run

end Forwarding

/-- A numeric leaf on the shared stack queries the lower host route. The host
supplies that lower call's reply and resulting shared state. -/
theorem withSchedule_leaf_runsTo
    (configure : (List P.Frame × List (Option (expr).RelativeOperandCall)) × α →
      Option (RowCallData m × (expr).ScheduleContext))
    (configureSpace : ComputableInSpace configure
      (encPair (encPair (encList P.encFrame) (encList (encRelativeScheduledRequest expr))) ea)
      registers
      fun x => (encPair (encList P.encFrame) (encList (encRelativeScheduledRequest expr))
        x.1).length + (ea x.2).length.log2)
    (n : (expr).ScheduledNode) (isLeaf : n.val.leaf?.isSome = true)
    (args : Par × Option (RowCallData m × (expr).ScheduleContext))
    (hnode : args.2.bind (fun x => x.2.node) = some n)
    (address : (RowCallData m ⊕ ℕ) × ℕ)
    (selected : copyReadLeaf primary rounds args.2 = some address)
    (oracle : Req → S → B × S) (s : S) :
    let installed := withSchedule primary rounds entry entrySpace P idle decode decodeSpace encode
      encodeSpace lower lowerSpace configure configureSpace
    ∃ k : installed.κ,
      (∀ r : (expr).RelativeOperandCall, r.node = n →
        installed.kind (.inr (some r)) = some k) ∧
      let proc := installed.proc k
      proc.RunsTo args oracle (proc.start args, none) s
        (oracle (.inl (lower (args.1, address))) s) := by
  intro installed
  have node : (nodeArgs primary rounds args).2.node = some n := by
    rcases args with ⟨_, _ | _⟩ <;> exact hnode
  refine ⟨.inr n, ?_, ?_⟩
  · intro r hr
    change some (Sum.inr r.node : P.κ ⊕ (expr).ScheduledNode) = some (Sum.inr n)
    rw [hr]
  · exact leaf_runsTo primary rounds P idle decode decodeSpace encode encodeSpace lower lowerSpace
      n isLeaf args node address selected oracle s

end CopySchedule

/-- Recognize the reserved root for one copy variant by its tags. -/
def isNumericRoot (primary : Bool) : Call Q → Bool
  | .inr (.inl (.inr (.inr found))) => found == primary
  | _ => false

private theorem isNumericRoot_space (primary : Bool) :
    ComputableInSpace (isNumericRoot (Q := Q) primary) (encCall eq) encBool
      fun x => (encCall eq x).length := by
  let check := of_finite (encIn := encBool) (encB := encBool) (fun found : Bool => found == primary)
  refine (sumElim (budget_const false) (sumElim (sumElim (budget_const false)
    (sumElim (budget_const false) check)) (budget_const false))).of_enc_eq ?_
  rintro (_ | ((_ | (_ | _)) | _)) <;> rfl

private def copyLowerIdle : Call Q := .inr (.inl (.inl false))

/-- Route one copy operand to the earlier row or its indexed source detector. -/
noncomputable def copyLowerRoute (detector : ScopedPort × ℕ → Call Q)
    (arg : (Par × Decision) × ((RowCallData m ⊕ ℕ) × ℕ)) : Call Q :=
  let (params, addr) := arg
  let q := arithmetic params.1
  let (task, place) := addr
  let route := q.call.bind fun origin => (q.copyValueRead p rounds l N rate).bind fun read =>
    task.elim
      (fun row => some (.inr (.inr (ScopedPort.copy origin.descriptor row.port read.place place))))
      (fun index => some (detector
        (ScopedPort.copy origin.descriptor read.child.port read.place place, index)))
  route.getD copyLowerIdle

/-- The selected copy owner supplies the same scoped address to every
arithmetic leaf. The leaf selects the copied row or its indexed detector. -/
theorem copyLowerRoute_eq (detector : ScopedPort × ℕ → Call Q)
    (args : Par × Decision) (input : CopyWeightedInput) (place : ℕ)
    {origin : ContributionStack.Call} {owner : CopyValueRead m}
    (call : (arithmetic args.1).call = some origin)
    (selected : (arithmetic args.1).copyValueRead p rounds l N rate = some owner) :
    copyLowerRoute p rounds l N rate arithmetic detector
      (args, (input.lowerAddress owner.child, place)) =
      (match input with
       | .value =>
           .inr (.inr (ScopedPort.copy origin.descriptor owner.child.port owner.place place))
       | .detector i => detector
           (ScopedPort.copy origin.descriptor owner.child.port owner.place place, i)) := by
  cases input <;> simp only [copyLowerRoute, call, selected, Option.bind_some] <;> rfl

include hArithmetic in
private theorem copyLowerRoute_space (detector : ScopedPort × ℕ → Call Q)
    (detectorSpace : ComputableInSpace detector encCopyDetectorAddress (encCall eq)
      fun x => (encCopyDetectorAddress x).length) :
    ComputableInSpace (copyLowerRoute (m := m) p rounds l N rate arithmetic detector)
      (encPair (encParameters ep) (encCopyReadAddress m))
      (encCall eq) fun x =>
        (encPair (encParameters ep) (encCopyReadAddress m) x).length := by
  let er := encRowCallData (m := m)
  let ec := ContributionStack.encParameters m K
  let read := encCopyValueRead m
  let work := encPair (encPair ec encNat) er
  let args := fst (encPair ec encNat) er
  let q := args.fst'
  let requested := args.snd'
  let port := encRowCallData_port_budget (snd (encPair ec encNat) er)
  let owner := encParameters_call_budget m K q
  let base := budget_comp_linear (Parameters.copyValueRead_inSpace p m K rounds l N rate) q
  let which := encCall_descriptor_budget (budget_optionGetD (⟨0, 0, 0⟩ : ContributionStack.Call)
    owner)
  let root := budget_comp_linear (optionElim 0
    (encCopyValueRead_place_budget m (budget_id (enc := read) (.refl _)))) base
  have yes : ComputableInSpace (fun x : (Parameters m K × ℕ) × RowCallData m =>
      let ((q, place), row) := x
      let origin := q.call.getD ⟨0, 0, 0⟩
      let base := (q.copyValueRead p rounds l N rate).elim 0 CopyValueRead.place
      .inr (.inr (ScopedPort.copy origin.descriptor row.port base place)))
      work (encCall eq) fun x => (work x).length :=
    budget_sumInr (budget_sumInr (ScopedPort.budget_copy which port root requested))
  have row := budget_ite (budget_boolAnd (budget_optionIsSome owner) (budget_optionIsSome base))
    yes (budget_const (encB := encCall eq) copyLowerIdle)
  let host := fst (encPair ec encNat) encNat
  let index := snd (encPair ec encNat) encNat
  let params := host.fst'
  let selected := budget_comp_linear (Parameters.copyValueRead_inSpace p m K rounds l N rate)
    params
  let read := budget_id (enc := encCopyValueRead m) (.refl _)
  let childPort := budget_comp_linear (optionElim 0
    (encRowCallData_port_budget (encCopyValueRead_child_budget m read))) selected
  let rootPlace := budget_comp_linear
    (optionElim 0 (encCopyValueRead_place_budget m read)) selected
  let owner := encParameters_call_budget m K params
  let descriptor := encCall_descriptor_budget
    (budget_optionGetD (⟨0, 0, 0⟩ : ContributionStack.Call) owner)
  let scope := ScopedPort.budget_copy descriptor childPort rootPlace host.snd'
  let detectorCall := budget_comp_linear detectorSpace
    (budget_prod scope index)
  let runDetector := budget_ite
    (budget_boolAnd (budget_optionIsSome owner)
      (budget_optionIsSome selected))
    detectorCall (budget_const (encB := encCall eq) copyLowerIdle)
  let el := encPair (encSum er encNat) encNat
  let par := (fst (encParameters ep) el).fst'
  let address := snd (encParameters ep) el
  let projected := budget_prod (budget_prod (budget_comp_linear hArithmetic par) address.snd')
    address.fst'
  refine (budget_comp_linear (sumElimSnd row runDetector) projected).of_enc_eq ?_
  rintro ⟨⟨args, _⟩, ⟨row | index, place⟩⟩ <;>
    cases h : (arithmetic args).call <;>
    cases hr : (arithmetic args).copyValueRead p rounds l N rate <;>
    simp [copyLowerRoute, h, hr]

/-- Add one copy expression to the value-operand evaluator. A row digit
enters the ordinary numeric controller under a compact copy scope. The detector
route receives the compact copy scope and the source-detector index. -/
noncomputable def withCopySchedule (primary : Bool) (cap : α → ℕ)
    (capSpace : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2)
    (decode : B → Option Dig)
    (decodeSpace : ComputableInSpace decode eb (encOption encDig) fun x => (eb x).length)
    (encode : Dig → B)
    (encodeSpace : ComputableInSpace encode encDig eb fun x => (encDig x).length)
    (detector : ScopedPort × ℕ → Call Q)
    (detectorSpace : ComputableInSpace detector encCopyDetectorAddress (encCall eq)
      fun x => (encCopyDetectorAddress x).length) :=
  CopySchedule.withSchedule primary rounds (isNumericRoot primary) (isNumericRoot_space primary)
    (sys) copyLowerIdle decode decodeSpace encode encodeSpace
    (copyLowerRoute p rounds l N rate arithmetic detector)
    (copyLowerRoute_space p rounds l N rate arithmetic hArithmetic detector detectorSpace)
    (copyReadConfigure P layout p rounds l N rate arithmetic hArithmetic primary cap)
    (copyReadConfigure_space P layout p rounds l N rate arithmetic hArithmetic primary cap capSpace)

/-- A scheduled copy leaf issues the callback under its copied row's compact
address. The value leaf selects the row port, and a detector leaf adds its index. -/
theorem withCopySchedule_leaf_runsTo (primary : Bool) (cap : α → ℕ)
    (capSpace : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2)
    (decode : B → Option Dig)
    (decodeSpace : ComputableInSpace decode eb (encOption encDig) fun x => (eb x).length)
    (encode : Dig → B)
    (encodeSpace : ComputableInSpace encode encDig eb fun x => (encDig x).length)
    (detector : ScopedPort × ℕ → Call Q)
    (detectorSpace : ComputableInSpace detector encCopyDetectorAddress (encCall eq)
      fun x => (encCopyDetectorAddress x).length)
    (n : (copyWeightedExpr primary rounds).ScheduledNode) (isLeaf : n.val.leaf?.isSome = true)
    (params : Par × Decision)
    (state : Option (RowCallData m × (copyWeightedExpr primary rounds).ScheduleContext))
    (hnode : state.bind (fun x => x.2.node) = some n)
    (target : RowCallData m ⊕ ℕ) (place : ℕ)
    (selected : copyReadLeaf primary rounds state = some (target, place))
    {origin : ContributionStack.Call} {read : CopyValueRead m}
    (howner : (arithmetic params.1).call = some origin)
    (hread : (arithmetic params.1).copyValueRead p rounds l N rate = some read)
    (oracle : (Call Q ⊕ Option (copyWeightedExpr primary rounds).RelativeOperandCall) →
      S → B × S)
    (s : S) :
    let installed := withCopySchedule P layout p rounds l N rate arithmetic hArithmetic primary
      cap capSpace decode decodeSpace encode encodeSpace detector detectorSpace
    ∃ k : installed.κ,
      (∀ r : (copyWeightedExpr primary rounds).RelativeOperandCall, r.node = n →
        installed.kind (.inr (some r)) = some k) ∧
      let proc := installed.proc k
      let args := (params, state)
      let ask := target.elim
        (fun row => .inr (.inr (ScopedPort.copy origin.descriptor row.port read.place place)))
        (fun i => detector (ScopedPort.copy origin.descriptor read.child.port read.place place, i))
      proc.RunsTo args oracle (proc.start args, none) s (oracle (.inl ask) s) := by
  have ran := CopySchedule.withSchedule_leaf_runsTo primary rounds (isNumericRoot primary)
    (isNumericRoot_space primary) (sys) copyLowerIdle decode decodeSpace encode encodeSpace
    (copyLowerRoute p rounds l N rate arithmetic detector)
    (copyLowerRoute_space p rounds l N rate arithmetic hArithmetic detector detectorSpace)
    (copyReadConfigure P layout p rounds l N rate arithmetic hArithmetic primary cap)
    (copyReadConfigure_space P layout p rounds l N rate arithmetic hArithmetic primary cap capSpace)
    n isLeaf (params, state) hnode (target, place) selected oracle s
  cases target <;> simpa only [withCopySchedule, copyLowerRoute, howner, hread,
    Option.bind_some, Option.getD_some, Sum.elim_inl, Sum.elim_inr] using ran

/-- A root call for either installed copy schedule. The callback sees the
original dispatcher history after removing the numeric root's own frames. -/
structure CopyNumericRun {Par' Req' : Type} {ep' : Par' ↪ List Bool} {eq' : Req' ↪ List Bool}
    (T : ProcSystem ea ep' eq' eb es) (motion : CopyMotion es eb)
    (outer : (dispatchSystem P layout p rounds l N rate arithmetic hArithmetic true
      (some motion)).Forwarding T)
    (cap : α → ℕ) (decode : B → Option Dig) (encode : Dig → B)
    (detectorRoute : ScopedPort × ℕ → Call Q) (primary : Bool) where
  /-- Constant budget for the root request and its arithmetic depth. -/
  constant : ℕ
  /-- Multiplier of the initial digit place and lower reserve minimum. -/
  factor : ℕ
  /-- Run the root with a certified lower callback. -/
  run : ∀ (a : α) (waiting : List T.Frame) (owner : CopyValueRead m)
      (value : ℕ → Dig) (detector : ℕ → ℕ → Dig) (s : S)
      (W reserve : ℕ) (AnswerOk : B → Prop),
      let base := dispatchSystem P layout p rounds l N rate arithmetic hArithmetic true
        (some motion)
      let owners := outer.waiting waiting
      let hostArgs := base.par (((owners.headD (.inr (.inl (.inl false)), none)).1, owners.tail), a)
      let root := copyNumericRoot primary
      let history (stack : List T.Frame) :=
        (outer.waiting stack).filter fun f => !(isNumericRoot primary f.1)
      let budget := factor * (66 * owner.place + constant) + reserve
      (waiting.head?.map Prod.fst) = some (outer.request (copyAction .read)) →
      copyNumericOwner P layout p rounds l N rate arithmetic hArithmetic
        (copyEnabled := true) (motion := some motion) owners a = some owner →
      decide (owner.symbol = 0) = primary →
      owner.place + (copyWeightedExpr primary rounds).height *
        gapBound (copyWeightedExpr primary rounds) ≤ cap a →
      (∀ d, decode (encode d) = some d) → (∀ d, AnswerOk (encode d)) →
      (es s).length ≤ W → 2 * factor ≤ reserve → budget ≤ W →
      (∀ (i : CopyWeightedInput) (j : ℕ) (stack : List T.Frame),
        (∃ n : (copyWeightedExpr primary rounds).ScheduledNode, n.val.leaf? = some i) →
        j ≤ owner.place + (copyWeightedExpr primary rounds).height *
          gapBound (copyWeightedExpr primary rounds) → history stack = history waiting →
        let child := copyLowerRoute p rounds l N rate arithmetic detectorRoute
          (hostArgs, (i.lowerAddress owner.child, j))
        Calls T.body T.encFrame es a W stack ((outer.frame (child, none), none), s)
          (factor * (66 * j) + reserve)
          (encode (CopyWeightedInput.readDigit value detector i j), s) AnswerOk) →
      Calls T.body T.encFrame es a W waiting ((outer.frame (root, none), none), s)
        budget (encode (copyWeightedDigits primary rounds value detector owner.place), s)
        AnswerOk

/-- The two forwarding paths into the copy stack. The native path excludes
replaced leaves. The dispatcher path reaches the controllers replacing them.
The reserved copy parent entry has a separate run certificate. -/
structure CopyForwarding {Par' Req' : Type} {ep' : Par' ↪ List Bool} {eq' : Req' ↪ List Bool}
    (T : ProcSystem ea ep' eq' eb es) (cap : α → ℕ) (decode : B → Option Dig)
    (encode : Dig → B) (detectorRoute : ScopedPort × ℕ → Call Q)
    (decodeParent : B → CopyParentRead.Answer Dig) (copyMotion : CopyMotion es eb) where
  /-- Embed the original procedure system where its steps are preserved. -/
  native : P.Forwarding T
  /-- The dispatcher replaces only intercepted native leaves. -/
  nativeAdmits : ∀ q, native.admits q ↔ P.kind q ≠ none ∨ layout.intercept q = false
  /-- Embed the operand dispatcher after installing the copy schedules. -/
  outer : (dispatchSystem P layout p rounds l N rate arithmetic hArithmetic true
    (some copyMotion)).Forwarding T
  /-- The copy schedules preserve every ordinary dispatcher step. -/
  outerAdmits : ∀ q : Q, outer.admits (.inl q)
  /-- Scoped row and detector children also execute through the dispatcher. -/
  outerScoped : ∀ child : ScopedPort, outer.admits (.inr (.inr child))
  /-- The three actions of the installed copy parent reach the dispatcher. -/
  outerAction : ∀ action : CopyParentRead.Request, outer.admits (copyAction action)
  /-- The three actions retain distinct request tags in the combined evaluator. -/
  actionInjective : Function.Injective (outer.request ∘ copyAction)
  /-- A fresh dispatcher request starts with no saved local state on the copy stack. -/
  outerFresh : ∀ q, outer.frame (q, none) = (outer.request q, none)
  /-- Run the reserved copy parent entry and certify its three callbacks. -/
  parent : CopyParentRead.EntryRun T (outer.request (.inr (.inl (.inl true))))
    (outer.request ∘ copyAction) zeroDig
  /-- Relabeling the parent entry preserves its reply codec. -/
  parentCodec : parent.decode = decodeParent ∧ parent.encode = encode
  /-- Execute either installed arithmetic root with its lower callbacks. -/
  numeric : ∀ primary, CopyNumericRun P layout p rounds l N rate arithmetic hArithmetic T
    copyMotion outer cap decode encode detectorRoute primary
  /-- Both embeddings translate an original frame to the same target frame. -/
  nativeFrame : ∀ f, native.frame f = outer.frame
    (hostFrame P layout p rounds l N rate arithmetic hArithmetic true (some copyMotion) f)

/-- Install the primary and weighted schedules and the restoring copy-parent
controller. The forwarding certificate covers every native procedure and the
ordinary leaves the value dispatcher leaves in place. -/
noncomputable def withCopySchedules (cap : α → ℕ)
    (capSpace : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2)
    (decode : B → Option Dig)
    (decodeSpace : ComputableInSpace decode eb (encOption encDig) fun x => (eb x).length)
    (encode : Dig → B)
    (encodeSpace : ComputableInSpace encode encDig eb fun x => (encDig x).length)
    (decodeParent : B → CopyParentRead.Answer Dig)
    (parentSpace : ComputableInSpace decodeParent eb (encFinite (CopyParentRead.Answer Dig))
      fun x => (eb x).length)
    (detector : ScopedPort × ℕ → Call Q)
    (detectorSpace : ComputableInSpace detector encCopyDetectorAddress (encCall eq)
      fun x => (encCopyDetectorAddress x).length)
    (copyMotion : CopyMotion es eb) := by
  let host := dispatchSystem P layout p rounds l N rate arithmetic hArithmetic
    (copyEnabled := true) (motion := some copyMotion)
  let lower := copyLowerRoute p rounds l N rate arithmetic detector
  let lowerSpace := copyLowerRoute_space p rounds l N rate arithmetic hArithmetic
    detector detectorSpace
  let primary := copyReadConfigure P layout p rounds l N rate arithmetic hArithmetic true cap
  let primarySpace := copyReadConfigure_space P layout p rounds l N rate arithmetic hArithmetic
    true cap capSpace
  let first := CopySchedule.withSchedule true rounds (isNumericRoot true) (isNumericRoot_space true)
    host copyLowerIdle decode decodeSpace encode encodeSpace lower lowerSpace primary primarySpace
  let firstForward := CopySchedule.withSchedule_forwarding true rounds
    (isNumericRoot true) (isNumericRoot_space true) host copyLowerIdle
    decode decodeSpace encode encodeSpace lower lowerSpace primary primarySpace
  let _ := first.finite
  let eq₀ := encCall eq
  let eq₁ := CopySchedule.encRequest eq₀ true rounds
  let label : Call Q ⊕ Option (copyWeightedExpr true rounds).RelativeOperandCall → Bool :=
    Sum.elim (isNumericRoot false) (fun _ => false)
  have labelSpace : ComputableInSpace label eq₁ encBool fun x => (eq₁ x).length :=
    sumElim (isNumericRoot_space false) (budget_const false)
  let idle₁ : Call Q ⊕ Option (copyWeightedExpr true rounds).RelativeOperandCall :=
    .inl copyLowerIdle
  let address := encCopyReadAddress m
  let regs := encParameters ep
  let firstArgs := CopySchedule.encArgs regs m true rounds
  let call := budget_comp_linear lowerSpace
    (budget_prod (fst firstArgs address).fst' (snd firstArgs address))
  let waiting (frames : List first.Frame) :=
    CopySchedule.hostWaiting true rounds host copyLowerIdle frames
  let trail := encList (encRelativeScheduledRequest (copyWeightedExpr false rounds))
  let enc := encPair (encList first.encFrame) trail
  let configure := copyReadConfigure P layout p rounds l N rate arithmetic hArithmetic false cap
  let configureSpace := copyReadConfigure_space P layout p rounds l N rate arithmetic hArithmetic
    false cap capSpace
  let V (x : _ × α) := (enc x.1).length + (ea x.2).length.log2
  have cover : CoversContext enc ea V := .refl _
  have input : (fun x : _ × α => (ea x.2).length.log2) ≼ V :=
    .of_le fun _ => Nat.le_add_left _ _
  let reads := budget_registers cover
  have projected := budget_comp_linear
    (CopySchedule.hostWaiting_space true rounds host copyLowerIdle (encOption first.encZ))
    reads.fst'
  let nextCall (x : ((Par × Decision) × Option (RowCallData m ×
      (copyWeightedExpr true rounds).ScheduleContext)) × ((RowCallData m ⊕ ℕ) × ℕ)) :=
    let ((hostArgs, _), address) := x
    (Sum.inl (lower (hostArgs, address)) :
      Call Q ⊕ Option (copyWeightedExpr true rounds).RelativeOperandCall)
  let nextCallSpace := budget_sumInl
    (encC := encRelativeScheduledRequest (copyWeightedExpr true rounds)) call
  let secondary (x : (List first.Frame ×
      List (Option (copyWeightedExpr false rounds).RelativeOperandCall)) × α) :=
    configure ((waiting x.1.1, x.1.2), x.2)
  let secondarySpace := budget_let (S := fun a => (ea a).length.log2)
    (budget_prod projected reads.snd') configureSpace cover input
  let both := CopySchedule.withSchedule false rounds label labelSpace first idle₁
    decode decodeSpace encode encodeSpace nextCall nextCallSpace secondary secondarySpace
  let secondForward := CopySchedule.withSchedule_forwarding false rounds label labelSpace
    first idle₁ decode decodeSpace encode encodeSpace nextCall nextCallSpace
        secondary secondarySpace
  let eu := CopySchedule.encRequest eq₁ false rounds
  let entry₁ : Call Q ⊕ Option (copyWeightedExpr true rounds).RelativeOperandCall → Bool :=
    Sum.elim isCopyEntry (fun _ => false)
  let entry : (Call Q ⊕ Option (copyWeightedExpr true rounds).RelativeOperandCall) ⊕
      Option (copyWeightedExpr false rounds).RelativeOperandCall → Bool :=
    Sum.elim entry₁ (fun _ => false)
  have entrySpace : ComputableInSpace entry eu encBool fun x => (eu x).length :=
    sumElim (sumElim (isCopyEntry_space eq) (budget_const false)) (budget_const false)
  let parentRoute (action : CopyParentRead.Request) :
      (Call Q ⊕ Option (copyWeightedExpr true rounds).RelativeOperandCall) ⊕
        Option (copyWeightedExpr false rounds).RelativeOperandCall :=
    .inl (.inl (copyAction action))
  let full := CopyParentRead.withHostStack both entry entrySpace zeroDig parentRoute
    decodeParent parentSpace encode encodeSpace
  let parentForward := CopyParentRead.withHostStack_forwarding both entry entrySpace zeroDig
    parentRoute decodeParent parentSpace encode encodeSpace
  let dispatch := dispatchForwarding P layout p rounds l N rate arithmetic hArithmetic
    true (some copyMotion)
  let outer := parentForward.comp (secondForward.comp firstForward)
  let forward := outer.comp dispatch
  have outerAdmits (q : Q) : outer.admits (.inl q) := by
    change (false = false ∧ false = false) ∧ parentForward.admits (.inl (.inl (.inl q)))
    rw [CopyParentRead.withHostStack_forwarding_admits]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  have scopedAdmits (child : ScopedPort) : outer.admits (.inr (.inr child)) := by
    change (false = false ∧ false = false) ∧
      parentForward.admits (.inl (.inl (.inr (.inr child))))
    rw [CopyParentRead.withHostStack_forwarding_admits]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  have actionAdmits (action : CopyParentRead.Request) : outer.admits (copyAction action) := by
    change (false = false ∧ false = false) ∧ parentForward.admits (parentRoute action)
    rw [CopyParentRead.withHostStack_forwarding_admits]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  have admits (q : Q) : forward.admits q ↔ P.kind q ≠ none ∨ layout.intercept q = false := by
    change (P.kind q ≠ none ∨ layout.intercept q = false) ∧ outer.admits (.inl q) ↔ _
    simp [outerAdmits]
  have fresh (q : Call Q) : outer.frame (q, none) = (.inl (.inl q), none) := by
    change parentForward.frame (.inl (.inl q), none) = _
    rw [CopyParentRead.withHostStack_forwarding_empty]
  have tagged (q : Call Q) : outer.request q = .inl (.inl q) :=
    (outer.frame_request (q, none)).symm.trans (congrArg Prod.fst (fresh q))
  have outerFresh (q : Call Q) : outer.frame (q, none) = (outer.request q, none) := by
    rw [fresh, tagged]
  have actionInjective : Function.Injective (outer.request ∘ copyAction) := by
    intro x y h
    change outer.request (copyAction x) = outer.request (copyAction y) at h
    rw [tagged, tagged] at h
    cases x <;> cases y <;> simp [copyAction] at h ⊢
  have actions : outer.request ∘ copyAction = parentRoute := funext fun action =>
    tagged (copyAction action)
  let parentEntry := CopyParentRead.withHostStack_entryRun both entry entrySpace zeroDig
    parentRoute decodeParent parentSpace encode encodeSpace (.inl (.inl (.inr (.inl (.inl true)))))
    rfl
  let parent : CopyParentRead.EntryRun full (outer.request (.inr (.inl (.inl true))))
      (outer.request ∘ copyAction) zeroDig :=
    parentEntry.relabel (tagged _).symm actions.symm
  have codecs : parent.decode = decodeParent ∧ parent.encode = encode :=
    CopyParentRead.withHostStack_entryRun_codecs both entry entrySpace zeroDig parentRoute
      decodeParent parentSpace encode encodeSpace (.inl (.inl (.inr (.inl (.inl true))))) rfl
  let primaryLift := parentForward.comp secondForward
  let certified₀ := CopySchedule.withSchedule_root_calls true rounds
    (isNumericRoot true) (isNumericRoot_space true) host copyLowerIdle
    decode decodeSpace encode encodeSpace lower lowerSpace primary primarySpace
    primaryLift (copyNumericRoot true) rfl
  let certified₁ := CopySchedule.withSchedule_root_calls false rounds
    label labelSpace first idle₁ decode decodeSpace encode encodeSpace
    nextCall nextCallSpace secondary secondarySpace parentForward (.inl (copyNumericRoot false)) rfl
  let C₀ := certified₀.choose
  let C₁ := certified₁.choose
  have execute₀ := certified₀.choose_spec
  have execute₁ := certified₁.choose_spec
  have numeric (variant : Bool) :
      CopyNumericRun P layout p rounds l N rate arithmetic hArithmetic full copyMotion outer
        cap decode encode detector variant := by
    cases variant with
    | true =>
      refine ⟨2 * (eq₁ (.inl (copyNumericRoot true))).length + C₀, primaryLift.factor, ?_⟩
      intro a waiting owner value detect s W reserve AnswerOk base owners hostArgs root history
        budget _ howner role fits codec good stateRoom idleRoom room callback
      let stable (stack : List full.Frame) := history stack = history waiting
      have keeps (r : _ ⊕ Option (copyWeightedExpr true rounds).RelativeOperandCall)
          (z : Option (Σ k, (first.proc k).Z)) (stack : List full.Frame)
          (active : r.elim (isNumericRoot true) (fun _ => true) = true) :
          stable stack → stable (primaryLift.frame (r, z) :: stack) := by
        intro ready
        change ((firstForward.waiting (primaryLift.waiting
          (primaryLift.frame (r, z) :: stack))).filter fun f => !(isNumericRoot true f.1)) = _
        rw [primaryLift.push]
        cases r with
        | inl rq =>
          change isNumericRoot true rq = true at active
          change (((rq, none) :: outer.waiting stack).filter fun f =>
            !(isNumericRoot true f.1)) = history waiting
          simpa only [List.filter_cons, active, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte] using ready
        | inr rq => exact ready
      have entryAdmit : primaryLift.admits (.inl (copyNumericRoot true)) := by
        change false = false ∧ parentForward.admits (.inl (.inl (copyNumericRoot true)))
        rw [CopyParentRead.withHostStack_forwarding_admits]
        exact ⟨rfl, rfl⟩
      have operandAdmits (r : Option (copyWeightedExpr true rounds).RelativeOperandCall) :
          primaryLift.admits (.inr r) := by
        change false = false ∧ parentForward.admits (.inl (.inr r))
        rw [CopyParentRead.withHostStack_forwarding_admits]
        exact ⟨rfl, rfl⟩
      have configured :
          primary ((owners, []), a) =
            some (owner.child, ScheduleContext.root (copyWeightedExpr true rounds) (cap a)
              owner.place) := by
        change copyReadReplay true rounds (cap a)
          (copyNumericOwner P layout p rounds l N rate arithmetic hArithmetic
            (copyEnabled := true) (motion := some copyMotion) owners a) [] = _
        rw [howner]
        exact copyReadReplay_root true rounds (cap a) owner role fits
      have width : primaryLift.factor *
          (2 * (eq₁ (.inl (copyNumericRoot true))).length + 66 * owner.place + C₀) +
            reserve ≤ W := by
        dsimp only [budget] at room
        rwa [Nat.add_comm (2 * _), Nat.add_assoc]
      have ran := execute₀ a waiting owner.child (cap a) owner.place value detect s W reserve
        AnswerOk stable entryAdmit operandAdmits rfl keeps codec good configured fits stateRoom
        idleRoom width (fun fs ts c r h => copyReadReplay_cons true rounds (cap a) _ ts r h)
        (fun i j stack leaf bound ready => callback i j stack leaf bound ready)
      dsimp only [] at ran
      rwa [Nat.add_comm (2 * _), Nat.add_assoc] at ran
    | false =>
      let fixed := 2 * (eu (.inl (.inl (copyNumericRoot false)))).length + C₁
      refine ⟨fixed, parentForward.factor, ?_⟩
      intro a waiting owner value detect s W reserve AnswerOk base owners hostArgs root history
        budget readFrame howner role fits codec good stateRoom idleRoom room callback
      let stable (stack : List full.Frame) := history stack = history waiting
      have keeps (r : _ ⊕ Option (copyWeightedExpr false rounds).RelativeOperandCall)
          (z : Option (Σ k, (both.proc k).Z)) (stack : List full.Frame)
          (active : r.elim label (fun _ => true) = true) :
          stable stack → stable (parentForward.frame (r, z) :: stack) := by
        intro ready
        change (((secondForward.comp firstForward).waiting (parentForward.waiting
          (parentForward.frame (r, z) :: stack))).filter fun f => !(isNumericRoot false f.1)) = _
        rw [parentForward.push]
        rcases r with (rq | rq) | rq
        · change isNumericRoot false rq = true at active
          change (((rq, none) :: outer.waiting stack).filter fun f =>
            !(isNumericRoot false f.1)) = history waiting
          simpa only [List.filter_cons, active, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte] using ready
        · exact ready
        · exact ready
      have entryAdmit : parentForward.admits (.inl (.inl (copyNumericRoot false))) := by
        rw [CopyParentRead.withHostStack_forwarding_admits]
        rfl
      have operandAdmits (r : Option (copyWeightedExpr false rounds).RelativeOperandCall) :
          parentForward.admits (.inr r) := by
        rw [CopyParentRead.withHostStack_forwarding_admits]
        rfl
      have configured :
          secondary ((secondForward.waiting (parentForward.waiting waiting), []), a) =
            some (owner.child, ScheduleContext.root (copyWeightedExpr false rounds) (cap a)
              owner.place) := by
        change copyReadReplay false rounds (cap a)
          (copyNumericOwner P layout p rounds l N rate arithmetic hArithmetic
            (copyEnabled := true) (motion := some copyMotion) owners a) [] = _
        rw [howner]
        exact copyReadReplay_root false rounds (cap a) owner role fits
      let firstOwners := secondForward.waiting (parentForward.waiting waiting)
      have args :
          (first.par ((((firstOwners.headD (idle₁, none)).1), firstOwners.tail), a)).1 =
            hostArgs := by
        cases waiting with
        | nil => simp at readFrame
        | cons f fs =>
          have head : f.1 = .inl (.inl (copyAction .read)) :=
            (Option.some.inj readFrame).trans (tagged _)
          have erased : parentForward.waiting (f :: fs) =
              (f.1, none) :: parentForward.waiting fs := by
            have erasedHead : parentForward.waiting (f :: fs) =
                parentForward.waiting ((f.1, none) :: fs) := by
              rw [← parentForward.waiting_erase (f :: fs),
                ← parentForward.waiting_erase ((f.1, none) :: fs)]
              rfl
            have pushed := parentForward.push (f.1, none) fs
            rw [CopyParentRead.withHostStack_forwarding_empty] at pushed
            exact erasedHead.trans pushed
          have firstHead : firstOwners =
              (.inl (copyAction .read), none) ::
                secondForward.waiting (parentForward.waiting fs) := by
            change secondForward.waiting (parentForward.waiting (f :: fs)) = _
            rw [erased, head]
            rfl
          have project : owners = (copyAction .read, none) :: outer.waiting fs := by
            change ((secondForward.comp firstForward).waiting
              (parentForward.waiting (f :: fs))) = _
            rw [erased, head]
            rfl
          dsimp only [hostArgs]
          rw [firstHead, project]
          rfl
      have width : parentForward.factor *
          (2 * (eu (.inl (.inl (copyNumericRoot false)))).length + 66 * owner.place + C₁) +
            reserve ≤ W := by
        dsimp only [budget] at room
        rwa [Nat.add_comm (2 * _), Nat.add_assoc]
      have ran := execute₁ a waiting owner.child (cap a) owner.place value detect s W reserve
        AnswerOk stable entryAdmit operandAdmits rfl keeps codec good configured fits stateRoom
        idleRoom width (fun fs ts c r h => copyReadReplay_cons false rounds (cap a) _ ts r h)
        (fun i j stack leaf bound ready => by
          change Calls full.body full.encFrame es a W stack
            ((outer.frame (lower (_, (i.lowerAddress owner.child, j)), none), none), s)
            (parentForward.factor * (66 * j) + reserve)
            (encode (CopyWeightedInput.readDigit value detect i j), s) AnswerOk
          rw [args]
          exact callback i j stack leaf bound ready)
      dsimp only [] at ran
      rwa [Nat.add_comm (2 * _), Nat.add_assoc] at ran
  exact (⟨full,
    ⟨forward, admits, outer, outerAdmits, scopedAdmits, actionAdmits,
      actionInjective, outerFresh, parent, codecs, numeric, fun _ => rfl⟩⟩ :
    Σ S : ProcSystem ea (CopySchedule.encArgs firstArgs m false rounds) eu eb es,
      CopyForwarding P layout p rounds l N rate arithmetic hArithmetic S
        cap decode encode detector decodeParent copyMotion)

/-- A recognized value request that was a leaf starts the operand dispatcher. -/
theorem system_operand_kind (ordinary : Q) (value : layout.intercept ordinary = true)
    (nativeLeaf : P.kind ordinary = none) :
    (sys).kind (.inl ordinary) = some operandTag := by
  change kind P layout (.inl ordinary) = some (Sum.inr ())
  simp only [kind, value, nativeLeaf, Option.isNone_none, Bool.and_self, ↓reduceIte]

private theorem valueProc_runsTo (zero : B) (args : Par × Decision)
    (oracle : Call Q → S → B × S) (s : S) :
    let proc := valueProc (ep := ep) (eq := eq) (eb := eb) zero
    proc.raw.RunsTo args oracle (proc.start args, none) s
      (if args.2 = some none then (zero, s) else oracle (args.2.route) s) := by
  intro proc
  have run := proc.runsTo_raw args oracle s
  suffices value : (proc.script args).run oracle s =
      (if args.2 = some none then (zero, s) else oracle (args.2.route) s) by
    rwa [value] at run
  dsimp only [proc, valueProc]
  rw [Proc.run_guard]
  cases choice : args.2 with
  | none => simp [choice, Proc.run_ask]
  | some selected =>
    cases selected <;> simp [choice, Proc.run_ask]

/-- The dispatcher either returns zero or forwards the reply of its one outgoing call. -/
theorem system_operand_runsTo (a : α) (waiting : List (sys).Frame) (route : Call Q)
    (oracle : Call Q → S → B × S) (s : S) :
    let args := (sys).par ((route, waiting), a)
    let k := (sys).proc operandTag
    k.RunsTo args oracle (k.start args, none) s
      (match args.2 with
       | none => oracle (.inr (.inl (.inl false))) s
       | some none => (layout.zero, s)
       | some (some (.inl (.inl ()))) => oracle (.inr (.inl (.inl true))) s
       | some (some (.inl (.inr primary))) => oracle (copyNumericRoot primary) s
       | some (some (.inr child)) => oracle (.inr (.inr (ScopedPort.ofOperand child))) s) := by
  intro args k
  have run := valueProc_runsTo (ep := ep) (eq := eq) (eb := eb) layout.zero args oracle s
  change (valueProc (ep := ep) (eq := eq) (eb := eb) layout.zero).raw.RunsTo args oracle
    ((valueProc (ep := ep) (eq := eq) (eb := eb) layout.zero).start args, none) s _
  cases decision : args.2 with
  | none => simpa [decision, Decision.route] using run
  | some selected =>
    rcases selected with _ | ((u | primary) | child) <;>
      simpa [decision, Decision.route] using run

/-- The copy read action is a one-call procedure on the operand dispatcher. -/
theorem system_copyRead_kind :
    (sys).kind (copyAction .read) = some operandTag := by
  simp [dispatchSystem, kind, isCopyRead, copyAction, operandKind]

/-- The selected read consults its copy owner to pick the arithmetic entry. -/
theorem system_copyRead_decision {copyEnabled : Bool} {motion : Option (CopyMotion es eb)}
    (a : α) (waiting : List
      (dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).Frame)
    (q : CopyValueRead m)
    (owner : copyNumericOwner P layout p rounds l N rate arithmetic hArithmetic
      (copyEnabled := copyEnabled) (motion := motion) ((copyAction .read, none) :: waiting) a =
        some q) :
    ((dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).par
      ((copyAction .read, waiting), a)).2 =
        some (some (.inl (.inr (decide (q.symbol = 0))))) := by
  change (ownedCopy P layout waiting).bind _ = some q at owner
  cases h : ownedCopy P layout waiting with
  | none => simp [h] at owner
  | some context =>
    simp only [h, Option.bind_some] at owner
    simp [dispatchSystem, copyAction, project, h, isCopyRead, copyRootDecision, owner]

/-- A resolved read asks for the numeric root selected by the source symbol
and forwards that root's reply on the same live state. -/
theorem system_copyRead_runsTo (a : α) (waiting : List (sys).Frame)
    (q : CopyValueRead m)
    (owner : copyReadOwner P layout p rounds l N rate arithmetic hArithmetic waiting a = some q)
    (oracle : Call Q → S → B × S) (s : S) :
    let args := (sys).par ((copyAction .read, waiting), a)
    let k := (sys).proc operandTag
    k.RunsTo args oracle (k.start args, none) s
      (oracle (copyNumericRoot (decide (q.symbol = 0))) s) := by
  have decision := system_copyRead_decision P layout p rounds l N rate arithmetic hArithmetic
    (copyEnabled := false) (motion := none) a waiting q owner
  have run := system_operand_runsTo P layout p rounds l N rate arithmetic hArithmetic
    a waiting (copyAction .read) oracle s
  simpa only [decision] using run

/-- At suspension only a local tag or a compact child address is saved
as the outgoing request. The dispatcher's local frame is empty. -/
theorem system_operand_saves (a : α) (waiting : List (sys).Frame) (ordinary : Q)
    {z : ((sys).proc operandTag).Z} {req : Call Q} :
    let args := (sys).par ((.inl ordinary, waiting), a)
    let k := (sys).proc operandTag
    k.Saves args z req →
      (k.enc z).length = 0 ∧
        (args.2 = none ∧ req = .inr (.inl (.inl false)) ∨
          (args.2 = some (some (.inl (.inl ()))) ∧ req = .inr (.inl (.inl true))) ∨
          (∃ primary, args.2 = some (some (.inl (.inr primary))) ∧
            req = copyNumericRoot primary) ∨
          ∃ child, args.2 = some (some (.inr child)) ∧
            req = .inr (.inr (ScopedPort.ofOperand child))) := by
  intro args k saved
  have shape : (if args.2.elim true Option.isSome then req = args.2.route else False) := saved
  refine ⟨rfl, ?_⟩
  cases decision : args.2 with
  | none => exact Or.inl ⟨rfl, by simpa [decision, Decision.route] using shape⟩
  | some opt =>
    rcases opt with _ | ((u | primary) | child)
    · simp [decision] at shape
    · exact Or.inr (Or.inl ⟨rfl, by simpa [decision, Decision.route] using shape⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl, by simpa [decision, Decision.route] using shape⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, rfl, by simpa [decision, Decision.route] using shape⟩))

/-- A fallback removes the dispatch frame before invoking the older leaf.
The original operand request and waiting contribution enter the leaf together. -/
theorem system_fallback_leaf (a : α) (waiting : List (sys).Frame) (s : S)
    (ordinary : Q) (saved : (sys).Frame) (owned : saved.1 = .inl ordinary)
    (value : layout.intercept ordinary = true) :
    (sys).leaf ((((.inr (.inl (.inl false)), saved :: waiting), s), a)) =
      P.leaf ((((ordinary, older waiting), s), a)) := by
  change ((project P layout (.inr (.inl (.inl false)), saved :: waiting)).elim (layout.zero, s)
    (fun projected => P.leaf ((projected, s), a))) = _
  have destination : project P layout (.inr (.inl (.inl false)), saved :: waiting) =
      some (ordinary, older waiting) := by
    change (fallbackRequest layout saved.1).map (·, waitingFrames P layout waiting) = _
    rw [owned]
    simp [fallbackRequest, value, ordinaryWaiting]
  rw [destination]
  rfl

/-- The numeric place authorized by the two latest waiting requests. A missing
contribution or a malformed operand displacement supplies no place. -/
def waitingPlace (copyEnabled : Bool := false) (motion : Option (CopyMotion es eb) := none)
    (waiting : List
      (dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).Frame) :
    Option ℕ :=
  valueClock (replayWaiting P layout waiting).1

private theorem replayWaiting_filter_numericRoot (primary : Bool)
    (waiting : List (Frame P layout)) :
    replayWaiting P layout (waiting.filter fun f => !(isNumericRoot primary f.1)) =
      replayWaiting P layout waiting := by
  induction waiting with
  | nil => rfl
  | cons frame waiting ih =>
    cases tagged : isNumericRoot primary frame.1 with
    | false =>
      simp only [List.filter_cons, tagged, Bool.not_false, ↓reduceIte]
      change pushScope P layout frame.1 (replayWaiting P layout
        (waiting.filter fun f => !(isNumericRoot primary f.1))) =
          pushScope P layout frame.1 (replayWaiting P layout waiting)
      rw [ih]
    | true =>
      simp only [List.filter_cons, tagged, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih]
      change replayWaiting P layout waiting =
        pushScope P layout frame.1 (replayWaiting P layout waiting)
      obtain ⟨req, _⟩ := frame
      rcases req with q | (localCall | scope)
      · simp [isNumericRoot] at tagged
      · rfl
      · simp [isNumericRoot] at tagged

/-- Arithmetic root frames leave the dispatcher clock and ordinary projection
unchanged. A lower copy callback can use the owner's original request history. -/
theorem copyNumeric_history_replay {copyEnabled : Bool} {motion : Option (CopyMotion es eb)}
    (primary : Bool) (before after : List
      (dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).Frame)
    (same : after.filter (fun f => !(isNumericRoot primary f.1)) =
      before.filter (fun f => !(isNumericRoot primary f.1))) :
    waitingPlace P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion after =
      waitingPlace P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion before ∧
      older after = older before := by
  change List (Frame P layout) at before after
  have replay : replayWaiting P layout after = replayWaiting P layout before :=
    (replayWaiting_filter_numericRoot P layout primary after).symm.trans
      ((congrArg (replayWaiting P layout) same).trans
        (replayWaiting_filter_numericRoot P layout primary before))
  change valueClock (replayWaiting P layout after).1 =
      valueClock (replayWaiting P layout before).1 ∧
    (replayWaiting P layout after).2 = (replayWaiting P layout before).2
  exact ⟨congrArg (fun r : ReplayState P => valueClock r.1) replay, congrArg Prod.snd replay⟩

/-- A scoped child inherits the displacement in its operand and the origin in
the immediately waiting contribution. -/
theorem waitingPlace_operand {copyEnabled : Bool} {motion : Option (CopyMotion es eb)}
    (first second :
      (dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).Frame)
    (waiting : List
      (dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).Frame)
    {operand contribution : Q} {origin : ℕ} {offset : IndexedDigitOffset}
    (ho : first.1 = .inl operand) (hc : second.1 = .inl contribution)
    (hoperand : layout.digitReplay operand = some (.inr offset))
    (hcontribution : layout.digitReplay contribution = some (.inl origin)) :
    waitingPlace P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion
      (first :: second :: waiting) =
      replayValuePlace origin offset := by
  change valueClock (pushScope P layout first.1
    (pushScope P layout second.1 (replayWaiting P layout waiting))).1 = _
  rw [ho, hc]
  change valueClock (advanceClock
    (advanceClock (replayWaiting P layout waiting).1 (layout.digitReplay contribution))
    (layout.digitReplay operand)) = _
  rw [hoperand, hcontribution]
  cases read : replayValuePlace origin offset <;>
    simp [advanceClock, originClock, valueClock, read]

/-- The selected copy read and the dispatcher's clock agree when the operand
and its contribution are the two newest ordinary requests. -/
theorem waitingPlace_copyValueRead {copyEnabled : Bool} {motion : Option (CopyMotion es eb)}
    (first second :
      (dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).Frame)
    (waiting : List
      (dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).Frame)
    {operand contribution : Q} {i : Parameters m K} {origin : ContributionStack.Call}
    {read : CopyValueRead m}
    (ho : first.1 = .inl operand) (hc : second.1 = .inl contribution)
    (hoperand : layout.digitReplay operand = i.current.digitReplay)
    (hcontribution : layout.digitReplay contribution = some (.inl origin.place))
    (owned : i.call = some origin) (selected : i.copyValueRead p rounds l N rate = some read) :
    waitingPlace P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion
      (first :: second :: waiting) = some read.place := by
  obtain ⟨_, call, offset, _, _, chosen, digit, place, _⟩ :=
    Parameters.copyValueRead_spec p rounds l N rate selected
  have same : call = origin := Option.some.inj (chosen.symm.trans owned)
  subst call
  exact (waitingPlace_operand P layout p rounds l N rate arithmetic hArithmetic
    first second waiting ho hc (hoperand.trans digit) hcontribution).trans place

/-- A selected child executes an ordinary numeric root under its expanded descriptor
scope. Both the root and its arithmetic descendants replay the same waiting scope. -/
theorem system_child_parameters (a : α)
    (copyEnabled : Bool := false) (motion : Option (CopyMotion es eb) := none)
    (waiting : List
      (dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).Frame)
    (child : ScopedPort)
    (place : ℕ)
    (replay : (waitingPlace P layout p rounds l N rate arithmetic hArithmetic
      (copyEnabled := copyEnabled) (motion := motion) waiting).bind
      child.placeAt = some place) :
    ((dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).par
      ((.inr (.inr child), waiting), a)).1 =
      P.par ((layout.scopedEntry (child.detector, child.atPlace place),
        scopeFrames P layout child.copyOffset.isSome (child.atPlace place) ++ older waiting),
        a) := by
  change (valueClock (replayWaiting P layout waiting).1).bind child.placeAt = some place at replay
  simp [dispatchSystem, project, projectChild, resolvedChild, replay, scopedTrace,
    ordinaryWaiting, waitingFrames]

/-- An arithmetic descendant sees the same replay scope after its numeric root
is suspended, with the numeric entry ahead of the two scope requests. -/
theorem system_child_waiting {copyEnabled : Bool} {motion : Option (CopyMotion es eb)}
    (waiting : List
      (dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).Frame)
    (child : ScopedPort) (place : ℕ)
    (replay : (waitingPlace P layout p rounds l N rate arithmetic hArithmetic
      copyEnabled motion waiting).bind child.placeAt = some place)
    (saved : Option (Σ k, ((dispatchSystem P layout p rounds l N rate arithmetic hArithmetic
      copyEnabled motion).proc k).Z)) :
    older ((.inr (.inr child), saved) :: waiting) =
      (layout.scopedEntry (child.detector, child.atPlace place), none) ::
        (scopeFrames P layout child.copyOffset.isSome (child.atPlace place) ++ older waiting) := by
  change (valueClock (replayWaiting P layout waiting).1).bind child.placeAt = some place at replay
  change (pushScope P layout (.inr (.inr child)) (replayWaiting P layout waiting)).2 = _
  change (resolvedChild child (replayWaiting P layout waiting).1).elim _
    (fun q => (layout.scopedEntry q.2, none) :: (scopeFrames P layout q.1 q.2.2 ++ _)) = _
  rw [resolvedChild, replay]
  rfl


/-- A scoped copy callback enters its selected row port or detector under the
copy scope. Suspending the child exposes that same scope to its recursive calls. -/
theorem system_copyCallback_replay {copyEnabled : Bool} {motion : Option (CopyMotion es eb)}
    (a : α) (waiting : List
      (dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).Frame)
    (origin : ContributionStack.Call) (read : CopyValueRead m) (detector : Option ℕ)
    (place : ℕ)
    (clock : waitingPlace P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion
      waiting = some read.place) :
    let base := dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion
    let child : ScopedPort :=
      { ScopedPort.copy origin.descriptor read.child.port read.place place with
        detector := detector }
    let entry := layout.scopedEntry (detector, ⟨origin.descriptor, read.child.port, place⟩)
    let scope := (copyValueScope (K := K) origin.descriptor read.child.port).map
      fun req => (layout.scope req, none)
    let history := scope ++ older waiting
    (base.par ((.inr (.inr child), waiting), a)).1 = P.par ((entry, history), a) ∧
      ∀ saved : Option (Σ k, (base.proc k).Z),
        older ((.inr (.inr child), saved) :: waiting) = (entry, none) :: history := by
  intro base child entry scope history
  have replay : (waitingPlace P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion
      waiting).bind child.placeAt = some place := by
    rw [clock, Option.bind_some]
    exact ScopedPort.copy_placeAt origin.descriptor read.child.port read.place place detector
  have isCopy : child.copyOffset.isSome = true := by
    change (IndexedDigitOffset.ofRequest read.place (some (1, place))).isSome = true
    simp [IndexedDigitOffset.ofRequest]
  have shaped : layout.scopedEntry (child.detector, child.atPlace place) = entry := rfl
  have expanded : scopeFrames P layout child.copyOffset.isSome (child.atPlace place) = scope := by
    rw [isCopy]
    rfl
  constructor
  · rw [system_child_parameters P layout p rounds l N rate arithmetic hArithmetic a
      copyEnabled motion waiting child place replay, shaped, expanded]
  · intro saved
    rw [system_child_waiting P layout p rounds l N rate arithmetic hArithmetic
      (copyEnabled := copyEnabled) (motion := motion) waiting child place replay saved,
      shaped, expanded]

/-- Replaying either copy callback enters the lower descriptor scope. The
source group's rank drop pays for the scheduled digit place and a frame fee. -/
theorem system_copyCallback_rank {copyEnabled : Bool} {motion : Option (CopyMotion es eb)}
    (rowContext : List P.Frame → α → Context m)
    (replay : Context.ScopeReplay p rounds N rowContext (fun r => (layout.scope r, none)))
    (a : α) (waiting : List
      (dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).Frame)
    {i : Parameters m K} {origin : ContributionStack.Call} {read : CopyValueRead m}
    (own : i.call = some origin) (selected : i.copyValueRead p rounds l N rate = some read)
    (context : rowContext (older waiting) a = i.context) (valid : i.forward.base.ValidGroup)
    (detector : Option ℕ) (place : ℕ)
    (clock : waitingPlace P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion
      waiting = some read.place) :
    let base := dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion
    let child : ScopedPort :=
      { ScopedPort.copy origin.descriptor read.child.port read.place place with
        detector := detector }
    let entry := layout.scopedEntry (detector, ⟨origin.descriptor, read.child.port, place⟩)
    let scope := (copyValueScope (K := K) origin.descriptor read.child.port).map
      fun req => (layout.scope req, none)
    let history := scope ++ older waiting
    let target : Context m := ⟨i.context.modulus, i.context.roof, some (Row.ofCall read.child)⟩
    (base.par ((.inr (.inr child), waiting), a)).1 = P.par ((entry, history), a) ∧
      rowContext history a = target ∧
      ∃ r : Row m, i.context.row = some r ∧
        ∀ tier : Fin 2048, r.slack + target.rankAt tier ≤ i.rank ∧
          ∀ scale coefficient fee gap : ℕ, place ≤ read.place + gap →
            fee + scale * (20 + gap) ≤ coefficient * r.slack →
            fee + (scale * place + coefficient * target.rankAt tier) ≤
              scale * origin.place + coefficient * i.rank := by
  intro base child entry scope history target
  obtain ⟨r, source, _, row, chosen, _, _, _, installed, allowance⟩ :=
    Parameters.copyValueRead_rank p rounds l N rate selected valid
  have sourceEq : source = origin := Option.some.inj (chosen.symm.trans own)
  subst source
  refine ⟨(system_copyCallback_replay P layout p rounds l N rate arithmetic hArithmetic
    a waiting origin read detector place clock).1, ?_, r, row, ?_⟩
  · change rowContext (scope ++ older waiting) a = target
    rw [replay.prepend, context]
    exact installed
  · intro tier
    obtain ⟨drop, pay⟩ := allowance tier
    refine ⟨drop, fun scale coefficient fee gap hplace hfee => ?_⟩
    rw [Nat.mul_add] at hfee
    have paid := pay scale coefficient (fee + scale * gap) (by omega)
    have shifted := Nat.mul_le_mul_left scale hplace
    rw [Nat.mul_add] at shifted
    dsimp only [target] at *
    omega

section ForwardedChild

variable {copyEnabled : Bool} {motion : Option (CopyMotion es eb)}

local notation "dispatcher" =>
  dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion

variable {Par' Req' : Type} {ep' : Par' ↪ List Bool} {eq' : Req' ↪ List Bool}
  {T : ProcSystem ea ep' eq' eb es}

/-- The extra part of the caller's digit scale pays for encoding a backward
displacement. The lower call keeps its full scale at the decoded digit place. -/
theorem copyCallback_budget {base place gap scale slope frame fee lower : ℕ}
    (upper : place ≤ base + gap)
    (room : slope ≤ scale)
    (encoded : frame ≤ fee + (scale - slope) * (base - place)) :
    frame + (scale * place + lower) ≤
      slope * place + ((scale - slope) * (base + gap) + fee + lower) := by
  let extra := scale - slope
  have scaleEq : scale = slope + extra := by dsimp only [extra]; omega
  have balance : extra * place + extra * (base - place) ≤ extra * (base + gap) := by
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    omega
  change frame ≤ fee + extra * (base - place) at encoded
  calc
    frame + (scale * place + lower) =
        frame + (slope * place + extra * place + lower) := by
      nth_rw 1 [scaleEq]
      rw [Nat.add_mul]
    _ ≤ slope * place + (extra * (base + gap) + fee + lower) := by omega

/-- Bound the translated fresh frame at a copied row or detector. A backward
jump contributes only its displacement, while a forward jump uses the
scheduler's fixed lookahead. -/
theorem forwarded_copyCallback_charge (outer : (dispatcher).Forwarding T)
    (descriptor ordinal base place gap : ℕ) (detector : Option ℕ)
    (upper : place ≤ base + gap) :
    let q : ScopedPort :=
      { ScopedPort.copy descriptor ordinal base place with detector := detector }
    let entry := outer.frame (.inr (.inr q), none)
    let fee := outer.factor *
      (4 * (encNat descriptor).length + 4 * (encNat ordinal).length +
        4 * (encOption encNat detector).length + 2 * gap + 28)
    (T.encFrame entry).length + 1 ≤ fee + 2 * outer.factor * (base - place) := by
  intro q entry fee
  let distance := base - place + gap
  have h₀ : place ≤ base + distance := by dsimp only [distance]; omega
  have h₁ : base ≤ place + distance := by dsimp only [distance]; omega
  have size := ScopedPort.length_copy descriptor ordinal base place distance detector h₀ h₁
  have short : distance.size ≤ base - place + gap := by
    rw [← length_encNat_eq_size]
    exact length_encNat_le_self _
  have fit : ((dispatcher).encFrame (.inr (.inr q), none)).length + 1 ≤
      (4 * (encNat descriptor).length + 4 * (encNat ordinal).length +
        4 * (encOption encNat detector).length + 2 * gap + 28) + 2 * (base - place) := by
    change (encPair (encCall eq) (encOption (dispatcher).encZ)
      (.inr (.inr q), none)).length + 1 ≤ _
    simp only [length_encPair, encOption_none, List.length_nil, Nat.add_zero]
    change 2 * ((encScopedPort q).length + 2) + 1 + 1 ≤ _
    change (encScopedPort q).length ≤ _ at size
    omega
  have charged := (outer.charge (.inr (.inr q), none)).trans
    (Nat.mul_le_mul_left _ fit)
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm outer.factor 2] at charged
  exact charged

/-- The non-displacement part of a lower copy frame fits a uniform multiple of
the source slack when the detector index is from a bounded expression. -/
theorem forwarded_copyCallback_fee (outer : (dispatcher).Forwarding T)
    {i : Parameters m K} {origin : ContributionStack.Call} {read : CopyValueRead m}
    {source : Row m} (own : i.call = some origin)
    (selected : i.copyValueRead p rounds l N rate = some read)
    (row : i.context.row = some source) (portCap : 0 < N)
    (detector : Option ℕ) {detectorBits : ℕ}
    (indexBits : (encOption encNat detector).length ≤ detectorBits)
    (place gap : ℕ) (upper : place ≤ read.place + gap) :
    let q : ScopedPort := { ScopedPort.copy origin.descriptor read.child.port read.place place with
      detector := detector }
    let entry := outer.frame (.inr (.inr q), none)
    let width := 80 * l + 2 * N + kindCount m + 2
    let fee := outer.factor * (8 * width + 4 * N + 4 * detectorBits + 2 * gap + 28)
    (T.encFrame entry).length + 1 ≤
      fee * source.slack + 2 * outer.factor * (read.place - place) := by
  intro q entry width fee
  obtain ⟨r, first, _, target, parent, chosen, _, _, _, index, kind, child, _⟩ :=
    Parameters.copyValueRead_spec p rounds l N rate selected
  have sourceEq : r = source := Option.some.inj (parent.symm.trans row)
  have firstEq : first = origin := Option.some.inj (chosen.symm.trans own)
  subst r first
  have positive : 0 < source.slack := source.query.slack_pos
  have descSize : (encNat origin.descriptor).length ≤ 2 * width * source.slack := by
    have size := length_encNat_le_of_lt_two_pow
      (index.trans_le (descCount_le m l N source.slack))
    change (encNat origin.descriptor).length ≤ width * source.slack + width at size
    apply size.trans
    rw [show 2 * width * source.slack =
      width * source.slack + width * source.slack by ring]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right width positive) _
  have portEq := Desc.firstRowCall_port _ _ _ _ _ _ _ _ _ child
  have portSize : (encNat read.child.port).length ≤ N :=
    (length_encNat_le_self _).trans (portEq ▸ (Nat.mod_lt _ portCap).le)
  have fixed : 4 * (encNat origin.descriptor).length + 4 * (encNat read.child.port).length +
      4 * (encOption encNat detector).length + 2 * gap + 28 ≤
        (8 * width + 4 * N + 4 * detectorBits + 2 * gap + 28) * source.slack := by
    let fixedFee := 4 * N + 4 * detectorBits + 2 * gap + 28
    have parts : 8 * width + 4 * N + 4 * detectorBits + 2 * gap + 28 =
        8 * width + fixedFee := by dsimp only [fixedFee]; omega
    rw [parts, Nat.add_mul]
    have linear := Nat.le_mul_of_pos_right fixedFee positive
    have scaledDesc := Nat.mul_le_mul_left 4 descSize
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at scaledDesc
    change 4 * (encNat origin.descriptor).length ≤ (8 * width) * source.slack at scaledDesc
    dsimp only [fixedFee] at linear ⊢
    omega
  have scaled := Nat.mul_le_mul_left outer.factor fixed
  rw [← Nat.mul_assoc] at scaled
  exact (forwarded_copyCallback_charge P layout p rounds l N rate arithmetic hArithmetic
    outer origin.descriptor read.child.port read.place place gap detector upper).trans
      (Nat.add_le_add_right scaled _)

/-- The selected single-port child recovers its absolute place from the two
translated callers, even with copy schedules in the rest of the waiting stack. -/
theorem forwarded_child_replay
    (outer : (dispatcher).Forwarding T) (waiting : List T.Frame)
    (operandFrame contributionFrame : (dispatcher).Frame)
    {operand contribution : Q} {origin : ℕ} {offset : IndexedDigitOffset}
    (ho : operandFrame.1 = .inl operand) (hc : contributionFrame.1 = .inl contribution)
    (hoperand : layout.digitReplay operand = some (.inr offset))
    (hcontribution : layout.digitReplay contribution = some (.inl origin))
    (port : SinglePortOperand) (place : replayValuePlace origin offset = some port.place) :
    (waitingPlace P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion
      (outer.waiting (outer.frame operandFrame :: outer.frame contributionFrame :: waiting))).bind
      (ScopedPort.ofOperand port).placeAt = some port.place := by
  rw [outer.push, outer.push,
    waitingPlace_operand P layout p rounds l N rate arithmetic hArithmetic
      (operandFrame.1, none) (contributionFrame.1, none) (outer.waiting waiting)
      ho hc hoperand hcontribution, place]
  cases port
  rfl

/-- The selected numeric controller keeps its ordinary local state on the
extended stack. -/
def childKind (k : P.κ) : (dispatcher).κ := by
  change P.κ ⊕ Unit
  exact Sum.inl k

/-- Run a scoped child on the copied stack using the native row or detector
controller at the replayed place. Its arithmetic descendants can themselves use
the copy schedules, and each subcall pays the actual translated frame. -/
theorem forwarded_child_calls
    (outer : (dispatcher).Forwarding T) (a : α) (waiting : List T.Frame)
    (child : ScopedPort) (place : ℕ) (allowed : outer.admits (.inr (.inr child)))
    (replay : (waitingPlace P layout p rounds l N rate arithmetic hArithmetic
      (copyEnabled := copyEnabled) (motion := motion) (outer.waiting waiting)).bind
      child.placeAt = some place)
    (k : P.κ) (native : P.kind (layout.scopedEntry (child.detector, child.atPlace 0)) = some k)
    (oracle : Call Q → S → B × S) (s : S) (out : B × S) (W budget : ℕ)
    (Inv : S → Prop) (AnswerOk : B → Prop) :
    let route : Call Q := .inr (.inr child)
    let base := P.par ((layout.scopedEntry (child.detector, child.atPlace place),
      scopeFrames P layout child.copyOffset.isSome (child.atPlace place) ++
        older (outer.waiting waiting)), a)
    (P.proc k).RunsTo base (fun q => oracle (.inl q)) ((P.proc k).start base, none) s out →
    (T.encFrame (outer.frame (route, none))).length ≤ W →
    (∀ state, Inv state → (es state).length ≤ W) →
    (∀ z req state, (P.proc k).Saves base z req → Inv state →
      let localState := hostFrame P layout p rounds l N rate arithmetic hArithmetic
        copyEnabled motion (layout.idle, some ⟨k, z⟩)
      let saved := outer.frame (route, localState.2)
      (T.encFrame saved).length ≤ W ∧ Inv (oracle (.inl req) state).2 ∧
        ∃ remaining, (T.encFrame saved).length + 1 + remaining ≤ budget ∧
          Calls T.body T.encFrame es a W (saved :: waiting)
            ((outer.frame (.inl req, none), none), state) remaining
            (oracle (.inl req) state) AnswerOk) →
    Inv s → AnswerOk out.1 →
    Calls T.body T.encFrame es a W waiting ((outer.frame (route, none), none), s)
      budget out AnswerOk := by
  intro route base run entry stateSize subcalls live good
  let tag := childKind P layout p rounds l N rate arithmetic hArithmetic
    (copyEnabled := copyEnabled) (motion := motion) k
  let args := (dispatcher).par ((route, outer.waiting waiting), a)
  let proc := (dispatcher).proc tag
  have hkind : (dispatcher).kind route = some tag := by
    simp only [dispatchSystem, route, kind, native, Option.map_some, tag, childKind, id_eq]
  have parameters : args.1 = base :=
    system_child_parameters P layout p rounds l N rate arithmetic hArithmetic a
      (copyEnabled := copyEnabled) (motion := motion) (outer.waiting waiting) child place replay
  have ready : ordinaryReady args = true := by
    change (valueClock (replayWaiting P layout (outer.waiting waiting)).1).bind
      child.placeAt = some place at replay
    simp [args, route, dispatchSystem, ordinaryReady, project, projectChild, resolvedChild, replay,
      operandDispatch, isCopyRead]
  rw [← parameters] at run
  have prepared := RawProc.RunsTo.comap (x' := args) (fst ep encDecision) run
  have lifted : proc.RunsTo args oracle (proc.start args, none) s out :=
    ordinary_runs P layout ready (RawProc.RunsTo.mapAsk (budget_sumInl (snd _ _)) prepared)
  refine outer.calls_raw a waiting allowed hkind lifted entry stateSize ?_ live good
  intro z req state saves fits
  have shape : ordinaryReady args = true ∧
      ∃ q, (P.proc k).Saves args.1 z q ∧ req = .inl q := saves
  obtain ⟨_, q, saved, rfl⟩ := shape
  exact subcalls z q state (parameters ▸ saved) fits

end ForwardedChild

/-- Lift the operand's one-step dispatch to the encoded evaluator. The child
certificate pays the complete suspended frame and delimiter. The request keeps the
relative address, and a rejected single-port request needs no child certificate. -/
theorem system_operand_calls (a : α) (waiting : List (sys).Frame) (ordinary : Q) (W budget : ℕ)
    (oracle : Call Q → S → B × S) (s : S)
    (Inv : S → Prop) (AnswerOk : B → Prop)
    (value : layout.intercept ordinary = true) (nativeLeaf : P.kind ordinary = none) :
    let route : Call Q := .inl ordinary
    let args := (sys).par ((route, waiting), a)
    let k := (sys).proc operandTag
    let result := match args.2 with
      | none => oracle (.inr (.inl (.inl false))) s
      | some none => (layout.zero, s)
      | some (some (.inl (.inl ()))) => oracle (.inr (.inl (.inl true))) s
       | some (some (.inl (.inr primary))) => oracle (copyNumericRoot primary) s
       | some (some (.inr child)) => oracle (.inr (.inr (ScopedPort.ofOperand child))) s
    ((sys).encFrame (route, none)).length ≤ W →
    (∀ state, Inv state → (es state).length ≤ W) →
    (∀ z req state, k.Saves args z req → Inv state →
      let saved : (sys).Frame := (route, some ⟨operandTag, z⟩)
      ((sys).encFrame saved).length ≤ W ∧ Inv (oracle req state).2 ∧
        ∃ remaining, ((sys).encFrame saved).length + 1 + remaining ≤ budget ∧
          Calls (sys).body (sys).encFrame es a W (saved :: waiting)
            (((req, none), none), state) remaining (oracle req state) AnswerOk) →
    Inv s → AnswerOk result.1 →
    Calls (sys).body (sys).encFrame es a W waiting (((route, none), none), s)
      budget result AnswerOk := by
  intro route args k result entry stateSize child live good
  have ran := system_operand_runsTo P layout p rounds l N rate arithmetic hArithmetic
    a waiting (.inl ordinary) oracle s
  refine (sys).calls_raw (Inv := Inv)
    (system_operand_kind P layout p rounds l N rate arithmetic hArithmetic ordinary value
      nativeLeaf) rfl ran entry
    ?_ stateSize ?_ live good
  · intro z req saved
    exact (child z req s saved live).1
  · intro z req state saved hstate
    exact (child z req state saved hstate).2

/-- The selected single-port operand uses the compact scoped request on both
the ordinary dispatcher and the dispatcher with copy schedules installed. -/
theorem system_singlePort_decision {copyEnabled : Bool} {motion : Option (CopyMotion es eb)}
    (a : α) (ordinary : Q)
    (waiting : List
      (dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).Frame)
    (nativeLeaf : P.kind ordinary = none) (port : SinglePortOperand)
    (hmode : (arithmetic (P.par ((ordinary, older waiting), a))).isSinglePortValue)
    (selected : (arithmetic (P.par ((ordinary, older waiting), a))).singlePortOperand
      p rounds l N rate = some port) :
    ((dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion).par
      ((.inl ordinary, waiting), a)).2 = some (some (.inr port)) := by
  simp only [dispatchSystem, project, Option.isSome_some, Option.getD_some, isCopyRead,
    operandDispatch, nativeLeaf, Option.isSome_none, Bool.not_false, ↓reduceIte]
  change dispatch p rounds l N rate copyEnabled arithmetic
    (P.par ((ordinary, older waiting), a)) = _
  simp only [dispatch, hmode, ↓reduceIte, selected, Option.map_some]

/-- Dispatch an owned single-port operand and return the selected child's digit.
The child runs under the descriptor scope at the digit place replayed from the
waiting contribution. The caller pays for the actual dispatcher frame and its delimiter. -/
theorem system_selectedOperand_calls (a : α) (ordinary contribution : Q)
    (owner : (sys).Frame) (waiting : List (sys).Frame)
    (value : layout.intercept ordinary = true) (nativeLeaf : P.kind ordinary = none)
    (port : SinglePortOperand) (origin : ℕ) (offset : IndexedDigitOffset)
    (howner : owner.1 = .inl contribution)
    (hcontribution : layout.digitReplay contribution = some (.inl origin))
    (hoperand : layout.digitReplay ordinary = some (.inr offset))
    (hplace : replayValuePlace origin offset = some port.place)
    (hmode : (arithmetic (P.par ((ordinary, older (owner :: waiting)), a))).isSinglePortValue)
    (selected : Parameters.singlePortOperand p rounds l N rate
      (arithmetic (P.par ((ordinary, older (owner :: waiting)), a))) = some port)
    (W budget remaining : ℕ) (s : S) (reply : S → B)
    (Inv : S → Prop) (AnswerOk : B → Prop) :
    let route : Call Q := .inl ordinary
    let child : Call Q := .inr (.inr (ScopedPort.ofOperand port))
    let _ := (sys).finite
    let charge := 2 * (encCall eq route).length + 2 * (encFinite (sys).κ operandTag).length + 4
    ((sys).encFrame (route, none)).length ≤ W →
    charge + remaining ≤ budget → charge ≤ W →
    (∀ state, Inv state → (es state).length ≤ W) → Inv s → AnswerOk (reply s) →
    (∀ (z : ((sys).proc operandTag).Z) (state : S), Inv state →
      let frame : (sys).Frame := (route, some ⟨operandTag, z⟩)
      ((sys).par ((child, frame :: owner :: waiting), a)).1 =
        P.par ((layout.entry port, scopeFrames P layout false port ++
          (ordinary, none) :: older (owner :: waiting)), a) →
      Calls (sys).body (sys).encFrame es a W (frame :: owner :: waiting)
        (((child, none), none), state) remaining (reply state, state) AnswerOk) →
    Calls (sys).body (sys).encFrame es a W (owner :: waiting)
      (((route, none), none), s) budget (reply s, s) AnswerOk := by
  intro route child finite charge room fuel space stateSize live good runChild
  let args := (sys).par ((route, owner :: waiting), a)
  have decision : args.2 = some (some (.inr port)) :=
    system_singlePort_decision P layout p rounds l N rate arithmetic hArithmetic a ordinary
      (owner :: waiting) nativeLeaf port hmode selected
  let oracle : Call Q → S → B × S := fun _ state => (reply state, state)
  have run := system_operand_calls P layout p rounds l N rate arithmetic hArithmetic
    a (owner :: waiting) ordinary W budget oracle s Inv AnswerOk value nativeLeaf
    room stateSize
  dsimp only [] at run
  rw [show ((sys).par ((.inl ordinary, owner :: waiting), a)).2 = _ from decision] at run
  refine run ?_ live good
  intro z req state saved hstate
  obtain ⟨empty, out⟩ := system_operand_saves P layout p rounds l N rate arithmetic hArithmetic
    a (owner :: waiting) ordinary saved
  change (args.2 = none ∧ _ ∨ _ ∨ _ ∨ ∃ q, args.2 = some (some (.inr q)) ∧ _) at out
  rw [decision] at out
  have selectedScope := (out.resolve_left (by simp)).resolve_left (by simp)
  obtain ⟨q, hq, rfl⟩ := selectedScope.resolve_left (by simp)
  have eqPort : q = port := Sum.inr.inj (Option.some.inj (Option.some.inj hq.symm))
  subst q
  let frame : (sys).Frame := (route, some ⟨operandTag, z⟩)
  have paid : ((sys).encFrame frame).length + 1 = charge := by
    dsimp only [frame, charge]
    rw [ProcSystem.length_encFrame_some, empty]
  have frameFits : ((sys).encFrame frame).length ≤ W := by omega
  refine ⟨frameFits, hstate, remaining, ?_, ?_⟩
  · change ((sys).encFrame frame).length + 1 + remaining ≤ budget
    rwa [paid]
  have replay := waitingPlace_operand P layout p rounds l N rate arithmetic hArithmetic
    frame owner waiting rfl howner hoperand hcontribution
  apply runChild z state hstate
  · rw [system_child_parameters P layout p rounds l N rate arithmetic hArithmetic
      a false none (frame :: owner :: waiting) (ScopedPort.ofOperand port) port.place
      (by rw [replay.trans hplace]; rfl)]
    cases port
    rfl

section ForwardedOperand

variable (copyEnabled : Bool) (motion : Option (CopyMotion es eb))

local notation "dispatcher" =>
  dispatchSystem P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion

variable {Par' Req' : Type} {ep' : Par' ↪ List Bool} {eq' : Req' ↪ List Bool}
  {T : ProcSystem ea ep' eq' eb es}

private theorem forwarded_operand_frame_charge (outer : (dispatcher).Forwarding T)
    (ordinary : Q)
    (z : ((dispatcher).proc
      (operandKind P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion)).Z)
    (empty : (((dispatcher).proc
      (operandKind P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion)).enc
        z).length = 0) :
    let tag := operandKind P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion
    (T.encFrame (outer.frame (.inl ordinary, some ⟨tag, z⟩))).length + 1 ≤
      2 * outer.factor * (eq ordinary).length +
        outer.factor * (2 * Nat.card (dispatcher).κ + 6) := by
  intro tag
  have bound := outer.charge (.inl ordinary, some ⟨tag, z⟩)
  let _ := (dispatcher).finite
  rw [ProcSystem.length_encFrame_some, empty] at bound
  have htag := (length_encFinite_lt tag).le
  have hlen : (encCall eq (.inl ordinary)).length = (eq ordinary).length + 1 := rfl
  rw [hlen] at bound
  refine bound.trans ?_
  rw [show 2 * outer.factor * (eq ordinary).length +
    outer.factor * (2 * Nat.card (dispatcher).κ + 6) =
      outer.factor * (2 * (eq ordinary).length + (2 * Nat.card (dispatcher).κ + 6)) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem singlePort_request_length {r : Row m} {port : SinglePortOperand}
    (index : port.descriptor < descCount m l N r.slack) (ordinal : port.ordinal < N) :
    let A := 80 * l + 2 * N + kindCount m + 2
    (encCall eq (.inr (.inr (ScopedPort.ofOperand port)))).length ≤
      (4 * A + 2 * N + 16) * r.slack := by
  intro A
  have hd : 0 < r.slack := r.query.slack_pos
  have hdesc : (encNat port.descriptor).length ≤ A * r.slack + A :=
    length_encNat_le_of_lt_two_pow (index.trans_le (descCount_le m l N r.slack))
  have hport : (encNat port.ordinal).length ≤ N :=
    (length_encNat_le_self _).trans ordinal.le
  have hA := Nat.le_mul_of_pos_right A hd
  have hn := Nat.le_mul_of_pos_right N hd
  simp only [encCall, encSum_inr, List.length_cons, ScopedPort.ofOperand, encScopedPort_apply,
    length_encPair, encOption_none, List.length_nil]
  simp only [Nat.add_mul, Nat.mul_assoc]
  omega

/-- The selected single-port edge pays for the actual translated dispatcher
frame and reserves the child's translated entry word. The caller's incoming
request credit covers the dispatcher request, while the row rank pays for
the compact child address and digit lookahead. -/
theorem forwarded_singlePort_charge (outer : (dispatcher).Forwarding T) (hN : 0 < N) :
    ∃ C : ℕ, ∀ {i : Parameters m K} {port : SinglePortOperand},
      i.singlePortOperand p rounds l N rate = some port → i.forward.base.ValidGroup →
      ∃ (r : Row m) (child : RowCallData m) (origin : ContributionStack.Call),
        i.context.row = some r ∧ i.call = some origin ∧
        let target : Context m := ⟨i.context.modulus, i.context.roof, some (Row.ofCall child)⟩
        (port.scope K).foldr (fun req c => c.step p rounds N req) i.context = target ∧
        (∃ offset, i.current.digitReplay = some (.inr offset) ∧
          replayValuePlace origin.place offset = some port.place) ∧
        ∀ (tier : Fin 2048) (coefficient : ℕ), C ≤ coefficient →
          target.rankAt tier < i.rank ∧ ∀ (ordinary : Q),
          let tag := operandKind P layout p rounds l N rate arithmetic hArithmetic
            copyEnabled motion
          let proc := (dispatcher).proc tag
          ∀ z, (proc.enc z).length = 0 →
            let saved := outer.frame (.inl ordinary, some ⟨tag, z⟩)
            let entry := outer.frame (.inr (.inr (ScopedPort.ofOperand port)), none)
            (T.encFrame saved).length + 1 + ((T.encFrame entry).length + 1) +
                (port.place + coefficient * target.rankAt tier) ≤
              2 * outer.factor * (eq ordinary).length + (origin.place + coefficient * i.rank) := by
  let A := 80 * l + 2 * N + kindCount m + 2
  let D := 4 * A + 2 * N + 16
  let H := 2 * Nat.card (dispatcher).κ + 6
  refine ⟨outer.factor * (H + 2 * D + 3) + 20, fun {i port} selected valid => ?_⟩
  obtain ⟨r, child, origin, row, own, call, ordinal, index, scope, replay, rank⟩ :=
    Parameters.singlePortOperand_spec p rounds l N rate selected valid
  refine ⟨r, child, origin, row, own, scope, replay, fun tier coefficient fits => ?_⟩
  obtain ⟨drop, pay⟩ := rank tier
  have hslack : 0 < r.slack := by
    change 0 < r.query.slack
    exact r.query.slack_pos
  refine ⟨by omega, ?_⟩
  intro ordinary tag proc z empty saved entry
  have modPort : port.ordinal < N := by
    rw [ordinal]
    rw [Desc.singlePortCall_eq] at call
    split at call
    · rw [Desc.firstRowCall_port _ _ _ _ _ _ _ _ _ call]
      exact Nat.mod_lt _ hN
    · cases call
  have size := singlePort_request_length (eq := eq) l N (r := r) index modPort
  have hsave := forwarded_operand_frame_charge P layout p rounds l N rate arithmetic hArithmetic
    copyEnabled motion outer ordinary z empty
  have hentry : (T.encFrame entry).length + 1 ≤ outer.factor * ((2 * D + 3) * r.slack) := by
    refine (outer.charge (.inr (.inr (ScopedPort.ofOperand port)), none)).trans ?_
    apply Nat.mul_le_mul_left
    simp only [ProcSystem.encFrame, length_encPair, encOption_none, List.length_nil]
    change _ ≤ D * r.slack at size
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  let fee := outer.factor * (H + 2 * D + 3) * r.slack
  have hfee : fee + 20 ≤ coefficient * r.slack := by
    have := Nat.mul_le_mul_right r.slack fits
    rw [Nat.add_mul] at this
    change fee + 20 * r.slack ≤ _ at this
    omega
  have hcharge : (T.encFrame saved).length + 1 + ((T.encFrame entry).length + 1) ≤
      2 * outer.factor * (eq ordinary).length + fee := by
    have overhead : outer.factor * H + outer.factor * ((2 * D + 3) * r.slack) ≤ fee := by
      calc
        _ ≤ outer.factor * (H * r.slack) + outer.factor * ((2 * D + 3) * r.slack) :=
          Nat.add_le_add_right
            (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hslack)) _
        _ = fee := by
          dsimp only [fee]
          ring
    change (T.encFrame saved).length + 1 ≤
      2 * outer.factor * (eq ordinary).length + outer.factor * H at hsave
    omega
  have hpay := pay coefficient fee hfee
  omega

/-- Realize an intercepted operand on the combined stack. The dispatcher
forwards the selected child's digit and leaves the shared state unchanged.
Its caller pays the translated suspended frame before running that child. -/
theorem forwarded_operand_calls
    (outer : (dispatcher).Forwarding T) (a : α) (waiting : List T.Frame) (ordinary : Q)
    (value : layout.intercept ordinary = true) (nativeLeaf : P.kind ordinary = none)
    (ordinaryStep : outer.admits (.inl ordinary))
    (previous : Option (Σ k, (P.proc k).Z)) (returned : Option B)
    (W budget : ℕ) (s : S) (reply : S → B) (Inv : S → Prop) (AnswerOk : B → Prop) :
    let route : Call Q := .inl ordinary
    let base := dispatcher
    let tag := operandKind P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion
    let proc := base.proc tag
    let args := base.par ((route, outer.waiting waiting), a)
    let active := outer.frame (hostFrame P layout p rounds l N rate arithmetic hArithmetic
      copyEnabled motion (ordinary, previous))
    let digit := if args.2 = some none then layout.zero else reply s
    (T.encFrame active).length ≤ W →
    (∀ state, Inv state → (es state).length ≤ W) → Inv s → AnswerOk digit →
    (∀ z state, args.2 ≠ some none → (proc.enc z).length = 0 → Inv state →
      let saved := outer.frame (route, some ⟨tag, z⟩)
      (T.encFrame saved).length ≤ W ∧
        ∃ remaining, (T.encFrame saved).length + 1 + remaining ≤ budget ∧
          Calls T.body T.encFrame es a W (saved :: waiting)
            ((outer.frame (args.2.route, none), none), state) remaining
            (reply state, state) AnswerOk) →
    Calls T.body T.encFrame es a W waiting ((active, returned), s)
      budget (digit, s) AnswerOk := by
  intro route base tag proc args active digit entry stateRoom live good lower
  let oracle : Call Q → S → B × S := fun _ state => (reply state, state)
  have run : proc.RunsTo args oracle (proc.start args, none) s (digit, s) := by
    have raw := valueProc_runsTo (ep := ep) (eq := eq) (eb := eb) layout.zero args oracle s
    dsimp only [proc, tag, operandKind, base, dispatchSystem, controller, id]
    change (valueProc (ep := ep) (eq := eq) (eb := eb) layout.zero).raw.RunsTo args oracle
      ((valueProc (ep := ep) (eq := eq) (eb := eb) layout.zero).start args, none) s _
    by_cases rejected : args.2 = some none <;>
      simpa only [rejected, ite_true, ite_false, digit, oracle] using raw
  have selected : base.kind route = some tag := by
    simp only [base, route, tag, operandKind, dispatchSystem, kind, value, nativeLeaf,
      Option.isNone_none, Bool.and_self, ↓reduceIte, id_eq]
  let saved (z : proc.Z) : T.Frame := outer.frame (route, some ⟨tag, z⟩)
  let child (q : Call Q) : T.Frame := outer.frame (q, none)
  have body (localState : Option (Σ k, (base.proc k).Z)) (answer : Option B)
      (state : S) :
      T.body ((((outer.frame (route, localState), answer), waiting), state), a) =
        ((proc.again args (localState.bind (untag tag)) answer).map
          (fun q => (saved q.1, child q.2)) id, state) :=
    outer.body_proc a waiting ordinaryStep selected localState answer state
  have old : (hostFrame P layout p rounds l N rate arithmetic hArithmetic
      copyEnabled motion (ordinary, previous)).2.bind (untag tag) = none := by
    cases previous with
    | none => rfl
    | some former =>
      obtain ⟨k, z⟩ := former
      change untag (Z := fun k => (base.proc k).Z) tag ⟨Sum.inl k, z⟩ = none
      apply untag_of_ne
      exact Sum.inl_ne_inr
  have outgoing {z req} (saves : proc.Saves args z req) :
      args.2 ≠ some none ∧ (proc.enc z).length = 0 ∧ req = args.2.route := by
    have shape : (if args.2.elim true Option.isSome then req = args.2.route else False) := saves
    cases decision : args.2 with
    | none => exact ⟨by simp, rfl, by simpa [decision] using shape⟩
    | some selected =>
      cases selected with
      | none => simp [decision] at shape
      | some target => exact ⟨by simp, rfl, by simpa [decision] using shape⟩
  apply run.calls (body := T.body) (encF := T.encFrame) (encS := es)
    (frame := saved) (child := child) (Inv := Inv)
    (c₀ := (active, returned)) ?_ ?_ entry ?_ stateRoom AnswerOk ?_ live good
  · intro state _
    change T.body ((((outer.frame (hostFrame P layout p rounds l N rate arithmetic hArithmetic
      copyEnabled motion (ordinary, previous)), returned), waiting), state), a) = _
    change T.body ((((outer.frame (route, (hostFrame P layout p rounds l N rate arithmetic
      hArithmetic copyEnabled motion (ordinary, previous)).2), returned), waiting), state), a) = _
    rw [body, old, RawProc.again_eq, Option.elim_none]
  · intro control state _
    obtain ⟨z, response⟩ := control
    change T.body ((((outer.frame (route, some ⟨tag, z⟩), response), waiting), state), a) = _
    rw [body, RawProc.again_eq, Option.bind_some, untag_mk, Option.elim_some]
  · intro z req saves
    obtain ⟨ready, empty, _⟩ := outgoing saves
    exact (lower z s ready empty live).1
  · intro z req state saves fits
    obtain ⟨ready, empty, rfl⟩ := outgoing saves
    exact ⟨fits, (lower z state ready empty fits).2⟩

/-- Execute a selected operand from the certified run of its strictly lower-rank
child. The callback receives the resolved scope, the replayed place, and the space
remaining after the dispatcher suspends. -/
theorem forwarded_selectedOperand_calls (outer : (dispatcher).Forwarding T) (hN : 0 < N) :
    ∃ C : ℕ, ∀ (a : α) (ordinary contribution : Q) (port : SinglePortOperand)
      (owner : (dispatcher).Frame) (waiting : List T.Frame)
      (previous : Option (Σ k, (P.proc k).Z)) (returned : Option B)
      (origin : ContributionStack.Call) (tier : Fin 2048) (coefficient W : ℕ)
      (s : S) (reply : S → B) (Inv : S → Prop) (AnswerOk : B → Prop),
      let callers := outer.frame owner :: waiting
      let i := arithmetic (P.par ((ordinary, older (outer.waiting callers)), a))
      let active := outer.frame (hostFrame P layout p rounds l N rate arithmetic hArithmetic
        copyEnabled motion (ordinary, previous))
      let budget := 2 * outer.factor * (eq ordinary).length + (origin.place + coefficient * i.rank)
      layout.intercept ordinary = true → P.kind ordinary = none →
      outer.admits (.inl ordinary) →
      owner.1 = .inl contribution → layout.digitReplay contribution = some (.inl origin.place) →
      layout.digitReplay ordinary = i.current.digitReplay →
      i.isSinglePortValue → i.singlePortOperand p rounds l N rate = some port →
      i.call = some origin → i.forward.base.ValidGroup →
      C ≤ coefficient → budget ≤ W → (T.encFrame active).length ≤ W →
      (∀ state, Inv state → (es state).length ≤ W) → Inv s → AnswerOk (reply s) →
      (∀ (child : RowCallData m),
        let target : Context m := ⟨i.context.modulus, i.context.roof, some (Row.ofCall child)⟩
        (port.scope K).foldr (fun req c => c.step p rounds N req) i.context = target →
        target.rankAt tier < i.rank →
        let tag := operandKind P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion
        let proc := (dispatcher).proc tag
        ∀ z state, (proc.enc z).length = 0 → Inv state →
          let saved := outer.frame (.inl ordinary, some ⟨tag, z⟩)
          let address := ScopedPort.ofOperand port
          let entry := outer.frame (.inr (.inr address), none)
          (waitingPlace P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion
            (outer.waiting (saved :: callers))).bind address.placeAt = some port.place →
          Calls T.body T.encFrame es a W (saved :: callers) ((entry, none), state)
            ((T.encFrame entry).length + 1 + (port.place + coefficient * target.rankAt tier))
            (reply state, state) AnswerOk) →
      Calls T.body T.encFrame es a W callers ((active, returned), s)
        budget (reply s, s) AnswerOk := by
  obtain ⟨C, charge⟩ := forwarded_singlePort_charge P layout p rounds l N rate arithmetic
    hArithmetic copyEnabled motion outer hN
  refine ⟨C, ?_⟩
  intro a ordinary contribution port owner waiting previous returned origin tier coefficient W
    s reply Inv AnswerOk callers i active budget intercept nativeLeaf ordinaryStep ownerRoute
    ownerPlace operandReplay mode selected own valid enough budgetRoom entryRoom stateRoom live
    answerOk recurse
  obtain ⟨_, child, source, _, sourceCall, scope, ⟨offset, read, place⟩, payment⟩ :=
    charge selected valid
  have sourceEq : source = origin := Option.some.inj (sourceCall.symm.trans own)
  subst source
  obtain ⟨rankDrop, pay⟩ := payment tier coefficient enough
  have decision := system_singlePort_decision P layout p rounds l N rate arithmetic hArithmetic
    a ordinary (outer.waiting callers) nativeLeaf port mode selected
  have dispatch := forwarded_operand_calls P layout p rounds l N rate arithmetic hArithmetic
    copyEnabled motion outer a callers ordinary intercept nativeLeaf ordinaryStep previous returned
    W budget s reply Inv AnswerOk entryRoom stateRoom live
  dsimp only [] at dispatch
  rw [decision] at dispatch
  refine dispatch (by simpa using answerOk) ?_
  intro z state _ empty fits
  let tag := operandKind P layout p rounds l N rate arithmetic hArithmetic copyEnabled motion
  let operandFrame : (dispatcher).Frame := (.inl ordinary, some ⟨tag, z⟩)
  let saved := outer.frame operandFrame
  let entry := outer.frame (.inr (.inr (ScopedPort.ofOperand port)), none)
  let target : Context m := ⟨i.context.modulus, i.context.roof, some (Row.ofCall child)⟩
  let remaining := (T.encFrame entry).length + 1 + (port.place + coefficient * target.rankAt tier)
  have spent : (T.encFrame saved).length + 1 + remaining ≤ budget := by
    have paid := pay ordinary z empty
    dsimp only [saved, operandFrame, tag, remaining, entry, target, budget]
    omega
  have frameRoom : (T.encFrame saved).length ≤ W := by omega
  have replay := forwarded_child_replay P layout p rounds l N rate arithmetic hArithmetic
    outer waiting operandFrame owner rfl ownerRoute (operandReplay.trans read) ownerPlace port place
  exact ⟨frameRoom, remaining, spent, recurse child scope rankDrop z state empty fits replay⟩

private theorem copyAction_waiting
    {cap : α → ℕ} {decode : B → Option Dig} {encode : Dig → B}
    {detectorRoute : ScopedPort × ℕ → Call Q} {decodeParent : B → CopyParentRead.Answer Dig}
    {copyMotion : CopyMotion es eb}
    (copy : CopyForwarding P layout p rounds l N rate arithmetic hArithmetic T
      cap decode encode detectorRoute decodeParent copyMotion)
    (ordinary : Q) (waiting : List T.Frame) (parentFrame : T.Frame) :
    let outer := copy.outer
    let base := dispatchSystem P layout p rounds l N rate arithmetic hArithmetic true
      (some copyMotion)
    let root : Call Q := .inr (.inl (.inl true))
    ∀ (operandFrame : base.Frame), operandFrame.1 = .inl ordinary →
      parentFrame.1 = outer.request root →
      outer.waiting (parentFrame :: outer.frame operandFrame :: waiting) =
        (root, none) :: (.inl ordinary, none) :: outer.waiting waiting := by
  intro outer base root operandFrame operandRoute parentRoute
  let callers := parentFrame :: outer.frame operandFrame :: waiting
  calc
    outer.waiting callers =
        outer.waiting (outer.frame (root, none) :: outer.frame operandFrame :: waiting) := by
      rw [← outer.waiting_erase callers,
        ← outer.waiting_erase (outer.frame (root, none) :: outer.frame operandFrame :: waiting)]
      simp only [callers, List.map_cons, parentRoute, outer.frame_request]
    _ = _ := by rw [outer.push, outer.push, operandRoute]

/-- At the read action of the installed parent, the saved frames recover the
original copy operand and the same arithmetic parameters for lower callbacks. -/
theorem forwarded_copyRead_owner
    {cap : α → ℕ} {decode : B → Option Dig} {encode : Dig → B}
    {detectorRoute : ScopedPort × ℕ → Call Q} {decodeParent : B → CopyParentRead.Answer Dig}
    {copyMotion : CopyMotion es eb}
    (copy : CopyForwarding P layout p rounds l N rate arithmetic hArithmetic T
      cap decode encode detectorRoute decodeParent copyMotion)
    (a : α) (ordinary : Q) (waiting : List T.Frame) (parentFrame : T.Frame)
    (owner : CopyValueRead m) :
    let outer := copy.outer
    let base := dispatchSystem P layout p rounds l N rate arithmetic hArithmetic true
      (some copyMotion)
    let route : Call Q := copyAction .read
    let i := arithmetic (P.par ((ordinary, older (outer.waiting waiting)), a))
    ∀ (operandFrame : base.Frame), operandFrame.1 = .inl ordinary →
      parentFrame.1 = outer.request (.inr (.inl (.inl true))) →
      layout.intercept ordinary = true →
      i.copyValueRead p rounds l N rate = some owner →
      let callers := outer.waiting (parentFrame :: outer.frame operandFrame :: waiting)
      copyNumericOwner P layout p rounds l N rate arithmetic hArithmetic
        (copyEnabled := true) (motion := some copyMotion) ((route, none) :: callers) a =
          some owner ∧
        arithmetic (base.par ((route, callers), a)).1 = i := by
  intro outer base route i operandFrame operandRoute parentRoute intercept selected callers
  let parents : List base.Frame := (.inr (.inl (.inl true)), none) ::
    (.inl ordinary, none) :: outer.waiting waiting
  have projected : callers = parents :=
    copyAction_waiting P layout p rounds l N rate arithmetic hArithmetic
      copy ordinary waiting parentFrame operandFrame operandRoute parentRoute
  have owned : ownedCopy P layout parents = some (ordinary, older (outer.waiting waiting)) := by
    change (fallbackRequest layout (.inl ordinary)).map
      (·, waitingFrames P layout (outer.waiting waiting)) = _
    simp [fallbackRequest, intercept, ordinaryWaiting]
  rw [projected]
  constructor
  · change (ownedCopy P layout parents).bind (fun root =>
      (arithmetic (P.par (root, a))).copyValueRead p rounds l N rate) = some owner
    rw [owned]
    exact selected
  · change arithmetic (P.par ((ownedCopy P layout parents).getD (layout.idle, []), a)) = i
    rw [owned]
    rfl

/-- The installed enter and restore actions replay the intercepted operand
beneath the copy entry, then execute its guarded cursor move in one leaf step. -/
theorem forwarded_copyMotion_body
    {cap : α → ℕ} {decode : B → Option Dig} {encode : Dig → B}
    {detectorRoute : ScopedPort × ℕ → Call Q} {decodeParent : B → CopyParentRead.Answer Dig}
    {copyMotion : CopyMotion es eb}
    (copy : CopyForwarding P layout p rounds l N rate arithmetic hArithmetic T
      cap decode encode detectorRoute decodeParent copyMotion)
    (a : α) (ordinary : Q) (waiting : List T.Frame) (s : S) (restore : Bool)
    (parentFrame : T.Frame) :
    let outer := copy.outer
    let base := dispatchSystem P layout p rounds l N rate arithmetic hArithmetic true
      (some copyMotion)
    ∀ (operandFrame : base.Frame), operandFrame.1 = .inl ordinary →
      parentFrame.1 = outer.request (.inr (.inl (.inl true))) →
      layout.intercept ordinary = true →
      let action := if restore then CopyParentRead.Request.restore else .enter
      let i := arithmetic (P.par ((ordinary, older (outer.waiting waiting)), a))
      let result := copyMotion.reply
        (s, i.copyValueMove p rounds l N rate restore (copyMotion.cursor s))
      T.body (((((outer.request (copyAction action), none), none),
        parentFrame :: outer.frame operandFrame :: waiting), s), a) =
          (.inr result.1, result.2) := by
  intro outer base operandFrame operandRoute parentRoute intercept action i result
  let root : Call Q := .inr (.inl (.inl true))
  let input : Call Q := copyAction action
  let callers := parentFrame :: outer.frame operandFrame :: waiting
  have projected : outer.waiting callers = (root, none) :: (.inl ordinary, none) ::
      outer.waiting waiting :=
    copyAction_waiting P layout p rounds l N rate arithmetic hArithmetic
      copy ordinary waiting parentFrame operandFrame operandRoute parentRoute
  have kind : base.kind input = none := by cases restore <;> rfl
  have forwarded := outer.step a callers ((input, none), none) s (copy.outerAction action)
  change T.body ((((outer.frame (input, none), none), callers), s), a) = _ at forwarded
  change T.body (((((outer.request input, none), none), callers), s), a) = _
  rw [← copy.outerFresh input, forwarded, base.body_leaf_of_kind kind]
  change ((Sum.inr (base.leaf (((input, outer.waiting callers), s), a)).1 :
      (T.Frame × T.Frame) ⊕ B),
    (base.leaf (((input, outer.waiting callers), s), a)).2) = _
  rw [projected]
  cases restore <;> simp [base, input, action, root, i, result, dispatchSystem, copyAction,
    motionLeaf, copyDirection, ownedCopy, isCopyEntry, fallbackTrace, fallbackRequest, intercept,
    ordinaryWaiting]

/-- The selected read action runs its installed copy root after paying for the
empty dispatcher local. Its lower callbacks see the original owner history. -/
theorem forwarded_copyRead_calls
    {cap : α → ℕ} {decode : B → Option Dig} {encode : Dig → B}
    {detectorRoute : ScopedPort × ℕ → Call Q} {decodeParent : B → CopyParentRead.Answer Dig}
    {copyMotion : CopyMotion es eb}
    (copy : CopyForwarding P layout p rounds l N rate arithmetic hArithmetic T
      cap decode encode detectorRoute decodeParent copyMotion)
    (a : α) (waiting : List T.Frame) (owner : CopyValueRead m)
    (value : ℕ → Dig) (detector : ℕ → ℕ → Dig) (s : S)
    (W reserve : ℕ) (AnswerOk : B → Prop) :
    let outer := copy.outer
    let base := dispatchSystem P layout p rounds l N rate arithmetic hArithmetic true
      (some copyMotion)
    let route : Call Q := copyAction .read
    let owners := (route, none) :: outer.waiting waiting
    let hostArgs := base.par ((route, outer.waiting waiting), a)
    let variant := decide (owner.symbol = 0)
    let expr := copyWeightedExpr variant rounds
    let numeric := copy.numeric variant
    let readFee := outer.factor * (2 * (encCall eq route).length + 2 * Nat.card base.κ + 4)
    let remaining := numeric.factor * (66 * owner.place + numeric.constant) + reserve
    let budget := readFee + remaining
    copyNumericOwner P layout p rounds l N rate arithmetic hArithmetic
      (copyEnabled := true) (motion := some copyMotion) owners a = some owner →
    owner.place + expr.height * gapBound expr ≤ cap a →
    (∀ d, decode (encode d) = some d) → (∀ d, AnswerOk (encode d)) →
    (es s).length ≤ W → 2 * numeric.factor ≤ reserve → budget ≤ W →
    (∀ (i : CopyWeightedInput) (j : ℕ) (stack : List T.Frame),
      (∃ n : expr.ScheduledNode, n.val.leaf? = some i) →
      j ≤ owner.place + expr.height * gapBound expr →
      (outer.waiting stack).filter (fun f => !(isNumericRoot variant f.1)) =
        owners.filter (fun f => !(isNumericRoot variant f.1)) →
      let child := copyLowerRoute p rounds l N rate arithmetic detectorRoute
        (hostArgs, (i.lowerAddress owner.child, j))
      Calls T.body T.encFrame es a W stack ((outer.frame (child, none), none), s)
        (numeric.factor * (66 * j) + reserve)
        (encode (CopyWeightedInput.readDigit value detector i j), s) AnswerOk) →
    Calls T.body T.encFrame es a W waiting (((outer.request route, none), none), s)
      budget (encode (copyWeightedDigits variant rounds value detector owner.place), s)
      AnswerOk := by
  intro outer base route owners hostArgs variant expr numeric readFee remaining budget
    selected rootRoom codec good stateRoom idleRoom room callback
  let tag := operandKind P layout p rounds l N rate arithmetic hArithmetic true (some copyMotion)
  let args := base.par ((route, outer.waiting waiting), a)
  let proc := base.proc tag
  let root := copyNumericRoot (Q := Q) variant
  let digit := copyWeightedDigits variant rounds value detector owner.place
  let oracle : Call Q → S → B × S := fun _ state => (encode digit, state)
  have decision : args.2 = some (some (.inl (.inr variant))) :=
    system_copyRead_decision P layout p rounds l N rate arithmetic hArithmetic
      (copyEnabled := true) (motion := some copyMotion) a (outer.waiting waiting) owner selected
  have raw := valueProc_runsTo (ep := ep) (eq := eq) (eb := eb) layout.zero args oracle s
  rw [decision] at raw
  have run : proc.RunsTo args oracle (proc.start args, none) s (encode digit, s) := raw
  have kind : base.kind route = some tag := system_copyRead_kind P layout p rounds l N rate
    arithmetic hArithmetic
  let _ := base.finite
  have tagRoom : (encFinite base.κ tag).length ≤ Nat.card base.κ :=
    (length_encFinite_lt (α := base.κ) tag).le
  have frameRoom : (T.encFrame (outer.frame (route, none))).length ≤ W := by
    have charge := outer.charge (route, none)
    have fit : (base.encFrame (route, none)).length + 1 ≤
        2 * (encCall eq route).length + 2 * Nat.card base.κ + 4 := by
      change (encPair (encCall eq) (encOption base.encZ) (route, none)).length + 1 ≤ _
      simp only [length_encPair, encOption_none, List.length_nil, Nat.add_zero]
      omega
    have paid := charge.trans (Nat.mul_le_mul_left outer.factor fit)
    change (T.encFrame (outer.frame (route, none))).length + 1 ≤ readFee at paid
    dsimp only [budget] at room
    omega
  rw [← copy.outerFresh route]
  refine outer.calls_raw a waiting (Inv := (· = s)) (copy.outerAction .read) kind run
    frameRoom ?_ ?_ rfl (good _)
  · intro _ h
    simpa only [h] using stateRoom
  · intro z child state save live
    subst state
    have childEq : child = root := by
      change (if args.2.elim true Option.isSome then child = args.2.route else False) at save
      rw [decision] at save
      exact save
    subst child
    let saved := outer.frame (route, some ⟨tag, z⟩)
    have empty : (proc.enc z).length = 0 := rfl
    have frameFee : (T.encFrame saved).length + 1 ≤ readFee := by
      refine (outer.charge (route, some ⟨tag, z⟩)).trans ?_
      apply Nat.mul_le_mul_left
      rw [base.length_encFrame_some, empty]
      omega
    have projected : outer.waiting (saved :: waiting) = owners :=
      outer.push (route, some ⟨tag, z⟩) waiting
    have head : ((saved :: waiting).head?.map Prod.fst) = some (outer.request route) :=
      congrArg some (outer.frame_request (route, some ⟨tag, z⟩))
    have width : remaining ≤ W := by dsimp only [budget] at room; omega
    have childRun := numeric.run a (saved :: waiting) owner value detector s W reserve AnswerOk
      head (by rwa [projected]) rfl rootRoom codec good stateRoom idleRoom width
      (fun i j stack leaf bound stable => by
        dsimp only [] at stable
        rw [projected] at stable
        dsimp only []
        rw [projected]
        exact callback i j stack leaf bound stable)
    have savedRoom : (T.encFrame saved).length ≤ W := by
      dsimp only [budget] at room
      omega
    exact ⟨savedRoom, rfl, remaining, Nat.add_le_add_right frameFee remaining, childRun⟩

/-- Execute a selected copy operand on the stack that installed its parent
controller. The two suspended frames are charged together, while the parent
controller pays its three action calls individually. -/
theorem forwarded_copyOperand_calls
    {cap : α → ℕ} {decode : B → Option Dig} {encode : Dig → B}
    {detectorRoute : ScopedPort × ℕ → Call Q} {decodeParent : B → CopyParentRead.Answer Dig}
    {copyMotion : CopyMotion es eb}
    (copy : CopyForwarding P layout p rounds l N rate arithmetic hArithmetic T
      cap decode encode detectorRoute decodeParent copyMotion)
    (a : α) (ordinary : Q) (waiting : List T.Frame)
    (previous : Option (Σ k, (P.proc k).Z)) (returned : Option B)
    (read : CopyValueRead m) (W budget parentBudget : ℕ) (s : S) (digit : S → Dig)
    (wide : Req' → S → B × S) (Inv : S → Prop) (AnswerOk : B → Prop)
    (need : CopyParentRead.Request → ℕ) :
    let outer := copy.outer
    let base := dispatchSystem P layout p rounds l N rate arithmetic hArithmetic true
      (some copyMotion)
    let i := arithmetic (P.par ((ordinary, older (outer.waiting waiting)), a))
    let copyRequest : Call Q := .inr (.inl (.inl true))
    let root := outer.request copyRequest
    let charge := 2 * outer.factor * (eq ordinary).length +
      outer.factor * (2 * Nat.card base.κ + 6)
    let parentCharge := 2 * (eq' root).length + copy.parent.overhead
    let active := outer.frame (hostFrame P layout p rounds l N rate arithmetic hArithmetic
      true (some copyMotion) (ordinary, previous))
    let narrow : CopyParentRead.Request → S → CopyParentRead.Answer Dig × S :=
      fun action state => (wide (outer.request (copyAction action)) state).map copy.parent.decode id
    layout.intercept ordinary = true → P.kind ordinary = none →
    i.isSinglePortValue = false → i.copyValueRead p rounds l N rate = some read →
    budget ≤ W → charge + parentBudget ≤ budget →
    (∀ action, parentCharge + need action ≤ parentBudget) →
    (T.encFrame active).length ≤ W → (T.encFrame (root, none)).length ≤ W →
    (∀ state, Inv state → (es state).length ≤ W) → Inv s →
    (∀ state, Inv state → AnswerOk (copy.parent.encode (digit state))) →
    (∀ state, Inv state →
      (CopyParentRead.proc zeroDig).raw.RunsTo () narrow
        ((CopyParentRead.proc zeroDig).start (), none) state (digit state, state)) →
    (let tag := operandKind P layout p rounds l N rate arithmetic hArithmetic
        true (some copyMotion)
      let proc := base.proc tag
      ∀ z, (proc.enc z).length = 0 →
        let suspended := outer.frame (.inl ordinary, some ⟨tag, z⟩)
        ∀ (action : CopyParentRead.Request) (saved : T.Frame) (state : S), saved.1 = root →
          (T.encFrame saved).length + 1 ≤ parentCharge → Inv state →
          let child := outer.request (copyAction action)
          Inv (wide child state).2 ∧
            Calls T.body T.encFrame es a W (saved :: suspended :: waiting)
              (((child, none), none), state) (need action) (wide child state) AnswerOk) →
    Calls T.body T.encFrame es a W waiting ((active, returned), s)
      budget (copy.parent.encode (digit s), s) AnswerOk := by
  intro outer base i copyRequest root charge parentCharge active narrow intercept nativeLeaf
    mode selected budgetRoom enough affordable room parentRoom stateRoom live good run actionCalls
  have decision : (base.par ((.inl ordinary, outer.waiting waiting), a)).2 =
      some (some (.inl (.inl ()))) := by
    simp only [base, dispatchSystem, project, Option.isSome_some, Option.getD_some, isCopyRead,
      operandDispatch, nativeLeaf, Option.isSome_none, Bool.not_false, ↓reduceIte]
    change dispatch p rounds l N rate true arithmetic
      (P.par ((ordinary, older (outer.waiting waiting)), a)) = _
    have single : Parameters.isSinglePortValue
        (arithmetic (P.par ((ordinary, older (outer.waiting waiting)), a))) = false := mode
    have chosen : Parameters.copyValueRead p rounds l N rate
        (arithmetic (P.par ((ordinary, older (outer.waiting waiting)), a))) = some read := selected
    simp [dispatch, single, chosen]
  have dispatchRun := forwarded_operand_calls P layout p rounds l N rate arithmetic hArithmetic
    true (some copyMotion) outer a waiting ordinary intercept nativeLeaf
    (copy.outerAdmits ordinary) previous returned W budget s (copy.parent.encode ∘ digit)
    Inv AnswerOk room stateRoom live
  dsimp only [] at dispatchRun
  rw [decision] at dispatchRun
  refine dispatchRun (by simpa using good s live) ?_
  intro z state _ empty fits
  let tag := operandKind P layout p rounds l N rate arithmetic hArithmetic true (some copyMotion)
  let suspended := outer.frame (.inl ordinary, some ⟨tag, z⟩)
  have paid : (T.encFrame suspended).length + 1 ≤ charge :=
    forwarded_operand_frame_charge P layout p rounds l N rate arithmetic hArithmetic true
      (some copyMotion) outer ordinary z empty
  have parentFits : parentCharge ≤ W := by
    have := affordable .enter
    omega
  have parentRun := copy.parent.calls a (suspended :: waiting) state (digit state, state)
    wide Inv AnswerOk W parentBudget need (run state fits) parentRoom parentFits stateRoom fits
    (good state fits) affordable (actionCalls z empty)
  have frameRoom : (T.encFrame suspended).length ≤ W := by omega
  refine ⟨frameRoom, parentBudget, (Nat.add_le_add_right paid _).trans enough, ?_⟩
  have fresh := copy.outerFresh copyRequest
  change Calls T.body T.encFrame es a W (suspended :: waiting)
    ((outer.frame (copyRequest, none), none), state) parentBudget
    (copy.parent.encode (digit state), state) AnswerOk
  rw [fresh]
  exact parentRun

/-- Frames for the read selector and arithmetic root, plus the lower callback
reserve. The initial place is charged in the arithmetic root's units. -/
noncomputable def copyReadBudget
    {cap : α → ℕ} {decode : B → Option Dig} {encode : Dig → B}
    {detectorRoute : ScopedPort × ℕ → Call Q} {decodeParent : B → CopyParentRead.Answer Dig}
    {copyMotion : CopyMotion es eb}
    (copy : CopyForwarding P layout p rounds l N rate arithmetic hArithmetic T
      cap decode encode detectorRoute decodeParent copyMotion)
    (owner : CopyValueRead m) (reserve : ℕ) : ℕ :=
  let base := dispatchSystem P layout p rounds l N rate arithmetic hArithmetic true
    (some copyMotion)
  let numeric := copy.numeric (decide (owner.symbol = 0))
  copy.outer.factor * (2 * (encCall eq (copyAction .read)).length + 2 * Nat.card base.κ + 4) +
    (numeric.factor * (66 * owner.place + numeric.constant) + reserve)

/-- Split the parent digit scale between the arithmetic scheduler and a
reserve for its callbacks. Large backward digit jumps use the difference
between the caller and scheduler scales to pay for their encoded displacement. -/
theorem forwarded_copyOperand_budget
    {cap : α → ℕ} {decode : B → Option Dig} {encode : Dig → B}
    {detectorRoute : ScopedPort × ℕ → Call Q} {decodeParent : B → CopyParentRead.Answer Dig}
    {copyMotion : CopyMotion es eb}
    (copy : CopyForwarding P layout p rounds l N rate arithmetic hArithmetic T
      cap decode encode detectorRoute decodeParent copyMotion)
    (ordinary : Q)
    {i : Parameters m K} {owner : CopyValueRead m} {origin : ContributionStack.Call}
    {source : Row m}
    (selected : i.copyValueRead p rounds l N rate = some owner)
    (owned : i.call = some origin) (sourceRow : i.context.row = some source)
    (valid : i.forward.base.ValidGroup) (tier : Fin 2048) (scale coefficient fee : ℕ) :
    let outer := copy.outer
    let base := dispatchSystem P layout p rounds l N rate arithmetic hArithmetic true
      (some copyMotion)
    let target : Context m := ⟨i.context.modulus, i.context.roof, some (Row.ofCall owner.child)⟩
    let primary := decide (owner.symbol = 0)
    let expr := copyWeightedExpr primary rounds
    let gap := expr.height * gapBound expr
    let numeric := copy.numeric primary
    let slope := 66 * numeric.factor
    let extra := scale - slope
    let parentCharge := 2 * (eq' (outer.request (.inr (.inl (.inl true))))).length +
      copy.parent.overhead
    let readFee := outer.factor *
      (2 * (encCall eq (copyAction .read)).length + 2 * Nat.card base.κ + 4)
    let localFee := outer.factor * (2 * Nat.card base.κ + 6) +
      parentCharge + readFee + numeric.factor * numeric.constant
    let reserve := extra * (owner.place + gap) + fee + coefficient * target.rankAt tier
    slope + 2 * outer.factor ≤ scale →
    localFee + extra * gap + fee + scale * 20 ≤ coefficient * source.slack →
    (2 * outer.factor * (eq ordinary).length + outer.factor * (2 * Nat.card base.κ + 6)) +
        (parentCharge + copyReadBudget P layout p rounds l N rate arithmetic hArithmetic copy
          owner reserve) ≤
      2 * outer.factor * (eq ordinary).length + (scale * origin.place + coefficient * i.rank) ∧
      ∀ place frame, place ≤ owner.place + gap →
        frame ≤ fee + 2 * outer.factor * (owner.place - place) →
        frame + (scale * place + coefficient * target.rankAt tier) ≤
          numeric.factor * (66 * place) + reserve := by
  intro outer base target primary expr gap numeric slope extra parentCharge readFee localFee reserve
    scaleRoom credit
  obtain ⟨r, sourceOrigin, _, row, own, _, _, _, _, pay⟩ :=
    Parameters.copyValueRead_rank p rounds l N rate selected valid
  have sourceEq : r = source := Option.some.inj (row.symm.trans sourceRow)
  have originEq : sourceOrigin = origin := Option.some.inj (own.symm.trans owned)
  subst r sourceOrigin
  have room : slope ≤ scale := by omega
  have splitScale : slope + extra = scale := by dsimp only [extra]; omega
  constructor
  · have paid := (pay tier).2 scale coefficient (localFee + extra * gap + fee) credit
    change localFee + extra * gap + fee +
        (scale * owner.place + coefficient * target.rankAt tier) ≤
      scale * origin.place + coefficient * i.rank at paid
    have readCost : copyReadBudget P layout p rounds l N rate arithmetic hArithmetic copy
        owner reserve = readFee + numeric.factor * (66 * owner.place + numeric.constant) +
          reserve := by
      unfold copyReadBudget
      exact Nat.add_assoc .. |>.symm
    have placeEq : numeric.factor * (66 * owner.place) + extra * owner.place =
        scale * owner.place := by
      rw [← Nat.mul_assoc, Nat.mul_comm numeric.factor 66]
      change slope * owner.place + extra * owner.place = scale * owner.place
      rw [← Nat.add_mul, splitScale]
    have expanded : copyReadBudget P layout p rounds l N rate arithmetic hArithmetic copy
        owner reserve = readFee + numeric.factor * numeric.constant + scale * owner.place +
          extra * gap + fee + coefficient * target.rankAt tier := by
      rw [readCost]
      dsimp only [reserve]
      rw [Nat.mul_add numeric.factor (66 * owner.place) numeric.constant,
        Nat.mul_add extra owner.place gap]
      omega
    rw [expanded]
    dsimp only [localFee] at paid
    omega
  · intro place frame upper encoded
    have slopeEq : numeric.factor * (66 * place) = slope * place := by
      dsimp only [slope]
      rw [← Nat.mul_assoc, Nat.mul_comm numeric.factor 66]
    rw [slopeEq]
    apply copyCallback_budget upper room
    have rateRoom : 2 * outer.factor ≤ extra := by dsimp only [extra]; omega
    exact encoded.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ rateRoom) _)

/-- Use a lower-rank native execution for a scoped copy callback. The lower
execution receives both the replayed parameters and the physical entry-frame
credit, which it can spend when suspending that entry. -/
theorem forwarded_copyCallback_calls
    {cap : α → ℕ} {decode : B → Option Dig} {encode : Dig → B}
    {detectorRoute : ScopedPort × ℕ → Call Q} {decodeParent : B → CopyParentRead.Answer Dig}
    {copyMotion : CopyMotion es eb}
    (copy : CopyForwarding P layout p rounds l N rate arithmetic hArithmetic T
      cap decode encode detectorRoute decodeParent copyMotion)
    (a : α) (stack : List T.Frame)
    (rowContext : List P.Frame → α → Context m)
    (replay : Context.ScopeReplay p rounds N rowContext (fun r => (layout.scope r, none)))
    {i : Parameters m K} {owner : CopyValueRead m} {origin : ContributionStack.Call}
    (selected : i.copyValueRead p rounds l N rate = some owner)
    (owned : i.call = some origin) (valid : i.forward.base.ValidGroup)
    (detector : Option ℕ) (place : ℕ) (tier : Fin 2048) (scale coefficient fee W : ℕ)
    (s : S) (out : B × S) (AnswerOk : B → Prop) :
    let outer := copy.outer
    let base := dispatchSystem P layout p rounds l N rate arithmetic hArithmetic true
      (some copyMotion)
    let parents := outer.waiting stack
    let target : Context m := ⟨i.context.modulus, i.context.roof, some (Row.ofCall owner.child)⟩
    let primary := decide (owner.symbol = 0)
    let expr := copyWeightedExpr primary rounds
    let gap := expr.height * gapBound expr
    let slope := 66 * (copy.numeric primary).factor
    let reserve := (scale - slope) * (owner.place + gap) + fee + coefficient * target.rankAt tier
    let child : ScopedPort :=
      { ScopedPort.copy origin.descriptor owner.child.port owner.place place with
        detector := detector }
    let entry := layout.scopedEntry (detector, ⟨origin.descriptor, owner.child.port, place⟩)
    let history := (copyValueScope (K := K) origin.descriptor owner.child.port).map
      (fun r => (layout.scope r, none)) ++ older parents
    let frame := outer.frame (.inr (.inr child), none)
    rowContext (older parents) a = i.context →
    waitingPlace P layout p rounds l N rate arithmetic hArithmetic true (some copyMotion)
      parents = some owner.place →
    place ≤ owner.place + gap → slope + 2 * outer.factor ≤ scale →
    (T.encFrame frame).length + 1 ≤ fee + 2 * outer.factor * (owner.place - place) →
    ((base.par ((.inr (.inr child), parents), a)).1 = P.par ((entry, history), a) →
      rowContext history a = target → target.rankAt tier < i.rank →
      Calls T.body T.encFrame es a W stack ((frame, none), s)
        ((T.encFrame frame).length + 1 + (scale * place + coefficient * target.rankAt tier))
        out AnswerOk) →
    Calls T.body T.encFrame es a W stack ((frame, none), s)
      ((copy.numeric primary).factor * (66 * place) + reserve) out AnswerOk := by
  intro outer base parents target primary expr gap slope reserve child entry history frame
    context clock upper scaleRoom encoded lower
  obtain ⟨args, row, r, _, paid⟩ := system_copyCallback_rank P layout p rounds l N rate
    arithmetic hArithmetic rowContext replay a parents owned selected context valid
    detector place clock
  have rank : target.rankAt tier < i.rank := by
    have drop : r.slack + target.rankAt tier ≤ i.rank := (paid tier).1
    have positive : 0 < r.slack := r.query.slack_pos
    omega
  have room : slope ≤ scale := by omega
  have rateRoom : 2 * outer.factor ≤ scale - slope := by omega
  have fit : (T.encFrame frame).length + 1 ≤ fee + (scale - slope) * (owner.place - place) :=
    encoded.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ rateRoom) _)
  have pay := copyCallback_budget upper room (lower := coefficient * target.rankAt tier) fit
  have slopeEq : (copy.numeric primary).factor * (66 * place) = slope * place := by
    dsimp only [slope]
    rw [← Nat.mul_assoc, Nat.mul_comm (copy.numeric primary).factor 66]
  rw [slopeEq]
  exact (lower args row rank).weaken_budget pay

/-- Run the selected copy operand with the installed restoring parent.
The caller supplies the lower row and detector calls and the interpretation
of the host's movement replies and shared registers. -/
theorem forwarded_copyOperand_restore_calls
    {cap : α → ℕ} {decode : B → Option Dig} {encode : Dig → B}
    {detectorRoute : ScopedPort × ℕ → Call Q} {decodeParent : B → CopyParentRead.Answer Dig}
    {copyMotion : CopyMotion es eb}
    (copy : CopyForwarding P layout p rounds l N rate arithmetic hArithmetic T
      cap decode encode detectorRoute decodeParent copyMotion)
    (a : α) (ordinary : Q) (waiting : List T.Frame)
    (previous : Option (Σ k, (P.proc k).Z)) (returned : Option B)
    (owner : CopyValueRead m) (origin : ContributionStack.Call) (W budget reserve : ℕ)
    (value : S → ℕ → Dig) (detector : S → ℕ → ℕ → Dig)
    (s : S) (Inv : S → Prop) (AnswerOk : B → Prop) :
    let outer := copy.outer
    let base := dispatchSystem P layout p rounds l N rate arithmetic hArithmetic true
      (some copyMotion)
    let i := arithmetic (P.par ((ordinary, older (outer.waiting waiting)), a))
    let root : Call Q := .inr (.inl (.inl true))
    let variant := decide (owner.symbol = 0)
    let expr := copyWeightedExpr variant rounds
    let rootWidth := owner.place + expr.height * gapBound expr
    let digitAt := fun state => copyWeightedDigits variant rounds (value state) (detector state)
      owner.place
    let move := fun restore state =>
      i.copyValueMove p rounds l N rate restore (copyMotion.cursor state)
    let motion := fun restore state => copyMotion.reply (state, move restore state)
    let digit := fun state =>
      if (move false state).1 then digitAt (motion false state).2 else zeroDig
    let active := outer.frame (hostFrame P layout p rounds l N rate arithmetic hArithmetic
      true (some copyMotion) (ordinary, previous))
    let charge := 2 * outer.factor * (eq ordinary).length +
      outer.factor * (2 * Nat.card base.κ + 6)
    let parentCharge := 2 * (eq' (outer.request root)).length + copy.parent.overhead
    let readBudget := copyReadBudget P layout p rounds l N rate arithmetic hArithmetic copy
      owner reserve
    layout.intercept ordinary = true → P.kind ordinary = none →
    i.isSinglePortValue = false → i.copyValueRead p rounds l N rate = some owner →
    i.call = some origin →
    waitingPlace P layout p rounds l N rate arithmetic hArithmetic true (some copyMotion)
      ((.inl ordinary, none) :: outer.waiting waiting) = some owner.place →
    rootWidth ≤ cap a → 2 * (copy.numeric variant).factor ≤ reserve →
    charge + (parentCharge + readBudget) ≤ budget → budget ≤ W →
    (T.encFrame active).length ≤ W → (T.encFrame (outer.request root, none)).length ≤ W →
    (∀ restore : Bool, (T.encFrame
      (outer.request (copyAction (if restore then .restore else .enter)), none)).length ≤ W) →
    (∀ state, Inv state → (es state).length ≤ W) → Inv s →
    (∀ d, decode (encode d) = some d ∧ copy.parent.decode (encode d) = .inr d) →
    (∀ d, AnswerOk (encode d)) →
    (∀ restore state, Inv state →
      copy.parent.decode (motion restore state).1 = .inl (move restore state).1 ∧
        Inv (motion restore state).2 ∧ AnswerOk (motion restore state).1) →
    (∀ state, Inv state → (if (move false state).1 then (motion true (motion false state).2).2
      else (motion false state).2) = state) →
    (∀ (state : S) (input : CopyWeightedInput) (place : ℕ) (stack : List T.Frame),
      Inv state → (∃ n : expr.ScheduledNode, n.val.leaf? = some input) →
      place ≤ rootWidth →
      waitingPlace P layout p rounds l N rate arithmetic hArithmetic true (some copyMotion)
        (outer.waiting stack) = some owner.place →
      older (outer.waiting stack) = (ordinary, none) :: older (outer.waiting waiting) →
      let address := ScopedPort.copy origin.descriptor owner.child.port owner.place place
      let child : Call Q := match input with
        | .value => .inr (.inr address)
        | .detector index => detectorRoute (address, index)
      Calls T.body T.encFrame es a W stack ((outer.frame (child, none), none), state)
        ((copy.numeric variant).factor * (66 * place) + reserve)
        (encode (CopyWeightedInput.readDigit (value state) (detector state) input place),
          state) AnswerOk) →
    Calls T.body T.encFrame es a W waiting ((active, returned), s)
      budget (encode (digit s), s) AnswerOk := by
  classical
  intro outer base i root variant expr rootWidth digitAt move motion digit active charge
    parentCharge readBudget intercept nativeLeaf copyMode selected owned clockOwner rootRoom
    reserveRoom paid budgetRoom entryRoom parentRoom motionRoom stateRoom live codec good
    motionOk restores callback
  let enter := outer.request (copyAction .enter)
  let restore := outer.request (copyAction .restore)
  let query := outer.request (copyAction .read)
  let wide : Req' → S → B × S := fun q state =>
    if q = enter then motion false state
    else if q = restore then motion true state else (encode (digitAt state), state)
  have different₀ : restore ≠ enter := fun eq =>
    CopyParentRead.Request.noConfusion (copy.actionInjective eq)
  have different₁ : query ≠ enter := fun eq =>
    CopyParentRead.Request.noConfusion (copy.actionInjective eq)
  have different₂ : query ≠ restore := fun eq =>
    CopyParentRead.Request.noConfusion (copy.actionInjective eq)
  have enterWide (state : S) : wide enter state = motion false state := by simp [wide]
  have restoreWide (state : S) : wide restore state = motion true state := by
    simp [wide, different₀]
  have readWide (state : S) : wide query state = (encode (digitAt state), state) := by
    simp [wide, different₁, different₂]
  let need : CopyParentRead.Request → ℕ
    | .read => readBudget
    | _ => 0
  let oracle : CopyParentRead.Request → S → CopyParentRead.Answer Dig × S :=
    fun action state => (wide (outer.request (copyAction action)) state).map copy.parent.decode id
  have semantics (state : S) (valid : Inv state) :
      (CopyParentRead.proc zeroDig).raw.RunsTo () oracle
        ((CopyParentRead.proc zeroDig).start (), none) state (digit state, state) := by
    let moved := (motion false state).2
    have entry : oracle .enter state = (.inl (move false state).1, moved) := by
      change (wide enter state).map copy.parent.decode id = _
      rw [enterWide, Prod.map, (motionOk false state valid).1]
      rfl
    have read : oracle .read moved = (.inr (digitAt moved), moved) := by
      change (wide query moved).map copy.parent.decode id = _
      rw [readWide, Prod.map, (codec (digitAt moved)).2]
      rfl
    have back : (oracle .restore moved).2 = (motion true moved).2 := by
      change ((wide restore moved).map copy.parent.decode id).2 = _
      rw [restoreWide]
      rfl
    have run := (CopyParentRead.proc zeroDig).runsTo_raw () oracle state
    rw [CopyParentRead.run_proc_of_answers _ _ _ _ _ _ _ entry read back] at run
    have result : (if (move false state).1 then (digitAt moved, (motion true moved).2)
        else (zeroDig, moved)) = (digit state, state) := by
      have moveBack := restores state valid
      change (if (move false state).1 then (motion true moved).2 else moved) = state
        at moveBack
      dsimp only [digit]
      by_cases accepted : (move false state).1 = true
      · rw [ite_eq_left accepted] at moveBack
        rw [ite_eq_left accepted, ite_eq_left accepted, moveBack]
      · rw [ite_eq_right accepted] at moveBack
        rw [ite_eq_right accepted, ite_eq_right accepted, moveBack]
    rwa [result] at run
  rw [← copy.parentCodec.2]
  have affordable (action : CopyParentRead.Request) :
      parentCharge + need action ≤ parentCharge + readBudget := by
    cases action
    · exact Nat.le_add_right _ _
    · exact le_rfl
    · exact Nat.le_add_right _ _
  refine forwarded_copyOperand_calls P layout p rounds l N rate arithmetic hArithmetic
    copy a ordinary waiting previous returned owner W budget (parentCharge + readBudget) s
    digit wide Inv AnswerOk need intercept nativeLeaf copyMode selected budgetRoom paid
    affordable entryRoom parentRoom stateRoom live
    (fun state _ => by rw [copy.parentCodec.2]; exact good (digit state)) semantics ?_
  intro tag proc z _ suspended action saved state savedRoot _ valid
  let stack := saved :: suspended :: waiting
  have motionCall (restoreFlag : Bool) :
      let action := if restoreFlag then CopyParentRead.Request.restore
        else CopyParentRead.Request.enter
      Calls T.body T.encFrame es a W stack
        (((outer.request (copyAction action), none), none), state)
        0 (motion restoreFlag state) AnswerOk := by
    intro action
    have body := forwarded_copyMotion_body P layout p rounds l N rate arithmetic hArithmetic
      copy a ordinary waiting state restoreFlag saved (.inl ordinary, some ⟨tag, z⟩)
      rfl savedRoot intercept
    exact .ret body (motionRoom restoreFlag) (stateRoom state valid)
      (motionOk restoreFlag state valid).2.2
  cases action with
  | enter =>
    change Inv (wide enter state).2 ∧
      Calls T.body T.encFrame es a W stack (((enter, none), none), state)
        0 (wide enter state) AnswerOk
    rw [enterWide]
    exact ⟨(motionOk false state valid).2.1, motionCall false⟩
  | restore =>
    change Inv (wide restore state).2 ∧
      Calls T.body T.encFrame es a W stack (((restore, none), none), state)
        0 (wide restore state) AnswerOk
    rw [restoreWide]
    exact ⟨(motionOk true state valid).2.1, motionCall true⟩
  | read =>
    change Inv (wide query state).2 ∧ _
    rw [readWide]
    refine ⟨valid, ?_⟩
    obtain ⟨selectedRead, hostEq⟩ := forwarded_copyRead_owner P layout p rounds l N rate
      arithmetic hArithmetic copy a ordinary waiting saved owner (.inl ordinary, some ⟨tag, z⟩)
      rfl savedRoot intercept selected
    have width : readBudget ≤ W := by omega
    refine forwarded_copyRead_calls P layout p rounds l N rate arithmetic hArithmetic
      copy a stack owner (value state) (detector state) state W reserve AnswerOk
      selectedRead rootRoom (fun d => (codec d).1) good (stateRoom state valid) reserveRoom width ?_
    intro input place history leaf bound same
    have project := copyAction_waiting P layout p rounds l N rate arithmetic hArithmetic
      copy ordinary waiting saved (.inl ordinary, some ⟨tag, z⟩) rfl savedRoot
    change outer.waiting stack = _ at project
    have ⟨clock, ordinaryEq⟩ := copyNumeric_history_replay P layout p rounds l N rate arithmetic
      hArithmetic (copyEnabled := true) (motion := some copyMotion) variant
      ((copyAction .read, none) :: outer.waiting stack) (outer.waiting history) same
    rw [project] at clock ordinaryEq
    change _ = waitingPlace P layout p rounds l N rate arithmetic hArithmetic true
      (some copyMotion) ((.inl ordinary, none) :: outer.waiting waiting) at clock
    change _ = older ((.inl ordinary, none) :: outer.waiting waiting) at ordinaryEq
    have ordinaryTrace :
        older ((.inl ordinary, none) :: outer.waiting waiting) =
          (ordinary, none) :: older (outer.waiting waiting) := rfl
    have lower := callback state input place history valid leaf bound
      (clock.trans clockOwner) (ordinaryEq.trans ordinaryTrace)
    dsimp only []
    let hostArgs := base.par ((copyAction .read, outer.waiting stack), a)
    change arithmetic hostArgs.1 = i at hostEq
    have owns : (arithmetic hostArgs.1).call = some origin := by rw [hostEq]; exact owned
    have choice : (arithmetic hostArgs.1).copyValueRead p rounds l N rate = some owner := by
      rw [hostEq]
      exact selected
    rw [copyLowerRoute_eq p rounds l N rate arithmetic detectorRoute hostArgs input place
      owns choice]
    exact lower

end ForwardedOperand

end System

section Row

variable (e : NumExpr RowOutputInput) (K : ℕ)

private def intercept : Request e K → Bool
  | .inl (.inr (.inr r)) => r.isValueOperand
  | _ => false

private theorem intercept_space (e : NumExpr RowOutputInput) (K : ℕ) :
    ComputableInSpace (intercept (e := e) (K := K)) (encRequest e K) encBool
      fun q => (encRequest e K q).length := by
  let og := encOption TerminalFrame.encOrdinalRequest
  let rejection := encSum (encNumericEntry e) (encScheduledRequest e)
  refine (sumElim (sumElim (budget_const (encIn := encUnit) false)
    (sumElim (budget_const (encIn := og) false) (Route.isValueOperand_inSpace K)))
    (budget_const (encIn := rejection) false)).of_enc_eq ?_
  rintro ((u | (o | r)) | r) <;> rfl

private def digitReplay : Request e K → Option (ℕ ⊕ IndexedDigitOffset)
  | .inl (.inr (.inr r)) => r.digitReplay
  | _ => none

private theorem digitReplay_space (e : NumExpr RowOutputInput) (K : ℕ) :
    ComputableInSpace (digitReplay (e := e) (K := K)) (encRequest e K) encDigitReplay
      fun q => (encRequest e K q).length := by
  let og := encOption TerminalFrame.encOrdinalRequest
  let other := encSum (encNumericEntry e) (encScheduledRequest e)
  refine (sumElim (sumElim (budget_const (encIn := encUnit) none)
    (sumElim (budget_const (encIn := og) none) (Route.digitReplay_inSpace K)))
    (budget_const (encIn := other) none)).of_enc_eq ?_
  rintro ((u | (o | r)) | r) <;> rfl

/-- The ordinary numeric entry selected by a compact recursive operand. -/
private def entry (q : SinglePortOperand) : Request e K :=
  .inr (.inl ⟨none, ⟨q.ordinal, q.place⟩⟩)

private theorem entry_space (e : NumExpr RowOutputInput) (K : ℕ) :
    ComputableInSpace (entry (e := e) (K := K)) encSinglePortOperand (encRequest e K)
      fun q => (encSinglePortOperand q).length :=
  let q := budget_id (enc := encSinglePortOperand) (.refl _)
  budget_sumInr (budget_sumInl (encNumericEntry_mk_budget e (budget_const none)
    (encEntry_mk_budget (encSinglePortOperand_ordinal_budget q)
      (encSinglePortOperand_place_budget q))))

/-- The row stack's ordinary numeric entry and descriptor replay layout. -/
def rowLayout : Layout (encRequest e K) (OrdinalStack.encReply K) K where
  intercept := intercept e K
  digitReplay := digitReplay e K
  entry := entry e K
  detectorEntry := fun _ => .inl (.inr (.inl none))
  scope := fun r => .inl (.inr (.inr (.inl (.inl r))))
  idle := .inl (.inr (.inl none))
  zero := .inr (.inr (.inr zeroDig))
  intercept_space := intercept_space e K
  digitReplay_space := digitReplay_space e K
  entry_space := entry_space e K
  detectorEntry_space := budget_const _
  scope_space := budget_sumInl (budget_sumInr (budget_sumInr (budget_sumInl (budget_sumInl
    (budget_id (.refl _))))))

/-- The row operand uses the ordinary numeric entry at its ordinal and digit place. -/
theorem rowLayout_entry (q : SinglePortOperand) :
    (rowLayout e K).entry q = .inr (.inl ⟨none, ⟨q.ordinal, q.place⟩⟩) := by
  rfl

/-- The multiplication controller's ordinary value request in the row stack. -/
abbrev operandCall (origin place : ℕ) : Call (Request e K) :=
  .inl (.inl (.inr (.inr (operandRoute origin true place))))

end Row

end ValueOperand

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack.RowOutputStack

end
