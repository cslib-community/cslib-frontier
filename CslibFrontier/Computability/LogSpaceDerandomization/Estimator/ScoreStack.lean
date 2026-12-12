/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.InverseScoreProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer

/-!
# Shared stack for the score tally and row arithmetic

The digit callback of the inverse probe runs the retained-score reader. Its source and place
are replayed from the immediate caller and the row scope from the ordinary evaluator.
All three procedures share one stack. The live rounded word sits before the row state and
only the tour leaves can change it.
-/

public section

noncomputable section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack.ScoreStack

open Cslib.StreamArithmetic Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Cslib.Encoding (encSigma)

variable {α TPar RPar S : Type} {encA : α ↪ List Bool} {encT : TPar ↪ List Bool}
  {encR : RPar ↪ List Bool} {encS : S ↪ List Bool} {e : NumExpr RowOutputInput}
  {m K capacity : ℕ}

/-- The scored source tour's tally and callback requests. -/
abbrev TourCall (K : ℕ) :=
  ScoreTerminalTour.RoutedTally.Call (SourceTour.Node K) (SourceTour.Candidate K)

/-- Encode the scored source tour's tagged requests. -/
abbrev encTourCall (K : ℕ) :=
  ScoreTerminalTour.RoutedTally.encCall (SourceTour.encNode K) (SourceTour.encCandidate K)

/-- Encode a scored source reply as a tag and the tour answer or probe payload. -/
abbrev encTourReply (K : ℕ) :=
  ScoreTerminalTour.RoutedTally.encReply (SourceTour.encNode K)

/-- Calls on the assembled stack route to the tour, the live-word guard or the row evaluator. -/
abbrev StackRequest (e : NumExpr RowOutputInput) (K capacity : ℕ) :=
  TourCall K ⊕ (Unit ⊕ RowOutputStack.Request e capacity)

/-- A tag for tour calls, followed on the other side by the live-word guard or row route. -/
abbrev encRequest (e : NumExpr RowOutputInput) (K capacity : ℕ) :=
  encSum (encTourCall K) (RowOutputStack.encInverseScoreRequest e capacity)

/-- Tag the tour or inverse-probe reply separately from ordinary row replies. -/
abbrev encReply (K capacity : ℕ) :=
  encSum (encTourReply K) (OrdinalStack.encReply capacity)

/-- Frame the tour parameters and row parameters before the decoded digit request. -/
abbrev encParameters (K : ℕ) (encT : TPar ↪ List Bool) (encR : RPar ↪ List Bool) :=
  encPair encT (encPair encR (encOption (RowOutputStack.encScoreInput K)))

/-- Rebuild tour parameters from the enclosing row already replayed by the stack. -/
structure TourScope (encT : TPar ↪ List Bool) (m : ℕ) where
  /-- Read the original tour parameters and the active row. -/
  update : TPar × Context m → TPar
  /-- Rebuilding the parameters needs only space linear in the two encoded inputs. -/
  update_space : ComputableInSpace update (encPair encT encContext) encT
    fun x => (encPair encT encContext x).length

/-- Keep the tour parameters of a controller that does not read the row. -/
abbrev TourScope.keep (encT : TPar ↪ List Bool) (m : ℕ) : TourScope encT m :=
  ⟨Prod.fst, fst encT encContext⟩

/-- Update a tour's configuration while carrying its request through unchanged. -/
def TourScope.withRequest {Q : Type} (eq : Q ↪ List Bool) (scope : TourScope encT m) :
    TourScope (encPair encT eq) m :=
  let args := fst (encPair encT eq) encContext
  let root := snd (encPair encT eq) encContext
  ⟨fun ((parameters, request), row) => (scope.update (parameters, row), request),
    budget_prod (budget_comp_linear scope.update_space (budget_prod args.fst' root)) args.snd'⟩

/-- A request carried by a tour context update follows the parameters verbatim. -/
theorem TourScope.withRequest_apply {Q : Type} (eq : Q ↪ List Bool) (scope : TourScope encT m)
    (p : TPar) (q : Q) (c : Context m) :
    (scope.withRequest eq).update ((p, q), c) = (scope.update (p, c), q) := by
  unfold TourScope.withRequest
  rfl

variable
  (tally : ProcSystem encA encT (encTourCall K) (encTourReply K) (encPair encNat encS))
  (row : ProcSystem encA encR (RowOutputStack.encRequest e capacity)
    (OrdinalStack.encReply capacity) encS)

/-- Enter the inverse probe's existing digit callback as a procedure. -/
@[expose] def digitCall : TourCall K := .inr (.inr .digit)

private def isDigitCall : TourCall K → Bool
  | .inr (.inr .digit) => true
  | _ => false

private theorem isDigitCall_space :
    ComputableInSpace (isDigitCall (K := K)) (encTourCall K) encBool
      fun q => (encTourCall K q).length := by
  let eq := SourceTour.encScoredQuery K
  have ht := of_finite (encIn := encFinite ScoreTerminalTour.ProbeRequest)
    (encB := encBool) fun (tag : ScoreTerminalTour.ProbeRequest) =>
      match tag with | .guard => false | .digit => true
  refine (sumElim (budget_const (encIn := encOption encNat) false)
    (sumElim (budget_const (encIn := eq) false) ht)).of_enc_eq ?_
  rintro (u | q | tag)
  · rfl
  · rfl
  · cases tag <;> rfl

private def rowPart : StackRequest e K capacity →
    Option (RowOutputStack.Request e capacity)
  | .inr (.inr q) => some q
  | _ => none

private theorem rowPart_space :
    ComputableInSpace (rowPart (e := e) (K := K) (capacity := capacity))
      (encRequest e K capacity) (encOption (RowOutputStack.encRequest e capacity))
      fun q => (encRequest e K capacity q).length :=
  (sumElim (budget_const (encIn := encTourCall K) none)
    (sumElim (budget_const (encIn := encUnit) none)
      (budget_optionSome (budget_id (enc := RowOutputStack.encRequest e capacity) (.refl _)))))
    |>.of_enc_eq fun q => by rcases q with q | (u | q) <;> rfl

private def tourPart : StackRequest e K capacity → Option (TourCall K)
  | .inl q => some q
  | _ => none

private theorem tourPart_space :
    ComputableInSpace (tourPart (e := e) (K := K) (capacity := capacity))
      (encRequest e K capacity) (encOption (encTourCall K))
      fun q => (encRequest e K capacity q).length :=
  (sumElim (budget_optionSome (budget_id (enc := encTourCall K) (.refl _)))
    (budget_const (encIn := RowOutputStack.encInverseScoreRequest e capacity) none)).of_enc_eq
    fun q => by cases q <;> rfl

private def stackKind (q : StackRequest e K capacity) :
    Option (tally.κ ⊕ (Unit ⊕ row.κ)) :=
  match q with
  | .inl c => if isDigitCall c then some (.inr (.inl ())) else (tally.kind c).map .inl
  | .inr (.inl _) => none
  | .inr (.inr r) => (row.kind r).map fun k => .inr (.inr k)

private theorem stackKind_space :
    let _ := tally.finite
    let _ := row.finite
    ComputableInSpace (stackKind tally row) (encRequest e K capacity)
      (encOption (encFinite (tally.κ ⊕ (Unit ⊕ row.κ))))
      fun q => (encRequest e K capacity q).length := by
  let _ := tally.finite
  let _ := row.finite
  let out := encOption (encFinite (tally.κ ⊕ (Unit ⊕ row.κ)))
  have ht := budget_comp_linear (optionElim (encE := out) none (of_finite (some ∘ Sum.inl)))
    tally.kind_space
  have hr := budget_comp_linear (optionElim (encE := out) none
    (of_finite (some ∘ Sum.inr ∘ Sum.inr))) row.kind_space
  refine (sumElim (budget_ite isDigitCall_space (budget_const (some (.inr (.inl ())))) ht)
    (sumElim (budget_const none) hr)).of_enc_eq ?_
  rintro (q | (u | q))
  · by_cases h : isDigitCall q
    · simp [stackKind, h, out]
    · cases hq : tally.kind q <;> simp [stackKind, h, hq, out]
  · rfl
  · cases hq : row.kind q <;> simp [stackKind, hq, out]

private def digitAnswer : ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig) →
    Option (Bool ⊕ OrdinalStack.Reply capacity)
  | .inr (.inl b) => some (.inl b)
  | _ => none

private theorem digitAnswer_space :
    ComputableInSpace (digitAnswer (K := K) (capacity := capacity))
      (encTourReply K) (encOption (RowOutputStack.encInverseScoreAnswer capacity))
      fun q => (encTourReply K q).length :=
  (sumElim (budget_const (encIn := ScoreTerminalTour.encAnswer (SourceTour.encNode K)) none)
    (sumElim (budget_optionSome (budget_sumInl (encC := OrdinalStack.encReply capacity)
      (budget_id (enc := encBool) (.refl _)))) (budget_const (encIn := encDig) none))).of_enc_eq
    fun q => by rcases q with q | (b | d) <;> rfl

private def scoreReply :
    ((ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
      OrdinalStack.Reply capacity) →
    Option (Bool ⊕ OrdinalStack.Reply capacity)
  | .inl a => digitAnswer a
  | .inr a => some (.inr a)

private theorem scoreReply_space :
    ComputableInSpace (scoreReply (K := K) (capacity := capacity)) (encReply K capacity)
      (encOption (RowOutputStack.encInverseScoreAnswer capacity))
      fun q => (encReply K capacity q).length :=
  (sumElim digitAnswer_space (budget_optionSome (budget_sumInr
    (budget_id (enc := OrdinalStack.encReply capacity) (.refl _))))).of_enc_eq
    fun q => by cases q <;> rfl

variable (walk N : ℕ) (classify : RowAccessClass) (θ : ℝ) (b precision : ℕ)

private def controller : tally.κ ⊕ (Unit ⊕ row.κ) →
    RawProc (encParameters K encT encR) (encRequest e K capacity)
      (encReply K capacity) (encReply K capacity)
  | .inl k =>
    let p := (tally.proc k).comap Prod.fst (fst encT _)
    let p := p.mapAnswers (Sum.elim some (fun _ => none)) Sum.inl
      (sumElim (budget_optionSome (budget_id (.refl _))) (budget_const none))
      (budget_sumInl (budget_id (.refl _)))
    p.mapAsk (Sum.inl ∘ Prod.snd) (budget_sumInl (snd _ _))
  | .inr (.inl _) =>
    let p := RowOutputStack.inverseScoreProc e m walk capacity N K classify θ b precision
    let p := p.raw.comap (fun x => x.2.2) (snd encT _).snd'
    let p := p.mapAnswers scoreReply (Sum.inl ∘ Sum.inr) scoreReply_space
      (budget_sumInl (budget_sumInr (budget_id (.refl _))))
    p.mapAsk (Sum.inr ∘ Prod.snd) (budget_sumInr (snd _ _))
  | .inr (.inr k) =>
    let p := (row.proc k).comap (fun x => x.2.1) (snd encT _).fst'
    let p := p.mapAnswers (Sum.elim (fun _ => none) some) Sum.inr
      (sumElim (budget_const none) (budget_optionSome (budget_id (.refl _))))
      (budget_sumInr (budget_id (.refl _)))
    p.mapAsk (Sum.inr ∘ Sum.inr ∘ Prod.snd) (budget_sumInr (budget_sumInr (snd _ _)))

local notation "ctrl" => controller (m := m) tally row walk N classify θ b precision

private abbrev Saved := Option (Σ k, (ctrl k).Z)

local notation "saved" => Saved (m := m) tally row walk N classify θ b precision

private abbrev encSaved : saved ↪ List Bool :=
  let _ := tally.finite
  let _ := row.finite
  encOption (encSigma (encFinite (tally.κ ⊕ (Unit ⊕ row.κ))) fun k => (ctrl k).enc)

private abbrev StackTrace :=
  StackRequest e K capacity ×
    List (StackRequest e K capacity × saved)

local notation "trace" => StackTrace (m := m) tally row walk N classify θ b precision

private abbrev encTrace : trace ↪ List Bool :=
  ProcSystem.encRequestStack (encRequest e K capacity)
    (encSaved (m := m) tally row walk N classify θ b precision)

local notation "encTraceHere" => encTrace (m := m) tally row walk N classify θ b precision

private def tallyTrace (x : trace) : TourCall K × List tally.Frame :=
  ((tourPart x.1).getD (.inl none),
    x.2.filterMap fun f => (tourPart f.1).map (fun q => (q, none)))

private theorem tallyTrace_space :
    ComputableInSpace (tallyTrace (m := m) tally row walk N classify θ b precision) encTraceHere
      (ProcSystem.encRequestStack (encTourCall K) (encOption tally.encZ))
      fun x => (encTraceHere x).length :=
  ProcSystem.projectRequests_space tourPart (.inl none) none tourPart_space

private def rowIdle : RowOutputStack.Request e capacity :=
  .inl (.inr (.inl none))

private def rowTrace (x : trace) : RowOutputStack.Request e capacity × List row.Frame :=
  ((rowPart x.1).getD rowIdle, x.2.filterMap fun f => (rowPart f.1).map (fun q => (q, none)))

private theorem rowTrace_space :
    ComputableInSpace (rowTrace (m := m) tally row walk N classify θ b precision) encTraceHere
      (ProcSystem.encRequestStack (RowOutputStack.encRequest e capacity) (encOption row.encZ))
      fun x => (encTraceHere x).length :=
  ProcSystem.projectRequests_space rowPart rowIdle none rowPart_space

private def waitingScore (x : trace) :
    ScoreTerminalTour.Request (SourceTour.Node K) (SourceTour.Candidate K) :=
  let parent := x.2.headD (.inl (.inl none), none)
  ScoreTerminalTour.RoutedTally.scoreRequest ((tourPart parent.1).getD (.inl none))

private theorem waitingScore_space :
    ComputableInSpace (waitingScore (m := m) tally row walk N classify θ b precision) encTraceHere
      (SourceTour.encScoredQuery K) fun x => (encTraceHere x).length := by
  let eq := encRequest e K capacity
  let ef := encPair eq (encSaved (m := m) tally row walk N classify θ b precision)
  have h := (budget_headD (.inl (.inl none), none) (snd eq (encList ef))).fst'
  exact (budget_comp_linear ScoreTerminalTour.RoutedTally.scoreRequest_inSpace
    (budget_optionGetD (.inl none) (budget_comp_linear tourPart_space h))).of_enc_eq fun _ => rfl

variable (rowContext : RPar → Context m) (place : TPar → ℕ)
  (hcontext : ComputableInSpace rowContext encR encContext fun r => (encR r).length)
  (hplace : ComputableInSpace place encT encNat fun t => (encT t).length)

variable (tourScope : TourScope encT m)

private def parameters (x : trace × α) :=
  let tp := tally.par (tallyTrace (m := m) tally row walk N classify θ b precision x.1, x.2)
  let rp := row.par (rowTrace (m := m) tally row walk N classify θ b precision x.1, x.2)
  let q := waitingScore (m := m) tally row walk N classify θ b precision x.1
  let c := rowContext rp
  let prepared := tourScope.update (tp, c)
  (prepared, rp, RowOutputStack.replayedScoreInput c (place prepared) q)

include hcontext hplace in
private theorem parameters_space :
    ComputableInSpace (parameters tally row walk N classify θ b precision rowContext place
      tourScope)
      (encPair encTraceHere encA) (encParameters K encT encR)
      fun x => (encTraceHere x.1).length + (encA x.2).length.log2 := by
  let B := fun x : trace × α => (encTraceHere x.1).length + (encA x.2).length.log2
  have hc : CoversContext encTraceHere encA B := .refl _
  have logBound : (fun x => (encA x.2).length.log2) ≼ B := .of_le fun _ => Nat.le_add_left _ _
  have regs := budget_registers hc
  have t := budget_let (S := fun a => (encA a).length.log2)
    (budget_comp_linear (tallyTrace_space (m := m) tally row walk N classify θ b precision) regs)
    tally.par_space hc logBound
  have r := budget_let (S := fun a => (encA a).length.log2)
    (budget_comp_linear (rowTrace_space (m := m) tally row walk N classify θ b precision) regs)
    row.par_space hc logBound
  have q := budget_comp_linear
    (waitingScore_space (m := m) tally row walk N classify θ b precision) regs
  have c := budget_comp_linear hcontext r
  have prepared := budget_comp_linear tourScope.update_space (budget_prod t c)
  have origin := budget_comp_linear RowOutputStack.replayedScoreInput_space
    (budget_prod c (budget_prod (budget_comp_linear hplace prepared) q))
  exact budget_prod prepared (budget_prod r origin)

private def stackLeaf (x : (trace × (ℕ × S)) × α) :=
  let ((tr, (word, live)), a) := x
  match tr.1 with
  | .inl _ =>
    (tally.leaf ((tallyTrace (m := m) tally row walk N classify θ b precision tr, (word, live)),
      a)).map Sum.inl id
  | .inr (.inl _) => (.inl (.inr (.inl (decide (word = 0)))), (word, live))
  | .inr (.inr _) =>
    (row.leaf ((rowTrace (m := m) tally row walk N classify θ b precision tr, live), a)).map
      Sum.inr (word, ·)

private theorem stackLeaf_space :
    let er := encPair encTraceHere (encPair encNat encS)
    ComputableInSpace (stackLeaf (m := m) tally row walk N classify θ b precision)
      (encPair er encA) (encPair (encReply K capacity) (encPair encNat encS))
      fun x => (er x.1).length + (encA x.2).length.log2 := by
  let es := encPair encNat encS
  let er := encPair encTraceHere es
  let B := fun x : (trace × (ℕ × S)) × α => (er x.1).length + (encA x.2).length.log2
  have hc : CoversContext er encA B := .refl _
  have logBound : (fun x => (encA x.2).length.log2) ≼ B := .of_le fun _ => Nat.le_add_left _ _
  have regs := budget_registers hc
  have t := budget_let (S := fun a => (encA a).length.log2)
    (budget_prod (budget_comp_linear
      (tallyTrace_space (m := m) tally row walk N classify θ b precision) regs.fst') regs.snd')
    tally.leaf_space hc logBound
  have r := budget_let (S := fun a => (encA a).length.log2)
    (budget_prod (budget_comp_linear
      (rowTrace_space (m := m) tally row walk N classify θ b precision) regs.fst') regs.snd'.snd')
    row.leaf_space hc logBound
  have tr := budget_prod (budget_sumInl (encC := OrdinalStack.encReply capacity) t.fst') t.snd'
  have rr := budget_prod (budget_sumInr (encB := encTourReply K) r.fst')
    (budget_prod regs.snd'.fst' r.snd')
  have bit := budget_natEq regs.snd'.fst' (budget_const 0)
  have guard := budget_prod (budget_sumInl (encC := OrdinalStack.encReply capacity)
    (budget_sumInr (encB := ScoreTerminalTour.encAnswer (SourceTour.encNode K))
      (budget_sumInl (encC := encDig) bit))) regs.snd'
  have req := regs.fst'.fst'
  have ht := budget_optionIsSome (budget_comp_linear tourPart_space req)
  have hr := budget_optionIsSome (budget_comp_linear rowPart_space req)
  refine (budget_ite ht tr (budget_ite hr rr guard)).of_enc_eq ?_
  rintro ⟨⟨⟨q, waiting⟩, word, live⟩, a⟩
  rcases q with q | (u | q) <;> rfl

include hcontext hplace in
/-- Run the tally, retained-score procedure and row controllers on a single evaluator.
Replay the original calls of each underlying subsystem with empty local states. -/
def system (scope : TourScope encT m := .keep encT m) :
    ProcSystem encA (encParameters K encT encR) (encRequest e K capacity) (encReply K capacity)
      (encPair encNat encS) where
  κ := tally.κ ⊕ (Unit ⊕ row.κ)
  finite := let _ := tally.finite; let _ := row.finite; inferInstance
  kind := stackKind tally row
  proc := ctrl
  par := parameters tally row walk N classify θ b precision rowContext place scope
  leaf := stackLeaf (m := m) tally row walk N classify θ b precision
  kind_space := stackKind_space tally row
  par_space := parameters_space tally row walk N classify θ b precision rowContext place
    hcontext hplace scope
  leaf_space := stackLeaf_space (m := m) tally row walk N classify θ b precision

private def scoreOwner (c : Context m) : Bool :=
  c.row.any fun r => match r.task.kind with
    | .score _ => true
    | _ => false

private theorem scoreOwner_space :
    ComputableInSpace (scoreOwner (m := m)) encContext encBool
      fun c => (encContext c).length := by
  let e := encFinite (Fin 3)
  let kind := RowKind.cases_inSpace (encB := encBool) m false (budget_const false)
    (budget_finite (fun i : Fin 3 => decide (i = 2)) (fst e encNat))
  let row := budget_id (enc := encRow (m := m)) (.refl _)
  let check := optionElim false (budget_comp_linear kind
    (encRowTaskData_kind_budget (encRow_task_budget row)))
  refine (budget_comp_linear check
    (encContext_row_budget (budget_id (enc := encContext) (.refl _)))).of_enc_eq ?_
  intro c
  cases h : c.row with
  | none => simp [scoreOwner, h]
  | some r => cases k : r.task.kind <;> simp [scoreOwner, h, k]

private def unitScoreBodyRequest (node : e.ScheduledNode) :
    (Unit ⊕ RowOutputStack.Request e capacity) → (Unit ⊕ RowOutputStack.Request e capacity)
  | .inr (.inr (.inl entry)) => .inr (.inr (.inl {entry with node := some node}))
  | q => q

/-- At a retained-score digit call, redirect a numeric entry to the unit-score node.
The guard, ordinal queries, exposure reads and arithmetic continuations keep their routes. -/
@[expose] def unitScoreRequest (node : e.ScheduledNode) :
    StackRequest e K capacity → StackRequest e K capacity
  | .inr (.inr (.inr (.inl entry))) => .inr (.inr (.inr (.inl {entry with node := some node})))
  | q => q

private theorem unitScoreRequest_space (node : e.ScheduledNode) :
    ComputableInSpace (unitScoreRequest (K := K) (capacity := capacity) node)
      (encRequest e K capacity) (encRequest e K capacity)
      fun q => (encRequest e K capacity q).length := by
  let en := RowOutputStack.encNumericEntry e
  let entry := RowOutputStack.encNumericEntry_mk_budget e (budget_const (some node))
    (RowOutputStack.encNumericEntry_position_budget e (budget_id (enc := en) (.refl _)))
  let numeric := sumElim
    (budget_sumInl (encC := NumExpr.encScheduledRequest e) entry)
    (budget_sumInr (encB := en) (budget_id (enc := NumExpr.encScheduledRequest e) (.refl _)))
  let row := sumElim
    (budget_sumInl (encC := encSum en (NumExpr.encScheduledRequest e))
      (budget_id (enc := OrdinalStack.encRequest capacity) (.refl _)))
    (budget_sumInr (encB := OrdinalStack.encRequest capacity) numeric)
  let guard := sumElim
    (budget_sumInl (encC := RowOutputStack.encRequest e capacity)
      (budget_id (enc := encUnit) (.refl _)))
    (budget_sumInr (encB := encUnit) row)
  exact (sumElim
    (budget_sumInl (encC := RowOutputStack.encInverseScoreRequest e capacity)
      (budget_id (enc := encTourCall K) (.refl _)))
    (budget_sumInr (encB := encTourCall K) guard)).of_enc_eq fun q => by
    rcases q with q | (u | ((u | a | r) | (entry | operand))) <;> rfl

/-- Replacing the node adds at most the bits for a present finite node and its framing. -/
private theorem unitScoreRequest_length_le (node : e.ScheduledNode)
    (q : StackRequest e K capacity) :
    (encRequest e K capacity (unitScoreRequest node q)).length ≤
      (encRequest e K capacity q).length + 2 * ((encFinite e.ScheduledNode node).length + 1) := by
  rcases q with q | (u | ((u | a | r) | (entry | operand)))
  all_goals first
    | exact Nat.le_add_right ..
    | simp only [unitScoreRequest, encRequest, RowOutputStack.encInverseScoreRequest,
        RowOutputStack.encRequest, encSum_inr, encSum_inl, List.length_cons,
        RowOutputStack.encNumericEntry_apply, length_encPair, encOption_some]
      omega

section UnitScore

variable (P : ProcSystem encA (encParameters K encT encR) (encRequest e K capacity)
    (encReply K capacity) (encPair encNat encS))
  (reader : P.κ → Bool) (node : e.ScheduledNode)
  (owner : RPar → Context m)
  (ownerSpace : ComputableInSpace owner encR encContext fun x => (encR x).length)

/-- Select the numeric entry using the active replayed row and the caller's kind. -/
def unitScoreAsk (k : P.κ) :
    (TPar × RPar × Option ((KeptVisitInput × SourceTour.Node K) × ℕ)) ×
      StackRequest e K capacity → StackRequest e K capacity :=
  fun ((_, rp, _), q) =>
    if reader k && scoreOwner (owner rp) then unitScoreRequest node q else q

include ownerSpace in
/-- Selecting the numeric node uses the active parameter and request budget. -/
theorem unitScoreAsk_space (k : P.κ) :
    let enc := encPair (encParameters K encT encR) (encRequest e K capacity)
    ComputableInSpace (unitScoreAsk P reader node owner k) enc (encRequest e K capacity)
      fun x => (enc x).length := by
  let ep := encParameters K encT encR
  let eq := encRequest e K capacity
  have scope := budget_comp_linear ownerSpace (fst ep eq).snd'.fst'
  have test := budget_boolAnd (budget_const (reader k))
    (budget_comp_linear scoreOwner_space scope)
  exact budget_ite test (budget_comp_linear (unitScoreRequest_space node) (snd ep eq)) (snd ep eq)

include ownerSpace in
/-- Use the unit-score expression for digit reads from a replayed score row.
Selection is made from the live procedure parameters. The frame, parameter reconstruction
and leaf behavior are inherited from the original evaluator. -/
@[expose] def withUnitScore : ProcSystem encA (encParameters K encT encR) (encRequest e K capacity)
    (encReply K capacity) (encPair encNat encS) :=
  { P with
    proc := fun k => (P.proc k).mapAsk (unitScoreAsk P reader node owner k)
      (unitScoreAsk_space P reader node owner ownerSpace k) }

include ownerSpace in
/-- Select a score node when one is supplied. Keeping the controller record
outside the selection makes its state type and encoding independent of the node. -/
@[expose] def withOptionalUnitScore (node : Option e.ScheduledNode) :
    ProcSystem encA (encParameters K encT encR) (encRequest e K capacity)
      (encReply K capacity) (encPair encNat encS) :=
  { P with
    proc := fun k =>
      { P.proc k with
        view := node.elim (P.proc k).view fun value =>
          ((withUnitScore P reader value owner ownerSpace).proc k).view
        Saves := node.elim (P.proc k).Saves fun value =>
          ((withUnitScore P reader value owner ownerSpace).proc k).Saves
        view_space := by
          cases node with
          | none => exact (P.proc k).view_space
          | some value =>
            exact ((withUnitScore P reader value owner ownerSpace).proc k).view_space } }

include ownerSpace in
/-- The selected-node reader runs with the same local states and the redirected oracle. -/
theorem withUnitScore_runsTo {k : P.κ} {params}
    {oracle : StackRequest e K capacity → (ℕ × S) → _}
    {s : ℕ × S} {out} :
    (P.proc k).RunsTo params (fun q => oracle (unitScoreAsk P reader node owner k (params, q)))
      ((P.proc k).start params, none) s out →
    ((withUnitScore P reader node owner ownerSpace).proc k).RunsTo params oracle
      (((withUnitScore P reader node owner ownerSpace).proc k).start params, none) s out :=
  RawProc.RunsTo.mapAsk (unitScoreAsk_space P reader node owner ownerSpace k)

include ownerSpace in
/-- The rewritten child is the only change to a suspended request. The score reader
keeps the original frame and recomputes the node from replayed parameters. -/
theorem withUnitScore_saves {k : P.κ} {params q} {z : (P.proc k).Z}
    (h : ((withUnitScore P reader node owner ownerSpace).proc k).Saves params z q) :
    ∃ r, (P.proc k).Saves params z r ∧ q = unitScoreAsk P reader node owner k (params, r) ∧
      (encRequest e K capacity q).length ≤
        (encRequest e K capacity r).length + 2 * ((encFinite e.ScheduledNode node).length + 1) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r,
      (P.proc k).Saves params z r ∧ q = unitScoreAsk P reader node owner k (params, r) := h
  refine ⟨r, hr, rfl, ?_⟩
  rcases params with ⟨_, rp, _⟩
  dsimp only [unitScoreAsk]
  split
  · exact unitScoreRequest_length_le node r
  · exact Nat.le_add_right ..

include ownerSpace in
/-- Run a remapped controller with certificates for its selected child calls.
The caller's frame budget is the original frame budget, since the node is replayed. -/
theorem withUnitScore_calls (a : α) (q : StackRequest e K capacity)
    (waiting : List P.Frame) {k : P.κ} (hkind : P.kind q = some k)
    {s : ℕ × S} {out} {W fuel : ℕ} {Inv : ℕ × S → Prop}
    {AnswerOk : _ → Prop} (oracle : StackRequest e K capacity → (ℕ × S) → _)
    (hs : Inv s) (hstate : ∀ live, Inv live → (encPair encNat encS live).length ≤ W)
    (hentry : (P.encFrame (q, none)).length ≤ W) (hanswer : AnswerOk out.1) :
    let evaluator := withUnitScore P reader node owner ownerSpace
    let params := P.par ((q, waiting), a)
    let route r := unitScoreAsk P reader node owner k (params, r)
    (P.proc k).RunsTo params (fun r => oracle (route r)) ((P.proc k).start params, none)
      s out →
    (∀ z r live, (P.proc k).Saves params z r → Inv live →
      (P.encFrame (q, some ⟨k, z⟩)).length ≤ W ∧ Inv (oracle (route r) live).2 ∧
      ∃ childFuel, (P.encFrame (q, some ⟨k, z⟩)).length + 1 + childFuel ≤ fuel ∧
        Calls evaluator.body evaluator.encFrame (encPair encNat encS) a W
          ((q, some ⟨k, z⟩) :: waiting) (((route r, none), none), live) childFuel
          (oracle (route r) live) AnswerOk) →
    Calls evaluator.body evaluator.encFrame (encPair encNat encS) a W waiting
      (((q, none), none), s) fuel out AnswerOk := by
  intro evaluator params route hrun hchild
  have ran := withUnitScore_runsTo P reader node owner ownerSpace hrun
  refine evaluator.calls_raw (Inv := Inv) hkind rfl ran hentry ?_ hstate ?_ hs hanswer
  · intro z child hSave
    obtain ⟨r, hr, _, _⟩ :=
      withUnitScore_saves P reader node owner ownerSpace (k := k) (params := params) hSave
    exact (hchild z r s hr hs).1
  · intro z child live hSave valid
    obtain ⟨r, hr, he, _⟩ :=
      withUnitScore_saves P reader node owner ownerSpace (k := k) (params := params) hSave
    rw [he]
    exact (hchild z r live hr valid).2

/-- An active score row selects the unit node at a numeric request. -/
theorem unitScoreAsk_of_score {k : P.κ} {tp : TPar} {rp : RPar}
    {input : Option ((KeptVisitInput × SourceTour.Node K) × ℕ)} {r : Row m} {i : ℕ}
    (hreader : reader k = true) (hrow : (owner rp).row = some r)
    (hscore : r.task.kind = .score i) (entry : RowOutputStack.NumericEntry e) :
    unitScoreAsk P reader node owner k ((tp, rp, input), .inr (.inr (.inr (.inl entry)))) =
      .inr (.inr (.inr (.inl {entry with node := some node}))) := by
  simp [unitScoreAsk, scoreOwner, hreader, hrow, hscore, unitScoreRequest]

/-- The wrapper sends the probe guard and every retained score request to the same
destination as an inverse reader constructed with the selected arithmetic node. -/
theorem unitScoreAsk_on_inverseScoreRequest {k : P.κ} {tp : TPar} {rp : RPar}
    {input : Option ((KeptVisitInput × SourceTour.Node K) × ℕ)} {r : Row m} {i : ℕ}
    (hreader : reader k = true) (hrow : (owner rp).row = some r)
    (hscore : r.task.kind = .score i) (place : ℕ)
    (request : Unit ⊕ SourceTour.RoutedScoreRequest capacity) :
    unitScoreAsk P reader node owner k
      ((tp, rp, input), .inr (request.map id (RowOutputStack.scoreRequest place ·))) =
      .inr (request.map id (RowOutputStack.scoreRequest place · (some node))) := by
  rcases request with guard | request
  · simp [unitScoreAsk, scoreOwner, hreader, hrow, hscore, unitScoreRequest]
  · cases request <;> simp [unitScoreAsk, scoreOwner, hreader, hrow, hscore,
      unitScoreRequest, RowOutputStack.scoreRequest]

/-- Other procedure kinds retain their requests even inside a score row. -/
theorem unitScoreAsk_of_otherKind {k : P.κ} (h : reader k = false) (params) (q) :
    unitScoreAsk P reader node owner k (params, q) = q := by
  rcases params with ⟨_, _, _⟩
  simp [unitScoreAsk, h]

include ownerSpace in
/-- Selecting a score node preserves steps of every other procedure and leaf. -/
theorem withUnitScore_body_of_otherKind (a : α) (q : StackRequest e K capacity)
    (stored : Option (Σ k, (P.proc k).Z)) (answer : Option
      ((ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply capacity))
    (waiting : List P.Frame) (s : ℕ × S)
    (inactive : ∀ k, P.kind q = some k → reader k = false) :
    let selected := withUnitScore P reader node owner ownerSpace
    selected.body (((((q, stored), answer), waiting), s), a) =
      P.body (((((q, stored), answer), waiting), s), a) := by
  intro selected
  cases hkind : P.kind q with
  | none =>
    have hselected : selected.kind q = none := hkind
    erw [selected.body_leaf_of_kind hselected, P.body_leaf_of_kind hkind]
    rfl
  | some k =>
    have hselected : selected.kind q = some k := hkind
    erw [selected.body_proc_of_kind hselected, P.body_proc_of_kind hkind]
    let params := P.par ((q, waiting), a)
    let resume := stored.bind (untag k)
    have step : (selected.proc k).again params resume answer =
        (P.proc k).again params resume answer := by
      erw [RawProc.again_eq, RawProc.again_eq]
      change ((P.proc k).view (params, resume.elim ((P.proc k).start params, none)
        fun z => (z, answer))).map
          (Prod.map id fun r => unitScoreAsk P reader node owner k (params, r)) id = _
      cases (P.proc k).view (params, resume.elim ((P.proc k).start params, none)
        fun z => (z, answer)) with
      | inl request =>
        obtain ⟨z, r⟩ := request
        change Sum.inl (z, unitScoreAsk P reader node owner k (params, r)) = .inl (z, r)
        rw [unitScoreAsk_of_otherKind P reader node owner (inactive k hkind)]
      | inr result => rfl
    erw [step]
    rfl

include ownerSpace in
/-- An inactive dispatcher kind keeps the same oracle when a score node is selected. -/
theorem withOptionalUnitScore_runsTo_of_inactive (node : Option e.ScheduledNode)
    {k : P.κ} (inactive : reader k = false) {params}
    {oracle : StackRequest e K capacity → ℕ × S → _} {state : ℕ × S} {out}
    (run : (P.proc k).RunsTo params oracle ((P.proc k).start params, none) state out) :
    let selected := withOptionalUnitScore P reader owner ownerSpace node
    (selected.proc k).RunsTo params oracle ((selected.proc k).start params, none) state out := by
  cases node with
  | none => exact run
  | some value =>
    apply withUnitScore_runsTo P reader value owner ownerSpace
    have route : (fun q => oracle (unitScoreAsk P reader value owner k (params, q))) = oracle :=
      funext fun q => congrArg oracle (unitScoreAsk_of_otherKind P reader value owner inactive _ q)
    rw [route]
    exact run

include ownerSpace in
/-- The selected evaluator saves the original request in inactive kinds. -/
theorem withOptionalUnitScore_save_of_inactive (node : Option e.ScheduledNode)
    {k : P.κ} (inactive : reader k = false) {params q} {z : (P.proc k).Z}
    (hselected : ((withOptionalUnitScore P reader owner ownerSpace node).proc k).Saves params z q) :
    (P.proc k).Saves params z q := by
  cases node with
  | none => exact hselected
  | some value =>
    obtain ⟨r, hr, eq, _⟩ :=
      withUnitScore_saves P reader value owner ownerSpace hselected
    rw [unitScoreAsk_of_otherKind P reader value owner inactive] at eq
    exact eq.symm ▸ hr

end UnitScore

local notation "sys" => system tally row walk N classify θ b precision rowContext place
  hcontext hplace tourScope

/-- The scored dispatcher reconstructs both subsystems from their requests. Suspended local
states can be erased without changing the reconstructed parameters or the leaf reply. -/
theorem system_erase_saved (q : StackRequest e K capacity) (waiting : List (sys).Frame)
    (a : α) :
    let erased := waiting.map fun f => ((f.1, none) : (sys).Frame)
    (sys).par ((q, erased), a) = (sys).par ((q, waiting), a) ∧
      ∀ s, (sys).leaf ((((q, erased), s), a)) = (sys).leaf ((((q, waiting), s), a)) := by
  intro erased
  let erase (f : (sys).Frame) : (sys).Frame := (f.1, none)
  have ht : tallyTrace (m := m) tally row walk N classify θ b precision (q, erased) =
      tallyTrace (m := m) tally row walk N classify θ b precision (q, waiting) := by
    let project (f : (sys).Frame) : Option tally.Frame :=
      (tourPart f.1).map (·, none)
    exact congrArg (fun l => ((tourPart q).getD (.inl none), l))
      (List.filterMap_map (f := erase) (g := project) (l := waiting))
  have hr : rowTrace (m := m) tally row walk N classify θ b precision (q, erased) =
      rowTrace (m := m) tally row walk N classify θ b precision (q, waiting) := by
    let project (f : (sys).Frame) : Option row.Frame :=
      (rowPart f.1).map (·, none)
    exact congrArg (fun l => ((rowPart q).getD rowIdle, l))
      (List.filterMap_map (f := erase) (g := project) (l := waiting))
  have hq : waitingScore (m := m) tally row walk N classify θ b precision (q, erased) =
      waitingScore (m := m) tally row walk N classify θ b precision (q, waiting) := by
    have head := List.headD_map (f := fun f : (sys).Frame => ((f.1, none) : (sys).Frame))
      (l := waiting) (a := (.inl (.inl none), none))
    exact congrArg (fun f => ScoreTerminalTour.RoutedTally.scoreRequest
      ((tourPart f.1).getD (.inl none))) head
  constructor
  · change parameters tally row walk N classify θ b precision rowContext place tourScope ((q,
    erased), a) =
      parameters tally row walk N classify θ b precision rowContext place tourScope ((q,
        waiting), a)
    unfold parameters
    rw [ht, hr, hq]
  · intro s
    rcases q with q | (_ | q)
    · exact congrArg (fun tr => (tally.leaf ((tr, s), a)).map Sum.inl id) ht
    · rfl
    · exact congrArg (fun tr => (row.leaf ((tr, s.2), a)).map Sum.inr (s.1, ·)) hr

/-- Score and tally callbacks leave the idle row replay to the ordinary row
controller. Each tagged scope request projects to that controller unchanged. -/
theorem system_scopeReplay (p : EstimatorParams) (rounds : ℕ)
    (replay : Context.ScopeReplay p rounds N
      (fun waiting a => rowContext (row.par ((.inl (.inr (.inl none)), waiting), a)))
      (fun r => (.inl (.inr (.inr (.inl (.inl r)))), none))) :
    Context.ScopeReplay p rounds N
      (fun waiting a =>
        let (_, params, _) := (sys).par ((.inr (.inr (.inl (.inr (.inl none)))), waiting), a)
        rowContext params)
      (fun r => (.inr (.inr (.inl (.inr (.inr (.inl (.inl r)))))), none)) :=
  replay.transport
    (List.filterMap fun f => (rowPart f.1).map (fun q => (q, none)))
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The entry at the probe's digit callback runs the retained-score reader. -/
def digitKind : (sys).κ := by
  unfold system
  exact .inr (.inl ())

/-- The assembled system intercepts the digit entry before the tally's leaf dispatcher. -/
theorem system_digit_kind :
    (sys).kind (.inl digitCall) =
      some (digitKind tally row walk N classify θ b precision rowContext place hcontext hplace
        tourScope) :=
  by unfold system digitKind stackKind; rfl

/-- A suspended probe supplies the request for the digit procedure. The row and precision
use the same replay as the underlying procedures. -/
theorem system_digit_parameters (waiting : List (sys).Frame) (a : α)
    (q : ScoreTerminalTour.Request (SourceTour.Node K) (SourceTour.Candidate K))
    (frame : Option (Σ k, ((sys).proc k).Z)) :
    let parent : (sys).Frame := (.inl (.inr (.inl q)), frame)
    let (tp, rp, input) := (sys).par ((.inl digitCall, parent :: waiting), a)
    input = RowOutputStack.replayedScoreInput (rowContext rp) (place tp) q := by
  unfold system parameters waitingScore
  rfl

/-- Suspending a tour request leaves the digit controller's replayed row parameters in force. -/
theorem system_digit_row_parameters (waiting : List (sys).Frame) (a : α)
    (q : TourCall K) (localState : Option (Σ k, ((sys).proc k).Z)) :
    let parent : (sys).Frame := (.inl q, localState)
    let rowPar := fun (_, rp, _) => rp
    rowPar ((sys).par ((.inl digitCall, parent :: waiting), a)) =
      rowPar ((sys).par ((.inl digitCall, waiting), a)) := by
  rfl

/-- The score reader's guard is a leaf on the assembled evaluator. It checks the
current word and returns both registers intact. -/
theorem system_liveGuard (waiting : List (sys).Frame) (a : α) (word : ℕ) (s : S) :
    (sys).kind (.inr (.inl ())) = none ∧
      (sys).leaf ((((.inr (.inl ()), waiting), (word, s)), a)) =
        (.inl (.inr (.inl (decide (word = 0)))), (word, s)) := by
  unfold system stackKind stackLeaf
  exact ⟨rfl, rfl⟩

/-- Row leaves mutate their own shared register while preserving the tally's word. -/
theorem system_rowLeaf_word (q : RowOutputStack.Request e capacity)
    (waiting : List (sys).Frame) (a : α) (word : ℕ) (s : S) :
    let (_, (next, _)) := (sys).leaf ((((.inr (.inr q), waiting), (word, s)), a))
    next = word := by
  unfold system stackLeaf
  rfl

/-- The raw run in the assembled digit entry is the inverse-score run, with its
calls and answer embedded in the common protocol. -/
theorem system_digit_runsTo (waiting : List (sys).Frame) (a : α) (s : ℕ × S)
    (out : (Bool ⊕ Dig) × (ℕ × S))
    (model : Unit ⊕ RowOutputStack.Request e capacity → ℕ × S →
      (Bool ⊕ OrdinalStack.Reply capacity) × (ℕ × S))
    (oracle : StackRequest e K capacity → ℕ × S →
      ((ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply capacity) × (ℕ × S))
    (hroute : ∀ r live, oracle (.inr r) live =
      (model r live).map (Sum.elim (fun bit => .inl (.inr (.inl bit))) Sum.inr) id) :
    let params := (sys).par ((.inl digitCall, waiting), a)
    let input := (fun (_, _, input) => input) params
    let localProc := RowOutputStack.inverseScoreProc e m walk capacity N K classify θ b precision
    let p := (sys).proc
      (digitKind tally row walk N classify θ b precision rowContext place hcontext hplace tourScope)
    localProc.raw.RunsTo input model (localProc.start input, none) s out →
    p.RunsTo params oracle (p.start params, none) s (out.map (Sum.inl ∘ Sum.inr) id) := by
  intro params input localProc p h
  change (ctrl (.inr (.inl ()))).RunsTo params oracle _ s _
  unfold controller
  refine RawProc.RunsTo.mapAsk _ ?_
  apply RawProc.RunsTo.mapAnswers
  · exact h.comap (snd encT _).snd'
  · intro r live
    simp only [Function.comp_apply]
    rw [hroute]
    rcases model r live with ⟨bit | reply, s'⟩ <;> exact ⟨rfl, rfl⟩

/-- Test whether a kind is the score-digit reader rather than a tally or row controller. -/
def isDigitKind : (sys).κ → Bool := by
  unfold system
  exact fun | .inr (.inl _) => true | _ => false

/-- On a replayed score row the installed inverse digit callback runs the
selected arithmetic node. The same guard and row oracle govern the whole
run, including early exits when the word register is occupied. -/
theorem system_unitScore_digit_runsTo (unitScore : e.ScheduledNode)
    (waiting : List (sys).Frame) (a : α) (s : ℕ × S)
    (read : ((KeptVisitInput × SourceTour.Node K) × ℕ) → Dig)
    (model : Unit ⊕ RowOutputStack.Request e capacity → ℕ × S →
      (Bool ⊕ OrdinalStack.Reply capacity) × (ℕ × S))
    (oracle : StackRequest e K capacity → ℕ × S →
      ((ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply capacity) × (ℕ × S))
    (hroute : ∀ r live, oracle (.inr r) live =
      (model r live).map (Sum.elim (fun bit => .inl (.inr (.inl bit))) Sum.inr) id) :
    let base := sys
    let caller := isDigitKind tally row walk N classify θ b precision rowContext place
      hcontext hplace tourScope
    let normalized := withUnitScore base caller unitScore rowContext hcontext
    let tag := digitKind tally row walk N classify θ b precision rowContext place hcontext hplace
      tourScope
    let params := base.par ((.inl digitCall, waiting), a)
    let input := (fun (_, _, input) => input) params
    let localProc := RowOutputStack.scoreProc e m walk capacity N K classify θ b precision
      (some unitScore)
    let rowOracle r live := (model (.inr r) live).map (Sum.elim (fun _ => .inl false) id) id
    (∃ rowData j, (rowContext ((fun (_, rp, _) => rp) params)).row = some rowData ∧
      rowData.task.kind = .score j) →
    (input.isSome → model (.inl ()) s = (.inl (decide (s.1 = 0)), s)) →
    (∀ args, input = some args → s.1 = 0 →
      localProc.raw.RunsTo args rowOracle (localProc.start args, none) s (read args, s)) →
    let p := normalized.proc tag
    p.RunsTo params oracle (p.start params, none) s
      (.inl (.inr (if s.1 = 0 then input.elim (.inl false) (fun v => .inr (read v))
        else .inl false)), s) := by
  intro base caller normalized tag params input localProc rowOracle owner guard score p
  obtain ⟨rowData, j, hrow, hscore⟩ := owner
  change (rowContext params.2.1).row = some rowData at hrow
  have hreader : caller tag = true := rfl
  let oldModel r live := model (unitScoreBodyRequest unitScore r) live
  let routed r live := oracle (unitScoreAsk base caller unitScore rowContext tag (params, r)) live
  have digitRun := RowOutputStack.inverseScoreProc_runsTo e m walk capacity N K classify θ b
    precision input s oldModel guard read none (by
      intro args hi hw
      apply RowOutputStack.scoreProc_runsTo_of_route e m walk capacity N K classify θ b precision
        (some unitScore) none args rowOracle _ s (read args, s)
      · intro r live
        cases r <;> rfl
      · exact score args hi hw)
  have oldRoute (r : Unit ⊕ RowOutputStack.Request e capacity) (live : ℕ × S) :
      routed (.inr r) live =
        (oldModel r live).map (Sum.elim (fun bit => .inl (.inr (.inl bit))) Sum.inr) id := by
    have hr : unitScoreRequest (K := K) unitScore (.inr r) =
        .inr (unitScoreBodyRequest unitScore r) := by
      rcases r with u | ((u | a | q) | (entry | operand)) <;> rfl
    have hp : params = (params.1, params.2.1, params.2.2) := rfl
    change oracle (unitScoreAsk base caller unitScore rowContext tag (params, .inr r)) live = _
    conv_lhs => rw [hp]
    simpa only [oldModel, unitScoreAsk, hreader, hrow, scoreOwner, hscore,
      Option.any_some, Bool.and_true, ite_true, hr] using
      hroute (unitScoreBodyRequest unitScore r) live
  have run := system_digit_runsTo tally row walk N classify θ b precision rowContext place
    hcontext hplace tourScope waiting a s _ oldModel routed oldRoute digitRun
  exact withUnitScore_runsTo base caller unitScore rowContext hcontext run

/-- The procedure kind of a tally or probe survives embedding in the common stack. -/
def tourKind (k : tally.κ) : (sys).κ := by
  unfold system
  exact .inl k

/-- Only the probe's digit callback is intercepted. Other tour entries retain
their procedure or leaf dispatch. -/
theorem system_tour_kind (q : TourCall K) (hne : q ≠ digitCall) :
    (sys).kind (.inl q) = (tally.kind q).map
      (tourKind tally row walk N classify θ b precision rowContext place hcontext hplace
        tourScope) := by
  have h : isDigitCall q = false := by
    rcases q with u | q | tag
    · rfl
    · rfl
    · cases tag with
      | guard => rfl
      | digit => exact (hne rfl).elim
  unfold system stackKind tourKind
  simp [h, id]

/-- Replay the tour calls in the common stack, omitting row and live-word guard
entries and initializing each projected saved state to empty. -/
def tourWaiting (waiting : List (sys).Frame) : List tally.Frame :=
  waiting.filterMap fun f => (tourPart f.1).map (fun q => (q, none))

/-- A suspended tour call is the immediate caller in the projected tour trace. -/
theorem tourWaiting_cons (q : TourCall K) (frame : Option (Σ k, ((sys).proc k).Z))
    (waiting : List (sys).Frame) :
    tourWaiting tally row walk N classify θ b precision rowContext place hcontext hplace tourScope
        ((.inl q, frame) :: waiting) =
      (q, none) :: tourWaiting tally row walk N classify θ b precision rowContext place
        hcontext hplace tourScope waiting := by
  unfold tourWaiting
  rfl

/-- A precision marker beneath ordinary frames still selects the tour's precision. -/
theorem tourWaiting_replay_append_marker (waiting : List (sys).Frame) (t : ℕ)
    (h : ∀ frame ∈ waiting, ∀ u, frame.1 ≠ .inl (.inl (some u))) :
    let marker : (sys).Frame := (.inl (.inl (some t)), none)
    ScoreTerminalTour.RoutedTally.replayPrecision
      (tourWaiting tally row walk N classify θ b precision rowContext place hcontext hplace
        tourScope (waiting ++ [marker])) = some t := by
  intro marker
  unfold tourWaiting
  rw [List.filterMap_append, ScoreTerminalTour.RoutedTally.replayPrecision_append_of_no_marker]
  · exact ScoreTerminalTour.RoutedTally.replayPrecision_cons_marker t none []
  · intro projected hm u tag
    obtain ⟨frame, hf, he⟩ := List.mem_filterMap.mp hm
    obtain ⟨q, hq, hp⟩ := Option.map_eq_some_iff.mp he
    have request : tourPart frame.1 = some (.inl (some u)) :=
      hq.trans (congrArg some ((congrArg Prod.fst hp).trans tag))
    rcases frame with ⟨q | q, value⟩
    · exact h _ hf u (congrArg Sum.inl (Option.some.inj request))
    · cases request

/-- The tour updates its replayed parameters with the active row also read by the digit
callback. -/
theorem system_tour_parameters (q : TourCall K) (waiting : List (sys).Frame) (a : α) :
    let params := (sys).par ((.inl q, waiting), a)
    let history := tourWaiting tally row walk N classify θ b precision rowContext place
      hcontext hplace tourScope waiting
    let rowParams := (fun (_, rp, _) => rp) params
    params.1 = tourScope.update (tally.par ((q, history), a), rowContext rowParams) := by
  unfold system parameters tallyTrace tourWaiting
  rfl

/-- The existing tour leaf runs in the projected tour trace with the same shared state. -/
theorem system_tour_leaf (q : TourCall K) (waiting : List (sys).Frame) (a : α)
    (s : ℕ × S) :
    (sys).leaf ((((.inl q, waiting), s), a)) =
      (tally.leaf (((q, tourWaiting tally row walk N classify θ b precision rowContext place
        hcontext hplace tourScope waiting), s), a)).map Sum.inl id := by
  unfold system stackLeaf tallyTrace tourWaiting
  rfl

/-- Lift a raw tally or probe run to the common stack. This lets the probe's restoring
digit oracle be discharged by the native digit entry. -/
theorem system_tour_runsTo (waiting : List (sys).Frame) (a : α) (q : TourCall K)
    (k : tally.κ) (s : ℕ × S)
    (out : (ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) × (ℕ × S))
    (model : TourCall K → ℕ × S →
      (ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) × (ℕ × S))
    (oracle : StackRequest e K capacity → ℕ × S →
      ((ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply capacity) × (ℕ × S))
    (hroute : ∀ r live, oracle (.inl r) live = (model r live).map Sum.inl id) :
    let params := (sys).par ((.inl q, waiting), a)
    let proc := (sys).proc
      (tourKind tally row walk N classify θ b precision rowContext place hcontext hplace
        tourScope k)
    (tally.proc k).RunsTo params.1 model ((tally.proc k).start params.1, none) s out →
    proc.RunsTo params oracle (proc.start params, none) s (out.map Sum.inl id) := by
  intro params proc h
  change (ctrl (.inl k)).RunsTo params oracle _ s _
  unfold controller
  refine RawProc.RunsTo.mapAsk _ ?_
  apply RawProc.RunsTo.mapAnswers
  · exact h.comap (fst encT _)
  · intro r live
    simp only [Function.comp_apply]
    rw [hroute]
    exact ⟨rfl, rfl⟩

/-- Embed the request and its optional local tour state on the common stack. -/
def embedTourFrame (frame : tally.Frame) : (sys).Frame := by
  unfold system
  exact (.inl frame.1, frame.2.map fun ⟨k, z⟩ => ⟨.inl k, z⟩)

/-- A suspended tally or probe keeps its local state when embedded on the common stack. -/
@[expose] def tourFrame (q : TourCall K) (k : tally.κ) (z : (tally.proc k).Z) : (sys).Frame :=
  embedTourFrame tally row walk N classify θ b precision rowContext place hcontext hplace tourScope
    (q, some ⟨k, z⟩)

/-- A saved tally or probe step requests an embedded tour child and keeps the
local frame that its original controller would save. -/
theorem system_tour_saves (waiting : List (sys).Frame) (a : α) (q : TourCall K)
    (k : tally.κ) (req : StackRequest e K capacity) :
    let params := (sys).par ((.inl q, waiting), a)
    let tag := tourKind tally row walk N classify θ b precision rowContext place hcontext hplace
      tourScope k
    ∀ {z : ((sys).proc tag).Z}, ((sys).proc tag).Saves params z req →
      ∃ source frame, req = .inl source ∧ (tally.proc k).Saves params.1 frame source ∧
        ((.inl q, some ⟨tag, z⟩) : (sys).Frame) =
          tourFrame tally row walk N classify θ b precision rowContext place hcontext hplace
            tourScope q k frame := by
  intro params tag z hs
  let frame : (tally.proc k).Z := by exact z
  change ∃ r, (tally.proc k).Saves params.1 frame r ∧ req = .inl r at hs
  obtain ⟨r, hr, rfl⟩ := hs
  exact ⟨r, frame, rfl, hr, rfl⟩

/-- Embedding a suspended tour frame adds an outer request tag and may enlarge the kind
tag. In particular it leaves the probe's relative digit-place credit available. -/
theorem tourFrame_length_le (q : TourCall K) (k : tally.κ) (z : (tally.proc k).Z) :
    let evaluator := sys
    (evaluator.encFrame
      (tourFrame tally row walk N classify θ b precision rowContext place hcontext hplace tourScope
        q k z)).length ≤
      (tally.encFrame (q, some ⟨k, z⟩)).length + 2 * Nat.card evaluator.κ + 2 := by
  intro evaluator
  let _ := tally.finite
  let _ := evaluator.finite
  let tag : evaluator.κ := by
    change tally.κ ⊕ (Unit ⊕ row.κ)
    exact .inl k
  let frame : (evaluator.proc tag).Z := by exact z
  change (evaluator.encFrame (.inl q, some ⟨tag, frame⟩)).length ≤ _
  rw [evaluator.length_encFrame_some (.inl q) tag frame, tally.length_encFrame_some]
  have htag : (encFinite evaluator.κ tag).length ≤ Nat.card evaluator.κ :=
    (length_encFinite_lt tag).le
  change 2 * (encRequest e K capacity (.inl q)).length + 2 * (encFinite evaluator.κ tag).length +
      ((tally.proc k).enc z).length + 3 ≤ _
  simp only [encRequest, encSum_inl, List.length_cons]
  omega

/-- The extra frame charge for embedding the tour dispatch is independent of the
request and the saved local state. -/
theorem embedTourFrame_length_le (frame : tally.Frame) :
    let evaluator := sys
    (evaluator.encFrame
      (embedTourFrame tally row walk N classify θ b precision rowContext place hcontext hplace
        tourScope frame)).length ≤
      (tally.encFrame frame).length + 2 * Nat.card evaluator.κ + 2 := by
  intro evaluator
  rcases frame with ⟨q, _ | ⟨k, z⟩⟩
  · change (evaluator.encFrame (.inl q, none)).length ≤ _
    change (encPair (encRequest e K capacity) (encOption evaluator.encZ) (.inl q, none)).length ≤
      (encPair (encTourCall K) (encOption tally.encZ) (q, none)).length +
        2 * Nat.card evaluator.κ + 2
    simp only [length_encPair, encOption_none, List.length_nil, encRequest,
      encSum_inl, List.length_cons]
    omega
  · exact tourFrame_length_le tally row walk N classify θ b precision rowContext place hcontext
      hplace tourScope q k z

/-- A row request has a controller on the scored stack exactly when it has one
on the row stack. -/
theorem system_row_hasKind (q : RowOutputStack.Request e capacity) :
    ((sys).kind (.inr (.inr q))).isSome = (row.kind q).isSome := by
  change ((row.kind q).map (fun k => Sum.inr (Sum.inr k))).isSome = _
  exact Option.isSome_map

/-- The row evaluator replays the waiting row requests, including numeric operands. -/
def rowWaiting (waiting : List (sys).Frame) : List row.Frame :=
  waiting.filterMap fun f => (rowPart f.1).map (fun q => (q, none))

/-- Enter a row request using exactly the projected row waiting stack. -/
theorem system_row_parameters (q : RowOutputStack.Request e capacity)
    (waiting : List (sys).Frame) (a : α) :
    let (_, params, _) := (sys).par ((.inr (.inr q), waiting), a)
    params = row.par ((q, rowWaiting tally row walk N classify θ b precision
      rowContext place hcontext hplace tourScope waiting), a) := by
  unfold system parameters rowTrace rowWaiting
  rfl

/-- Include a row frame without changing its local controller state. -/
def rowFrame (frame : row.Frame) : (sys).Frame := by
  unfold system
  exact (.inr (.inr frame.1), frame.2.map fun ⟨k, z⟩ => ⟨.inr (.inr k), z⟩)

local notation "liftRow" =>
  rowFrame tally row walk N classify θ b precision rowContext place hcontext hplace tourScope

local notation "rows" =>
  rowWaiting tally row walk N classify θ b precision rowContext place hcontext hplace tourScope

/-- The projected row trace already has empty saved states. -/
theorem rowWaiting_erase (waiting : List (sys).Frame) :
    ((rows) waiting).map (fun f => (f.1, none)) = (rows) waiting := by
  induction waiting with
  | nil => rfl
  | cons frame waiting ih =>
    unfold rowWaiting at ih ⊢
    rw [List.filterMap_cons]
    cases rowPart frame.1 <;> simp only [Option.map_none, Option.map_some, List.map_cons, ih]

/-- The guarded stack only needs the original row request from an included frame. -/
theorem rowFrame_request (frame : row.Frame) : ((liftRow) frame).1 = .inr (.inr frame.1) := by
  unfold rowFrame
  rfl

/-- Enter a row call without a saved controller state. -/
theorem rowFrame_fresh (q : RowOutputStack.Request e capacity) :
    (liftRow) (q, none) = (.inr (.inr q), none) := by
  unfold rowFrame
  rfl

/-- Row replay records the request and ignores the controller's saved state. -/
theorem rowWaiting_cons (q : RowOutputStack.Request e capacity)
    (z : Option (Σ k, ((sys).proc k).Z)) (waiting : List (sys).Frame) :
    (rows) ((.inr (.inr q), z) :: waiting) = (q, none) :: (rows) waiting := by
  unfold rowWaiting
  rfl

private theorem rowFrame_cons (frame : row.Frame) (waiting : List (sys).Frame) :
    (rows) ((liftRow) frame :: waiting) = (frame.1, none) :: (rows) waiting := by
  unfold rowWaiting rowFrame
  rfl

local notation "rowFactor" => 2 * Nat.card (ProcSystem.κ (sys)) + 5

/-- A row frame and delimiter fit the same fixed overhead at each nesting level. -/
theorem rowFrame_cost (frame : row.Frame) :
    ((sys).encFrame ((liftRow) frame)).length + 1 ≤
      rowFactor * ((row.encFrame frame).length + 1) := by
  let _ := row.finite
  let _ := (sys).finite
  let overhead := 2 * Nat.card (sys).κ + 4
  have hb : ((sys).encFrame ((liftRow) frame)).length ≤
      (row.encFrame frame).length + overhead := by
    rcases frame with ⟨q, _ | ⟨k, z⟩⟩
    · simp only [rowFrame, Option.map_none, ProcSystem.encFrame, length_encPair,
        encOption_none, List.length_nil]
      change 2 * (encRequest e K capacity (.inr (.inr q))).length + 1 ≤
        2 * (RowOutputStack.encRequest e capacity q).length + 1 + overhead
      simp only [encRequest, encSum_inr, List.length_cons, overhead]
      omega
    · let tag : (sys).κ := by unfold system; exact .inr (.inr k)
      have ht := (length_encFinite_lt tag).le
      change ((sys).encFrame (.inr (.inr q), some ⟨tag, z⟩)).length ≤ _
      rw [(sys).length_encFrame_some (.inr (.inr q)) tag z, row.length_encFrame_some]
      change 2 * (encRequest e K capacity (.inr (.inr q))).length +
        2 * (encFinite (sys).κ tag).length + ((row.proc k).enc z).length + 3 ≤ _
      simp only [encRequest, encSum_inr, List.length_cons, overhead]
      omega
  have hscale : overhead ≤ overhead * ((row.encFrame frame).length + 1) :=
    Nat.le_mul_of_pos_right overhead (Nat.succ_pos _)
  change _ ≤ (overhead + 1) * _
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- A row step keeps its controller state and leaves the score word unchanged. -/
theorem rowBody_map (a : α)
    (hpar : ∀ q waiting, row.par ((q, waiting.map fun f => (f.1, none)), a) =
      row.par ((q, waiting), a))
    (hleaf : ∀ q waiting live, row.leaf (((q, waiting.map fun f => (f.1, none)), live), a) =
      row.leaf (((q, waiting), live), a))
    {l : List row.Frame} {waiting : List (sys).Frame}
    (hwaiting : (rows) waiting = l.map fun f => (f.1, none))
    (control : row.Frame × Option (OrdinalStack.Reply capacity)) (s : S) (word : ℕ) :
    (sys).body (((((liftRow) control.1, control.2.map Sum.inr), waiting), (word, s)), a) =
      (row.body (((control, l), s), a)).map (Sum.map (Prod.map (liftRow) (liftRow)) Sum.inr)
        (word, ·) := by
  rcases control with ⟨⟨q, stored⟩, answer⟩
  let combined := (sys)
  let embedKind : row.κ ↪ combined.κ :=
    ⟨fun k => by change tally.κ ⊕ (Unit ⊕ row.κ); exact .inr (.inr k),
      fun _ _ he => Sum.inr.inj (Sum.inr.inj he)⟩
  let embedSaved : (Σ k, (row.proc k).Z) → Σ k, (combined.proc k).Z :=
    fun ⟨k, z⟩ => ⟨embedKind k, z⟩
  have hkind : combined.kind (.inr (.inr q)) = (row.kind q).map embedKind := rfl
  change combined.body (((((.inr (.inr q), stored.map embedSaved), answer.map Sum.inr), waiting),
    (word, s)), a) = _
  cases hk : row.kind q with
  | none =>
    rw [hk, Option.map_none] at hkind
    rw [combined.body_leaf_of_kind hkind, row.body_leaf_of_kind hk]
    change ((row.leaf (((q, (rows) waiting), s), a)).map Sum.inr (word, ·)).map Sum.inr id = _
    rw [hwaiting, hleaf]
    rcases row.leaf (((q, l), s), a) with ⟨reply, live⟩
    rfl
  | some k =>
    rw [hk, Option.map_some] at hkind
    rw [combined.body_proc_of_kind hkind, row.body_proc_of_kind hk]
    have hp : (combined.par ((.inr (.inr q), waiting), a)).2.1 = row.par ((q, l), a) := by
      change row.par ((q, (rows) waiting), a) = _
      rw [hwaiting, hpar]
    have hs : (stored.map embedSaved).bind
        (untag (Z := fun t => (combined.proc t).Z) (embedKind k)) = stored.bind (untag k) := by
      have h := untag_map (Z' := fun t => (combined.proc t).Z) embedKind (fun _ z => z) k stored
      rw [Option.map_id_fun'] at h
      exact h
    let p' := combined.par ((.inr (.inr q), waiting), a)
    let p := row.par ((q, l), a)
    let tagReply := Sum.inr (α := ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig))
      (β := OrdinalStack.Reply capacity)
    have decode : (answer.map tagReply).bind (Sum.elim (fun _ => none) some) = answer := by
      cases answer <;> rfl
    have step : (combined.proc (embedKind k)).again p' (stored.bind (untag k))
        (answer.map tagReply) =
        ((row.proc k).again p (stored.bind (untag k)) answer).map
          (Prod.map id (Sum.inr ∘ Sum.inr)) Sum.inr := by
      change (ctrl (.inr (.inr k))).again _ _ _ = _
      refine (RawProc.again_routed (row.proc k) (snd encT _).fst'
        (sumElim (budget_const none) (budget_optionSome (budget_id (.refl _))))
        (budget_sumInr (budget_id (.refl _)))
        (budget_sumInr (budget_sumInr (snd _ _))) p' _ _).trans ?_
      rw [show p'.2.1 = p from hp, decode]
      rfl
    rw [hs]
    erw [step]
    cases (row.proc k).again p (stored.bind (untag k)) answer <;> rfl

/-- Score selection leaves ordinary tour steps intact, including probe
start and resume transitions. The digit entry has its own controller. -/
theorem optionalUnitScore_tourBody (node : Option e.ScheduledNode) (a : α)
    (q : TourCall K) (hne : q ≠ digitCall)
    (stored : Option (Σ k, ((sys).proc k).Z)) (answer : Option
      ((ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply capacity))
    (waiting : List (sys).Frame) (state : ℕ × S) :
    let reader := isDigitKind tally row walk N classify θ b precision rowContext place
      hcontext hplace tourScope
    let selected := withOptionalUnitScore (sys) reader rowContext hcontext node
    selected.body (((((.inl q, stored), answer), waiting), state), a) =
      (sys).body (((((.inl q, stored), answer), waiting), state), a) := by
  cases node with
  | none => exact rfl
  | some node =>
    intro reader selected
    apply withUnitScore_body_of_otherKind (sys) reader node rowContext hcontext a
    intro k hk
    have mapped := system_tour_kind tally row walk N classify θ b precision rowContext place
      hcontext hplace tourScope q hne
    rw [hk] at mapped
    cases h : tally.kind q with
    | none => rw [h] at mapped; cases mapped
    | some tour =>
      rw [h, Option.map_some] at mapped
      obtain rfl := Option.some.inj mapped
      rfl

/-- Ordinary row steps on the selected evaluator use the same frame and row
history as on the original scored evaluator. -/
theorem unitScore_rowBody_map (node : Option e.ScheduledNode) (a : α)
    (hpar : ∀ q waiting, row.par ((q, waiting.map fun f => (f.1, none)), a) =
      row.par ((q, waiting), a))
    (hleaf : ∀ q waiting live, row.leaf (((q, waiting.map fun f => (f.1, none)), live), a) =
      row.leaf (((q, waiting), live), a))
    {l : List row.Frame} {waiting : List (sys).Frame}
    (hwaiting : (rows) waiting = l.map fun f => (f.1, none))
    (control : row.Frame × Option (OrdinalStack.Reply capacity)) (s : S) (word : ℕ) :
    let reader := isDigitKind tally row walk N classify θ b precision rowContext place
      hcontext hplace tourScope
    let selected := withOptionalUnitScore (sys) reader rowContext hcontext node
    selected.body (((((liftRow) control.1, control.2.map Sum.inr), waiting), (word, s)), a) =
      (row.body (((control, l), s), a)).map (Sum.map (Prod.map (liftRow) (liftRow)) Sum.inr)
        (word, ·) := by
  cases node with
  | none =>
    exact rowBody_map tally row walk N classify θ b precision rowContext place hcontext hplace
      tourScope a hpar hleaf hwaiting control s word
  | some node =>
    intro reader selected
    refine (withUnitScore_body_of_otherKind (sys) reader node rowContext hcontext a
      ((liftRow control.1).1) ((liftRow control.1).2) (control.2.map Sum.inr) waiting (word, s)
      ?_).trans (rowBody_map tally row walk N classify θ b precision rowContext place
        hcontext hplace tourScope a hpar hleaf hwaiting control s word)
    intro k hk
    rw [rowFrame_request tally row walk N classify θ b precision rowContext place hcontext hplace
      tourScope] at hk
    change (row.kind control.1.1).map (fun i => Sum.inr (Sum.inr i)) = some k at hk
    cases h : row.kind control.1.1 with
    | none => rw [h] at hk; cases hk
    | some i =>
      rw [h, Option.map_some] at hk
      obtain rfl := Option.some.inj hk
      rfl

/-- A certified row call executes on the scored evaluator with the same reply and
row state. The tally word stays live throughout. Each translated waiting frame
pays a fixed factor of its former cost. -/
theorem system_row_calls (a : α)
    (hpar : ∀ q waiting, row.par ((q, waiting.map fun f => (f.1, none)), a) =
      row.par ((q, waiting), a))
    (hleaf : ∀ q waiting live, row.leaf (((q, waiting.map fun f => (f.1, none)), live), a) =
      row.leaf (((q, waiting), live), a))
    (q : RowOutputStack.Request e capacity) {l : List row.Frame} (waiting : List (sys).Frame)
    (hwaiting : (rows) waiting = l.map fun f => (f.1, none))
    (word : ℕ) {s : S} {out : OrdinalStack.Reply capacity × S} {W W' n : ℕ}
    (hsize : rowFactor * (W + 1) + 2 * (encNat word).length + 1 ≤ W')
    {Ok : OrdinalStack.Reply capacity → Prop}
    (hrun : Calls row.body row.encFrame encS a W l (((q, none), none), s) n out Ok)
    (unitScore : Option e.ScheduledNode := none)
    (AnswerOk : (ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
      OrdinalStack.Reply capacity → Prop := fun _ => True)
    (hanswer : ∀ answer, Ok answer → AnswerOk (.inr answer) := by intros; trivial) :
    let reader := isDigitKind tally row walk N classify θ b precision rowContext place
      hcontext hplace tourScope
    let evaluator := withOptionalUnitScore (sys) reader rowContext hcontext unitScore
    Calls evaluator.body evaluator.encFrame (encPair encNat encS) a W' waiting
      (((.inr (.inr q), none), none), (word, s)) (rowFactor * n)
      (out.map Sum.inr (word, ·)) AnswerOk := by
  intro reader evaluator
  have hstate (s : S) (hs : (encS s).length ≤ W) :
      ((encPair encNat encS) (word, s)).length ≤ W' := by
    have hfactor : 0 < rowFactor := by omega
    have hscaled := Nat.le_mul_of_pos_left (W + 1) hfactor
    rw [length_encPair]
    change 2 * (encNat word).length + 1 + (encS s).length ≤ W'
    omega
  refine hrun.map (liftRow) Sum.inr (word, ·)
    (fun l waiting => (rows) waiting = l.map fun f => (f.1, none))
    (fun {_ _} h f => by rw [rowFrame_cons, h, List.map_cons])
    (fun {_ _} related control live =>
      unitScore_rowBody_map tally row walk N classify θ b precision rowContext place
        hcontext hplace tourScope unitScore a hpar hleaf related control live word)
    (rowFrame_cost tally row walk N classify θ b precision rowContext place
      hcontext hplace tourScope) (by omega) hstate hanswer hwaiting

/-- The suspended digit entry and the routed child cost precisely the inverse-score
procedure's local charge plus the outer request, kind and framing bits. -/
theorem system_digit_charge (waiting : List (sys).Frame) (a : α)
    (req : StackRequest e K capacity) :
    let evaluator := sys
    let tag := digitKind tally row walk N classify θ b precision rowContext place hcontext hplace
      tourScope
    let _ := evaluator.finite
    let params := evaluator.par ((.inl digitCall, waiting), a)
    let input := (fun (_, _, input) => input) params
    let localProc := RowOutputStack.inverseScoreProc e m walk capacity N K classify θ b precision
    ∀ {z : (evaluator.proc tag).Z}, (evaluator.proc tag).Saves params z req →
      ∃ source frame, req = .inr source ∧ localProc.Saves input frame source ∧
        (evaluator.encFrame (.inl digitCall, some ⟨tag, z⟩)).length + 1 +
            2 * (encRequest e K capacity req).length =
          2 * (encRequest e K capacity (.inl digitCall)).length +
            2 * (encFinite evaluator.κ tag).length +
            ((localProc.enc frame).length +
              2 * (RowOutputStack.encInverseScoreRequest e capacity source).length + 1) + 5 := by
  intro evaluator tag inst params input localProc z h
  change ∃ r, localProc.Saves input z r ∧ req = .inr r at h
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨r, z, rfl, hr, ?_⟩
  rw [evaluator.length_encFrame_some]
  change 2 * (encRequest e K capacity (.inl digitCall)).length +
    2 * (encFinite evaluator.κ tag).length + (localProc.enc z).length + 3 + 1 +
      2 * (encRequest e K capacity (.inr r)).length = _
  simp only [encRequest, encSum_inr, List.length_cons]
  omega

/-- The selected-node reader keeps the old digit frame. Twice the encoded added
node and its framing pays for the larger child request. -/
theorem system_unitScore_digit_charge (reader : (sys).κ → Bool) (node : e.ScheduledNode)
    (waiting : List (sys).Frame) (a : α) (req : StackRequest e K capacity) :
    let base := sys
    let evaluator := withUnitScore base reader node rowContext hcontext
    let tag := digitKind tally row walk N classify θ b precision rowContext place hcontext hplace
      tourScope
    let _ := base.finite
    let params := base.par ((.inl digitCall, waiting), a)
    let input := (fun (_, _, input) => input) params
    let localProc := RowOutputStack.inverseScoreProc e m walk capacity N K classify θ b precision
    ∀ {z : (base.proc tag).Z}, (evaluator.proc tag).Saves params z req →
      ∃ source frame, req = unitScoreAsk base reader node rowContext tag (params, .inr source) ∧
        localProc.Saves input frame source ∧
        (evaluator.encFrame (.inl digitCall, some ⟨tag, z⟩)).length + 1 +
            2 * (encRequest e K capacity req).length ≤
          2 * (encRequest e K capacity (.inl digitCall)).length +
            2 * (encFinite base.κ tag).length +
            ((localProc.enc frame).length +
              2 * (RowOutputStack.encInverseScoreRequest e capacity source).length + 1) +
            5 + 4 * ((encFinite e.ScheduledNode node).length + 1) := by
  intro base evaluator tag inst params input localProc z hwrapped
  obtain ⟨old, hsave, routed, hlength⟩ :=
    withUnitScore_saves base reader node rowContext hcontext hwrapped
  obtain ⟨source, frame, eq, hlocal, hcharge⟩ :=
    system_digit_charge tally row walk N classify θ b precision rowContext place hcontext hplace
      tourScope waiting a old hsave
  rw [eq] at routed hlength hcharge
  refine ⟨source, frame, routed, hlocal, ?_⟩
  change (base.encFrame (.inl digitCall, some ⟨tag, z⟩)).length + 1 +
      2 * (encRequest e K capacity (.inr source)).length =
    2 * (encRequest e K capacity (.inl digitCall)).length +
      2 * (encFinite base.κ tag).length +
      ((localProc.enc frame).length +
        2 * (RowOutputStack.encInverseScoreRequest e capacity source).length + 1) + 5 at hcharge
  change (base.encFrame (.inl digitCall, some ⟨tag, z⟩)).length + 1 +
    2 * (encRequest e K capacity req).length ≤ _
  omega

/-- The guarded unit-score reader saves either its guard or a frame of the
selected score procedure. The surrounding dispatch tags contribute a fixed charge. -/
theorem system_unitScore_digit_saves (node : e.ScheduledNode)
    (waiting : List (sys).Frame) (a : α) (req : StackRequest e K capacity) :
    let base := sys
    let reader := isDigitKind tally row walk N classify θ b precision rowContext place
      hcontext hplace tourScope
    let evaluator := withUnitScore base reader node rowContext hcontext
    let tag := digitKind tally row walk N classify θ b precision rowContext place hcontext hplace
      tourScope
    let _ := base.finite
    let params := base.par ((.inl digitCall, waiting), a)
    let input := (fun (_, _, input) => input) params
    let score := RowOutputStack.scoreProc e m walk capacity N K classify θ b precision (some node)
    let overhead := 2 * (encRequest e K capacity (.inl digitCall)).length +
      2 * (encFinite base.κ tag).length + 4
    (∃ r j, (rowContext ((fun (_, rp, _) => rp) params)).row = some r ∧
      r.task.kind = .score j) →
    ∀ {z : (base.proc tag).Z}, (evaluator.proc tag).Saves params z req →
      ∃ args, input = some args ∧
        let cost := (evaluator.encFrame (.inl digitCall, some ⟨tag, z⟩)).length + 1
        (req = .inr (.inl ()) ∧ cost ≤ overhead) ∨
          ∃ source frame, req = .inr (.inr source) ∧ score.Saves args frame source ∧
            cost ≤ overhead + (score.enc frame).length + 1 := by
  intro base reader evaluator tag inst params input score overhead owner z hwrapped
  obtain ⟨r, j, hrow, hscore⟩ := owner
  obtain ⟨old, hsave, routed, _⟩ :=
    withUnitScore_saves base reader node rowContext hcontext hwrapped
  obtain ⟨source, frame, eq, hlocal, hcharge⟩ :=
    system_digit_charge tally row walk N classify θ b precision rowContext place hcontext hplace
      tourScope waiting a old hsave
  rw [eq] at routed hcharge
  let inv := RowOutputStack.inverseScoreProc e m walk capacity N K classify θ b precision
  change inv.Saves input frame source at hlocal
  change (base.encFrame (.inl digitCall, some ⟨tag, z⟩)).length + 1 +
      2 * (encRequest e K capacity (.inr source)).length =
    2 * (encRequest e K capacity (.inl digitCall)).length +
      2 * (encFinite base.κ tag).length +
      ((inv.enc frame).length +
        2 * (RowOutputStack.encInverseScoreRequest e capacity source).length + 1) + 5 at hcharge
  have hframe : (base.encFrame (.inl digitCall, some ⟨tag, z⟩)).length + 1 =
      overhead + (inv.enc frame).length := by
    dsimp only [overhead]
    simp only [encRequest, encSum_inr, List.length_cons] at hcharge ⊢
    omega
  obtain ⟨⟨⟨q, k⟩, t⟩, hinput, splitSave⟩ :=
    RowOutputStack.inverseScoreProc_saves e m walk capacity N K classify θ b precision none hlocal
  refine ⟨_, hinput, ?_⟩
  change (rowContext params.2.1).row = some r at hrow
  have hreader : reader tag = true := rfl
  have route (request : Unit ⊕ SourceTour.RoutedScoreRequest capacity) :
      unitScoreAsk base reader node rowContext tag
        (params, .inr (request.map id (RowOutputStack.scoreRequest t ·))) =
        .inr (request.map id (RowOutputStack.scoreRequest t · (some node))) := by
    have hp : params = (params.1, params.2.1, params.2.2) := rfl
    conv_lhs => rw [hp]
    exact unitScoreAsk_on_inverseScoreRequest base reader node rowContext
      hreader hrow hscore t request
  rcases splitSave with ⟨rfl, hzero⟩ | ⟨raw, localFrame, hsource, hsaveRaw, hlen⟩
  · refine .inl ⟨routed.trans (route (.inl ())), ?_⟩
    change (base.encFrame (.inl digitCall, some ⟨tag, z⟩)).length + 1 ≤ overhead
    exact (hframe.trans (by rw [hzero, Nat.add_zero])).le
  · obtain ⟨request, targetFrame, rfl, hsave, hsize⟩ :=
      RowOutputStack.scoreProc_saves_of_route e m walk capacity N K classify θ b precision
        none (some node) hsaveRaw
    refine .inr ⟨RowOutputStack.scoreRequest t request (some node), targetFrame, ?_, hsave, ?_⟩
    · rw [hsource] at routed
      exact routed.trans (route (.inr request))
    · change (base.encFrame (.inl digitCall, some ⟨tag, z⟩)).length + 1 ≤
        overhead + (score.enc targetFrame).length + 1
      have hlen' : (inv.enc frame).length + 2 *
          (RowOutputStack.encInverseScoreRequest e capacity source).length + 1 =
          (score.enc targetFrame).length + 2 *
            (RowOutputStack.encRequest e capacity (RowOutputStack.scoreRequest t request)).length +
            4 := by rw [hsize]; exact hlen
      rw [hsource] at hlen'
      simp only [RowOutputStack.encInverseScoreRequest, encSum_inr, List.length_cons] at hlen'
      omega

/-- Execute the unit-score callback with certified recursive reads of the selected
score procedure. The live guard runs as a leaf, and every row read restores the state. -/
theorem system_unitScore_digit_calls (node : e.ScheduledNode)
    (waiting : List (sys).Frame) (a : α) (s : ℕ × S) (W fuel : ℕ)
    (need : RowOutputStack.Request e capacity → ℕ)
    (read : ((KeptVisitInput × SourceTour.Node K) × ℕ) → Dig)
    (rowOracle : RowOutputStack.Request e capacity → ℕ × S →
      OrdinalStack.Reply capacity × (ℕ × S))
    (AnswerOk : (ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
      OrdinalStack.Reply capacity → Prop)
    (hstate : (encPair encNat encS s).length ≤ W)
    (hentry : ((sys).encFrame (.inl digitCall, none)).length ≤ W)
    (hentryGuard : ((sys).encFrame (.inr (.inl ()), none)).length ≤ W) :
    let base := sys
    let reader := isDigitKind tally row walk N classify θ b precision rowContext place
      hcontext hplace tourScope
    let evaluator := withUnitScore base reader node rowContext hcontext
    let tag := digitKind tally row walk N classify θ b precision rowContext place hcontext hplace
      tourScope
    let _ := base.finite
    let params := base.par ((.inl digitCall, waiting), a)
    let input := (fun (_, _, input) => input) params
    let score := RowOutputStack.scoreProc e m walk capacity N K classify θ b precision (some node)
    let overhead := 2 * (encRequest e K capacity (.inl digitCall)).length +
      2 * (encFinite base.κ tag).length + 4
    let out := if s.1 = 0 then input.elim (.inl false) (fun v => .inr (read v)) else .inl false
    (∃ r j, (rowContext ((fun (_, rp, _) => rp) params)).row = some r ∧
      r.task.kind = .score j) →
    overhead + fuel ≤ W →
    AnswerOk (.inl (.inr (.inl (decide (s.1 = 0))))) →
    AnswerOk (.inl (.inr out)) →
    (∀ args, input = some args → s.1 = 0 →
      score.raw.RunsTo args rowOracle (score.start args, none) s (read args, s)) →
    (∀ args frame r, input = some args → score.Saves args frame r →
      (score.enc frame).length + 1 + need r ≤ fuel) →
    (∀ z args frame r, input = some args → score.Saves args frame r →
      (rowOracle r s).2 = s ∧
        Calls evaluator.body evaluator.encFrame (encPair encNat encS) a W
          ((.inl digitCall, some ⟨tag, z⟩) :: waiting) (((.inr (.inr r), none), none), s)
          (need r) ((rowOracle r s).map Sum.inr id) AnswerOk) →
    Calls evaluator.body evaluator.encFrame (encPair encNat encS) a W waiting
      (((.inl digitCall, none), none), s) (overhead + fuel) (.inl (.inr out), s) AnswerOk := by
  intro base reader evaluator tag inst params input score overhead out
    owner hW guardOk outOk hscore hroom hrow
  let model (q : Unit ⊕ RowOutputStack.Request e capacity) (s : ℕ × S) :=
    q.elim (fun _ => (.inl (decide (s.1 = 0)), s)) (fun r => (rowOracle r s).map Sum.inr id)
  let oracle (q : StackRequest e K capacity) (s : ℕ × S) :
      ((ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
        OrdinalStack.Reply capacity) × (ℕ × S) :=
    q.elim (fun _ => (.inl (.inl none), s))
      (fun r => (model r s).map (Sum.elim (fun bit => .inl (.inr (.inl bit))) Sum.inr) id)
  have run := system_unitScore_digit_runsTo tally row walk N classify θ b precision rowContext
    place hcontext hplace tourScope node waiting a s read model oracle (fun _ _ => rfl)
    owner (fun _ => rfl) (by
      intro args hi hz
      have agree (r) (live) :
          (model (.inr r) live).map (Sum.elim (fun _ => .inl false) id) id = rowOracle r live := by
        dsimp only [model, Sum.elim_inr]
        cases rowOracle r live
        rfl
      simpa only [agree] using hscore args hi hz)
  have frameCase {z : (base.proc tag).Z} {req} (hs : (evaluator.proc tag).Saves params z req) :=
    system_unitScore_digit_saves tally row walk N classify θ b precision rowContext place
      hcontext hplace tourScope node waiting a req owner hs
  have entryKind : evaluator.kind (.inl digitCall) = some tag := by
    exact system_digit_kind tally row walk N classify θ b precision rowContext place hcontext
      hplace tourScope
  apply evaluator.calls_raw (Inv := (· = s)) (oracle := oracle) entryKind
    rfl run hentry ?_ (fun _ h => h ▸ hstate) ?_ rfl outOk
  · intro z req hs
    obtain ⟨args, hi, hguard | ⟨r, frame, _, hsave, hlen⟩⟩ := frameCase hs
    · exact (Nat.le_of_succ_le hguard.2).trans ((Nat.le_add_right ..).trans hW)
    · have hfit := hroom args frame r hi hsave
      have : (evaluator.encFrame (.inl digitCall, some ⟨tag, z⟩)).length + 1 ≤
          overhead + (score.enc frame).length + 1 := hlen
      omega
  · intro z req live hs hlive
    subst live
    obtain ⟨args, hi, ⟨rfl, hguard⟩ | ⟨r, frame, rfl, hsave, hlen⟩⟩ := frameCase hs
    · refine ⟨rfl, 0, ?_, ?_⟩
      · exact hguard.trans (Nat.le_add_right ..)
      · obtain ⟨hk, hleaf⟩ := system_liveGuard tally row walk N classify θ b precision
          rowContext place hcontext hplace tourScope
          ((.inl digitCall, some ⟨tag, z⟩) :: waiting) a s.1 s.2
        change Calls evaluator.body evaluator.encFrame (encPair encNat encS) a W
          ((.inl digitCall, some ⟨tag, z⟩) :: waiting) (((.inr (.inl ()), none), none), s) 0
          (.inl (.inr (.inl (decide (s.1 = 0)))), s) AnswerOk
        have hk' : evaluator.kind (.inr (.inl ())) = none := hk
        have hleaf' : evaluator.leaf
            ((((.inr (.inl ()), ((.inl digitCall, some ⟨tag, z⟩) :: waiting)), s)), a) =
            (.inl (.inr (.inl (decide (s.1 = 0)))), s) := by exact hleaf
        rw [← hleaf']
        exact evaluator.calls_leaf (n := 0) hk' hentryGuard hstate AnswerOk
          (by rw [hleaf']; exact guardOk)
    · obtain ⟨restore, call⟩ := hrow z args frame r hi hsave
      have eq : oracle (.inr (.inr r)) s = (rowOracle r s).map Sum.inr id := by
        dsimp only [oracle, model, Sum.elim_inr]
        cases rowOracle r s
        rfl
      rw [eq]
      refine ⟨restore, need r, ?_, call⟩
      have hfit := hroom args frame r hi hsave
      have : (evaluator.encFrame (.inl digitCall, some ⟨tag, z⟩)).length + 1 ≤
          overhead + (score.enc frame).length + 1 := hlen
      omega

/-- Execute an admitted detector digit by forwarding the selected score's
retention, exposure and arithmetic calls from the ordinary row evaluator. -/
theorem system_unitScore_digit_calls_of_rows {ι : Type} (hθ : 0 ≤ θ)
    (node : e.ScheduledNode) (waiting : List (sys).Frame) (a : α) (live : S)
    (q : KeptVisitInput) (origin : SourceTour.Node K) (j W Wrow fuel : ℕ)
    (need : RowOutputStack.Request e capacity → ℕ)
    (keep : ℕ → ℕ → Bool) (x : RetentionInputDigits ι) (pos : ℕ → Option ι)
    (AnswerOk : (ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
      OrdinalStack.Reply capacity → Prop)
    (hpar : ∀ q waiting, row.par ((q, waiting.map fun f => (f.1, none)), a) =
      row.par ((q, waiting), a))
    (hleaf : ∀ q waiting live, row.leaf (((q, waiting.map fun f => (f.1, none)), live), a) =
      row.leaf (((q, waiting), live), a))
    (hstate : (encPair encNat encS (0, live)).length ≤ W)
    (hentry : ((sys).encFrame (.inl digitCall, none)).length ≤ W)
    (hentryGuard : ((sys).encFrame (.inr (.inl ()), none)).length ≤ W)
    (hsize : rowFactor * (Wrow + 1) + 2 * (encNat 0).length + 1 ≤ W) :
    let reader := isDigitKind tally row walk N classify θ b precision rowContext place
      hcontext hplace tourScope
    let evaluator := withUnitScore (sys) reader node rowContext hcontext
    let tag := digitKind tally row walk N classify θ b precision rowContext place hcontext hplace
      tourScope
    let _ := (sys).finite
    let params := (sys).par ((.inl digitCall, waiting), a)
    let input := (fun (_, _, input) => input) params
    let overhead := 2 * (encRequest e K capacity (.inl digitCall)).length +
      2 * (encFinite (sys).κ tag).length + 4
    let score := RowOutputStack.scoreProc e m walk capacity N K classify θ b precision (some node)
    let scoreInput := ((q, origin), j)
    let digit := RowOutputStack.scoreRowDigit e m walk capacity N K classify θ b precision
      q origin j keep x pos (some node)
    let reply := RowOutputStack.scoreRowReply e m walk capacity N q keep x pos
    let native (r : RowOutputStack.Request e capacity) :=
      Calls row.body row.encFrame encS a Wrow ((rows) waiting) (((r, none), none), live)
        (need r) (reply r live) (fun v => AnswerOk (.inr v))
    (∃ r i, (rowContext ((fun (_, rp, _) => rp) params)).row = some r ∧
      r.task.kind = .score i) →
    input = some scoreInput →
    overhead + fuel ≤ W →
    AnswerOk (.inl (.inr (.inl true))) →
    AnswerOk (.inl (.inr (.inr digit))) →
    (∀ frame r, score.Saves scoreInput frame r →
      (score.enc frame).length + 1 + rowFactor * need r ≤ fuel) →
    RowOutputStack.ScoreRowCalls m walk capacity N K q origin j precision native (some node) →
    Calls evaluator.body evaluator.encFrame (encPair encNat encS) a W waiting
      (((.inl digitCall, none), none), (0, live)) (overhead + fuel)
      (.inl (.inr (.inr digit)), (0, live)) AnswerOk := by
  intro reader evaluator tag inst params input overhead score scoreInput digit reply native
    owner hinput hW guardOk outOk hroom children
  obtain ⟨run, calls⟩ := RowOutputStack.scoreProc_row_calls row a ((rows) waiting) Wrow
    m walk N K classify hθ b precision q origin j live keep x pos need (some node) children
  let readRow r (state : ℕ × S) := (reply r state.2).map id (state.1, ·)
  have read := system_unitScore_digit_calls tally row walk N classify θ b precision rowContext
    place hcontext hplace tourScope node waiting a (0, live) W fuel (fun r => rowFactor * need r)
    (fun _ => digit) readRow AnswerOk hstate hentry hentryGuard owner hW guardOk
  have outEq : (if (0 : ℕ) = 0 then input.elim (.inl false) (fun _ => .inr digit)
      else .inl false) = (.inr digit : Bool ⊕ Dig) := by
    rw [hinput]
    rfl
  refine (outEq ▸ read (outEq.symm ▸ outOk) ?_ ?_ ?_)
  · intro args hi _
    obtain rfl : args = scoreInput := Option.some.inj (hi.symm.trans hinput)
    exact run 0 digit rfl
  · intro args frame r hi hsave
    obtain rfl : args = scoreInput := Option.some.inj (hi.symm.trans hinput)
    exact hroom frame r hsave
  · intro z args frame r hi hsave
    obtain rfl : args = scoreInput := Option.some.inj (hi.symm.trans hinput)
    obtain ⟨restores, child⟩ := calls frame r hsave
    refine ⟨?_, ?_⟩
    · change (0, (reply r live).2) = (0, live)
      rw [restores]
    · have hwaiting :
          (rows) ((.inl digitCall, some ⟨tag, z⟩) :: waiting) =
            ((rows) waiting).map (fun f => (f.1, none)) :=
        (rowWaiting_erase tally row walk N classify θ b precision rowContext place
          hcontext hplace tourScope waiting).symm
      have forwarded := system_row_calls tally row walk N classify θ b precision rowContext place
        hcontext hplace tourScope a hpar hleaf r ((.inl digitCall, some ⟨tag, z⟩) :: waiting)
        hwaiting 0 hsize child (some node) AnswerOk (fun _ h => h)
      let tagReply : OrdinalStack.Reply capacity →
          (ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
            OrdinalStack.Reply capacity := Sum.inr
      have eq : ((readRow r (0, live)).map tagReply id) =
          (reply r live).map tagReply (0, ·) := by
        dsimp only [readRow]
        cases reply r live
        rfl
      erw [eq]
      exact forwarded

/-- Execute the digit entry on the assembled evaluator. The guard runs as a native
leaf. Each row callback uses its supplied call budget, and the saved digit frame is
paid for by the local procedure charge and the fixed outer tags. -/
theorem system_digit_calls (waiting : List (sys).Frame) (a : α) (s : ℕ × S)
    (out : Bool ⊕ Dig) (fuel W : ℕ) (need : RowOutputStack.Request e capacity → ℕ)
    (model : Unit ⊕ RowOutputStack.Request e capacity → ℕ × S →
      (Bool ⊕ OrdinalStack.Reply capacity) × (ℕ × S))
    (hguard : model (.inl ()) s = (.inl (decide (s.1 = 0)), s))
    (hstate : (encPair encNat encS s).length ≤ W)
    (hentry : ((sys).encFrame (.inl digitCall, none)).length ≤ W)
    (hentryGuard : ((sys).encFrame (.inr (.inl ()), none)).length ≤ W) :
    let evaluator := sys
    let tag := digitKind tally row walk N classify θ b precision rowContext place hcontext hplace
      tourScope
    let params := evaluator.par ((.inl digitCall, waiting), a)
    let input := (fun (_, _, input) => input) params
    let body := evaluator.proc tag
    let localProc := RowOutputStack.inverseScoreProc e m walk capacity N K classify θ b precision
    let credit := 2 * (encRequest e K capacity (.inl digitCall)).length +
      2 * Nat.card evaluator.κ + 5
    let oracle := fun (q : StackRequest e K capacity) live => match q with
      | .inl _ => (.inl (.inl none), live)
      | .inr r => (model r live).map (Sum.elim (fun bit => .inl (.inr (.inl bit))) Sum.inr) id
    credit + fuel ≤ W →
    localProc.raw.RunsTo input model (localProc.start input, none) s (out, s) →
    (∀ frame source, localProc.Saves input frame source →
      (localProc.enc frame).length + 2 * (RowOutputStack.encInverseScoreRequest e capacity
        source).length + 1 + source.elim (fun _ => 0) need ≤ fuel) →
    (∀ z r, body.Saves params z (.inr (.inr r)) →
      (model (.inr r) s).2 = s ∧
        Calls evaluator.body evaluator.encFrame (encPair encNat encS) a W
          ((.inl digitCall, some ⟨tag, z⟩) :: waiting) (((.inr (.inr r), none), none), s)
          (need r) (oracle (.inr (.inr r)) s)) →
    Calls evaluator.body evaluator.encFrame (encPair encNat encS) a W waiting
      (((.inl digitCall, none), none), s) (credit + fuel) (.inl (.inr out), s) := by
  intro evaluator tag params input body localProc credit oracle hW hrun hlocal hrow
  let _ := evaluator.finite
  have htag : (encFinite evaluator.κ tag).length ≤ Nat.card evaluator.κ :=
    (length_encFinite_lt tag).le
  have hpay (z : body.Z) (req : StackRequest e K capacity) (hs : body.Saves params z req) :
      ∃ source, req = .inr source ∧
        (evaluator.encFrame (.inl digitCall, some ⟨tag, z⟩)).length + 1 +
          source.elim (fun _ => 0) need ≤ credit + fuel := by
    obtain ⟨source, frame, rfl, hs', hlen⟩ := system_digit_charge tally row walk N classify θ
      b precision rowContext place hcontext hplace tourScope waiting a req hs
    refine ⟨source, rfl, ?_⟩
    have hc := hlocal frame source hs'
    change (evaluator.encFrame (.inl digitCall, some ⟨tag, z⟩)).length + 1 +
        2 * (encRequest e K capacity (.inr source)).length =
      2 * (encRequest e K capacity (.inl digitCall)).length +
        2 * (encFinite evaluator.κ tag).length +
        ((localProc.enc frame).length +
          2 * (RowOutputStack.encInverseScoreRequest e capacity source).length + 1) + 5 at hlen
    change (evaluator.encFrame (.inl digitCall, some ⟨tag, z⟩)).length + 1 +
        source.elim (fun _ => 0) need ≤
      2 * (encRequest e K capacity (.inl digitCall)).length +
        2 * Nat.card evaluator.κ + 5 + fuel
    omega
  have hnative := system_digit_runsTo tally row walk N classify θ b precision rowContext place
    hcontext hplace tourScope waiting a s (out, s) model oracle (fun _ _ => rfl) hrun
  apply evaluator.calls_raw (Inv := (· = s)) (oracle := oracle) (AnswerOk := fun _ => True)
    (system_digit_kind tally row walk N classify θ b precision rowContext place hcontext hplace
      tourScope)
    rfl hnative hentry ?_ (fun _ h => h ▸ hstate) ?_ rfl trivial
  · intro z req hs
    obtain ⟨_, _, hcost⟩ := hpay z req hs
    change (evaluator.encFrame (.inl digitCall, some ⟨tag, z⟩)).length ≤ W
    omega
  · intro z req live hs hlive
    subst live
    obtain ⟨source, rfl, hcost⟩ := hpay z req hs
    rcases source with u | r
    · cases u
      rw [show oracle (.inr (.inl ())) s =
        (.inl (.inr (.inl (decide (s.1 = 0)))), s) from by
          change (model (.inl ()) s).map _ id = _
          rw [hguard]
          rfl]
      refine ⟨rfl, 0, hcost, ?_⟩
      obtain ⟨hk, hleaf⟩ := system_liveGuard tally row walk N classify θ b precision
        rowContext place hcontext hplace tourScope ((.inl digitCall, some ⟨tag, z⟩) :: waiting) a
          s.1 s.2
      rw [← hleaf]
      exact evaluator.calls_leaf hk hentryGuard hstate
    · obtain ⟨hrestore, hc⟩ := hrow z r hs
      exact ⟨hrestore, need r, hcost, hc⟩

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack.ScoreStack

end
