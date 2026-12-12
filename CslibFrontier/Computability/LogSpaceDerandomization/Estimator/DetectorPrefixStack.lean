/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SourceMotionStack
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CallBudget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FoldRight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard

/-!
# Detector prefixes on the scored evaluator

A detector prefix inherits the ordinary row from the enclosing request history.
A prefix entry carries a detector selector and its initial place. The prefix procedures
replay their relative arithmetic requests, test the walk at the live cursor, and call
the scoped rank evaluator after the digit guard.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal
namespace SourceTour.GuardedMotion.Stack.ActiveTrail.DetectorPrefix

open Cslib.LogSpaceEstimation Cslib.RowCompression Cslib.StreamArithmetic Cslib.SignedDigitStream
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open ContributionStack ScoreStack.BucketRank

noncomputable section

variable {m A walk scale rounds : ℕ}

/-- Select the endpoint detector and the initial digit of its prefix sum. -/
structure Entry where
  /-- The detector inherited from the active row. -/
  site : DetectorSite
  /-- The initial binary digit place. -/
  place : ℕ

/-- Frame the detector selector before the binary place. -/
enc_structure encEntry : Entry where
  site : encDetectorSite, place : encNat

/-- A base call, a detector entry, or a relative prefix operation. -/
abbrev Request (Q : Type) := Q ⊕ (Entry ⊕ VectorPrefixRequest)

/-- Tag the base request separately from the detector entry and relative prefix request. -/
abbrev encRequest {Q : Type} (eq : Q ↪ List Bool) :=
  encSum eq (encSum encEntry encVectorPrefixRequest)

private abbrev Replay := Option (Entry × List VectorPrefixRequest)
private abbrev encReplay := encOption (encPair encEntry (encList encVectorPrefixRequest))

private def collect {Q : Type} (r : Request Q) (old : Replay) : Replay :=
  match r with
  | .inl _ => none
  | .inr (.inl entry) => some (entry, [])
  | .inr (.inr req) => old.map fun (entry, waiting) => (entry, req :: waiting)

private theorem collect_space {Q : Type} (eq : Q ↪ List Bool) :
    ComputableInSpace (fun x : Replay × Request Q => collect x.2 x.1)
      (encPair encReplay (encRequest eq)) encReplay
      fun x => (encPair encReplay (encRequest eq) x).length := by
  let er := encList encVectorPrefixRequest
  let pair := encPair encEntry er
  let e := encPair encReplay encVectorPrefixRequest
  let withEntry := snd encVectorPrefixRequest pair
  let add := budget_prod withEntry.fst'
    (budget_cons (fst encVectorPrefixRequest pair) withEntry.snd')
  let updated := budget_comp_linear (optionElimSnd (budget_const none) (budget_optionSome add))
    (budget_prod (snd encReplay encVectorPrefixRequest) (fst encReplay encVectorPrefixRequest))
  let begin := budget_optionSome
    (budget_prod (snd encReplay encEntry) (budget_const (encB := er) []))
  refine (sumElimSnd (budget_const none) (sumElimSnd begin updated)).of_enc_eq ?_
  rintro ⟨old, r | (seed | r)⟩
  · rfl
  · rfl
  · cases old <;> rfl

private theorem collect_growth {Q : Type} (eq : Q ↪ List Bool) (r : Request Q) (p : Replay) :
    (encReplay (collect r p)).length ≤
      (encReplay p).length + 4 * ((encRequest eq r).length + 1) := by
  rcases r with r | (seed | r)
  · exact Nat.zero_le _
  · simp only [collect, encReplay, encRequest, encOption_some, length_encPair, encList_nil,
      List.length_nil, encSum_inl, encSum_inr, List.length_cons]
    omega
  · rcases p with _ | ⟨entry, waiting⟩
    · exact Nat.zero_le _
    · simp only [collect, Option.map_some, encReplay, encRequest, encOption_some,
        length_encPair, encList_cons, List.length_append, length_frame,
        encSum_inr, List.length_cons]
      omega

private def vectorTrace {Q Z : Type} (x : Request Q × List (Request Q × Z)) : Replay :=
  collect x.1 (x.2.foldr (fun frame acc => collect frame.1 acc) none)

private theorem vectorTrace_erase {Q Z : Type} (q : Request Q)
    (waiting : List (Request Q × Option Z)) :
    vectorTrace (q, waiting.map fun f => (f.1, (none : Option Z))) = vectorTrace (q, waiting) := by
  simp only [vectorTrace, List.foldr_map]

private theorem vectorTrace_space {Q Z : Type} (eq : Q ↪ List Bool) (ez : Z ↪ List Bool) :
    let er := ProcSystem.encRequestStack (encRequest eq) ez
    ComputableInSpace (vectorTrace (Q := Q) (Z := Z)) er encReplay fun x => (er x).length := by
  intro er
  let req := encRequest eq
  let frame := encPair req ez
  have step := budget_comp_linear (collect_space eq)
    (budget_prod (fst encReplay frame) (snd encReplay frame).fst')
  have grow (f : Request Q × Z) (p : Replay) :
      (encReplay (collect f.1 p)).length ≤ (encReplay p).length + 4 * ((frame f).length + 1) :=
    (collect_growth eq f.1 p).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (length_le_encPair_left req ez f) 1)) _)
  let folded := budget_foldr step grow (snd req (encList frame)) (budget_const none)
  exact (budget_comp_linear (collect_space eq)
    (budget_prod folded (fst req (encList frame)))).of_enc_eq fun _ => rfl

private def idleContext : VectorPrefixContext :=
  ⟨0, 0, 0, false, ⟨.noop, none⟩, none⟩

private def seedContext (owner : Context m) (entry : Entry) : VectorPrefixContext :=
  let clock := owner.row.elim 0 fun row =>
    if entry.site.terminal then row.query.budget - 1 else row.query.budget
  ⟨clock, owner.row.elim 0 (fun _ => groups clock), entry.place, false,
    VectorPrefixProcKind.initialRequest, none⟩

private theorem seedContext_space (m : ℕ) :
    let e := encPair (encContext (m := m)) encEntry
    ComputableInSpace (fun (owner, entry) => seedContext owner entry) e encVectorPrefixContext
      fun x => (e x).length := by
  intro e
  let parent := fst (encContext (m := m)) encEntry
  let entry := snd (encContext (m := m)) encEntry
  let rows := encContext_row_budget parent
  let unary := budget_comp_linear
    (optionElim (encE := encUnary) 0 (encKeptVisitInput_budget_budget
      (encRow_query_budget (budget_id (enc := encRow (m := m)) (.refl _))))) rows
  let clock := budget_unaryToNat unary
  let terminal := encDetectorSite_terminal_budget (encEntry_site_budget entry)
  let target := budget_ite terminal (budget_natSub clock (budget_const 1)) clock
  have bound : (fun x : Context m × Entry =>
      let clock := x.1.row.elim 0 fun r => r.query.budget
      if x.2.site.terminal then clock - 1 else clock) ≼ fun x => (e x).length := by
    have length := unary.length_le
    simp only [encUnary_apply, List.length_replicate] at length
    refine (BigOLe.of_le fun x => ?_).trans length
    rcases x with ⟨owner, entry⟩
    split
    · exact Nat.sub_le ..
    · exact le_rfl
  have paid := budget_comp (of_inO ComputableInO.natToUnary) target bound
  let count := budget_ite (budget_optionIsSome rows) (budget_groupCount target) (budget_const 0)
  refine (encVectorPrefixContext_mk_budget paid count (encEntry_place_budget entry)
    (budget_const false) (budget_const VectorPrefixProcKind.initialRequest)
    (budget_const none)).of_enc_eq ?_
  rintro ⟨owner, entry⟩
  cases h : owner.row <;> cases ht : entry.site.terminal <;> simp [seedContext, ht, h]

private def vectorParameters (owner : Context m) (active : Replay) :
    DetectorSite × VectorPrefixContext :=
  active.elim (⟨false, 0⟩, idleContext) fun (entry, trace) =>
    (entry.site, trace.foldr (fun q p => p.step 1 q) (seedContext owner entry))

private theorem vectorParameters_space (m : ℕ) :
    let e := encPair (encContext (m := m)) encReplay
    ComputableInSpace (fun (owner, active) => vectorParameters owner active) e
      (encPair encDetectorSite encVectorPrefixContext) fun x => (e x).length := by
  intro e
  let ec := encContext (m := m)
  let ev := encList encVectorPrefixRequest
  let et := encPair encEntry ev
  let q := fst ec et
  let trace := snd ec et
  let seed := budget_comp_linear (seedContext_space m) (budget_prod q trace.fst')
  let step := VectorPrefixContext.budget_step 1
    (fst encVectorPrefixContext encVectorPrefixRequest)
    (snd encVectorPrefixContext encVectorPrefixRequest)
  let context := budget_foldr step (fun q p => VectorPrefixContext.length_step_le 1 p q)
    trace.snd' seed
  let decoded := budget_prod (encEntry_site_budget trace.fst') context
  refine (optionElimSnd (budget_const (⟨false, 0⟩, idleContext)) decoded).of_enc_eq ?_
  rintro ⟨owner, _ | ⟨entry, l⟩⟩ <;> rfl

private def isCheck : VectorPrefixCall → Bool
  | .check => true
  | _ => false

private def checkWalk (walk : ℕ) (parent : Context m) (site : DetectorSite)
    (waiting : VectorPrefixContext) (word cursor : ℕ) : Dig :=
  let check := (waiting.operandPlan walk).bind fun plan =>
    parent.row.map fun row =>
      (site.vector row.portCall).walkFits parent.modulus m plan.digit.walk.word cursor
  if isCheck waiting.call && decide (word = 0) then
    check.elim zeroDig (fun ok => if ok then toDig 1 else zeroDig)
  else zeroDig

private abbrev encCheck (m : ℕ) :=
  encPair (encContext (m := m)) (encPair encDetectorSite
    (encPair encVectorPrefixContext (encPair encNat encNat)))

private theorem checkWalk_space (m walk : ℕ) :
    ComputableInSpace (fun (parent, site, waiting, word, cursor) =>
      checkWalk walk parent site waiting word cursor) (encCheck m) encDig
      fun x => (encCheck m x).length := by
  let ec := encContext (m := m)
  let eu := encPair encNat encNat
  let ev := encPair encVectorPrefixContext eu
  let et := encPair encDetectorSite ev
  let input := encCheck m
  let parent := fst ec et
  let tail := snd ec et
  let waiting := tail.snd'.fst'
  let tag := encVectorPrefixRequest_call_budget (encVectorPrefixContext_request_budget waiting)
  let active := budget_finite (encC := encBool) isCheck tag
  let clear := budget_natEq tail.snd'.snd'.fst' (budget_const 0)
  let plan := VectorPrefixContext.budget_operandPlan walk waiting
  let rows := encContext_row_budget parent
  let yes := budget_boolAnd active (budget_boolAnd clear
    (budget_boolAnd (budget_optionIsSome plan) (budget_optionIsSome rows)))
  let fallback : Row m := ⟨⟨⟨0, 0, 0, 0, 0, [], []⟩, 0, .score 0, false⟩,
    fun _ => (fun _ => 0, fun _ => 0), ⟨0, 0, 0⟩⟩
  let chosen := budget_optionGetD fallback rows
  let vector := DetectorSite.budget_vector tail.fst' (Row.budget_portCall chosen)
  let decoded := budget_optionGetD ⟨0, false, ⟨⟨0, []⟩, 0⟩⟩ plan
  let digits := encVecGroupDigitPlan_digit_budget decoded
  let letters := encVecWalkPlan_word_budget (encVecWalkDigitPlan_walk_budget digits)
  let guard := VecCallData.budget_walkFits m vector (encContext_modulus_budget parent)
    letters tail.snd'.snd'.snd'
  let test := budget_ite guard (budget_const (encB := encDig) (toDig 1)) (budget_const zeroDig)
  refine (budget_ite yes test (budget_const zeroDig)).of_enc_eq ?_
  rintro ⟨parent, site, waiting, word, cursor⟩
  cases hcall : waiting.call <;> cases hp : waiting.operandPlan walk <;>
      cases hr : parent.row <;> by_cases hw : word = 0 <;>
    simp [checkWalk, isCheck, hcall, hp, hr, hw]

section Evaluator

variable {α RPar C : Type} {ea : α ↪ List Bool} {ep : RPar ↪ List Bool} (ec : C ↪ List Bool)
  (e : NumExpr RowOutputInput) {K capacity k : ℕ}

local notation "baseQ" => RoutedRequest (TerminalCall (ScoreStack.StackRequest e K capacity) K)
local notation "baseReq" =>
  encRoutedRequest (encTerminalCall (ScoreStack.encRequest e K capacity) K)
local notation "kindReply" =>
  (StackReply ((ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
      OrdinalStack.Reply capacity) K ⊕ Option (ℕ ⊕ TerminalState K))
local notation "answer" => encRoutedReply (encTerminalReply (ScoreStack.encReply K capacity) K) k
local notation "cmd" => encRequest baseReq
local notation "live" => encMotionState ec
local notation "params" => encPair ep (RankTallyParams.encDetectorReplay m)

variable (P : ProcSystem ea ep
  (encRoutedRequest (encTerminalCall (ScoreStack.encRequest e K capacity) K))
  (encRoutedReply (encTerminalReply (ScoreStack.encReply K capacity) K) k)
  (encMotionState ec))

private def prefixKind : Entry ⊕ VectorPrefixRequest → Option (VectorPrefixProcKind ⊕ Unit)
  | .inl _ => some (.inl .prefixSum)
  | .inr q =>
    match q.call with
    | .digit => some (.inr ())
    | other => (VectorPrefixProcKind.ofCall other).map .inl

private theorem prefixKind_space :
    ComputableInSpace prefixKind (encSum encEntry encVectorPrefixRequest)
      (encOption (encFinite (VectorPrefixProcKind ⊕ Unit))) fun x =>
        (encSum encEntry encVectorPrefixRequest x).length := by
  let out := encOption (encFinite (VectorPrefixProcKind ⊕ Unit))
  let call := encVectorPrefixRequest_call_budget (budget_id (.refl _))
  have decode := budget_finite (encC := out)
    (fun call : VectorPrefixCall => match call with
      | .digit => some (.inr ())
      | other => (VectorPrefixProcKind.ofCall other).map .inl) call
  exact (sumElim (budget_const (encIn := encEntry) (some (.inl .prefixSum))) decode).of_enc_eq
    (by rintro (seed | r) <;> rfl)

local notation "kindType" => P.κ ⊕ (VectorPrefixProcKind ⊕ Unit)

private def kind : Request baseQ → Option kindType
  | .inl r => (P.kind r).map .inl
  | .inr r => (prefixKind r).map .inr

private theorem kind_space :
    let _ := P.finite
    ComputableInSpace (kind ec e P) cmd (encOption (encFinite kindType))
      fun x => (cmd x).length := by
  intro _
  let out := encOption (encFinite kindType)
  have old := budget_comp_linear (optionElim (encE := out) none (of_finite (some ∘ Sum.inl)))
    P.kind_space
  have vector :=  budget_comp_linear (optionElim (encE := out) none (of_finite (some ∘ Sum.inr)))
    prefixKind_space
  exact (sumElim old vector).of_enc_eq fun q => by
    rcases q with r | r
    · cases h : P.kind r <;> simp [kind, h, out]
    · cases h : prefixKind r <;> simp [kind, h, out]

private def getDigit {B : Type} (r : RoutedReply B k) : Option Dig :=
  match r with
  | .inl d => some d
  | _ => none

private theorem getDigit_space :
    ComputableInSpace (getDigit (k := k)) answer (encOption encDig)
      fun x => (answer x).length :=
  (sumElim (budget_optionSome (budget_id (enc := encDig) (.refl _)))
    (budget_const none)).of_enc_eq (by rintro (d | r) <;> rfl)

/-- Only the signed digit one authorizes the scoped detector rank read. -/
def digitGuardAccepted {B : Type} (r : RoutedReply B k) : Bool := (getDigit r).any (· == toDig 1)

private theorem passed_space :
    ComputableInSpace (digitGuardAccepted (k := k)) answer encBool fun x => (answer x).length :=
  (budget_comp_linear (optionElim (encA := encDig) (encE := encBool) false
    (of_finite (· == toDig 1))) getDigit_space).of_enc_eq fun q => by
      cases h : getDigit q <;> simp [digitGuardAccepted, h]

private def checkRequest : VectorPrefixRequest := ⟨.check, none⟩

private def digitBody (A walk scale rounds : ℕ) :
    Proc params cmd answer answer :=
  let prepared := (detectorRankEntryProc (m := m) e K capacity A walk scale rounds k).comap
    Prod.snd (snd ep (RankTallyParams.encDetectorReplay m))
  prepared.mapAsk (Sum.inl ∘ Prod.snd) (budget_sumInl (snd _ _))

private def digitController (A walk scale rounds : ℕ) :
    Proc params cmd answer answer :=
  (digitBody (m := m) e A walk scale rounds).askGuard (.inr (.inr checkRequest))
    (.inl zeroDig) digitGuardAccepted (passed_space (K := K) (capacity := capacity) (k := k))

private theorem digitController_saves (A walk scale rounds : ℕ)
    (base : RPar) (roof : ℕ) (owner : Context m) (site : DetectorSite)
    (waiting : VectorPrefixContext) :
    let proc := digitController (m := m) (ep := ep) (K := K) (capacity := capacity)
      (k := k) e A walk scale rounds
    ∀ {z : proc.Z} {q : Request baseQ}, proc.Saves (base, roof, owner, site, waiting) z q →
      (q = .inr (.inr checkRequest) ∧ (proc.enc z).length = 0) ∨
        ∃ entry, q = .inl (.inr (.inl entry)) ∧ (proc.enc z).length = 1 ∧
          detectorRankEntry e K capacity A walk scale rounds roof owner site waiting =
            some entry := by
  intro proc z q saved
  rcases Proc.askGuard_saves (digitBody (m := m) e A walk scale rounds)
      (.inr (.inr checkRequest)) (.inl zeroDig) digitGuardAccepted
      (passed_space (K := K) (capacity := capacity) (k := k)) saved with h | ⟨f, hs, hlen⟩
  · exact .inl h
  · let rank := detectorRankEntryProc (m := m) e K capacity A walk scale rounds k
    obtain ⟨r, hr, rfl⟩ : ∃ r, rank.Saves (roof, owner, site, waiting) f r ∧ q = .inl r := hs
    obtain ⟨empty, entry, found, rfl⟩ :=
      detectorRankEntryProc_saves e K capacity A walk scale rounds k roof owner site waiting f r hr
    change (proc.enc z).length =
      ((detectorRankEntryProc (m := m) e K capacity A walk scale rounds k).enc f).length + 1 at hlen
    exact .inr ⟨entry, rfl, hlen.trans (congrArg (· + 1) empty), found⟩

private def controller (A walk scale rounds : ℕ) : kindType → RawProc params cmd answer answer
  | .inl k =>
    let base := (P.proc k).comap Prod.fst (fst ep (RankTallyParams.encDetectorReplay m))
    base.mapAsk (Sum.inl ∘ Prod.snd) (budget_sumInl (snd _ _))
  | .inr (.inl op) =>
    let arithmetic := (VectorPrefixProcKind.proc 1 walk op).raw.comap
      (fun (_, _, _, _, waiting) => waiting)
      (snd ep (RankTallyParams.encDetectorReplay m)).snd'.snd'.snd'
    let replies := arithmetic.mapAnswers getDigit Sum.inl
      (getDigit_space (K := K) (capacity := capacity) (k := k))
      (budget_sumInl (budget_id (.refl _)))
    replies.mapAsk (Sum.inr ∘ Sum.inr ∘ Prod.snd)
      (budget_sumInr (budget_sumInr (snd _ _)))
  | .inr (.inr _) => (digitController (m := m) e A walk scale rounds).raw

private abbrev Saved (A walk scale rounds : ℕ) :=
  Option (Σ k, (controller (m := m) ec e P A walk scale rounds k).Z)

private abbrev encSaved (A walk scale rounds : ℕ) :
    Saved (m := m) ec e P A walk scale rounds ↪ List Bool :=
  let _ := P.finite
  encOption (encSigma (encFinite kindType) fun k =>
    (controller (m := m) ec e P A walk scale rounds k).enc)

private abbrev Trace (A walk scale rounds : ℕ) :=
  Request baseQ × List (Request baseQ × Saved (m := m) ec e P A walk scale rounds)

private abbrev encTrace (A walk scale rounds : ℕ) :
    Trace (m := m) ec e P A walk scale rounds ↪ List Bool :=
  ProcSystem.encRequestStack cmd (encSaved (m := m) ec e P A walk scale rounds)

private def baseRequest {Q : Type} : Request Q → Option Q
  | .inl q => some q
  | .inr _ => none

private theorem baseRequest_space {Q : Type} (eq : Q ↪ List Bool) :
    ComputableInSpace baseRequest (encRequest eq) (encOption eq)
      fun x => (encRequest eq x).length :=
  (sumElim (budget_optionSome (budget_id (enc := eq) (.refl _))) (budget_const none)).of_enc_eq
    (by rintro (r | r) <;> rfl)

-- A prefix runs under a neutral ordinary entry and the whole waiting scope.
private def baseTrace (idle : baseQ) (x : Trace (m := m) ec e P A walk scale rounds) :
    baseQ × List P.Frame :=
  ((baseRequest x.1).getD idle, x.2.filterMap fun f => (baseRequest f.1).map (·, none))

private theorem baseTrace_erase (idle : baseQ) (q : Request baseQ)
    (waiting : List (Request baseQ × Saved (m := m) ec e P A walk scale rounds)) :
    baseTrace (m := m) (A := A) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle (q, waiting.map fun f => (f.1, none)) =
      baseTrace ec e P idle (q, waiting) := by
  simp only [baseTrace, List.filterMap_map]
  rfl

private theorem baseTrace_space (idle : baseQ) :
    ComputableInSpace (baseTrace (m := m) ec e P (walk := walk) (scale := scale)
      (rounds := rounds) idle)
      (encTrace (m := m) ec e P A walk scale rounds)
      (ProcSystem.encRequestStack baseReq (encOption P.encZ))
      fun x => (encTrace (m := m) ec e P A walk scale rounds x).length :=
  ProcSystem.projectRequests_space baseRequest idle none (baseRequest_space baseReq)

variable (idle : RoutedRequest (TerminalCall (ScoreStack.StackRequest e K capacity) K))
  (owner : RPar → Context m)
  (ownerSpace : ComputableInSpace owner ep encContext fun x => (ep x).length)
  (roof : α → ℕ) (roofSpace : ComputableInSpace roof ea encUnary fun a => (ea a).length.log2)

local notation "trace" => Trace (m := m) ec e P A walk scale rounds
local notation "traceEnc" => encTrace (m := m) ec e P A walk scale rounds

private def parameters (x : trace × α) :
    RPar × ℕ × Context m × DetectorSite × VectorPrefixContext :=
  let p := P.par (baseTrace ec e P idle x.1, x.2)
  let parent := owner p
  let (site, waiting) := vectorParameters parent (vectorTrace x.1)
  (p, roof x.2, parent, site, waiting)

private theorem parameters_erase (q : Request baseQ)
    (waiting : List (Request baseQ × Saved (m := m) ec e P A walk scale rounds)) (a : α) :
    parameters (A := A) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner roof ((q, waiting.map fun f => (f.1, none)), a) =
      parameters ec e P idle owner roof ((q, waiting), a) := by
  simp only [parameters, baseTrace_erase, vectorTrace_erase]

include ownerSpace roofSpace in
private theorem parameters_space :
    ComputableInSpace (parameters ec e P idle owner roof) (encPair traceEnc ea) params
      fun x => (traceEnc x.1).length + (ea x.2).length.log2 := by
  let B (x : trace × α) := (traceEnc x.1).length + (ea x.2).length.log2
  have ctx : CoversContext traceEnc ea B := .refl _
  have logBound : (fun x : trace × α => (ea x.2).length.log2) ≼ B :=
    .of_le fun _ => Nat.le_add_left _ _
  let regs := budget_registers ctx
  let base := budget_comp_linear (baseTrace_space (m := m) (A := A) (walk := walk)
    (scale := scale) (rounds := rounds) ec e P idle) regs
  let par := budget_let (S := fun a => (ea a).length.log2) base P.par_space ctx logBound
  let parent := budget_comp_linear ownerSpace par
  let active := budget_comp_linear (vectorTrace_space baseReq
    (encSaved (m := m) ec e P A walk scale rounds)) regs
  let vector := budget_comp_linear (vectorParameters_space m) (budget_prod parent active)
  let capped := budget_ofInput roofSpace ctx logBound
  exact budget_prod par (budget_prod capped (budget_prod parent vector))

private def leaf (x : (trace × (ℕ × ℕ × C)) × α) : RoutedReply kindReply k × (ℕ × ℕ × C) :=
  let ((tr, state), a) := x
  match tr.1 with
  | .inl _ => P.leaf (((baseTrace ec e P idle tr), state), a)
  | .inr _ =>
    let (_, _, parent, site, waiting) := parameters ec e P idle owner roof (tr, a)
    let (word, cursor, _) := state
    (.inl (checkWalk walk parent site waiting word cursor), state)

include ownerSpace roofSpace in
private theorem leaf_space :
    let er := encPair traceEnc live
    ComputableInSpace (leaf ec e P idle owner roof) (encPair er ea) (encPair answer live)
      fun x => (er x.1).length + (ea x.2).length.log2 := by
  intro er
  let B (x : (trace × (ℕ × ℕ × C)) × α) := (er x.1).length + (ea x.2).length.log2
  have ctx : CoversContext er ea B := .refl _
  have logBound : (fun x : _ × α => (ea x.2).length.log2) ≼ B :=
    .of_le fun _ => Nat.le_add_left _ _
  let regs := budget_registers ctx
  let state := regs.snd'
  let base := budget_comp_linear (baseTrace_space (m := m) (A := A) (walk := walk)
    (scale := scale) (rounds := rounds) ec e P idle) regs.fst'
  let delegate := budget_let (S := fun a => (ea a).length.log2)
    (budget_prod base state) P.leaf_space ctx logBound
  let par := budget_let (S := fun a => (ea a).length.log2) regs.fst'
    (parameters_space (m := m) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace) ctx logBound
  let liveCheck := budget_prod state.fst' state.snd'.fst'
  let args := budget_prod par.snd'.snd'.fst'
    (budget_prod par.snd'.snd'.snd'.fst' (budget_prod par.snd'.snd'.snd'.snd' liveCheck))
  let check := budget_comp_linear (checkWalk_space m walk) args
  let other := encSum (encFinite (ScoreBucketProc.Answer k))
    (encTerminalReply (ScoreStack.encReply K capacity) K)
  let vector := budget_prod (budget_sumInl (encC := other) check) state
  let baseTag := budget_optionIsSome (budget_comp_linear (baseRequest_space baseReq) regs.fst'.fst')
  refine (budget_ite baseTag delegate vector).of_enc_eq ?_
  rintro ⟨⟨⟨q | r, waiting⟩, word, cursor, memory⟩, a⟩ <;> rfl

/-- Route detector prefixes and scoped rank requests on one stack. The base handlers
receive the ordinary request history with local frames erased. The digit procedure
checks the live word and cursor before delegating to the scoped rank controller.
This supplies the local machine certificates for the stack body. -/
noncomputable def system :
    ProcSystem ea params cmd answer live where
  κ := kindType
  finite := let _ := P.finite; inferInstance
  kind := kind ec e P
  proc := controller (m := m) ec e P A walk scale rounds
  leaf := leaf ec e P idle owner roof
  par := parameters ec e P idle owner roof
  kind_space := kind_space ec e P
  leaf_space := leaf_space ec e P idle owner ownerSpace roof roofSpace
  par_space := parameters_space ec e P idle owner ownerSpace roof roofSpace

local notation "detectorStack" =>
  system (m := m) (A := A) (walk := walk) (scale := scale) (rounds := rounds)
    ec e P idle owner ownerSpace roof roofSpace

local notation "terminalEnc" => encTerminalCall (ScoreStack.encRequest e K capacity) K
local notation "terminalReplyEnc" => encTerminalReply (ScoreStack.encReply K capacity) K
local notation "portLayout" => RowOutputStack.ValueOperand.Layout

/-- Use the same descriptor replay steps for both a copied value and its source detector.
The latter starts a prefix in the replayed row at the recovered digit place. -/
def copyLayout (layout : portLayout terminalEnc terminalReplyEnc capacity) :
    portLayout cmd answer capacity := by
  let tag (q : TerminalCall (ScoreStack.StackRequest e K capacity) K) : Request baseQ :=
    .inl (.inl q)
  let embed : ComputableInSpace tag terminalEnc cmd
      fun q => (terminalEnc q).length :=
    budget_sumInl (budget_sumInl (budget_id (.refl _)))
  let index := fst encNat encNat
  let place := snd encNat encNat
  let site := encDetectorSite_mk_budget (budget_const false) index
  exact {
    intercept := Sum.elim (Sum.elim layout.intercept (fun _ => false)) (fun _ => false)
    digitReplay := Sum.elim (Sum.elim layout.digitReplay (fun _ => none)) (fun _ => none)
    entry := tag ∘ layout.entry
    detectorEntry := fun (i, t) => .inr (.inl ⟨⟨false, i⟩, t⟩)
    scope := tag ∘ layout.scope
    idle := .inl (.inl layout.idle)
    zero := .inr (.inr layout.zero)
    intercept_space := sumElim (sumElim layout.intercept_space (budget_const false))
      (budget_const false)
    digitReplay_space := sumElim (sumElim layout.digitReplay_space (budget_const none))
      (budget_const none)
    entry_space := budget_comp_linear (g := tag) embed layout.entry_space
    detectorEntry_space := budget_sumInr (budget_sumInl (encEntry_mk_budget site place))
    scope_space := budget_comp_linear (g := tag) embed layout.scope_space }

/-- Put the scored copy reply on the detector stack without changing the cursor or state. -/
@[expose] def liftCopyMotion {B : Type} {eb : B ↪ List Bool} (k : ℕ)
    (motion : RowOutputStack.ValueOperand.CopyMotion live eb) :
    RowOutputStack.ValueOperand.CopyMotion live (encRoutedReply eb k) where
  cursor := motion.cursor
  cursor_space := motion.cursor_space
  reply := fun x => ((.inr (.inr (motion.reply x).1)), (motion.reply x).2)
  reply_space := budget_prod (budget_sumInr (budget_sumInr motion.reply_space.fst'))
    motion.reply_space.snd'

/-- Run both copy schedules on the detector evaluator. A detector callback saves its
relative copy address and enters the child scope through the same replay as a row value. -/
noncomputable def withCopiedDetectors
    (p : EstimatorParams) (l N rate : ℕ)
    (arithmetic : RPar → ContributionStack.Parameters m capacity)
    (hArithmetic : ComputableInSpace arithmetic ep (ContributionStack.encParameters m capacity)
      fun x => (ep x).length) :=
  let layout := scoredOperandLayout e (K := K) (capacity := capacity)
  let layout' := copyLayout (e := e) (k := k) layout
  let liftedDecode : RoutedReply kindReply k → CopyParentRead.Answer Dig :=
    Sum.elim Sum.inr (Sum.elim (fun _ => .inl false) scoredCopyAnswer)
  let liftedDecodeSpace : ComputableInSpace liftedDecode answer
      (encFinite (CopyParentRead.Answer Dig)) fun x => (answer x).length :=
    sumElim (of_finite Sum.inr)
      (sumElim (budget_const (.inl false : CopyParentRead.Answer Dig)) scoredCopyAnswer_space)
  let digit : CopyParentRead.Answer Dig → Option Dig := Sum.elim (fun _ => none) some
  let digitSpace : ComputableInSpace digit (encFinite (CopyParentRead.Answer Dig))
      (encOption encDig) fun x => (encFinite (CopyParentRead.Answer Dig) x).length :=
    of_finite digit
  let address := RowOutputStack.ValueOperand.encCopyDetectorAddress
  let request : RowOutputStack.ValueOperand.ScopedPort × ℕ →
      RowOutputStack.ValueOperand.Call (Request baseQ) :=
    fun x => .inr (.inr (x.1.withDetector x.2))
  have requestSpace : ComputableInSpace request address
      (RowOutputStack.ValueOperand.encCall cmd) fun x => (address x).length :=
    budget_sumInr (budget_sumInr (RowOutputStack.ValueOperand.ScopedPort.budget_withDetector
      (fst RowOutputStack.ValueOperand.encScopedPort encNat)
      (snd RowOutputStack.ValueOperand.encScopedPort encNat)))
  let args := fst ep (RankTallyParams.encDetectorReplay m)
  let arithmeticSpace := budget_comp_linear (g := arithmetic) hArithmetic args
  let readSpace := budget_comp_linear (g := digit) digitSpace liftedDecodeSpace
  RowOutputStack.ValueOperand.withCopySchedules
    (detectorStack) layout' p rounds l N rate (arithmetic ∘ Prod.fst) arithmeticSpace
    roof roofSpace (digit ∘ liftedDecode) readSpace
    (fun d => .inr (.inr (scoredCopyDigit d))) (budget_sumInr (budget_sumInr scoredCopyDigit_space))
    liftedDecode liftedDecodeSpace request requestSpace (liftCopyMotion ec k (scoredCopyMotion ec))

/-- The scored copy parent decodes movement flags and restores the digit tag
used by its arithmetic child. -/
theorem copiedDetector_parent_codec
    (p : EstimatorParams) (l N rate : ℕ)
    (arithmetic : RPar → ContributionStack.Parameters m capacity)
    (hArithmetic : ComputableInSpace arithmetic ep (ContributionStack.encParameters m capacity)
      fun x => (ep x).length) :
    let installed := withCopiedDetectors (m := m) (A := A) (walk := walk) (scale := scale)
      (rounds := rounds) ec e P idle owner ownerSpace roof roofSpace
      p l N rate arithmetic hArithmetic
    (∀ accepted : Bool, installed.2.parent.decode (.inr (.inr (.inl (.inr (.inl accepted))))) =
      .inl accepted) ∧
    (∀ d : Dig, installed.2.parent.decode (.inr (.inr (scoredCopyDigit d))) = .inr d) ∧
    (∀ d : Dig, installed.2.parent.encode d = .inr (.inr (scoredCopyDigit d))) := by
  intro installed
  obtain ⟨decodeEq, encodeEq⟩ := installed.2.parentCodec
  refine ⟨fun accepted => ?_, fun digit => ?_, fun digit => congrFun encodeEq digit⟩
  · rw [decodeEq]
    exact scoredCopyAnswer_flag accepted
  · rw [decodeEq]
    exact scoredCopyAnswer_digit digit

/-- Project the ordinary requests visible to the scored evaluator.
Vector frames and the local state of suspended ordinary frames do not enter replay. -/
def ordinaryWaiting (waiting : List (detectorStack).Frame) : List P.Frame :=
  waiting.filterMap fun f => (baseRequest f.1).map (·, none)

local notation "ordinaryFrames" =>
  ordinaryWaiting (m := m) (A := A) (walk := walk) (scale := scale) (rounds := rounds)
    ec e P idle owner ownerSpace roof roofSpace

/-- The projected frames contain only the ordinary requests. -/
theorem ordinaryWaiting_erase (waiting : List (detectorStack).Frame) :
    (ordinaryFrames waiting).map (fun f => (f.1, none)) = ordinaryFrames waiting := by
  unfold ordinaryWaiting
  rw [List.map_filterMap]
  congr 1
  funext f
  cases baseRequest f.1 <;> rfl

/-- A scoped detector callback of the combined copy evaluator replays the
selected lower row, including its clock and environment. Its concrete prefix
site uses the decoded callback place. -/
theorem copiedDetector_copyCallback_replay
    (p : EstimatorParams) (l N rate : ℕ)
    (arithmetic : RPar → ContributionStack.Parameters m capacity)
    (hArithmetic : ComputableInSpace arithmetic ep (ContributionStack.encParameters m capacity)
      fun x => (ep x).length)
    (replay : Context.ScopeReplay p rounds N
      (fun frames input => owner (P.par ((idle, frames), input)))
      (fun r => (.inl ((scoredOperandLayout e (K := K) (capacity := capacity)).scope r), none)))
    (a : α) :
    let installed := withCopiedDetectors (m := m) (A := A) (walk := walk) (scale := scale)
      (rounds := rounds) ec e P idle owner ownerSpace roof roofSpace
      p l N rate arithmetic hArithmetic
    let copy := installed.2
    let outer := copy.outer
    let layout := copyLayout (e := e) (k := k)
      (scoredOperandLayout e (K := K) (capacity := capacity))
    let motion := liftCopyMotion ec k (scoredCopyMotion ec)
    let args := fst ep (RankTallyParams.encDetectorReplay m)
    let liftArithmetic := budget_comp_linear (g := arithmetic) hArithmetic args
    let base := RowOutputStack.ValueOperand.dispatchSystem (detectorStack) layout p rounds l N rate
      (arithmetic ∘ Prod.fst) liftArithmetic true (some motion)
    ∀ (waiting : List installed.1.Frame)
      {i : ContributionStack.Parameters m capacity} {origin : ContributionStack.Call}
      {read : ContributionStack.CopyValueRead m},
      i.call = some origin → i.copyValueRead p rounds l N rate = some read →
      i.forward.base.ValidGroup →
      let owners := outer.waiting waiting
      let history := RowOutputStack.ValueOperand.ordinaryWaiting
        (detectorStack) layout p rounds l N rate (arithmetic ∘ Prod.fst) liftArithmetic owners
      owner (P.par ((idle, ordinaryFrames history), a)) = i.context →
      RowOutputStack.ValueOperand.waitingPlace (detectorStack) layout p rounds l N rate
        (arithmetic ∘ Prod.fst) liftArithmetic true (some motion) owners = some read.place →
      ∀ index place : ℕ,
        let child := (RowOutputStack.ValueOperand.ScopedPort.copy
          origin.descriptor read.child.port read.place place).withDetector index
        let (_, _, context, site, current) :=
          (base.par ((.inr (.inr child), owners), a)).1
        context = ⟨i.context.modulus, i.context.roof, some (Row.ofCall read.child)⟩ ∧
          site = ⟨false, index⟩ ∧ current.clock = read.child.clock ∧
          current.place = place ∧
          ∃ r : Row m, i.context.row = some r ∧
            ∀ tier : Fin 2048, r.slack + context.rankAt tier ≤ i.rank ∧
              ∀ scale coefficient fee gap : ℕ, place ≤ read.place + gap →
                fee + scale * (20 + gap) ≤ coefficient * r.slack →
                fee + (scale * place + coefficient * context.rankAt tier) ≤
                  scale * origin.place + coefficient * i.rank := by
  intro installed copy outer layout motion args liftArithmetic base waiting i origin read owned
    selected valid owners history hcontext clock index place child
  let rowContext (frames : List (detectorStack).Frame) (a : α) :=
    owner (P.par ((idle, ordinaryFrames frames), a))
  have scopeReplay : Context.ScopeReplay p rounds N rowContext (fun r => (layout.scope r, none)) :=
    replay.transport ordinaryFrames (fun _ _ => rfl) (fun _ _ => rfl)
  let scope : List (detectorStack).Frame :=
    (copyValueScope (K := capacity) origin.descriptor read.child.port).map
      fun r => (layout.scope r, none)
  obtain ⟨replayed, entered, r, row, allowance⟩ :=
    RowOutputStack.ValueOperand.system_copyCallback_rank (detectorStack) layout p rounds l N rate
      (arithmetic ∘ Prod.fst) liftArithmetic rowContext scopeReplay a owners owned selected
      hcontext valid (some index) place clock
  have route : layout.scopedEntry (some index, ⟨origin.descriptor, read.child.port, place⟩) =
      .inr (.inl ⟨⟨false, index⟩, place⟩) := by
    rw [RowOutputStack.ValueOperand.Layout.scopedEntry_some]
    rfl
  have actual : (base.par ((.inr (.inr child), owners), a)).1 =
      (detectorStack).par ((.inr (.inl ⟨⟨false, index⟩, place⟩), scope ++ history), a) := by
    rw [← route]
    simpa only [child, RowOutputStack.ValueOperand.ScopedPort.withDetector_eq] using replayed
  rw [actual]
  let target : Context m := ⟨i.context.modulus, i.context.roof, some (Row.ofCall read.child)⟩
  have context : rowContext (scope ++ history) a = target := entered
  change rowContext (scope ++ history) a = target ∧ (⟨false, index⟩ : DetectorSite) = _ ∧
      (seedContext (rowContext (scope ++ history) a) ⟨⟨false, index⟩, place⟩).clock =
        read.child.clock ∧ place = place ∧
      ∃ r : Row m, i.context.row = some r ∧
        ∀ tier : Fin 2048,
          r.slack + (rowContext (scope ++ history) a).rankAt tier ≤ i.rank ∧
          ∀ scale coefficient fee gap : ℕ, place ≤ read.place + gap →
            fee + scale * (20 + gap) ≤ coefficient * r.slack →
            fee + (scale * place + coefficient * (rowContext (scope ++ history) a).rankAt tier) ≤
              scale * origin.place + coefficient * i.rank
  rw [context]
  exact ⟨rfl, rfl, rfl, rfl, r, row, allowance⟩

private def ordinaryKind : P.κ ↪ (detectorStack).κ :=
  ⟨fun tag => by change kindType; exact .inl tag, fun _ _ h => Sum.inl.inj h⟩

private def ordinaryFrame (frame : P.Frame) : (detectorStack).Frame :=
  P.forwardFrame (detectorStack) Sum.inl
    (ordinaryKind (m := m) (A := A) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace) (fun _ z => z) frame

local notation "liftOrdinary" =>
  ordinaryFrame (m := m) (walk := walk) (scale := scale) (rounds := rounds)
    ec e P idle owner ownerSpace roof roofSpace

private theorem ordinaryFrame_charge (f : P.Frame) :
    ((detectorStack).encFrame (liftOrdinary f)).length + 1 ≤
      (2 * Nat.card (detectorStack).κ + 3) * ((P.encFrame f).length + 1) :=
  P.forwardFrame_charge (detectorStack) Sum.inl
    (ordinaryKind (m := m) (A := A) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace) (fun _ z => z) 1
    (fun _ => le_rfl) (fun _ _ => le_rfl) f

private theorem ordinary_body_map (a : α)
    (hpar : ∀ q waiting, P.par ((q, waiting.map fun f => (f.1, none)), a) =
      P.par ((q, waiting), a))
    (hleaf : ∀ q waiting s, P.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      P.leaf (((q, waiting), s), a))
    {l : List P.Frame} {waiting : List (detectorStack).Frame}
    (hwaiting : ordinaryFrames waiting = l.map fun f => (f.1, none))
    (control : P.Frame × Option (RoutedReply kindReply k)) (s : ℕ × ℕ × C) :
    (detectorStack).body ((((liftOrdinary control.1, control.2.map id), waiting), s), a) =
      (P.body (((control, l), s), a)).map (Sum.map (Prod.map liftOrdinary liftOrdinary) id) id := by
  rcases control with ⟨⟨q, stored⟩, returned⟩
  let tag := ordinaryKind (m := m) (A := A) (walk := walk) (scale := scale) (rounds := rounds)
    ec e P idle owner ownerSpace roof roofSpace
  have selected : (detectorStack).kind (.inl q) = (P.kind q).map tag := rfl
  change (detectorStack).body ((((liftOrdinary (q, stored), returned.map id), waiting), s), a) = _
  rw [show returned.map id = returned by cases returned <;> rfl]
  cases hk : P.kind q with
  | none =>
    rw [hk, Option.map_none] at selected
    change (detectorStack).body (((((.inl q, _), returned), waiting), s), a) = _
    rw [(detectorStack).body_leaf_of_kind selected, P.body_leaf_of_kind hk]
    change (P.leaf (((q, ordinaryFrames waiting), s), a)).map Sum.inr id = _
    rw [hwaiting, hleaf]
    rfl
  | some controlTag =>
    rw [hk, Option.map_some] at selected
    apply P.body_forward_proc (detectorStack) Sum.inl tag (fun _ z => z)
      a l waiting q controlTag hk selected
    intro saved reply
    have parentArgs : ((detectorStack).par ((.inl q, waiting), a)).1 = P.par ((q, l), a) := by
      change P.par ((q, ordinaryFrames waiting), a) = _
      rw [hwaiting, hpar]
    change (controller (m := m) ec e P A walk scale rounds (.inl controlTag)).again
      ((detectorStack).par ((.inl q, waiting), a)) (saved.map id) reply = _
    cases saved <;>
      simp only [RawProc.again_eq, controller, RawProc.mapAsk, RawProc.comap, parentArgs,
        Option.map_none, Option.map_some, id_eq, Option.elim_none, Option.elim_some] <;> rfl

/-- Execute ordinary ranked calls on the detector stack. Every transition
preserves the reply and shared state, and only the enclosing frame tags
increase the bound on suspended frames. -/
theorem system_ordinary_calls (a : α)
    (hpar : ∀ q waiting, P.par ((q, waiting.map fun f => (f.1, none)), a) =
      P.par ((q, waiting), a))
    (hleaf : ∀ q waiting s, P.leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      P.leaf (((q, waiting), s), a))
    (q : baseQ) (waiting : List (detectorStack).Frame)
    {l : List P.Frame} (hwaiting : ordinaryFrames waiting = l.map fun f => (f.1, none))
    {s : ℕ × ℕ × C} {out : RoutedReply kindReply k × ℕ × ℕ × C}
    {W W' n : ℕ} (hsize : (2 * Nat.card (detectorStack).κ + 3) * (W + 1) ≤ W')
    {AnswerOk : RoutedReply kindReply k → Prop}
    (run : Calls P.body P.encFrame live a W l (((q, none), none), s) n out AnswerOk) :
    Calls (detectorStack).body (detectorStack).encFrame live a W' waiting
      (((.inl q, none), none), s) ((2 * Nat.card (detectorStack).κ + 3) * n) out AnswerOk := by
  have stateFits (liveState : ℕ × ℕ × C) (h : (live liveState).length ≤ W) :
      (live liveState).length ≤ W' :=
    h.trans ((Nat.le_add_right W 1).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hsize))
  have lift := run.map_of_call liftOrdinary id id
    (fun l waiting => ordinaryFrames waiting = l.map fun f => (f.1, none))
    (fun {_ _ _ _ frame _ _} h _ => by
      change (frame.1, none) :: ordinaryFrames _ = _
      rw [h, List.map_cons])
    (fun {_ _} h => ordinary_body_map ec e P idle owner ownerSpace roof roofSpace a hpar hleaf h)
    (ordinaryFrame_charge ec e P idle owner ownerSpace roof roofSpace) hsize stateFits
        (fun _ h => h) hwaiting
  simpa [Prod.map, ordinaryFrame, ProcSystem.forwardFrame] using lift

/-- The arithmetic controller's tag on the detector stack. -/
def vectorKind (op : VectorPrefixProcKind) :
    (system (m := m) (A := A) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace).κ := by
  exact Sum.inr (Sum.inl op)

local notation "arithmeticKind" =>
  vectorKind (m := m) (walk := walk) (scale := scale) (rounds := rounds)
    ec e P idle owner ownerSpace roof roofSpace

/-- The arithmetic controller on the detector stack runs the vector-prefix
specification with the same reconstructed child requests and shared state. -/
theorem system_vector_runsTo (a : α) (q : Request baseQ)
    (waiting : List (detectorStack).Frame)
    (vector : VecCallData) (modulus cursor : ℕ)
    (line : VecGroupDigitCall → (ℕ × ℕ × C) → Dig × ℕ × ℕ × C)
    (op : VectorPrefixProcKind) (state : ℕ × ℕ × C)
    (oracle : Request baseQ → (ℕ × ℕ × C) → RoutedReply kindReply k × ℕ × ℕ × C) :
    let args := (detectorStack).par ((q, waiting), a)
    let current := match args with
      | (_, _, _, _, current) => current
    let proc := (detectorStack).proc (arithmeticKind op)
    let eval := VectorPrefixProcKind.scheduledValue vector modulus m 1 walk cursor line
    current.clock = vector.clock → VectorPrefixProcKind.ofCall current.call = some op →
    (∀ child s, oracle (.inr (.inr child)) s =
      (eval (current.step 1 child) s).map Sum.inl id) →
    proc.RunsTo args oracle (proc.start args, none) state
      ((eval current state).map Sum.inl id) := by
  intro args current proc eval clock kind replies
  let digit := VectorPrefixProcKind.proc 1 walk op
  let project :
      RPar × (ℕ × Context m × DetectorSite × VectorPrefixContext) → VectorPrefixContext :=
    fun (_, _, _, _, waiting) => waiting
  let projectSpace := (snd ep (RankTallyParams.encDetectorReplay m)).snd'.snd'.snd'
  let read (r : VectorPrefixRequest) (s : ℕ × ℕ × C) := eval (current.step 1 r) s
  have raw := VectorPrefixProcKind.scheduledValue_runsTo vector modulus m 1 walk cursor line
    current clock op kind state
  have lifted := RawProc.RunsTo.comap (x' := args) projectSpace raw
  let routed (r : VectorPrefixRequest) (s : ℕ × ℕ × C) :=
    oracle (.inr (.inr r)) s
  have tagged := RawProc.RunsTo.mapAnswers (encR' := answer) (decode := getDigit)
    (hdecode := getDigit_space (K := K) (capacity := capacity) (k := k))
    (encode := Sum.inl) (hencode := budget_sumInl (budget_id (.refl _)))
    (oracle' := routed) (c := ((digit.raw.comap project projectSpace).start args, none)) lifted
    (fun r s => by
      change getDigit (routed r s).1 = some (read r s).1 ∧ (routed r s).2 = (read r s).2
      unfold routed
      rw [replies]
      exact ⟨rfl, rfl⟩)
  exact RawProc.RunsTo.mapAsk (budget_sumInr (budget_sumInr (snd _ _))) tagged

/-- An arithmetic child carries the precision allowance across its relative replay.
The charge includes the actual saved frame, the outgoing request and the child's
place and pending operand. With a matching controller the child descends in
the prefix rank and releases the producing group's slack. -/
theorem system_vector_saved_charge :
    let S := system (m := m) (A := A) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace
    ∃ B : ℕ, ∀ (waiting : List S.Frame) (a : α) (q : Request baseQ)
      (op : VectorPrefixProcKind) (z : (S.proc (arithmeticKind op)).Z) (child : Request baseQ),
      (S.proc (arithmeticKind op)).Saves (S.par ((q, waiting), a)) z child →
      let (_, _, _, _, current) := S.par ((q, waiting), a)
      ∃ r : VectorPrefixRequest, child = .inr (.inr r) ∧
        (VectorPrefixProcKind.ofCall current.call = some op →
          (current.step 1 r).clock = current.clock ∧
          VectorPrefixProcKind.callRank (current.step 1 r) <
            VectorPrefixProcKind.callRank current ∧
          (0 < current.count → current.count ≤ groups current.clock →
            current.slack + VectorPrefixProcKind.reserve (current.step 1 r) ≤
              VectorPrefixProcKind.reserve current)) ∧
        (S.encFrame (q, some ⟨arithmeticKind op, z⟩)).length + 1 + 2 * (cmd child).length +
          4 * (current.step 1 r).precisionLength ≤
          2 * (cmd q).length + 4 * current.precisionLength + B * (current.slack + 1) := by
  intro S
  let _ := S.finite
  obtain ⟨D, bound⟩ := VectorPrefixProcKind.proc_saved_length_le 1 walk
  let fixed := 2 * Nat.card S.κ + 12
  refine ⟨6 * D + fixed, ?_⟩
  intro waiting a q op z child saved
  rcases hpar : S.par ((q, waiting), a) with ⟨base, cap, parent, site, current⟩
  change (controller (m := m) ec e P A walk scale rounds (.inr (.inl op))).Saves
    (S.par ((q, waiting), a)) z child at saved
  rw [hpar] at saved
  obtain ⟨r, hr, rfl⟩ : ∃ r, (VectorPrefixProcKind.proc 1 walk op).Saves current z r ∧
      child = .inr (.inr r) := saved
  refine ⟨r, rfl, ?_, ?_⟩
  · intro hk
    exact ⟨VectorPrefixProcKind.proc_clock_eq 1 walk hk hr,
      VectorPrefixProcKind.proc_callRank_lt 1 walk hk hr,
      VectorPrefixProcKind.proc_reserve_drop 1 walk hk hr⟩
  · have hlen := bound hr
    have hplace := current.step_precisionLength_le 1 r
    have htag := (length_encFinite_lt (α := S.κ) (arithmeticKind op)).le
    have room : fixed ≤ fixed * (current.slack + 1) :=
      Nat.le_mul_of_pos_right fixed (Nat.succ_pos _)
    have overhead : 2 * (encFinite S.κ (arithmeticKind op)).length + 12 ≤ fixed := by
      unfold fixed
      omega
    rw [S.length_encFrame_some q (arithmeticKind op) z]
    change 2 * (cmd q).length + 2 * (encFinite S.κ (arithmeticKind op)).length +
      ((VectorPrefixProcKind.proc 1 walk op).enc z).length + 3 + 1 +
      2 * ((encVectorPrefixRequest r).length + 2) + 4 * (current.step 1 r).precisionLength ≤ _
    rw [Nat.add_mul, Nat.mul_assoc]
    omega

include ownerSpace roofSpace in
private theorem system_par_erase
    (q : Request baseQ)
    (waiting : List (system (m := m) (A := A) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace).Frame) (a : α) :
    let S := system (m := m) (A := A) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace
    S.par ((q, waiting.map fun f => (f.1, none)), a) = S.par ((q, waiting), a) :=
  parameters_erase ec e P idle owner roof q waiting a

include ownerSpace roofSpace in
private theorem system_leaf_erase
    (q : Request baseQ) (waiting : List (detectorStack).Frame) (a : α) (s : ℕ × ℕ × C) :
    (detectorStack).leaf (((q, waiting.map fun f => (f.1, none)), s), a) =
      (detectorStack).leaf (((q, waiting), s), a) := by
  change List (Request baseQ × Saved (m := m) ec e P A walk scale rounds) at waiting
  change leaf ec e P idle owner roof (((q, waiting.map fun f => (f.1, none)), s), a) =
    leaf ec e P idle owner roof (((q, waiting), s), a)
  cases q with
  | inl req => dsimp only [leaf]; rw [baseTrace_erase]
  | inr req => dsimp only [leaf]; rw [parameters_erase]

include ownerSpace roofSpace in
private theorem system_body_erase (a : α) (waiting : List (detectorStack).Frame)
    (control : (detectorStack).Frame × Option (RoutedReply kindReply k)) (s : ℕ × ℕ × C) :
    (detectorStack).body (((control, waiting.map fun f => (f.1, none)), s), a) =
      (detectorStack).body (((control, waiting), s), a) := by
  obtain ⟨⟨q, saved⟩, returned⟩ := control
  cases h : (detectorStack).kind q with
  | none =>
    rw [(detectorStack).body_leaf_of_kind h, (detectorStack).body_leaf_of_kind h,
      system_leaf_erase ec e P idle owner ownerSpace roof roofSpace q waiting a s]
  | some kind =>
    rw [(detectorStack).body_proc_of_kind h, (detectorStack).body_proc_of_kind h,
      system_par_erase ec e P idle owner ownerSpace roof roofSpace q waiting a]

/-- Lift a detector run through the value dispatcher and all three copy controllers.
Only intercepted leaf requests require a restoring replacement run on the combined
stack. The frame factor covers all translated frames and their delimiters. -/
theorem system_copied_calls (p : EstimatorParams) (l N rate : ℕ)
    (arithmetic : RPar → ContributionStack.Parameters m capacity)
    (hArithmetic : ComputableInSpace arithmetic ep (ContributionStack.encParameters m capacity)
      fun x => (ep x).length) (a : α) :
    let S := (detectorStack)
    let installed := withCopiedDetectors (m := m) (A := A) (walk := walk) (scale := scale)
      (rounds := rounds) ec e P idle owner ownerSpace roof roofSpace
      p l N rate arithmetic hArithmetic
    let T := installed.1
    let certified := installed.2
    let lift := certified.native
    ∀ {W W' n H : ℕ}, lift.factor * (W + 1) ≤ W' →
      ∀ {AnswerOk : RoutedReply kindReply k → Prop},
      (∀ {source : List S.Frame} {waiting : List T.Frame}
        {c : S.Frame × Option (RoutedReply kindReply k)} {s s' : ℕ × ℕ × C}
        {v : RoutedReply kindReply k}, lift.waiting waiting = source.map (fun f => (f.1, none)) →
        let (active, reply) := c
        ¬lift.admits active.1 → S.body (((c, source), s), a) = (.inr v, s') →
        (S.encFrame active).length ≤ W → ((encMotionState ec) s).length ≤ W → AnswerOk v →
        Calls T.body T.encFrame live a W' waiting ((lift.frame active, reply), s)
          H (v, s') AnswerOk) →
      ∀ {source : List S.Frame} {waiting : List T.Frame},
        lift.waiting waiting = source.map (fun f => (f.1, none)) →
        ∀ {c out}, Calls S.body S.encFrame live a W source c n out AnswerOk →
          let ((active, reply), state) := c
          Calls T.body T.encFrame live a W' waiting ((lift.frame active, reply), state)
            (lift.factor * n + H) out AnswerOk := by
  intro S installed T certified lift W W' n H room AnswerOk restore source waiting projection c out
    run
  have admitted {frames control s saved child s'}
      (step : S.body (((control, frames), s), a) = (.inl (saved, child), s')) :
      lift.admits control.1.1 := by
    apply (certified.nativeAdmits _).2
    left
    intro rejected
    obtain ⟨⟨q, state⟩, reply⟩ := control
    rw [S.body_leaf_of_kind rejected] at step
    cases step
  exact lift.calls_of_return a
    (system_body_erase ec e P idle owner ownerSpace roof roofSpace a)
    (fun step => admitted step) room (fun rel => restore rel) projection run

/-- The guarded detector stack has a recursive parameter replay law on every
request history, including histories without an enclosing ordinary caller. -/
theorem system_replay_cons (a : α) (q : Request baseQ) :
    let S := system (m := m) (A := A) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace
    ∀ (f : S.Frame) (waiting : List S.Frame),
      S.withRequestTrace.par ((q, f :: waiting), a) =
        S.replayRequest a (S.withRequestTrace.par ((f.1, waiting), a)) q := by
  intro S f waiting
  exact S.withRequestTrace_par_cons a
    (fun q waiting => system_par_erase ec e P idle owner ownerSpace roof roofSpace q waiting a)
    q f waiting

/-- The leaf reply and state update can be recovered from the request history. -/
theorem system_replay_leaf (a : α) (q : Request baseQ) (s : ℕ × ℕ × C) :
    let S := system (m := m) (A := A) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace
    ∀ (waiting : List S.Frame),
      let (_, active, callers) := S.withRequestTrace.par ((q, waiting), a)
      S.withRequestTrace.leaf (((q, waiting), s), a) =
        S.leaf (((active, callers.map fun req => (req, none)), s), a) := by
  intro S waiting
  apply S.withRequestTrace_leaf a
  intro req waiting state
  exact system_leaf_erase ec e P idle owner ownerSpace roof roofSpace req waiting a state

/-- A relative vector child inherits its ordinary owner and advances the same
prefix context. A caller in an active phase has an enclosing prefix seed. -/
theorem system_vector_child (a : α) (r : VectorPrefixRequest) :
    let S := system (m := m) (A := A) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace
    ∀ (f : S.Frame) (waiting : List S.Frame),
      let (base, cap, parent, site, current) := S.par ((f.1, waiting), a)
      current.call ≠ .noop →
      S.par ((.inr (.inr r), f :: waiting), a) = (base, cap, parent, site, current.step 1 r) := by
  intro S f waiting active
  change Request baseQ × Saved (m := m) ec e P A walk scale rounds at f
  change List (Request baseQ × Saved (m := m) ec e P A walk scale rounds) at waiting
  obtain ⟨entry | parent, saved⟩ := f
  · exact (active rfl).elim
  · have step : vectorTrace (.inr (.inr r), (.inr parent, saved) :: waiting) =
        collect (.inr (.inr r)) (vectorTrace (.inr parent, waiting)) := rfl
    dsimp only [S, system, parameters] at active ⊢
    rw [show baseTrace ec e P idle (.inr (.inr r), (.inr parent, saved) :: waiting) =
      baseTrace ec e P idle (.inr parent, waiting) from rfl, step]
    cases h : vectorTrace (.inr parent, waiting) with
    | none =>
      rw [h] at active
      exact (active rfl).elim
    | some seed =>
      obtain ⟨entry, history⟩ := seed
      rfl

/-- A check issued by an active vector caller retains its selected operand.
It returns the cursor test with the state unchanged, and an occupied word
rejects before the walk is used. -/
theorem system_check_child_body (a : α) (frame : (detectorStack).Frame)
    (waiting : List (detectorStack).Frame) (word cursor : ℕ) (memory : C) :
    let S := (detectorStack)
    let (_, _, parent, site, current) := S.par ((frame.1, waiting), a)
    let accepted := (current.operandPlan walk).any fun plan =>
      parent.row.any fun row =>
        (site.vector row.portCall).walkFits parent.modulus m plan.digit.walk.word cursor
    current.call ≠ .noop →
    S.body (((((.inr (.inr ⟨.check, none⟩), none), none), frame :: waiting),
      word, cursor, memory), a) =
      (.inr (.inl (if word = 0 ∧ accepted then toDig 1 else zeroDig)), word, cursor, memory) := by
  intro S
  let args := S.par ((frame.1, waiting), a)
  rcases hr : args with ⟨base, cap, parent, site, current⟩
  have unfoldArgs : S.par ((frame.1, waiting), a) = (base, cap, parent, site, current) := hr
  rw [unfoldArgs]
  intro active
  have child := system_vector_child ec e P idle owner ownerSpace roof roofSpace a
    ⟨.check, none⟩ frame waiting
  rw [unfoldArgs] at child
  specialize child active
  have checkKind : S.kind (.inr (.inr ⟨.check, none⟩)) = none := by
    simp [S, system, kind, prefixKind, VectorPrefixProcKind.ofCall_check]
  rw [S.body_leaf_of_kind checkKind]
  change (let (_, _, owner', site', ctx) := S.par ((.inr (.inr ⟨.check, none⟩),
      frame :: waiting), a)
    (Sum.inr (Sum.inl (checkWalk walk owner' site' ctx word cursor)),
      word, cursor, memory)) = _
  rw [child]
  change (Sum.inr (Sum.inl (checkWalk walk parent site
    (current.step 1 ⟨.check, none⟩) word cursor)), word, cursor, memory) = _
  simp only [checkWalk, VectorPrefixContext.call, VectorPrefixContext.step_request,
    isCheck, Bool.true_and, decide_eq_true_eq, VectorPrefixContext.operandPlan_step_check]
  cases current.operandPlan walk <;> cases parent.row <;> simp [ite_and]

/-- The guarded digit controller's tag on the detector stack. -/
def digitKind : (detectorStack).κ := by
  exact Sum.inr (Sum.inr ())

/-- The installed detector digit first checks the cursor. A failed check
returns zero. On success it uses the rank entry reconstructed at this request. -/
theorem system_digit_runsTo
    (a : α) (r : VectorPrefixRequest) (waiting : List (detectorStack).Frame)
    (state : ℕ × ℕ × C)
    (oracle : Request baseQ → (ℕ × ℕ × C) → RoutedReply kindReply k × ℕ × ℕ × C) :
    let S := (detectorStack)
    let args := S.par ((.inr (.inr r), waiting), a)
    let proc := S.proc (digitKind ec e P idle owner ownerSpace roof roofSpace)
    let guard := oracle (.inr (.inr ⟨.check, none⟩)) state
    let out :=
      if digitGuardAccepted guard.1 then
        match args with
        | (_, cap, parent, site, current) =>
          (detectorRankEntry e K capacity A walk scale rounds cap parent site current).elim
            (.inl zeroDig, guard.2) (fun entry => oracle (.inl (.inr (.inl entry))) guard.2)
      else (.inl zeroDig, guard.2)
    proc.RunsTo args oracle (proc.start args, none) state out := by
  intro S args proc guard out
  let digit := digitController (m := m) (ep := ep) (K := K) (capacity := capacity)
    (k := k) e A walk scale rounds
  have ran := digit.runsTo_raw args oracle state
  have result : (digit.script args).run oracle state = out := by
    change (((digitBody (m := m) e A walk scale rounds).askGuard _
      (.inl zeroDig) digitGuardAccepted _).script args).run oracle state = out
    rw [Proc.askGuard_script, Script.run_ask]
    let body := digitBody (m := m) (ep := ep) (K := K) (capacity := capacity)
      (k := k) e A walk scale rounds
    change (if digitGuardAccepted guard.1 then body.script args
      else .ret (.inl zeroDig)).run oracle guard.2 = out
    by_cases ok : digitGuardAccepted guard.1 = true
    · simp only [out, ok, ↓reduceIte]
      rcases split : args with ⟨base, cap, parent, site, current⟩
      change (((detectorRankEntryProc (m := m) e K capacity A walk scale rounds k).script
        (cap, parent, site, current)).mapAsk Sum.inl).run oracle guard.2 = _
      rw [Proc.run_mapAsk Sum.inl _ (fun _ _ => rfl)]
      exact detectorRankEntryProc_run e K capacity A walk scale rounds k cap parent site current
        (fun q => oracle (.inl q)) guard.2
    · simp [out, ok, Script.run_ret]
  exact result ▸ ran

/-- Run a detector digit on the native stack. Its cursor check is executed
locally. A rank execution is required only when the live check accepts and
parameter replay selects a rank entry. -/
theorem system_digit_calls
    (a : α) (r : VectorPrefixRequest) (waiting : List (detectorStack).Frame)
    (word cursor : ℕ) (memory : C) (W budget : ℕ)
    (rankReply : RankEntry (TerminalCall (ScoreStack.StackRequest e K capacity) K) →
      RoutedReply kindReply k) (AnswerOk : RoutedReply kindReply k → Prop) :
    let S := (detectorStack)
    let q : Request baseQ := .inr (.inr r)
    let check : Request baseQ := .inr (.inr ⟨.check, none⟩)
    let args := S.par ((q, waiting), a)
    let tag := digitKind ec e P idle owner ownerSpace roof roofSpace
    let proc := S.proc tag
    let saved := fun z => (q, some ⟨tag, z⟩)
    let (_, cap, parent, site, current) := args
    let state := (word, cursor, memory)
    let fits := (current.operandPlan walk).any fun plan =>
      parent.row.any fun row =>
        (site.vector row.portCall).walkFits parent.modulus m plan.digit.walk.word cursor
    let guard : RoutedReply kindReply k := .inl (if word = 0 ∧ fits then toDig 1 else zeroDig)
    let entry := detectorRankEntry e K capacity A walk scale rounds cap parent site current
    let reply := if digitGuardAccepted guard then entry.elim (.inl zeroDig) rankReply
      else .inl zeroDig
    r.call = .digit → current.call ≠ .noop →
    budget ≤ W → (live state).length ≤ W → (S.encFrame (q, none)).length ≤ W →
    (S.encFrame (check, none)).length ≤ W →
    (∀ z child, proc.Saves args z child → (S.encFrame (saved z)).length + 1 ≤ budget) →
    AnswerOk guard → AnswerOk reply →
    (∀ z rank, word = 0 → fits = true → entry = some rank →
      proc.Saves args z (.inl (.inr (.inl rank))) →
      ∃ remaining, (S.encFrame (saved z)).length + 1 + remaining ≤ budget ∧
        Calls S.body S.encFrame live a W (saved z :: waiting)
          (((.inl (.inr (.inl rank)), none), none), state) remaining (rankReply rank, state)
          AnswerOk) →
    Calls S.body S.encFrame live a W waiting (((q, none), none), state) budget
      (reply, state) AnswerOk := by
  intro S q check args tag proc saved
  rcases split : args with ⟨base, cap, parent, site, current⟩
  intro digit active room stateRoom entryRoom checkRoom frameRoom guardOk replyOk rankRun
  let replay := (base, cap, parent, site, current)
  have parReplay : (detectorStack).par ((.inr (.inr r), waiting), a) = replay := split
  let state := (word, cursor, memory)
  let fits := (current.operandPlan walk).any fun plan =>
    parent.row.any fun row =>
      (site.vector row.portCall).walkFits parent.modulus m plan.digit.walk.word cursor
  let guard : RoutedReply kindReply k := .inl (if word = 0 ∧ fits then toDig 1 else zeroDig)
  let entry := detectorRankEntry e K capacity A walk scale rounds cap parent site current
  let reply := if digitGuardAccepted guard then entry.elim (.inl zeroDig) rankReply
    else .inl zeroDig
  let oracle : Request baseQ → (ℕ × ℕ × C) → RoutedReply kindReply k × ℕ × ℕ × C :=
    fun child s => match child with
      | .inl (.inr (.inl rank)) => (rankReply rank, s)
      | _ => (guard, s)
  let Inv (c : proc.Z × Option (RoutedReply kindReply k)) (s : ℕ × ℕ × C) :=
    s = state ∧ (digitGuardAccepted guard = true ∨
      c.1 = proc.start replay ∧ (c.2 = none ∨ c.2 = some guard))
  have hk : S.kind q = some tag := by
    change (prefixKind (.inr r)).map Sum.inr = _
    simp only [prefixKind, digit, Option.map_some]
    rfl
  have raw := system_digit_runsTo (m := m) (A := A) (walk := walk)
    (scale := scale) (rounds := rounds)
    ec e P idle owner ownerSpace roof roofSpace a r waiting state oracle
  change proc.RunsTo args oracle (proc.start args, none) state _ at raw
  have run : proc.RunsTo replay oracle (proc.start replay, none) state (reply, state) := by
    rw [split, parReplay] at raw
    change proc.RunsTo replay oracle (proc.start replay, none) state
      (if digitGuardAccepted guard then entry.elim (.inl zeroDig, state)
        (fun rank => oracle (.inl (.inr (.inl rank))) state) else (.inl zeroDig, state)) at raw
    have result :
        (if digitGuardAccepted guard then entry.elim (.inl zeroDig, state)
          (fun rank => oracle (.inl (.inr (.inl rank))) state) else (.inl zeroDig, state)) =
        (reply, state) := by
      by_cases accept : digitGuardAccepted guard = true
      · cases lookup : entry <;> simp [reply, accept, lookup, oracle]
      · simp [reply, accept]
    exact result ▸ raw
  refine S.calls_raw_of_control (Inv := Inv) hk split run entryRoom
    (fun z child saves => (Nat.le_succ _).trans ((frameRoom z child saves).trans room))
    (fun _ s inv => inv.1 ▸ stateRoom) ?_ ⟨rfl, .inr ⟨rfl, .inl rfl⟩⟩ replyOk
  intro c z child s view saves inv
  obtain ⟨rfl, control⟩ := inv
  let body := digitBody (m := m) (ep := ep) (K := K) (capacity := capacity)
    (k := k) e A walk scale rounds
  have initial : proc.view (replay, proc.start replay, none) = .inl (proc.start replay, check) :=
    Proc.askGuard_initial body check (.inl zeroDig) digitGuardAccepted passed_space replay
  have guardCall (same : child = check) :
      ∃ remaining, (S.encFrame (saved z)).length + 1 + remaining ≤ budget ∧
        Calls S.body S.encFrame live a W (saved z :: waiting)
          (((child, none), none), state) remaining (oracle child state) AnswerOk := by
    subst child
    refine ⟨0, by simpa only [Nat.add_zero] using frameRoom z check saves, ?_⟩
    have test := system_check_child_body (m := m) (A := A) (walk := walk) (scale := scale)
      (rounds := rounds) ec e P idle owner ownerSpace roof roofSpace a (saved z)
      waiting word cursor memory
    simp only [saved, q, parReplay] at test
    exact .ret (test active) checkRoom stateRoom guardOk
  by_cases accept : digitGuardAccepted guard = true
  · rcases digitController_saves (ep := ep) (K := K) (capacity := capacity)
      (k := k) e A walk scale rounds base cap parent site current saves with
      ⟨same, _⟩ | ⟨rank, rfl, _, found⟩
    · subst child
      exact ⟨⟨rfl, .inl accept⟩, guardCall rfl⟩
    · have admitted : word = 0 ∧ fits = true := by
        by_contra closed
        have fallback : guard = .inl zeroDig := by simp [guard, closed]
        rw [fallback] at accept
        exact Bool.false_ne_true accept
      exact ⟨⟨rfl, .inl accept⟩, rankRun z rank admitted.1 admitted.2 found saves⟩
  · obtain ⟨start, empty | returned⟩ := control.resolve_left accept
    · have first : c = (proc.start replay, none) := Prod.ext start empty
      rw [first, initial] at view
      have pair := Sum.inl.inj view
      have same : child = check := (congrArg Prod.snd pair).symm
      have started : z = proc.start replay := (congrArg Prod.fst pair).symm
      subst child
      exact ⟨⟨rfl, .inr ⟨started, .inr rfl⟩⟩, guardCall rfl⟩
    · have rejected : proc.view (replay, proc.start replay, some guard) =
          .inr (.inl zeroDig) :=
        Proc.askGuard_rejected body check (.inl zeroDig)
          digitGuardAccepted passed_space replay guard (Bool.eq_false_iff.mpr accept)
      change proc.view (replay, c) = .inl (z, child) at view
      rw [show c = (proc.start replay, some guard) from Prod.ext start returned, rejected] at view
      contradiction

/-- The guarded digit saves either the tag-only check or the scoped rank request.
In the rank branch the charge includes the actual suspended frame, the binary place
and relative operand, and a term linear in the drop from the parent row clock. -/
theorem system_digit_saved_charge (p : EstimatorParams) (N : ℕ) :
    let S := system (m := m) (A := p.A) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace
    ∃ B : ℕ, ∀ (waiting : List S.Frame) (a : α) (r : VectorPrefixRequest)
      (tag : S.κ) (z : (S.proc tag).Z) (child : Request baseQ),
      let q : Request baseQ := .inr (.inr r)
      r.call = .digit →
      S.kind q = some tag →
      (S.proc tag).Saves (S.par ((q, waiting), a)) z child →
      let (_, cap, parent, site, current) := S.par ((q, waiting), a)
      let cost := (S.encFrame (q, some ⟨tag, z⟩)).length + 1 + 2 * (cmd child).length
      (child = .inr (.inr ⟨.check, none⟩) ∧ cost ≤ 2 * (cmd q).length + B) ∨
        ∃ lower entry,
          RankTallyParams.replayDetector walk scale rounds cap parent site current = some lower ∧
          detectorRankEntry e K capacity p.A walk scale rounds cap parent site current =
            some entry ∧
          child = .inl (.inr (.inl entry)) ∧
          lower.owner.rowBudget + current.slack ≤ parent.rowBudget ∧
          cost ≤ 2 * (cmd q).length + 4 * (encNat current.place).length +
            4 * (encOption encIndexedDigitOffset current.pending).length +
            B * (parent.rowBudget - lower.owner.rowBudget + 1) := by
  intro S
  let _ := S.finite
  obtain ⟨D, bound⟩ := detectorRankEntry_length_le (m := m) e p K capacity walk scale rounds N
  let fixed := 2 * Nat.card S.κ + 16 + 2 * (cmd (.inr (.inr checkRequest))).length
  refine ⟨2 * D + fixed, ?_⟩
  intro waiting a r tag z child q hd hk saved
  have found : S.kind q = some (.inr (.inr ())) := by
    change (prefixKind (.inr r)).map Sum.inr = _
    simp only [prefixKind, hd, Option.map_some]
    rfl
  obtain rfl := Option.some.inj (hk.symm.trans found)
  rcases hpar : S.par ((q, waiting), a) with ⟨base, cap, parent, site, current⟩
  -- The procedure uses exactly the reconstructed parameter values on this frame.
  change (digitController (m := m) e p.A walk scale rounds).Saves
    (S.par ((q, waiting), a)) z child at saved
  rw [hpar] at saved
  have tagBits := (length_encFinite_lt (α := S.κ) (.inr (.inr ()))).le
  rw [S.length_encFrame_some q (.inr (.inr ())) z]
  rcases digitController_saves (ep := ep) (k := k) e p.A walk scale rounds
      base cap parent site current saved with ⟨rfl, hz⟩ | ⟨entry, rfl, hz, he⟩
  · refine .inl ⟨rfl, ?_⟩
    change ((S.proc (.inr (.inr ()))).enc z).length = 0 at hz
    unfold fixed
    omega
  · obtain ⟨lower, actual, replayed, found, _, _, _, _, clock, drop⟩ :=
      detectorRankEntry_scope e p K capacity walk scale rounds N cap he
    obtain ⟨plan, hp, hsize⟩ := bound he
    have same := Option.some.inj (found.symm.trans hp)
    subst plan
    refine .inr ⟨lower, entry, replayed, he, rfl, drop, ?_⟩
    rw [clock]
    change ((S.proc (.inr (.inr ()))).enc z).length = 1 at hz
    change (encRankEntry (encTerminalCall (ScoreStack.encRequest e K capacity) K) entry).length ≤
      _ at hsize
    simp only [encRequest, encRoutedRequest, encSum_inl, encSum_inr, List.length_cons]
    have room : fixed ≤ fixed * (parent.rowBudget - actual.digit.walk.clock + 1) :=
      Nat.le_mul_of_pos_right fixed (Nat.succ_pos _)
    have overhead : 2 * (encFinite S.κ (.inr (.inr ()))).length + 15 ≤ fixed := by
      unfold fixed
      omega
    rw [Nat.add_mul, Nat.mul_assoc]
    omega

/-- The state-reading check rejects an occupied word without changing any register. -/
theorem system_check_occupied
    (waiting : List (system (m := m) (A := A) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace).Frame)
    (a : α) (word cursor : ℕ) (memory : C) (hword : word ≠ 0) :
    let S := system (m := m) (A := A) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace
    S.leaf (((.inr (.inr ⟨.check, none⟩), waiting), word, cursor, memory), a) =
      (.inl zeroDig, word, cursor, memory) := by
  intro S
  change (Sum.inl (checkWalk walk _ _ _ word cursor), word, cursor, memory) = _
  simp [checkWalk, hword]

end Evaluator

section RankedEvaluator

variable {α RPar C : Type} {ea : α ↪ List Bool} {ep : RPar ↪ List Bool}
  (ec : C ↪ List Bool) (e : NumExpr RowOutputInput) {K capacity k : ℕ}

local notation "scoreTerminalReply" =>
  (StackReply ((ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
      OrdinalStack.Reply capacity) K ⊕ Option (ℕ ⊕ TerminalState K))

variable (terminal : ProcSystem ea ep
  (encTerminalCall (ScoreStack.encRequest e K capacity) K)
  (encTerminalReply (ScoreStack.encReply K capacity) K) (encMotionState ec))
  (cap : α → ℕ) (capSpace : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2)

local notation "protocol" => scoredTerminalRankProtocol e K capacity
local notation "ranked" => routedSystem protocol terminal k cap capSpace

variable (idle : RoutedRequest (TerminalCall (ScoreStack.StackRequest e K capacity) K))
  (owner : RPar × ℕ → Context m)
  (ownerSpace : ComputableInSpace owner (encStackPar ep) encContext
    fun x => (encStackPar ep x).length)

/-- Lift a scoped rank run to its detector caller. The rank stack sees exactly
the ordinary requests projected from the combined history, and the lift preserves
its reply, score word, cursor and catalytic state. -/
theorem system_rank_calls (a : α)
    (rank : RankEntry (TerminalCall (ScoreStack.StackRequest e K capacity) K)) :
    let S := system (m := m) (A := A) (walk := walk) (scale := scale) (rounds := rounds)
      ec e ranked idle owner ownerSpace cap capSpace
    ∀ (waiting : List S.Frame) {state : ℕ × ℕ × C}
      {out : RoutedReply scoreTerminalReply k × ℕ × ℕ × C}
      {W W' n : ℕ},
      let projected := ordinaryWaiting (m := m) (A := A) (walk := walk) (scale := scale)
        (rounds := rounds) ec e ranked idle owner ownerSpace cap capSpace waiting
      let q := .inr (.inl rank)
      let D := 2 * Nat.card S.κ + 3
      D * (W + 1) ≤ W' →
      ∀ {AnswerOk : RoutedReply scoreTerminalReply k → Prop},
        Calls (ranked).body (ranked).encFrame (encMotionState ec) a W projected
          (((q, none), none), state) n out AnswerOk →
        Calls S.body S.encFrame (encMotionState ec) a W' waiting
          (((.inl q, none), none), state) (D * n) out AnswerOk := by
  intro S waiting state out W W' n projected q D hsize AnswerOk run
  exact system_ordinary_calls ec e ranked idle owner ownerSpace cap capSpace a
    (routedSystem_par_erase protocol terminal k cap capSpace a)
    (routedSystem_leaf_erase protocol terminal k cap capSpace a) q waiting
    (ordinaryWaiting_erase ec e ranked idle owner ownerSpace cap capSpace waiting).symm hsize run

local notation "rankedReq" => RoutedRequest (TerminalCall (ScoreStack.StackRequest e K capacity) K)
local notation "rankedReqEnc" =>
  encRoutedRequest (encTerminalCall (ScoreStack.encRequest e K capacity) K)
local notation "detectorReqEnc" => encRequest rankedReqEnc

/-- Execute a guarded detector digit using restoring runs of the ranked
evaluator. The guard frame is absent from the ordinary history. The
clock decrease pays the digit frame and the ranked request, while the
additional workspace reserve passes through to the lower call. -/
theorem system_digit_calls_of_rank (p : EstimatorParams) (N : ℕ) :
    let S := system (m := m) (A := p.A) (walk := walk) (scale := scale) (rounds := rounds)
      ec e ranked idle owner ownerSpace cap capSpace
    let D := 2 * Nat.card S.κ + 3
    ∃ B : ℕ, ∀ (a : α) (r : VectorPrefixRequest) (waiting : List S.Frame)
      (word cursor : ℕ) (memory : C) (W W' coefficient reserve : ℕ)
      (rankDigit : RankEntry (TerminalCall (ScoreStack.StackRequest e K capacity) K) → Dig)
      (AnswerOk : RoutedReply scoreTerminalReply k → Prop),
      let q : Request rankedReq := .inr (.inr r)
      let check : Request rankedReq := .inr (.inr ⟨.check, none⟩)
      let (_, roof, parent, site, current) := S.par ((q, waiting), a)
      let state := (word, cursor, memory)
      let fits := (current.operandPlan walk).any fun plan =>
        parent.row.any fun row =>
          (site.vector row.portCall).walkFits parent.modulus m plan.digit.walk.word cursor
      let guard : RoutedReply scoreTerminalReply k :=
        .inl (if word = 0 ∧ fits then toDig 1 else zeroDig)
      let entry := detectorRankEntry e K capacity p.A walk scale rounds roof parent site current
      let reply := if digitGuardAccepted guard then
        entry.elim (.inl zeroDig) fun rank => .inl (rankDigit rank)
        else .inl zeroDig
      let allowance := 2 * (detectorReqEnc q).length + 4 * (encNat current.place).length +
        4 * (encOption encIndexedDigitOffset current.pending).length +
        coefficient * (parent.rowBudget + 1) + reserve
      let history := ordinaryWaiting (m := m) (A := p.A) (walk := walk) (scale := scale)
        (rounds := rounds) ec e ranked idle owner ownerSpace cap capSpace waiting
      2 * B ≤ coefficient → D * (W + 1) ≤ W' → D * allowance ≤ W' →
      r.call = .digit → current.call ≠ .noop →
      ((encMotionState ec) state).length ≤ W' →
      (S.encFrame (q, none)).length ≤ W' → (S.encFrame (check, none)).length ≤ W' →
      AnswerOk guard → AnswerOk reply →
      (∀ lower rank, word = 0 → fits = true → entry = some rank →
        owner ((ranked).par ((idle, history), a)) = parent →
        RankTallyParams.replayDetector walk scale rounds roof parent site current = some lower →
        lower.owner.rowBudget + current.slack ≤ parent.rowBudget →
        let request : rankedReq := .inr (.inl rank)
        let fuel := 2 * (rankedReqEnc request).length +
          coefficient * (lower.owner.rowBudget + 1) + reserve
        Calls (ranked).body (ranked).encFrame (encMotionState ec) a W history
          (((request, none), none), 0, cursor, memory) fuel
          (.inl (rankDigit rank), 0, cursor, memory) AnswerOk) →
      Calls S.body S.encFrame (encMotionState ec) a W' waiting
        (((q, none), none), state) (D * allowance) (reply, state) AnswerOk := by
  intro S D
  obtain ⟨B, charges⟩ := system_digit_saved_charge (m := m) (walk := walk) (scale := scale)
    (rounds := rounds) ec e ranked idle owner ownerSpace cap capSpace p N
  refine ⟨B, ?_⟩
  intro a r waiting word cursor memory W W' coefficient reserve rankDigit AnswerOk q check
  let args := S.par ((q, waiting), a)
  rcases stamped : args with ⟨base, roof, parent, site, current⟩
  have replay : S.par ((q, waiting), a) = (base, roof, parent, site, current) := stamped
  rw [replay]
  intro coefficientRoom liftRoom width digit active stateRoom firstRoom checkRoom
    guardOk replyOk lowerRun
  let tag := digitKind (m := m) (A := p.A) (walk := walk) (scale := scale) (rounds := rounds)
    ec e ranked idle owner ownerSpace cap capSpace
  let proc := S.proc tag
  let saved (z : proc.Z) : S.Frame := (q, some ⟨tag, z⟩)
  let allowance := 2 * (detectorReqEnc q).length + 4 * (encNat current.place).length +
        4 * (encOption encIndexedDigitOffset current.pending).length +
    coefficient * (parent.rowBudget + 1) + reserve
  have Dpos : 1 ≤ D := by dsimp only [D]; omega
  have rankCost {child : ℕ} (drop : child + current.slack ≤ parent.rowBudget) :
      B * (parent.rowBudget - child + 1) + coefficient * (child + 1) ≤
        coefficient * (parent.rowBudget + 1) := by
    have stackDrop : 1 ≤ parent.rowBudget - child := by
      have positive := current.slack_pos
      omega
    let delta := parent.rowBudget - child
    have pay := Nat.mul_le_mul_right delta coefficientRoom
    have twice : delta + 1 ≤ 2 * delta := by omega
    have fee : B * (delta + 1) ≤ coefficient * delta := by
      have factor : B * (2 * delta) = (2 * B) * delta := by ac_rfl
      exact (Nat.mul_le_mul_left B twice).trans (factor.le.trans pay)
    calc
      _ ≤ coefficient * delta + coefficient * (child + 1) := Nat.add_le_add_right fee _
      _ = coefficient * (delta + (child + 1)) := (Nat.mul_add ..).symm
      _ = _ := congrArg (coefficient * ·) (by dsimp only [delta]; omega)
  have tagged : S.kind q = some tag := by
    change (prefixKind (.inr r)).map Sum.inr = _
    simp only [prefixKind, digit, Option.map_some]
    rfl
  have paid (z : proc.Z) (child : Request rankedReq)
      (save : proc.Saves (base, roof, parent, site, current) z child) :=
    charges waiting a r tag z child digit tagged (replay ▸ save)
  have frameRoom (z : proc.Z) (child : Request rankedReq)
      (save : proc.Saves (base, roof, parent, site, current) z child) :
      (S.encFrame (saved z)).length + 1 ≤ D * allowance := by
    have charge := paid z child save
    rw [replay] at charge
    suffices fit : (S.encFrame (saved z)).length + 1 ≤ allowance from
      fit.trans (Nat.le_mul_of_pos_left _ Dpos)
    rcases charge with ⟨_, cost⟩ | ⟨lower, _, _, _, _, drop, cost⟩
    · have cover := (show B ≤ coefficient by omega).trans
        (Nat.le_mul_of_pos_right coefficient (Nat.succ_pos parent.rowBudget))
      change B ≤ coefficient * (parent.rowBudget + 1) at cover
      change (S.encFrame (saved z)).length + 1 + 2 * (detectorReqEnc child).length ≤
        2 * (detectorReqEnc q).length + B at cost
      dsimp only [allowance]
      omega
    · have cover := rankCost drop
      change (S.encFrame (saved z)).length + 1 + 2 * (detectorReqEnc child).length ≤
        2 * (detectorReqEnc q).length + 4 * (encNat current.place).length +
        4 * (encOption encIndexedDigitOffset current.pending).length +
        B * (parent.rowBudget - lower.owner.rowBudget + 1) at cost
      dsimp only [allowance]
      omega
  have digitRun := system_digit_calls (m := m) (A := p.A) (walk := walk)
    (scale := scale) (rounds := rounds)
    ec e ranked idle owner ownerSpace cap capSpace a r waiting word cursor memory W'
    (D * allowance) (fun rank => .inl (rankDigit rank)) AnswerOk
  have parReplay : (system (m := m) (A := p.A) (walk := walk) (scale := scale) (rounds := rounds)
      ec e ranked idle owner ownerSpace cap capSpace).par ((.inr (.inr r), waiting), a) =
      (base, roof, parent, site, current) := replay
  simp only [parReplay] at digitRun
  refine digitRun digit active width stateRoom firstRoom checkRoom frameRoom guardOk replyOk ?_
  intro z rank clear fits found save
  let child : Request rankedReq := .inl (.inr (.inl rank))
  have charge := paid z child save
  rw [replay] at charge
  rcases charge with ⟨wrong, _⟩ | ⟨lower, selected, hread, hentry, same, drop, cost⟩
  · change (.inl (.inr (.inl rank)) : Request rankedReq) = _ at wrong
    cases wrong
  have sameRank : selected = rank := Option.some.inj (hentry.symm.trans found)
  subst selected
  let request : rankedReq := .inr (.inl rank)
  let fuel := 2 * (rankedReqEnc request).length +
    coefficient * (lower.owner.rowBudget + 1) + reserve
  have fit : (S.encFrame (saved z)).length + 1 + fuel ≤ allowance := by
    have encoded : (rankedReqEnc request).length ≤ (detectorReqEnc child).length :=
      Nat.le_succ _
    have cover := rankCost drop
    change (S.encFrame (saved z)).length + 1 + 2 * (detectorReqEnc child).length ≤
      2 * (detectorReqEnc q).length + 4 * (encNat current.place).length +
        4 * (encOption encIndexedDigitOffset current.pending).length +
        B * (parent.rowBudget - lower.owner.rowBudget + 1) at cost
    dsimp only [fuel, allowance]
    omega
  have paidChild : (S.encFrame (saved z)).length + 1 + D * fuel ≤ D * allowance := by
    have scaled := Nat.mul_le_mul_left D fit
    rw [Nat.mul_add] at scaled
    exact (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ Dpos) _).trans scaled
  have ownerReplay : owner ((ranked).par ((idle, ordinaryWaiting (m := m) (A := p.A) (walk := walk)
      (scale := scale) (rounds := rounds) ec e ranked idle owner ownerSpace cap capSpace waiting),
      a)) = parent := by
    have stampedOwner := congrArg (fun (_, _, parent, _, _) => parent) replay
    exact stampedOwner
  have native := lowerRun lower rank clear fits found ownerReplay hread drop
  have run := system_rank_calls (m := m) (A := p.A) (walk := walk)
    (scale := scale) (rounds := rounds)
    ec e terminal cap capSpace idle owner ownerSpace a rank (saved z :: waiting) liftRoom native
  exact ⟨D * fuel, paidChild, by simpa only [clear] using run⟩

end RankedEvaluator


section NativeRankedEvaluator

open Cslib.Complexity

variable {α RPar C : Type} {ea : α ↪ List Bool} {encRPar : RPar ↪ List Bool}
  (ec : C ↪ List Bool) (e : NumExpr RowOutputInput) {m K capacity : ℕ}
  (F : PairedTimeLayerFamily ea)
  (row : ProcSystem ea encRPar (RowOutputStack.encRequest e capacity)
    (OrdinalStack.encReply capacity) (encPair encNat ec))
  (replayRow : RPar → Context m)
  (hcontext : ComputableInSpace replayRow encRPar encContext fun x => (encRPar x).length)
  (forward : ProductRowProc (ScoreStack.encRequest e K capacity)
    (ScoreStack.encReply K capacity) m K)
  (p : EstimatorParams) (rounds N depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
  (classify : RowAccessClass) (θ : ℝ) (b precision k : ℕ)
  (cap : α → ℕ) (hcap : ComputableInSpace cap ea encUnary fun a => (ea a).length.log2)

local notation "nativeTerminalWith" node:max =>
  nativeScoredTerminal ec e F row replayRow hcontext forward
    p rounds N depth hN hdepth classify θ b precision k cap hcap node
local notation "nativeRankedWith" node:max =>
  withNativeScoredRank ec e F row replayRow hcontext forward
    p rounds N depth hN hdepth classify θ b precision k cap hcap node

local notation "scoreTerminalReply" =>
  (StackReply ((ScoreTerminalTour.Answer (SourceTour.Node K) ⊕ (Bool ⊕ Dig)) ⊕
      OrdinalStack.Reply capacity) K ⊕ Option (ℕ ⊕ TerminalState K))

/-- The retained bucket-rank digit for the replayed detector row.
An absent row produces the idle digit. -/
noncomputable def retainedRankDigit (a : α) (lower : Option (RankTallyParams m))
    (moves : PairedRowMotion m K) (read : Node K → ℕ → ℕ → Dig)
    (ordinal : Context m → TerminalFrame → ℕ → Option ℕ)
    (exposed : ℕ × Node K → Bool) (cursor place : ℕ) : Dig :=
  lower.elim zeroDig fun params =>
    let count := nativeRetainedBucketCount F a p rounds N params.owner moves.left moves.back read
      ordinal
      exposed cursor
    scoreBucketRankDigit (fun v q => min k (count v q)) k (min place (cap a))

open Classical Cslib.Probability in
/-- The admitted native rank route approximates the detector line through place `T`.
The counts use distinct retained sources of the replayed score row, and every
digit of this prefix is within the evaluator's precision cap. -/
theorem abs_retainedRankPrefix_sub_lt {P : ℕ} [Fact P.Prime]
    {HP : Matrix.FourthRootHierarchyParams 16 1 16 32 8}
    (B : HierarchyBase HP) (R : ℕ → Estimates P HP) (M i T : ℕ)
    (v : VecTask P) (σ : Environment P 3) (y : ZMod P) (hkind : v.kind = .detector i)
    (a : α) (params : RankTallyParams m) (moves : PairedRowMotion m K)
    (read : Node K → ℕ → ℕ → Dig)
    (ordinal : Context m → TerminalFrame → ℕ → Option ℕ)
    (exposed : ℕ × Node K → Bool) (source : ZMod P → ℕ → Dig)
    (q : Bool × Fin (HP.m + 1)) (hT : T ≤ cap a) :
    let count := nativeRetainedBucketCount F a p rounds N params.owner moves.left moves.back read
      ordinal
      exposed y.val
    let sources : Finset (ZMod P) := {x | v.scoreFrame.X (copyBase P HP) σ x}
    (∀ t ≤ T, ∀ bucket, 0 < bucket → bucket ≤ 2 ^ t →
      count t bucket = (sources.filter fun x => scoreWord (source x) t = bucket).card) →
    (∀ x ∈ sources, (streamVal fun t => (source x t).val) =
      rowEst p B R M (v.score i) σ x y) →
    |streamPrefix (fun t => (retainedRankDigit F p rounds N HP.J cap a (some params)
      moves read ordinal exposed y.val t).val) T -
      v.line (rowEst p B R M) (R M).vec (v.weights (R M).vec) q σ y| < 2 / (2 : ℝ) ^ T := by
  intro count sources hcount hread
  let saturated t bucket := min HP.J (count t bucket)
  have prefixEq : streamPrefix (fun t => (retainedRankDigit F p rounds N HP.J cap a
      (some params) moves read ordinal exposed y.val t).val) T =
      streamPrefix (fun t => (scoreBucketRankDigit saturated HP.J t).val) T := by
    unfold streamPrefix
    refine Finset.sum_congr rfl fun t ht => ?_
    have htT := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    simp only [retainedRankDigit, Option.elim_some, min_eq_left (htT.trans hT), saturated, count]
  rw [prefixEq]
  exact abs_detectorBucketRankPrefix_sub_lt B p R M i T v σ y hkind source saturated q
    (fun t ht bucket hlo hhi => congrArg (min HP.J) (hcount t ht bucket hlo hhi)) hread

open ScoreStack.BucketRank in
/-- Execute a guarded detector digit with native retained tallies. The admitted
child uses the detector's replayed score row, and both passes preserve the
cursor and catalytic state. The conditional inputs are the lower-call
certificates and workspace bounds of that rank. -/
theorem system_digit_calls_of_retained_rank {ι : Type} (hθ : 0 ≤ θ)
    (replay : Context.ScopeReplay p rounds N
      (fun frames a => replayRow (row.par ((.inl (.inr (.inl none)), frames), a)))
      (fun r => (.inl (.inr (.inr (.inl (.inl r)))), none)))
    (replyBudget : α → ℕ) (scale : ℕ) (unitScore : Option e.ScheduledNode := none) :
    let idle := nativeRankIdle e K capacity
    let S := system (m := m) (A := p.A) (walk := p.walk) (scale := scale) (rounds := rounds)
      ec e (nativeRankedWith unitScore) idle nativeRankParent (nativeRankParent_space _) cap hcap
    let D := 2 * Nat.card S.κ + 3
    let encReply := encTerminalReply (ScoreStack.encReply K capacity) K
    let rankEnc := encRoutedRequest (encTerminalCall (ScoreStack.encRequest e K capacity) K)
    let request := encRequest rankEnc
    ∃ B R L rowFactor frameFactor digitCredit guardCharge motionBase minCoeff : ℕ,
    0 < rowFactor ∧ 0 < frameFactor ∧
    ∀ (digitCoefficient motionCoefficient : ℕ),
      minCoeff ≤ motionCoefficient → 2 * B ≤ digitCoefficient →
    ∀ (a : α) (r : VectorPrefixRequest) (waiting : List S.Frame)
      (word cursor : ℕ) (memory : C) (W W' reserve : ℕ)
      (moves : PairedRowMotion m K) (read : Node K → ℕ → ℕ → Dig)
      (ordinal : Context m → TerminalFrame → ℕ → Option ℕ)
      (exposed : ℕ × Node K → Bool) (Inv : ℕ × ℕ × C → Prop)
      (keep : (ℕ × C) → ℕ → ℕ → Bool)
      (streams : (ℕ × C) → RetentionInputDigits ι)
      (positions : (ℕ × C) → ℕ → Option ι),
      let q : Request (RoutedRequest (TerminalCall (ScoreStack.StackRequest e K capacity) K)) :=
        .inr (.inr r)
      let check : Request (RoutedRequest
          (TerminalCall (ScoreStack.StackRequest e K capacity) K)) := .inr (.inr ⟨.check, none⟩)
      let (_, roof, parent, site, current) := S.par ((q, waiting), a)
      let state := (word, cursor, memory)
      let fits := (current.operandPlan p.walk).any fun plan =>
        parent.row.any fun row =>
          (site.vector row.portCall).walkFits parent.modulus m plan.digit.walk.word cursor
      let guard : RoutedReply scoreTerminalReply k :=
        .inl (if word = 0 ∧ fits then toDig 1 else zeroDig)
      let entry := detectorRankEntry e K capacity p.A p.walk scale rounds roof parent site current
      let lower := RankTallyParams.replayDetector p.walk scale rounds roof parent site current
      let rankDigit (rank : RankEntry (TerminalCall (ScoreStack.StackRequest e K capacity) K)) :=
        retainedRankDigit F p rounds N k cap a lower moves read ordinal exposed cursor rank.place
      let reply := if digitGuardAccepted guard then
        entry.elim (.inl zeroDig) fun rank => .inl (rankDigit rank)
        else .inl zeroDig
      let allowance := 2 * (request q).length + 4 * (encNat current.place).length +
        4 * (encOption encIndexedDigitOffset current.pending).length +
        digitCoefficient * (parent.rowBudget + 1) + reserve
      let history := ordinaryWaiting (m := m) (A := p.A) (walk := p.walk) (scale := scale)
        (rounds := rounds) ec e (nativeRankedWith unitScore) idle nativeRankParent
        (nativeRankParent_space _)
        cap hcap waiting
      let validReply (v : RoutedReply scoreTerminalReply k) :=
        (encRoutedReply encReply k v).length ≤ replyBudget a + L
      D * (W + 1) ≤ W' → D * allowance ≤ W' →
      r.call = .digit → current.call ≠ .noop →
      (encMotionState ec state).length ≤ W' →
      (S.encFrame (q, none)).length ≤ W' → (S.encFrame (check, none)).length ≤ W' →
      validReply guard → validReply reply →
      (∀ params rank, word = 0 → fits = true → entry = some rank → lower = some params →
        params.owner.rowBudget + current.slack ≤ parent.rowBudget →
        let rankRequest := .inr (.inl rank)
        let rankFuel := 2 * (rankEnc rankRequest).length +
          digitCoefficient * (params.owner.rowBudget + 1) + reserve
        ∃ tallySpace tallyFuel,
          NativeDetectorRankInputs ec e F row replayRow hcontext forward
            p rounds N depth hN hdepth classify θ b precision k cap hcap unitScore
            rank a history moves read ordinal exposed (cursor, memory)
            tallySpace W tallyFuel rankFuel R rowFactor frameFactor digitCredit guardCharge
            motionBase motionCoefficient (replyBudget a) Inv keep streams positions) →
      Calls S.body S.encFrame (encMotionState ec) a W' waiting
        (((q, none), none), state) (D * allowance) (reply, state) validReply := by
  intro idle S D encReply rankEnc request
  obtain ⟨B, runDigit⟩ := system_digit_calls_of_rank (m := m) (walk := p.walk)
    (scale := scale) (rounds := rounds) ec e (nativeTerminalWith unitScore) cap hcap idle
    nativeRankParent (nativeRankParent_space _) p N
  obtain ⟨R, L, rowFactor, frameFactor, digitCredit, guardCharge, motionBase, minCoeff,
    rowFactorPos, frameFactorPos, runRank⟩ :=
    nativeScoredRank_calls_of_detector_retained (ι := ι) ec e F row replayRow hcontext forward
      p rounds N depth hN hdepth classify θ b precision k cap hcap hθ replay replyBudget unitScore
  refine ⟨B, R, L, rowFactor, frameFactor, digitCredit, guardCharge, motionBase, minCoeff,
    rowFactorPos, frameFactorPos, ?_⟩
  intro digitCoefficient motionCoefficient coeffFits digitCoeff a r waiting word cursor memory
    W W' reserve moves read ordinal exposed Inv keep streams positions q check
  rcases parEq : S.par ((q, waiting), a) with ⟨base, roof, parent, site, current⟩
  intro width room digit active stateFits entryFits checkFits guardOk replyOk children
  let lower := RankTallyParams.replayDetector p.walk scale rounds roof parent site current
  let rankDigit (rank : RankEntry (TerminalCall (ScoreStack.StackRequest e K capacity) K)) :=
    retainedRankDigit F p rounds N k cap a lower moves read ordinal exposed cursor rank.place
  let history := ordinaryWaiting (m := m) (A := p.A) (walk := p.walk) (scale := scale)
    (rounds := rounds) ec e (nativeRankedWith unitScore) idle nativeRankParent
        (nativeRankParent_space _)
    cap hcap waiting
  let validReply (v : RoutedReply scoreTerminalReply k) :=
    (encRoutedReply encReply k v).length ≤ replyBudget a + L
  have certified := runDigit a r waiting word cursor memory W W' digitCoefficient reserve rankDigit
    validReply
  have parReplay : (system (m := m) (A := p.A) (walk := p.walk) (scale := scale) (rounds := rounds)
      ec e (routedSystem (scoredTerminalRankProtocol e K capacity)
        (nativeTerminalWith unitScore) k cap hcap)
      idle nativeRankParent (nativeRankParent_space _) cap hcap).par ((.inr (.inr r), waiting), a) =
      (base, roof, parent, site, current) := parEq
  simp only [parReplay] at certified
  refine certified digitCoeff width room digit active stateFits entryFits checkFits guardOk
    replyOk ?_
  intro params rank clear walked found ownerReplay selected drop
  let rankRequest : RoutedRequest (TerminalCall (ScoreStack.StackRequest e K capacity) K) :=
    .inr (.inl rank)
  let rankFuel := 2 * (rankEnc rankRequest).length +
    digitCoefficient * (params.owner.rowBudget + 1) + reserve
  obtain ⟨tallySpace, tallyFuel, inputs⟩ :=
    children params rank clear walked found selected drop
  have parentEq := (nativeScoredRank_parent ec e F row replayRow hcontext forward
    p rounds N depth hN hdepth classify θ b precision k cap hcap unitScore a history).symm.trans
      ownerReplay
  have native := runRank motionCoefficient coeffFits rank a history scale roof parent site current
    params moves read ordinal exposed (cursor, memory) tallySpace W tallyFuel rankFuel Inv
    keep streams positions parentEq found selected inputs
  let count := nativeRetainedBucketCount F a p rounds N params.owner moves.left moves.back read
      ordinal
    exposed cursor
  have replyEq : rankDigit rank =
      scoreBucketRankDigit (fun v q => min k (count v q)) k (min rank.place (cap a)) := by
    change retainedRankDigit F p rounds N k cap a
      (RankTallyParams.replayDetector p.walk scale rounds roof parent site current)
      moves read ordinal exposed cursor rank.place = _
    rw [selected]
    rfl
  rw [replyEq]
  exact native

end NativeRankedEvaluator



end

end DetectorPrefix

end ActiveTrail

end Stack

end GuardedMotion

end SourceTour

end ForwardTerminal

end H4RankEnvironment

end HierarchyParams

end Matrix
