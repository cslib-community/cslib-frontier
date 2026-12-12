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

variable {m walk scale rounds : ℕ}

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

private def passed {B : Type} (r : RoutedReply B k) : Bool := (getDigit r).any (· == toDig 1)

private theorem passed_space :
    ComputableInSpace (passed (k := k)) answer encBool fun x => (answer x).length :=
  (budget_comp_linear (optionElim (encA := encDig) (encE := encBool) false
    (of_finite (· == toDig 1))) getDigit_space).of_enc_eq fun q => by
      cases h : getDigit q <;> simp [passed, h]

private def checkRequest : VectorPrefixRequest := ⟨.check, none⟩

private def digitBody (walk scale rounds : ℕ) :
    Proc params cmd answer answer :=
  let prepared := (detectorRankEntryProc (m := m) e K capacity walk scale rounds k).comap
    Prod.snd (snd ep (RankTallyParams.encDetectorReplay m))
  prepared.mapAsk (Sum.inl ∘ Prod.snd) (budget_sumInl (snd _ _))

private def digitController (walk scale rounds : ℕ) :
    Proc params cmd answer answer :=
  (digitBody (m := m) e walk scale rounds).askGuard (.inr (.inr checkRequest))
    (.inl zeroDig) passed (passed_space (K := K) (capacity := capacity) (k := k))

private theorem digitController_saves (walk scale rounds : ℕ)
    (base : RPar) (roof : ℕ) (owner : Context m) (site : DetectorSite)
    (waiting : VectorPrefixContext) :
    let proc := digitController (m := m) (ep := ep) (K := K) (capacity := capacity)
      (k := k) e walk scale rounds
    ∀ {z : proc.Z} {q : Request baseQ}, proc.Saves (base, roof, owner, site, waiting) z q →
      (q = .inr (.inr checkRequest) ∧ (proc.enc z).length = 0) ∨
        ∃ entry, q = .inl (.inr (.inl entry)) ∧ (proc.enc z).length = 1 ∧
          detectorRankEntry e K capacity walk scale rounds roof owner site waiting = some entry := by
  intro proc z q saved
  rcases Proc.askGuard_saves (digitBody (m := m) e walk scale rounds)
      (.inr (.inr checkRequest)) (.inl zeroDig) passed
      (passed_space (K := K) (capacity := capacity) (k := k)) saved with h | ⟨f, hs, hlen⟩
  · exact .inl h
  · let rank := detectorRankEntryProc (m := m) e K capacity walk scale rounds k
    obtain ⟨r, hr, rfl⟩ : ∃ r, rank.Saves (roof, owner, site, waiting) f r ∧ q = .inl r := hs
    obtain ⟨empty, entry, found, rfl⟩ :=
      detectorRankEntryProc_saves e K capacity walk scale rounds k roof owner site waiting f r hr
    change (proc.enc z).length =
      ((detectorRankEntryProc (m := m) e K capacity walk scale rounds k).enc f).length + 1 at hlen
    exact .inr ⟨entry, rfl, hlen.trans (congrArg (· + 1) empty), found⟩

private def controller (walk scale rounds : ℕ) : kindType → RawProc params cmd answer answer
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
  | .inr (.inr _) => (digitController (m := m) e walk scale rounds).raw

private abbrev Saved (walk scale rounds : ℕ) :=
  Option (Σ k, (controller (m := m) ec e P walk scale rounds k).Z)

private abbrev encSaved (walk scale rounds : ℕ) :
    Saved (m := m) ec e P walk scale rounds ↪ List Bool :=
  let _ := P.finite
  encOption (encSigma (encFinite kindType) fun k =>
    (controller (m := m) ec e P walk scale rounds k).enc)

private abbrev Trace (walk scale rounds : ℕ) :=
  Request baseQ × List (Request baseQ × Saved (m := m) ec e P walk scale rounds)

private abbrev encTrace (walk scale rounds : ℕ) :
    Trace (m := m) ec e P walk scale rounds ↪ List Bool :=
  ProcSystem.encRequestStack cmd (encSaved (m := m) ec e P walk scale rounds)

private def baseRequest {Q : Type} : Request Q → Option Q
  | .inl q => some q
  | .inr _ => none

private theorem baseRequest_space {Q : Type} (eq : Q ↪ List Bool) :
    ComputableInSpace baseRequest (encRequest eq) (encOption eq)
      fun x => (encRequest eq x).length :=
  (sumElim (budget_optionSome (budget_id (enc := eq) (.refl _))) (budget_const none)).of_enc_eq
    (by rintro (r | r) <;> rfl)

-- Project the ordinary history. A prefix request inherits the nearest ordinary caller.
private def baseTrace (idle : baseQ) (x : Trace (m := m) ec e P walk scale rounds) :
    baseQ × List P.Frame :=
  let waiting := x.2.filterMap fun f => (baseRequest f.1).map (·, none)
  match baseRequest x.1 with
  | some q => (q, waiting)
  | none => ((waiting.headD (idle, none)).1, waiting.tail)

private theorem baseTrace_erase (idle : baseQ) (q : Request baseQ)
    (waiting : List (Request baseQ × Saved (m := m) ec e P walk scale rounds)) :
    baseTrace (m := m) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle (q, waiting.map fun f => (f.1, none)) =
      baseTrace ec e P idle (q, waiting) := by
  simp only [baseTrace, List.filterMap_map]
  rfl

private theorem baseTrace_prefix_child (idle : baseQ) (r : Entry ⊕ VectorPrefixRequest)
    (f : Request baseQ × Saved (m := m) ec e P walk scale rounds)
    (waiting : List (Request baseQ × Saved (m := m) ec e P walk scale rounds)) :
    baseTrace ec e P idle (.inr r, f :: waiting) = baseTrace ec e P idle (f.1, waiting) := by
  rcases f with ⟨q | r, z⟩ <;> rfl

private theorem baseTrace_space (idle : baseQ) :
    ComputableInSpace (baseTrace (m := m) ec e P (walk := walk) (scale := scale)
      (rounds := rounds) idle)
      (encTrace (m := m) ec e P walk scale rounds)
      (ProcSystem.encRequestStack baseReq (encOption P.encZ))
      fun x => (encTrace (m := m) ec e P walk scale rounds x).length := by
  let input := encTrace (m := m) ec e P walk scale rounds
  let project : ComputableInSpace
      (fun x : Trace (m := m) ec e P walk scale rounds =>
        ((baseRequest x.1).getD idle, x.2.filterMap fun f => (baseRequest f.1).map (·, none)))
      input (ProcSystem.encRequestStack baseReq (encOption P.encZ))
      fun x => (input x).length :=
    ProcSystem.projectRequests_space baseRequest idle none (baseRequest_space baseReq)
  let own := budget_comp_linear (baseRequest_space baseReq)
    (fst cmd (encList (encPair cmd (encSaved (m := m) ec e P walk scale rounds))))
  let inherit := budget_prod (budget_headD (idle, none) project.snd').fst'
    (budget_tail project.snd')
  refine (budget_ite (budget_optionIsSome own) project inherit).of_enc_eq ?_
  rintro ⟨q | r, waiting⟩ <;> rfl

variable (idle : RoutedRequest (TerminalCall (ScoreStack.StackRequest e K capacity) K))
  (owner : RPar → Context m)
  (ownerSpace : ComputableInSpace owner ep encContext fun x => (ep x).length)
  (roof : α → ℕ) (roofSpace : ComputableInSpace roof ea encUnary fun a => (ea a).length.log2)

local notation "trace" => Trace (m := m) ec e P walk scale rounds
local notation "traceEnc" => encTrace (m := m) ec e P walk scale rounds

private def parameters (x : trace × α) :
    RPar × ℕ × Context m × DetectorSite × VectorPrefixContext :=
  let p := P.par (baseTrace ec e P idle x.1, x.2)
  let parent := owner p
  let (site, waiting) := vectorParameters parent (vectorTrace x.1)
  (p, roof x.2, parent, site, waiting)

private theorem parameters_erase (q : Request baseQ)
    (waiting : List (Request baseQ × Saved (m := m) ec e P walk scale rounds)) (a : α) :
    parameters (walk := walk) (scale := scale) (rounds := rounds)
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
  let base := budget_comp_linear (baseTrace_space (m := m) (walk := walk)
    (scale := scale) (rounds := rounds) ec e P idle) regs
  let par := budget_let (S := fun a => (ea a).length.log2) base P.par_space ctx logBound
  let parent := budget_comp_linear ownerSpace par
  let active := budget_comp_linear (vectorTrace_space baseReq
    (encSaved (m := m) ec e P walk scale rounds)) regs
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
  let base := budget_comp_linear (baseTrace_space (m := m) (walk := walk)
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
  proc := controller (m := m) ec e P walk scale rounds
  leaf := leaf ec e P idle owner roof
  par := parameters ec e P idle owner roof
  kind_space := kind_space ec e P
  leaf_space := leaf_space ec e P idle owner ownerSpace roof roofSpace
  par_space := parameters_space ec e P idle owner ownerSpace roof roofSpace

/-- The arithmetic controller's tag on the detector stack. -/
def vectorKind (op : VectorPrefixProcKind) :
    (system (m := m) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace).κ := by
  exact Sum.inr (Sum.inl op)

local notation "arithmeticKind" =>
  vectorKind (m := m) (walk := walk) (scale := scale) (rounds := rounds)
    ec e P idle owner ownerSpace roof roofSpace

/-- An arithmetic child carries the precision allowance across its relative replay.
The charge includes the actual saved frame, the outgoing request and the child's
place and pending operand. With a matching controller the child descends in
the prefix rank and releases the producing group's slack. -/
theorem system_vector_saved_charge :
    let S := system (m := m) (walk := walk) (scale := scale) (rounds := rounds)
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
  change (controller (m := m) ec e P walk scale rounds (.inr (.inl op))).Saves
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
    (waiting : List (system (m := m) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace).Frame) (a : α) :
    let S := system (m := m) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace
    S.par ((q, waiting.map fun f => (f.1, none)), a) = S.par ((q, waiting), a) :=
  parameters_erase ec e P idle owner roof q waiting a

/-- The guarded detector stack has a recursive parameter replay law on every
request history, including histories without an enclosing ordinary caller. -/
theorem system_replay_cons (a : α) (q : Request baseQ) :
    let S := system (m := m) (walk := walk) (scale := scale) (rounds := rounds)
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
    let S := system (m := m) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace
    ∀ (waiting : List S.Frame),
      let (_, active, callers) := S.withRequestTrace.par ((q, waiting), a)
      S.withRequestTrace.leaf (((q, waiting), s), a) =
        S.leaf (((active, callers.map fun req => (req, none)), s), a) := by
  intro S waiting
  apply S.withRequestTrace_leaf a
  intro req waiting state
  change List (Request baseQ × Saved (m := m) ec e P walk scale rounds) at waiting
  change leaf ec e P idle owner roof (((req, waiting.map fun f => (f.1, none)), state), a) =
    leaf ec e P idle owner roof (((req, waiting), state), a)
  cases req with
  | inl req => dsimp only [leaf]; rw [baseTrace_erase]
  | inr req => dsimp only [leaf]; rw [parameters_erase]

/-- A relative vector child inherits its ordinary owner and advances the same
prefix context. A caller in an active phase has an enclosing prefix seed. -/
theorem system_vector_child (a : α) (r : VectorPrefixRequest) :
    let S := system (m := m) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace
    ∀ (f : S.Frame) (waiting : List S.Frame),
      let (base, cap, parent, site, current) := S.par ((f.1, waiting), a)
      current.call ≠ .noop →
      S.par ((.inr (.inr r), f :: waiting), a) = (base, cap, parent, site, current.step 1 r) := by
  intro S f waiting active
  change Request baseQ × Saved (m := m) ec e P walk scale rounds at f
  change List (Request baseQ × Saved (m := m) ec e P walk scale rounds) at waiting
  have inherited := baseTrace_prefix_child ec e P idle (.inr r) f waiting
  have step : vectorTrace (.inr (.inr r), f :: waiting) =
      collect (.inr (.inr r)) (vectorTrace (f.1, waiting)) := rfl
  dsimp only [S, system, parameters] at active ⊢
  rw [inherited, step]
  cases h : vectorTrace (f.1, waiting) with
  | none =>
    rw [h] at active
    exact (active rfl).elim
  | some seed =>
    obtain ⟨entry, history⟩ := seed
    rfl

/-- The guarded digit saves either the tag-only check or the scoped rank request.
In the rank branch the charge includes the actual suspended frame, the binary place
and relative operand, and a term linear in the drop from the parent row clock. -/
theorem system_digit_saved_charge (p : EstimatorParams) (N : ℕ) :
    let S := system (m := m) (walk := walk) (scale := scale) (rounds := rounds)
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
        ∃ plan entry, current.operandPlan walk = some plan ∧
          detectorRankEntry e K capacity walk scale rounds cap parent site current = some entry ∧
          child = .inl (.inr (.inl entry)) ∧
          cost ≤ 2 * (cmd q).length + 4 * (encNat current.place).length +
            4 * (encOption encIndexedDigitOffset current.pending).length +
            B * (parent.rowBudget - plan.digit.walk.clock + 1) := by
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
  change (digitController (m := m) e walk scale rounds).Saves
    (S.par ((q, waiting), a)) z child at saved
  rw [hpar] at saved
  have tagBits := (length_encFinite_lt (α := S.κ) (.inr (.inr ()))).le
  rw [S.length_encFrame_some q (.inr (.inr ())) z]
  rcases digitController_saves (ep := ep) (k := k) e walk scale rounds
      base cap parent site current saved with ⟨rfl, hz⟩ | ⟨entry, rfl, hz, he⟩
  · refine .inl ⟨rfl, ?_⟩
    change ((S.proc (.inr (.inr ()))).enc z).length = 0 at hz
    unfold fixed
    omega
  · obtain ⟨plan, hp, hsize⟩ := bound he
    refine .inr ⟨plan, entry, hp, he, rfl, ?_⟩
    change ((S.proc (.inr (.inr ()))).enc z).length = 1 at hz
    change (encRankEntry (encTerminalCall (ScoreStack.encRequest e K capacity) K) entry).length ≤
      _ at hsize
    simp only [encRequest, encRoutedRequest, encSum_inl, encSum_inr, List.length_cons]
    have room : fixed ≤ fixed * (parent.rowBudget - plan.digit.walk.clock + 1) :=
      Nat.le_mul_of_pos_right fixed (Nat.succ_pos _)
    have overhead : 2 * (encFinite S.κ (.inr (.inr ()))).length + 15 ≤ fixed := by
      unfold fixed
      omega
    rw [Nat.add_mul, Nat.mul_assoc]
    omega

/-- The state-reading check rejects an occupied word without changing any register. -/
theorem system_check_occupied
    (waiting : List (system (m := m) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace).Frame)
    (a : α) (word cursor : ℕ) (memory : C) (hword : word ≠ 0) :
    let S := system (m := m) (walk := walk) (scale := scale) (rounds := rounds)
      ec e P idle owner ownerSpace roof roofSpace
    S.leaf (((.inr (.inr ⟨.check, none⟩), waiting), word, cursor, memory), a) =
      (.inl zeroDig, word, cursor, memory) := by
  intro S
  change (Sum.inl (checkWalk walk _ _ _ word cursor), word, cursor, memory) = _
  simp [checkWalk, hword]

end Evaluator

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
